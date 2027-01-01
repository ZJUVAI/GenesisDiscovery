"""Build a queryable formula index from replayed evidence. No database row is trusted."""

import argparse, gzip, hashlib, json, sqlite3, sys
from collections import Counter
from fractions import Fraction as F
from pathlib import Path

HERE = Path(__file__).resolve().parent
V9 = HERE.parent
ROOT = V9.parents[1]
sys.path.insert(0, str(V9))
sys.path.insert(0, str(HERE))
from replay import replay, SOURCE
from replay_wick import check, require

sys.path.insert(0, str(V9.parent / "v7/auto_series"))
from reduce import vector

DB = ROOT / "results/v9/formulas.sqlite"
SOURCE_HASH = "620053758d459a15a261146122c113befc182e7d8ed4c6130016bd0f21d72fff"


def compact(x):
    return json.dumps(x, sort_keys=True, separators=(",", ":"), allow_nan=False)


def digest(x):
    return hashlib.sha256(compact(x).encode()).hexdigest()


def inputs():
    raw = gzip.decompress((HERE / "source.jsonl.gz").read_bytes())
    require(hashlib.sha256(raw).hexdigest() == SOURCE_HASH, "archive digest")
    records = list(map(json.loads, raw.splitlines()))
    require(
        [r for r in records if "id" in r]
        == list(map(json.loads, SOURCE.read_bytes().splitlines())),
        "source rows",
    )
    return records


def derive(records, expand=vector):
    cols = {}
    items = []
    for row in records:
        items.append(
            {
                cols.setdefault(str(k), len(cols)): str(v)
                for k, v in expand(row["row"]).items()
            }
        )
    return check("../series_reduce", items)


def replay_links(records, links):
    checks = []
    bad = []
    first = {}
    duplicates = {}
    for i, (r, w) in enumerate(zip(records, links, strict=True)):
        require(isinstance(w, dict) and bool(w) == ("id" not in r), "basis")
        sig = tuple(sorted((str(k), str(v)) for k, v in vector(r["row"]).items()))
        if sig in first:
            require(
                r["group"] == "repeat"
                and w == (links[first[sig]] or {str(first[sig]): "1"}),
                "duplicate",
            )
            duplicates[i] = first[sig]
        else:
            require(r["group"] != "repeat", "missing duplicate")
            first[sig] = i
        if not w:
            continue
        trial = [[r["row"], "1"]]
        for j, c in w.items():
            k = int(j)
            require(
                0 <= k < i
                and "id" in records[k]
                and str(k) == j
                and str(F(c)) == c
                and F(c),
                "invalid source",
            )
            trial.append([records[k]["row"], str(-F(c))])
        checks.append(trial)
        bad.append(trial[:-1] + [[trial[-1][0], str(F(trial[-1][1]) + 1)]])
    require(
        check("series_links", checks + bad)
        == [True] * len(checks) + [False] * len(bad),
        "dependency replay",
    )
    print(
        len(checks), "verified dependencies", len(bad), "changed coefficients rejected"
    )
    return duplicates


def setup(con):
    con.executescript("""
    CREATE TABLE formula(id TEXT PRIMARY KEY, target TEXT NOT NULL, level TEXT NOT NULL,
      kind TEXT NOT NULL, statement TEXT NOT NULL, origin TEXT NOT NULL,
      priority TEXT NOT NULL DEFAULT 'unassessed');
    CREATE TABLE link(child TEXT REFERENCES formula(id),parent TEXT REFERENCES formula(id),
      relation TEXT, factor TEXT, PRIMARY KEY(child,parent,relation));
    CREATE INDEX incoming ON link(parent);
    CREATE TABLE proof(formula TEXT REFERENCES formula(id),method TEXT, digest TEXT,
      PRIMARY KEY(formula,method));
    CREATE INDEX by_target ON formula(target);
    """)


def insert(con, records, links, dups, proofs):
    keys = [
        f"v7:{r['id']}" if "id" in r else f"match:{i + 1}"
        for i, r in enumerate(records)
    ]
    levels = {}
    for i, (r, w) in enumerate(zip(records, links, strict=True)):
        key = keys[i]
        if w:
            level = (
                "proved"
                if all(levels[keys[int(j)]] == "proved" for j in w)
                else "numeric"
            )
        else:
            level = proofs[str(r["id"])]["level"]
        levels[key] = level
        con.execute(
            "INSERT INTO formula(id,target,level,kind,statement,origin) VALUES(?,?,?,?,?,?)",
            (
                key,
                r["row"][9],
                level,
                r["group"],
                compact(r["row"]),
                f"source.jsonl.gz:{i + 1}",
            ),
        )
        for j, c in w.items():
            con.execute(
                "INSERT INTO link VALUES(?,?,?,?)",
                (key, keys[int(j)], "linear_term", c),
            )
        if i in dups:
            con.execute(
                "INSERT INTO link VALUES(?,?,?,?)",
                (key, keys[dups[i]], "same_normal_form", "1"),
            )
    seen = {}
    for k in sorted(proofs, key=int):
        key = f"v7:{k}"
        for mode, p in proofs[k]["proofs"].items():
            sig = digest([mode, p["goal"], p["witness"]])
            con.execute("INSERT INTO proof VALUES(?,?,?)", (key, mode, sig))
            if p["parent"]:
                con.execute(
                    "INSERT OR IGNORE INTO link VALUES(?,?,?,NULL)",
                    (key, "v7:" + p["parent"], "uses_proof"),
                )
            if sig in seen:
                con.execute(
                    "INSERT OR IGNORE INTO link VALUES(?,?,?,NULL)",
                    (key, seen[sig], "same_proof"),
                )
            seen[sig] = key
    print("catalog and derived", Counter(levels.values()))


def build(search=False):
    records = inputs()
    proofs = json.loads((V9 / "proofs.json").read_bytes())
    replay(proofs)
    path = HERE / "links.json.gz"
    links = (
        derive(records) if search else json.loads(gzip.decompress(path.read_bytes()))
    )
    duplicates = replay_links(records, links)
    if search:
        if path.exists():
            require(
                links == json.loads(gzip.decompress(path.read_bytes())), "changed links"
            )
        else:
            path.write_bytes(gzip.compress(compact(links).encode(), mtime=0))
    con = sqlite3.connect(":memory:")
    con.execute("PRAGMA foreign_keys=ON")
    setup(con)
    insert(con, records, links, duplicates, proofs)
    from squares import insert as extend

    extend(con, search, digest, compact, proofs)
    from lift import insert as lift

    lift(con, search, digest, compact)
    require(not con.execute("PRAGMA foreign_key_check").fetchall(), "references")
    con.commit()
    DB.parent.mkdir(parents=True, exist_ok=True)
    with sqlite3.connect(DB) as dest:
        con.backup(dest)
    print(
        "links",
        dict(con.execute("SELECT relation,count(*) FROM link GROUP BY relation")),
    )
    con.close()


def classify(row):
    from lift import domain, key_of, normalize
    from reduce import atoms

    miss = {"relation": "unmatched"}
    if isinstance(row, dict):
        require(
            set(row) == {"j", "m", "d"}
            and all(type(v) is int and v > 0 for v in row.values())
            and row["j"] >= 2,
            "invalid law",
        )
        key, g = normalize((row["j"], row["m"], row["d"]))
        if key not in set(domain()):
            return miss
        return {
            "relation": "scaled_sum" if g > 1 else "same_law",
            "parent": key_of(key),
            "factor": str(F(1, g * g)),
            "r_power": g,
        }
    require(
        isinstance(row, list)
        and len(row) in (12, 14)
        and isinstance(row[0], list)
        and len(row[0]) == 4
        and type(row[8]) is bool
        and isinstance(row[9], str)
        and row[9].strip(),
        "invalid series",
    )
    require(
        all(type(v) is int and abs(v) < 2**31 for v in row[0] + row[1:8] + row[10:])
        and max(map(abs, row[0])) <= 7
        and abs(row[1]) < row[2]
        and 0 <= row[3] <= 4
        and row[10]
        and row[11] > 0
        and all(0 <= i <= 42 for i, c in atoms(row))
        and any(c for i, c in atoms(row)),
        "invalid parameters",
    )
    if row[8]:
        require(not row[3] and all(i <= 1 for i, c in atoms(row) if c), "invalid start")
    records = inputs()

    def reduced(r):
        x = r.copy()
        z = F(x[1], x[2])
        x[1:3] = [z.numerator, z.denominator]
        v = vector(x)
        if x[8]:
            v[("constant",)] = F(x[11], x[10]) * sum(c for i, c in atoms(x) if i == 1)
        return {k: c for k, c in v.items() if c}

    sig = reduced(row)
    for i, r in enumerate(records):
        if reduced(r["row"]) == sig:
            require(
                check("series_links", [[[row, "1"], [r["row"], "-1"]]]) == [True],
                "duplicate replay",
            )
            return {
                "relation": "same_normal_form",
                "parent": f"v7:{r['id']}" if "id" in r else f"match:{i + 1}",
            }
    basis = [r for r in records if "id" in r]
    w = derive(basis + [{"row": row}], reduced)[-1]
    if not w:
        return miss
    require(all(0 <= int(k) < len(basis) for k in w), "invalid dependency")
    trial = [[row, "1"]] + [[basis[int(k)]["row"], str(-F(c))] for k, c in w.items()]
    require(check("series_links", [trial]) == [True], "combination replay")
    return {
        "relation": "linear_combination",
        "terms": {f"v7:{basis[int(k)]['id']}": c for k, c in w.items()},
    }


def show(key):
    with sqlite3.connect(DB.as_uri() + "?mode=ro", uri=True) as con:
        if key.isdigit():
            key = "v7:" + key
        row = con.execute("SELECT * FROM formula WHERE id=?", (key,)).fetchone()
        if not row:
            raise SystemExit("Unknown formula")
        print(*row)
        for x in con.execute(
            "SELECT * FROM link WHERE child=? OR parent=? ORDER BY child,parent,relation",
            (key, key),
        ):
            print(*x)
        for x in con.execute("SELECT method,digest FROM proof WHERE formula=?", (key,)):
            print(*x)


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    group = p.add_mutually_exclusive_group()
    group.add_argument("--search", action="store_true")
    group.add_argument("--show")
    group.add_argument("--classify")
    a = p.parse_args()
    if a.classify is not None:
        try:
            print(compact(classify(json.loads(a.classify))))
        except ValueError as e:
            p.error(str(e))
    elif a.show:
        show(a.show)
    else:
        build(a.search)
