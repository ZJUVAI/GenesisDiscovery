from run import D, json, os, rows, run, rust

data = rows()
jobs = []
for suite in (1, 4):
    src = [r for r in data if r["suite"] == suite and r["task"] == "prove"]
    selected = [
        (r, e) for r, e in zip(src, rust("export", src)) if e and (suite == 1 or e[1])
    ][:20]
    assert len(selected) == 20
    for mode in [0] if suite == 1 else [0, 1]:
        for r, e in selected:
            jobs.append({"id": r["id"], "suite": suite, "p": e[0], "mode": mode})
with open(D / "small-rust.jsonl", "w") as out:
    for mode in (0, 1):
        subset = [j for j in jobs if j["mode"] == mode]
        by_id = {(r["suite"], r["id"]): r for r in data}
        src = [by_id[j["suite"], j["id"]] for j in subset]
        for j, x in zip(subset, rust(["full", "sos"][mode], src), strict=True):
            print(json.dumps(dict(**j, **x), ensure_ascii=False), file=out)
os.environ["CHUNK"] = "30"
run("small", jobs)
