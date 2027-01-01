"""Check artifact integrity independently of discovery."""

import json
import unittest
from pathlib import Path
from subprocess import CalledProcessError

from replay import proof_records, replay


class EvidenceTests(unittest.TestCase):
    def setUp(self):
        self.data = json.loads(Path(__file__).with_name("proofs.json").read_text())

    def test_proof_records(self):
        groups = proof_records(self.data)
        self.assertEqual(sum(map(len, groups)), 174)
        self.assertEqual(len(groups), 173)
        self.assertEqual([g for g in groups if len(g) > 1], [[33, 57]])
        self.data["57"]["proofs"]["search"]["witness"]["power"] += 1
        self.assertEqual(len(proof_records(self.data)), 174)
        with self.assertRaises(CalledProcessError):
            replay(self.data)

    def test_origin_link(self):
        self.data["87"]["proofs"]["half_origin"]["parent"] = "65"
        with self.assertRaisesRegex(ValueError, "parent mismatch"):
            replay(self.data)

    def test_origin_shift(self):
        entry = self.data["87"]["proofs"]["half_origin"]
        entry["witness"]["start"] = entry["goal"]["multiple"]
        with self.assertRaises(CalledProcessError):
            replay(self.data)

    def test_origin_weights(self):
        self.data["87"]["proofs"]["half_origin"]["goal"]["weights"].reverse()
        with self.assertRaises(CalledProcessError):
            replay(self.data)

    def test_diagonal_boundary(self):
        self.data["136"]["proofs"]["diagonal"]["goal"]["weights"].reverse()
        with self.assertRaises(CalledProcessError):
            replay(self.data)

    def test_diagonal_multiplier(self):
        proof = self.data["136"]["proofs"]["diagonal"]["witness"]
        proof["numerator"].reverse()
        with self.assertRaises(CalledProcessError):
            replay(self.data)

    def test_missing_row(self):
        self.data.pop("1")
        with self.assertRaisesRegex(ValueError, "missing rows"):
            replay(self.data)

    def test_evidence_upgrade(self):
        # Row 2 now has a proof. Remove it to test the same false upgrade.
        self.data["2"]["proofs"] = {}
        self.data["2"]["level"] = "proved"
        with self.assertRaisesRegex(ValueError, "unsupported evidence level"):
            replay(self.data)

    def test_every_numeric_upgrade(self):
        numeric = [key for key, row in self.data.items() if row["level"] == "numeric"]
        self.assertTrue(numeric)
        for key in numeric:
            with self.subTest(row=key):
                self.data[key]["level"] = "proved"
                with self.assertRaisesRegex(ValueError, "unsupported evidence level"):
                    replay(self.data)
                self.data[key]["level"] = "numeric"

    def test_inverse_pi_product_swap(self):
        self.data["65"]["proofs"] = self.data["68"]["proofs"]
        with self.assertRaises(CalledProcessError):
            replay(self.data)

    def test_inverse_pi_changed_shift(self):
        entry = self.data["68"]["proofs"]["inverse_pi"]
        entry["witness"]["shift"] = entry["goal"]["multiple"]
        self.data["87"]["proofs"]["half_origin"]["witness"]["proof"] = entry["witness"]
        with self.assertRaises(CalledProcessError):
            replay(self.data)

    def test_wrong_periodic_product(self):
        self.data["67"]["proofs"] = self.data["66"]["proofs"]
        with self.assertRaises(CalledProcessError):
            replay(self.data)

    def test_missing_rational_shift(self):
        del self.data["63"]["proofs"]["inverse_pi"]["witness"]["extra"]
        with self.assertRaises(CalledProcessError):
            replay(self.data)

    def test_spurious_rational_shift(self):
        p = self.data["66"]["proofs"]["inverse_pi"]["witness"]
        p["extra"] = [p["shift"], p["shift"]]
        with self.assertRaises(CalledProcessError):
            replay(self.data)

    def test_modular_missing_lower_bound(self):
        self.data["72"]["proofs"]["modular_series"]["witness"]["chain"].pop(0)
        with self.assertRaises(CalledProcessError):
            replay(self.data)

    def test_modular_wrong_sign(self):
        g = self.data["72"]["proofs"]["modular_series"]["goal"]
        g["multiple"][0][0] *= -1
        with self.assertRaises(CalledProcessError):
            replay(self.data)

    def test_modular_swap(self):
        self.data["72"]["proofs"]["modular_series"] = self.data["68"]["proofs"][
            "modular_series"
        ]
        with self.assertRaises(CalledProcessError):
            replay(self.data)

    def test_modular_unchanged_endpoint(self):
        # Add (XY)^2 (XY-1)^3. This preserves the endpoint and both
        # derivatives there, as well as the leading term at the origin.
        c = self.data["72"]["proofs"]["modular_series"]["witness"]["chain"][-1][
            "coeffs"
        ]
        for j, delta in enumerate([-1, 3, -3, 1], 1):
            sign, digits = c[j][j]
            digits[0] += sign * delta
            self.assertTrue(0 < digits[0] < 2**32)
        with self.assertRaises(CalledProcessError):
            replay(self.data)

    def test_wrong_parent(self):
        self.data["26"]["proofs"]["product"]["parent"] = "19"
        with self.assertRaisesRegex(ValueError, "parent mismatch"):
            replay(self.data)

    def test_false_conclusion(self):
        self.data["22"]["proofs"]["ladder"]["goal"]["exponent"] = 4
        with self.assertRaises(CalledProcessError) as error:
            replay(self.data)
        self.assertEqual(error.exception.returncode, 1)

    def test_wrong_frequency(self):
        proof = self.data["32"]["proofs"]["harmonic"]["witness"]["Angle"]
        proof["sine"][0]["factor"] = 5
        with self.assertRaises(CalledProcessError):
            replay(self.data)

    def test_missing_cosine(self):
        self.data["149"]["proofs"]["harmonic"]["witness"]["Angle"]["cosine"] = []
        with self.assertRaises(CalledProcessError):
            replay(self.data)

    def test_cubic_interior(self):
        proof = self.data["144"]["proofs"]["harmonic"]["witness"]["Cubic"]
        proof["terms"].append({"atoms": [0, 3], "pole": 0, "coefficient": 1})
        with self.assertRaises(CalledProcessError):
            replay(self.data)

    def test_cubic_endpoint(self):
        proof = self.data["144"]["proofs"]["harmonic"]["witness"]["Cubic"]
        proof["split"] += 1
        with self.assertRaises(CalledProcessError):
            replay(self.data)

    def test_bad_factorial_parent(self):
        proof = self.data["44"]["proofs"]["harmonic"]["witness"]["Telescoping"]
        proof["parent"][3] = [[0, []], [1, [1]]]
        with self.assertRaises(CalledProcessError):
            replay(self.data)

    def test_correction_invisible_on_boundary(self):
        proof = self.data["56"]["proofs"]["harmonic"]["witness"]["Telescoping"]
        proof["direction"][5] = [[1, [123]], [1, [1]]]
        with self.assertRaises(CalledProcessError):
            replay(self.data)

    def test_missing_trilog_identity(self):
        self.data["50"]["proofs"]["harmonic"]["witness"]["Trilog"]["steps"].pop()
        with self.assertRaises(CalledProcessError):
            replay(self.data)

    def test_changed_harmonic_power(self):
        self.data["50"]["proofs"]["harmonic"]["goal"].pop("inverse_square")
        with self.assertRaises(CalledProcessError):
            replay(self.data)

    def test_wrong_hyperbolic_argument(self):
        proof = self.data["146"]["proofs"]["harmonic"]["witness"]["Hyperbolic"]
        proof["u"] = [[1, [1]], [1, [3]]]
        with self.assertRaises(CalledProcessError):
            replay(self.data)

    def test_missing_dilogarithm_relation(self):
        proof = self.data["151"]["proofs"]["harmonic"]["witness"]["Hyperbolic"]
        proof["steps"].pop()
        with self.assertRaises(CalledProcessError):
            replay(self.data)

    def test_crossed_harmonic_targets(self):
        self.data["15"], self.data["16"] = self.data["16"], self.data["15"]
        with self.assertRaises(CalledProcessError):
            replay(self.data)

    def test_missing_pair(self):
        self.data["45"]["proofs"]["wz"]["witness"]["pairs"].pop()
        with self.assertRaises(CalledProcessError):
            replay(self.data)

    def test_binomial_parent_exchange(self):
        self.data["96"], self.data["114"] = self.data["114"], self.data["96"]
        with self.assertRaises(CalledProcessError):
            replay(self.data)

    def test_binomial_primitive(self):
        proof = self.data["96"]["proofs"]["binomial_log"]["witness"]
        proof["polynomial"] = proof["poles"]
        with self.assertRaises(CalledProcessError):
            replay(self.data)

    def test_dougall_path_mismatch(self):
        w = self.data["137"]["proofs"]["dougall"]["witness"]
        w["slow_step"], w["fast"] = w["fast"], w["slow_step"]
        with self.assertRaises(CalledProcessError):
            replay(self.data)

    def test_walk_scale(self):
        w = self.data["115"]["proofs"]["dougall"]["witness"]
        w["scale"][-1][0][0] *= -1
        with self.assertRaises(CalledProcessError):
            replay(self.data)

    def test_dougall_wrong_source(self):
        self.data["137"], self.data["132"] = self.data["132"], self.data["137"]
        with self.assertRaises(CalledProcessError):
            replay(self.data)

    def test_half_shift_wrong_sign(self):
        w = self.data["129"]["proofs"]["shifted_wz"]["witness"]
        w["kernel"] = "HalfAlternating"
        with self.assertRaises(CalledProcessError):
            replay(self.data)

    def test_half_shift_wrong_source(self):
        self.data["129"], self.data["132"] = self.data["132"], self.data["129"]
        with self.assertRaises(CalledProcessError):
            replay(self.data)

    def test_wrong_kernel_tag(self):
        del self.data["131"]["proofs"]["shifted_wz"]["witness"]["kernel"]
        with self.assertRaises(CalledProcessError):
            replay(self.data)

    def test_wrong_shifted_boundary(self):
        self.data["138"], self.data["140"] = self.data["140"], self.data["138"]
        with self.assertRaises(CalledProcessError):
            replay(self.data)

    def test_shifted_negative_denominator(self):
        proof = self.data["140"]["proofs"]["shifted_wz"]["witness"]
        proof["denominator"] = [proof["numerator"][0]] * 2
        with self.assertRaises(CalledProcessError):
            replay(self.data)

    def test_false_dilog_reflection(self):
        steps = self.data["133"]["proofs"]["dilog"]["witness"]["steps"]
        steps[0][0] = {"Reflection": [1, 1]}
        with self.assertRaises(CalledProcessError):
            replay(self.data)

    def test_changed_dilog_coefficient(self):
        steps = self.data["133"]["proofs"]["dilog"]["witness"]["steps"]
        steps[0][1][0][0] *= -1
        with self.assertRaises(CalledProcessError):
            replay(self.data)

    def test_changed_sign(self):
        p = self.data["60"]["proofs"]["wz"]["witness"]["pairs"][0]
        p["kernel"]["Factorial"]["k"] *= -1
        with self.assertRaises(CalledProcessError):
            replay(self.data)

    def test_changed_product(self):
        p = self.data["52"]["proofs"]["wz"]["witness"]["pairs"][1]
        p["kernel"]["Product"]["scale"] = 3
        with self.assertRaises(CalledProcessError):
            replay(self.data)

    def test_wrong_catalog_binding(self):
        a, b = self.data["22"], self.data["23"]
        self.data["22"], self.data["23"] = b, a
        with self.assertRaises(CalledProcessError) as error:
            replay(self.data)
        self.assertEqual(error.exception.returncode, 1)


if __name__ == "__main__":
    unittest.main()
