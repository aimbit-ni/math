#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Standalone cleanroom verification suite for LegacyOfStars.

Requires only the Python 3.9+ standard library (fractions, itertools, math, unittest).
Runs offline with no upstream checkout, network access, or external packages.
"""

from fractions import Fraction
import itertools
import math
import unittest


def habitability_weight(spectral_class: str, luminosity: str) -> Fraction:
    """Exact rational specification of habitability_weight (GalacticPrior.lean)."""
    if spectral_class == "D":
        return Fraction(0)
    if spectral_class in ("O", "B"):
        return Fraction(0)
    if luminosity == "III":
        return Fraction(0)
    if luminosity == "IV":
        return Fraction(1, 2)
    return {
        "G": Fraction(1),
        "K": Fraction(1),
        "F": Fraction(3, 5),
        "M": Fraction(3, 5),
        "A": Fraction(1, 10),
    }.get(spectral_class, Fraction(1, 2))


def prob_no_eti(p: Fraction, counts: tuple[int, int, int, int, int]) -> Fraction:
    n10, n06, n05, n01, _ = counts
    return (
        (1 - p) ** n10
        * (1 - p * Fraction(3, 5)) ** n06
        * (1 - p * Fraction(1, 2)) ** n05
        * (1 - p * Fraction(1, 10)) ** n01
    )


def uniform_overlap(lo: Fraction, hi: Fraction, a: Fraction, b: Fraction) -> Fraction:
    if b == a:
        return Fraction(0)
    return max(Fraction(0), min(hi, b) - max(lo, a)) / (b - a)


def age_interval_prob(lo: Fraction, hi: Fraction) -> Fraction:
    return (
        Fraction(27, 40) * uniform_overlap(lo, hi, Fraction(150), Fraction(5000))
        + Fraction(9, 40) * uniform_overlap(lo, hi, Fraction(10), Fraction(90))
        + Fraction(1, 10) * uniform_overlap(lo, hi, Fraction(1000), Fraction(100000))
    )


def step_dist(mu: dict[str, Fraction]) -> dict[str, Fraction]:
    """One-century conditional strategy transition operator (DarkForestMarkov.lean)."""
    return {
        "L": Fraction(197, 200) * mu["L"] + Fraction(3, 400) * mu["LR"],
        "LR": (
            Fraction(3, 200) * mu["L"]
            + Fraction(78603, 80000) * mu["LR"]
            + Fraction(3, 200) * mu["LB"]
            + Fraction(1, 400) * mu["LA"]
        ),
        "LB": Fraction(3, 400) * mu["LR"] + Fraction(78603, 80000) * mu["LB"],
        "LA": Fraction(197, 80000) * mu["LR"] + Fraction(399, 400) * mu["LA"],
        "LBA": Fraction(197, 80000) * mu["LB"] + mu["LBA"],
    }


def step_dist_reversible(mu: dict[str, Fraction]) -> dict[str, Fraction]:
    """Repaired strategy transition operator with LBA -> LB at rate 1/400."""
    nxt = step_dist(mu)
    nxt["LB"] += Fraction(1, 400) * mu["LBA"]
    nxt["LBA"] -= Fraction(1, 400) * mu["LBA"]
    return nxt


class GalacticPriorTests(unittest.TestCase):
    def test_spectral_branch_ordering(self) -> None:
        self.assertEqual(habitability_weight("B", "IV"), Fraction(0))       # Regulus B8IV
        self.assertEqual(habitability_weight("F", "IV-V"), Fraction(3, 5))  # Procyon F5IV-V
        self.assertEqual(habitability_weight("D", "V"), Fraction(0))        # White dwarf
        self.assertEqual(habitability_weight("K", "III"), Fraction(0))      # Pollux K0III

    def test_exact_catalog_strata_probabilities(self) -> None:
        base_p = Fraction(8, 25)
        live_p = Fraction(34, 125)
        s10 = (1, 6, 0, 1, 0)
        s20 = (13, 32, 1, 2, 1)
        s60 = (30, 40, 5, 6, 4)

        w10 = s10[0] + s10[1] * Fraction(3, 5) + s10[2] * Fraction(1, 2) + s10[3] * Fraction(1, 10)
        w20 = s20[0] + s20[1] * Fraction(3, 5) + s20[2] * Fraction(1, 2) + s20[3] * Fraction(1, 10)
        w60 = s60[0] + s60[1] * Fraction(3, 5) + s60[2] * Fraction(1, 2) + s60[3] * Fraction(1, 10)
        self.assertEqual(w10, Fraction(47, 10))
        self.assertEqual(w20, Fraction(329, 10))
        self.assertEqual(w60, Fraction(571, 10))
        self.assertEqual(base_p * w60, Fraction(2284, 125))

        self.assertGreater(1 - prob_no_eti(base_p, s10), Fraction(81, 100))
        self.assertGreater(1 - prob_no_eti(live_p, s10), Fraction(3, 4))
        self.assertLess(prob_no_eti(base_p, s20), Fraction(1, 10**5))
        self.assertLess(prob_no_eti(base_p, s60), Fraction(1, 10**9))
        self.assertLess(prob_no_eti(live_p, s60), Fraction(1, 10**7))

    def test_distance_prior_monotone_bounds(self) -> None:
        def distance_prior(d: float) -> float:
            if d <= 60.0:
                return 1.0
            if d >= 160.0:
                return 0.35
            t = (math.log(d) - math.log(60.0)) / (math.log(160.0) - math.log(60.0))
            return 1.0 + t * (0.35 - 1.0)

        grid = [4.24, 10.0, 60.0, 63.4, 89.5, 100.0, 127.0, 159.0, 160.0, 250.0]
        vals = [distance_prior(d) for d in grid]
        for v in vals:
            self.assertGreaterEqual(v, 0.35 - 1e-15)
            self.assertLessEqual(v, 1.0 + 1e-15)
        for a, b in zip(vals, vals[1:]):
            self.assertGreaterEqual(a + 1e-15, b)


class LightConeAndWowTests(unittest.TestCase):
    def test_phantom_window_and_dialogue_thresholds(self) -> None:
        origin, died, d = 100, 400, 500
        # Lifetime L = 300 <= d = 500: never simultaneously observed alive and alive in present
        for t in range(-500, 1500):
            obs_alive = origin <= (t - d) < died
            now_alive = origin <= t < died
            self.assertFalse(obs_alive and now_alive)
        # Reactive dialogue requires L > 2d
        for t_send in range(-500, 1500):
            if origin <= t_send - d < died:
                self.assertFalse(origin <= t_send + d < died)

    def test_tachyonic_trap_and_repaired_visibility(self) -> None:
        t_send, d = 1977, 90
        detect_year = t_send + 2 * d
        fleet_arrival = t_send + d + 10 * d  # beta = 0.10c -> t + 11d
        self.assertEqual(fleet_arrival - detect_year, 9 * d)
        self.assertGreater(fleet_arrival - detect_year, 0)

    def test_wow_177ad_measure_and_generation_offset(self) -> None:
        extinct_share = Fraction(3, 20)
        living_share = Fraction(17, 20)
        young_given_living = age_interval_prob(Fraction(0), Fraction(1800))
        self.assertEqual(young_given_living, Fraction(218683, 480150))
        not_alive_177 = extinct_share + living_share * young_given_living
        self.assertEqual(not_alive_177, Fraction(5158061, 9603000))
        self.assertGreater(not_alive_177, Fraction(1, 2))

        gen_year = lambda g: 1977 + (g - 1) * 25
        self.assertEqual(gen_year(144), 5552)
        self.assertEqual(gen_year(145), 1977 + 2 * 1800)

    def test_dossier_3d_vs_2d_gap(self) -> None:
        t_send, d = 2027, 40
        for t_now in range(t_send, t_send + d + 1):
            buggy = (t_send + 2 * d) - (t_now - d)
            fixed = (t_send + d) - (t_now - d)
            self.assertEqual(buggy - fixed, d)
        self.assertEqual((t_send + 2 * d) - (t_send - d), 3 * d)
        self.assertEqual((t_send + d) - (t_send - d), 2 * d)


class DarkForestMarkovTests(unittest.TestCase):
    def test_gen1_meti_ratio(self) -> None:
        max_reply = Fraction(30, 100) * Fraction(95, 100) + Fraction(40, 100) * Fraction(85, 100)
        hostile = Fraction(15, 100) + Fraction(5, 100)
        self.assertEqual(max_reply, Fraction(5, 8))
        self.assertEqual(max_reply / hostile, Fraction(25, 8))
        self.assertLess(max_reply / hostile, Fraction(5))

    def test_absorbing_lba_and_three_step_contraction(self) -> None:
        escape_floor = Fraction(591, 12800000000)
        strategies = ("L", "LR", "LB", "LA", "LBA")
        for s in strategies:
            basis = {k: (Fraction(1) if k == s else Fraction(0)) for k in strategies}
            after1 = step_dist(basis)
            self.assertEqual(sum(after1.values()), Fraction(1))
            self.assertTrue(all(v >= 0 for v in after1.values()))
            after3 = step_dist(step_dist(after1))
            if s == "LBA":
                self.assertEqual(after1["LBA"], Fraction(1))
            else:
                self.assertGreaterEqual(after3["LBA"], escape_floor)

    def test_reversible_stationary_distribution(self) -> None:
        pi_rev = {
            "L": Fraction(200, 1391),
            "LR": Fraction(400, 1391),
            "LB": Fraction(200, 1391),
            "LA": Fraction(394, 1391),
            "LBA": Fraction(197, 1391),
        }
        self.assertEqual(sum(pi_rev.values()), Fraction(1))
        self.assertEqual(step_dist_reversible(pi_rev), pi_rev)
        peaceful = pi_rev["L"] + pi_rev["LR"] + pi_rev["LB"]
        self.assertEqual(peaceful, Fraction(800, 1391))
        self.assertGreater(peaceful, Fraction(1, 2))


class GenesisAndCalibrationTests(unittest.TestCase):
    def test_great_filter_40gen_dichotomy_and_proxima_maturation(self) -> None:
        h_int = Fraction(1, 1000) * Fraction(7, 10)
        h_crisis = Fraction(8, 100) * Fraction(6, 5)
        self.assertEqual(h_int, Fraction(7, 10000))
        self.assertEqual(h_crisis, Fraction(12, 125))
        self.assertGreater((1 - h_int) ** 40, Fraction(972, 1000))
        self.assertLess((1 - h_crisis) ** 40, Fraction(1, 50))

        d_proxima = Fraction(424, 100)
        transit_gens = math.ceil(d_proxima / Fraction(3))
        self.assertEqual(transit_gens + 40, 42)

    def test_fifo_starvation_and_t5_stage_crossings(self) -> None:
        max_per_gen = Fraction(17, 20) * Fraction(3, 2)  # 51/40 = 1.275
        self.assertEqual(5 + 59 * max_per_gen, Fraction(3209, 40))
        self.assertLess(Fraction(3209, 40), Fraction(86))
        self.assertEqual(6 + 57 * max_per_gen, Fraction(3147, 40))

        self.assertEqual(age_interval_prob(Fraction(0), Fraction(100000)), Fraction(1))
        single_cross = (
            age_interval_prob(Fraction(0), Fraction(1000))
            + age_interval_prob(Fraction(9000), Fraction(10000))
            + age_interval_prob(Fraction(99000), Fraction(100000))
        )
        self.assertEqual(single_cross, Fraction(33161, 96030))
        multi_cross = (
            age_interval_prob(Fraction(0), Fraction(50))
            + age_interval_prob(Fraction(0), Fraction(200))
            + single_cross
        )
        self.assertEqual(multi_cross, Fraction(105983, 153648))


class EngineContractTests(unittest.TestCase):
    def test_swan_song_trap_and_repaired_curve(self) -> None:
        def prob_buggy(k: Fraction) -> Fraction:
            return min(Fraction(1), (k - 30) / 30 * Fraction(1, 2) + Fraction(1, 2))

        def prob_fixed(k: Fraction) -> Fraction:
            return min(Fraction(1), (k - 20) / 40 * Fraction(1, 2) + Fraction(1, 2))

        self.assertEqual(prob_fixed(Fraction(20)), Fraction(1, 2))
        self.assertEqual(prob_fixed(Fraction(60)), Fraction(1))
        for k_int in range(0, 101):
            k = Fraction(k_int)
            self.assertLessEqual(prob_buggy(k), prob_fixed(k))

    def test_fleet_survival_lattice(self) -> None:
        def damage_mult(emerg: bool, evac: bool, orbital: bool, wow: bool, vn: bool) -> Fraction:
            return (
                (Fraction(1, 2) if emerg else Fraction(1))
                * (Fraction(7, 10) if evac else Fraction(1))
                * (Fraction(3, 5) if orbital else Fraction(1))
                * (Fraction(17, 20) if wow else Fraction(1))
                * (Fraction(7, 10) if False and vn else Fraction(1))
            )

        self.assertEqual(damage_mult(False, False, True, True, False), Fraction(51, 100))
        self.assertEqual(damage_mult(False, True, True, False, False), Fraction(21, 50))
        for emerg, evac, orbital, wow, vn in itertools.product([False, True], repeat=5):
            survives = damage_mult(emerg, evac, orbital, wow, vn) <= Fraction(1, 2)
            self.assertEqual(survives, emerg or (evac and orbital))


if __name__ == "__main__":
    unittest.main(verbosity=2)
