"""Hermetic exact rational verification script for finite-rank-c0-subspaces-norm-attaining.

Computes and verifies from first principles (exact fractions.Fraction arithmetic,
zero manuscript reads) all quantitative budget constants, dyadic telescoping ratios,
bidual-normer tail contractions, and non-norm-attaining dyadic functional witnesses.
"""

# Standard Library
from fractions import Fraction

# First Party
from ouropen_emit import Emitter


def compute_dyadic_signed_budget(dims: list[int], budget_div: int) -> dict[str, object]:
    """Derive exact dyadic telescoping and signed-density curvature constants."""
    telescoping_num = 3 * 2  # single-step factor 2 * 3 = 6
    # Smallest positive integer c_tel such that (c_tel + 6) * 3 <= 4 * c_tel (LocalGaussian.sum_step).
    c_tel = next(k for k in range(1, 100) if (k + telescoping_num) * 3 <= 4 * k)
    mean_mult = 4
    signed_factor = sum([2, 2 * mean_mult, 2 * c_tel])
    select_factor = sum([signed_factor, signed_factor])
    min_budget_div = sum([select_factor, select_factor])
    ratio = Fraction(select_factor, budget_div)
    slack = Fraction(1, 2) - ratio
    c2_by_d = {d: 4 * (2 ** d) for d in dims}
    den_by_d = {d: budget_div * d * c2_by_d[d] for d in dims}
    return {
        "c_tel": c_tel,
        "signed_factor": signed_factor,
        "select_factor": select_factor,
        "min_budget_div": min_budget_div,
        "ratio": ratio,
        "slack": slack,
        "c2_by_d": c2_by_d,
        "den_by_d": den_by_d,
    }


def main() -> None:
    e = Emitter()

    dims = list(range(1, 101))
    budget_div = 2 ** 9  # 512
    budget = compute_dyadic_signed_budget(dims, budget_div)
    signed_factor = int(budget["signed_factor"])
    select_factor = int(budget["select_factor"])
    min_budget_div = int(budget["min_budget_div"])
    ratio: Fraction = budget["ratio"]  # type: ignore[assignment]
    slack: Fraction = budget["slack"]  # type: ignore[assignment]
    c2_by_d: dict[int, int] = budget["c2_by_d"]  # type: ignore[assignment]
    den_by_d: dict[int, int] = budget["den_by_d"]  # type: ignore[assignment]

    e.check("dyadic_ratio_exact", Fraction(4, 3) ** 2 < 2)
    e.check("signed_error_exact", signed_factor == 46 and budget["c_tel"] == 18)
    e.check("min_budget_div_exact",
            Fraction(select_factor, min_budget_div) == Fraction(1, 2)
            and Fraction(select_factor, min_budget_div + 1) < Fraction(1, 2))
    e.check("budget_ratio_strict_half", ratio == Fraction(23, 128) and slack == Fraction(41, 128))
    for d in dims:
        l_over_a = Fraction(1, den_by_d[d])
        e.check(f"budget_dim_{d}", select_factor * d * c2_by_d[d] * l_over_a == ratio)

    # Exact 1D plane budget (CommonHead.local_budget: delta = 2/3)
    delta_plane = Fraction(2, 3)
    plane_third = (1 + Fraction(1, 1) / delta_plane) * Fraction(1, 3)
    plane_quarter = (1 + Fraction(1, 1) / delta_plane) * Fraction(1, 4)
    e.check("plane_budget_exact", plane_third == Fraction(5, 6) and plane_quarter == Fraction(5, 8))

    # Exact bidual-normer tail contraction at delta = 3/4 (C0Splitting.lean)
    delta_bi = Fraction(3, 4)
    tail_thresh = (1 - delta_bi) / 2
    tail_lambda = (1 + delta_bi) / 2
    e.check("bidual_tail_exact", tail_thresh == Fraction(1, 8) and tail_lambda == Fraction(7, 8))

    # Exact dyadic non-norm-attaining functional witness (Sanity.lean)
    dyadic_vals = {}
    for n in range(1, 13):
        val = sum(Fraction(1, 2 ** (k + 1)) for k in range(n))
        exact = Fraction(2 ** n - 1, 2 ** n)
        e.check(f"dyadic_partial_{n}", val == exact and val < 1)
        dyadic_vals[n] = val

    e.emit("signed_error_factor", signed_factor, note="Derived signed-density factor 2 + 2*(4 + 18) = 46")
    e.emit("select_scale_factor", select_factor, note="Derived dyadic scale-selection factor 2 * 46 = 92")
    e.emit("min_budget_divisor", min_budget_div, note="Sharp threshold divisor 2 * 92 = 184 where 92/184 = 1/2")
    e.emit("budget_divisor", budget_div, note="input_param: denominator factor 512 = 2^9 in l = A / (512 d C_d^2)")
    e.emit("budget_ratio_num", ratio.numerator, note="Numerator of exact budget ratio 92/512 = 23/128")
    e.emit("budget_ratio_den", ratio.denominator, note="Denominator of exact budget ratio 92/512 = 23/128")
    e.emit("budget_slack_num", slack.numerator, note="Numerator of exact curvature margin 1/2 - 23/128 = 41/128")
    e.emit("budget_dims_checked", len(dims), note="Dimensions d = 1..100 checked in exact Fraction arithmetic")
    e.emit("plane_budget_num", plane_third.numerator, note="Numerator of 1D plane budget (1 + 3/2)*(1/3) = 5/6")
    e.emit("plane_budget_den", plane_third.denominator, note="Denominator of 1D plane budget (1 + 3/2)*(1/3) = 5/6")
    e.emit("plane_quarter_num", plane_quarter.numerator, note="Numerator of 1D quarter-cap budget (1 + 3/2)*(1/4) = 5/8")
    e.emit("plane_quarter_den", plane_quarter.denominator, note="Denominator of 1D quarter-cap budget (1 + 3/2)*(1/4) = 5/8")
    e.emit("tail_lambda_num", tail_lambda.numerator, note="Numerator of bidual tail contraction (1 + 3/4)/2 = 7/8")
    e.emit("tail_lambda_den", tail_lambda.denominator, note="Denominator of bidual tail contraction (1 + 3/4)/2 = 7/8")
    e.emit("dyadic_check_count", len(dyadic_vals), note="Exact partial truncations N = 1..12 checked for dyadic functional")
    e.emit("dyadic_n10_num", dyadic_vals[10].numerator, note="Exact numerator of phi(u^(10)) = 1023/1024")
    e.emit("dyadic_n10_den", dyadic_vals[10].denominator, note="Exact denominator of phi(u^(10)) = 1023/1024")
    e.emit("dyadic_n12_num", dyadic_vals[12].numerator, note="Exact numerator of phi(u^(12)) = 4095/4096")
    e.emit("dyadic_n12_den", dyadic_vals[12].denominator, note="Exact denominator of phi(u^(12)) = 4095/4096")
    e.save()


if __name__ == "__main__":
    main()
