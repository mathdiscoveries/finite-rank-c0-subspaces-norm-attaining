/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FiniteRankC0Subspaces.AngularPrices
public import FiniteRankC0Subspaces.BishopPhelps
public import FiniteRankC0Subspaces.Defs
public import FiniteRankC0Subspaces.GaussianMoments
public import FiniteRankC0Subspaces.GaussianSlopeLimit
public import FiniteRankC0Subspaces.HighDimContact
public import FiniteRankC0Subspaces.LocalDual
public import FiniteRankC0Subspaces.LocalGaussian
public import FiniteRankC0Subspaces.RangeReduction
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty

/-!
# Full Solution of KLMW (2020) Problem 3.13 for Finite-Rank Operators (the core construction)

Completes the pure-kernel Lean 4 formalization of the formal proof manuscript:
1. **the core construction (`exists_unweighted_quadratic_attaining`, `shrink_mem_closure_attaining`,
   `klmw313_rows_closure`):** Combines `HighDimContact.exists_two_scale_subspace` (`§2`) and
   `GaussianSlopeLimit.exists_unweighted_attaining_limit` (`§§4–5`) to obtain `(13)` on `‖h‖ ≤ r / 2`,
   centers via `LocalGaussian.centered` and `AngularPrices.disk` for every `b ∈ (0, 1)`, and
   recovers full-radius density in `LocalDual.Attaining r` via `LocalDual.recover_pair` (with
   `d = 0` handled by `BishopPhelps.exists_unit_attainsNorm_near`).
2. **the core construction (`klmw313_finiteRank_sameRange_lp`, `klmw313_finiteRank_lp`,
   `KLMW313EuclideanC0` / `klmw313_euclidean_c0`, `KLMW313FiniteRankC0` / `klmw313_finiteRank_c0`,
   `KLMW313FiniteRankZeroAtInfty` / `klmw313_finiteRank_zeroAtInfty`):** Transfers dense
   local-dual row approximation through the supporting development's `RangeReduction.mem_closure_attainsNorm_of_dense_rows`
   (applied to `T.codRestrict (LinearMap.range T)`) to prove that EVERY finite-rank bounded linear
   operator `T : E →L[ℝ] Y` from ANY closed subspace `E` of `c₀(Γ, ℝ)` into ANY real normed space
   `Y` is an operator-norm limit of norm-attaining finite-rank operators `S : E →L[ℝ] Y` whose
   range is contained in `LinearMap.range T`.

-/

@[expose] public section

namespace FiniteRankC0Subspaces.KLMW313FiniteRank

open Filter Metric Set Topology
open scoped RealInnerProductSpace Topology
open FiniteRankC0Subspaces
open FiniteRankC0Subspaces.AngularPrices
open FiniteRankC0Subspaces.BishopPhelps
open FiniteRankC0Subspaces.GaussianMoments
open FiniteRankC0Subspaces.GaussianSlopeLimit
open FiniteRankC0Subspaces.HighDimContact
open FiniteRankC0Subspaces.LocalDual
open FiniteRankC0Subspaces.LocalGaussian
open FiniteRankC0Subspaces.RangeReduction

/-! ### Part 1: Recovering the prescribed radius `r / 2` and local criterion (the core construction) -/

/-- **the core construction (Equation `(13)`):**
For `0 < d`, `f : X*` (`‖f‖ = 1`), `T : ℝ^d →L[ℝ] X*`, `r > 0`, `∀ ‖t‖ ≤ r, ‖f + T t‖ ≤ √(1 + ‖t‖²)`,
`1 < A < B`, and `τ > 0`, there exist `U : X*`, `D₀ : ℝ`, `Q : ℝ^d →L[ℝ] X*`, `k : ℝ^d`, `y : X`
such that:
- `‖U - f‖ < τ`, `|D₀ - 1| < τ`, `‖Q - T‖ < τ`, `‖k‖ < τ`,
- `D₀ = ‖U‖`, `‖y‖ ≤ 1`, `U y = D₀`, `∀ v, Q v y = ⟪v, k⟫`,
- `∀ h : ℝ^d, ‖h‖ ≤ r / 2 → ‖U + Q h‖ ≤ D₀ + ⟪k, h⟫ + B * ‖h‖² / 2`. -/
theorem exists_unweighted_quadratic_attaining {Γ X : Type*} {d : ℕ} [DecidableEq Γ]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (j : X →ₗᵢ[ℝ] lp (fun _ : Γ => ℝ) ⊤)
    (hj : ∀ x : X, Tendsto (fun γ : Γ => j x γ) cofinite (𝓝 (0 : ℝ)))
    (hd : 0 < d)
    (f : X →L[ℝ] ℝ) (T : EuclideanSpace ℝ (Fin d) →L[ℝ] (X →L[ℝ] ℝ))
    (hf1 : ‖f‖ = 1) {r A B τ : ℝ} (hr : 0 < r)
    (hlines : ∀ t : EuclideanSpace ℝ (Fin d), ‖t‖ ≤ r → ‖f + T t‖ ≤ Real.sqrt (1 + ‖t‖ ^ 2))
    (hA : 1 < A) (hAB : A < B) (hτ : 0 < τ) :
    ∃ (U : X →L[ℝ] ℝ) (D₀ : ℝ) (Q : EuclideanSpace ℝ (Fin d) →L[ℝ] (X →L[ℝ] ℝ))
      (k : EuclideanSpace ℝ (Fin d)) (y : X),
      ‖U - f‖ < τ ∧ |D₀ - 1| < τ ∧ ‖Q - T‖ < τ ∧ ‖k‖ < τ ∧
      D₀ = ‖U‖ ∧ ‖y‖ ≤ 1 ∧ U y = D₀ ∧ (∀ v, Q v y = ⟪v, k⟫) ∧
      ∀ h : EuclideanSpace ℝ (Fin d), ‖h‖ ≤ r / 2 →
        ‖U + Q h‖ ≤ D₀ + ⟪k, h⟫ + B * ‖h‖ ^ 2 / 2 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hCpos : 0 < gaussDimConst d := gaussDimConst_pos d
  have hApos : 0 < A := by linarith
  set l : ℝ := A / (512 * (d : ℝ) * (gaussDimConst d) ^ 2)
  have hl_pos : 0 < l := by dsimp only [l]; positivity
  have hbudget : 512 * (d : ℝ) * (gaussDimConst d) ^ 2 * l = A := by
    dsimp only [l]; field_simp [hd_pos.ne', hCpos.ne']
  -- Step 1 (the core construction): two-scale subspace `(R, m, a₀)` within `τ / 2`
  obtain ⟨R, m, a₀, ha₀_pos, ha₀_lt, hRf, hR1, hm_lt, houter, hinner⟩ :=
    exists_two_scale_subspace hd j hj f T hf1 hr hlines hA hl_pos (half_pos hτ)
  have ha₀_half : a₀ ≤ 1 / 2 := by
    have h1 : a₀ < 1 / 8 := ha₀_lt.trans_le (min_le_left _ _)
    linarith
  -- Step 2 (the core construction): obtain fixed `s₀ ∈ (0, 1]` independent of `ε`, then pick `ε`
  obtain ⟨s₀, hs₀_pos, _, hlimit⟩ :=
    exists_unweighted_attaining_limit j hj hd R T m ha₀_pos ha₀_half hl_pos hApos hbudget hinner
  set a₁ : ℝ := min (r / 2) (Real.sqrt s₀ / gaussDimConst d)
  have ha₁_pos : 0 < a₁ := lt_min (half_pos hr) (div_pos (Real.sqrt_pos.mpr hs₀_pos) hCpos)
  set ε : ℝ := min (τ / 2) ((B - A) * a₁ ^ 2 / (4 * (1 + r / 2)))
  have hε_pos : 0 < ε := lt_min (half_pos hτ) (div_pos (by nlinarith [sq_pos_of_pos ha₁_pos]) (by positivity))
  obtain ⟨U, D₀, Q, k, y, hUR, hD₀R, hQT, hkm, hD₀_eq, hy_norm, hy_att, hQy, hquad_inner⟩ :=
    hlimit ε hε_pos
  have hε_half : ε ≤ τ / 2 := min_le_left _ _
  have hε_gap : ε ≤ (B - A) * a₁ ^ 2 / (4 * (1 + r / 2)) := min_le_right _ _
  have hUf : ‖U - f‖ < τ := by
    have htri : ‖U - f‖ ≤ ‖U - R‖ + ‖R - f‖ := by
      have : U - f = (U - R) + (R - f) := by abel
      rw [this]; exact norm_add_le _ _
    linarith
  have hD₀_1 : |D₀ - 1| < τ := by
    have htri : |D₀ - 1| ≤ |D₀ - ‖R‖| + |‖R‖ - 1| := abs_sub_le _ _ _
    linarith
  have hQT_lt : ‖Q - T‖ < τ := hQT.trans_le (by linarith)
  have hk_lt : ‖k‖ < τ := by
    have htri : ‖k‖ ≤ ‖k - m‖ + ‖m‖ := by
      have : k = (k - m) + m := by abel
      conv_lhs => rw [this]
      exact norm_add_le (k - m) m
    linarith
  refine ⟨U, D₀, Q, k, y, hUf, hD₀_1, hQT_lt, hk_lt, hD₀_eq, hy_norm, hy_att, hQy, fun h hh => ?_⟩
  by_cases hh_in : ‖h‖ ≤ a₁
  · have h1 := hquad_inner h (hh_in.trans (min_le_right _ _))
    have h2 : A * ‖h‖ ^ 2 / 2 ≤ B * ‖h‖ ^ 2 / 2 := by
      nlinarith [sq_nonneg ‖h‖]
    linarith
  · push Not at hh_in
    have h1 := houter h hh
    have hnorm_cmp : ‖U + Q h‖ ≤ ‖R + T h‖ + ‖U - R‖ + ‖Q - T‖ * ‖h‖ := by
      have hrew : U + Q h = (R + T h) + ((U - R) + (Q - T) h) := by
        simp only [sub_apply]; abel
      rw [hrew]
      have h1 := norm_add_le (R + T h) ((U - R) + (Q - T) h)
      have h2 := norm_add_le (U - R) ((Q - T) h)
      have h3 := (Q - T).le_opNorm h
      linarith
    have hinner_cmp : ⟪m, h⟫ ≤ ⟪k, h⟫ + ‖k - m‖ * ‖h‖ := by
      have : ⟪m, h⟫ - ⟪k, h⟫ = ⟪m - k, h⟫ := (inner_sub_left m k h).symm
      have hcs : |⟪m - k, h⟫| ≤ ‖m - k‖ * ‖h‖ := abs_real_inner_le_norm _ _
      rw [norm_sub_rev] at hcs
      linarith [le_abs_self ⟪m - k, h⟫]
    have hR_le : ‖R‖ ≤ D₀ + |D₀ - ‖R‖| := by
      rw [abs_sub_comm]; linarith [le_abs_self (‖R‖ - D₀)]
    have herr_sum : ‖U - R‖ + |D₀ - ‖R‖| + (r / 2) * (‖Q - T‖ + ‖k - m‖) < (B - A) * a₁ ^ 2 / 2 := by
      have hmul : (1 + r / 2) * (2 * ε) ≤ (B - A) * a₁ ^ 2 / 2 := by
        have hpos : 0 < 1 + r / 2 := by positivity
        have h1 := mul_le_mul_of_nonneg_left hε_gap (show 0 ≤ 2 * (1 + r / 2) by positivity)
        have hcancel : 2 * (1 + r / 2) * ((B - A) * a₁ ^ 2 / (4 * (1 + r / 2))) =
            (B - A) * a₁ ^ 2 / 2 := by field_simp [hpos.ne']; ring
        linarith
      have hQT_r : (r / 2) * (‖Q - T‖ + ‖k - m‖) < (r / 2) * (2 * ε) :=
        mul_lt_mul_of_pos_left (by linarith) (half_pos hr)
      linarith
    have hhh_r : (‖Q - T‖ + ‖k - m‖) * ‖h‖ ≤ (r / 2) * (‖Q - T‖ + ‖k - m‖) := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right hh
        (add_nonneg (ContinuousLinearMap.opNorm_nonneg (Q - T)) (norm_nonneg (k - m)))
    have ha1_sq : (B - A) * a₁ ^ 2 / 2 ≤ (B - A) * ‖h‖ ^ 2 / 2 := by
      have hsq : a₁ ^ 2 ≤ ‖h‖ ^ 2 := pow_le_pow_left₀ ha₁_pos.le hh_in.le 2
      nlinarith
    linarith

/-- Sequential closure criterion on `LocalDual.Rows X d` (diamond-free for product topology). -/
theorem mem_closure_rows_of_approx {X : Type*} {d : ℕ}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {S : Set (LocalDual.Rows X d)} {a : LocalDual.Rows X d}
    (h : ∀ ε : ℝ, 0 < ε → ∃ b ∈ S, ‖a.1 - b.1‖ < ε ∧ ‖a.2 - b.2‖ < ε) :
    a ∈ closure S := by
  have hseq : ∀ n : ℕ, ∃ b ∈ S, ‖a.1 - b.1‖ < 1 / ((n : ℝ) + 1) ∧
      ‖a.2 - b.2‖ < 1 / ((n : ℝ) + 1) :=
    fun n => h (1 / ((n : ℝ) + 1)) (by positivity)
  choose b hbS hb1 hb2 using hseq
  have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have ht1 : Tendsto (fun n => (b n).1) atTop (𝓝 a.1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) h0
    rw [norm_sub_rev]; exact (hb1 n).le
  have ht2 : Tendsto (fun n => (b n).2) atTop (𝓝 a.2) := by
    have hcomp : ∀ i : Fin d,
        Tendsto (fun n => (b n).2 (EuclideanSpace.single i (1 : ℝ))) atTop
          (𝓝 (a.2 (EuclideanSpace.single i (1 : ℝ)))) := by
      intro i
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) h0
      have h1 : ‖a.2 (EuclideanSpace.single i (1 : ℝ)) -
          (b n).2 (EuclideanSpace.single i (1 : ℝ))‖ ≤
          ‖a.2 - (b n).2‖ * ‖EuclideanSpace.single i (1 : ℝ)‖ := (a.2 - (b n).2).le_opNorm _
      have he1 : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by
        rw [EuclideanSpace.norm_eq]; simp
      rw [he1, mul_one, norm_sub_rev] at h1
      exact h1.trans (hb2 n).le
    have hdecomp : ∀ (T : LocalDual.Coeff d →L[ℝ] (X →L[ℝ] ℝ)),
        T = ∑ i : Fin d,
          (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).smulRight
            (T (EuclideanSpace.single i (1 : ℝ))) := by
      intro T
      ext v x
      have hv : v = ∑ i : Fin d, v i • EuclideanSpace.single i (1 : ℝ) := by
        simpa [EuclideanSpace.basisFun_apply] using
          ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v).symm
      conv_lhs => rw [hv]
      rw [map_sum, FunLike.coe_sum, Finset.sum_apply,
        FunLike.coe_sum, Finset.sum_apply, FunLike.coe_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_apply, smul_eq_mul, ContinuousLinearMap.smulRight_apply,
        smul_apply, smul_eq_mul, innerSL_apply_apply]
      have hvi : ⟪EuclideanSpace.single i (1 : ℝ), v⟫ = v i := by
        rw [EuclideanSpace.inner_single_left]; simp
      rw [hvi]
    have hsum : Tendsto (fun n => ∑ i : Fin d,
        (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).smulRight
          ((b n).2 (EuclideanSpace.single i (1 : ℝ)))) atTop
        (𝓝 (∑ i : Fin d,
          (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).smulRight
            (a.2 (EuclideanSpace.single i (1 : ℝ))))) := by
      have : IsTopologicalAddGroup (X →L[ℝ] ℝ) := ContinuousLinearMap.isTopologicalAddGroup
      have : ContinuousAdd (LocalDual.Coeff d →L[ℝ] (X →L[ℝ] ℝ)) :=
        ContinuousLinearMap.isTopologicalAddGroup.toContinuousAdd
      refine tendsto_finsetSum Finset.univ fun i _ => ?_
      exact ((ContinuousLinearMap.smulRightL ℝ (LocalDual.Coeff d) (X →L[ℝ] ℝ)
        (innerSL ℝ (EuclideanSpace.single i (1 : ℝ)))).continuous.tendsto _).comp (hcomp i)
    have hfun : (fun n => (b n).2) = fun n => ∑ i : Fin d,
        (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).smulRight
          ((b n).2 (EuclideanSpace.single i (1 : ℝ))) := funext fun n => hdecomp (b n).2
    rw [hfun, hdecomp a.2]
    exact hsum
  exact mem_closure_of_tendsto (ht1.prodMk_nhds ht2) (Eventually.of_forall hbS)

/-- **the core construction (Local criterion for shrunk rows):**
For `0 < d`, `r > 0`, `Cap r a`, and `b ∈ (0, 1)`, there exists `s > 0` such that
`LocalDual.shrink a b ∈ closure (LocalDual.Attaining s)`. -/
theorem shrink_mem_closure_attaining {Γ X : Type*} {d : ℕ} [DecidableEq Γ]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (j : X →ₗᵢ[ℝ] lp (fun _ : Γ => ℝ) ⊤)
    (hj : ∀ x : X, Tendsto (fun γ : Γ => j x γ) cofinite (𝓝 (0 : ℝ)))
    (hd : 0 < d) {r b : ℝ} (hr : 0 < r) (hb : b ∈ Set.Ioo (0 : ℝ) 1)
    {a : LocalDual.Rows X d} (ha : LocalDual.Cap r a) :
    ∃ s : ℝ, 0 < s ∧ LocalDual.shrink a b ∈ closure (LocalDual.Attaining s) := by
  have hb0 : 0 < b := hb.1
  have hb1 : b < 1 := hb.2
  have hb2_pos : 0 < b ^ 2 := sq_pos_of_pos hb0
  have hb2_lt1 : b ^ 2 < 1 := by nlinarith
  have hbinv2 : 1 < (b ^ 2)⁻¹ := (one_lt_inv₀ hb2_pos).mpr hb2_lt1
  set B : ℝ := (1 + (b ^ 2)⁻¹) / 2
  set A : ℝ := (1 + B) / 2
  have hA1 : 1 < A := by dsimp only [A, B]; linarith
  have hAB : A < B := by dsimp only [A, B]; linarith
  have hBb2_lt1 : B * b ^ 2 < 1 := by
    have : B * b ^ 2 = (b ^ 2 + 1) / 2 := by dsimp only [B]; field_simp [hb2_pos.ne']
    linarith
  set c : ℝ := (B * b ^ 2 + 1) / 2
  have hc_gt : B * b ^ 2 < c := by dsimp only [c]; linarith
  have hc_lt1 : c < 1 := by dsimp only [c]; linarith
  have hc_pos : 0 < c := by
    have : 0 < B * b ^ 2 := mul_pos (by linarith) hb2_pos
    dsimp only [c]; linarith
  set s : ℝ := min (r / (4 * b)) (min 1 (2 * (1 - c) / c ^ 2))
  have hs_pos : 0 < s := lt_min (by positivity) (lt_min zero_lt_one (by positivity))
  have hsb_le : b * s ≤ r / 4 := by
    have h1 : s ≤ r / (4 * b) := min_le_left _ _
    have h2 := mul_le_mul_of_nonneg_left h1 hb0.le
    have hcancel : b * (r / (4 * b)) = r / 4 := by field_simp [hb0.ne']
    linarith
  have hdisk_s : c + c ^ 2 * s ^ 2 / 4 ≤ 1 := by
    have hs1 : s ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
    have hs2 : s ≤ 2 * (1 - c) / c ^ 2 := (min_le_right _ _).trans (min_le_right _ _)
    have hsq_le : s ^ 2 ≤ s := by nlinarith
    have hmul : c ^ 2 * s ≤ 2 * (1 - c) := by
      have h' := mul_le_mul_of_nonneg_left hs2 (sq_nonneg c)
      have hcancel : c ^ 2 * (2 * (1 - c) / c ^ 2) = 2 * (1 - c) := by field_simp [hc_pos.ne']
      linarith
    nlinarith
  have hlines : ∀ t : EuclideanSpace ℝ (Fin d), ‖t‖ ≤ r → ‖a.1 + a.2 t‖ ≤ Real.sqrt (1 + ‖t‖ ^ 2) :=
    fun t ht => Real.le_sqrt_of_sq_le (ha.2 t ht)
  refine ⟨s, hs_pos, mem_closure_rows_of_approx fun ε hε => ?_⟩
  -- Choose `τ > 0` small enough for approximation `< ε` AND inner disk condition on `‖v‖ ≤ s`
  set τ : ℝ := min (min (1 / 4) (1 / (4 * (b * s + 1))))
    (min (ε / 4) ((c - B * b ^ 2) / (4 * (B * b ^ 2 + c + 1) * (b * s + 1))))
  have hτ_pos : 0 < τ :=
    lt_min (lt_min (by norm_num) (by positivity))
      (lt_min (by positivity) (div_pos (by linarith) (by positivity)))
  obtain ⟨U, D₀, Q, k, y, hUf, hD₀_1, hQT, hk_lt, hD₀_eq, hy_norm, hy_att, hQy, hquad⟩ :=
    exists_unweighted_quadratic_attaining j hj hd a.1 a.2 ha.1 hr hlines hA1 hAB hτ_pos
  have hτ_q : τ ≤ 1 / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hτ_bs : τ ≤ 1 / (4 * (b * s + 1)) := (min_le_left _ _).trans (min_le_right _ _)
  have hτ_ε : τ ≤ ε / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hτ_c : τ ≤ (c - B * b ^ 2) / (4 * (B * b ^ 2 + c + 1) * (b * s + 1)) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hD₀_pos : 0 < D₀ := by linarith [(abs_lt.mp hD₀_1).1]
  have hD₀_le : D₀ < 5 / 4 := by linarith [(abs_lt.mp hD₀_1).2]
  -- Define centered rows `U₁ = D₀⁻¹ • U`, `U₂ v = b • (Q v - ⟪k, v⟫ • U₁)`
  let U₁ : X →L[ℝ] ℝ := D₀⁻¹ • U
  let U₂ : LocalDual.Coeff d →L[ℝ] (X →L[ℝ] ℝ) :=
    b • (Q - (innerSL ℝ k).smulRight U₁)
  have hU₁_norm : ‖U₁‖ = 1 := by
    dsimp only [U₁]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hD₀_pos.le), ← hD₀_eq,
      inv_mul_cancel₀ hD₀_pos.ne']
  have hU₁_y : U₁ y = 1 := by
    dsimp only [U₁]
    rw [smul_apply, smul_eq_mul, hy_att, inv_mul_cancel₀ hD₀_pos.ne']
  -- Check `LocalDual.Cap s (U₁, U₂)` via `LocalGaussian.centered` + `AngularPrices.disk`
  have hcap_s : LocalDual.Cap s (U₁, U₂) := by
    refine ⟨hU₁_norm, fun v hv => ?_⟩
    set D : ℝ := 1 - b * ⟪k, v⟫
    have hD_err : |b * ⟪k, v⟫| ≤ 1 / 4 := by
      rw [abs_mul, abs_of_pos hb0]
      have hcs : |⟪k, v⟫| ≤ ‖k‖ * ‖v‖ := abs_real_inner_le_norm k v
      have h1 : b * |⟪k, v⟫| ≤ (b * s) * τ := by
        calc b * |⟪k, v⟫| ≤ b * (‖k‖ * ‖v‖) := mul_le_mul_of_nonneg_left hcs hb0.le
          _ ≤ b * (τ * s) := mul_le_mul_of_nonneg_left
                (mul_le_mul hk_lt.le hv (norm_nonneg v) hτ_pos.le) hb0.le
          _ = (b * s) * τ := by ring
      have h2 : (b * s) * τ ≤ (b * s + 1) * (1 / (4 * (b * s + 1))) :=
        mul_le_mul (by linarith) hτ_bs hτ_pos.le (by positivity)
      have hcancel : (b * s + 1) * (1 / (4 * (b * s + 1))) = 1 / 4 := by
        field_simp [show b * s + 1 ≠ 0 by positivity]
      linarith
    have hD_ge : 3 / 4 ≤ D := by dsimp only [D]; linarith [(abs_le.mp hD_err).2]
    have hD_pos : 0 < D := by linarith
    set h : EuclideanSpace ℝ (Fin d) := (b * D₀ / D) • v
    have hh_norm : ‖h‖ = b * D₀ / D * ‖v‖ := by
      dsimp only [h]; rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have hh_le_r2 : ‖h‖ ≤ r / 2 := by
      rw [hh_norm]
      have hD₀_D : D₀ / D ≤ 2 := by
        rw [div_le_iff₀ hD_pos]; linarith
      calc b * D₀ / D * ‖v‖ = (D₀ / D) * (b * ‖v‖) := by ring
        _ ≤ 2 * (b * s) := mul_le_mul hD₀_D (mul_le_mul_of_nonneg_left hv hb0.le) (by positivity) zero_le_two
        _ ≤ 2 * (r / 4) := by linarith
        _ = r / 2 := by ring
    -- Exact algebraic identity `U₁ + U₂ v = (D / D₀) • (U + Q h)`
    have hcomb_eq : U₁ + U₂ v = (D / D₀) • (U + Q h) := by
      have hU2v : U₂ v = b • Q v - (b * ⟪k, v⟫ / D₀) • U := by
        ext x
        simp only [U₂, U₁, smul_apply, sub_apply, ContinuousLinearMap.smulRight_apply,
          innerSL_apply_apply, smul_eq_mul]
        ring
      have hQh : Q h = (b * D₀ / D) • Q v := map_smul Q _ v
      rw [hU2v, hQh, smul_add, smul_smul]
      have h1 : D / D₀ * (b * D₀ / D) = b := by field_simp [hD₀_pos.ne', hD_pos.ne']
      rw [h1]
      dsimp only [U₁, D]
      ext x
      simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]
      field_simp [hD₀_pos.ne']; ring
    have hnorm_eq : ‖U₁ + U₂ v‖ = (D / D₀) * ‖U + Q h‖ := by
      rw [hcomb_eq, norm_smul, Real.norm_of_nonneg (div_nonneg hD_pos.le hD₀_pos.le)]
    have hquad_h := hquad h hh_le_r2
    have hkh : ⟪k, h⟫ = (b * D₀ / D) * ⟪k, v⟫ := by
      dsimp only [h]; rw [inner_smul_right]
    -- Apply `LocalGaussian.centered` using `v_s = ‖v‖` and effective `k_s`
    have hnorm_le_c : ‖U₁ + U₂ v‖ ≤ 1 + c * ‖v‖ ^ 2 / 2 := by
      have hBb2_D : B * b ^ 2 * D₀ / D ≤ c := by
        rw [div_le_iff₀ hD_pos]
        have hD₀_upper : D₀ ≤ 1 + τ := by linarith [(abs_lt.mp hD₀_1).2]
        have hD_lower : 1 - (b * s + 1) * τ ≤ D := by
          dsimp only [D]
          have hcs : |⟪k, v⟫| ≤ τ * s :=
            (abs_real_inner_le_norm k v).trans (mul_le_mul hk_lt.le hv (norm_nonneg v) hτ_pos.le)
          have h1 : b * ⟪k, v⟫ ≤ (b * s) * τ := by
            have := mul_le_mul_of_nonneg_left ((abs_le.mp hcs).2) hb0.le; linarith
          linarith [show (b * s) * τ ≤ (b * s + 1) * τ by nlinarith]
        have hstep : B * b ^ 2 * (1 + τ) ≤ c * (1 - (b * s + 1) * τ) := by
          have hmul : (B * b ^ 2 + c * (b * s + 1)) * τ ≤ c - B * b ^ 2 := by
            have hbs0 : 0 ≤ b * s := mul_nonneg hb0.le hs_pos.le
            have hB0 : 0 ≤ B * b ^ 2 := mul_nonneg (by linarith only [hA1, hAB]) hb2_pos.le
            have h1 : B * b ^ 2 + c * (b * s + 1) ≤ (B * b ^ 2 + c + 1) * (b * s + 1) := by
              nlinarith only [hbs0, hB0]
            have h2 := mul_le_mul h1 hτ_c hτ_pos.le (by positivity)
            have hcancel : (B * b ^ 2 + c + 1) * (b * s + 1) *
                ((c - B * b ^ 2) / (4 * (B * b ^ 2 + c + 1) * (b * s + 1))) =
                (c - B * b ^ 2) / 4 := by
              field_simp [show B * b ^ 2 + c + 1 ≠ 0 by positivity, show b * s + 1 ≠ 0 by positivity]
            linarith only [h2, hcancel, hc_gt]
          linarith only [hmul]
        have hleft : B * b ^ 2 * D₀ ≤ B * b ^ 2 * (1 + τ) :=
          mul_le_mul_of_nonneg_left hD₀_upper (by positivity)
        have hright : c * (1 - (b * s + 1) * τ) ≤ c * D :=
          mul_le_mul_of_nonneg_left hD_lower hc_pos.le
        linarith
      by_cases hv0 : v = 0
      · subst hv0; simp [hU₁_norm]
      have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      set k_eff : ℝ := ⟪k, v⟫ / ‖v‖
      have hD_eff : D = 1 - b * ‖v‖ * k_eff := by
        dsimp only [D, k_eff]; field_simp [hv_pos.ne']
      have hquad_eff : ‖U + Q h‖ ≤ D₀ + k_eff * ‖h‖ + B * ‖h‖ ^ 2 / 2 := by
        have hke : k_eff * ‖h‖ = ⟪k, h⟫ := by
          rw [hh_norm, hkh]; dsimp only [k_eff]; field_simp [hv_pos.ne']
        linarith
      have hcent := LocalGaussian.centered ‖v‖ b k_eff D₀ B ‖h‖ D ‖U + Q h‖
        hD_pos hD₀_pos hD_eff (by rw [hh_norm]; ring) hquad_eff
      rw [← hnorm_eq] at hcent
      have h2 : B * b ^ 2 * D₀ / D * ‖v‖ ^ 2 / 2 ≤ c * ‖v‖ ^ 2 / 2 := by
        have := mul_le_mul_of_nonneg_right hBb2_D (show 0 ≤ ‖v‖ ^ 2 / 2 by positivity)
        linarith
      linarith
    have hdisk : (1 + c * ‖v‖ ^ 2 / 2) ^ 2 ≤ 1 + ‖v‖ ^ 2 :=
      AngularPrices.disk c ‖v‖ (by
        have hsq : ‖v‖ ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (norm_nonneg v) hv 2
        nlinarith only [hdisk_s, hsq, sq_nonneg c])
    exact (pow_le_pow_left₀ (norm_nonneg _) hnorm_le_c 2).trans hdisk
  -- Distance `‖a.1 - U₁‖ < ε` and `‖b • a.2 - U₂‖ < ε`
  refine ⟨(U₁, U₂), ⟨hcap_s, y, hy_norm, hU₁_y⟩, ?_, ?_⟩
  · dsimp only [LocalDual.shrink]
    rw [norm_sub_rev]
    have heq : U₁ - a.1 = (D₀⁻¹ - 1) • U + (U - a.1) := by dsimp only [U₁]; module
    rw [heq]
    have htri := norm_add_le ((D₀⁻¹ - 1) • U) (U - a.1)
    have h2 : ‖(D₀⁻¹ - 1) • U‖ = |D₀ - 1| := by
      rw [norm_smul, Real.norm_eq_abs, ← hD₀_eq]
      have hmul : (D₀⁻¹ - 1) * D₀ = 1 - D₀ := by field_simp [hD₀_pos.ne']
      calc |D₀⁻¹ - 1| * D₀ = |D₀⁻¹ - 1| * |D₀| := by rw [abs_of_pos hD₀_pos]
        _ = |(D₀⁻¹ - 1) * D₀| := (abs_mul _ _).symm
        _ = |1 - D₀| := by rw [hmul]
        _ = |D₀ - 1| := abs_sub_comm 1 D₀
    linarith
  · dsimp only [LocalDual.shrink]
    have hbound : ‖b • a.2 - U₂‖ ≤ b * (‖Q - a.2‖ + ‖k‖) :=
      ContinuousLinearMap.opNorm_le_bound _
        (mul_nonneg hb0.le (add_nonneg (ContinuousLinearMap.opNorm_nonneg _) (norm_nonneg k)))
        fun v => by
          have heq : (b • a.2 - U₂) v = -(b • ((Q - a.2) v) - (b * ⟪k, v⟫) • U₁) := by
            ext x
            simp only [U₂, sub_apply, smul_apply, neg_apply, ContinuousLinearMap.smulRight_apply,
              innerSL_apply_apply, smul_eq_mul]
            ring
          rw [heq, norm_neg]
          have htri := norm_sub_le (b • ((Q - a.2) v)) ((b * ⟪k, v⟫) • U₁)
          have h1 : ‖b • ((Q - a.2) v)‖ ≤ b * ‖Q - a.2‖ * ‖v‖ := by
            rw [norm_smul, Real.norm_of_nonneg hb0.le, mul_assoc]
            exact mul_le_mul_of_nonneg_left ((Q - a.2).le_opNorm v) hb0.le
          have h2 : ‖(b * ⟪k, v⟫) • U₁‖ ≤ b * ‖k‖ * ‖v‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hb0, hU₁_norm, mul_one, mul_assoc]
            exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm k v) hb0.le
          linarith only [htri, h1, h2]
    nlinarith only [hbound, hQT, hk_lt, hτ_ε, hb0, hb1, hε]

/-- **Full-radius local dual row density for ALL `d : ℕ` on any closed subspace of `c₀(Γ, ℝ)`:**
Every capped row system `a : LocalDual.Rows X d` (`r > 0`) lies in `closure (LocalDual.Attaining r)`. -/
theorem klmw313_rows_closure {Γ X : Type*} {d : ℕ}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (j : X →ₗᵢ[ℝ] lp (fun _ : Γ => ℝ) ⊤)
    (hj : ∀ x : X, Tendsto (fun γ : Γ => j x γ) cofinite (𝓝 (0 : ℝ)))
    {r : ℝ} (hr : 0 < r) {a : LocalDual.Rows X d} (ha : LocalDual.Cap r a) :
    a ∈ closure (LocalDual.Attaining r) := by
  classical
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · -- Base case `d = 0`: `Coeff 0` is trivial (`t = 0`), directly from `BishopPhelps`
    refine mem_closure_rows_of_approx fun ε hε => ?_
    obtain ⟨h, z, hh1, hz1, hhz, hhf⟩ := BishopPhelps.exists_unit_attainsNorm_near a.1 ha.1 hε
    refine ⟨(h, 0), ⟨⟨hh1, fun t _ => ?_⟩, z, hz1, hhz⟩, ?_, ?_⟩
    · simp [hh1]
    · rw [norm_sub_rev]; exact hhf
    · dsimp only
      have h0 : a.2 - 0 = 0 := by ext t x; rw [show t = 0 from Subsingleton.elim t 0]; simp
      rw [h0, ContinuousLinearMap.opNorm_zero]; exact hε
  · exact LocalDual.recover_pair ha fun b hb =>
      shrink_mem_closure_attaining j hj hd hr hb ha

/-! ### Part 2: Full KLMW Problem 3.13 for arbitrary finite-rank operators (the core construction) -/

/-- **Full KLMW Problem 3.13 (same-range form, `lp ⊤` embedding):**
For every index set `Γ`, every real Banach space `X` linearly isometric to a subspace of
`c₀(Γ, ℝ)`, every real normed space `Y`, and every finite-rank bounded linear operator
`T : X →L[ℝ] Y`, `T` is an operator-norm limit of norm-attaining finite-rank operators
`S : X →L[ℝ] Y` with `LinearMap.range S.toLinearMap ≤ LinearMap.range T.toLinearMap`. -/
theorem klmw313_finiteRank_sameRange_lp {Γ X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (j : X →ₗᵢ[ℝ] lp (fun _ : Γ => ℝ) ⊤)
    (hj : ∀ x : X, Tendsto (fun γ : Γ => j x γ) cofinite (𝓝 (0 : ℝ)))
    (T : X →L[ℝ] Y) (hT : IsFiniteRank T) :
    T ∈ closure {S : X →L[ℝ] Y |
      LinearMap.range S.toLinearMap ≤ LinearMap.range T.toLinearMap ∧
      IsFiniteRank S ∧ AttainsNorm S} := by
  let V : Submodule ℝ Y := LinearMap.range T.toLinearMap
  have : FiniteDimensional ℝ V := hT
  let T_V : X →L[ℝ] V := T.codRestrict V fun x => ⟨x, rfl⟩
  have hTV_fr : IsFiniteRank T_V := FiniteDimensional.of_injective
    (Submodule.inclusion (le_top : LinearMap.range T_V.toLinearMap ≤ ⊤))
    (Submodule.inclusion_injective _)
  have hcl_V : T_V ∈ closure {R : X →L[ℝ] V | IsFiniteRank R ∧ AttainsNorm R} :=
    RangeReduction.mem_closure_attainsNorm_of_dense_rows (⊤ : Submodule ℝ (X →L[ℝ] ℝ))
      (fun f _ hε => ⟨f, trivial, by simpa using hε⟩)
      (fun _ _ _ _ hr _ _ hcap => klmw313_rows_closure j hj hr hcap) T_V hTV_fr
  have hcont : Continuous (fun R : X →L[ℝ] V => V.subtypeL.comp R) :=
    (ContinuousLinearMap.compL ℝ X V Y V.subtypeL).continuous
  have hmaps : Set.MapsTo (fun R : X →L[ℝ] V => V.subtypeL.comp R)
      {R : X →L[ℝ] V | IsFiniteRank R ∧ AttainsNorm R}
      {S : X →L[ℝ] Y |
        LinearMap.range S.toLinearMap ≤ LinearMap.range T.toLinearMap ∧
        IsFiniteRank S ∧ AttainsNorm S} := by
    rintro R ⟨_, hR_att⟩
    let S : X →L[ℝ] Y := V.subtypeL.comp R
    have hS_range : LinearMap.range S.toLinearMap ≤ V := by
      rintro _ ⟨x, rfl⟩; exact (R x).2
    have hS_fr : IsFiniteRank S :=
      FiniteDimensional.of_injective (Submodule.inclusion hS_range)
        (Submodule.inclusion_injective hS_range)
    have hS_norm : ‖S‖ = ‖R‖ := by
      apply le_antisymm
      · exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg R) fun x => R.le_opNorm x
      · exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg S) fun x => S.le_opNorm x
    have hS_att : AttainsNorm S := by
      obtain ⟨x, hx1, hRx⟩ := hR_att
      exact ⟨x, hx1, by rw [hS_norm]; exact hRx⟩
    exact ⟨hS_range, hS_fr, hS_att⟩
  have hT_eq : V.subtypeL.comp T_V = T := by ext x; rfl
  rw [← hT_eq]
  exact map_mem_closure hcont hcl_V hmaps

/-- **Full KLMW Problem 3.13 (`lp ⊤` embedding form):**
For every index set `Γ`, every real Banach space `X` linearly isometric to a subspace of
`c₀(Γ, ℝ)`, every real normed space `Y`, and every finite-rank `T : X →L[ℝ] Y`,
`T ∈ closure {S : X →L[ℝ] Y | IsFiniteRank S ∧ AttainsNorm S}`. -/
theorem klmw313_finiteRank_lp {Γ X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (j : X →ₗᵢ[ℝ] lp (fun _ : Γ => ℝ) ⊤)
    (hj : ∀ x : X, Tendsto (fun γ : Γ => j x γ) cofinite (𝓝 (0 : ℝ)))
    (T : X →L[ℝ] Y) (hT : IsFiniteRank T) :
    T ∈ closure {S : X →L[ℝ] Y | IsFiniteRank S ∧ AttainsNorm S} :=
  closure_mono (fun _ h => h.2) (klmw313_finiteRank_sameRange_lp j hj T hT)

/-- **Full KLMW Problem 3.13 (single-level closed subspace form, diamond-free):**
For every index set `Γ`, every closed linear subspace `X : Submodule ℝ (lp (fun _ : Γ => ℝ) ⊤)`
contained in `c₀(Γ, ℝ)`, every real normed space `Y`, and every finite-rank `T : X →L[ℝ] Y`,
`T` is an operator-norm limit of norm-attaining finite-rank operators `S : X →L[ℝ] Y` with
`LinearMap.range S.toLinearMap ≤ LinearMap.range T.toLinearMap`. -/
theorem klmw313_finiteRank_submodule_lp {Γ Y : Type*}
    (X : Submodule ℝ (lp (fun _ : Γ => ℝ) ⊤)) [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hX : ∀ x : X, Tendsto (fun γ : Γ => x.1 γ) cofinite (𝓝 (0 : ℝ)))
    (T : X →L[ℝ] Y) (hT : IsFiniteRank T) :
    T ∈ closure {S : X →L[ℝ] Y |
      LinearMap.range S.toLinearMap ≤ LinearMap.range T.toLinearMap ∧
      IsFiniteRank S ∧ AttainsNorm S} :=
  klmw313_finiteRank_sameRange_lp ⟨X.subtype, fun _ => rfl⟩ hX T hT

/-- **KLMW Problem 3.13 Euclidean generalization (`C0Space` isometric form, all `k : ℕ`):**
For every dimension `k : ℕ`, every index set `Γ`, and every real Banach space `E` linearly
isometric to a subspace of `C0Space Γ`, `NA(E, ℓ₂ᵏ)` is dense in `L(E, ℓ₂ᵏ)`. -/
def KLMW313EuclideanC0 : Prop :=
  ∀ (k : ℕ) (Γ E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (_j : E →ₗᵢ[ℝ] C0Space Γ)
    (T : E →L[ℝ] EuclideanSpace ℝ (Fin k)),
    T ∈ closure {S : E →L[ℝ] EuclideanSpace ℝ (Fin k) | AttainsNorm S}

/-- Proof of `KLMW313EuclideanC0` directly from `klmw313_finiteRank_lp`. -/
theorem klmw313_euclidean_c0 : KLMW313EuclideanC0 := by
  intro k Γ E _ _ _ j T
  have hfr : IsFiniteRank T :=
    FiniteDimensional.of_injective
      (Submodule.inclusion (le_top : LinearMap.range T.toLinearMap ≤ ⊤))
      (Submodule.inclusion_injective _)
  exact closure_mono (fun _ h => h.2)
    (klmw313_finiteRank_lp
      ((⟨(c0Submodule Γ).subtype, fun _ => rfl⟩ :
        C0Space Γ →ₗᵢ[ℝ] lp (fun _ : Γ => ℝ) ⊤).comp j)
      (fun x => (j x).2) T hfr)

/-- **Full KLMW (2020) Problem 3.13 (`C0Space` isometric form, arbitrary Banach target `Y`):**
For every index set `Γ`, every real Banach space `E` linearly isometric to a subspace of
`C0Space Γ`, every real Banach space `Y`, and every finite-rank bounded linear
operator `T : E →L[ℝ] Y`, `T` is an operator-norm limit of norm-attaining finite-rank operators
`S : E →L[ℝ] Y` with `LinearMap.range S ≤ LinearMap.range T`. -/
def KLMW313FiniteRankC0 : Prop :=
  ∀ (Γ E Y : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (_j : E →ₗᵢ[ℝ] C0Space Γ)
    (T : E →L[ℝ] Y), IsFiniteRank T →
    T ∈ closure {S : E →L[ℝ] Y |
      LinearMap.range S.toLinearMap ≤ LinearMap.range T.toLinearMap ∧
      IsFiniteRank S ∧ AttainsNorm S}

/-- Proof of `KLMW313FiniteRankC0` directly via `klmw313_finiteRank_sameRange_lp`. -/
theorem klmw313_finiteRank_c0 : KLMW313FiniteRankC0 :=
  fun Γ _ _ _ _ _ _ _ _ j T hT =>
    klmw313_finiteRank_sameRange_lp
      ((⟨(c0Submodule Γ).subtype, fun _ => rfl⟩ :
        C0Space Γ →ₗᵢ[ℝ] lp (fun _ : Γ => ℝ) ⊤).comp j)
      (fun x => (j x).2) T hT

/-- **Full KLMW (2020) Problem 3.13 (`ZeroAtInftyContinuousMap Γ ℝ` isometric form, arbitrary Banach target `Y`):**
For every discrete topological space `Γ`, every real Banach space `E` linearly isometric to a
subspace of `C₀(Γ, ℝ)`, every real Banach space `Y`, and every finite-rank bounded linear operator
`T : E →L[ℝ] Y`, `T` is an operator-norm limit of norm-attaining finite-rank operators
`S : E →L[ℝ] Y` with `LinearMap.range S ≤ LinearMap.range T`. -/
def KLMW313FiniteRankZeroAtInfty : Prop :=
  ∀ (Γ E Y : Type) [TopologicalSpace Γ] [DiscreteTopology Γ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (_j : E →ₗᵢ[ℝ] ZeroAtInftyContinuousMap Γ ℝ)
    (T : E →L[ℝ] Y), IsFiniteRank T →
    T ∈ closure {S : E →L[ℝ] Y |
      LinearMap.range S.toLinearMap ≤ LinearMap.range T.toLinearMap ∧
      IsFiniteRank S ∧ AttainsNorm S}

/-- Proof of `KLMW313FiniteRankZeroAtInfty` directly via `klmw313_finiteRank_sameRange_lp`. -/
theorem klmw313_finiteRank_zeroAtInfty : KLMW313FiniteRankZeroAtInfty := by
  intro Γ E Y _ _ _ _ _ _ _ _ j T hT
  let j_lp : E →ₗᵢ[ℝ] lp (fun _ : Γ => ℝ) ⊤ :=
    { toFun := fun x =>
        ⟨fun γ => j x γ, memℓp_infty ⟨‖j x‖, by
          rintro _ ⟨γ, rfl⟩
          exact BoundedContinuousFunction.norm_coe_le_norm (j x).toBCF γ⟩⟩
      map_add' := fun x y => by ext γ; change j (x + y) γ = j x γ + j y γ; rw [map_add]; rfl
      map_smul' := fun r x => by ext γ; change j (r • x) γ = r * j x γ; rw [map_smul]; rfl
      norm_map' := fun x => by
        rw [← j.norm_map x]
        apply le_antisymm
        · exact lp.norm_le_of_forall_le (norm_nonneg (j x)) fun γ =>
            BoundedContinuousFunction.norm_coe_le_norm (j x).toBCF γ
        · change ‖(j x).toBCF‖ ≤ _
          refine (BoundedContinuousFunction.norm_le (norm_nonneg _)).2 fun γ => ?_
          exact lp.norm_apply_le_norm ENNReal.top_ne_zero
            (⟨fun γ => j x γ, memℓp_infty ⟨‖j x‖, by
              rintro _ ⟨γ, rfl⟩
              exact BoundedContinuousFunction.norm_coe_le_norm (j x).toBCF γ⟩⟩ :
              lp (fun _ : Γ => ℝ) ⊤) γ }
  have hj_lp : ∀ x : E, Tendsto (fun γ : Γ => j_lp x γ) cofinite (𝓝 (0 : ℝ)) := by
    intro x
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hpre : (j x) ⁻¹' Metric.ball (0 : ℝ) ε ∈ cocompact Γ :=
      (j x).zero_at_infty' (Metric.ball_mem_nhds 0 hε)
    rw [Filter.mem_cocompact] at hpre
    obtain ⟨K, hKcpt, hKsub⟩ := hpre
    refine Filter.eventually_cofinite.2 (hKcpt.finite_of_discrete.subset fun γ hγ => ?_)
    by_contra hnot
    have hmem := hKsub hnot
    rw [Set.mem_preimage, Metric.mem_ball] at hmem
    exact hγ hmem
  exact klmw313_finiteRank_sameRange_lp j_lp hj_lp T hT

end FiniteRankC0Subspaces.KLMW313FiniteRank
