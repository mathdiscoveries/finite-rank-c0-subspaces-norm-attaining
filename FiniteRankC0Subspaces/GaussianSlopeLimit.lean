/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FiniteRankC0Subspaces.AngularMesh
public import FiniteRankC0Subspaces.C0Splitting
public import FiniteRankC0Subspaces.GaussianMoments
public import FiniteRankC0Subspaces.GaussianPriceField
public import FiniteRankC0Subspaces.LocalGaussian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Local Maximum, Dyadic Moment Telescoping, and Unweighted Limit (the core construction)

Formalizes Sections 4 and 5 of the core construction-local-gaussian.md`:
1. Pinning the local maximizer `u_*` of `G(u) - ⟪m, u⟫ - l ‖u‖² / 2` on `‖u‖ ≤ 2 a₀` inside
   `‖u_*‖ < a₀` (`LocalGaussian.pin`), and uniform quartic envelope `(8)` with constant `K₀`
   independent of `(E, β, τ)`.
2. Dyadic variance scale `s₀ = 2^{-n₀} ≤ 1`, uniform Gaussian moment bound `(9)`
   (`LocalGaussian.moment`), dyadic moment operator `H_s v = ι (momentMap s p u_* v)`,
   variance-exchange telescoping `(10)` (`LocalGaussian.{telescoping, dyadic, sum_step}`), and
   uniform smallness `‖H_τ‖ < ε_H` via compact-ball splitting and Gaussian tail decay.
3. Unweighted inequality `(11)` -> `(12)` via signed-density integration
   (`GaussianMoments.integral_signed_density_le`, `LocalGaussian.signed_error`), finite-dimensional
   compactness subsequence as `τ = 2^{-n} ↓ 0`, norm-closed `3/4`-annihilator attainment of the
   limit `U` (`C0Splitting.head_support_and_attains_of_bidual_normer`), and dyadic scale selection
   (`LocalGaussian.{select_scale, budget}`) producing the unweighted quadratic upper bound on
   `‖h‖ ≤ √s₀ / C` with uniform `s₀` independent of the approximation accuracy `ε`.
-/

@[expose] public section

namespace FiniteRankC0Subspaces.GaussianSlopeLimit

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace Topology
open FiniteRankC0Subspaces
open FiniteRankC0Subspaces.AngularMesh
open FiniteRankC0Subspaces.C0Splitting
open FiniteRankC0Subspaces.GaussianMoments
open FiniteRankC0Subspaces.GaussianPriceField
open FiniteRankC0Subspaces.LocalGaussian

/-! ### Part 1: Odd radial moments vanish & uniform quartic envelope `(8)` -/

/-- Odd Gaussian integral `∫ ⟪v, z⟫ * ‖z‖ ^ k ∂gaussMeas d s = 0`. -/
theorem integral_inner_mul_norm_pow_gaussMeas {d : ℕ} (s : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    ∫ z : EuclideanSpace ℝ (Fin d), ⟪v, z⟫ * ‖z‖ ^ k ∂gaussMeas d s = 0 := by
  have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin d) => ⟪v, z⟫ * ‖z‖ ^ k) :=
    (continuous_const.inner continuous_id).mul (continuous_norm.pow k)
  have hneg := integral_map (μ := gaussMeas d s)
    (φ := fun z : EuclideanSpace ℝ (Fin d) => -z)
    (f := fun z : EuclideanSpace ℝ (Fin d) => ⟪v, z⟫ * ‖z‖ ^ k)
    continuous_neg.measurable.aemeasurable hcont.aestronglyMeasurable
  rw [gaussMeas_map_neg d s] at hneg
  have hodd : (fun z : EuclideanSpace ℝ (Fin d) => ⟪v, -z⟫ * ‖-z‖ ^ k) =
      fun z => -(⟪v, z⟫ * ‖z‖ ^ k) := by
    ext z; rw [inner_neg_right, norm_neg, neg_mul]
  rw [hodd, integral_neg] at hneg
  linarith

/-- Uniform quartic constant `K₀` for `(8)`, independent of `E, β, τ`. -/
noncomputable def quarticConst {d : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (R : X →L[ℝ] ℝ) (T : EuclideanSpace ℝ (Fin d) →L[ℝ] (X →L[ℝ] ℝ))
    (m : EuclideanSpace ℝ (Fin d)) (l a₀ : ℝ) : ℝ :=
  (3 * ‖R‖ + 3 * ‖T‖ * a₀) / a₀ ^ 4 + (3 * ‖T‖ + ‖m‖ + l * a₀) / a₀ ^ 3

theorem quarticConst_nonneg {d : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (R : X →L[ℝ] ℝ) (T : EuclideanSpace ℝ (Fin d) →L[ℝ] (X →L[ℝ] ℝ))
    (m : EuclideanSpace ℝ (Fin d)) {l a₀ : ℝ} (hl : 0 ≤ l) (ha₀ : 0 < a₀) :
    0 ≤ quarticConst R T m l a₀ := by
  unfold quarticConst; positivity

/-- **the core construction (pinning `u_*` and uniform quartic envelope `(8)`):**
Given a continuous equilibrium field `G` obeying global growth `0 ≤ G u ≤ 3 * ‖R + T u‖`
and splitting closeness `|G u - ‖R + T u‖| ≤ e` on `‖u‖ ≤ 2 a₀` with `8 e < l a₀²`,
there is `u_*` with `l ‖u_*‖² ≤ 8 e` (hence `‖u_*‖ < a₀`) such that for ALL `z ∈ ℝ^d`,
`G (u_* + z) ≤ G u_* + ⟪m + l • u_*, z⟫ + l ‖z‖² / 2 + quarticConst R T m l a₀ * ‖z‖⁴`. -/
theorem exists_pinned_envelope {d : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (R : X →L[ℝ] ℝ) (T : EuclideanSpace ℝ (Fin d) →L[ℝ] (X →L[ℝ] ℝ))
    (m : EuclideanSpace ℝ (Fin d)) {l a₀ e : ℝ} (hl : 0 < l) (ha₀ : 0 < a₀)
    (he_small : 8 * e < l * a₀ ^ 2)
    (h4 : ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ ≤ 2 * a₀ →
      ‖R + T u‖ ≤ ‖R‖ + ⟪m, u⟫ + l * ‖u‖ ^ 2 / 4)
    {G : EuclideanSpace ℝ (Fin d) → ℝ} (hG_cont : Continuous G)
    (hG_nn : ∀ u, 0 ≤ G u) (hG_growth : ∀ u, G u ≤ 3 * ‖R + T u‖)
    (hG_split : ∀ u, ‖u‖ ≤ 2 * a₀ → |G u - ‖R + T u‖| ≤ e) :
    ∃ ustar : EuclideanSpace ℝ (Fin d),
      l * ‖ustar‖ ^ 2 ≤ 8 * e ∧ ‖ustar‖ < a₀ ∧
      ∀ z : EuclideanSpace ℝ (Fin d),
        G (ustar + z) ≤ G ustar + ⟪m + l • ustar, z⟫ + l * ‖z‖ ^ 2 / 2 +
          quarticConst R T m l a₀ * ‖z‖ ^ 4 := by
  let Φ : EuclideanSpace ℝ (Fin d) → ℝ := fun u => G u - ⟪m, u⟫ - l * ‖u‖ ^ 2 / 2
  have hΦ_cont : Continuous Φ :=
    (hG_cont.sub (continuous_const.inner continuous_id)).sub
      ((continuous_const.mul (continuous_norm.pow 2)).div_const 2)
  have hB_ne : (closedBall (0 : EuclideanSpace ℝ (Fin d)) (2 * a₀)).Nonempty :=
    ⟨0, mem_closedBall_self (by positivity)⟩
  obtain ⟨ustar, hustar_mem, hustar_max⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (2 * a₀)).exists_isMaxOn
      hB_ne hΦ_cont.continuousOn
  have hustar_le : ‖ustar‖ ≤ 2 * a₀ := mem_closedBall_zero_iff.mp hustar_mem
  -- Pin `ustar` via `LocalGaussian.pin`
  have h0_split := abs_le.mp (hG_split 0 (by simp; positivity))
  simp only [map_zero, add_zero] at h0_split
  have hu_split := abs_le.mp (hG_split ustar hustar_le)
  have hmax0 : Φ 0 ≤ Φ ustar := hustar_max (mem_closedBall_self (by positivity))
  have hΦ0 : Φ 0 = G 0 := by simp [Φ]
  rw [hΦ0] at hmax0
  have hpin := LocalGaussian.pin ‖R‖ (G ustar) (G 0) ⟪m, ustar⟫ l e ‖ustar‖
    (by linarith [h0_split.1])
    (by linarith [hu_split.2, h4 ustar hustar_le])
    (by dsimp only [Φ] at hmax0; exact hmax0)
  have hustar_lt : ‖ustar‖ < a₀ := by
    have hsq : ‖ustar‖ ^ 2 < a₀ ^ 2 := by nlinarith
    nlinarith [sq_nonneg (a₀ - ‖ustar‖), norm_nonneg ustar]
  refine ⟨ustar, hpin, hustar_lt, fun z => ?_⟩
  have hK0_nn : 0 ≤ quarticConst R T m l a₀ := quarticConst_nonneg R T m hl.le ha₀
  by_cases hz : ‖z‖ ≤ a₀
  · have huz_le : ‖ustar + z‖ ≤ 2 * a₀ := by linarith [norm_add_le ustar z]
    have hmax : Φ (ustar + z) ≤ Φ ustar := hustar_max (mem_closedBall_zero_iff.mpr huz_le)
    dsimp only [Φ] at hmax
    have hnorm_exp : ‖ustar + z‖ ^ 2 = ‖ustar‖ ^ 2 + 2 * ⟪ustar, z⟫ + ‖z‖ ^ 2 := by
      rw [norm_add_sq_real]
    have hinner_exp : ⟪m + l • ustar, z⟫ = ⟪m, z⟫ + l * ⟪ustar, z⟫ := by
      rw [inner_add_left, inner_smul_left]; simp
    have hinner_m : ⟪m, ustar + z⟫ = ⟪m, ustar⟫ + ⟪m, z⟫ := inner_add_right m ustar z
    rw [hnorm_exp, hinner_m] at hmax
    have hq_nn : 0 ≤ quarticConst R T m l a₀ * ‖z‖ ^ 4 := by positivity
    linarith
  · push Not at hz
    have hz_pos : 0 < ‖z‖ := ha₀.trans hz
    have hG_z : G (ustar + z) ≤ (3 * ‖R‖ + 3 * ‖T‖ * a₀) + (3 * ‖T‖) * ‖z‖ := by
      have h1 := hG_growth (ustar + z)
      have h2 : ‖R + T (ustar + z)‖ ≤ ‖R‖ + ‖T‖ * (a₀ + ‖z‖) := by
        have htri := norm_add_le R (T (ustar + z))
        have hT := T.le_opNorm (ustar + z)
        have hm := mul_le_mul_of_nonneg_left (show ‖ustar + z‖ ≤ a₀ + ‖z‖ by linarith [norm_add_le ustar z])
          (norm_nonneg T)
        linarith
      linarith
    have hm_star : |⟪m + l • ustar, z⟫| ≤ (‖m‖ + l * a₀) * ‖z‖ := by
      calc |⟪m + l • ustar, z⟫| ≤ ‖m + l • ustar‖ * ‖z‖ := abs_real_inner_le_norm _ _
        _ ≤ (‖m‖ + l * a₀) * ‖z‖ := mul_le_mul_of_nonneg_right (by
              calc ‖m + l • ustar‖ ≤ ‖m‖ + ‖l • ustar‖ := norm_add_le _ _
                _ = ‖m‖ + l * ‖ustar‖ := by rw [norm_smul, Real.norm_of_nonneg hl.le]
                _ ≤ ‖m‖ + l * a₀ := by nlinarith) (norm_nonneg z)
    have h1_le : 1 ≤ ‖z‖ ^ 4 / a₀ ^ 4 := by
      rw [one_le_div (by positivity : 0 < a₀ ^ 4)]
      exact pow_le_pow_left₀ ha₀.le hz.le 4
    have hz_le : ‖z‖ ≤ ‖z‖ ^ 4 / a₀ ^ 3 := by
      rw [le_div_iff₀ (by positivity : 0 < a₀ ^ 3)]
      have h3 : a₀ ^ 3 ≤ ‖z‖ ^ 3 := pow_le_pow_left₀ ha₀.le hz.le 3
      calc ‖z‖ * a₀ ^ 3 ≤ ‖z‖ * ‖z‖ ^ 3 := mul_le_mul_of_nonneg_left h3 hz_pos.le
        _ = ‖z‖ ^ 4 := by ring
    have hA_le : (3 * ‖R‖ + 3 * ‖T‖ * a₀) ≤ (3 * ‖R‖ + 3 * ‖T‖ * a₀) / a₀ ^ 4 * ‖z‖ ^ 4 := by
      have := mul_le_mul_of_nonneg_left h1_le (by positivity : 0 ≤ 3 * ‖R‖ + 3 * ‖T‖ * a₀)
      linarith [show (3 * ‖R‖ + 3 * ‖T‖ * a₀) * (‖z‖ ^ 4 / a₀ ^ 4) =
        (3 * ‖R‖ + 3 * ‖T‖ * a₀) / a₀ ^ 4 * ‖z‖ ^ 4 by ring]
    have hB_le : (3 * ‖T‖ + ‖m‖ + l * a₀) * ‖z‖ ≤
        (3 * ‖T‖ + ‖m‖ + l * a₀) / a₀ ^ 3 * ‖z‖ ^ 4 := by
      have := mul_le_mul_of_nonneg_left hz_le (by positivity : 0 ≤ 3 * ‖T‖ + ‖m‖ + l * a₀)
      linarith [show (3 * ‖T‖ + ‖m‖ + l * a₀) * (‖z‖ ^ 4 / a₀ ^ 3) =
        (3 * ‖T‖ + ‖m‖ + l * a₀) / a₀ ^ 3 * ‖z‖ ^ 4 by ring]
    have hGstar_nn : 0 ≤ G ustar := hG_nn ustar
    have hquad_nn : 0 ≤ l * ‖z‖ ^ 2 / 2 := by positivity
    have hneg_m : -(‖m‖ + l * a₀) * ‖z‖ ≤ ⟪m + l • ustar, z⟫ := by linarith [(abs_le.mp hm_star).1]
    unfold quarticConst
    linarith

/-! ### Part 2: Gaussian moment bound `(9)` and dyadic moment telescoping `(10)` -/

/-- **the core construction (9)` (upper Gaussian moment bound from quartic envelope `(8)`):**
For any `0 < s` with `K₀ * d * (d + 2) * s ≤ l * d / 2`, `gaussConv s G ustar - G ustar ≤ l * d * s`. -/
theorem gaussConv_sub_le_of_envelope {d : ℕ} {G : EuclideanSpace ℝ (Fin d) → ℝ}
    {A B l K₀ s : ℝ} (hs : 0 < s) (hG_cont : Continuous G) (hG_bd : ∀ y, ‖G y‖ ≤ A + B * ‖y‖)
    {ustar mstar : EuclideanSpace ℝ (Fin d)}
    (henv : ∀ z : EuclideanSpace ℝ (Fin d),
      G (ustar + z) ≤ G ustar + ⟪mstar, z⟫ + l * ‖z‖ ^ 2 / 2 + K₀ * ‖z‖ ^ 4)
    (hK : K₀ * (d : ℝ) * ((d : ℝ) + 2) * s ≤ l * (d : ℝ) / 2) :
    gaussConv s G ustar - G ustar ≤ l * (d : ℝ) * s := by
  have := isProbabilityMeasure_gaussMeas d s
  have hint_G : Integrable (fun z => G (ustar + z)) (gaussMeas d s) :=
    integrable_of_linear_growth s hG_cont hG_bd ustar
  have hint_norm1 : Integrable (fun z : EuclideanSpace ℝ (Fin d) => ‖z‖) (gaussMeas d s) :=
    (integrable_norm_pow_gaussMeas d s 1).congr (Eventually.of_forall fun z => pow_one ‖z‖)
  have hint_inner : Integrable (fun z : EuclideanSpace ℝ (Fin d) => ⟪mstar, z⟫) (gaussMeas d s) :=
    (hint_norm1.const_mul ‖mstar‖).mono' (continuous_const.inner continuous_id).aestronglyMeasurable
      (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm mstar z)
  have hint_sq : Integrable (fun z : EuclideanSpace ℝ (Fin d) => l * ‖z‖ ^ 2 / 2) (gaussMeas d s) :=
    ((integrable_norm_pow_gaussMeas d s 2).const_mul l).div_const 2
  have hint_four : Integrable (fun z : EuclideanSpace ℝ (Fin d) => K₀ * ‖z‖ ^ 4) (gaussMeas d s) :=
    (integrable_norm_pow_gaussMeas d s 4).const_mul K₀
  have h12 : Integrable (fun z : EuclideanSpace ℝ (Fin d) => G ustar + ⟪mstar, z⟫) (gaussMeas d s) :=
    (integrable_const (G ustar)).add hint_inner
  have h123 : Integrable (fun z : EuclideanSpace ℝ (Fin d) =>
      G ustar + ⟪mstar, z⟫ + l * ‖z‖ ^ 2 / 2) (gaussMeas d s) :=
    h12.add hint_sq
  have hint_rhs : Integrable (fun z : EuclideanSpace ℝ (Fin d) =>
      G ustar + ⟪mstar, z⟫ + l * ‖z‖ ^ 2 / 2 + K₀ * ‖z‖ ^ 4) (gaussMeas d s) :=
    h123.add hint_four
  have hmono : gaussConv s G ustar ≤
      ∫ z, (G ustar + ⟪mstar, z⟫ + l * ‖z‖ ^ 2 / 2 + K₀ * ‖z‖ ^ 4) ∂gaussMeas d s :=
    integral_mono hint_G hint_rhs henv
  rw [integral_add h123 hint_four, integral_add h12 hint_sq,
    integral_add (integrable_const (G ustar)) hint_inner,
    integral_const, probReal_univ, one_smul,
    integral_inner_gaussMeas s mstar, add_zero,
    integral_div, integral_const_mul, integral_norm_sq_gaussMeas d hs.le,
    integral_const_mul, integral_norm_pow_four_gaussMeas d hs] at hmono
  have hmom := LocalGaussian.moment K₀ (d : ℝ) l s hs.le hK
  linarith [show l * ((d : ℝ) * s) / 2 + K₀ * ((d : ℝ) * ((d : ℝ) + 2) * s ^ 2) =
    l * (d : ℝ) * s / 2 + K₀ * (d : ℝ) * ((d : ℝ) + 2) * s ^ 2 by ring]

/-- Continuous linear moment operator `H_s : ℝ^d →L[ℝ] X*` sending `v ↦ ι (momentMap s p u_* v)`. -/
noncomputable def momentOp {d mV : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (s : ℝ) (p : EuclideanSpace ℝ (Fin d) → (Fin mV → ℝ))
    {A B : ℝ} (hp_cont : Continuous p) (hp_bd : ∀ y, ‖p y‖ ≤ A + B * ‖y‖)
    (ustar : EuclideanSpace ℝ (Fin d)) (ι : (Fin mV → ℝ) →L[ℝ] (X →L[ℝ] ℝ)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] (X →L[ℝ] ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => ι (momentMap s p ustar v)
      map_add' := fun v w => by
        rw [← map_add]; congr 1
        dsimp only [momentMap]
        rw [← smul_add, ← integral_add
          (integrable_inner_smul_of_linear_growth s hp_cont hp_bd ustar v)
          (integrable_inner_smul_of_linear_growth s hp_cont hp_bd ustar w)]
        congr 1
        refine congrArg (fun (f : EuclideanSpace ℝ (Fin d) → Fin mV → ℝ) =>
          ∫ z, f z ∂gaussMeas d s) ?_
        funext z; rw [inner_add_left, add_smul]
      map_smul' := fun c v => by
        rw [RingHom.id_apply, ← map_smul]; congr 1
        dsimp only [momentMap]
        have hrew : (fun z => ⟪c • v, z⟫ • p (ustar + z)) =
            fun z => c • (⟪v, z⟫ • p (ustar + z)) := by
          ext z; rw [inner_smul_left, RCLike.conj_to_real, mul_smul]
        rw [hrew, integral_smul, smul_comm] }

theorem momentOp_apply {d mV : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (s : ℝ) (p : EuclideanSpace ℝ (Fin d) → (Fin mV → ℝ))
    {A B : ℝ} (hp_cont : Continuous p) (hp_bd : ∀ y, ‖p y‖ ≤ A + B * ‖y‖)
    (ustar : EuclideanSpace ℝ (Fin d)) (ι : (Fin mV → ℝ) →L[ℝ] (X →L[ℝ] ℝ))
    (v : EuclideanSpace ℝ (Fin d)) :
    momentOp s p hp_cont hp_bd ustar ι v = ι (momentMap s p ustar v) := rfl

/-- One dyadic step bound for `H_{2s} - H_s`:
`‖H_{2s} - H_s‖ ≤ 6 * gaussDimConst d * d * l * √s`. -/
theorem momentOp_dyadic_step {d mV : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {s l : ℝ} (hs : 0 < s) (hl : 0 ≤ l)
    {p : EuclideanSpace ℝ (Fin d) → (Fin mV → ℝ)} {Ap Bp : ℝ}
    (hp_cont : Continuous p) (hp_bd : ∀ y, ‖p y‖ ≤ Ap + Bp * ‖y‖)
    {G : EuclideanSpace ℝ (Fin d) → ℝ} {AG BG : ℝ}
    (hG_cont : Continuous G) (hG_bd : ∀ y, ‖G y‖ ≤ AG + BG * ‖y‖)
    (ustar : EuclideanSpace ℝ (Fin d)) (ι : (Fin mV → ℝ) →L[ℝ] (X →L[ℝ] ℝ))
    (hsemi_p : ∀ y, (1 / 2 : ℝ) * ‖ι (gaussConv s p y) - ι (p y)‖ ≤ gaussConv s G y - G y)
    (hG_2s : 0 ≤ gaussConv (2 * s) G ustar - G ustar)
    (hG_3s : gaussConv (3 * s) G ustar - G ustar ≤ l * (d : ℝ) * (3 * s)) :
    ‖momentOp (2 * s) p hp_cont hp_bd ustar ι - momentOp s p hp_cont hp_bd ustar ι‖ ≤
      6 * gaussDimConst d * (d : ℝ) * l * Real.sqrt s := by
  have := isProbabilityMeasure_gaussMeas d s
  have := isProbabilityMeasure_gaussMeas d (2 * s)
  have hCpos : 0 < gaussDimConst d := gaussDimConst_pos d
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [sub_apply, momentOp_apply, momentOp_apply, ← map_sub,
    momentMap_two_mul_sub hs hp_cont hp_bd ustar v, map_smul]
  -- Continuity and linear growth of `gaussConv s G` and `gaussConv s p`
  have hBG0 : 0 ≤ max BG 0 := le_max_right _ _
  have hBp0 : 0 ≤ max Bp 0 := le_max_right _ _
  have hAG0 : 0 ≤ max AG 0 := le_max_right _ _
  have hAp0 : 0 ≤ max Ap 0 := le_max_right _ _
  have hG_bd' : ∀ y, ‖G y‖ ≤ max AG 0 + max BG 0 * ‖y‖ := fun y =>
    (hG_bd y).trans (add_le_add (le_max_left _ _) (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
  have hp_bd' : ∀ y, ‖p y‖ ≤ max Ap 0 + max Bp 0 * ‖y‖ := fun y =>
    (hp_bd y).trans (add_le_add (le_max_left _ _) (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
  have hcG_cont : Continuous (gaussConv s G) := by
    rw [continuous_iff_continuousAt]
    intro u₀
    obtain ⟨L, _, hL⟩ := gaussConv_lipschitzOn_closedBall (d := d) (E := ℝ)
      (A := max AG 0) (B := max BG 0) hs (by positivity : 0 ≤ ‖u₀‖ + 1) hAG0 hBG0
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨min 1 (ε / (L + 1)), lt_min zero_lt_one (div_pos hε (by positivity)), fun y hy => ?_⟩
    rw [dist_eq_norm] at hy ⊢
    have hy_norm : ‖y‖ ≤ ‖u₀‖ + 1 := by
      have : y = (y - u₀) + u₀ := by abel
      have htri := norm_add_le (y - u₀) u₀
      rw [← this] at htri; linarith [lt_of_lt_of_le hy (min_le_left _ _)]
    calc ‖gaussConv s G y - gaussConv s G u₀‖
        ≤ L * ‖y - u₀‖ := hL G hG_cont hG_bd' y u₀ hy_norm (by linarith)
      _ ≤ (L + 1) * ‖y - u₀‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (L + 1) * (ε / (L + 1)) :=
            mul_lt_mul_of_pos_left (lt_of_lt_of_le hy (min_le_right _ _)) (by positivity)
      _ = ε := mul_div_cancel₀ _ (by positivity)
  have hcp_cont : Continuous (gaussConv s p) := by
    rw [continuous_iff_continuousAt]
    intro u₀
    obtain ⟨L, _, hL⟩ := gaussConv_lipschitzOn_closedBall (d := d) (E := Fin mV → ℝ)
      (A := max Ap 0) (B := max Bp 0) hs (by positivity : 0 ≤ ‖u₀‖ + 1) hAp0 hBp0
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨min 1 (ε / (L + 1)), lt_min zero_lt_one (div_pos hε (by positivity)), fun y hy => ?_⟩
    rw [dist_eq_norm] at hy ⊢
    have hy_norm : ‖y‖ ≤ ‖u₀‖ + 1 := by
      have : y = (y - u₀) + u₀ := by abel
      have htri := norm_add_le (y - u₀) u₀
      rw [← this] at htri; linarith [lt_of_lt_of_le hy (min_le_left _ _)]
    calc ‖gaussConv s p y - gaussConv s p u₀‖
        ≤ L * ‖y - u₀‖ := hL p hp_cont hp_bd' y u₀ hy_norm (by linarith)
      _ ≤ (L + 1) * ‖y - u₀‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (L + 1) * (ε / (L + 1)) :=
            mul_lt_mul_of_pos_left (lt_of_lt_of_le hy (min_le_right _ _)) (by positivity)
      _ = ε := mul_div_cancel₀ _ (by positivity)
  have hcG_bd : ∀ y, ‖gaussConv s G y‖ ≤
      (max AG 0 + max BG 0 * Real.sqrt ((d : ℝ) * s)) + max BG 0 * ‖y‖ := fun y => by
    have := gaussConv_linear_growth hs.le hBG0 hG_cont hG_bd' y; linarith
  have hcp_bd : ∀ y, ‖gaussConv s p y‖ ≤
      (max Ap 0 + max Bp 0 * Real.sqrt ((d : ℝ) * s)) + max Bp 0 * ‖y‖ := fun y => by
    have := gaussConv_linear_growth hs.le hBp0 hp_cont hp_bd' y; linarith
  have hint_diff_p : Integrable (fun z => ⟪v, z⟫ • (gaussConv s p (ustar + z) - p (ustar + z)))
      (gaussMeas d s) :=
    ((integrable_inner_smul_of_linear_growth s hcp_cont hcp_bd ustar v).sub
      (integrable_inner_smul_of_linear_growth s hp_cont hp_bd ustar v)).congr
      (Eventually.of_forall fun z => by
        show ⟪v, z⟫ • gaussConv s p (ustar + z) - ⟪v, z⟫ • p (ustar + z) = _
        rw [← smul_sub])
  rw [← ι.integral_comp_comm hint_diff_p, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le)]
  have hrew : (fun z => ι (⟪v, z⟫ • (gaussConv s p (ustar + z) - p (ustar + z)))) =
      fun z => ⟪v, z⟫ • (ι (gaussConv s p (ustar + z)) - ι (p (ustar + z))) := by
    ext z; rw [map_smul, map_sub]
  rw [hrew]
  -- Integrability of `g z := gaussConv s G (ustar + z) - G (ustar + z)`
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun z => gaussConv s G (ustar + z) - G (ustar + z)
  have hg_cont : Continuous g :=
    (hcG_cont.comp (continuous_const.add continuous_id)).sub
      (hG_cont.comp (continuous_const.add continuous_id))
  have hg_nn : ∀ z, 0 ≤ g z := fun z => by
    have := hsemi_p (ustar + z); linarith [norm_nonneg (ι (gaussConv s p (ustar + z)) - ι (p (ustar + z)))]
  have hg_bd : ∀ z, ‖g z‖ ≤
      ((max AG 0 + max BG 0 * Real.sqrt ((d : ℝ) * s)) + max AG 0 + 2 * max BG 0 * ‖ustar‖) +
      (2 * max BG 0) * ‖z‖ := by
    intro z
    have htri : ‖ustar + z‖ ≤ ‖ustar‖ + ‖z‖ := norm_add_le ustar z
    have h1 := hcG_bd (ustar + z)
    have h2 := hG_bd' (ustar + z)
    have h3 : ‖g z‖ ≤ ‖gaussConv s G (ustar + z)‖ + ‖G (ustar + z)‖ := norm_sub_le _ _
    nlinarith
  have hg1 : Integrable (fun z => ‖z‖ * g z) (gaussMeas d s) := by
    have h1 : Integrable (fun z : EuclideanSpace ℝ (Fin d) => ‖z‖) (gaussMeas d s) :=
      (integrable_norm_pow_gaussMeas d s 1).congr (Eventually.of_forall fun z => by simp)
    have h2 := integrable_norm_pow_gaussMeas d s 2
    set Cg : ℝ := max AG 0 + max BG 0 * Real.sqrt ((d : ℝ) * s) + max AG 0 + 2 * max BG 0 * ‖ustar‖
    refine ((h1.const_mul Cg).add (h2.const_mul (2 * max BG 0))).mono'
      (continuous_norm.mul hg_cont).aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    rw [norm_mul, norm_norm]
    dsimp only [Pi.add_apply]
    have := mul_le_mul_of_nonneg_left (hg_bd z) (norm_nonneg z)
    dsimp only [Cg] at *
    linarith [show ‖z‖ * ((max AG 0 + max BG 0 * Real.sqrt ((d : ℝ) * s) + max AG 0 +
      2 * max BG 0 * ‖ustar‖) + 2 * max BG 0 * ‖z‖) =
      (max AG 0 + max BG 0 * Real.sqrt ((d : ℝ) * s) + max AG 0 + 2 * max BG 0 * ‖ustar‖) * ‖z‖ +
      2 * max BG 0 * ‖z‖ ^ 2 by ring]
  have hg2 : Integrable g (gaussMeas d (2 * s)) :=
    (integrable_of_linear_growth (2 * s) hcG_cont hcG_bd ustar).sub
      (integrable_of_linear_growth (2 * s) hG_cont hG_bd' ustar)
  have hint_lhs_norm : Integrable (fun z =>
      ‖⟪v, z⟫ • (ι (gaussConv s p (ustar + z)) - ι (p (ustar + z)))‖) (gaussMeas d s) :=
    ((ι.integrable_comp hint_diff_p).congr (Eventually.of_forall fun z => by
      dsimp only; rw [map_smul, map_sub])).norm
  have hstep1 : ‖∫ z, ⟪v, z⟫ • (ι (gaussConv s p (ustar + z)) - ι (p (ustar + z))) ∂gaussMeas d s‖ ≤
      (2 * ‖v‖) * ∫ z, ‖z‖ * g z ∂gaussMeas d s := by
    rw [← integral_const_mul]
    refine (norm_integral_le_integral_norm _).trans
      (integral_mono hint_lhs_norm (hg1.const_mul (2 * ‖v‖)) fun z => ?_)
    rw [norm_smul, Real.norm_eq_abs]
    have hcs : |⟪v, z⟫| ≤ ‖v‖ * ‖z‖ := abs_real_inner_le_norm v z
    have hsp : ‖ι (gaussConv s p (ustar + z)) - ι (p (ustar + z))‖ ≤ 2 * g z := by
      dsimp only [g]; linarith [hsemi_p (ustar + z)]
    calc |⟪v, z⟫| * ‖ι (gaussConv s p (ustar + z)) - ι (p (ustar + z))‖
        ≤ (‖v‖ * ‖z‖) * (2 * g z) := mul_le_mul hcs hsp (norm_nonneg _) (by positivity)
      _ = 2 * ‖v‖ * (‖z‖ * g z) := by ring
  have hcomp := integral_norm_mul_le_gaussMeas hs hg_nn hg2 hg1
  have h2s_int : ∫ z, g z ∂gaussMeas d (2 * s) =
      gaussConv (3 * s) G ustar - gaussConv (2 * s) G ustar := by
    dsimp only [g]
    rw [integral_sub (integrable_of_linear_growth (2 * s) hcG_cont hcG_bd ustar)
      (integrable_of_linear_growth (2 * s) hG_cont hG_bd' ustar)]
    have h3 : gaussConv (2 * s) (gaussConv s G) ustar = gaussConv (3 * s) G ustar := by
      rw [gaussConv_semigroup (by positivity) hs.le hG_cont hG_bd ustar]
      congr 1; ring
    exact congrArg (· - gaussConv (2 * s) G ustar) h3
  have hdiff_G : gaussConv (3 * s) G ustar - gaussConv (2 * s) G ustar ≤ 3 * (l * (d : ℝ) * s) := by
    linarith
  have hbound : s⁻¹ * ‖∫ z, ⟪v, z⟫ • (ι (gaussConv s p (ustar + z)) - ι (p (ustar + z))) ∂gaussMeas d s‖ ≤
      2 * (gaussDimConst d * (Real.sqrt s)⁻¹ * (gaussConv (3 * s) G ustar - gaussConv (2 * s) G ustar)) * ‖v‖ := by
    have hsqrt_cancel : s⁻¹ * Real.sqrt s = (Real.sqrt s)⁻¹ := by
      have hsq : Real.sqrt s * Real.sqrt s = s := Real.mul_self_sqrt hs.le
      have hpos : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
      field_simp [hs.ne', hpos]; linarith
    have hmul1 : s⁻¹ * ((2 * ‖v‖) * ∫ z, ‖z‖ * g z ∂gaussMeas d s) ≤
        s⁻¹ * ((2 * ‖v‖) * (gaussDimConst d * Real.sqrt s *
          (gaussConv (3 * s) G ustar - gaussConv (2 * s) G ustar))) := by
      rw [← h2s_int]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hcomp (by positivity)) (inv_nonneg.mpr hs.le)
    have hmul0 := mul_le_mul_of_nonneg_left hstep1 (inv_nonneg.mpr hs.le)
    have hrw : s⁻¹ * (2 * ‖v‖ * (gaussDimConst d * Real.sqrt s *
        (gaussConv (3 * s) G ustar - gaussConv (2 * s) G ustar))) =
        2 * (gaussDimConst d * (Real.sqrt s)⁻¹ *
          (gaussConv (3 * s) G ustar - gaussConv (2 * s) G ustar)) * ‖v‖ := by
      calc s⁻¹ * (2 * ‖v‖ * (gaussDimConst d * Real.sqrt s *
            (gaussConv (3 * s) G ustar - gaussConv (2 * s) G ustar)))
          = 2 * (gaussDimConst d * (s⁻¹ * Real.sqrt s) *
              (gaussConv (3 * s) G ustar - gaussConv (2 * s) G ustar)) * ‖v‖ := by ring
        _ = 2 * (gaussDimConst d * (Real.sqrt s)⁻¹ *
              (gaussConv (3 * s) G ustar - gaussConv (2 * s) G ustar)) * ‖v‖ := by rw [hsqrt_cancel]
    linarith
  have htel : gaussDimConst d * (Real.sqrt s)⁻¹ *
      (gaussConv (3 * s) G ustar - gaussConv (2 * s) G ustar) ≤
      3 * (gaussDimConst d * (d : ℝ) * l * Real.sqrt s) := by
    have h1 := mul_le_mul_of_nonneg_left hdiff_G
      (mul_nonneg hCpos.le (inv_nonneg.mpr (Real.sqrt_nonneg s)))
    have hsq : (Real.sqrt s)⁻¹ * s = Real.sqrt s := by
      have hpos : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
      calc (Real.sqrt s)⁻¹ * s = (Real.sqrt s)⁻¹ * (Real.sqrt s * Real.sqrt s) := by
            rw [Real.mul_self_sqrt hs.le]
        _ = Real.sqrt s := by rw [← mul_assoc, inv_mul_cancel₀ hpos, one_mul]
    calc gaussDimConst d * (Real.sqrt s)⁻¹ *
          (gaussConv (3 * s) G ustar - gaussConv (2 * s) G ustar)
        ≤ gaussDimConst d * (Real.sqrt s)⁻¹ * (3 * (l * (d : ℝ) * s)) := h1
      _ = 3 * (gaussDimConst d * (d : ℝ) * l * ((Real.sqrt s)⁻¹ * s)) := by ring
      _ = 3 * (gaussDimConst d * (d : ℝ) * l * Real.sqrt s) := by rw [hsq]
  have hfinal := LocalGaussian.telescoping
    (s⁻¹ * ‖∫ z, ⟪v, z⟫ • (ι (gaussConv s p (ustar + z)) - ι (p (ustar + z))) ∂gaussMeas d s‖)
    (gaussDimConst d * (Real.sqrt s)⁻¹ *
      (gaussConv (3 * s) G ustar - gaussConv (2 * s) G ustar) * ‖v‖)
    (gaussDimConst d * (d : ℝ) * l * Real.sqrt s * ‖v‖)
    (by linarith)
    (by have := mul_le_mul_of_nonneg_right htel (norm_nonneg v); linarith)
  linarith

/-- **the core construction (10)` (dyadic telescoping from `τ` to `s = 2^j * τ ≤ s₀`):**
`‖H_{2^j τ} - H_τ‖ ≤ 18 * gaussDimConst d * d * l * √(2^j τ)`. -/
theorem momentOp_dyadic_telescope {d mV : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {τ l s₀ : ℝ} (hτ : 0 < τ) (hl : 0 ≤ l)
    {p : EuclideanSpace ℝ (Fin d) → (Fin mV → ℝ)} {Ap Bp : ℝ}
    (hp_cont : Continuous p) (hp_bd : ∀ y, ‖p y‖ ≤ Ap + Bp * ‖y‖)
    {G : EuclideanSpace ℝ (Fin d) → ℝ} {AG BG : ℝ}
    (hG_cont : Continuous G) (hG_bd : ∀ y, ‖G y‖ ≤ AG + BG * ‖y‖)
    (ustar : EuclideanSpace ℝ (Fin d)) (ι : (Fin mV → ℝ) →L[ℝ] (X →L[ℝ] ℝ))
    (hsemi_k : ∀ (k : ℕ) (y : EuclideanSpace ℝ (Fin d)),
      (1 / 2 : ℝ) * ‖ι (gaussConv ((k : ℝ) * τ) p y) - ι (p y)‖ ≤
        gaussConv ((k : ℝ) * τ) G y - G y)
    (hG_mom : ∀ (k : ℕ), (k : ℝ) * τ ≤ 3 * s₀ →
      0 ≤ gaussConv ((k : ℝ) * τ) G ustar - G ustar ∧
      gaussConv ((k : ℝ) * τ) G ustar - G ustar ≤ l * (d : ℝ) * ((k : ℝ) * τ)) :
    ∀ j : ℕ, (2 : ℝ) ^ j * τ ≤ s₀ →
      ‖momentOp ((2 : ℝ) ^ j * τ) p hp_cont hp_bd ustar ι -
        momentOp τ p hp_cont hp_bd ustar ι‖ ≤
        18 * gaussDimConst d * (d : ℝ) * l * Real.sqrt ((2 : ℝ) ^ j * τ) := by
  have hCpos : 0 < gaussDimConst d := gaussDimConst_pos d
  intro j
  induction j with
  | zero =>
    intro _
    have h1 : (2 : ℝ) ^ 0 * τ = τ := by ring
    have h0 : momentOp ((2 : ℝ) ^ 0 * τ) p hp_cont hp_bd ustar ι -
        momentOp τ p hp_cont hp_bd ustar ι = 0 := by
      rw [h1]; ext v x; simp
    calc ‖momentOp ((2 : ℝ) ^ 0 * τ) p hp_cont hp_bd ustar ι -
          momentOp τ p hp_cont hp_bd ustar ι‖
        = ‖(0 : EuclideanSpace ℝ (Fin d) →L[ℝ] (X →L[ℝ] ℝ))‖ := congrArg norm h0
      _ = 0 := ContinuousLinearMap.opNorm_zero
      _ ≤ 18 * gaussDimConst d * (d : ℝ) * l * Real.sqrt ((2 : ℝ) ^ 0 * τ) := by positivity
  | succ j ih =>
    intro hj1
    set s : ℝ := (2 : ℝ) ^ j * τ
    have hs_pos : 0 < s := by dsimp only [s]; positivity
    have h2s_eq : (2 : ℝ) ^ (j + 1) * τ = 2 * s := by dsimp only [s]; ring
    have hs_le : s ≤ s₀ := by
      have : s ≤ 2 * s := by linarith
      linarith [h2s_eq]
    have hih := ih hs_le
    have hsemi_s : ∀ y, (1 / 2 : ℝ) * ‖ι (gaussConv s p y) - ι (p y)‖ ≤ gaussConv s G y - G y := by
      intro y
      have hcast : ((2 ^ j : ℕ) : ℝ) * τ = s := by dsimp only [s]; push_cast; rfl
      simpa [hcast] using hsemi_k (2 ^ j) y
    have h2s_mom : 0 ≤ gaussConv (2 * s) G ustar - G ustar := by
      have hcast : ((2 * 2 ^ j : ℕ) : ℝ) * τ = 2 * s := by dsimp only [s]; push_cast; ring
      have hle : ((2 * 2 ^ j : ℕ) : ℝ) * τ ≤ 3 * s₀ := by linarith
      rw [← hcast]; exact (hG_mom (2 * 2 ^ j) hle).1
    have h3s_mom : gaussConv (3 * s) G ustar - G ustar ≤ l * (d : ℝ) * (3 * s) := by
      have hcast : ((3 * 2 ^ j : ℕ) : ℝ) * τ = 3 * s := by dsimp only [s]; push_cast; ring
      have hle : ((3 * 2 ^ j : ℕ) : ℝ) * τ ≤ 3 * s₀ := by linarith
      rw [← hcast]; exact (hG_mom (3 * 2 ^ j) hle).2
    have hstep := momentOp_dyadic_step hs_pos hl hp_cont hp_bd hG_cont hG_bd ustar ι
      hsemi_s h2s_mom h3s_mom
    have htri : ‖momentOp (2 * s) p hp_cont hp_bd ustar ι - momentOp τ p hp_cont hp_bd ustar ι‖ ≤
        ‖momentOp s p hp_cont hp_bd ustar ι - momentOp τ p hp_cont hp_bd ustar ι‖ +
        ‖momentOp (2 * s) p hp_cont hp_bd ustar ι - momentOp s p hp_cont hp_bd ustar ι‖ := by
      have : momentOp (2 * s) p hp_cont hp_bd ustar ι - momentOp τ p hp_cont hp_bd ustar ι =
          (momentOp s p hp_cont hp_bd ustar ι - momentOp τ p hp_cont hp_bd ustar ι) +
          (momentOp (2 * s) p hp_cont hp_bd ustar ι - momentOp s p hp_cont hp_bd ustar ι) := by abel
      rw [this]
      exact norm_add_le
        (momentOp s p hp_cont hp_bd ustar ι - momentOp τ p hp_cont hp_bd ustar ι)
        (momentOp (2 * s) p hp_cont hp_bd ustar ι - momentOp s p hp_cont hp_bd ustar ι)
    have hdy := LocalGaussian.dyadic (Real.sqrt s) (Real.sqrt (2 * s)) (Real.sqrt_nonneg _)
      (by rw [Real.sq_sqrt (by positivity), Real.sq_sqrt hs_pos.le])
    have hsum := LocalGaussian.sum_step (Real.sqrt s) (Real.sqrt (2 * s))
      (gaussDimConst d * (d : ℝ) * l) (by positivity) hdy
    rw [h2s_eq]
    linarith

/-- Uniform smallness of `‖H_{s₁}‖` from compact-ball splitting and Gaussian tail decay
(the core construction end). -/
theorem momentOp_small_of_splitting {d : ℕ} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (R : X →L[ℝ] ℝ) (T : EuclideanSpace ℝ (Fin d) →L[ℝ] (X →L[ℝ] ℝ))
    {s₁ a₀ ε : ℝ} (hs₁ : 0 < s₁) (ha₀ : 0 ≤ a₀) (hε : 0 < ε) :
    ∃ (R_cut e_cut : ℝ), 1 ≤ R_cut ∧ 0 < e_cut ∧
      ∀ {mV : ℕ} (ι : (Fin mV → ℝ) →L[ℝ] (X →L[ℝ] ℝ))
        (p : EuclideanSpace ℝ (Fin d) → (Fin mV → ℝ))
        {Ap Bp : ℝ} (hp_cont : Continuous p) (hp_bd : ∀ y, ‖p y‖ ≤ Ap + Bp * ‖y‖)
        (ustar : EuclideanSpace ℝ (Fin d)),
        ‖ustar‖ ≤ a₀ →
        (∀ y, ‖ι (p y)‖ ≤ 4 * ‖R + T y‖) →
        (∀ y, ‖y‖ ≤ a₀ + R_cut → ‖ι (p y)‖ ≤ 2 * e_cut) →
        ‖momentOp s₁ p hp_cont hp_bd ustar ι‖ ≤ ε := by
  have := isProbabilityMeasure_gaussMeas d s₁
  set M₁ : ℝ := 4 * (‖R‖ + ‖T‖ * a₀)
  set M₂ : ℝ := 4 * ‖T‖
  set tailNum : ℝ := M₁ * ((d : ℝ) * s₁) + M₂ * ((d : ℝ) * ((d : ℝ) + 2) * s₁ ^ 2)
  set R_cut : ℝ := max 1 (2 * (tailNum + 1) / (s₁ * ε))
  set e_cut : ℝ := (s₁ * ε) / (4 * (Real.sqrt ((d : ℝ) * s₁) + 1))
  have hR1 : 1 ≤ R_cut := le_max_left _ _
  have he_pos : 0 < e_cut := div_pos (mul_pos hs₁ hε) (by positivity)
  refine ⟨R_cut, e_cut, hR1, he_pos, fun {mV} ι p Ap Bp hp_cont hp_bd ustar hustar hgrowth hsplit => ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ hε.le fun v => ?_
  rw [momentOp_apply]
  dsimp only [momentMap]
  rw [map_smul, ← ι.integral_comp_comm (integrable_inner_smul_of_linear_growth s₁ hp_cont hp_bd ustar v),
    norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs₁.le)]
  have hrew : (fun z => ι (⟪v, z⟫ • p (ustar + z))) = fun z => ⟪v, z⟫ • ι (p (ustar + z)) := by
    funext z; exact map_smul ι _ _
  rw [hrew]
  -- Pointwise bound: for all `z`, `‖z‖ * ‖ι (p (ustar + z))‖ ≤ 2 * e_cut * ‖z‖ + (M₁ * ‖z‖² + M₂ * ‖z‖⁴) / R_cut`
  have hpt : ∀ z : EuclideanSpace ℝ (Fin d),
      ‖⟪v, z⟫ • ι (p (ustar + z))‖ ≤
        ‖v‖ * (2 * e_cut * ‖z‖ + (M₁ * ‖z‖ ^ 2 + M₂ * ‖z‖ ^ 4) / R_cut) := by
    intro z
    rw [norm_smul, Real.norm_eq_abs]
    have hcs : |⟪v, z⟫| ≤ ‖v‖ * ‖z‖ := abs_real_inner_le_norm v z
    have hιz : ‖z‖ * ‖ι (p (ustar + z))‖ ≤
        2 * e_cut * ‖z‖ + (M₁ * ‖z‖ ^ 2 + M₂ * ‖z‖ ^ 4) / R_cut := by
      by_cases hz : ‖z‖ ≤ R_cut
      · have huz : ‖ustar + z‖ ≤ a₀ + R_cut := by linarith [norm_add_le ustar z]
        have hs_le := hsplit (ustar + z) huz
        have htail_nn : 0 ≤ (M₁ * ‖z‖ ^ 2 + M₂ * ‖z‖ ^ 4) / R_cut := by positivity
        nlinarith [norm_nonneg z]
      · push Not at hz
        have h1_le : 1 ≤ ‖z‖ / R_cut := by
          rw [one_le_div (by linarith)]; exact hz.le
        have h1_le2 : 1 ≤ ‖z‖ ^ 2 / R_cut := by
          have hz1 : 1 ≤ ‖z‖ := hR1.trans hz.le
          have hsq : ‖z‖ ≤ ‖z‖ ^ 2 := by nlinarith
          rw [one_le_div (by linarith)]; linarith
        have hg : ‖ι (p (ustar + z))‖ ≤ M₁ + M₂ * ‖z‖ := by
          have h1 := hgrowth (ustar + z)
          have h2 : ‖R + T (ustar + z)‖ ≤ ‖R‖ + ‖T‖ * (a₀ + ‖z‖) := by
            have htri := norm_add_le R (T (ustar + z))
            have hT := T.le_opNorm (ustar + z)
            have hm := mul_le_mul_of_nonneg_left (show ‖ustar + z‖ ≤ a₀ + ‖z‖ by linarith [norm_add_le ustar z])
              (norm_nonneg T)
            linarith
          dsimp only [M₁, M₂]; linarith
        have hstep1 : ‖z‖ * ‖ι (p (ustar + z))‖ ≤ M₁ * ‖z‖ + M₂ * ‖z‖ ^ 2 := by
          have := mul_le_mul_of_nonneg_left hg (norm_nonneg z); linarith
        have ht1 : M₁ * ‖z‖ ≤ M₁ * ‖z‖ ^ 2 / R_cut := by
          have := mul_le_mul_of_nonneg_left h1_le (show 0 ≤ M₁ * ‖z‖ by positivity)
          linarith [show M₁ * ‖z‖ * (‖z‖ / R_cut) = M₁ * ‖z‖ ^ 2 / R_cut by ring]
        have ht2 : M₂ * ‖z‖ ^ 2 ≤ M₂ * ‖z‖ ^ 4 / R_cut := by
          have := mul_le_mul_of_nonneg_left h1_le2 (show 0 ≤ M₂ * ‖z‖ ^ 2 by positivity)
          linarith [show M₂ * ‖z‖ ^ 2 * (‖z‖ ^ 2 / R_cut) = M₂ * ‖z‖ ^ 4 / R_cut by ring]
        have he_nn : 0 ≤ 2 * e_cut * ‖z‖ := by positivity
        linarith [show M₁ * ‖z‖ ^ 2 / R_cut + M₂ * ‖z‖ ^ 4 / R_cut =
          (M₁ * ‖z‖ ^ 2 + M₂ * ‖z‖ ^ 4) / R_cut by ring]
    calc |⟪v, z⟫| * ‖ι (p (ustar + z))‖
        ≤ (‖v‖ * ‖z‖) * ‖ι (p (ustar + z))‖ := mul_le_mul_of_nonneg_right hcs (norm_nonneg _)
      _ = ‖v‖ * (‖z‖ * ‖ι (p (ustar + z))‖) := by ring
      _ ≤ ‖v‖ * (2 * e_cut * ‖z‖ + (M₁ * ‖z‖ ^ 2 + M₂ * ‖z‖ ^ 4) / R_cut) :=
            mul_le_mul_of_nonneg_left hιz (norm_nonneg v)
  have hint_lhs : Integrable (fun z => ‖⟪v, z⟫ • ι (p (ustar + z))‖) (gaussMeas d s₁) :=
    ((ι.integrable_comp (integrable_inner_smul_of_linear_growth s₁ hp_cont hp_bd ustar v)).congr
      (Eventually.of_forall fun z => by dsimp only; exact map_smul ι _ _)).norm
  have hint_1 : Integrable (fun z : EuclideanSpace ℝ (Fin d) => ‖z‖) (gaussMeas d s₁) :=
    (integrable_norm_pow_gaussMeas d s₁ 1).congr (Eventually.of_forall fun z => by simp)
  have hint_2 := integrable_norm_pow_gaussMeas d s₁ 2
  have hint_4 := integrable_norm_pow_gaussMeas d s₁ 4
  have hint_24 : Integrable (fun z : EuclideanSpace ℝ (Fin d) =>
      M₁ * ‖z‖ ^ 2 + M₂ * ‖z‖ ^ 4) (gaussMeas d s₁) :=
    (hint_2.const_mul M₁).add (hint_4.const_mul M₂)
  have hint_rhs : Integrable (fun z : EuclideanSpace ℝ (Fin d) =>
      ‖v‖ * (2 * e_cut * ‖z‖ + (M₁ * ‖z‖ ^ 2 + M₂ * ‖z‖ ^ 4) / R_cut)) (gaussMeas d s₁) :=
    ((hint_1.const_mul (2 * e_cut)).add (hint_24.div_const R_cut)).const_mul ‖v‖
  have hint_mono : ‖∫ z, ⟪v, z⟫ • ι (p (ustar + z)) ∂gaussMeas d s₁‖ ≤
      ∫ z, ‖v‖ * (2 * e_cut * ‖z‖ + (M₁ * ‖z‖ ^ 2 + M₂ * ‖z‖ ^ 4) / R_cut) ∂gaussMeas d s₁ :=
    (norm_integral_le_integral_norm _).trans (integral_mono hint_lhs hint_rhs hpt)
  rw [integral_const_mul,
    integral_add (hint_1.const_mul (2 * e_cut)) (hint_24.div_const R_cut),
    integral_const_mul, integral_div, integral_add (hint_2.const_mul M₁) (hint_4.const_mul M₂),
    integral_const_mul, integral_const_mul, integral_norm_sq_gaussMeas d hs₁.le,
    integral_norm_pow_four_gaussMeas d hs₁] at hint_mono
  -- `∫ ‖z‖ ∂gaussMeas d s₁ ≤ √(d * s₁)` via `gaussConv_linear_growth` on `z ↦ ‖z‖`
  have hnorm1_le : ∫ z : EuclideanSpace ℝ (Fin d), ‖z‖ ∂gaussMeas d s₁ ≤ Real.sqrt ((d : ℝ) * s₁) := by
    have h1 := gaussConv_linear_growth (d := d) (E := ℝ) (A := 0) (B := 1) hs₁.le zero_le_one
      continuous_norm (fun y => by rw [Real.norm_of_nonneg (norm_nonneg y)]; linarith) 0
    have heq : gaussConv s₁ (fun y : EuclideanSpace ℝ (Fin d) => ‖y‖) 0 =
        ∫ z : EuclideanSpace ℝ (Fin d), ‖z‖ ∂gaussMeas d s₁ := by
      dsimp only [gaussConv]; simp
    rw [heq, norm_zero, zero_add, zero_add, one_mul,
      Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)] at h1
    exact h1
  have hpart1 : 2 * e_cut * ∫ z, ‖z‖ ∂gaussMeas d s₁ ≤ s₁ * ε / 2 := by
    have h1 := mul_le_mul_of_nonneg_left hnorm1_le (by positivity : 0 ≤ 2 * e_cut)
    have h2 : 2 * e_cut * Real.sqrt ((d : ℝ) * s₁) ≤ s₁ * ε / 2 := by
      dsimp only [e_cut]
      have hden : 0 < Real.sqrt ((d : ℝ) * s₁) + 1 := by positivity
      calc 2 * (s₁ * ε / (4 * (Real.sqrt ((d : ℝ) * s₁) + 1))) * Real.sqrt ((d : ℝ) * s₁)
          ≤ 2 * (s₁ * ε / (4 * (Real.sqrt ((d : ℝ) * s₁) + 1))) * (Real.sqrt ((d : ℝ) * s₁) + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = s₁ * ε / 2 := by field_simp [hden.ne']; ring
    linarith
  have hpart2 : (M₁ * ((d : ℝ) * s₁) + M₂ * ((d : ℝ) * ((d : ℝ) + 2) * s₁ ^ 2)) / R_cut ≤ s₁ * ε / 2 := by
    have hR_ge : 2 * (tailNum + 1) / (s₁ * ε) ≤ R_cut := le_max_right _ _
    have hR_pos : 0 < R_cut := by linarith
    rw [div_le_iff₀ hR_pos]
    have hmul := mul_le_mul_of_nonneg_left hR_ge (show 0 ≤ s₁ * ε / 2 by positivity)
    have hcancel : s₁ * ε / 2 * (2 * (tailNum + 1) / (s₁ * ε)) = tailNum + 1 := by
      field_simp [(mul_pos hs₁ hε).ne']
    change tailNum ≤ s₁ * ε / 2 * R_cut
    linarith
  have hcomb : ‖∫ z, ⟪v, z⟫ • ι (p (ustar + z)) ∂gaussMeas d s₁‖ ≤ ‖v‖ * (s₁ * ε) := by
    have := mul_le_mul_of_nonneg_left (add_le_add hpart1 hpart2) (norm_nonneg v)
    linarith
  calc s₁⁻¹ * ‖∫ z, ⟪v, z⟫ • ι (p (ustar + z)) ∂gaussMeas d s₁‖
      ≤ s₁⁻¹ * (‖v‖ * (s₁ * ε)) := mul_le_mul_of_nonneg_left hcomb (inv_nonneg.mpr hs₁.le)
    _ = ε * ‖v‖ := by field_simp [hs₁.ne']

/-! ### Part 3: Unweighted signed-density estimate `(11)` -> `(12)` (the core construction) -/

/-- **the core construction (11)–(12)` (unweighted bound at variance `s = 2^j τ ≤ s₀`):**
With `U = R + T u_* + p_*`, `D₀ = ‖U‖`, `ξ = J_grad β x p_*` (`‖ξ‖ ≤ 1/4`),
`Q = T + H_τ`, and `⟪v, k⟫ = ⟪v, m + l u_*⟫ - ξ (H_τ v)`, for every `x₀ ∈ B_X` and unit `v`,
`(√s / C) * |Q v x₀ - ⟪v, k⟫| ≤ (D₀ - U x₀) + 46 * l * d * s`. -/
theorem signed_density_unweighted_bound {d mV m : ℕ}
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (R : X →L[ℝ] ℝ) (T : EuclideanSpace ℝ (Fin d) →L[ℝ] (X →L[ℝ] ℝ))
    (mvec : EuclideanSpace ℝ (Fin d))
    (ι : (Fin mV → ℝ) →L[ℝ] (X →L[ℝ] ℝ))
    {β : ℝ} (hβ : 0 < β) (x : Fin m → X)
    {τ s l K₀ : ℝ} (hs : 0 < s)
    {p : EuclideanSpace ℝ (Fin d) → (Fin mV → ℝ)} {Ap Bp : ℝ}
    (hp_cont : Continuous p) (hp_bd : ∀ y, ‖p y‖ ≤ Ap + Bp * ‖y‖)
    (ustar : EuclideanSpace ℝ (Fin d))
    (hgrad_le : ‖J_grad β x (ι (p ustar))‖ ≤ 1 / 4)
    (henv : ∀ z : EuclideanSpace ℝ (Fin d),
      (‖(R + T (ustar + z)) + ι (p (ustar + z))‖ + J_reg β x (ι (p (ustar + z)))) ≤
        (‖(R + T ustar) + ι (p ustar)‖ + J_reg β x (ι (p ustar))) +
        ⟪mvec + l • ustar, z⟫ + l * ‖z‖ ^ 2 / 2 + K₀ * ‖z‖ ^ 4)
    (hK_2s : K₀ * (d : ℝ) * ((d : ℝ) + 2) * (2 * s) ≤ l * (d : ℝ) / 2)
    (hsemi_2s : (1 / 2 : ℝ) * ‖ι (gaussConv (2 * s) p ustar) - ι (p ustar)‖ ≤
      gaussConv (2 * s) (fun y => ‖(R + T y) + ι (p y)‖ + J_reg β x (ι (p y))) ustar -
        (‖(R + T ustar) + ι (p ustar)‖ + J_reg β x (ι (p ustar))))
    (hG_2s : gaussConv (2 * s) (fun y => ‖(R + T y) + ι (p y)‖ + J_reg β x (ι (p y))) ustar -
      (‖(R + T ustar) + ι (p ustar)‖ + J_reg β x (ι (p ustar))) ≤ l * (d : ℝ) * (2 * s))
    (htel : ‖momentOp s p hp_cont hp_bd ustar ι - momentOp τ p hp_cont hp_bd ustar ι‖ ≤
      18 * gaussDimConst d * (d : ℝ) * l * Real.sqrt s)
    {x₀ : X} (hx₀ : ‖x₀‖ ≤ 1) {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) :
    let U : X →L[ℝ] ℝ := (R + T ustar) + ι (p ustar)
    let ξ : StrongDual ℝ (X →L[ℝ] ℝ) := J_grad β x (ι (p ustar))
    let Hτ : EuclideanSpace ℝ (Fin d) →L[ℝ] (X →L[ℝ] ℝ) := momentOp τ p hp_cont hp_bd ustar ι
    (Real.sqrt s / gaussDimConst d) *
        |(T v + Hτ v) x₀ - (⟪v, mvec + l • ustar⟫ - ξ (Hτ v))| ≤
      (‖U‖ - U x₀) + 46 * l * (d : ℝ) * s := by
  have := isProbabilityMeasure_gaussMeas d s
  have := isProbabilityMeasure_gaussMeas d (2 * s)
  have hCpos : 0 < gaussDimConst d := gaussDimConst_pos d
  intro U ξ Hτ
  set pstar : X →L[ℝ] ℝ := ι (p ustar)
  set mstar : EuclideanSpace ℝ (Fin d) := mvec + l • ustar
  set g : ℝ := ‖U‖ - U x₀
  -- Functional `ψ = ev_{x₀} + ξ : X* →L[ℝ] ℝ` with `‖ψ‖ ≤ 2`
  let ψ : StrongDual ℝ (X →L[ℝ] ℝ) := ContinuousLinearMap.apply ℝ ℝ x₀ + ξ
  have hψ_norm : ‖ψ‖ ≤ 2 := by
    have hev : ‖(ContinuousLinearMap.apply ℝ ℝ x₀ : StrongDual ℝ (X →L[ℝ] ℝ))‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun φ => by
        rw [one_mul]
        calc ‖φ x₀‖ ≤ ‖φ‖ * ‖x₀‖ := φ.le_opNorm x₀
          _ ≤ ‖φ‖ * 1 := mul_le_mul_of_nonneg_left hx₀ (norm_nonneg φ)
          _ = ‖φ‖ := mul_one _
    calc ‖ψ‖ ≤ ‖(ContinuousLinearMap.apply ℝ ℝ x₀ : StrongDual ℝ (X →L[ℝ] ℝ))‖ + ‖ξ‖ :=
          norm_add_le (ContinuousLinearMap.apply ℝ ℝ x₀ : StrongDual ℝ (X →L[ℝ] ℝ)) ξ
      _ ≤ 1 + 1 / 4 := add_le_add hev hgrad_le
      _ ≤ 2 := by norm_num
  -- Pointwise inequality `(11)`: `f z ≤ h z` for all `z ∈ ℝ^d`
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun z =>
    (T z x₀ - ⟪mstar, z⟫) + ψ (ι (p (ustar + z)) - pstar)
  let h : EuclideanSpace ℝ (Fin d) → ℝ := fun z =>
    g + l * ‖z‖ ^ 2 / 2 + K₀ * ‖z‖ ^ 4
  have hfh : ∀ z : EuclideanSpace ℝ (Fin d), f z ≤ h z := by
    intro z
    have hnorm_x₀ : U x₀ + T z x₀ + (ι (p (ustar + z)) - pstar) x₀ ≤
        ‖(R + T (ustar + z)) + ι (p (ustar + z))‖ := by
      have heq : ((R + T (ustar + z)) + ι (p (ustar + z))) x₀ =
          U x₀ + T z x₀ + (ι (p (ustar + z)) - pstar) x₀ := by
        dsimp only [U, pstar]
        simp only [add_apply, sub_apply, map_add]
        ring
      rw [← heq]
      calc ((R + T (ustar + z)) + ι (p (ustar + z))) x₀
          ≤ |((R + T (ustar + z)) + ι (p (ustar + z))) x₀| := le_abs_self _
        _ = ‖((R + T (ustar + z)) + ι (p (ustar + z))) x₀‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖(R + T (ustar + z)) + ι (p (ustar + z))‖ * ‖x₀‖ :=
              ((R + T (ustar + z)) + ι (p (ustar + z))).le_opNorm x₀
        _ ≤ ‖(R + T (ustar + z)) + ι (p (ustar + z))‖ * 1 :=
              mul_le_mul_of_nonneg_left hx₀ (norm_nonneg _)
        _ = ‖(R + T (ustar + z)) + ι (p (ustar + z))‖ := mul_one _
    have hJ_sub : J_reg β x pstar + ξ (ι (p (ustar + z)) - pstar) ≤ J_reg β x (ι (p (ustar + z))) := by
      have h1 := J_reg_subgrad hβ.le x pstar (ι (p (ustar + z)) - pstar)
      simpa [add_sub_cancel, ξ] using h1
    have hψ_eval : ψ (ι (p (ustar + z)) - pstar) =
        (ι (p (ustar + z)) - pstar) x₀ + ξ (ι (p (ustar + z)) - pstar) := rfl
    have he := henv z
    dsimp only [f, h, g, U, pstar, mstar] at hnorm_x₀ hJ_sub he ⊢
    linarith
  -- Express `T z x₀ - ⟪mstar, z⟫` as `⟪a, z⟫` for a single vector `a : EuclideanSpace ℝ (Fin d)`
  let a : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 (fun i : Fin d => T (EuclideanSpace.single i 1) x₀ - mstar i)
  have ha_eq : ∀ z : EuclideanSpace ℝ (Fin d), T z x₀ - ⟪mstar, z⟫ = ⟪a, z⟫ := by
    intro z
    have hz : z = ∑ i : Fin d, z i • EuclideanSpace.single i (1 : ℝ) := by
      simpa [EuclideanSpace.basisFun_apply] using ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr z).symm
    have hTz : T z x₀ = ∑ i : Fin d, z i * T (EuclideanSpace.single i 1) x₀ := by
      conv_lhs => rw [hz]
      rw [map_sum]
      simp only [FunLike.coe_sum, Finset.sum_apply, map_smul,
        smul_apply, smul_eq_mul]
    rw [hTz, PiLp.inner_apply, PiLp.inner_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [a, RCLike.inner_apply, conj_trivial]; ring
  -- Integrability of `f`, `h`, `⟪v, ·⟫ * f`, `⟪v, ·⟫ * h`
  have hf_cont : Continuous f := by
    unfold f
    have h1 : Continuous (fun z : EuclideanSpace ℝ (Fin d) => T z x₀ - ⟪mstar, z⟫) :=
      ((ContinuousLinearMap.apply ℝ ℝ x₀).continuous.comp T.continuous).sub
        (continuous_const.inner continuous_id)
    have h2 : Continuous (fun z : EuclideanSpace ℝ (Fin d) => ψ (ι (p (ustar + z)) - pstar)) :=
      ψ.continuous.comp ((ι.continuous.comp (hp_cont.comp (continuous_const.add continuous_id))).sub
        continuous_const)
    exact h1.add h2
  have hf_bd : ∀ z, ‖f z‖ ≤ (‖ψ‖ * (‖ι‖ * (|Ap| + max Bp 0 * ‖ustar‖) + ‖pstar‖)) +
      (‖a‖ + ‖ψ‖ * ‖ι‖ * max Bp 0) * ‖z‖ := by
    intro z
    dsimp only [f]
    rw [ha_eq z]
    have h1 : ‖⟪a, z⟫‖ ≤ ‖a‖ * ‖z‖ := by rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm a z
    have hB0 : 0 ≤ max Bp 0 := le_max_right _ _
    have hpz : ‖p (ustar + z)‖ ≤ |Ap| + max Bp 0 * ‖ustar‖ + max Bp 0 * ‖z‖ := by
      have htri : ‖ustar + z‖ ≤ ‖ustar‖ + ‖z‖ := norm_add_le ustar z
      have h3 : Bp * ‖ustar + z‖ ≤ max Bp 0 * (‖ustar‖ + ‖z‖) := by
        calc Bp * ‖ustar + z‖ ≤ max Bp 0 * ‖ustar + z‖ :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
          _ ≤ max Bp 0 * (‖ustar‖ + ‖z‖) := mul_le_mul_of_nonneg_left htri hB0
      linarith [hp_bd (ustar + z), le_abs_self Ap]
    have h2 : ‖ψ (ι (p (ustar + z)) - pstar)‖ ≤
        ‖ψ‖ * (‖ι‖ * (|Ap| + max Bp 0 * ‖ustar‖ + max Bp 0 * ‖z‖) + ‖pstar‖) := by
      have h2a := ψ.le_opNorm (ι (p (ustar + z)) - pstar)
      have h2b := norm_sub_le (ι (p (ustar + z))) pstar
      have h2c := ι.le_opNorm (p (ustar + z))
      have h2d := mul_le_mul_of_nonneg_left hpz (norm_nonneg ι)
      have h2e : ‖ι (p (ustar + z)) - pstar‖ ≤ ‖ι‖ * (|Ap| + max Bp 0 * ‖ustar‖ + max Bp 0 * ‖z‖) + ‖pstar‖ := by
        linarith
      exact h2a.trans (mul_le_mul_of_nonneg_left h2e (norm_nonneg ψ))
    have htri := norm_add_le ⟪a, z⟫ (ψ (ι (p (ustar + z)) - pstar))
    linarith
  have hf2 : Integrable f (gaussMeas d (2 * s)) :=
    (integrable_of_linear_growth (2 * s) hf_cont hf_bd 0).congr (Eventually.of_forall fun z => by simp)
  have hf1 : Integrable (fun z => ⟪v, z⟫ * f z) (gaussMeas d s) := by
    simpa [smul_eq_mul] using
      (integrable_inner_smul_of_linear_growth s hf_cont hf_bd 0 v).congr
        (Eventually.of_forall fun z => by simp)
  have hh2 : Integrable h (gaussMeas d (2 * s)) :=
    ((integrable_const g).add (((integrable_norm_pow_gaussMeas d (2 * s) 2).const_mul l).div_const 2)).add
      ((integrable_norm_pow_gaussMeas d (2 * s) 4).const_mul K₀)
  have hint_norm1_s : Integrable (fun z : EuclideanSpace ℝ (Fin d) => ‖z‖) (gaussMeas d s) :=
    (integrable_norm_pow_gaussMeas d s 1).congr (Eventually.of_forall fun z => pow_one ‖z‖)
  have hint_norm1_2s : Integrable (fun z : EuclideanSpace ℝ (Fin d) => ‖z‖) (gaussMeas d (2 * s)) :=
    (integrable_norm_pow_gaussMeas d (2 * s) 1).congr (Eventually.of_forall fun z => pow_one ‖z‖)
  have hh1 : Integrable (fun z => ⟪v, z⟫ * h z) (gaussMeas d s) := by
    have h1 : Integrable (fun z : EuclideanSpace ℝ (Fin d) => ⟪v, z⟫ * g) (gaussMeas d s) :=
      (hint_norm1_s.const_mul (‖v‖ * |g|)).mono'
        ((continuous_const.inner continuous_id).mul continuous_const).aestronglyMeasurable
        (Eventually.of_forall fun z => by
          rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
          calc |⟪v, z⟫| * |g| ≤ (‖v‖ * ‖z‖) * |g| :=
                mul_le_mul_of_nonneg_right (abs_real_inner_le_norm v z) (abs_nonneg g)
            _ = ‖v‖ * |g| * ‖z‖ := by ring)
    have h2 : Integrable (fun z : EuclideanSpace ℝ (Fin d) => ⟪v, z⟫ * (l * ‖z‖ ^ 2 / 2)) (gaussMeas d s) :=
      ((integrable_norm_pow_gaussMeas d s 3).const_mul (‖v‖ * (|l| / 2))).mono'
        ((continuous_const.inner continuous_id).mul
          ((continuous_const.mul (continuous_norm.pow 2)).div_const 2)).aestronglyMeasurable
        (Eventually.of_forall fun z => by
          rw [norm_mul, Real.norm_eq_abs, norm_div, norm_mul, Real.norm_eq_abs,
            Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          have hcs := abs_real_inner_le_norm v z
          calc |⟪v, z⟫| * (|l| * ‖z‖ ^ 2 / 2)
              ≤ (‖v‖ * ‖z‖) * (|l| * ‖z‖ ^ 2 / 2) := mul_le_mul_of_nonneg_right hcs (by positivity)
            _ = ‖v‖ * (|l| / 2) * ‖z‖ ^ 3 := by ring)
    have h3 : Integrable (fun z : EuclideanSpace ℝ (Fin d) => ⟪v, z⟫ * (K₀ * ‖z‖ ^ 4)) (gaussMeas d s) :=
      ((integrable_norm_pow_gaussMeas d s 5).const_mul (‖v‖ * |K₀|)).mono'
        ((continuous_const.inner continuous_id).mul
          (continuous_const.mul (continuous_norm.pow 4))).aestronglyMeasurable
        (Eventually.of_forall fun z => by
          rw [norm_mul, Real.norm_eq_abs, norm_mul, Real.norm_eq_abs,
            Real.norm_of_nonneg (pow_nonneg (norm_nonneg z) 4)]
          have hcs := abs_real_inner_le_norm v z
          calc |⟪v, z⟫| * (|K₀| * ‖z‖ ^ 4)
              ≤ (‖v‖ * ‖z‖) * (|K₀| * ‖z‖ ^ 4) := mul_le_mul_of_nonneg_right hcs (by positivity)
            _ = ‖v‖ * |K₀| * ‖z‖ ^ 5 := by ring)
    have h12 : Integrable (fun z : EuclideanSpace ℝ (Fin d) =>
        ⟪v, z⟫ * g + ⟪v, z⟫ * (l * ‖z‖ ^ 2 / 2)) (gaussMeas d s) := h1.add h2
    refine (h12.add h3).congr (Eventually.of_forall fun z => ?_)
    show ⟪v, z⟫ * g + ⟪v, z⟫ * (l * ‖z‖ ^ 2 / 2) + ⟪v, z⟫ * (K₀ * ‖z‖ ^ 4) = ⟪v, z⟫ * h z
    dsimp only [h]; ring
  -- Evaluate the exact integrals of `h` and `f`
  have hint_h2 : ∫ z, h z ∂gaussMeas d (2 * s) ≤ g + 2 * l * (d : ℝ) * s := by
    dsimp only [h]
    have hsq_int : Integrable (fun z : EuclideanSpace ℝ (Fin d) => l * ‖z‖ ^ 2 / 2) (gaussMeas d (2 * s)) :=
      ((integrable_norm_pow_gaussMeas d (2 * s) 2).const_mul l).div_const 2
    have hg_sq : Integrable (fun z : EuclideanSpace ℝ (Fin d) => g + l * ‖z‖ ^ 2 / 2) (gaussMeas d (2 * s)) :=
      (integrable_const g).add hsq_int
    have h4_int : Integrable (fun z : EuclideanSpace ℝ (Fin d) => K₀ * ‖z‖ ^ 4) (gaussMeas d (2 * s)) :=
      (integrable_norm_pow_gaussMeas d (2 * s) 4).const_mul K₀
    rw [integral_add hg_sq h4_int, integral_add (integrable_const g) hsq_int,
      integral_const, probReal_univ, one_smul, integral_div, integral_const_mul,
      integral_norm_sq_gaussMeas d (by positivity), integral_const_mul,
      integral_norm_pow_four_gaussMeas d (by positivity)]
    have hmom := LocalGaussian.moment K₀ (d : ℝ) l (2 * s) (by positivity) hK_2s
    linarith [show l * ((d : ℝ) * (2 * s)) / 2 + K₀ * ((d : ℝ) * ((d : ℝ) + 2) * (2 * s) ^ 2) =
      l * (d : ℝ) * (2 * s) / 2 + K₀ * (d : ℝ) * ((d : ℝ) + 2) * (2 * s) ^ 2 by ring]
  have hint_h1 : ∫ z, ⟪v, z⟫ * h z ∂gaussMeas d s = 0 := by
    have hsplit : ∀ z, ⟪v, z⟫ * h z =
        (g * ⟪v, z⟫ + (l / 2) * (⟪v, z⟫ * ‖z‖ ^ 2)) + K₀ * (⟪v, z⟫ * ‖z‖ ^ 4) := fun z => by
      dsimp only [h]; ring
    simp_rw [hsplit]
    have hi0 : Integrable (fun z : EuclideanSpace ℝ (Fin d) => g * ⟪v, z⟫) (gaussMeas d s) :=
      (hint_norm1_s.const_mul (|g| * ‖v‖)).mono'
        (continuous_const.mul (continuous_const.inner continuous_id)).aestronglyMeasurable
        (Eventually.of_forall fun z => by
          rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
          calc |g| * |⟪v, z⟫| ≤ |g| * (‖v‖ * ‖z‖) :=
                mul_le_mul_of_nonneg_left (abs_real_inner_le_norm v z) (abs_nonneg g)
            _ = |g| * ‖v‖ * ‖z‖ := by ring)
    have hi2 : Integrable (fun z : EuclideanSpace ℝ (Fin d) => (l / 2) * (⟪v, z⟫ * ‖z‖ ^ 2)) (gaussMeas d s) :=
      ((integrable_norm_pow_gaussMeas d s 3).const_mul (|l / 2| * ‖v‖)).mono'
        (continuous_const.mul ((continuous_const.inner continuous_id).mul (continuous_norm.pow 2))).aestronglyMeasurable
        (Eventually.of_forall fun z => by
          rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg _)]
          calc |l / 2| * (|⟪v, z⟫| * ‖z‖ ^ 2) ≤ |l / 2| * ((‖v‖ * ‖z‖) * ‖z‖ ^ 2) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (abs_real_inner_le_norm v z) (sq_nonneg _)) (abs_nonneg _)
            _ = |l / 2| * ‖v‖ * ‖z‖ ^ 3 := by ring)
    have hi4 : Integrable (fun z : EuclideanSpace ℝ (Fin d) => K₀ * (⟪v, z⟫ * ‖z‖ ^ 4)) (gaussMeas d s) :=
      ((integrable_norm_pow_gaussMeas d s 5).const_mul (|K₀| * ‖v‖)).mono'
        (continuous_const.mul ((continuous_const.inner continuous_id).mul (continuous_norm.pow 4))).aestronglyMeasurable
        (Eventually.of_forall fun z => by
          rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_of_nonneg (pow_nonneg (norm_nonneg z) 4)]
          calc |K₀| * (|⟪v, z⟫| * ‖z‖ ^ 4) ≤ |K₀| * ((‖v‖ * ‖z‖) * ‖z‖ ^ 4) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (abs_real_inner_le_norm v z) (pow_nonneg (norm_nonneg z) 4)) (abs_nonneg _)
            _ = |K₀| * ‖v‖ * ‖z‖ ^ 5 := by ring)
    have hi02 : Integrable (fun z : EuclideanSpace ℝ (Fin d) =>
        g * ⟪v, z⟫ + (l / 2) * (⟪v, z⟫ * ‖z‖ ^ 2)) (gaussMeas d s) := hi0.add hi2
    rw [integral_add hi02 hi4, integral_add hi0 hi2,
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_inner_gaussMeas s v, integral_inner_mul_norm_pow_gaussMeas s v 2,
      integral_inner_mul_norm_pow_gaussMeas s v 4]
    ring
  have hint_f2 : ∫ z, f z ∂gaussMeas d (2 * s) = ψ (ι (gaussConv (2 * s) p ustar) - pstar) := by
    have hsplit : ∀ z, f z = ⟪a, z⟫ + ψ (ι (p (ustar + z)) - pstar) := fun z => by
      dsimp only [f]; rw [ha_eq z]
    simp_rw [hsplit]
    have ha_int : Integrable (fun z : EuclideanSpace ℝ (Fin d) => ⟪a, z⟫) (gaussMeas d (2 * s)) :=
      (hint_norm1_2s.const_mul ‖a‖).mono' (continuous_const.inner continuous_id).aestronglyMeasurable
        (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm a z)
    have hp_int : Integrable (fun z => p (ustar + z)) (gaussMeas d (2 * s)) :=
      integrable_of_linear_growth (2 * s) hp_cont hp_bd ustar
    have hsub_int : Integrable (fun z => ι (p (ustar + z)) - pstar) (gaussMeas d (2 * s)) :=
      (ι.integrable_comp hp_int).sub (integrable_const pstar)
    have hψ_int : Integrable (fun z => ψ (ι (p (ustar + z)) - pstar)) (gaussMeas d (2 * s)) :=
      ψ.integrable_comp hsub_int
    rw [integral_add ha_int hψ_int, integral_inner_gaussMeas (2 * s) a, zero_add,
      ψ.integral_comp_comm hsub_int,
      integral_sub (ι.integrable_comp hp_int) (integrable_const pstar),
      ι.integral_comp_comm hp_int, integral_const, probReal_univ, one_smul]
    rfl
  have hint_f1 : ∫ z, ⟪v, z⟫ * f z ∂gaussMeas d s =
      s * (T v x₀ - ⟪mstar, v⟫ + ψ (momentOp s p hp_cont hp_bd ustar ι v)) := by
    have hsplit : ∀ z, ⟪v, z⟫ * f z =
        ⟪v, z⟫ * ⟪a, z⟫ + (ψ (ι (⟪v, z⟫ • p (ustar + z))) - ψ pstar * ⟪v, z⟫) := fun z => by
      dsimp only [f]
      rw [ha_eq z, map_sub, map_smul, map_smul, smul_eq_mul]; ring
    simp_rw [hsplit]
    have ha_int : Integrable (fun z : EuclideanSpace ℝ (Fin d) => ⟪v, z⟫ * ⟪a, z⟫) (gaussMeas d s) :=
      ((integrable_norm_pow_gaussMeas d s 2).const_mul (‖v‖ * ‖a‖)).mono'
        ((continuous_const.inner continuous_id).mul (continuous_const.inner continuous_id)).aestronglyMeasurable
        (Eventually.of_forall fun z => by
          rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
          calc |⟪v, z⟫| * |⟪a, z⟫| ≤ (‖v‖ * ‖z‖) * (‖a‖ * ‖z‖) :=
                mul_le_mul (abs_real_inner_le_norm v z) (abs_real_inner_le_norm a z) (abs_nonneg _) (by positivity)
            _ = ‖v‖ * ‖a‖ * ‖z‖ ^ 2 := by ring)
    have hp_int := integrable_inner_smul_of_linear_growth s hp_cont hp_bd ustar v
    have hψp_int : Integrable (fun z => ψ (ι (⟪v, z⟫ • p (ustar + z)))) (gaussMeas d s) :=
      ψ.integrable_comp (ι.integrable_comp hp_int)
    have hc_int : Integrable (fun z : EuclideanSpace ℝ (Fin d) => ψ pstar * ⟪v, z⟫) (gaussMeas d s) :=
      (hint_norm1_s.const_mul (|ψ pstar| * ‖v‖)).mono'
        (continuous_const.mul (continuous_const.inner continuous_id)).aestronglyMeasurable
        (Eventually.of_forall fun z => by
          rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
          calc |ψ pstar| * |⟪v, z⟫| ≤ |ψ pstar| * (‖v‖ * ‖z‖) :=
                mul_le_mul_of_nonneg_left (abs_real_inner_le_norm v z) (abs_nonneg _)
            _ = |ψ pstar| * ‖v‖ * ‖z‖ := by ring)
    have hψc_int : Integrable (fun z => ψ (ι (⟪v, z⟫ • p (ustar + z))) - ψ pstar * ⟪v, z⟫)
        (gaussMeas d s) := hψp_int.sub hc_int
    rw [integral_add ha_int hψc_int, integral_sub hψp_int hc_int,
      integral_inner_mul_gaussMeas hs.le v a, integral_const_mul, integral_inner_gaussMeas s v,
      mul_zero, sub_zero, ψ.integral_comp_comm (ι.integrable_comp hp_int),
      ι.integral_comp_comm hp_int]
    have hav : ⟪v, a⟫ = T v x₀ - ⟪mstar, v⟫ := by
      rw [real_inner_comm]; exact (ha_eq v).symm
    rw [hav, momentOp_apply]
    dsimp only [momentMap]
    rw [map_smul, map_smul, smul_eq_mul, mul_add]
    congr 1; field_simp [hs.ne']
  -- Combine both signs `σ = ±1` using `integral_signed_density_le` and `LocalGaussian.signed_error`
  have hsign : ∀ σ : ℝ, |σ| ≤ 1 →
      σ * (Real.sqrt s / gaussDimConst d) *
        ((T v + Hτ v) x₀ - (⟪v, mstar⟫ - ξ (Hτ v))) ≤ g + 46 * l * (d : ℝ) * s := by
    intro σ hσ
    have hle := integral_signed_density_le hs hv hσ hf2 hh2 hf1 hh1 hfh
    rw [hint_f2, hint_f1, hint_h1] at hle
    have hsimp_coeff : σ * (gaussDimConst d * Real.sqrt s)⁻¹ *
        (s * (T v x₀ - ⟪mstar, v⟫ + ψ (momentOp s p hp_cont hp_bd ustar ι v))) =
        σ * (Real.sqrt s / gaussDimConst d) *
          (T v x₀ - ⟪mstar, v⟫ + ψ (momentOp s p hp_cont hp_bd ustar ι v)) := by
      set M : ℝ := T v x₀ - ⟪mstar, v⟫ + ψ (momentOp s p hp_cont hp_bd ustar ι v)
      have hsq : s = Real.sqrt s * Real.sqrt s := (Real.mul_self_sqrt hs.le).symm
      have hsp : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
      calc σ * (gaussDimConst d * Real.sqrt s)⁻¹ * (s * M)
          = σ * (gaussDimConst d * Real.sqrt s)⁻¹ * (Real.sqrt s * Real.sqrt s * M) := by rw [← hsq]
        _ = σ * (Real.sqrt s / gaussDimConst d) * M := by field_simp [hCpos.ne', hsp]
    rw [hsimp_coeff] at hle
    have hmain_eq : (T v + Hτ v) x₀ - (⟪v, mstar⟫ - ξ (Hτ v)) =
        (T v x₀ - ⟪mstar, v⟫ + ψ (momentOp s p hp_cont hp_bd ustar ι v)) -
          ψ (momentOp s p hp_cont hp_bd ustar ι v - Hτ v) := by
      rw [map_sub, real_inner_comm mstar v]
      change (T v x₀ + Hτ v x₀) - (⟪mstar, v⟫ - ξ (Hτ v)) =
        (T v x₀ - ⟪mstar, v⟫ + (momentOp s p hp_cont hp_bd ustar ι v x₀ +
          ξ (momentOp s p hp_cont hp_bd ustar ι v))) -
        ((momentOp s p hp_cont hp_bd ustar ι v x₀ + ξ (momentOp s p hp_cont hp_bd ustar ι v)) -
          (Hτ v x₀ + ξ (Hτ v)))
      ring
    have hmean_bd : |ψ (ι (gaussConv (2 * s) p ustar) - pstar)| ≤
        2 * ‖ι (gaussConv (2 * s) p ustar) - pstar‖ := by
      calc |ψ (ι (gaussConv (2 * s) p ustar) - pstar)|
          = ‖ψ (ι (gaussConv (2 * s) p ustar) - pstar)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖ψ‖ * ‖ι (gaussConv (2 * s) p ustar) - pstar‖ := ψ.le_opNorm _
        _ ≤ 2 * ‖ι (gaussConv (2 * s) p ustar) - pstar‖ :=
              mul_le_mul_of_nonneg_right hψ_norm (norm_nonneg _)
    have hdrift_bd : |σ * (Real.sqrt s / gaussDimConst d) *
        ψ (momentOp s p hp_cont hp_bd ustar ι v - Hτ v)| ≤
        2 * (Real.sqrt s / gaussDimConst d *
          ‖momentOp s p hp_cont hp_bd ustar ι - Hτ‖) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ Real.sqrt s / gaussDimConst d)]
      have h1 : |ψ (momentOp s p hp_cont hp_bd ustar ι v - Hτ v)| ≤
          2 * ‖momentOp s p hp_cont hp_bd ustar ι - Hτ‖ := by
        calc |ψ (momentOp s p hp_cont hp_bd ustar ι v - Hτ v)|
            = ‖ψ ((momentOp s p hp_cont hp_bd ustar ι - Hτ) v)‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖ψ‖ * ‖(momentOp s p hp_cont hp_bd ustar ι - Hτ) v‖ := ψ.le_opNorm _
          _ ≤ 2 * (‖momentOp s p hp_cont hp_bd ustar ι - Hτ‖ * ‖v‖) :=
                mul_le_mul hψ_norm ((momentOp s p hp_cont hp_bd ustar ι - Hτ).le_opNorm v)
                  (norm_nonneg _) (by norm_num)
          _ = 2 * ‖momentOp s p hp_cont hp_bd ustar ι - Hτ‖ := by rw [hv, mul_one]
      calc |σ| * (Real.sqrt s / gaussDimConst d) *
            |ψ (momentOp s p hp_cont hp_bd ustar ι v - Hτ v)|
          ≤ 1 * (Real.sqrt s / gaussDimConst d) *
            (2 * ‖momentOp s p hp_cont hp_bd ustar ι - Hτ‖) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hσ (by positivity)) h1 (abs_nonneg _) (by positivity)
        _ = 2 * (Real.sqrt s / gaussDimConst d * ‖momentOp s p hp_cont hp_bd ustar ι - Hτ‖) := by ring
    have hcost : σ * (Real.sqrt s / gaussDimConst d) *
          ((T v + Hτ v) x₀ - (⟪v, mstar⟫ - ξ (Hτ v))) - g ≤
        2 * (l * (d : ℝ) * s) +
          2 * (‖ι (gaussConv (2 * s) p ustar) - pstar‖ +
            Real.sqrt s / gaussDimConst d * ‖momentOp s p hp_cont hp_bd ustar ι - Hτ‖) := by
      have h1 := (abs_le.mp hmean_bd).1
      have h2 := (abs_le.mp hdrift_bd).1
      rw [hmain_eq, mul_sub]
      linarith
    have hm_le : ‖ι (gaussConv (2 * s) p ustar) - pstar‖ ≤ 4 * (l * (d : ℝ) * s) := by
      dsimp only [pstar]; linarith
    have hd_le : Real.sqrt s / gaussDimConst d * ‖momentOp s p hp_cont hp_bd ustar ι - Hτ‖ ≤
        18 * (l * (d : ℝ) * s) := by
      have h1 := mul_le_mul_of_nonneg_left htel (show 0 ≤ Real.sqrt s / gaussDimConst d by positivity)
      have hsq : Real.sqrt s * Real.sqrt s = s := Real.mul_self_sqrt hs.le
      calc Real.sqrt s / gaussDimConst d * ‖momentOp s p hp_cont hp_bd ustar ι - Hτ‖
          ≤ Real.sqrt s / gaussDimConst d * (18 * gaussDimConst d * (d : ℝ) * l * Real.sqrt s) := h1
        _ = 18 * (l * (d : ℝ) * (Real.sqrt s * Real.sqrt s)) := by field_simp [hCpos.ne']
        _ = 18 * (l * (d : ℝ) * s) := by rw [hsq]
    have hfin := LocalGaussian.signed_error
      (σ * (Real.sqrt s / gaussDimConst d) *
        ((T v + Hτ v) x₀ - (⟪v, mstar⟫ - ξ (Hτ v))) - g)
      ‖ι (gaussConv (2 * s) p ustar) - pstar‖
      (Real.sqrt s / gaussDimConst d * ‖momentOp s p hp_cont hp_bd ustar ι - Hτ‖)
      (l * (d : ℝ) * s)
      hcost hm_le hd_le
    linarith
  have hpos := hsign 1 (by norm_num)
  have hneg := hsign (-1) (by norm_num)
  rw [one_mul] at hpos
  rw [neg_one_mul] at hneg
  have habs : (Real.sqrt s / gaussDimConst d) *
      |(T v + Hτ v) x₀ - (⟪v, mstar⟫ - ξ (Hτ v))| =
      |(Real.sqrt s / gaussDimConst d) *
        ((T v + Hτ v) x₀ - (⟪v, mstar⟫ - ξ (Hτ v)))| := by
    rw [abs_mul, abs_of_nonneg (div_nonneg (Real.sqrt_nonneg s) hCpos.le)]
  rw [habs, abs_le]
  exact ⟨by linarith, by linarith⟩

/-! ### Part 4: Dyadic scale selection and `τ = 2^{-n} ↓ 0` compactness limit (the core construction) -/

/-- For `0 < x ≤ (1 / 2) ^ n₀`, there exists `k ≥ n₀` with `x ≤ (1 / 2) ^ k ≤ 2 * x`. -/
theorem exists_dyadic_bracket {x : ℝ} {n₀ : ℕ} (hx : 0 < x) (hle : x ≤ (1 / 2 : ℝ) ^ n₀) :
    ∃ k : ℕ, n₀ ≤ k ∧ x ≤ (1 / 2 : ℝ) ^ k ∧ (1 / 2 : ℝ) ^ k ≤ 2 * x := by
  have hlt : ∃ n : ℕ, (1 / 2 : ℝ) ^ n < x := by
    have htend : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    exact ((tendsto_order.mp htend).2 x hx).exists
  classical
  let m : ℕ := Nat.find hlt
  have hm_spec : (1 / 2 : ℝ) ^ m < x := Nat.find_spec hlt
  have hm_gt : n₀ < m := by
    by_contra hle_m
    push Not at hle_m
    have hpow : (1 / 2 : ℝ) ^ n₀ ≤ (1 / 2 : ℝ) ^ m :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hle_m
    linarith
  let k : ℕ := m - 1
  have hk_ge : n₀ ≤ k := by omega
  have hkm : k + 1 = m := by omega
  have hk_lt : k < m := by omega
  have hk_ge_x : x ≤ (1 / 2 : ℝ) ^ k := not_lt.mp (Nat.find_min hlt hk_lt)
  have hk_le_2x : (1 / 2 : ℝ) ^ k ≤ 2 * x := by
    have h1 : (1 / 2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) ^ k / 2 := by rw [pow_succ]; ring
    rw [hkm] at h1
    linarith
  exact ⟨k, hk_ge, hk_ge_x, hk_le_2x⟩

/-- Finite coordinate sum operator `v ↦ ∑ i, v i • ι (H i)` (`ℝ^d →L[ℝ] X*`). -/
noncomputable def coordSumOp {d mV : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (ι : (Fin mV → ℝ) →L[ℝ] (X →L[ℝ] ℝ)) (H : Fin d → (Fin mV → ℝ)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] (X →L[ℝ] ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => ∑ i : Fin d, v i • ι (H i)
      map_add' := fun v w => by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by simp [add_smul]
      map_smul' := fun c v => by
        rw [RingHom.id_apply, Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ => by simp [mul_smul] }

theorem coordSumOp_apply {d mV : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (ι : (Fin mV → ℝ) →L[ℝ] (X →L[ℝ] ℝ)) (H : Fin d → (Fin mV → ℝ))
    (v : EuclideanSpace ℝ (Fin d)) :
    coordSumOp ι H v = ∑ i : Fin d, v i • ι (H i) := rfl

/-- Pointwise evaluation `(ξ_n, w_n) ↦ ξ_n w_n` converges along `atTop` (avoids `Prod` topology). -/
theorem tendsto_dual_apply_of_tendsto {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ξ : ℕ → StrongDual ℝ E} {ξ₀ : StrongDual ℝ E} {w : ℕ → E} {w₀ : E}
    (hξ : Tendsto ξ atTop (𝓝 ξ₀)) (hw : Tendsto w atTop (𝓝 w₀)) :
    Tendsto (fun n => ξ n (w n)) atTop (𝓝 (ξ₀ w₀)) := by
  rw [Metric.tendsto_nhds] at hξ hw ⊢
  intro ε hε
  have hM : 0 < ‖ξ₀‖ + 1 := by positivity
  have hW : 0 < ‖w₀‖ + 1 := by positivity
  have h1 := hξ (min 1 (ε / (2 * (‖w₀‖ + 1)))) (lt_min zero_lt_one (by positivity))
  have h2 := hw (ε / (2 * (‖ξ₀‖ + 1))) (by positivity)
  filter_upwards [h1, h2] with n hnξ hnw
  rw [Real.dist_eq]
  rw [dist_eq_norm] at hnξ hnw
  have hξn_le : ‖ξ n‖ ≤ ‖ξ₀‖ + 1 := by
    have hlt1 : ‖ξ n - ξ₀‖ < 1 := hnξ.trans_le (min_le_left _ _)
    have htri : ‖ξ n‖ ≤ ‖ξ n - ξ₀‖ + ‖ξ₀‖ := by
      have : ξ n = (ξ n - ξ₀) + ξ₀ := by abel
      conv_lhs => rw [this]
      exact norm_add_le _ _
    linarith
  have hdecomp : ξ n (w n) - ξ₀ w₀ = ξ n (w n - w₀) + (ξ n - ξ₀) w₀ := by
    rw [map_sub, sub_apply]; ring
  rw [hdecomp]
  have hterm1 : |ξ n (w n - w₀)| < ε / 2 := by
    calc |ξ n (w n - w₀)| = ‖ξ n (w n - w₀)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖ξ n‖ * ‖w n - w₀‖ := (ξ n).le_opNorm _
      _ ≤ (‖ξ₀‖ + 1) * ‖w n - w₀‖ := mul_le_mul_of_nonneg_right hξn_le (norm_nonneg _)
      _ < (‖ξ₀‖ + 1) * (ε / (2 * (‖ξ₀‖ + 1))) := mul_lt_mul_of_pos_left hnw hM
      _ = ε / 2 := by field_simp [hM.ne']
  have hterm2 : |(ξ n - ξ₀) w₀| < ε / 2 := by
    have hξ_eps : ‖ξ n - ξ₀‖ < ε / (2 * (‖w₀‖ + 1)) := hnξ.trans_le (min_le_right _ _)
    calc |(ξ n - ξ₀) w₀| = ‖(ξ n - ξ₀) w₀‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖ξ n - ξ₀‖ * ‖w₀‖ := (ξ n - ξ₀).le_opNorm _
      _ ≤ ‖ξ n - ξ₀‖ * (‖w₀‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
      _ < (ε / (2 * (‖w₀‖ + 1))) * (‖w₀‖ + 1) := mul_lt_mul_of_pos_right hξ_eps hW
      _ = ε / 2 := by field_simp [hW.ne']
  exact (abs_add_le _ _).trans_lt (by linarith)

/-- From the family of dyadic unweighted bounds `(12)` for all `k ≥ n₀` together with attainment
`U y = ‖U‖`, deduce both the exact slope identity `Q v y = ⟪v, k⟫` and the quadratic upper bound
`‖U + Q h‖ ≤ ‖U‖ + ⟪k, h⟫ + A ‖h‖² / 2` on `‖h‖ ≤ √s₀ / C`. -/
theorem quad_and_slope_of_dyadic_bounds {d : ℕ} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (U : X →L[ℝ] ℝ) (Q : EuclideanSpace ℝ (Fin d) →L[ℝ] (X →L[ℝ] ℝ))
    (k_lim : EuclideanSpace ℝ (Fin d)) (y : X) (n₀ : ℕ) {l A : ℝ}
    (hl : 0 < l) (hA : 0 < A) (hbudget : 512 * (d : ℝ) * (gaussDimConst d) ^ 2 * l = A)
    (hy_norm : ‖y‖ ≤ 1) (hy_att : U y = ‖U‖)
    (h12_lim : ∀ (k_idx : ℕ), n₀ ≤ k_idx → ∀ x₀ : X, ‖x₀‖ ≤ 1 →
      ∀ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 →
        (Real.sqrt ((1 / 2 : ℝ) ^ k_idx) / gaussDimConst d) * |Q v x₀ - ⟪v, k_lim⟫| ≤
          (‖U‖ - U x₀) + 46 * l * (d : ℝ) * (1 / 2 : ℝ) ^ k_idx) :
    (∀ v : EuclideanSpace ℝ (Fin d), Q v y = ⟪v, k_lim⟫) ∧
    (∀ h : EuclideanSpace ℝ (Fin d), ‖h‖ ≤ Real.sqrt ((1 / 2 : ℝ) ^ n₀) / gaussDimConst d →
      ‖U + Q h‖ ≤ ‖U‖ + ⟪k_lim, h⟫ + A * ‖h‖ ^ 2 / 2) := by
  have hCpos : 0 < gaussDimConst d := gaussDimConst_pos d
  set s₀ : ℝ := (1 / 2 : ℝ) ^ n₀
  have hs₀_pos : 0 < s₀ := by dsimp only [s₀]; positivity
  have hQy : ∀ v : EuclideanSpace ℝ (Fin d), Q v y = ⟪v, k_lim⟫ := by
    have hunit : ∀ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 → Q v y = ⟪v, k_lim⟫ := by
      intro v hv
      by_contra hne
      set δv : ℝ := |Q v y - ⟪v, k_lim⟫|
      have hδv : 0 < δv := abs_pos.mpr (sub_ne_zero.mpr hne)
      have hstep : ∀ k_idx : ℕ, n₀ ≤ k_idx →
          δv ≤ 46 * l * (d : ℝ) * gaussDimConst d * Real.sqrt ((1 / 2 : ℝ) ^ k_idx) := by
        intro k_idx hk_ge
        have h1 := h12_lim k_idx hk_ge y hy_norm v hv
        rw [hy_att, sub_self, zero_add] at h1
        set s : ℝ := (1 / 2 : ℝ) ^ k_idx
        have hs_pos : 0 < s := by positivity
        have hsp : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs_pos
        have hmul := mul_le_mul_of_nonneg_left h1 (show 0 ≤ gaussDimConst d / Real.sqrt s by positivity)
        have hlhs_c : gaussDimConst d / Real.sqrt s * (Real.sqrt s / gaussDimConst d * δv) = δv := by
          field_simp [hCpos.ne', hsp.ne']
        have hrhs_c : gaussDimConst d / Real.sqrt s * (46 * l * (d : ℝ) * s) =
            46 * l * (d : ℝ) * gaussDimConst d * Real.sqrt s := by
          have hsq : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs_pos.le
          field_simp [hsp.ne']; rw [hsq]; ring
        dsimp only [δv] at hlhs_c ⊢
        linarith
      have htend : Tendsto (fun k_idx : ℕ =>
          46 * l * (d : ℝ) * gaussDimConst d * Real.sqrt ((1 / 2 : ℝ) ^ k_idx)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n : ℕ => Real.sqrt ((1 / 2 : ℝ) ^ n)) atTop (𝓝 (Real.sqrt 0)) :=
          (Real.continuous_sqrt.tendsto 0).comp
            (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
        rw [Real.sqrt_zero] at h1
        simpa using h1.const_mul (46 * l * (d : ℝ) * gaussDimConst d)
      have hle0 : δv ≤ 0 := ge_of_tendsto htend (Filter.eventually_atTop.mpr ⟨n₀, hstep⟩)
      linarith
    intro v
    by_cases hv0 : v = 0
    · simp [hv0]
    · have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      have h1 := hunit (‖v‖⁻¹ • v) (by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvpos.le), inv_mul_cancel₀ hvpos.ne'])
      rw [map_smul, smul_apply, smul_eq_mul, inner_smul_left,
        RCLike.conj_to_real] at h1
      exact mul_left_cancel₀ (inv_ne_zero hvpos.ne') h1
  have hquad_bd : ∀ h : EuclideanSpace ℝ (Fin d), ‖h‖ ≤ Real.sqrt s₀ / gaussDimConst d →
      ‖U + Q h‖ ≤ ‖U‖ + ⟪k_lim, h⟫ + A * ‖h‖ ^ 2 / 2 := by
    intro h hh
    by_cases hh0 : h = 0
    · subst hh0; simp
    have hhpos : 0 < ‖h‖ := norm_pos_iff.mpr hh0
    set v : EuclideanSpace ℝ (Fin d) := ‖h‖⁻¹ • h
    have hv : ‖v‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hhpos.le), inv_mul_cancel₀ hhpos.ne']
    have hCh_le : (gaussDimConst d * ‖h‖) ^ 2 ≤ s₀ := by
      have h1 : gaussDimConst d * ‖h‖ ≤ Real.sqrt s₀ := (le_div_iff₀' hCpos).mp hh
      have h2 := pow_le_pow_left₀ (by positivity) h1 2
      rwa [Real.sq_sqrt hs₀_pos.le] at h2
    obtain ⟨k_idx, hk_ge, hk_lo, hk_hi⟩ :=
      exists_dyadic_bracket (by positivity : 0 < (gaussDimConst d * ‖h‖) ^ 2) hCh_le
    set s : ℝ := (1 / 2 : ℝ) ^ k_idx
    have hs_pos : 0 < s := by positivity
    have hsqrt_lo : gaussDimConst d * ‖h‖ ≤ Real.sqrt s := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ gaussDimConst d * ‖h‖)]
      exact Real.sqrt_le_sqrt hk_lo
    have hsqrt_hi : (Real.sqrt s) ^ 2 ≤ 2 * (gaussDimConst d) ^ 2 * ‖h‖ ^ 2 := by
      rw [Real.sq_sqrt hs_pos.le]; linarith [show 2 * (gaussDimConst d * ‖h‖) ^ 2 =
        2 * (gaussDimConst d) ^ 2 * ‖h‖ ^ 2 by ring]
    have hpoint : ∀ x₀ : X, ‖x₀‖ ≤ 1 → (U + Q h) x₀ ≤ ‖U‖ + ⟪k_lim, h⟫ + A * ‖h‖ ^ 2 / 2 := by
      intro x₀ hx₀
      have h12 : (Real.sqrt s / gaussDimConst d) * |Q v x₀ - ⟪v, k_lim⟫| ≤
          (‖U‖ - U x₀) + 46 * l * (d : ℝ) * s := h12_lim k_idx hk_ge x₀ hx₀ v hv
      have hsel := LocalGaussian.select_scale |Q v x₀ - ⟪v, k_lim⟫| (‖U‖ - U x₀) (l * (d : ℝ))
        ‖h‖ (gaussDimConst d) (Real.sqrt s) hCpos (abs_nonneg _) (by positivity)
        hsqrt_lo hsqrt_hi (by rw [Real.sq_sqrt hs_pos.le]; linarith)
      have hbud := LocalGaussian.budget A (d : ℝ) (gaussDimConst d) l hA hbudget
      have hQh_eq : Q h x₀ - ⟪k_lim, h⟫ = ‖h‖ * (Q v x₀ - ⟪v, k_lim⟫) := by
        have hh_eq : h = ‖h‖ • v := by dsimp only [v]; rw [smul_inv_smul₀ hhpos.ne']
        conv_lhs => rw [hh_eq]
        rw [map_smul, smul_apply, smul_eq_mul, inner_smul_right,
          real_inner_comm k_lim v]; ring
      have hle_abs : Q h x₀ - ⟪k_lim, h⟫ ≤ ‖h‖ * |Q v x₀ - ⟪v, k_lim⟫| := by
        rw [hQh_eq]; exact mul_le_mul_of_nonneg_left (le_abs_self _) hhpos.le
      have hbud_mul : 92 * (l * (d : ℝ)) * (gaussDimConst d) ^ 2 * ‖h‖ ^ 2 ≤ A * ‖h‖ ^ 2 / 2 := by
        have := mul_le_mul_of_nonneg_right hbud.le (sq_nonneg ‖h‖); linarith
      change U x₀ + Q h x₀ ≤ _
      linarith
    have hrhs_nn : 0 ≤ ‖U‖ + ⟪k_lim, h⟫ + A * ‖h‖ ^ 2 / 2 := by
      have h0 := hpoint 0 (by simp)
      simp at h0; exact h0
    refine ContinuousLinearMap.opNorm_le_bound _ hrhs_nn fun x => ?_
    by_cases hx0 : x = 0
    · simp [hx0]
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hpos_x := hpoint (‖x‖⁻¹ • x)
      (by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hxpos.le), inv_mul_cancel₀ hxpos.ne'])
    have hneg_x := hpoint (-(‖x‖⁻¹ • x))
      (by rw [norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hxpos.le), inv_mul_cancel₀ hxpos.ne'])
    rw [map_smul, smul_eq_mul] at hpos_x
    rw [map_neg, map_smul, smul_eq_mul] at hneg_x
    have habs_x : |(U + Q h) x| ≤ (‖U‖ + ⟪k_lim, h⟫ + A * ‖h‖ ^ 2 / 2) * ‖x‖ := by
      rw [abs_le]
      have h1 := mul_le_mul_of_nonneg_left hpos_x hxpos.le
      have h2 := mul_le_mul_of_nonneg_left hneg_x hxpos.le
      rw [← mul_assoc, mul_inv_cancel₀ hxpos.ne', one_mul] at h1
      rw [mul_neg, ← mul_assoc, mul_inv_cancel₀ hxpos.ne', one_mul] at h2
      exact ⟨by linarith, by linarith⟩
    simpa [Real.norm_eq_abs] using habs_x
  exact ⟨hQy, hquad_bd⟩

/-- Helper packaging the finite-dimensional splitting subspace `E`, `δ = 3/4` head `J_E`,
finite-dimensional chart `ι : (Fin mV → ℝ) →L[ℝ] X*` of `E⊥ ∩ span({R} ∪ range T ∪ coordDual j '' J_E)`,
separating points `x_sep`, and small regularizer weight `β`. -/
theorem exists_finite_dim_annihilator_chart {Γ X : Type*} {d : ℕ} [DecidableEq Γ]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (j : X →ₗᵢ[ℝ] lp (fun _ : Γ => ℝ) ⊤)
    (hj : ∀ x : X, Tendsto (fun γ : Γ => j x γ) cofinite (𝓝 (0 : ℝ)))
    (R : X →L[ℝ] ℝ) (T : EuclideanSpace ℝ (Fin d) →L[ℝ] (X →L[ℝ] ℝ))
    {R_split B_split e_target : ℝ} (hR : 0 ≤ R_split) (hB : 0 ≤ B_split) (he : 0 < e_target) :
    ∃ (E : Submodule ℝ X) (J_E : Finset Γ) (mV : ℕ) (ι : (Fin mV → ℝ) →L[ℝ] (X →L[ℝ] ℝ))
      (m_sep : ℕ) (x_sep : Fin m_sep → X) (β c_coerc : ℝ),
      FiniteDimensional ℝ E ∧
      (∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ ≤ R_split →
        ∀ p : X →L[ℝ] ℝ, (∀ e ∈ E, p e = 0) → ‖p‖ ≤ B_split →
          ‖R + T u‖ + ‖p‖ - e_target ≤ ‖R + T u + p‖) ∧
      (∀ e ∈ E, ‖e‖ ≤ 2 → ∀ γ : Γ, γ ∉ J_E → |j e γ| ≤ (1 - (3 / 4 : ℝ)) / 2) ∧
      Function.Injective ι ∧
      (∀ q : Fin mV → ℝ, ∀ e ∈ E, ι q e = 0) ∧
      (∀ p : X →L[ℝ] ℝ, (∀ e ∈ E, p e = 0) →
        p ∈ Submodule.span ℝ (({R} ∪ Set.range T) ∪ Set.image (coordDual j) (J_E : Set Γ)) →
        p ∈ LinearMap.range ι.toLinearMap) ∧
      (∀ i : Fin m_sep, ‖x_sep i‖ ≤ 1) ∧
      (∀ p ∈ LinearMap.range ι.toLinearMap, (∀ i : Fin m_sep, p (x_sep i) = 0) → p = 0) ∧
      0 < β ∧ 2 * β * (m_sep : ℝ) * (4 * (‖R‖ + ‖T‖)) ≤ 1 / 4 ∧
      0 < c_coerc ∧ (∀ c : Fin mV → ℝ, c_coerc * ‖c‖ ≤ ‖ι c‖) := by
  obtain ⟨E, hE_fin, hE_split⟩ := multidim_uniform_splitting j hj R T hR hB he
  have : FiniteDimensional ℝ E := hE_fin
  have hJE_ex : ∃ J_E : Finset Γ,
      ∀ e ∈ E, ‖e‖ ≤ 2 → ∀ γ : Γ, γ ∉ J_E → |j e γ| ≤ (1 - (3 / 4 : ℝ)) / 2 := by
    have hcomp : IsCompact {e : E | ‖e.1‖ ≤ 2} := isCompact_submodule_norm_le E 2
    have hη : (0 : ℝ) < (1 - (3 / 4 : ℝ)) / 4 := by norm_num
    have hcover : {e : E | ‖e.1‖ ≤ 2} ⊆ ⋃ e : E, ball e ((1 - (3 / 4 : ℝ)) / 4) :=
      fun e _ => Set.mem_iUnion.mpr ⟨e, mem_ball_self hη⟩
    obtain ⟨F_E, hF_cover⟩ := hcomp.elim_finite_subcover
      (fun e : E => ball e ((1 - (3 / 4 : ℝ)) / 4)) (fun _ => isOpen_ball) hcover
    have hfin_e : ∀ e : E, ∃ J : Finset Γ, ∀ γ : Γ, γ ∉ J → |j e.1 γ| ≤ (1 - (3 / 4 : ℝ)) / 4 := by
      intro e
      have hf : {γ : Γ | ¬ |j e.1 γ| < (1 - (3 / 4 : ℝ)) / 4}.Finite :=
        Filter.eventually_cofinite.mp (Metric.tendsto_nhds.mp (hj e.1) _ hη |>.mono
          fun γ hγ => by simpa [Real.dist_eq] using hγ)
      refine ⟨hf.toFinset, fun γ hγ => ?_⟩
      have hnot : γ ∉ {γ : Γ | ¬ |j e.1 γ| < (1 - (3 / 4 : ℝ)) / 4} := by
        simpa [Set.Finite.mem_toFinset] using hγ
      exact (not_not.mp hnot).le
    choose J_of hJ_of using hfin_e
    refine ⟨F_E.biUnion J_of, fun e heE he2 γ hγ => ?_⟩
    have hmem := hF_cover (show (⟨e, heE⟩ : E) ∈ {e : E | ‖e.1‖ ≤ 2} from he2)
    simp only [Set.mem_iUnion] at hmem
    obtain ⟨e₀, he₀F, he_ball⟩ := hmem
    have hγ₀ : γ ∉ J_of e₀ := fun h => hγ (Finset.mem_biUnion.mpr ⟨e₀, he₀F, h⟩)
    have h1 := hJ_of e₀ γ hγ₀
    have h2 : |j (e - e₀.1) γ| ≤ (1 - (3 / 4 : ℝ)) / 4 := by
      have hd : ‖e - e₀.1‖ < (1 - (3 / 4 : ℝ)) / 4 := by
        simpa [Metric.mem_ball, dist_eq_norm] using he_ball
      have hcoord : |j (e - e₀.1) γ| ≤ ‖e - e₀.1‖ := by
        calc |j (e - e₀.1) γ| = ‖j (e - e₀.1) γ‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖j (e - e₀.1)‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero (j (e - e₀.1)) γ
          _ = ‖e - e₀.1‖ := j.norm_map _
      exact hcoord.trans hd.le
    have htri : |j e γ| ≤ |j (e - e₀.1) γ| + |j e₀.1 γ| := by
      have : j e γ = j (e - e₀.1) γ + j e₀.1 γ := by
        have h1' : e = (e - e₀.1) + e₀.1 := by abel
        conv_lhs => rw [h1']
        rw [map_add, lp.coeFn_add, Pi.add_apply]
      rw [this]; exact abs_add_le _ _
    linarith
  obtain ⟨J_E, hJ_E⟩ := hJE_ex
  let D : Submodule ℝ (X →L[ℝ] ℝ) :=
    { carrier := {p | ∀ e ∈ E, p e = 0}
      add_mem' := fun {a b} ha hb e he => by simp [ha e he, hb e he]
      zero_mem' := fun _ _ => rfl
      smul_mem' := fun c {a} ha e he => by simp [ha e he] }
  let S_gen : Submodule ℝ (X →L[ℝ] ℝ) :=
    Submodule.span ℝ (({R} ∪ Set.range T) ∪ Set.image (coordDual j) (J_E : Set Γ))
  let S_big : Submodule ℝ (X →L[ℝ] ℝ) :=
    (Submodule.span ℝ ({R} : Set (X →L[ℝ] ℝ)) ⊔ LinearMap.range T.toLinearMap) ⊔
      Submodule.span ℝ (Set.image (coordDual j) (J_E : Set Γ))
  have hS_big_fin : FiniteDimensional ℝ S_big := by
    have : FiniteDimensional ℝ (Submodule.span ℝ ({R} : Set (X →L[ℝ] ℝ))) :=
      FiniteDimensional.span_of_finite ℝ (Set.finite_singleton R)
    have : FiniteDimensional ℝ (LinearMap.range T.toLinearMap) :=
      Module.Finite.range T.toLinearMap
    have : FiniteDimensional ℝ (Submodule.span ℝ (Set.image (coordDual j) (J_E : Set Γ))) :=
      FiniteDimensional.span_of_finite ℝ (J_E.finite_toSet.image (coordDual j))
    have : FiniteDimensional ℝ ↥(Submodule.span ℝ ({R} : Set (X →L[ℝ] ℝ)) ⊔ LinearMap.range T.toLinearMap) :=
      Submodule.finiteDimensional_sup _ _
    exact Submodule.finiteDimensional_sup _ _
  have hS_gen_fin : FiniteDimensional ℝ S_gen := by
    have hle : S_gen ≤ S_big := by
      refine Submodule.span_le.mpr ?_
      rintro φ ((rfl | ⟨u, rfl⟩) | ⟨γ, hγ, rfl⟩)
      · exact Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.subset_span rfl))
      · exact Submodule.mem_sup_left (Submodule.mem_sup_right ⟨u, rfl⟩)
      · exact Submodule.mem_sup_right (Submodule.subset_span ⟨γ, hγ, rfl⟩)
    have heq : S_gen ⊓ S_big = S_gen := inf_eq_left.mpr hle
    have hinf : FiniteDimensional ℝ (S_gen ⊓ S_big : Submodule ℝ (X →L[ℝ] ℝ)) :=
      @finiteDimensional_inf_right (X →L[ℝ] ℝ) _ _ S_gen S_big hS_big_fin
    rwa [heq] at hinf
  let V : Submodule ℝ (X →L[ℝ] ℝ) := D ⊓ S_gen
  have hV_fin : FiniteDimensional ℝ V :=
    @finiteDimensional_inf_right (X →L[ℝ] ℝ) _ _ D S_gen hS_gen_fin
  have : FiniteDimensional ℝ V := hV_fin
  let mV : ℕ := Module.finrank ℝ V
  let bV := (@normedFinBasis (↥V) _ _ hV_fin).equivFun
  let ι : (Fin mV → ℝ) →L[ℝ] (X →L[ℝ] ℝ) :=
    (V.subtype.comp bV.symm.toLinearMap).toContinuousLinearMap
  have hι_inj : Function.Injective ι := Subtype.val_injective.comp bV.symm.injective
  have hι_ann : ∀ q : Fin mV → ℝ, ∀ e ∈ E, ι q e = 0 := fun q e he => (bV.symm q).2.1 e he
  have hι_head : ∀ p : X →L[ℝ] ℝ, (∀ e ∈ E, p e = 0) → p ∈ S_gen →
      p ∈ LinearMap.range ι.toLinearMap := fun p hpD hpS =>
    ⟨bV ⟨p, hpD, hpS⟩, by change (bV.symm (bV ⟨p, hpD, hpS⟩)).1 = p; simp⟩
  have hι_range : LinearMap.range ι.toLinearMap = V := by
    ext p; constructor
    · rintro ⟨q, rfl⟩; exact (bV.symm q).2
    · intro hp; exact hι_head p hp.1 hp.2
  obtain ⟨m_sep, x_sep, hx_norm, hx_sep⟩ := exists_separating_points V
  have hsep_range : ∀ p ∈ LinearMap.range ι.toLinearMap, (∀ i : Fin m_sep, p (x_sep i) = 0) → p = 0 := by
    rw [hι_range]; exact hx_sep
  set β : ℝ := 1 / (4 * (2 * (m_sep : ℝ) * (4 * (‖R‖ + ‖T‖)) + 1))
  have hβ_pos : 0 < β := by dsimp only [β]; positivity
  have hβ_small : 2 * β * (m_sep : ℝ) * (4 * (‖R‖ + ‖T‖)) ≤ 1 / 4 := by
    dsimp only [β]
    have hden : 0 < 2 * (m_sep : ℝ) * (4 * (‖R‖ + ‖T‖)) + 1 := by positivity
    calc 2 * (1 / (4 * (2 * (m_sep : ℝ) * (4 * (‖R‖ + ‖T‖)) + 1))) *
          (m_sep : ℝ) * (4 * (‖R‖ + ‖T‖))
        = (2 * (m_sep : ℝ) * (4 * (‖R‖ + ‖T‖))) /
            (4 * (2 * (m_sep : ℝ) * (4 * (‖R‖ + ‖T‖)) + 1)) := by ring
      _ ≤ (2 * (m_sep : ℝ) * (4 * (‖R‖ + ‖T‖)) + 1) /
            (4 * (2 * (m_sep : ℝ) * (4 * (‖R‖ + ‖T‖)) + 1)) :=
            div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ = 1 / 4 := by field_simp [hden.ne']
  obtain ⟨c_coerc, hc_pos, hc_bd⟩ := exists_coercive_bound ι hι_inj
  exact ⟨E, J_E, mV, ι, m_sep, x_sep, β, c_coerc,
    hE_fin, hE_split, hJ_E, hι_inj, hι_ann, hι_head, hx_norm, hsep_range, hβ_pos, hβ_small, hc_pos, hc_bd⟩

/-- Helper proving the four `< ε` approximation inequalities for the limit tuple `(U, D₀, Q, k)`. -/
theorem unweighted_limit_errors {d mV : ℕ} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (R : X →L[ℝ] ℝ) (T : EuclideanSpace ℝ (Fin d) →L[ℝ] (X →L[ℝ] ℝ))
    (mvec : EuclideanSpace ℝ (Fin d))
    (ι : (Fin mV → ℝ) →L[ℝ] (X →L[ℝ] ℝ))
    (u_lim : EuclideanSpace ℝ (Fin d)) (p_lim : Fin mV → ℝ) (H_lim : Fin d → (Fin mV → ℝ))
    (ξ_lim : StrongDual ℝ (X →L[ℝ] ℝ)) {l ε e_target : ℝ}
    (hl : 0 < l) (hε : 0 < ε) (he_le : e_target ≤ ε / 8)
    (hu_lim_le : ‖u_lim‖ ≤ ε / (4 * (‖T‖ + l + 1)))
    (hp_lim_le : ‖ι p_lim‖ ≤ 2 * e_target)
    (hH_op_norm : ‖coordSumOp ι H_lim‖ ≤ ε / 2)
    (hξ_norm : ‖ξ_lim‖ ≤ 1 / 4) :
    let U : X →L[ℝ] ℝ := (R + T u_lim) + ι p_lim
    let Q : EuclideanSpace ℝ (Fin d) →L[ℝ] (X →L[ℝ] ℝ) := T + coordSumOp ι H_lim
    let k_lim : EuclideanSpace ℝ (Fin d) :=
      (mvec + l • u_lim) - WithLp.toLp 2 (fun i : Fin d => ξ_lim (ι (H_lim i)))
    ‖U - R‖ < ε ∧ |‖U‖ - ‖R‖| < ε ∧ ‖Q - T‖ < ε ∧ ‖k_lim - mvec‖ < ε := by
  intro U Q k_lim
  let H_op : EuclideanSpace ℝ (Fin d) →L[ℝ] (X →L[ℝ] ℝ) := coordSumOp ι H_lim
  have hU_err : ‖U - R‖ < ε := by
    have hrw : U - R = T u_lim + ι p_lim := by dsimp only [U]; abel
    rw [hrw]
    have hTu : ‖T u_lim‖ ≤ ε / 4 := by
      calc ‖T u_lim‖ ≤ ‖T‖ * ‖u_lim‖ := T.le_opNorm _
        _ ≤ (‖T‖ + l + 1) * (ε / (4 * (‖T‖ + l + 1))) :=
              mul_le_mul (by linarith) hu_lim_le (norm_nonneg _) (by positivity)
        _ = ε / 4 := by field_simp [show ‖T‖ + l + 1 ≠ 0 by positivity]
    have hpe : 2 * e_target ≤ ε / 4 := by linarith
    calc ‖T u_lim + ι p_lim‖ ≤ ‖T u_lim‖ + ‖ι p_lim‖ := norm_add_le _ _
      _ ≤ ε / 4 + ε / 4 := add_le_add hTu (hp_lim_le.trans hpe)
      _ < ε := by linarith
  have hD₀_err : |‖U‖ - ‖R‖| < ε :=
    (abs_norm_sub_norm_le U R).trans_lt hU_err
  have hQ_err : ‖Q - T‖ < ε := by
    have : Q - T = H_op := by dsimp only [Q, H_op]; abel
    rw [this]; linarith [hH_op_norm]
  have hk_err : ‖k_lim - mvec‖ < ε := by
    have hrw : k_lim - mvec = l • u_lim - WithLp.toLp 2 (fun i : Fin d => ξ_lim (ι (H_lim i))) := by
      dsimp only [k_lim]; abel
    rw [hrw]
    have hlu : ‖l • u_lim‖ ≤ ε / 4 := by
      rw [norm_smul, Real.norm_of_nonneg hl.le]
      calc l * ‖u_lim‖ ≤ (‖T‖ + l + 1) * (ε / (4 * (‖T‖ + l + 1))) :=
            mul_le_mul (by linarith [norm_nonneg T]) hu_lim_le (norm_nonneg _) (by positivity)
        _ = ε / 4 := by field_simp [show ‖T‖ + l + 1 ≠ 0 by positivity]
    set w_ξ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i : Fin d => ξ_lim (ι (H_lim i)))
    have hw_ξ : ‖w_ξ‖ ≤ ε / 8 := by
      by_cases hw0 : w_ξ = 0
      · simp [hw0]; positivity
      have hwpos : 0 < ‖w_ξ‖ := norm_pos_iff.mpr hw0
      have hsq : ‖w_ξ‖ ^ 2 = ξ_lim (H_op w_ξ) := by
        rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
        dsimp only [H_op]
        rw [coordSumOp_apply, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [RCLike.inner_apply, conj_trivial, map_smul, smul_eq_mul]
      have h1 : ‖w_ξ‖ ^ 2 ≤ (1 / 4 : ℝ) * (ε / 2) * ‖w_ξ‖ := by
        rw [hsq]
        calc ξ_lim (H_op w_ξ) ≤ |ξ_lim (H_op w_ξ)| := le_abs_self _
          _ = ‖ξ_lim (H_op w_ξ)‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖ξ_lim‖ * ‖H_op w_ξ‖ := ξ_lim.le_opNorm _
          _ ≤ (1 / 4 : ℝ) * (‖H_op‖ * ‖w_ξ‖) :=
                mul_le_mul hξ_norm (H_op.le_opNorm w_ξ) (norm_nonneg _) (by norm_num)
          _ ≤ (1 / 4 : ℝ) * ((ε / 2) * ‖w_ξ‖) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hH_op_norm (norm_nonneg _)) (by norm_num)
          _ = (1 / 4 : ℝ) * (ε / 2) * ‖w_ξ‖ := by ring
      nlinarith
    calc ‖l • u_lim - w_ξ‖ ≤ ‖l • u_lim‖ + ‖w_ξ‖ := norm_sub_le _ _
      _ ≤ ε / 4 + ε / 8 := add_le_add hlu hw_ξ
      _ < ε := by linarith
  exact ⟨hU_err, hD₀_err, hQ_err, hk_err⟩

/-- **the core construction (Main Unweighted Limit Theorem):**
For `0 < d`, `R, T, m`, `0 < a₀ ≤ 1 / 2`, `0 < l`, `0 < A` with
`512 * d * (gaussDimConst d)² * l = A`, and `(4)` on `‖u‖ ≤ 2 a₀`,
there exists a FIXED dyadic variance `s₀ ∈ (0, 1]` (independent of `ε`!) such that for EVERY
`ε > 0`, there exist `U : X*`, `D₀ : ℝ`, `Q : ℝ^d →L[ℝ] X*`, `k : ℝ^d`, and `y : X` with:
1. `‖U - R‖ < ε`, `|D₀ - ‖R‖| < ε`, `‖Q - T‖ < ε`, `‖k - m‖ < ε`,
2. `‖y‖ ≤ 1`, `D₀ = ‖U‖`, `U y = D₀`, `∀ v, Q v y = ⟪v, k⟫`,
3. `∀ h : ℝ^d, ‖h‖ ≤ √s₀ / C → ‖U + Q h‖ ≤ D₀ + ⟪k, h⟫ + A * ‖h‖² / 2`. -/
theorem exists_unweighted_attaining_limit {Γ X : Type*} {d : ℕ} [DecidableEq Γ]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (j : X →ₗᵢ[ℝ] lp (fun _ : Γ => ℝ) ⊤)
    (hj : ∀ x : X, Tendsto (fun γ : Γ => j x γ) cofinite (𝓝 (0 : ℝ)))
    (hd : 0 < d)
    (R : X →L[ℝ] ℝ) (T : EuclideanSpace ℝ (Fin d) →L[ℝ] (X →L[ℝ] ℝ))
    (mvec : EuclideanSpace ℝ (Fin d))
    {a₀ l A : ℝ} (ha₀ : 0 < a₀) (ha₀_half : a₀ ≤ 1 / 2) (hl : 0 < l) (hA : 0 < A)
    (hbudget : 512 * (d : ℝ) * (gaussDimConst d) ^ 2 * l = A)
    (h4 : ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ ≤ 2 * a₀ →
      ‖R + T u‖ ≤ ‖R‖ + ⟪mvec, u⟫ + l * ‖u‖ ^ 2 / 4) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ s₀ ≤ 1 ∧
      ∀ ε : ℝ, 0 < ε →
        ∃ (U : X →L[ℝ] ℝ) (D₀ : ℝ) (Q : EuclideanSpace ℝ (Fin d) →L[ℝ] (X →L[ℝ] ℝ))
          (k : EuclideanSpace ℝ (Fin d)) (y : X),
          ‖U - R‖ < ε ∧ |D₀ - ‖R‖| < ε ∧ ‖Q - T‖ < ε ∧ ‖k - mvec‖ < ε ∧
          D₀ = ‖U‖ ∧ ‖y‖ ≤ 1 ∧ U y = D₀ ∧ (∀ v, Q v y = ⟪v, k⟫) ∧
          ∀ h : EuclideanSpace ℝ (Fin d), ‖h‖ ≤ Real.sqrt s₀ / gaussDimConst d →
            ‖U + Q h‖ ≤ D₀ + ⟪k, h⟫ + A * ‖h‖ ^ 2 / 2 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hCpos : 0 < gaussDimConst d := gaussDimConst_pos d
  -- Fix `K₀` and dyadic `s₀ = (1 / 2)^n₀ ≤ 1` INDEPENDENT of `ε`!
  set K₀ : ℝ := quarticConst R T mvec l a₀
  have hK₀_nn : 0 ≤ K₀ := quarticConst_nonneg R T mvec hl.le ha₀
  have hn₀_ex : ∃ n₀ : ℕ, 3 * K₀ * (d : ℝ) * ((d : ℝ) + 2) * (1 / 2 : ℝ) ^ n₀ ≤ l * (d : ℝ) / 2 := by
    have htend : Tendsto (fun n : ℕ => (3 * K₀ * (d : ℝ) * ((d : ℝ) + 2)) * (1 / 2 : ℝ) ^ n)
        atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (3 * K₀ * (d : ℝ) * ((d : ℝ) + 2))
    obtain ⟨n₀, hn₀⟩ := ((tendsto_order.mp htend).2 (l * (d : ℝ) / 2) (by positivity)).exists
    exact ⟨n₀, hn₀.le⟩
  obtain ⟨n₀, hn₀⟩ := hn₀_ex
  set s₀ : ℝ := (1 / 2 : ℝ) ^ n₀
  have hs₀_pos : 0 < s₀ := by positivity
  have hs₀_le1 : s₀ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  refine ⟨s₀, hs₀_pos, hs₀_le1, fun ε hε => ?_⟩
  -- Choose dyadic `s₁ = (1/2)^n₁ ≤ s₀` (`n₁ ≥ n₀`) so `18 C d l √s₁ ≤ ε / 4`
  have hn₁_ex : ∃ n₁ : ℕ, n₀ ≤ n₁ ∧
      18 * gaussDimConst d * (d : ℝ) * l * Real.sqrt ((1 / 2 : ℝ) ^ n₁) ≤ ε / 4 := by
    have htend : Tendsto (fun n : ℕ =>
        (18 * gaussDimConst d * (d : ℝ) * l) * Real.sqrt ((1 / 2 : ℝ) ^ n)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => Real.sqrt ((1 / 2 : ℝ) ^ n)) atTop (𝓝 (Real.sqrt 0)) :=
        (Real.continuous_sqrt.tendsto 0).comp
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
      rw [Real.sqrt_zero] at h1
      simpa using h1.const_mul (18 * gaussDimConst d * (d : ℝ) * l)
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) (ε / 4) (by linarith)
    refine ⟨max n₀ N, le_max_left _ _, ?_⟩
    have h1 := hN (max n₀ N) (le_max_right _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
    exact h1.le
  obtain ⟨n₁, hn₁_ge, hn₁_small⟩ := hn₁_ex
  set s₁ : ℝ := (1 / 2 : ℝ) ^ n₁
  have hs₁_pos : 0 < s₁ := by positivity
  have hs₁_le_s₀ : s₁ ≤ s₀ := pow_le_pow_of_le_one (by norm_num) (by norm_num) hn₁_ge
  -- Obtain `R_cut ≥ 1` and `e_cut > 0` for `‖H_{s₁}‖ ≤ ε / 4`
  obtain ⟨R_cut, e_cut, hR_cut1, he_cut_pos, hmoment_small⟩ :=
    momentOp_small_of_splitting R T hs₁_pos ha₀.le (show 0 < ε / 4 by linarith)
  -- Choose splitting accuracy `e` so all errors on `closedBall 0 (a₀ + R_cut)` are tiny
  set R_split : ℝ := max (2 * a₀) (a₀ + R_cut)
  set B_split : ℝ := 4 * (‖R‖ + ‖T‖ * R_split)
  set e_target : ℝ := min (min e_cut (l * a₀ ^ 2 / 16))
    (min (ε / 8) (l * (ε / (4 * (‖T‖ + l + 1))) ^ 2 / 16))
  have he_pos : 0 < e_target := by
    dsimp only [e_target]
    refine lt_min (lt_min he_cut_pos (by positivity)) (lt_min (by positivity) (by positivity))
  -- Build finite-dim splitting `E`, `δ = 3/4` head `J_E`, chart `ι`, separating points `x_sep`, `β`
  obtain ⟨E, J_E, mV, ι, m_sep, x_sep, β, c_coerc,
      hE_fin, hE_split, hJ_E, hι_inj, hι_ann, hι_head, hx_norm, hsep_range, hβ_pos, hβ_small, hc_pos, hc_bd⟩ :=
    exists_finite_dim_annihilator_chart j hj R T (by positivity : 0 ≤ R_split)
      (by positivity : 0 ≤ B_split) he_pos
  have : FiniteDimensional ℝ E := hE_fin
  -- Build a sequence of equilibrium fields along `τ_r = (1 / 2) ^ (n₁ + r)` (`r : ℕ`)
  have hfield_seq : ∀ r : ℕ, ∃ p : EuclideanSpace ℝ (Fin d) → (Fin mV → ℝ),
      Continuous p ∧
      ∀ u, p u = regResp ι hι_inj hβ_pos hsep_range (R + T u)
        (gaussConv ((1 / 2 : ℝ) ^ (n₁ + r)) p u) :=
    fun r => exists_gaussian_price_field ι hι_inj hβ_pos hsep_range R T (by positivity)
  choose p_seq hp_cont hp_fix using hfield_seq
  let G_seq : ℕ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun r y => ‖(R + T y) + ι (p_seq r y)‖ + J_reg β x_sep (ι (p_seq r y))
  have hp_growth_ι : ∀ r y, ‖ι (p_seq r y)‖ ≤ 4 * ‖R + T y‖ := fun r y => by
    have h := (regResp_growth ι hι_inj hβ_pos hsep_range (R + T y)
      (gaussConv ((1 / 2 : ℝ) ^ (n₁ + r)) (p_seq r) y)).2.1
    rwa [← hp_fix r y] at h
  have hp_bd : ∀ r y, ‖p_seq r y‖ ≤ (4 * ‖R‖ / c_coerc) + (4 * ‖T‖ / c_coerc) * ‖y‖ := by
    intro r y
    have h1 := hp_growth_ι r y
    have hL : ‖R + T y‖ ≤ ‖R‖ + ‖T‖ * ‖y‖ := by linarith [norm_add_le R (T y), T.le_opNorm y]
    have h2 : c_coerc * ‖p_seq r y‖ ≤ 4 * ‖R‖ + 4 * ‖T‖ * ‖y‖ := by linarith [hc_bd (p_seq r y)]
    have h3 := div_le_div_of_nonneg_right h2 hc_pos.le
    rw [mul_div_cancel_left₀ _ hc_pos.ne'] at h3
    linarith [show (4 * ‖R‖ + 4 * ‖T‖ * ‖y‖) / c_coerc =
      4 * ‖R‖ / c_coerc + 4 * ‖T‖ / c_coerc * ‖y‖ by ring]
  have hG_cont : ∀ r, Continuous (G_seq r) := fun r =>
    ((continuous_const.add T.continuous).add (ι.continuous.comp (hp_cont r))).norm.add
      ((J_reg_continuous β x_sep).comp (ι.continuous.comp (hp_cont r)))
  have hG_nn : ∀ r y, 0 ≤ G_seq r y := fun r y =>
    add_nonneg (norm_nonneg _) (J_reg_nonneg hβ_pos.le x_sep _)
  have hG_growth : ∀ r y, G_seq r y ≤ 3 * ‖R + T y‖ := fun r y => by
    have h := (regResp_growth ι hι_inj hβ_pos hsep_range (R + T y)
      (gaussConv ((1 / 2 : ℝ) ^ (n₁ + r)) (p_seq r) y)).2.2
    rwa [← hp_fix r y] at h
  have hG_bd : ∀ r y, ‖G_seq r y‖ ≤ 3 * ‖R‖ + (3 * ‖T‖) * ‖y‖ := fun r y => by
    rw [Real.norm_of_nonneg (hG_nn r y)]
    have hL : ‖R + T y‖ ≤ ‖R‖ + ‖T‖ * ‖y‖ := by linarith [norm_add_le R (T y), T.le_opNorm y]
    linarith [hG_growth r y]
  have hsplit_ball : ∀ r y, ‖y‖ ≤ R_split →
      ‖ι (p_seq r y)‖ ≤ 2 * e_target ∧ |G_seq r y - ‖R + T y‖| ≤ e_target := by
    intro r y hy
    have hL : ‖R + T y‖ ≤ ‖R‖ + ‖T‖ * R_split := by
      have h1 := norm_add_le R (T y)
      have h2 := T.le_opNorm y
      have h3 := mul_le_mul_of_nonneg_left hy (norm_nonneg T)
      linarith
    have hpB : ‖ι (p_seq r y)‖ ≤ B_split := by dsimp only [B_split]; linarith [hp_growth_ι r y]
    have hsp := hE_split y hy (ι (p_seq r y)) (hι_ann (p_seq r y)) hpB
    have hup := (regResp_growth ι hι_inj hβ_pos hsep_range (R + T y)
      (gaussConv ((1 / 2 : ℝ) ^ (n₁ + r)) (p_seq r) y)).1
    rw [← hp_fix r y] at hup
    exact splitting_price_bounds (J_reg_nonneg hβ_pos.le x_sep _) hsp hup
  -- Pin `u_seq r` for each `r` via `exists_pinned_envelope`
  have hpin_ex : ∀ r : ℕ, ∃ u : EuclideanSpace ℝ (Fin d),
      l * ‖u‖ ^ 2 ≤ 8 * e_target ∧ ‖u‖ < a₀ ∧
      ∀ z : EuclideanSpace ℝ (Fin d),
        G_seq r (u + z) ≤ G_seq r u + ⟪mvec + l • u, z⟫ + l * ‖z‖ ^ 2 / 2 + K₀ * ‖z‖ ^ 4 := by
    intro r
    have he_small : 8 * e_target < l * a₀ ^ 2 := by
      have h1 : e_target ≤ l * a₀ ^ 2 / 16 := (min_le_left _ _).trans (min_le_right _ _)
      linarith [show 0 < l * a₀ ^ 2 by positivity]
    exact exists_pinned_envelope R T mvec hl ha₀ he_small h4 (hG_cont r) (hG_nn r) (hG_growth r)
      fun y hy => (hsplit_ball r y (hy.trans (le_max_left _ _))).2
  choose u_seq hu_pin hu_lt hu_env using hpin_ex
  -- Collect bounds for each `r`: `‖u_seq r‖ < ε / (4 (‖T‖ + l + 1))`, `‖H_{τ_r}‖ ≤ ε / 2`
  have hu_tiny : ∀ r, ‖u_seq r‖ < ε / (4 * (‖T‖ + l + 1)) := by
    intro r
    have h1 : e_target ≤ l * (ε / (4 * (‖T‖ + l + 1))) ^ 2 / 16 :=
      (min_le_right _ _).trans (min_le_right _ _)
    have h2 : l * ‖u_seq r‖ ^ 2 < l * (ε / (4 * (‖T‖ + l + 1))) ^ 2 := by
      have hpos : 0 < l * (ε / (4 * (‖T‖ + l + 1))) ^ 2 := by positivity
      linarith [hu_pin r]
    have hsq : ‖u_seq r‖ ^ 2 < (ε / (4 * (‖T‖ + l + 1))) ^ 2 := by nlinarith
    have hrhs : 0 < ε / (4 * (‖T‖ + l + 1)) := by positivity
    nlinarith [sq_nonneg (ε / (4 * (‖T‖ + l + 1)) - ‖u_seq r‖), norm_nonneg (u_seq r)]
  let H_seq : ℕ → EuclideanSpace ℝ (Fin d) →L[ℝ] (X →L[ℝ] ℝ) :=
    fun r => momentOp ((1 / 2 : ℝ) ^ (n₁ + r)) (p_seq r) (hp_cont r) (hp_bd r) (u_seq r) ι
  have hsemi_seq : ∀ r (k : ℕ) y,
      (1 / 2 : ℝ) * ‖ι (gaussConv ((k : ℝ) * (1 / 2 : ℝ) ^ (n₁ + r)) (p_seq r) y) - ι (p_seq r y)‖ ≤
        gaussConv ((k : ℝ) * (1 / 2 : ℝ) ^ (n₁ + r)) (G_seq r) y - G_seq r y :=
    fun r => gaussian_price_field_semigroup_ineq ι hι_inj hβ_pos hsep_range R T (by positivity)
      (hp_cont r) (hp_fix r)
  have hG_mom_seq : ∀ r (k : ℕ), (k : ℝ) * (1 / 2 : ℝ) ^ (n₁ + r) ≤ 3 * s₀ →
      0 ≤ gaussConv ((k : ℝ) * (1 / 2 : ℝ) ^ (n₁ + r)) (G_seq r) (u_seq r) - G_seq r (u_seq r) ∧
      gaussConv ((k : ℝ) * (1 / 2 : ℝ) ^ (n₁ + r)) (G_seq r) (u_seq r) - G_seq r (u_seq r) ≤
        l * (d : ℝ) * ((k : ℝ) * (1 / 2 : ℝ) ^ (n₁ + r)) := by
    intro r k hk
    have hlo : 0 ≤ gaussConv ((k : ℝ) * (1 / 2 : ℝ) ^ (n₁ + r)) (G_seq r) (u_seq r) -
        G_seq r (u_seq r) := by
      have := hsemi_seq r k (u_seq r); linarith [norm_nonneg (ι (gaussConv ((k : ℝ) * (1 / 2 : ℝ) ^ (n₁ + r)) (p_seq r) (u_seq r)) - ι (p_seq r (u_seq r)))]
    refine ⟨hlo, ?_⟩
    by_cases hk0 : k = 0
    · subst hk0; simp [gaussConv_zero_eq]
    · have hs_pos : 0 < (k : ℝ) * (1 / 2 : ℝ) ^ (n₁ + r) :=
        mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)) (by positivity)
      have hK_s : K₀ * (d : ℝ) * ((d : ℝ) + 2) * ((k : ℝ) * (1 / 2 : ℝ) ^ (n₁ + r)) ≤
          l * (d : ℝ) / 2 := by
        calc K₀ * (d : ℝ) * ((d : ℝ) + 2) * ((k : ℝ) * (1 / 2 : ℝ) ^ (n₁ + r))
            ≤ K₀ * (d : ℝ) * ((d : ℝ) + 2) * (3 * s₀) :=
              mul_le_mul_of_nonneg_left hk (by positivity)
          _ = 3 * K₀ * (d : ℝ) * ((d : ℝ) + 2) * (1 / 2 : ℝ) ^ n₀ := by dsimp only [s₀]; ring
          _ ≤ l * (d : ℝ) / 2 := hn₀
      exact gaussConv_sub_le_of_envelope hs_pos (hG_cont r) (hG_bd r) (hu_env r) hK_s
  have htel_seq : ∀ r (j : ℕ), (2 : ℝ) ^ j * (1 / 2 : ℝ) ^ (n₁ + r) ≤ s₀ →
      ‖momentOp ((2 : ℝ) ^ j * (1 / 2 : ℝ) ^ (n₁ + r)) (p_seq r) (hp_cont r) (hp_bd r) (u_seq r) ι -
        H_seq r‖ ≤ 18 * gaussDimConst d * (d : ℝ) * l *
          Real.sqrt ((2 : ℝ) ^ j * (1 / 2 : ℝ) ^ (n₁ + r)) :=
    fun r => momentOp_dyadic_telescope (by positivity) hl.le (hp_cont r) (hp_bd r)
      (hG_cont r) (hG_bd r) (u_seq r) ι (hsemi_seq r) (hG_mom_seq r)
  have hH_small : ∀ r, ‖H_seq r‖ ≤ ε / 2 := by
    intro r
    have hpow_eq : (2 : ℝ) ^ r * (1 / 2 : ℝ) ^ (n₁ + r) = s₁ := by
      dsimp only [s₁]
      rw [pow_add, ← mul_assoc, mul_comm ((2 : ℝ) ^ r), mul_assoc, ← mul_pow]
      norm_num
    have h1 := htel_seq r r (by rw [hpow_eq]; exact hs₁_le_s₀)
    rw [hpow_eq] at h1
    have h2 : ‖momentOp s₁ (p_seq r) (hp_cont r) (hp_bd r) (u_seq r) ι‖ ≤ ε / 4 :=
      hmoment_small ι (p_seq r) (hp_cont r) (hp_bd r) (u_seq r) (hu_lt r).le (hp_growth_ι r)
        fun y hy => (hsplit_ball r y (hy.trans (le_max_right _ _))).1.trans
          (mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (min_le_left _ _)) zero_le_two)
    have htri : ‖H_seq r‖ ≤
        ‖momentOp s₁ (p_seq r) (hp_cont r) (hp_bd r) (u_seq r) ι‖ +
        ‖momentOp s₁ (p_seq r) (hp_cont r) (hp_bd r) (u_seq r) ι - H_seq r‖ := by
      have : H_seq r = momentOp s₁ (p_seq r) (hp_cont r) (hp_bd r) (u_seq r) ι -
          (momentOp s₁ (p_seq r) (hp_cont r) (hp_bd r) (u_seq r) ι - H_seq r) := by abel
      conv_lhs => rw [this]
      exact norm_sub_le (momentOp s₁ (p_seq r) (hp_cont r) (hp_bd r) (u_seq r) ι)
        (momentOp s₁ (p_seq r) (hp_cont r) (hp_bd r) (u_seq r) ι - H_seq r)
    linarith [hn₁_small]
  -- Extract convergent subsequence of `(u_seq r, p_seq r (u_seq r), H_coord r)` in finite-dim product
  let H_coord : ℕ → Fin d → (Fin mV → ℝ) :=
    fun r i => momentMap ((1 / 2 : ℝ) ^ (n₁ + r)) (p_seq r) (u_seq r) (EuclideanSpace.single i 1)
  have hH_coord_eq : ∀ r v, H_seq r v = ∑ i : Fin d, v i • ι (H_coord r i) := by
    intro r v
    have hv : v = ∑ i : Fin d, v i • EuclideanSpace.single i (1 : ℝ) := by
      simpa [EuclideanSpace.basisFun_apply] using
        ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v).symm
    conv_lhs => rw [hv]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul]; rfl
  let triple : ℕ → EuclideanSpace ℝ (Fin d) × (Fin mV → ℝ) × (Fin d → (Fin mV → ℝ)) :=
    fun r => (u_seq r, p_seq r (u_seq r), H_coord r)
  let M_p : ℝ := (4 * ‖R‖ / c_coerc) + (4 * ‖T‖ / c_coerc) * a₀
  let M_H : ℝ := (ε / 2) / c_coerc
  let K_prod : Set (EuclideanSpace ℝ (Fin d) × (Fin mV → ℝ) × (Fin d → (Fin mV → ℝ))) :=
    closedBall 0 a₀ ×ˢ (closedBall 0 M_p ×ˢ closedBall 0 M_H)
  have hK_comp : IsCompact K_prod :=
    (isCompact_closedBall 0 a₀).prod ((isCompact_closedBall 0 M_p).prod (isCompact_closedBall 0 M_H))
  have htriple_mem : ∀ r, triple r ∈ K_prod := by
    intro r
    refine ⟨mem_closedBall_zero_iff.mpr (hu_lt r).le,
      mem_closedBall_zero_iff.mpr ?_, mem_closedBall_zero_iff.mpr ?_⟩
    · have h1 := hp_bd r (u_seq r)
      have h2 := mul_le_mul_of_nonneg_left (hu_lt r).le (show 0 ≤ 4 * ‖T‖ / c_coerc by positivity)
      linarith
    · rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro i
      have h1 : c_coerc * ‖H_coord r i‖ ≤ ‖H_seq r (EuclideanSpace.single i 1)‖ := hc_bd (H_coord r i)
      have h2 : ‖H_seq r (EuclideanSpace.single i 1)‖ ≤ ‖H_seq r‖ * ‖EuclideanSpace.single i (1 : ℝ)‖ :=
        (H_seq r).le_opNorm _
      have he1 : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by
        rw [EuclideanSpace.norm_eq]; simp
      rw [he1, mul_one] at h2
      rw [le_div_iff₀ hc_pos]; linarith [hH_small r]
  obtain ⟨⟨u_lim, p_lim, H_lim⟩, _, ψ, hψ_mono, hψ_lim⟩ := hK_comp.tendsto_subseq htriple_mem
  have hu_lim : Tendsto (fun j => u_seq (ψ j)) atTop (𝓝 u_lim) :=
    (continuous_fst.tendsto _).comp hψ_lim
  have hp_lim : Tendsto (fun j => p_seq (ψ j) (u_seq (ψ j))) atTop (𝓝 p_lim) :=
    ((continuous_fst.comp continuous_snd).tendsto _).comp hψ_lim
  have hH_lim : Tendsto (fun j => H_coord (ψ j)) atTop (𝓝 H_lim) :=
    ((continuous_snd.comp continuous_snd).tendsto _).comp hψ_lim
  -- Construct limit `U, D₀, H_op, Q, k`
  let U : X →L[ℝ] ℝ := (R + T u_lim) + ι p_lim
  let D₀ : ℝ := ‖U‖
  let ξ_lim : StrongDual ℝ (X →L[ℝ] ℝ) := J_grad β x_sep (ι p_lim)
  let H_op : EuclideanSpace ℝ (Fin d) →L[ℝ] (X →L[ℝ] ℝ) := coordSumOp ι H_lim
  let Q : EuclideanSpace ℝ (Fin d) →L[ℝ] (X →L[ℝ] ℝ) := T + H_op
  let k_lim : EuclideanSpace ℝ (Fin d) :=
    (mvec + l • u_lim) - WithLp.toLp 2 (fun i : Fin d => ξ_lim (ι (H_lim i)))
  -- Norm convergence `U_j → U`, `H_j → H_op`, `ξ_j → ξ_lim`, `k_j → k_lim`
  have hU_lim : Tendsto (fun j => (R + T (u_seq (ψ j))) + ι (p_seq (ψ j) (u_seq (ψ j))))
      atTop (𝓝 U) :=
    (tendsto_const_nhds.add ((T.continuous.tendsto _).comp hu_lim)).add
      ((ι.continuous.tendsto _).comp hp_lim)
  have hH_op_lim : ∀ v, Tendsto (fun j => H_seq (ψ j) v) atTop (𝓝 (H_op v)) := by
    intro v
    have hrew : (fun j => H_seq (ψ j) v) = fun j => ∑ i : Fin d, v i • ι (H_coord (ψ j) i) :=
      funext fun j => hH_coord_eq (ψ j) v
    rw [hrew]
    refine tendsto_finsetSum _ fun i _ => ?_
    exact ((ι.continuous.tendsto _).comp (((continuous_apply i).tendsto _).comp hH_lim)).const_smul (v i)
  have hH_op_norm : ‖H_op‖ ≤ ε / 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    refine le_of_tendsto (hH_op_lim v).norm (Eventually.of_forall fun j => ?_)
    exact ((H_seq (ψ j)).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hH_small (ψ j)) (norm_nonneg v))
  have hξ_lim : Tendsto (fun j => J_grad β x_sep (ι (p_seq (ψ j) (u_seq (ψ j))))) atTop (𝓝 ξ_lim) :=
    ((J_grad_continuous β hx_norm hβ_pos.le).tendsto _).comp ((ι.continuous.tendsto _).comp hp_lim)
  -- Norm-closed `3/4`-annihilator inequality passes to `U` -> `∃ y ∈ B_X, U y = D₀`!
  have hU_gap : ∀ w : X →L[ℝ] ℝ, (∀ e ∈ E, w e = 0) → ‖U‖ ≤ ‖U + w‖ + (3 / 4 : ℝ) * ‖w‖ := by
    intro w hw
    have hstep : ∀ n,
        ‖(R + T (u_seq (ψ n))) + ι (p_seq (ψ n) (u_seq (ψ n)))‖ ≤
        ‖(R + T (u_seq (ψ n))) + ι (p_seq (ψ n) (u_seq (ψ n))) + w‖ + (3 / 4 : ℝ) * ‖w‖ := by
      intro n
      have hu1 : ‖u_seq (ψ n)‖ ≤ 1 := by linarith [hu_lt (ψ n)]
      have h1 := regResp_global_annihilator_gap j hj E J_E hJ_E R T ι hι_inj hι_ann hι_head
        hβ_pos hx_norm hsep_range hβ_small hu1
        (gaussConv ((1 / 2 : ℝ) ^ (n₁ + ψ n)) (p_seq (ψ n)) (u_seq (ψ n))) w hw
      rwa [← hp_fix (ψ n) (u_seq (ψ n))] at h1
    exact le_of_tendsto_of_tendsto hU_lim.norm
      ((hU_lim.add tendsto_const_nhds).norm.add tendsto_const_nhds) (Eventually.of_forall hstep)
  obtain ⟨z_bi, e_bi, he_bi, hz1, hzU, hz_dist⟩ :=
    exists_bidual_normer_dist_le E (by norm_num : (0 : ℝ) ≤ 3 / 4) U hU_gap
  obtain ⟨y, hy_norm, hy_att⟩ :=
    (head_support_and_attains_of_bidual_normer j hj E
      (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num : (3 / 4 : ℝ) < 1)
      J_E hJ_E U z_bi e_bi he_bi hz1 hzU hz_dist).2
  -- Pass `(12)` to the limit for EVERY fixed dyadic `s = (1/2)^k` with `k ≥ n₀`!
  have h12_lim : ∀ (k_idx : ℕ), n₀ ≤ k_idx → ∀ x₀ : X, ‖x₀‖ ≤ 1 →
      ∀ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 →
        (Real.sqrt ((1 / 2 : ℝ) ^ k_idx) / gaussDimConst d) * |Q v x₀ - ⟪v, k_lim⟫| ≤
          (D₀ - U x₀) + 46 * l * (d : ℝ) * (1 / 2 : ℝ) ^ k_idx := by
    intro k_idx hk_ge x₀ hx₀ v hv
    set s : ℝ := (1 / 2 : ℝ) ^ k_idx
    have hs_pos : 0 < s := by positivity
    have hs_le_s₀ : s ≤ s₀ := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk_ge
    have hK_2s : K₀ * (d : ℝ) * ((d : ℝ) + 2) * (2 * s) ≤ l * (d : ℝ) / 2 := by
      calc K₀ * (d : ℝ) * ((d : ℝ) + 2) * (2 * s)
          ≤ K₀ * (d : ℝ) * ((d : ℝ) + 2) * (3 * s₀) := by
            refine mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = 3 * K₀ * (d : ℝ) * ((d : ℝ) + 2) * (1 / 2 : ℝ) ^ n₀ := by dsimp only [s₀]; ring
        _ ≤ l * (d : ℝ) / 2 := hn₀
    have hev : ∀ᶠ j in atTop,
        (Real.sqrt s / gaussDimConst d) *
          |(T v + H_seq (ψ j) v) x₀ -
            (⟪v, mvec + l • u_seq (ψ j)⟫ -
              J_grad β x_sep (ι (p_seq (ψ j) (u_seq (ψ j)))) (H_seq (ψ j) v))| ≤
        (‖(R + T (u_seq (ψ j))) + ι (p_seq (ψ j) (u_seq (ψ j)))‖ -
          ((R + T (u_seq (ψ j))) + ι (p_seq (ψ j) (u_seq (ψ j)))) x₀) +
        46 * l * (d : ℝ) * s := by
      refine Filter.eventually_atTop.mpr ⟨k_idx, fun n hn => ?_⟩
      set r : ℕ := ψ n
      have hr_ge : k_idx ≤ n₁ + r := by
        have hnr : n ≤ r := hψ_mono.id_le n
        omega
      set step : ℕ := (n₁ + r) - k_idx
      have hs_eq : (2 : ℝ) ^ step * (1 / 2 : ℝ) ^ (n₁ + r) = s := by
        dsimp only [s]
        have hadd : k_idx + step = n₁ + r := by omega
        rw [← hadd, pow_add, ← mul_assoc, mul_comm ((2 : ℝ) ^ step), mul_assoc, ← mul_pow]
        norm_num
      have h2s_eq : ((2 * 2 ^ step : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (n₁ + r) = 2 * s := by
        push_cast; linarith [hs_eq]
      have hgrad_r : ‖J_grad β x_sep (ι (p_seq r (u_seq r)))‖ ≤ 1 / 4 := by
        have hu1 : ‖u_seq r‖ ≤ 1 := by linarith [hu_lt r]
        have hL : ‖R + T (u_seq r)‖ ≤ ‖R‖ + ‖T‖ := by
          have h1 := norm_add_le R (T (u_seq r))
          have h2 := T.le_opNorm (u_seq r)
          have h3 := mul_le_mul_of_nonneg_left hu1 (norm_nonneg T)
          linarith
        calc ‖J_grad β x_sep (ι (p_seq r (u_seq r)))‖
            ≤ 2 * β * (m_sep : ℝ) * ‖ι (p_seq r (u_seq r))‖ := J_grad_norm_le hβ_pos.le hx_norm _
          _ ≤ 2 * β * (m_sep : ℝ) * (4 * (‖R‖ + ‖T‖)) :=
                mul_le_mul_of_nonneg_left (by linarith [hp_growth_ι r (u_seq r)]) (by positivity)
          _ ≤ 1 / 4 := hβ_small
      have hsemi_2s : (1 / 2 : ℝ) * ‖ι (gaussConv (2 * s) (p_seq r) (u_seq r)) - ι (p_seq r (u_seq r))‖ ≤
          gaussConv (2 * s) (G_seq r) (u_seq r) - G_seq r (u_seq r) := by
        have h := hsemi_seq r (2 * 2 ^ step) (u_seq r)
        rwa [h2s_eq] at h
      have hG_2s : gaussConv (2 * s) (G_seq r) (u_seq r) - G_seq r (u_seq r) ≤ l * (d : ℝ) * (2 * s) := by
        have h := (hG_mom_seq r (2 * 2 ^ step) (by linarith)).2
        rwa [h2s_eq] at h
      have htel_r : ‖momentOp s (p_seq r) (hp_cont r) (hp_bd r) (u_seq r) ι - H_seq r‖ ≤
          18 * gaussDimConst d * (d : ℝ) * l * Real.sqrt s := by
        have h := htel_seq r step (by rw [hs_eq]; exact hs_le_s₀)
        rwa [hs_eq] at h
      exact signed_density_unweighted_bound R T mvec ι hβ_pos x_sep hs_pos
        (hp_cont r) (hp_bd r) (u_seq r) hgrad_r (hu_env r) hK_2s hsemi_2s hG_2s htel_r hx₀ hv
    -- Show LHS → `(√s / C) * |Q v x₀ - ⟪v, k_lim⟫|` and RHS → `(D₀ - U x₀) + 46 l d s`
    have hkv_eq : ⟪v, k_lim⟫ = ⟪v, mvec + l • u_lim⟫ - ξ_lim (H_op v) := by
      dsimp only [k_lim]
      rw [inner_sub_right]
      congr 1
      have h1 : ⟪v, WithLp.toLp 2 (fun i : Fin d => ξ_lim (ι (H_lim i)))⟫ =
          ∑ i : Fin d, v i * ξ_lim (ι (H_lim i)) := by
        rw [PiLp.inner_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [RCLike.inner_apply, conj_trivial]
        exact mul_comm _ _
      rw [h1]
      dsimp only [H_op]
      rw [coordSumOp_apply, map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
    have hξH_lim : Tendsto (fun j =>
        J_grad β x_sep (ι (p_seq (ψ j) (u_seq (ψ j)))) (H_seq (ψ j) v))
        atTop (𝓝 (ξ_lim (H_op v))) :=
      tendsto_dual_apply_of_tendsto hξ_lim (hH_op_lim v)
    have hlhs_lim : Tendsto (fun j =>
        (Real.sqrt s / gaussDimConst d) *
          |(T v + H_seq (ψ j) v) x₀ -
            (⟪v, mvec + l • u_seq (ψ j)⟫ -
              J_grad β x_sep (ι (p_seq (ψ j) (u_seq (ψ j)))) (H_seq (ψ j) v))|)
        atTop (𝓝 ((Real.sqrt s / gaussDimConst d) * |Q v x₀ - ⟪v, k_lim⟫|)) := by
      rw [hkv_eq]
      have h1 : Tendsto (fun j => (T v + H_seq (ψ j) v) x₀) atTop (𝓝 ((T v + H_op v) x₀)) :=
        ((ContinuousLinearMap.apply ℝ ℝ x₀).continuous.tendsto (T v + H_op v)).comp
          ((tendsto_const_nhds (x := T v)).add (hH_op_lim v))
      have h2 : Tendsto (fun j => ⟪v, mvec + l • u_seq (ψ j)⟫) atTop (𝓝 ⟪v, mvec + l • u_lim⟫) :=
        ((innerSL ℝ v).continuous.tendsto (mvec + l • u_lim)).comp
          ((tendsto_const_nhds (x := mvec)).add (hu_lim.const_smul l))
      exact ((h1.sub (h2.sub hξH_lim)).abs).const_mul _
    have hrhs_lim : Tendsto (fun j =>
        (‖(R + T (u_seq (ψ j))) + ι (p_seq (ψ j) (u_seq (ψ j)))‖ -
          ((R + T (u_seq (ψ j))) + ι (p_seq (ψ j) (u_seq (ψ j)))) x₀) +
        46 * l * (d : ℝ) * s)
        atTop (𝓝 ((D₀ - U x₀) + 46 * l * (d : ℝ) * s)) :=
      (hU_lim.norm.sub (((ContinuousLinearMap.apply ℝ ℝ x₀).continuous.tendsto _).comp hU_lim)).add
        tendsto_const_nhds
    exact le_of_tendsto_of_tendsto hlhs_lim hrhs_lim hev
  -- Deduce `Q v y = ⟪v, k_lim⟫` and quadratic bound on `‖h‖ ≤ √s₀ / C`
  obtain ⟨hQy, hquad_bd⟩ :=
    quad_and_slope_of_dyadic_bounds U Q k_lim y n₀ hl hA hbudget hy_norm hy_att h12_lim
  -- Verify the four unweighted error bounds `< ε`
  have hu_lim_le : ‖u_lim‖ ≤ ε / (4 * (‖T‖ + l + 1)) :=
    le_of_tendsto hu_lim.norm (Eventually.of_forall fun j => (hu_tiny (ψ j)).le)
  have hp_lim_le : ‖ι p_lim‖ ≤ 2 * e_target :=
    le_of_tendsto ((ι.continuous.tendsto _).comp hp_lim).norm
      (Eventually.of_forall fun j =>
        (hsplit_ball (ψ j) (u_seq (ψ j)) ((hu_lt (ψ j)).le.trans (by linarith [le_max_left (2 * a₀) (a₀ + R_cut)]))).1)
  have hξ_norm : ‖ξ_lim‖ ≤ 1 / 4 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun w => ?_
    refine le_of_tendsto (((ContinuousLinearMap.apply ℝ ℝ w).continuous.tendsto _).comp hξ_lim).norm
      (Eventually.of_forall fun n => ?_)
    have hu1 : ‖u_seq (ψ n)‖ ≤ 1 := by linarith [hu_lt (ψ n)]
    have hL : ‖R + T (u_seq (ψ n))‖ ≤ ‖R‖ + ‖T‖ := by
      have h1 := norm_add_le R (T (u_seq (ψ n)))
      have h2 := T.le_opNorm (u_seq (ψ n))
      have h3 := mul_le_mul_of_nonneg_left hu1 (norm_nonneg T)
      linarith
    have hgn : ‖J_grad β x_sep (ι (p_seq (ψ n) (u_seq (ψ n))))‖ ≤ 1 / 4 := by
      calc ‖J_grad β x_sep (ι (p_seq (ψ n) (u_seq (ψ n))))‖
          ≤ 2 * β * (m_sep : ℝ) * ‖ι (p_seq (ψ n) (u_seq (ψ n)))‖ := J_grad_norm_le hβ_pos.le hx_norm _
        _ ≤ 2 * β * (m_sep : ℝ) * (4 * (‖R‖ + ‖T‖)) :=
              mul_le_mul_of_nonneg_left (by linarith [hp_growth_ι (ψ n) (u_seq (ψ n))]) (by positivity)
        _ ≤ 1 / 4 := hβ_small
    exact ((J_grad β x_sep (ι (p_seq (ψ n) (u_seq (ψ n))))).le_opNorm w).trans
      (mul_le_mul_of_nonneg_right hgn (norm_nonneg w))
  obtain ⟨hU_err, hD₀_err, hQ_err, hk_err⟩ :=
    unweighted_limit_errors R T mvec ι u_lim p_lim H_lim ξ_lim hl hε
      ((min_le_right _ _).trans (min_le_left _ _)) hu_lim_le hp_lim_le hH_op_norm hξ_norm
  exact ⟨U, D₀, Q, k_lim, y, hU_err, hD₀_err, hQ_err, hk_err, rfl, hy_norm, hy_att, hQy, hquad_bd⟩

end FiniteRankC0Subspaces.GaussianSlopeLimit
