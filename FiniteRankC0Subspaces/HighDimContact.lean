/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FiniteRankC0Subspaces.C0Splitting
public import FiniteRankC0Subspaces.CommonHead
public import FiniteRankC0Subspaces.ContactMeasure
public import FiniteRankC0Subspaces.LocalGaussian
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.MeasureTheory.Covering.DensityTheorem
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# High-Dimensional Contact Measure, Common Head, and Two-Scale Subspace (the core construction)

Formalizes §2 of the core construction-local-gaussian.md`:
1. Multivariate contact set `K ⊆ closedBall (0 : EuclideanSpace ℝ (Fin d)) (r / 8)` with
   `μH[d] K ≠ 0`, derivative-free lower/upper quadratic bounds `(2)`, and `2A`-Lipschitz tilt map.
2. Countable common support `J ⊆ Γ` for norm-preserving `ℓ¹`-lifts of `{f + T t : ‖t‖ ≤ r}`
   via countable dense `Fin d → ℚ` and `C0Splitting.weakDual_isCompact_norm_le`.
3. Countable rational `ℓ¹`-head cover `S_a` (`CommonHead.restrict_parts`), Lebesgue density point
   `t ∈ S_a` (`IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div`), `2d`-ball convex-hull
   covering of `u = h / λ`, and `LocalGaussian.{radial_norm, preserve, sample}` yielding
   `(R, m, a₀)` satisfying `(3)` on `‖h‖ ≤ r / 2` and `(4)` on `‖h‖ ≤ 2 a₀`.
-/

@[expose] public section

namespace FiniteRankC0Subspaces.HighDimContact

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace Topology
open FiniteRankC0Subspaces
open FiniteRankC0Subspaces.C0Splitting
open FiniteRankC0Subspaces.CommonHead
open FiniteRankC0Subspaces.ContactMeasure
open FiniteRankC0Subspaces.LocalGaussian

/-! ### Part 1: Multivariate contact set `K` of positive `d`-dimensional measure -/

/-- Any `L`-Lipschitz map on `K ⊆ EuclideanSpace ℝ (Fin d)` whose image contains `closedBall 0 η`
(`η > 0`) forces `μH[finrank ℝ (EuclideanSpace ℝ (Fin d))] K ≠ 0`. -/
theorem hausdorff_ne_zero_of_lipschitz_surj {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L : NNReal} {η : ℝ} (hη : 0 < η) (hv : LipschitzOnWith L v K)
    (hsurj : closedBall (0 : EuclideanSpace ℝ (Fin d)) η ⊆ v '' K) :
    (μH[(Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ)] :
      Measure (EuclideanSpace ℝ (Fin d))) K ≠ 0 := by
  intro hK0
  let μ : Measure (EuclideanSpace ℝ (Fin d)) :=
    μH[(Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ)]
  have h1 : μ (closedBall 0 η) ≤ μ (v '' K) := measure_mono hsurj
  have h2 : μ (v '' K) ≤ (L : ENNReal) ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) * μ K :=
    hv.hausdorffMeasure_image_le (Nat.cast_nonneg _)
  have h3 : μ (closedBall 0 η) = 0 := by
    rw [hK0, mul_zero] at h2
    exact le_antisymm (h1.trans h2) zero_le
  exact (measure_closedBall_pos μ (0 : EuclideanSpace ℝ (Fin d)) hη).ne' h3

/-- Convexity of the affine subspace norm `t ↦ ‖f + T t‖` on `EuclideanSpace ℝ (Fin d)`. -/
theorem affine_norm_convexOn {d : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f : X →L[ℝ] ℝ) (T : EuclideanSpace ℝ (Fin d) →L[ℝ] (X →L[ℝ] ℝ)) :
    ConvexOn ℝ Set.univ (fun t : EuclideanSpace ℝ (Fin d) => ‖f + T t‖) := by
  refine ⟨convex_univ, fun t₁ _ t₂ _ a b ha hb hab => ?_⟩
  have heq : f + T (a • t₁ + b • t₂) = a • (f + T t₁) + b • (f + T t₂) := by
    rw [map_add, map_smul, map_smul]
    have h1 : a • f + b • f = f := by rw [← add_smul, hab, one_smul]
    simp only [smul_add]
    conv_lhs => rw [← h1]
    abel
  change ‖f + T (a • t₁ + b • t₂)‖ ≤ a * ‖f + T t₁‖ + b * ‖f + T t₂‖
  rw [heq]
  calc ‖a • (f + T t₁) + b • (f + T t₂)‖
      ≤ ‖a • (f + T t₁)‖ + ‖b • (f + T t₂)‖ := norm_add_le _ _
    _ = a * ‖f + T t₁‖ + b * ‖f + T t₂‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]

/-- **the core construction (multivariate contact set `K` of positive `d`-dimensional measure):**
Given `f : X →L[ℝ] ℝ` (`‖f‖ = 1`), `T : EuclideanSpace ℝ (Fin d) →L[ℝ] (X →L[ℝ] ℝ)`,
`r > 0`, `∀ ‖t‖ ≤ r, ‖f + T t‖ ≤ √(1 + ‖t‖²)`, `1 < A`, and `0 < η` with `2η / (A - 1) < r / 8`,
there exist a set `K ⊆ closedBall 0 (r / 8)` and a slope map `m : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)`
such that:
1. `μH[finrank] K ≠ 0`,
2. `∀ t ∈ K, ‖t‖ ≤ 2 * η / (A - 1)` (hence `‖t‖ < r / 8`),
3. `∀ t ∈ K, ‖m t‖ ≤ A * (2 * η / (A - 1)) + η`,
4. `∀ t ∈ K, ∀ u, ‖u‖ ≤ r → 0 ≤ ‖f + T u‖ - ‖f + T t‖ - ⟪m t, u - t⟫ ∧ ‖f + T u‖ - ‖f + T t‖ - ⟪m t, u - t⟫ ≤ A * ‖u - t‖ ^ 2 / 2`. -/
theorem exists_highdim_contact_set {d : ℕ} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f : X →L[ℝ] ℝ) (T : EuclideanSpace ℝ (Fin d) →L[ℝ] (X →L[ℝ] ℝ))
    (hf1 : ‖f‖ = 1) {r A η : ℝ} (hr : 0 < r)
    (hlines : ∀ t : EuclideanSpace ℝ (Fin d), ‖t‖ ≤ r → ‖f + T t‖ ≤ Real.sqrt (1 + ‖t‖ ^ 2))
    (hA : 1 < A) (hη : 0 < η) (hη_small : 2 * η / (A - 1) < r / 8) :
    ∃ (K : Set (EuclideanSpace ℝ (Fin d)))
      (m : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
      (μH[(Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ)] :
        Measure (EuclideanSpace ℝ (Fin d))) K ≠ 0 ∧
      (∀ t ∈ K, ‖t‖ ≤ 2 * η / (A - 1)) ∧
      (∀ t ∈ K, ‖m t‖ ≤ A * (2 * η / (A - 1)) + η) ∧
      (∀ t ∈ K, ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ ≤ r →
        0 ≤ ‖f + T u‖ - ‖f + T t‖ - ⟪m t, u - t⟫ ∧
        ‖f + T u‖ - ‖f + T t‖ - ⟪m t, u - t⟫ ≤ A * ‖u - t‖ ^ 2 / 2) := by
  let N : EuclideanSpace ℝ (Fin d) → ℝ := fun t => ‖f + T t‖
  let K : Set (EuclideanSpace ℝ (Fin d)) :=
    {t | ‖t‖ ≤ r ∧ ∃ v : EuclideanSpace ℝ (Fin d), ‖v‖ ≤ η ∧
      ∀ s : EuclideanSpace ℝ (Fin d), ‖s‖ ≤ r →
        N s - A * ‖s‖ ^ 2 / 2 + ⟪v, s⟫ ≤ N t - A * ‖t‖ ^ 2 / 2 + ⟪v, t⟫}
  have hA0 : 0 < A := by linarith
  have hAm1 : 0 < A - 1 := by linarith
  have hconv : ConvexOn ℝ Set.univ N := affine_norm_convexOn f T
  -- Step 1: Comparison with `0` gives `‖t‖ ≤ 2η / (A - 1) < r / 8` for every `t ∈ K`
  have ht_bound : ∀ t ∈ K, ‖t‖ ≤ 2 * η / (A - 1) := by
    intro t ⟨htr, v, hvη, hmax⟩
    have h0 := hmax 0 (by simp [hr.le])
    have hN0 : N 0 = 1 := by simp [N, hf1]
    have hNt : N t ≤ 1 + ‖t‖ ^ 2 / 2 := by
      have hsq := hlines t htr
      have hle : Real.sqrt (1 + ‖t‖ ^ 2) ≤ 1 + ‖t‖ ^ 2 / 2 := by
        rw [Real.sqrt_le_left (by positivity)]
        nlinarith [sq_nonneg (‖t‖ ^ 2)]
      exact hsq.trans hle
    have hvt : ⟪v, t⟫ ≤ η * ‖t‖ := by
      calc ⟪v, t⟫ ≤ |⟪v, t⟫| := le_abs_self _
        _ ≤ ‖v‖ * ‖t‖ := abs_real_inner_le_norm v t
        _ ≤ η * ‖t‖ := mul_le_mul_of_nonneg_right hvη (norm_nonneg t)
    simp only [hN0, norm_zero, zero_pow two_ne_zero, mul_zero, zero_div, sub_zero,
      inner_zero_right, add_zero] at h0
    have hquad : (A - 1) * ‖t‖ ^ 2 ≤ 2 * η * ‖t‖ := by linarith
    by_cases ht0 : ‖t‖ = 0
    · rw [ht0]; positivity
    · have htpos : 0 < ‖t‖ := lt_of_le_of_ne (norm_nonneg t) (Ne.symm ht0)
      have h1 : (A - 1) * ‖t‖ ≤ 2 * η := by nlinarith
      exact (le_div_iff₀ hAm1).mpr (by linarith)
  -- Step 2: Upper and lower quadratic bounds `(2)` for any maximizer pair `(t, v)` with `‖t‖ < r / 8`
  have hquad_bounds : ∀ {t v : EuclideanSpace ℝ (Fin d)},
      ‖t‖ < r / 8 →
      (∀ s : EuclideanSpace ℝ (Fin d), ‖s‖ ≤ r →
        N s - A * ‖s‖ ^ 2 / 2 + ⟪v, s⟫ ≤ N t - A * ‖t‖ ^ 2 / 2 + ⟪v, t⟫) →
      ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ ≤ r →
        0 ≤ N u - N t - ⟪A • t - v, u - t⟫ ∧
        N u - N t - ⟪A • t - v, u - t⟫ ≤ A * ‖u - t‖ ^ 2 / 2 := by
    intro t v ht8 hmax u hur
    have hupper : ∀ s : EuclideanSpace ℝ (Fin d), ‖s‖ ≤ r →
        N s - N t - ⟪A • t - v, s - t⟫ ≤ A * ‖s - t‖ ^ 2 / 2 := by
      intro s hsr
      have hm := hmax s hsr
      have hnorm_sq : ‖s - t‖ ^ 2 = ‖s‖ ^ 2 - 2 * ⟪t, s⟫ + ‖t‖ ^ 2 := by
        rw [norm_sub_sq_real, real_inner_comm]
      have hinner : ⟪A • t - v, s - t⟫ = A * ⟪t, s⟫ - A * ‖t‖ ^ 2 - ⟪v, s⟫ + ⟪v, t⟫ := by
        rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
          real_inner_smul_left, real_inner_self_eq_norm_sq]
        ring
      rw [hnorm_sq, hinner]
      linarith
    refine ⟨?_, hupper u hur⟩
    -- Lower bound by convexity along `t ± ε (u - t)` as `ε → 0+`
    set w : EuclideanSpace ℝ (Fin d) := u - t
    by_cases hw0 : w = 0
    · have hut : u = t := sub_eq_zero.mp hw0
      subst hut; simp [w]
    have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    have hfor : ∀ ε : ℝ, 0 < ε → ε ≤ min 1 (r / (2 * ‖w‖)) →
        ⟪A • t - v, w⟫ - A * ε * ‖w‖ ^ 2 / 2 ≤ N u - N t := by
      intro ε hε0 hεle
      have hε1 : ε ≤ 1 := hεle.trans (min_le_left _ _)
      have hεw : ε * ‖w‖ ≤ r / 2 := by
        have h1 : ε ≤ r / (2 * ‖w‖) := hεle.trans (min_le_right _ _)
        have h2 := mul_le_mul_of_nonneg_right h1 hwpos.le
        have hcancel : r / (2 * ‖w‖) * ‖w‖ = r / 2 := by field_simp [hwpos.ne']
        linarith
      have hsub_r : ‖t - ε • w‖ ≤ r := by
        calc ‖t - ε • w‖ ≤ ‖t‖ + ‖ε • w‖ := norm_sub_le _ _
          _ = ‖t‖ + ε * ‖w‖ := by rw [norm_smul, Real.norm_of_nonneg hε0.le]
          _ ≤ r := by linarith
      have hup_neg := hupper (t - ε • w) hsub_r
      have hsub_eq : t - ε • w - t = (-ε) • w := by module
      rw [hsub_eq, inner_smul_right, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hε0,
        mul_pow] at hup_neg
      -- Convexity: `t = (1 / (1 + ε)) • (t - ε • w) + (ε / (1 + ε)) • u`
      have hden : 0 < 1 + ε := by linarith
      have hcomb : (1 / (1 + ε)) • (t - ε • w) + (ε / (1 + ε)) • u = t := by
        have hu_eq : u = t + w := by dsimp only [w]; abel
        rw [hu_eq, smul_sub, smul_add, smul_smul]
        have h1 : (1 / (1 + ε)) + (ε / (1 + ε)) = 1 := by field_simp [hden.ne']
        have h2 : (1 / (1 + ε)) * ε = ε / (1 + ε) := by ring
        rw [h2]
        calc (1 / (1 + ε)) • t - (ε / (1 + ε)) • w + ((ε / (1 + ε)) • t + (ε / (1 + ε)) • w)
            = ((1 / (1 + ε)) + (ε / (1 + ε))) • t := by rw [add_smul]; abel
          _ = t := by rw [h1, one_smul]
      have hc := hconv.2 (Set.mem_univ (t - ε • w)) (Set.mem_univ u)
        (div_nonneg zero_le_one hden.le) (div_nonneg hε0.le hden.le)
        (by field_simp [hden.ne'])
      rw [hcomb] at hc
      simp only [smul_eq_mul] at hc
      have hmul := mul_le_mul_of_nonneg_left hc hden.le
      have hsimpl : (1 + ε) * (1 / (1 + ε) * N (t - ε • w) + ε / (1 + ε) * N u) =
          N (t - ε • w) + ε * N u := by field_simp [hden.ne']
      rw [hsimpl] at hmul
      have hstep : ε * (N u - N t) ≥ N t - N (t - ε • w) := by linarith
      have hstep2 : ε * (⟪A • t - v, w⟫ - A * ε * ‖w‖ ^ 2 / 2) ≤ ε * (N u - N t) := by
        nlinarith [hup_neg, hstep]
      exact le_of_mul_le_mul_left hstep2 hε0
    by_contra hlt
    push Not at hlt
    let gap : ℝ := ⟪A • t - v, w⟫ - (N u - N t)
    have hgap : 0 < gap := by dsimp only [gap]; linarith
    let ε : ℝ := min (min 1 (r / (2 * ‖w‖))) (gap / (A * ‖w‖ ^ 2))
    have hε0 : 0 < ε := lt_min (lt_min zero_lt_one (by positivity)) (by positivity)
    have h1 := hfor ε hε0 (min_le_left _ _)
    have h2 : A * ε * ‖w‖ ^ 2 ≤ gap := by
      have hεg : ε ≤ gap / (A * ‖w‖ ^ 2) := min_le_right _ _
      have hmul := mul_le_mul_of_nonneg_left hεg (show 0 ≤ A * ‖w‖ ^ 2 by positivity)
      have hcancel : (A * ‖w‖ ^ 2) * (gap / (A * ‖w‖ ^ 2)) = gap := by
        field_simp [hA0.ne', hwpos.ne']
      linarith
    dsimp only [gap] at h2
    linarith
  -- Step 3: Slope Lipschitzness `‖(A•x - v₁) - (A•y - v₂)‖ ≤ A ‖x - y‖` (hence uniqueness of `v`)
  have hslope_lip : ∀ {x y v₁ v₂ : EuclideanSpace ℝ (Fin d)},
      x ∈ K → y ∈ K →
      (∀ s, ‖s‖ ≤ r → N s - A * ‖s‖ ^ 2 / 2 + ⟪v₁, s⟫ ≤ N x - A * ‖x‖ ^ 2 / 2 + ⟪v₁, x⟫) →
      (∀ s, ‖s‖ ≤ r → N s - A * ‖s‖ ^ 2 / 2 + ⟪v₂, s⟫ ≤ N y - A * ‖y‖ ^ 2 / 2 + ⟪v₂, y⟫) →
      ‖(A • x - v₁) - (A • y - v₂)‖ ≤ A * ‖x - y‖ := by
    intro x y v₁ v₂ hx hy hmax₁ hmax₂
    have hx8 : ‖x‖ < r / 8 := (ht_bound x hx).trans_lt hη_small
    have hy8 : ‖y‖ < r / 8 := (ht_bound y hy).trans_lt hη_small
    set mx : EuclideanSpace ℝ (Fin d) := A • x - v₁
    set my : EuclideanSpace ℝ (Fin d) := A • y - v₂
    set diff : EuclideanSpace ℝ (Fin d) := mx - my
    by_cases hdiff0 : diff = 0
    · rw [hdiff0, norm_zero]; positivity
    have hdiff_pos : 0 < ‖diff‖ := norm_pos_iff.mpr hdiff0
    -- Test lower bound at `x` and upper bound at `y` at `y + w` with `w = (a / ‖diff‖) • diff`
    by_cases hxy : x = y
    · subst hxy
      -- For any `0 < ε < r / 2`, `y + ε • (diff / ‖diff‖)` lies in `closedBall 0 r`
      have hfor : ∀ ε : ℝ, 0 < ε → ε ≤ r / 2 → ‖diff‖ ≤ A * ε := by
        intro ε hε0 hεr
        let w : EuclideanSpace ℝ (Fin d) := (ε / ‖diff‖) • diff
        have hw_norm : ‖w‖ = ε := by
          dsimp only [w]
          rw [norm_smul, Real.norm_of_nonneg (div_nonneg hε0.le hdiff_pos.le),
            div_mul_cancel₀ _ hdiff_pos.ne']
        have hyw : ‖x + w‖ ≤ r := by
          calc ‖x + w‖ ≤ ‖x‖ + ‖w‖ := norm_add_le _ _
            _ ≤ r := by rw [hw_norm]; linarith
        have hlo := (hquad_bounds hx8 hmax₁ (x + w) hyw).1
        have hhi := (hquad_bounds hx8 hmax₂ (x + w) hyw).2
        have heq : x + w - x = w := add_sub_cancel_left x w
        rw [heq] at hlo hhi
        have hinner : ⟪diff, w⟫ = ε * ‖diff‖ := by
          dsimp only [w]
          rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
          field_simp [hdiff_pos.ne']
        have hsub_in : ⟪diff, w⟫ = ⟪mx, w⟫ - ⟪my, w⟫ := inner_sub_left _ _ _
        rw [hw_norm] at hhi
        have hmul : ε * ‖diff‖ ≤ A * ε ^ 2 / 2 := by linarith
        nlinarith
      by_contra hgt
      push Not at hgt
      let ε : ℝ := min (r / 2) (‖diff‖ / (2 * A))
      have hε0 : 0 < ε := lt_min (by positivity) (by positivity)
      have h1 := hfor ε hε0 (min_le_left _ _)
      have h2 : A * ε ≤ ‖diff‖ / 2 := by
        have h' : ε ≤ ‖diff‖ / (2 * A) := min_le_right _ _
        have h'' := mul_le_mul_of_nonneg_left h' hA0.le
        have hcancel : A * (‖diff‖ / (2 * A)) = ‖diff‖ / 2 := by field_simp [hA0.ne']
        linarith
      linarith
    · set a : ℝ := ‖x - y‖
      have ha : 0 < a := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
      have ha_lt : a < r / 4 := by
        calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le _ _
          _ < r / 4 := by linarith
      let w : EuclideanSpace ℝ (Fin d) := (a / ‖diff‖) • diff
      have hw_norm : ‖w‖ = a := by
        dsimp only [w]
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg ha.le hdiff_pos.le),
          div_mul_cancel₀ _ hdiff_pos.ne']
      have hyw : ‖y + w‖ ≤ r := by
        calc ‖y + w‖ ≤ ‖y‖ + ‖w‖ := norm_add_le _ _
          _ ≤ r := by rw [hw_norm]; linarith
      have hlo_xw := (hquad_bounds hx8 hmax₁ (y + w) hyw).1
      have hhi_yw := (hquad_bounds hy8 hmax₂ (y + w) hyw).2
      have hhi_xy := (hquad_bounds hx8 hmax₁ y (by linarith)).2
      have h1 : y + w - x = (y - x) + w := by abel
      have h2 : y + w - y = w := add_sub_cancel_left y w
      rw [h1, inner_add_right] at hlo_xw
      rw [h2, hw_norm] at hhi_yw
      have hyx_norm : ‖y - x‖ = a := norm_sub_rev y x
      rw [hyx_norm] at hhi_xy
      have hinner : ⟪diff, w⟫ = a * ‖diff‖ := by
        dsimp only [w]
        rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
        field_simp [hdiff_pos.ne']
      have hsub_in : ⟪diff, w⟫ = ⟪mx, w⟫ - ⟪my, w⟫ := inner_sub_left _ _ _
      have hmul : a * ‖diff‖ ≤ A * a ^ 2 := by linarith
      nlinarith
  -- Step 4: Unique tilt `v_of : K → closedBall 0 η` is `2A`-Lipschitz and surjective onto `closedBall 0 η`
  classical
  let v_of : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun t =>
    if ht : t ∈ K then ht.2.choose else 0
  have hv_spec : ∀ t (ht : t ∈ K), ‖v_of t‖ ≤ η ∧
      ∀ s : EuclideanSpace ℝ (Fin d), ‖s‖ ≤ r →
        N s - A * ‖s‖ ^ 2 / 2 + ⟪v_of t, s⟫ ≤ N t - A * ‖t‖ ^ 2 / 2 + ⟪v_of t, t⟫ :=
    fun t ht => by simp only [v_of, ht, ↓reduceDIte]; exact ht.2.choose_spec
  have hv_unique : ∀ t ∈ K, ∀ v : EuclideanSpace ℝ (Fin d),
      (∀ s, ‖s‖ ≤ r → N s - A * ‖s‖ ^ 2 / 2 + ⟪v, s⟫ ≤ N t - A * ‖t‖ ^ 2 / 2 + ⟪v, t⟫) →
      v = v_of t := by
    intro t ht v hmax
    have h1 := hslope_lip ht ht hmax (hv_spec t ht).2
    rw [sub_self, norm_zero, mul_zero] at h1
    have h2 : (A • t - v) - (A • t - v_of t) = v_of t - v := by abel
    rw [h2] at h1
    have h3 : v_of t - v = 0 := norm_le_zero_iff.mp h1
    exact (sub_eq_zero.mp h3).symm
  have hv_lip : LipschitzOnWith (Real.toNNReal (2 * A)) v_of K := by
    refine lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy => ?_
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal (2 * A) (by positivity)]
    have h1 := hslope_lip hx hy (hv_spec x hx).2 (hv_spec y hy).2
    have heq : v_of x - v_of y = A • (x - y) - ((A • x - v_of x) - (A • y - v_of y)) := by module
    rw [heq]
    calc ‖A • (x - y) - ((A • x - v_of x) - (A • y - v_of y))‖
        ≤ ‖A • (x - y)‖ + ‖(A • x - v_of x) - (A • y - v_of y)‖ := norm_sub_le _ _
      _ = A * ‖x - y‖ + ‖(A • x - v_of x) - (A • y - v_of y)‖ := by
            rw [norm_smul, Real.norm_of_nonneg hA0.le]
      _ ≤ A * ‖x - y‖ + A * ‖x - y‖ := by linarith
      _ = 2 * A * ‖x - y‖ := by ring
  have hv_surj : closedBall (0 : EuclideanSpace ℝ (Fin d)) η ⊆ v_of '' K := by
    intro v hv
    rw [mem_closedBall, dist_zero_right] at hv
    let Φ : EuclideanSpace ℝ (Fin d) → ℝ := fun s => N s - A * ‖s‖ ^ 2 / 2 + ⟪v, s⟫
    have hΦ_cont : Continuous Φ :=
      (((continuous_const.add T.continuous).norm.sub
        ((continuous_const.mul (continuous_norm.pow 2)).div_const 2)).add
        (continuous_const.inner continuous_id))
    have hne : (closedBall (0 : EuclideanSpace ℝ (Fin d)) r).Nonempty :=
      ⟨0, mem_closedBall_self hr.le⟩
    obtain ⟨t, htB, htmax⟩ :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) r).exists_isMaxOn hne hΦ_cont.continuousOn
    have htr : ‖t‖ ≤ r := by simpa [mem_closedBall, dist_zero_right] using htB
    have htmax' : ∀ s, ‖s‖ ≤ r →
        N s - A * ‖s‖ ^ 2 / 2 + ⟪v, s⟫ ≤ N t - A * ‖t‖ ^ 2 / 2 + ⟪v, t⟫ :=
      fun s hsr => htmax (by simpa [mem_closedBall, dist_zero_right] using hsr)
    have htK : t ∈ K := ⟨htr, v, hv, htmax'⟩
    exact ⟨t, htK, (hv_unique t htK v htmax').symm⟩
  have hmeas : (μH[(Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ)] :
      Measure (EuclideanSpace ℝ (Fin d))) K ≠ 0 :=
    hausdorff_ne_zero_of_lipschitz_surj hη hv_lip hv_surj
  -- Step 5: Assemble slope `m t = A • t - v_of t`
  let m : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun t => A • t - v_of t
  refine ⟨K, m, hmeas, ht_bound, ?_, ?_⟩
  · intro t ht
    have ht' := ht_bound t ht
    have hv' := (hv_spec t ht).1
    dsimp only [m]
    calc ‖A • t - v_of t‖ ≤ ‖A • t‖ + ‖v_of t‖ := norm_sub_le _ _
      _ = A * ‖t‖ + ‖v_of t‖ := by rw [norm_smul, Real.norm_of_nonneg hA0.le]
      _ ≤ A * (2 * η / (A - 1)) + η := by
            nlinarith [mul_le_mul_of_nonneg_left ht' hA0.le]
  · intro t ht u hur
    exact hquad_bounds ((ht_bound t ht).trans_lt hη_small) (hv_spec t ht).2 u hur

/-! ### Part 2: Countable common support `J ⊆ Γ` for `{f + T t : ‖t‖ ≤ r}` -/

/-- **the core construction (countable common support `J ⊆ Γ` on the parameter ball):**
There exists a countable subset `J ⊆ Γ` such that EVERY `f + T t` (`‖t‖ ≤ r`) has a
norm-preserving `ℓ¹`-lift `u : Γ → ℝ` vanishing outside `J`. -/
theorem exists_highdim_common_support {d : ℕ} {Γ X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (j : X →ₗᵢ[ℝ] lp (fun _ : Γ => ℝ) ⊤)
    (hj : ∀ x : X, Tendsto (fun γ : Γ => j x γ) cofinite (𝓝 (0 : ℝ)))
    (f : X →L[ℝ] ℝ) (T : EuclideanSpace ℝ (Fin d) →L[ℝ] (X →L[ℝ] ℝ)) {r : ℝ} :
    ∃ J : Set Γ, J.Countable ∧
      ∀ t : EuclideanSpace ℝ (Fin d), ‖t‖ ≤ r → ∃ u : Γ → ℝ,
        (∀ γ, γ ∉ J → u γ = 0) ∧
        Summable (fun γ => |u γ|) ∧
        (∑' γ : Γ, |u γ| = ‖f + T t‖) ∧
        (∀ x : X, (f + T t) x = ∑' γ : Γ, u γ * j x γ) := by
  classical
  let toVec : (Fin d → ℚ) → EuclideanSpace ℝ (Fin d) := fun q =>
    (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i => (q i : ℝ))
  have hqlift : ∀ q : Fin d → ℚ, ∃ u : Γ → ℝ,
      Summable (fun γ => |u γ|) ∧
      (∑' γ : Γ, |u γ| = ‖f + T (toVec q)‖) ∧
      (∀ x : X, (f + T (toVec q)) x = ∑' γ : Γ, u γ * j x γ) :=
    fun q => exists_l1_lift j hj (f + T (toVec q))
  choose uq huq_sum huq_norm huq_eval using hqlift
  let J : Set Γ := ⋃ q : Fin d → ℚ, {γ : Γ | uq q γ ≠ 0}
  have hJ_count : J.Countable :=
    Set.countable_iUnion fun q => countable_support_of_summable_abs (huq_sum q)
  refine ⟨J, hJ_count, fun t htr => ?_⟩
  -- Pick rational vectors `qn n → t` with `‖toVec (qn n) - t‖ ≤ 1 / (n + 1)`
  have hqseq : ∀ n : ℕ, ∃ q : Fin d → ℚ, ‖toVec q - t‖ < 1 / ((n : ℝ) + 1) := by
    intro n
    let δ : ℝ := 1 / (((n : ℝ) + 1) * ((d : ℝ) + 1))
    have hδ : 0 < δ := by positivity
    have hcoord : ∀ i : Fin d, ∃ qi : ℚ, |(qi : ℝ) - t i| < δ := by
      intro i
      obtain ⟨qi, h1, h2⟩ := exists_rat_btwn (show t i - δ < t i + δ by linarith)
      exact ⟨qi, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
    choose q hq using hcoord
    refine ⟨q, ?_⟩
    have hsq : ‖toVec q - t‖ ^ 2 < (1 / ((n : ℝ) + 1)) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hsum : ∑ i : Fin d, ‖(toVec q - t).ofLp i‖ ^ 2 ≤ (d : ℝ) * δ ^ 2 := by
        calc ∑ i : Fin d, ‖(toVec q - t).ofLp i‖ ^ 2
            ≤ ∑ _i : Fin d, δ ^ 2 := Finset.sum_le_sum fun i _ => by
                have h1 : ‖(toVec q - t).ofLp i‖ = |(q i : ℝ) - t i| := rfl
                rw [h1]
                exact pow_le_pow_left₀ (abs_nonneg _) (hq i).le 2
          _ = (d : ℝ) * δ ^ 2 := by simp [Finset.sum_const]
      have hd_lt : (d : ℝ) * δ ^ 2 < (1 / ((n : ℝ) + 1)) ^ 2 := by
        dsimp only [δ]
        have h1 : (d : ℝ) < ((d : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) d]
        have hpos_n : 0 < ((n : ℝ) + 1) ^ 2 := by positivity
        have hpos_d : 0 < ((d : ℝ) + 1) ^ 2 := by positivity
        rw [div_pow, mul_pow, one_pow]
        calc (d : ℝ) * (1 / (((n : ℝ) + 1) ^ 2 * ((d : ℝ) + 1) ^ 2))
            = (d : ℝ) / ((d : ℝ) + 1) ^ 2 * (1 / ((n : ℝ) + 1) ^ 2) := by
                field_simp [hpos_n.ne', hpos_d.ne']
          _ < 1 * (1 / ((n : ℝ) + 1) ^ 2) :=
              mul_lt_mul_of_pos_right ((div_lt_one hpos_d).mpr h1) (by positivity)
          _ = (1 / ((n : ℝ) + 1)) ^ 2 := by rw [one_mul, div_pow, one_pow]
      linarith
    have hnn : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
    nlinarith [sq_nonneg (‖toVec q - t‖ - 1 / ((n : ℝ) + 1)), norm_nonneg (toVec q - t)]
  choose qn hqn using hqseq
  have hqn_tend : Tendsto (fun n : ℕ => toVec (qn n)) atTop (𝓝 t) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt hε
    filter_upwards [Filter.Ici_mem_atTop N₀] with n hn
    rw [dist_eq_norm]
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N₀ : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
    exact (hqn n).trans (h1.trans_lt hN₀)
  -- Sequence `Φn n := l1Dual (uq (qn n))` in weak*-compact ball of `WeakDual ℝ (c0Sub Γ)`
  let Φn : ℕ → c0Sub Γ →L[ℝ] ℝ := fun n => l1Dual (uq (qn n)) (huq_sum (qn n))
  let M : ℝ := ‖f‖ + (r + 1) * ‖T‖
  have hΦn_norm : ∀ n : ℕ, ‖Φn n‖ = ‖f + T (toVec (qn n))‖ := by
    intro n
    apply le_antisymm
    · exact (l1Dual_norm_le _ _).trans_eq (huq_norm (qn n))
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (Φn n)) fun x => ?_
      have heq : (f + T (toVec (qn n))) x = Φn n (toC0Sub j hj x) := huq_eval (qn n) x
      rw [heq]
      calc ‖Φn n (toC0Sub j hj x)‖ ≤ ‖Φn n‖ * ‖toC0Sub j hj x‖ := (Φn n).le_opNorm _
        _ = ‖Φn n‖ * ‖x‖ := by rw [(toC0Sub j hj).norm_map]
  have hΦn_le : ∀ n : ℕ, ‖Φn n‖ ≤ M := by
    intro n
    rw [hΦn_norm n]
    have hq_norm : ‖toVec (qn n)‖ ≤ r + 1 := by
      have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      have htri : ‖toVec (qn n)‖ ≤ ‖toVec (qn n) - t‖ + ‖t‖ := by
        have : toVec (qn n) = (toVec (qn n) - t) + t := by abel
        conv_lhs => rw [this]
        exact norm_add_le _ _
      linarith [hqn n]
    calc ‖f + T (toVec (qn n))‖ ≤ ‖f‖ + ‖T (toVec (qn n))‖ := norm_add_le _ _
      _ ≤ ‖f‖ + ‖T‖ * ‖toVec (qn n)‖ := add_le_add_right (T.le_opNorm _) _
      _ ≤ ‖f‖ + (r + 1) * ‖T‖ := by
            have := mul_le_mul_of_nonneg_left hq_norm (norm_nonneg T)
            linarith
  let B : Set (WeakDual ℝ (c0Sub Γ)) :=
    {w : WeakDual ℝ (c0Sub Γ) | ‖WeakDual.toStrongDual w‖ ≤ M}
  have hB_comp : IsCompact B := weakDual_isCompact_norm_le (Y := c0Sub Γ) M
  obtain ⟨w₀, _, hclust⟩ :=
    hB_comp.exists_clusterPt (f := Filter.map (fun n => StrongDual.toWeakDual (Φn n)) atTop)
      (le_principal_iff.mpr (Filter.eventually_map.mpr (Eventually.of_forall fun n => hΦn_le n)))
  let Φ₀ : c0Sub Γ →L[ℝ] ℝ := WeakDual.toStrongDual w₀
  have hΦ₀_offJ : ∀ γ, γ ∉ J → Φ₀ (c0Single γ) = 0 := by
    intro γ hγ
    by_contra hne
    have hpos : 0 < |Φ₀ (c0Single γ)| := abs_pos.mpr hne
    let U : Set (WeakDual ℝ (c0Sub Γ)) :=
      {w | |WeakDual.toStrongDual w (c0Single γ) - Φ₀ (c0Single γ)| < |Φ₀ (c0Single γ)|}
    have hU : U ∈ 𝓝 w₀ := by
      have hc : Continuous (fun w : WeakDual ℝ (c0Sub Γ) =>
          |WeakDual.toStrongDual w (c0Single γ) - Φ₀ (c0Single γ)|) :=
        ((WeakDual.eval_continuous (c0Single γ)).sub continuous_const).abs
      exact hc.continuousAt.preimage_mem_nhds
        (Iio_mem_nhds (by simp only [Φ₀, sub_self, abs_zero]; exact hpos))
    have hne_f : (𝓝 w₀ ⊓ Filter.map (fun n => StrongDual.toWeakDual (Φn n)) atTop).NeBot := hclust
    have hmem : U ∩ Set.range (fun n => StrongDual.toWeakDual (Φn n)) ∈
        𝓝 w₀ ⊓ Filter.map (fun n => StrongDual.toWeakDual (Φn n)) atTop :=
      Filter.inter_mem_inf hU (Filter.mem_map.mpr (Eventually.of_forall fun n => ⟨n, rfl⟩))
    obtain ⟨_, hU1, n, rfl⟩ := hne_f.nonempty_of_mem hmem
    have hzero : Φn n (c0Single γ) = 0 := by
      have h1 : Φn n (c0Single γ) = uq (qn n) γ := by
        change ∑' i : Γ, uq (qn n) i * (if i = γ then (1 : ℝ) else 0) = uq (qn n) γ
        rw [tsum_eq_single γ (fun i hi => by simp [hi])]; simp
      rw [h1]
      by_contra hne'
      exact hγ (Set.mem_iUnion.mpr ⟨qn n, hne'⟩)
    change |Φn n (c0Single γ) - Φ₀ (c0Single γ)| < |Φ₀ (c0Single γ)| at hU1
    rw [hzero, zero_sub, abs_neg] at hU1
    exact lt_irrefl _ hU1
  have hΦ₀_eq : ∀ x : X, Φ₀ (toC0Sub j hj x) = (f + T t) x := by
    intro x
    by_contra hne
    set gap : ℝ := |Φ₀ (toC0Sub j hj x) - (f + T t) x|
    have hgap : 0 < gap := abs_pos.mpr (sub_ne_zero.mpr hne)
    let U : Set (WeakDual ℝ (c0Sub Γ)) :=
      {w | |WeakDual.toStrongDual w (toC0Sub j hj x) - Φ₀ (toC0Sub j hj x)| < gap / 2}
    have hU : U ∈ 𝓝 w₀ := by
      have hc : Continuous (fun w : WeakDual ℝ (c0Sub Γ) =>
          |WeakDual.toStrongDual w (toC0Sub j hj x) - Φ₀ (toC0Sub j hj x)|) :=
        ((WeakDual.eval_continuous (toC0Sub j hj x)).sub continuous_const).abs
      exact hc.continuousAt.preimage_mem_nhds
        (Iio_mem_nhds (by simp only [Φ₀, sub_self, abs_zero]; linarith))
    have hev : ∀ᶠ n : ℕ in atTop, |(f + T (toVec (qn n))) x - (f + T t) x| < gap / 2 := by
      have htend_op : Tendsto (fun n : ℕ => f + T (toVec (qn n))) atTop (𝓝 (f + T t)) :=
        tendsto_const_nhds.add (T.continuous.tendsto t |>.comp hqn_tend)
      have htend_eval : Tendsto (fun n : ℕ => (f + T (toVec (qn n))) x) atTop (𝓝 ((f + T t) x)) :=
        (ContinuousLinearMap.apply ℝ ℝ x).continuous.tendsto _ |>.comp htend_op
      filter_upwards [htend_eval.eventually (Metric.ball_mem_nhds _ (by linarith : 0 < gap / 2))] with n hn
      simpa [Real.dist_eq] using hn
    have hne_f : (𝓝 w₀ ⊓ Filter.map (fun n => StrongDual.toWeakDual (Φn n)) atTop).NeBot := hclust
    have hmem : U ∩ (fun n => StrongDual.toWeakDual (Φn n)) ''
        {n | |(f + T (toVec (qn n))) x - (f + T t) x| < gap / 2} ∈
        𝓝 w₀ ⊓ Filter.map (fun n => StrongDual.toWeakDual (Φn n)) atTop :=
      Filter.inter_mem_inf hU (Filter.mem_map.mpr (hev.mono fun n hn => ⟨n, hn, rfl⟩))
    obtain ⟨_, hU1, n, hn_close, rfl⟩ := hne_f.nonempty_of_mem hmem
    have heval_n : Φn n (toC0Sub j hj x) = (f + T (toVec (qn n))) x := (huq_eval (qn n) x).symm
    change |Φn n (toC0Sub j hj x) - Φ₀ (toC0Sub j hj x)| < gap / 2 at hU1
    change |(f + T (toVec (qn n))) x - (f + T t) x| < gap / 2 at hn_close
    rw [heval_n] at hU1
    have htri := abs_sub_le (Φ₀ (toC0Sub j hj x)) ((f + T (toVec (qn n))) x) ((f + T t) x)
    rw [abs_sub_comm (Φ₀ (toC0Sub j hj x)) ((f + T (toVec (qn n))) x)] at htri
    change gap ≤ _ at htri
    linarith
  have hΦ₀_norm : ‖Φ₀‖ = ‖f + T t‖ := by
    apply le_antisymm
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y => ?_
      by_contra hgt; push Not at hgt
      set gap : ℝ := ‖Φ₀ y‖ - ‖f + T t‖ * ‖y‖
      have hgap : 0 < gap := sub_pos.mpr hgt
      let U : Set (WeakDual ℝ (c0Sub Γ)) := {w | |WeakDual.toStrongDual w y - Φ₀ y| < gap / 2}
      have hU : U ∈ 𝓝 w₀ := by
        have hc : Continuous (fun w : WeakDual ℝ (c0Sub Γ) =>
            |WeakDual.toStrongDual w y - Φ₀ y|) :=
          ((WeakDual.eval_continuous y).sub continuous_const).abs
        exact hc.continuousAt.preimage_mem_nhds
          (Iio_mem_nhds (by simp only [Φ₀, sub_self, abs_zero]; linarith))
      have hev : ∀ᶠ n : ℕ in atTop, ‖Φn n‖ * ‖y‖ < ‖f + T t‖ * ‖y‖ + gap / 2 := by
        have htend_n : Tendsto (fun n : ℕ => ‖Φn n‖ * ‖y‖) atTop (𝓝 (‖f + T t‖ * ‖y‖)) := by
          simp_rw [hΦn_norm]
          exact ((tendsto_const_nhds.add (T.continuous.tendsto t |>.comp hqn_tend)).norm).mul
            tendsto_const_nhds
        exact htend_n.eventually (Iio_mem_nhds (by linarith))
      have hne_f : (𝓝 w₀ ⊓ Filter.map (fun n => StrongDual.toWeakDual (Φn n)) atTop).NeBot := hclust
      have hmem : U ∩ (fun n => StrongDual.toWeakDual (Φn n)) ''
          {n | ‖Φn n‖ * ‖y‖ < ‖f + T t‖ * ‖y‖ + gap / 2} ∈
          𝓝 w₀ ⊓ Filter.map (fun n => StrongDual.toWeakDual (Φn n)) atTop :=
        Filter.inter_mem_inf hU (Filter.mem_map.mpr (hev.mono fun n hn => ⟨n, hn, rfl⟩))
      obtain ⟨_, hU1, n, hn_bd, rfl⟩ := hne_f.nonempty_of_mem hmem
      have h1 : ‖Φn n y‖ ≤ ‖Φn n‖ * ‖y‖ := (Φn n).le_opNorm y
      have h2 : ‖Φ₀ y‖ - ‖Φn n y‖ ≤ |Φn n y - Φ₀ y| := by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm]
        exact abs_sub_abs_le_abs_sub _ _
      change |Φn n y - Φ₀ y| < gap / 2 at hU1
      change ‖Φn n‖ * ‖y‖ < ‖f + T t‖ * ‖y‖ + gap / 2 at hn_bd
      linarith
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg Φ₀) fun x => ?_
      rw [← hΦ₀_eq x]
      calc ‖Φ₀ (toC0Sub j hj x)‖ ≤ ‖Φ₀‖ * ‖toC0Sub j hj x‖ := Φ₀.le_opNorm _
        _ = ‖Φ₀‖ * ‖x‖ := by rw [(toC0Sub j hj).norm_map]
  obtain ⟨hsum0, htsum0, heval0⟩ := c0Sub_dual_l1 Φ₀
  refine ⟨fun γ => Φ₀ (c0Single γ), hΦ₀_offJ, hsum0, htsum0.trans hΦ₀_norm, fun x => ?_⟩
  rw [← hΦ₀_eq x]
  exact heval0 (toC0Sub j hj x)

/-! ### Part 3: Density-point `2d`-ball convex-hull cover (the core construction) -/

/-- If `pts : Fin d × Bool → EuclideanSpace ℝ (Fin d)` (`d ≥ 1`) satisfies
`‖pts (i, σ) - (u + (σ_sign * ‖u‖ / 2) • e_i)‖ ≤ ‖u‖ / (4 √d)` for every `(i, σ)`, then `u`
lies in the convex hull of `pts`, i.e. `u = ∑ p, w p • pts p` with `w ≥ 0`, `∑ w = 1`. -/
theorem mem_convexHull_of_ball_samples {d : ℕ} (hd : 0 < d)
    (u : EuclideanSpace ℝ (Fin d)) (hu : u ≠ 0)
    (pts : Fin d × Bool → EuclideanSpace ℝ (Fin d))
    (hpts : ∀ (i : Fin d) (σ : Bool),
      ‖pts (i, σ) - (u + ((if σ then (1 : ℝ) else -1) * ‖u‖ / 2) •
        EuclideanSpace.single i (1 : ℝ))‖ ≤ ‖u‖ / (4 * Real.sqrt d)) :
    ∃ w : Fin d × Bool → ℝ, (∀ p, 0 ≤ w p) ∧ (∑ p, w p = 1) ∧ ∑ p, w p • pts p = u := by
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
  have hu_mem : u ∈ convexHull ℝ (Set.range pts) := by
    by_contra hnot
    have hcpt : IsCompact (convexHull ℝ (Set.range pts)) :=
      (Set.finite_range pts).isCompact_convexHull ℝ
    obtain ⟨φ, c, hφ_lt, hc_lt⟩ :=
      geometric_hahn_banach_closed_point
        (convex_convexHull ℝ (Set.range pts)) hcpt.isClosed hnot
    let ξ : EuclideanSpace ℝ (Fin d) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm φ
    have hφ_eq : ∀ x, φ x = ⟪ξ, x⟫ := fun x => by
      simp [ξ]
    have hneg_all : ∀ p : Fin d × Bool, ⟪ξ, pts p - u⟫ < 0 := by
      intro p
      rw [inner_sub_right, ← hφ_eq, ← hφ_eq]
      have h1 := hφ_lt (pts p) (subset_convexHull ℝ _ ⟨p, rfl⟩)
      linarith
    have hξ0 : ξ ≠ 0 := by
      intro h0
      have h := hneg_all (⟨0, hd⟩, true)
      rw [h0, inner_zero_left] at h
      exact lt_irrefl 0 h
    have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ0
    -- Choose coordinate `i : Fin d` with `|ξ i| ≥ ‖ξ‖ / √d`
    have hex_i : ∃ i : Fin d, ‖ξ‖ / Real.sqrt d ≤ |ξ i| := by
      by_contra hno
      push Not at hno
      have hsum : ∑ i : Fin d, (ξ i) ^ 2 < ‖ξ‖ ^ 2 := by
        have hlt_each : ∀ i : Fin d, (ξ i) ^ 2 < ‖ξ‖ ^ 2 / (d : ℝ) := by
          intro i
          have h1 := hno i
          have hsq : |ξ i| ^ 2 < (‖ξ‖ / Real.sqrt d) ^ 2 :=
            pow_lt_pow_left₀ h1 (abs_nonneg _) two_ne_zero
          rw [sq_abs, div_pow, Real.sq_sqrt hd_pos.le] at hsq
          exact hsq
        have hne_fin : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
        calc ∑ i : Fin d, (ξ i) ^ 2
            < ∑ _i : Fin d, ‖ξ‖ ^ 2 / (d : ℝ) :=
              Finset.sum_lt_sum_of_nonempty hne_fin fun i _ => hlt_each i
          _ = (d : ℝ) * (‖ξ‖ ^ 2 / (d : ℝ)) := by simp [Finset.sum_const]
          _ = ‖ξ‖ ^ 2 := mul_div_cancel₀ _ hd_pos.ne'
      have hsq_eq : ∑ i : Fin d, (ξ i) ^ 2 = ‖ξ‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]
      linarith
    obtain ⟨i, hi⟩ := hex_i
    let σ : Bool := decide (0 ≤ ξ i)
    have hsign : (if σ then (1 : ℝ) else -1) * ξ i = |ξ i| := by
      dsimp only [σ]
      by_cases h0 : 0 ≤ ξ i
      · simp [h0, abs_of_nonneg h0]
      · push Not at h0
        simp [not_le.mpr h0, abs_of_neg h0]
    let e_i : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i (1 : ℝ)
    let center_i : EuclideanSpace ℝ (Fin d) :=
      u + ((if σ then (1 : ℝ) else -1) * ‖u‖ / 2) • e_i
    have he_inner : ⟪ξ, e_i⟫ = ξ i := by
      rw [EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply, star_trivial]
    have hmain : ⟪ξ, center_i - u⟫ ≥ ‖ξ‖ * ‖u‖ / (2 * Real.sqrt d) := by
      have heq : center_i - u = ((if σ then (1 : ℝ) else -1) * ‖u‖ / 2) • e_i := by
        dsimp only [center_i]; abel
      rw [heq, real_inner_smul_right, he_inner]
      have h1 : (if σ then (1 : ℝ) else -1) * ‖u‖ / 2 * ξ i = |ξ i| * (‖u‖ / 2) := by
        calc (if σ then (1 : ℝ) else -1) * ‖u‖ / 2 * ξ i
            = ((if σ then (1 : ℝ) else -1) * ξ i) * (‖u‖ / 2) := by ring
          _ = |ξ i| * (‖u‖ / 2) := by rw [hsign]
      rw [h1]
      have h2 := mul_le_mul_of_nonneg_right hi (show 0 ≤ ‖u‖ / 2 by positivity)
      have h3 : ‖ξ‖ / Real.sqrt d * (‖u‖ / 2) = ‖ξ‖ * ‖u‖ / (2 * Real.sqrt d) := by ring
      linarith
    have herr : |⟪ξ, pts (i, σ) - center_i⟫| ≤ ‖ξ‖ * ‖u‖ / (4 * Real.sqrt d) := by
      calc |⟪ξ, pts (i, σ) - center_i⟫|
          ≤ ‖ξ‖ * ‖pts (i, σ) - center_i‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖ξ‖ * (‖u‖ / (4 * Real.sqrt d)) :=
            mul_le_mul_of_nonneg_left (hpts i σ) hξ_pos.le
        _ = ‖ξ‖ * ‖u‖ / (4 * Real.sqrt d) := by ring
    have hsplit : pts (i, σ) - u = (center_i - u) + (pts (i, σ) - center_i) := by abel
    have hpos_in : 0 < ⟪ξ, pts (i, σ) - u⟫ := by
      rw [hsplit, inner_add_right]
      have hlo := (abs_le.mp herr).1
      have hgap : 0 < ‖ξ‖ * ‖u‖ / (4 * Real.sqrt d) := by positivity
      have htwice : ‖ξ‖ * ‖u‖ / (2 * Real.sqrt d) = 2 * (‖ξ‖ * ‖u‖ / (4 * Real.sqrt d)) := by ring
      linarith
    exact lt_asymm hpos_in (hneg_all (i, σ))
  -- Extract explicit convex weights over `Fin d × Bool`
  have hmem_img : u ∈ convexHull ℝ ((Finset.univ : Finset (Fin d × Bool)).image pts : Set _) := by
    simpa [Finset.coe_image, Finset.coe_univ, Set.image_univ] using hu_mem
  rw [Finset.convexHull_eq] at hmem_img
  obtain ⟨w_img, hw_nn, hw_sum, hw_eq⟩ := hmem_img
  -- Pull back weights from `Finset.univ.image pts` to `Fin d × Bool` using `Finset.sum_fiberwise`
  classical
  let pick : EuclideanSpace ℝ (Fin d) → Fin d × Bool := fun y =>
    if h : ∃ p : Fin d × Bool, pts p = y then h.choose else (⟨0, hd⟩, true)
  let w : Fin d × Bool → ℝ := fun p =>
    ∑ y ∈ (Finset.univ : Finset (Fin d × Bool)).image pts, if pick y = p then w_img y else 0
  have hpick_mem : ∀ y ∈ (Finset.univ : Finset (Fin d × Bool)).image pts,
      pts (pick y) = y := by
    intro y hy
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hy
    have hex : ∃ q : Fin d × Bool, pts q = pts p := ⟨p, rfl⟩
    simp only [pick, hex, ↓reduceDIte]
    exact hex.choose_spec
  refine ⟨w, ?_, ?_, ?_⟩
  · intro p
    exact Finset.sum_nonneg fun y hy => by split_ifs; exacts [hw_nn y hy, le_rfl]
  · calc ∑ p : Fin d × Bool, w p
        = ∑ y ∈ Finset.univ.image pts, ∑ p : Fin d × Bool, if pick y = p then w_img y else 0 := by
            dsimp only [w]; exact Finset.sum_comm
      _ = ∑ y ∈ Finset.univ.image pts, w_img y := Finset.sum_congr rfl fun y _ => by simp
      _ = 1 := hw_sum
  · calc ∑ p : Fin d × Bool, w p • pts p
        = ∑ p : Fin d × Bool, ∑ y ∈ Finset.univ.image pts,
            (if pick y = p then w_img y else 0) • pts p :=
            Finset.sum_congr rfl fun p _ => by dsimp only [w]; rw [Finset.sum_smul]
      _ = ∑ y ∈ Finset.univ.image pts, ∑ p : Fin d × Bool,
            (if pick y = p then w_img y else 0) • pts p := Finset.sum_comm
      _ = ∑ y ∈ Finset.univ.image pts, w_img y • y := Finset.sum_congr rfl fun y hy => by
            rw [Finset.sum_eq_single (pick y)]
            · simp [hpick_mem y hy]
            · intro p _ hne; simp [Ne.symm hne]
            · intro hnot; exact absurd (Finset.mem_univ _) hnot
      _ = u := by simpa [Finset.centerMass, hw_sum] using hw_eq

/-- **the core construction (density point convex-hull sampling in `ℝ^d`):**
For any set `S ⊆ EuclideanSpace ℝ (Fin d)` (`d ≥ 1`) with `μH[finrank] S ≠ 0`, there exists
`t ∈ S` and `δ₀ > 0` such that every `u ≠ 0` with `‖u‖ ≤ δ₀` is a convex combination of points
`s` satisfying `t + s ∈ S` and `‖s‖ ≤ 2 * ‖u‖`. -/
theorem exists_density_convex_cover {d : ℕ} (hd : 0 < d)
    (S : Set (EuclideanSpace ℝ (Fin d)))
    (hS : (μH[(Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ)] :
      Measure (EuclideanSpace ℝ (Fin d))) S ≠ 0) :
    ∃ t ∈ S, ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ u : EuclideanSpace ℝ (Fin d), 0 < ‖u‖ → ‖u‖ ≤ δ₀ →
        ∃ (w : Fin d × Bool → ℝ) (pts : Fin d × Bool → EuclideanSpace ℝ (Fin d)),
          (∀ p, 0 ≤ w p) ∧ (∑ p, w p = 1) ∧
          (∀ p, t + pts p ∈ S ∧ ‖pts p‖ ≤ 2 * ‖u‖) ∧
          ∑ p, w p • pts p = u := by
  let μ : Measure (EuclideanSpace ℝ (Fin d)) :=
    μH[(Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ)]
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt d := by
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    exact Real.one_le_sqrt.mpr hd1
  let K_scale : ℝ := 8 * Real.sqrt d
  obtain ⟨t, htS, hd_tend⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hS
    (IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div μ S K_scale)
  have hev_each : ∀ p : Fin d × Bool, ∀ᶠ u : EuclideanSpace ℝ (Fin d) in 𝓝[≠] 0,
      (S ∩ closedBall (t + u + ((if p.2 then (1 : ℝ) else -1) * ‖u‖ / 2) •
        EuclideanSpace.single p.1 (1 : ℝ)) (‖u‖ / (4 * Real.sqrt d))).Nonempty := by
    intro ⟨i, σ⟩
    let c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun u =>
      t + u + ((if σ then (1 : ℝ) else -1) * ‖u‖ / 2) • EuclideanSpace.single i (1 : ℝ)
    let rad : EuclideanSpace ℝ (Fin d) → ℝ := fun u => ‖u‖ / (4 * Real.sqrt d)
    have hr : Tendsto rad (𝓝[≠] (0 : EuclideanSpace ℝ (Fin d))) (𝓝[>] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨?_, ?_⟩
      · have hc : Continuous rad := continuous_norm.div_const _
        have h0 : Tendsto rad (𝓝 0) (𝓝 0) := by
          simpa [rad] using hc.tendsto (0 : EuclideanSpace ℝ (Fin d))
        exact h0.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with u hu
        have hu0 : u ≠ 0 := hu
        exact div_pos (norm_pos_iff.mpr hu0) (by positivity)
    have hc_mem : ∀ᶠ u : EuclideanSpace ℝ (Fin d) in 𝓝[≠] 0,
        t ∈ closedBall (c u) (K_scale * rad u) := by
      filter_upwards with u
      rw [mem_closedBall, dist_eq_norm]
      have hdiff : t - c u = -(u + ((if σ then (1 : ℝ) else -1) * ‖u‖ / 2) •
          EuclideanSpace.single i (1 : ℝ)) := by dsimp only [c]; abel
      rw [hdiff, norm_neg]
      have hkr : K_scale * rad u = 2 * ‖u‖ := by
        dsimp only [K_scale, rad]; field_simp [hsqrt_pos.ne']; ring
      rw [hkr]
      have hsingle : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by
        rw [EuclideanSpace.norm_eq]; simp
      have hsign : |(if σ then (1 : ℝ) else -1)| = 1 := by cases σ <;> norm_num
      calc ‖u + ((if σ then (1 : ℝ) else -1) * ‖u‖ / 2) • EuclideanSpace.single i (1 : ℝ)‖
          ≤ ‖u‖ + ‖((if σ then (1 : ℝ) else -1) * ‖u‖ / 2) • EuclideanSpace.single i (1 : ℝ)‖ :=
            norm_add_le _ _
        _ = ‖u‖ + ‖u‖ / 2 := by
            rw [norm_smul, hsingle, mul_one, Real.norm_eq_abs, abs_div, abs_mul, hsign, one_mul,
              abs_of_nonneg (norm_nonneg u), abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        _ ≤ 2 * ‖u‖ := by linarith [norm_nonneg u]
    have hlim := hd_tend c rad hr hc_mem
    filter_upwards [hlim.eventually (lt_mem_nhds zero_lt_one)] with u hu_pos
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    change S ∩ closedBall (c u) (rad u) = ∅ at hemp
    simp [hemp] at hu_pos
  have hev_all : ∀ᶠ u : EuclideanSpace ℝ (Fin d) in 𝓝[≠] 0, ∀ p : Fin d × Bool,
      (S ∩ closedBall (t + u + ((if p.2 then (1 : ℝ) else -1) * ‖u‖ / 2) •
        EuclideanSpace.single p.1 (1 : ℝ)) (‖u‖ / (4 * Real.sqrt d))).Nonempty :=
    Filter.eventually_all.mpr hev_each
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_all
  obtain ⟨δ₁, hδ₁, hball⟩ := hev_all
  refine ⟨t, htS, δ₁ / 2, half_pos hδ₁, fun u hu_pos hu_le => ?_⟩
  have hu_ne : u ≠ 0 := norm_pos_iff.mp hu_pos
  have hnonemp := hball (by rw [dist_zero_right]; linarith) hu_ne
  choose y hyS hyB using hnonemp
  let pts : Fin d × Bool → EuclideanSpace ℝ (Fin d) := fun p => y p - t
  have hpts_ball : ∀ (i : Fin d) (σ : Bool),
      ‖pts (i, σ) - (u + ((if σ then (1 : ℝ) else -1) * ‖u‖ / 2) •
        EuclideanSpace.single i (1 : ℝ))‖ ≤ ‖u‖ / (4 * Real.sqrt d) := by
    intro i σ
    have h := hyB (i, σ)
    rw [mem_closedBall, dist_eq_norm] at h
    have heq : pts (i, σ) - (u + ((if σ then (1 : ℝ) else -1) * ‖u‖ / 2) •
        EuclideanSpace.single i (1 : ℝ)) =
        y (i, σ) - (t + u + ((if σ then (1 : ℝ) else -1) * ‖u‖ / 2) •
          EuclideanSpace.single i (1 : ℝ)) := by dsimp only [pts]; abel
    rw [heq]
    exact h
  obtain ⟨w, hw_nn, hw_sum, hw_eq⟩ := mem_convexHull_of_ball_samples hd u hu_ne pts hpts_ball
  refine ⟨w, pts, hw_nn, hw_sum, fun ⟨i, σ⟩ => ?_, hw_eq⟩
  refine ⟨by dsimp only [pts]; simpa using hyS (i, σ), ?_⟩
  let center_p : EuclideanSpace ℝ (Fin d) :=
    u + ((if σ then (1 : ℝ) else -1) * ‖u‖ / 2) • EuclideanSpace.single i (1 : ℝ)
  have hsingle : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by
    rw [EuclideanSpace.norm_eq]; simp
  have hsign : |(if σ then (1 : ℝ) else -1)| = 1 := by cases σ <;> norm_num
  have hcen : ‖center_p‖ ≤ 3 / 2 * ‖u‖ := by
    dsimp only [center_p]
    calc ‖u + ((if σ then (1 : ℝ) else -1) * ‖u‖ / 2) • EuclideanSpace.single i (1 : ℝ)‖
        ≤ ‖u‖ + ‖((if σ then (1 : ℝ) else -1) * ‖u‖ / 2) • EuclideanSpace.single i (1 : ℝ)‖ :=
          norm_add_le _ _
      _ = ‖u‖ + ‖u‖ / 2 := by
          rw [norm_smul, hsingle, mul_one, Real.norm_eq_abs, abs_div, abs_mul, hsign, one_mul,
            abs_of_nonneg hu_pos.le, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ = 3 / 2 * ‖u‖ := by ring
  have hrad_le : ‖u‖ / (4 * Real.sqrt d) ≤ ‖u‖ / 4 := by
    refine div_le_div_of_nonneg_left hu_pos.le (by norm_num) ?_
    linarith
  have htri : ‖pts (i, σ)‖ ≤ ‖pts (i, σ) - center_p‖ + ‖center_p‖ := by
    have : pts (i, σ) = (pts (i, σ) - center_p) + center_p := by abel
    conv_lhs => rw [this]
    exact norm_add_le _ _
  linarith [hpts_ball i σ]

/-! ### Part 4: Full the core construction two-scale affine subspace theorem -/

/-- **the core construction (two-scale perturbed affine subspace `(R, m, a₀)`):**
Given `j, hj` into `c₀(Γ)`, `d ≥ 1`, `f : X →L[ℝ] ℝ` (`‖f‖ = 1`),
`T : EuclideanSpace ℝ (Fin d) →L[ℝ] (X →L[ℝ] ℝ)`, `r > 0`, `∀ ‖t‖ ≤ r, ‖f + T t‖ ≤ √(1 + ‖t‖²)`,
`1 < A`, `0 < l_curv`, and accuracy `τ > 0`, there exist `R : X →L[ℝ] ℝ`,
`m : EuclideanSpace ℝ (Fin d)`, and `a₀ : ℝ` (`0 < a₀ < min (1 / 8) (r / 8)`) such that:
1. `‖R - f‖ < τ`, `|‖R‖ - 1| < τ`, `‖m‖ < τ`,
2. Outer bound `(3)`: `∀ h, ‖h‖ ≤ r / 2 → ‖R + T h‖ ≤ ‖R‖ + ⟪m, h⟫ + A * ‖h‖² / 2`,
3. Inner bound `(4)`: `∀ h, ‖h‖ ≤ 2 * a₀ → ‖R + T h‖ ≤ ‖R‖ + ⟪m, h⟫ + l_curv * ‖h‖² / 4`. -/
theorem exists_two_scale_subspace {d : ℕ} (hd : 0 < d) {Γ X : Type*} [DecidableEq Γ]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (j : X →ₗᵢ[ℝ] lp (fun _ : Γ => ℝ) ⊤)
    (hj : ∀ x : X, Tendsto (fun γ : Γ => j x γ) cofinite (𝓝 (0 : ℝ)))
    (f : X →L[ℝ] ℝ) (T : EuclideanSpace ℝ (Fin d) →L[ℝ] (X →L[ℝ] ℝ))
    (hf1 : ‖f‖ = 1) {r A l_curv τ : ℝ} (hr : 0 < r)
    (hlines : ∀ t : EuclideanSpace ℝ (Fin d), ‖t‖ ≤ r → ‖f + T t‖ ≤ Real.sqrt (1 + ‖t‖ ^ 2))
    (hA : 1 < A) (hl : 0 < l_curv) (hτ : 0 < τ) :
    ∃ (R : X →L[ℝ] ℝ) (m : EuclideanSpace ℝ (Fin d)) (a₀ : ℝ),
      0 < a₀ ∧ a₀ < min (1 / 8) (r / 8) ∧
      ‖R - f‖ < τ ∧
      |‖R‖ - 1| < τ ∧
      ‖m‖ < τ ∧
      (∀ h : EuclideanSpace ℝ (Fin d), ‖h‖ ≤ r / 2 →
        ‖R + T h‖ ≤ ‖R‖ + ⟪m, h⟫ + A * ‖h‖ ^ 2 / 2) ∧
      (∀ h : EuclideanSpace ℝ (Fin d), ‖h‖ ≤ 2 * a₀ →
        ‖R + T h‖ ≤ ‖R‖ + ⟪m, h⟫ + l_curv * ‖h‖ ^ 2 / 4) := by
  have hA0 : 0 < A := by linarith
  have hAm1 : 0 < A - 1 := by linarith
  -- Fix `lam > max 1 (8 * A / l_curv)` so `4 * A / lam < l_curv / 2`
  let lam : ℝ := max 2 (16 * A / l_curv)
  have hlam1 : 1 ≤ lam := (by norm_num : (1 : ℝ) ≤ 2).trans (le_max_left _ _)
  have hlam_pos : 0 < lam := by linarith
  have hlam_curv : 4 * A / lam ≤ l_curv / 4 := by
    have h1 : 16 * A / l_curv ≤ lam := le_max_right _ _
    have h2 : 16 * A ≤ lam * l_curv := (div_le_iff₀ hl).mp h1
    rw [div_le_div_iff₀ hlam_pos (by norm_num : (0 : ℝ) < 4)]
    linarith
  -- Choose `η > 0` and `ε > 0` small enough for all closeness bounds `< τ`
  let Cη : ℝ := (2 / (A - 1)) * (‖T‖ + A + 1) + 1
  have hCη : 0 < Cη := by positivity
  let η : ℝ := min (r * (A - 1) / 32) (τ / (4 * Cη))
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hη_small : 2 * η / (A - 1) < r / 8 := by
    have h1 : η ≤ r * (A - 1) / 32 := min_le_left _ _
    rw [div_lt_iff₀ hAm1]
    linarith
  let ε : ℝ := τ / (4 * (lam + 1))
  have hε : 0 < ε := by positivity
  -- Step 1: Multivariate contact set `K` of positive `d`-dimensional measure
  obtain ⟨K, m_of, hK_meas, hK_t, hK_m, hK_quad⟩ :=
    exists_highdim_contact_set f T hf1 hr hlines hA hη hη_small
  -- Step 2: Countable common support `J ⊆ Γ`
  obtain ⟨J, hJ_count, hJ_lift⟩ := exists_highdim_common_support j hj f T (r := r)
  have : Countable J := hJ_count.to_subtype
  -- Step 3: Countable rational `ℓ¹`-head cover `S_a` of `K`
  let P : (J →₀ ℚ) → (X →L[ℝ] ℝ) := fun a =>
    ∑ γ ∈ a.support, ((a γ : ℚ) : ℝ) • coordDual j γ.1
  let L_res : (c0Sub Γ →L[ℝ] ℝ) →ₗ[ℝ] (X →L[ℝ] ℝ) :=
    { toFun := fun Φ => Φ.comp (toC0Sub j hj).toContinuousLinearMap
      map_add' := fun _ _ => by ext x; simp
      map_smul' := fun _ _ => by ext x; simp }
  have hL_contr : ∀ Φ : c0Sub Γ →L[ℝ] ℝ, ‖L_res Φ‖ ≤ ‖Φ‖ := by
    intro Φ
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg Φ) fun x => ?_
    change ‖Φ (toC0Sub j hj x)‖ ≤ ‖Φ‖ * ‖x‖
    calc ‖Φ (toC0Sub j hj x)‖ ≤ ‖Φ‖ * ‖toC0Sub j hj x‖ := Φ.le_opNorm _
      _ = ‖Φ‖ * ‖x‖ := by rw [(toC0Sub j hj).norm_map]
  have hcover : ∀ t ∈ K, ∃ a : J →₀ ℚ,
      ‖f + T t‖ = ‖P a‖ + ‖f + T t - P a‖ ∧ ‖f + T t - P a‖ ≤ ε := by
    intro t ht
    have htr : ‖t‖ ≤ r := by linarith [(hK_t t ht).trans_lt hη_small]
    obtain ⟨u, hu_offJ, hu_sum, hu_norm, hu_eval⟩ := hJ_lift t htr
    have htail : ∃ F : Finset Γ, (∑' γ : Γ, |u γ|) - ∑ γ ∈ F, |u γ| < ε / 2 := by
      have htend : Tendsto (fun s : Finset Γ => ∑ γ ∈ s, |u γ|) atTop (𝓝 (∑' γ : Γ, |u γ|)) :=
        hu_sum.hasSum
      rw [Metric.tendsto_nhds] at htend
      obtain ⟨F, hF⟩ := (htend (ε / 2) (by linarith)).exists_forall_of_atTop
      refine ⟨F, ?_⟩
      have hdist := hF F le_rfl
      rw [Real.dist_eq, abs_sub_comm] at hdist
      exact (le_abs_self _).trans_lt hdist
    obtain ⟨F, hF_tail⟩ := htail
    let δr : ℝ := ε / (2 * ((F.card : ℝ) + 1))
    have hF1_pos : (0 : ℝ) < (F.card : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) F.card]
    have hδr : 0 < δr := div_pos hε (mul_pos (by norm_num) hF1_pos)
    have hround : ∀ γ : Γ, ∃ q : ℚ, |u γ| = |(q : ℝ)| + |u γ - (q : ℝ)| ∧ |u γ - (q : ℝ)| ≤ δr :=
      fun γ => exists_rat_toward_zero (u γ) hδr
    choose q_of hq_add hq_err using hround
    let F_nz : Finset Γ := F.filter (fun γ => u γ ≠ 0)
    have hF_sub_J : ∀ γ ∈ F_nz, γ ∈ J := by
      intro γ hγ
      rw [Finset.mem_filter] at hγ
      by_contra hnot
      exact hγ.2 (hu_offJ γ hnot)
    classical
    let a : J →₀ ℚ :=
      F_nz.attach.sum fun γ => Finsupp.single ⟨γ.1, hF_sub_J γ.1 γ.2⟩ (q_of γ.1)
    let a_ext : Γ → ℝ := fun γ => if h : γ ∈ J then ((a ⟨γ, h⟩ : ℚ) : ℝ) else 0
    have ha_val : ∀ γ : Γ, a_ext γ = if γ ∈ F_nz then (q_of γ : ℝ) else 0 := by
      intro γ
      by_cases hγ : γ ∈ F_nz
      · have hγJ : γ ∈ J := hF_sub_J γ hγ
        simp only [a_ext, hγJ, ↓reduceDIte, hγ, ↓reduceIte]
        have ha_eval : a ⟨γ, hγJ⟩ = q_of γ := by
          dsimp only [a]
          rw [Finsupp.finsetSum_apply, Finset.sum_eq_single ⟨γ, hγ⟩]
          · simp
          · intro b _ hne
            have hne' : (⟨b.1, hF_sub_J b.1 b.2⟩ : J) ≠ ⟨γ, hγJ⟩ := by
              intro heq; apply hne; exact Subtype.ext (congrArg (Subtype.val : J → Γ) heq)
            simp [hne']
          · intro hmem; exact absurd (Finset.mem_attach _ ⟨γ, hγ⟩) hmem
        rw [ha_eval]
      · by_cases hγJ : γ ∈ J
        · simp only [a_ext, hγJ, ↓reduceDIte, hγ, ↓reduceIte]
          have ha_eval : a ⟨γ, hγJ⟩ = 0 := by
            dsimp only [a]
            rw [Finsupp.finsetSum_apply]
            refine Finset.sum_eq_zero fun b _ => ?_
            have hne' : (⟨b.1, hF_sub_J b.1 b.2⟩ : J) ≠ ⟨γ, hγJ⟩ := by
              intro heq
              have hval : b.1 = γ := congrArg (Subtype.val : J → Γ) heq
              exact hγ (hval ▸ b.2)
            simp [hne']
          rw [ha_eval]; simp
        · simp only [a_ext, hγJ, ↓reduceDIte, hγ, ↓reduceIte]
    have ha_sum : Summable (fun γ => |a_ext γ|) :=
      summable_of_ne_finset_zero (s := F_nz) fun γ hγ => by simp [ha_val, hγ]
    have hdiff_sum : Summable (fun γ => |u γ - a_ext γ|) :=
      (hu_sum.add ha_sum).of_nonneg_of_le (fun _ => abs_nonneg _) fun γ => abs_sub _ _
    let Φu : c0Sub Γ →L[ℝ] ℝ := l1Dual u hu_sum
    let Φa : c0Sub Γ →L[ℝ] ℝ := l1Dual a_ext ha_sum
    have hL_Φu : L_res Φu = f + T t := by ext x; exact (hu_eval x).symm
    have hL_Φa : L_res Φa = P a := by
      ext x
      change ∑' γ : Γ, a_ext γ * j x γ = (∑ γ ∈ a.support, ((a γ : ℚ) : ℝ) • coordDual j γ.1) x
      rw [tsum_eq_sum (s := F_nz) (fun γ hγ => by simp [ha_val, hγ])]
      simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
      have hsupp : a.support ⊆ F_nz.attach.image (fun γ => (⟨γ.1, hF_sub_J γ.1 γ.2⟩ : J)) := by
        intro γ hγ
        rw [Finsupp.mem_support_iff] at hγ
        by_contra hnot
        have hnotF : γ.1 ∉ F_nz := fun hmem =>
          hnot (Finset.mem_image.mpr ⟨⟨γ.1, hmem⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩)
        have hzero := ha_val γ.1
        simp only [a_ext, γ.2, ↓reduceDIte, hnotF, ↓reduceIte] at hzero
        exact hγ (by exact_mod_cast hzero)
      rw [Finset.sum_subset hsupp (fun γ _ hnot => by
        rw [Finsupp.notMem_support_iff.mp hnot]; simp)]
      have hsum_img : ∑ γ ∈ F_nz.attach.image (fun γ => (⟨γ.1, hF_sub_J γ.1 γ.2⟩ : J)),
          ((a γ : ℚ) : ℝ) * (coordDual j γ.1 x) =
          ∑ γ ∈ F_nz.attach, ((a ⟨γ.1, hF_sub_J γ.1 γ.2⟩ : ℚ) : ℝ) * (coordDual j γ.1 x) := by
        refine Finset.sum_image ?_
        intro b₁ _ b₂ _ heq
        exact Subtype.ext (congrArg (Subtype.val : J → Γ) heq)
      rw [hsum_img, ← Finset.sum_attach F_nz (fun γ => a_ext γ * j x γ)]
      refine Finset.sum_congr rfl fun γ _ => ?_
      have hγJ : γ.1 ∈ J := hF_sub_J γ.1 γ.2
      simp only [a_ext, hγJ, ↓reduceDIte]
      rfl
    have hΦu_norm : ‖Φu‖ = ∑' γ : Γ, |u γ| := by
      obtain ⟨_, hts, _⟩ := c0Sub_dual_l1 Φu
      rw [← hts]; congr 1; ext γ
      have h1 : Φu (c0Single γ) = u γ := by
        change ∑' i : Γ, u i * (if i = γ then (1 : ℝ) else 0) = u γ
        rw [tsum_eq_single γ (fun i hi => by simp [hi])]; simp
      rw [h1]
    have hΦa_norm : ‖Φa‖ = ∑' γ : Γ, |a_ext γ| := by
      obtain ⟨_, hts, _⟩ := c0Sub_dual_l1 Φa
      rw [← hts]; congr 1; ext γ
      have h1 : Φa (c0Single γ) = a_ext γ := by
        change ∑' i : Γ, a_ext i * (if i = γ then (1 : ℝ) else 0) = a_ext γ
        rw [tsum_eq_single γ (fun i hi => by simp [hi])]; simp
      rw [h1]
    have hΦd_norm : ‖Φu - Φa‖ = ∑' γ : Γ, |u γ - a_ext γ| := by
      obtain ⟨_, hts, _⟩ := c0Sub_dual_l1 (Φu - Φa)
      rw [← hts]; congr 1; ext γ
      have h1 : (Φu - Φa) (c0Single γ) = u γ - a_ext γ := by
        rw [sub_apply]
        have hu1 : Φu (c0Single γ) = u γ := by
          change ∑' i : Γ, u i * (if i = γ then (1 : ℝ) else 0) = u γ
          rw [tsum_eq_single γ (fun i hi => by simp [hi])]; simp
        have ha1 : Φa (c0Single γ) = a_ext γ := by
          change ∑' i : Γ, a_ext i * (if i = γ then (1 : ℝ) else 0) = a_ext γ
          rw [tsum_eq_single γ (fun i hi => by simp [hi])]; simp
        rw [hu1, ha1]
      rw [h1]
    have hadd_norm : ‖Φu‖ = ‖Φa‖ + ‖Φu - Φa‖ := by
      rw [hΦu_norm, hΦa_norm, hΦd_norm, ← ha_sum.tsum_add hdiff_sum]
      congr 1; ext γ
      rw [ha_val γ]
      by_cases hγ : γ ∈ F_nz
      · simp only [hγ, ↓reduceIte]; exact hq_add γ
      · simp [hγ]
    have hL_eq_norm : ‖L_res Φu‖ = ‖Φu‖ := by rw [hL_Φu, hΦu_norm, hu_norm]
    have hdiff_le : ‖Φu - Φa‖ ≤ ε := by
      rw [hΦd_norm]
      have h1 : Summable (fun γ : Γ => if γ ∈ F then |u γ - a_ext γ| else 0) :=
        summable_of_ne_finset_zero (s := F) fun γ hγ => by simp [hγ]
      have h2 : Summable (fun γ : Γ => if γ ∈ F then (0 : ℝ) else |u γ|) :=
        hu_sum.of_nonneg_of_le (fun _ => by split_ifs <;> positivity) (fun _ => by split_ifs <;> simp)
      have hsplit : ∑' γ : Γ, |u γ - a_ext γ| =
          (∑' γ : Γ, if γ ∈ F then |u γ - a_ext γ| else 0) +
          (∑' γ : Γ, if γ ∈ F then (0 : ℝ) else |u γ|) := by
        rw [← h1.tsum_add h2]; congr 1; ext γ
        by_cases hγ : γ ∈ F
        · simp [hγ]
        · have hnotFnz : γ ∉ F_nz := fun hm => hγ (Finset.mem_filter.mp hm).1
          simp [hγ, ha_val γ, hnotFnz]
      rw [hsplit]
      have hhead : (∑' γ : Γ, if γ ∈ F then |u γ - a_ext γ| else 0) ≤ ε / 2 := by
        rw [tsum_eq_sum (s := F) (fun γ hγ => by simp [hγ])]
        calc ∑ γ ∈ F, (if γ ∈ F then |u γ - a_ext γ| else 0)
            = ∑ γ ∈ F, |u γ - a_ext γ| := Finset.sum_congr rfl fun γ hγ => by simp [hγ]
          _ ≤ ∑ _γ ∈ F, δr := Finset.sum_le_sum fun γ hγ => by
              rw [ha_val γ]
              by_cases hu0 : u γ = 0
              · have hnot : γ ∉ F_nz := by simp [F_nz, hu0]
                simp [hnot, hu0, hδr.le]
              · have hmem : γ ∈ F_nz := Finset.mem_filter.mpr ⟨hγ, hu0⟩
                simp only [hmem, ↓reduceIte]; exact hq_err γ
          _ = (F.card : ℝ) * δr := by simp only [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((F.card : ℝ) + 1) * δr := by nlinarith
          _ = ε / 2 := by dsimp only [δr]; rw [← div_div, mul_div_cancel₀ _ hF1_pos.ne']
      have htail_val : (∑' γ : Γ, if γ ∈ F then (0 : ℝ) else |u γ|) =
          (∑' γ : Γ, |u γ|) - ∑ γ ∈ F, |u γ| := by
        have s1 : Summable (fun γ : Γ => if γ ∈ F then |u γ| else 0) :=
          summable_of_ne_finset_zero (s := F) fun γ hγ => by simp [hγ]
        have sadd : (∑' γ : Γ, if γ ∈ F then |u γ| else 0) +
            (∑' γ : Γ, if γ ∈ F then (0 : ℝ) else |u γ|) = ∑' γ : Γ, |u γ| := by
          rw [← s1.tsum_add h2]; congr 1; ext γ; split_ifs <;> ring
        have sfin : (∑' γ : Γ, if γ ∈ F then |u γ| else 0) = ∑ γ ∈ F, |u γ| := by
          rw [tsum_eq_sum (s := F) (fun γ hγ => by simp [hγ])]
          exact Finset.sum_congr rfl fun γ hγ => by simp [hγ]
        linarith
      linarith
    obtain ⟨_, hpart_diff, hpart_add⟩ := restrict_parts L_res hL_contr Φu Φa hL_eq_norm hadd_norm
    rw [hL_Φu, hL_Φa] at hpart_diff hpart_add
    exact ⟨a, hpart_add, by rw [hpart_diff]; exact hdiff_le⟩
  -- Step 4: Pick a single positive-measure cell `S_a` and a density point `t ∈ S_a`
  let S_cell : (J →₀ ℚ) → Set (EuclideanSpace ℝ (Fin d)) := fun a =>
    {t | t ∈ K ∧ ‖f + T t‖ = ‖P a‖ + ‖f + T t - P a‖ ∧ ‖f + T t - P a‖ ≤ ε}
  have hK_sub : K ⊆ ⋃ a : J →₀ ℚ, S_cell a := by
    intro t ht
    obtain ⟨a, ha1, ha2⟩ := hcover t ht
    exact Set.mem_iUnion.mpr ⟨a, ht, ha1, ha2⟩
  have hex_a : ∃ a : J →₀ ℚ,
      (μH[(Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ)] :
        Measure (EuclideanSpace ℝ (Fin d))) (S_cell a) ≠ 0 := by
    by_contra! h0
    exact hK_meas (measure_mono_null hK_sub (measure_iUnion_null h0))
  obtain ⟨a_pick, hS_meas⟩ := hex_a
  obtain ⟨t, htS, δ₀, hδ₀, hdens⟩ := exists_density_convex_cover hd (S_cell a_pick) hS_meas
  have htK : t ∈ K := htS.1
  have ht_add : ‖f + T t‖ = ‖P a_pick‖ + ‖f + T t - P a_pick‖ := htS.2.1
  have ht_rem : ‖f + T t - P a_pick‖ ≤ ε := htS.2.2
  -- Step 5: Define `R = radial (f + T t) (P a_pick) lam`, `m = m_of t`, and radius `a₀`
  let R : X →L[ℝ] ℝ := radial (f + T t) (P a_pick) lam
  let m : EuclideanSpace ℝ (Fin d) := m_of t
  let a₀ : ℝ := min (min (1 / 16) (r / 16)) (min (lam * δ₀ / 4) (r / 4))
  have ha₀_pos : 0 < a₀ :=
    lt_min (lt_min (by norm_num) (by positivity)) (lt_min (by positivity) (by positivity))
  have ha₀_lt : a₀ < min (1 / 8) (r / 8) := by
    refine lt_min ?_ ?_
    · exact ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (by norm_num)
    · exact ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (by linarith)
  -- Verify closeness bounds `< τ`
  have hη_bound : η ≤ τ / (4 * Cη) := min_le_right _ _
  have ht_le : ‖t‖ ≤ 2 * η / (A - 1) := hK_t t htK
  have hm_le : ‖m‖ ≤ A * (2 * η / (A - 1)) + η := hK_m t htK
  have hRf : ‖R - f‖ < τ := by
    have hR_sub : ‖R - (f + T t)‖ ≤ (lam - 1) * ε := by
      have heq : R - (f + T t) = (lam - 1) • (f + T t - P a_pick) := by
        dsimp only [R, radial]; module
      rw [heq, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hlam1)]
      exact mul_le_mul_of_nonneg_left ht_rem (sub_nonneg.mpr hlam1)
    have htri : ‖R - f‖ ≤ ‖R - (f + T t)‖ + ‖T t‖ := by
      have : R - f = (R - (f + T t)) + T t := by abel
      conv_lhs => rw [this]
      exact norm_add_le _ _
    have hTt : ‖T t‖ ≤ ‖T‖ * (2 * η / (A - 1)) :=
      (T.le_opNorm t).trans (mul_le_mul_of_nonneg_left ht_le (norm_nonneg T))
    have h1 : ‖T‖ * (2 * η / (A - 1)) ≤ Cη * η := by
      have : ‖T‖ * (2 * η / (A - 1)) = ((2 / (A - 1)) * ‖T‖) * η := by ring
      rw [this]
      refine mul_le_mul_of_nonneg_right ?_ hη.le
      dsimp only [Cη]
      have : 0 ≤ (2 / (A - 1)) * (A + 1) := by positivity
      linarith
    have h2 : Cη * η ≤ τ / 4 := by
      calc Cη * η ≤ Cη * (τ / (4 * Cη)) := mul_le_mul_of_nonneg_left hη_bound hCη.le
        _ = τ / 4 := by field_simp [hCη.ne']
    have h3 : (lam - 1) * ε < τ / 2 := by
      have hlt : lam - 1 < 2 * (lam + 1) := by linarith
      have hmul := mul_lt_mul_of_pos_right hlt hε
      have hcancel : 2 * (lam + 1) * ε = τ / 2 := by
        dsimp only [ε]; field_simp [show lam + 1 ≠ 0 by positivity]; ring
      linarith
    linarith
  have hR_norm : |‖R‖ - 1| < τ := by
    rw [← hf1]
    exact (abs_norm_sub_norm_le R f).trans_lt hRf
  have hm_lt : ‖m‖ < τ := by
    have h1 : A * (2 * η / (A - 1)) + η ≤ Cη * η := by
      have : A * (2 * η / (A - 1)) + η = ((2 / (A - 1)) * A + 1) * η := by ring
      rw [this]
      refine mul_le_mul_of_nonneg_right ?_ hη.le
      dsimp only [Cη]
      have : 0 ≤ (2 / (A - 1)) * (‖T‖ + 1) := by positivity
      linarith
    have h2 : Cη * η ≤ τ / 4 := by
      calc Cη * η ≤ Cη * (τ / (4 * Cη)) := mul_le_mul_of_nonneg_left hη_bound hCη.le
        _ = τ / 4 := by field_simp [hCη.ne']
    linarith
  -- Step 6: Outer bound `(3)` for `‖h‖ ≤ r / 2` via `LocalGaussian.preserve`
  have houter : ∀ h : EuclideanSpace ℝ (Fin d), ‖h‖ ≤ r / 2 →
      ‖R + T h‖ ≤ ‖R‖ + ⟪m, h⟫ + A * ‖h‖ ^ 2 / 2 := by
    intro h hh
    have hth_r : ‖t + h‖ ≤ r := by
      have ht8 : ‖t‖ < r / 8 := ht_le.trans_lt hη_small
      calc ‖t + h‖ ≤ ‖t‖ + ‖h‖ := norm_add_le _ _
        _ ≤ r := by linarith
    have hpres := preserve (f + T t) (P a_pick) (T h) lam hlam1 ht_add
    have hq := (hK_quad t htK (t + h) hth_r).2
    have hadd_T : f + T t + T h = f + T (t + h) := by rw [map_add, add_assoc]
    rw [hadd_T] at hpres
    rw [add_sub_cancel_left] at hq
    dsimp only [R, m]
    linarith
  -- Step 7: Inner bound `(4)` for `‖h‖ ≤ 2 * a₀` via `LocalGaussian.sample` + convex hull
  have hinner : ∀ h : EuclideanSpace ℝ (Fin d), ‖h‖ ≤ 2 * a₀ →
      ‖R + T h‖ ≤ ‖R‖ + ⟪m, h⟫ + l_curv * ‖h‖ ^ 2 / 4 := by
    intro h hh
    by_cases hh0 : h = 0
    · simp [hh0]
    have hh_pos : 0 < ‖h‖ := norm_pos_iff.mpr hh0
    let u : EuclideanSpace ℝ (Fin d) := lam⁻¹ • h
    have hu_norm : ‖u‖ = ‖h‖ / lam := by
      dsimp only [u]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hlam_pos.le), div_eq_inv_mul]
    have hu_pos : 0 < ‖u‖ := by rw [hu_norm]; exact div_pos hh_pos hlam_pos
    have hu_le : ‖u‖ ≤ δ₀ := by
      have ha₀_d : a₀ ≤ lam * δ₀ / 4 := (min_le_right _ _).trans (min_le_left _ _)
      rw [hu_norm, div_le_iff₀ hlam_pos]
      linarith
    obtain ⟨w, pts, hw_nn, hw_sum, hpts_prop, hpts_avg⟩ := hdens u hu_pos hu_le
    -- Write `R + T h = ∑ p, w p • (R + lam • T (pts p))`
    have hdecomp : R + T h = ∑ p : Fin d × Bool, w p • (R + lam • T (pts p)) := by
      have hh_eq : h = ∑ p : Fin d × Bool, (w p * lam) • pts p := by
        have h1 : lam • u = h := by dsimp only [u]; rw [smul_inv_smul₀ hlam_pos.ne']
        rw [← h1, ← hpts_avg, Finset.smul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [smul_smul, mul_comm]
      have hTh : T h = ∑ p : Fin d × Bool, w p • (lam • T (pts p)) := by
        rw [hh_eq, map_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [map_smul, mul_smul]
      rw [hTh]
      calc R + ∑ p : Fin d × Bool, w p • (lam • T (pts p))
          = (∑ p : Fin d × Bool, w p • R) + ∑ p : Fin d × Bool, w p • (lam • T (pts p)) := by
              rw [← Finset.sum_smul, hw_sum, one_smul]
        _ = ∑ p : Fin d × Bool, w p • (R + lam • T (pts p)) := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun p _ => (smul_add _ _ _).symm
    -- Bound each sampled term via `LocalGaussian.sample`
    have hterm : ∀ p : Fin d × Bool,
        ‖R + lam • T (pts p)‖ ≤ ‖R‖ + lam * ⟪m, pts p⟫ + (4 * A / lam) * ‖h‖ ^ 2 / 2 := by
      intro p
      obtain ⟨hpS, hp_norm⟩ := hpts_prop p
      have htp_r : ‖t + pts p‖ ≤ r := by
        have ht8 : ‖t‖ < r / 8 := ht_le.trans_lt hη_small
        have ha₀_r : a₀ ≤ r / 16 := (min_le_left _ _).trans (min_le_right _ _)
        have h2u : 2 * ‖u‖ ≤ 2 * ‖h‖ := by
          rw [hu_norm]; exact mul_le_mul_of_nonneg_left (div_le_self hh_pos.le hlam1) (by norm_num)
        calc ‖t + pts p‖ ≤ ‖t‖ + ‖pts p‖ := norm_add_le _ _
          _ ≤ r := by linarith
      have hts_add : ‖f + T t + T (pts p)‖ = ‖P a_pick‖ + ‖f + T t + T (pts p) - P a_pick‖ := by
        have h1 : f + T t + T (pts p) = f + T (t + pts p) := by rw [map_add, add_assoc]
        rw [h1]; exact hpS.2.1
      have hsamp := sample (f + T t) (P a_pick) (T (pts p)) lam hlam1 ht_add hts_add
      have hq := (hK_quad t htK (t + pts p) htp_r).2
      have hadd_T : f + T t + T (pts p) = f + T (t + pts p) := by rw [map_add, add_assoc]
      rw [hadd_T] at hsamp
      rw [add_sub_cancel_left] at hq
      have hsq_p : ‖pts p‖ ^ 2 ≤ (2 * ‖h‖ / lam) ^ 2 := by
        rw [hu_norm] at hp_norm
        have hp' : ‖pts p‖ ≤ 2 * ‖h‖ / lam := by
          have : 2 * (‖h‖ / lam) = 2 * ‖h‖ / lam := by ring
          linarith
        exact pow_le_pow_left₀ (norm_nonneg _) hp' 2
      have hlam_sq : lam * (A * ‖pts p‖ ^ 2 / 2) ≤ (4 * A / lam) * ‖h‖ ^ 2 / 2 := by
        have h1 := mul_le_mul_of_nonneg_left hsq_p (show 0 ≤ lam * A / 2 by positivity)
        have h2 : lam * A / 2 * (2 * ‖h‖ / lam) ^ 2 = (4 * A / lam) * ‖h‖ ^ 2 / 2 := by
          field_simp [hlam_pos.ne']; ring
        linarith
      have hmul_q := mul_le_mul_of_nonneg_left hq hlam_pos.le
      dsimp only [R, m]
      linarith
    -- Average by triangle inequality
    have hnorm_sum : ‖R + T h‖ ≤
        ∑ p : Fin d × Bool, w p * (‖R‖ + lam * ⟪m, pts p⟫ + (4 * A / lam) * ‖h‖ ^ 2 / 2) := by
      rw [hdecomp]
      calc ‖∑ p : Fin d × Bool, w p • (R + lam • T (pts p))‖
          ≤ ∑ p : Fin d × Bool, ‖w p • (R + lam • T (pts p))‖ := norm_sum_le _ _
        _ = ∑ p : Fin d × Bool, w p * ‖R + lam • T (pts p)‖ := Finset.sum_congr rfl fun p _ => by
              rw [norm_smul, Real.norm_of_nonneg (hw_nn p)]
        _ ≤ ∑ p : Fin d × Bool, w p * (‖R‖ + lam * ⟪m, pts p⟫ + (4 * A / lam) * ‖h‖ ^ 2 / 2) :=
              Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hterm p) (hw_nn p)
    have hsum_eval : ∑ p : Fin d × Bool, w p * (‖R‖ + lam * ⟪m, pts p⟫ + (4 * A / lam) * ‖h‖ ^ 2 / 2) =
        ‖R‖ + ⟪m, h⟫ + (4 * A / lam) * ‖h‖ ^ 2 / 2 := by
      have hlin : ∑ p : Fin d × Bool, w p * (lam * ⟪m, pts p⟫) = ⟪m, h⟫ := by
        have h1 : lam • u = h := by dsimp only [u]; rw [smul_inv_smul₀ hlam_pos.ne']
        rw [← h1, ← hpts_avg, real_inner_smul_right, inner_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [real_inner_smul_right]; ring
      calc ∑ p : Fin d × Bool, w p * (‖R‖ + lam * ⟪m, pts p⟫ + (4 * A / lam) * ‖h‖ ^ 2 / 2)
          = (∑ p, w p) * (‖R‖ + (4 * A / lam) * ‖h‖ ^ 2 / 2) +
              ∑ p, w p * (lam * ⟪m, pts p⟫) := by
              rw [Finset.sum_mul, ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun p _ => by ring
        _ = ‖R‖ + ⟪m, h⟫ + (4 * A / lam) * ‖h‖ ^ 2 / 2 := by
              rw [hw_sum, one_mul, hlin]; ring
    have hcurv_le : (4 * A / lam) * ‖h‖ ^ 2 / 2 ≤ l_curv * ‖h‖ ^ 2 / 4 := by
      have h1 := mul_le_mul_of_nonneg_right hlam_curv (show 0 ≤ ‖h‖ ^ 2 / 2 by positivity)
      have h2 : l_curv / 4 * (‖h‖ ^ 2 / 2) ≤ l_curv * ‖h‖ ^ 2 / 4 := by
        nlinarith [hl, sq_nonneg ‖h‖]
      linarith
    linarith
  exact ⟨R, m, a₀, ha₀_pos, ha₀_lt, hRf, hR_norm, hm_lt, houter, hinner⟩

end FiniteRankC0Subspaces.HighDimContact
