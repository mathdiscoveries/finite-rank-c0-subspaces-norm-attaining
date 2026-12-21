/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FiniteRankC0Subspaces.SecondOrder
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# A perturbed maximum at which a seminorm has a second-order expansion

Let `E` be a finite-dimensional real inner product space, `N u = ‖Λ u‖`, and let `K ⊆ E` be
nonempty, compact and convex. For `0 ≤ β` and `2β < α` consider
`Φ_q(z, y) = N z - (α/2)‖z - y‖² + β‖y‖² - ⟪q, z⟫` on `E × K`.
For arbitrarily small `q` the maximum of `Φ_q` is attained at a pair `(z, y)` where `N` has a
second-order expansion at `z` (`exists_contact`).

The exceptional `q` lie in the image of a null set under a Lipschitz map of `E` into itself,
so they form a null set.

`exists_contact_avoid` also keeps the contact `z` out of a prescribed null set `C`. Every
maximiser gives a contact pair `(z, ν)`, `ν = q + α (z - y)`: `ν` is in the dual ball, norms
`z`, and `N (z + a) ≤ N z + ⟪ν, a⟫ + c ‖a‖²` for all `a`, with `c = α / 2` (`IsContact`).
On contact pairs the functional is Lipschitz in the point: `‖ν₂ - ν₁‖ ≤ 4 c ‖z₂ - z₁‖`.
Hand check: put `d = ν₂ - ν₁`, `e = z₂ - z₁` and test the subgradient inequality of `ν₂` at
`z₁ + e + w` against the upper bound at `z₁`, which gives `⟪d, w⟫ ≤ c ‖e + w‖²` for all `w`.
With `w = ‖e‖ d / ‖d‖` this reads `‖e‖ ‖d‖ ≤ c (2 ‖e‖)²`, so `‖d‖ ≤ 4 c ‖e‖`. (The scoping
note's test vector `w = 2 ‖e‖ d / ‖d‖` gives `2 ‖e‖ ‖d‖ ≤ 9 c ‖e‖²`, the constant `4.5 c`;
any constant serves.) The Lean proof is `SecondOrder.subgradient_lipschitz`, reused here as
`norm_sub_le_of_isContact`: it takes `w = d / (4 c)` and `‖e + w‖² ≤ 2 ‖e‖² + 2 ‖w‖²`, so
`‖d‖² / (4 c) ≤ 2 c ‖e‖² + ‖d‖² / (8 c)`, again `‖d‖ ≤ 4 c ‖e‖ = 2 α ‖e‖`.
So `z ↦ z + ν` (`contactShift`) is `(1 + 2 α)`-Lipschitz on contacts, the image of the
contacts in `C` is null, and so is its image under the Lipschitz map `H` above. Taking `q`
outside that image as well, the identity `H (z + ν) = q` forces `z ∉ C`.

-/

@[expose] public section

open Set MeasureTheory Module
open scoped RealInnerProductSpace NNReal

namespace FiniteRankC0Subspaces.GoodPoint

open SecondOrder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The perturbed objective. -/
noncomputable def obj (Λ : E →L[ℝ] F) (α β : ℝ) (q z y : E) : ℝ :=
  ‖Λ z‖ - α / 2 * ‖z - y‖ ^ 2 + β * ‖y‖ ^ 2 - ⟪q, z⟫

/-- The perturbed objective has a maximum over `E × K`. -/
theorem exists_max [FiniteDimensional ℝ E] (Λ : E →L[ℝ] F) {K : Set E} (hK : IsCompact K)
    (hne : K.Nonempty) {α β : ℝ} (hα : 0 < α) (q : E) :
    ∃ z : E, ∃ y ∈ K, ∀ z' : E, ∀ y' ∈ K, obj Λ α β q z' y' ≤ obj Λ α β q z y := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  set m : ℝ := 2 * (‖Λ‖ + ‖q‖) / α with hm
  have hm0 : 0 ≤ m := by positivity
  have hcont : Continuous fun w : E × E => obj Λ α β q w.1 w.2 := by
    unfold obj; fun_prop
  obtain ⟨y0, hy0⟩ := hne
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR y0 hy0)
  obtain ⟨⟨z, y⟩, hzy, hmax⟩ :=
    ((isCompact_closedBall (0 : E) (R + m)).prod hK).exists_isMaxOn
      ⟨(0, y0), by simp [add_nonneg hR0 hm0], hy0⟩ hcont.continuousOn
  have hmax' : ∀ z' y' : E, ‖z'‖ ≤ R + m → y' ∈ K → obj Λ α β q z' y' ≤ obj Λ α β q z y :=
    fun z' y' h1 h2 => isMaxOn_iff.1 hmax (z', y') ⟨by simpa using h1, h2⟩
  refine ⟨z, y, hzy.2, fun z' y' hy' => ?_⟩
  rcases le_total ‖z'‖ (R + m) with h | h
  · exact hmax' z' y' h hy'
  · refine le_trans ?_ (hmax' y' y' ((hR y' hy').trans (by linarith)) hy')
    have h1 : m ≤ ‖z' - y'‖ := by
      have := norm_sub_norm_le z' y'
      linarith [hR y' hy']
    have h2 : ‖Λ z'‖ ≤ ‖Λ y'‖ + ‖Λ‖ * ‖z' - y'‖ := by
      have e1 : Λ z' = Λ y' + Λ (z' - y') := by rw [map_sub]; abel
      rw [e1]
      exact (norm_add_le _ _).trans (by linarith [Λ.le_opNorm (z' - y')])
    have h3 : ⟪q, y'⟫ - ⟪q, z'⟫ ≤ ‖q‖ * ‖z' - y'‖ := by
      rw [← inner_sub_right, norm_sub_rev]; exact real_inner_le_norm _ _
    have h4 : (‖Λ‖ + ‖q‖) * ‖z' - y'‖ ≤ α / 2 * ‖z' - y'‖ ^ 2 := by
      have e1 : ‖Λ‖ + ‖q‖ = α / 2 * m := by rw [hm]; field_simp
      rw [e1, sq, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)) (by positivity)
    unfold obj
    rw [sub_self, norm_zero]
    nlinarith

/-- The comparison inequality at a maximum, written with `ν = q + α (z - y)`. -/
theorem comparison {Λ : E →L[ℝ] F} {K : Set E} {α β : ℝ} {q z y : E}
    (hmax : ∀ z' : E, ∀ y' ∈ K, obj Λ α β q z' y' ≤ obj Λ α β q z y)
    (a b : E) (hb : y + b ∈ K) :
    ‖Λ (z + a)‖ ≤ ‖Λ z‖ + ⟪q + α • (z - y), a⟫ - β * ‖b‖ ^ 2
      - ⟪α • (z - y) + (2 * β) • y, b⟫ + α / 2 * ‖a - b‖ ^ 2 := by
  have h := hmax (z + a) (y + b) hb
  unfold obj at h
  have e1 : z + a - (y + b) = (z - y) + (a - b) := by abel
  rw [e1, norm_add_sq_real (z - y) (a - b), norm_add_sq_real y b, inner_add_right q z a,
    inner_sub_right (z - y) a b] at h
  rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_left]
  linarith

/-- At a maximum, `y` is the projection of `(α / (α - 2β)) z` onto `K`. -/
theorem eq_proj {Λ : E →L[ℝ] F} {K : Set E} {α β : ℝ} (hαβ : 2 * β < α) {q z y : E}
    (hy : y ∈ K) (hmax : ∀ z' : E, ∀ y' ∈ K, obj Λ α β q z' y' ≤ obj Λ α β q z y)
    {pK : E → E} (hpK : ∀ x, pK x ∈ K)
    (hvar : ∀ x, ∀ c ∈ K, ⟪x - pK x, c - pK x⟫ ≤ 0) :
    y = pK ((α / (α - 2 * β)) • z) := by
  have hd : 0 < α - 2 * β := by linarith
  set x := (α / (α - 2 * β)) • z with hx
  have hid : ∀ c : E, (α - 2 * β) * ‖x - c‖ ^ 2 =
      α * ‖z - c‖ ^ 2 - 2 * β * ‖c‖ ^ 2 + ((α - 2 * β) * ‖x‖ ^ 2 - α * ‖z‖ ^ 2) := by
    intro c
    have e1 : (α - 2 * β) * ⟪x, c⟫ = α * ⟪z, c⟫ := by
      rw [hx, real_inner_smul_left, ← mul_assoc, mul_div_cancel₀ _ hd.ne']
    rw [norm_sub_sq_real, norm_sub_sq_real]
    linear_combination (-2) * e1
  have h1 := hmax z (pK x) (hpK x)
  unfold obj at h1
  have h2 : (α - 2 * β) * ‖x - y‖ ^ 2 ≤ (α - 2 * β) * ‖x - pK x‖ ^ 2 := by
    rw [hid, hid]; linarith
  have h3 := le_of_mul_le_mul_left h2 hd
  have h4 := hvar x y hy
  have h5 : ‖x - y‖ ^ 2 = ‖x - pK x‖ ^ 2 - 2 * ⟪x - pK x, y - pK x⟫ + ‖y - pK x‖ ^ 2 := by
    rw [← norm_sub_sq_real, sub_sub_sub_cancel_right]
  have h6 : ‖y - pK x‖ ^ 2 ≤ 0 := by linarith
  have h7 : ‖y - pK x‖ = 0 := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h6 (sq_nonneg _))
  exact sub_eq_zero.1 (norm_eq_zero.1 h7)

/-- A Lipschitz self-map of a finite-dimensional space sends null sets to null sets. -/
theorem image_null [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : E → E}
    {C : ℝ≥0} (hH : LipschitzWith C H) {s : Set E} (hs : μH[(finrank ℝ E : ℝ)] s = 0) :
    μH[(finrank ℝ E : ℝ)] (H '' s) = 0 := by
  refine le_antisymm ((hH.hausdorffMeasure_image_le (Nat.cast_nonneg _) s).trans ?_) zero_le
  rw [hs, mul_zero]

/-- A contact pair: `ν` is in the dual ball, norms `z`, and gives the quadratic upper bound
with constant `α / 2` that every maximiser of `obj` has. -/
def IsContact (Λ : E →L[ℝ] F) (α : ℝ) (z ν : E) : Prop :=
  ν ∈ dualBall Λ ∧ ⟪ν, z⟫ = ‖Λ z‖ ∧ ∀ a, ‖Λ (z + a)‖ ≤ ‖Λ z‖ + ⟪ν, a⟫ + α / 2 * ‖a‖ ^ 2

/-- On contact pairs the functional is `2α`-Lipschitz in the point. -/
theorem norm_sub_le_of_isContact {Λ : E →L[ℝ] F} {α : ℝ} (hα : 0 < α) {z₁ z₂ ν₁ ν₂ : E}
    (h₁ : IsContact Λ α z₁ ν₁) (h₂ : IsContact Λ α z₂ ν₂) :
    ‖ν₂ - ν₁‖ ≤ 2 * α * ‖z₂ - z₁‖ := by
  have hz : ⟪ν₂, z₁ + (z₂ - z₁)⟫ = ‖Λ (z₁ + (z₂ - z₁))‖ := by
    rw [add_sub_cancel]; exact h₂.2.1
  have h := subgradient_lipschitz (by positivity : (0 : ℝ) < α / 2) h₁.2.2 h₁.1 h₁.2.1 h₂.1 hz
  linarith

open Classical in
/-- The map `z ↦ z + ν` on contact points (`z` itself elsewhere). -/
noncomputable def contactShift (Λ : E →L[ℝ] F) (α : ℝ) (z : E) : E :=
  if h : ∃ ν, IsContact Λ α z ν then z + h.choose else z

theorem contactShift_eq {Λ : E →L[ℝ] F} {α : ℝ} (hα : 0 < α) {z ν : E}
    (h : IsContact Λ α z ν) : contactShift Λ α z = z + ν := by
  have h' : ∃ ν, IsContact Λ α z ν := ⟨ν, h⟩
  rw [contactShift, dite_eq_left h']
  have e := norm_sub_le_of_isContact hα h'.choose_spec h
  rw [sub_self, norm_zero, mul_zero] at e
  rw [sub_eq_zero.1 (norm_le_zero_iff.1 e)]

theorem lipschitzOnWith_contactShift {Λ : E →L[ℝ] F} {α : ℝ} (hα : 0 < α) :
    LipschitzOnWith (Real.toNNReal (1 + 2 * α)) (contactShift Λ α)
      {z | ∃ ν, IsContact Λ α z ν} := by
  refine LipschitzOnWith.of_dist_le' fun z₁ h₁ z₂ h₂ => ?_
  obtain ⟨ν₁, hν₁⟩ := h₁
  obtain ⟨ν₂, hν₂⟩ := h₂
  rw [contactShift_eq hα hν₁, contactShift_eq hα hν₂, dist_eq_norm, dist_eq_norm]
  have e1 : z₁ + ν₁ - (z₂ + ν₂) = (z₁ - z₂) + (ν₁ - ν₂) := by abel
  have e2 := norm_sub_le_of_isContact hα hν₂ hν₁
  rw [e1]
  calc ‖(z₁ - z₂) + (ν₁ - ν₂)‖ ≤ ‖z₁ - z₂‖ + ‖ν₁ - ν₂‖ := norm_add_le _ _
    _ ≤ (1 + 2 * α) * ‖z₁ - z₂‖ := by linarith

/-- The shifted images of the contact points in a null set form a null set. -/
theorem contactShift_image_null [MeasurableSpace E] [BorelSpace E] {Λ : E →L[ℝ] F} {α : ℝ}
    (hα : 0 < α) {C : Set E} (hC : μH[(finrank ℝ E : ℝ)] C = 0) :
    μH[(finrank ℝ E : ℝ)] (contactShift Λ α '' ({z | ∃ ν, IsContact Λ α z ν} ∩ C)) = 0 := by
  refine le_antisymm ((((lipschitzOnWith_contactShift hα).mono
    inter_subset_left).hausdorffMeasure_image_le (Nat.cast_nonneg _)).trans ?_) zero_le
  rw [measure_mono_null inter_subset_right hC, mul_zero]

/-- **Selection of a contact with second-order expansion, away from a null set.** -/
theorem exists_contact_avoid [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (Λ : E →L[ℝ] F) {K : Set E} (hK : IsCompact K) (hconv : Convex ℝ K) (hne : K.Nonempty)
    {α β τ : ℝ} (hβ : 0 ≤ β) (hαβ : 2 * β < α) (hτ : 0 < τ)
    {C : Set E} (hC : μH[(finrank ℝ E : ℝ)] C = 0) :
    ∃ q z y : E, ∃ S : E →L[ℝ] E, z ∉ C ∧ ‖q‖ < τ ∧ y ∈ K ∧
      (∀ z' : E, ∀ y' ∈ K, obj Λ α β q z' y' ≤ obj Λ α β q z y) ∧
      q + α • (z - y) ∈ dualBall Λ ∧ ⟪q + α • (z - y), z⟫ = ‖Λ z‖ ∧
      ∀ δ : ℝ, 0 < δ → ∃ r : ℝ, 0 < r ∧ ∀ a : E, ‖a‖ ≤ r →
        |‖Λ (z + a)‖ - ‖Λ z‖ - ⟪q + α • (z - y), a⟫ - 1 / 2 * ⟪S a, a⟫| ≤ δ * ‖a‖ ^ 2 := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hα : 0 < α := by linarith
  obtain ⟨p, hp, hvar, huniq, hlip⟩ :=
    exists_proj ⟨0, zero_mem_dualBall Λ⟩ (isClosed_dualBall Λ) (convex_dualBall Λ)
  obtain ⟨pK, hpK, hvarK, -, hlipK⟩ := exists_proj hne hK.isClosed hconv
  let H : E → E := fun x => p x - α • ((x - p x) - pK ((α / (α - 2 * β)) • (x - p x)))
  have hid : LipschitzWith 1 (fun x : E => x) := LipschitzWith.id
  have h1 := hid.sub hlip
  have hH : ∃ L : ℝ≥0, LipschitzWith L H :=
    ⟨_, hlip.sub ((lipschitzWith_smul α).comp
      (h1.sub (hlipK.comp ((lipschitzWith_smul (α / (α - 2 * β))).comp h1))))⟩
  obtain ⟨L, hH⟩ := hH
  have hae : ∀ᵐ x ∂(μH[(finrank ℝ E : ℝ)] : Measure E), DifferentiableAt ℝ p x :=
    hlip.ae_differentiableAt
  have hnull := image_null hH (ae_iff.1 hae)
  have hnullC := image_null hH (contactShift_image_null (Λ := Λ) hα hC)
  have hdense : Dense {q : E | q ∉ H '' {x | ¬ DifferentiableAt ℝ p x} ∧
      q ∉ H '' (contactShift Λ α '' ({z | ∃ ν, IsContact Λ α z ν} ∩ C))} :=
    Measure.dense_of_ae (μ := (μH[(finrank ℝ E : ℝ)] : Measure E)) (by
      rw [ae_iff]
      refine measure_mono_null (fun q hq => ?_) (measure_union_null hnull hnullC)
      simp only [mem_ofPred_eq, not_and_or, not_not] at hq
      exact hq)
  obtain ⟨q, ⟨hq, hqC⟩, hqd⟩ := hdense.exists_dist_lt (0 : E) hτ
  obtain ⟨z, y, hy, hmax⟩ := exists_max Λ hK hne (β := β) hα q
  have hy0 : y + 0 ∈ K := by rwa [add_zero]
  have hub : ∀ a, ‖Λ (z + a)‖ ≤ ‖Λ z‖ + ⟪q + α • (z - y), a⟫ + α / 2 * ‖a‖ ^ 2 := by
    intro a
    have := comparison hmax a 0 hy0
    simpa using this
  have hsub : q + α • (z - y) ∈ dualBall Λ ∧ ⟪q + α • (z - y), z⟫ = ‖Λ z‖ := by
    obtain ⟨ν', hν', hz'⟩ := exists_norming Λ z
    have h2 : ν' = q + α • (z - y) := by
      set u := ν' - (q + α • (z - y)) with hu
      have h3 : ∀ a, ⟪u, a⟫ ≤ α / 2 * ‖a‖ ^ 2 := by
        intro a
        have e1 := hub a
        have e2 := hν' (z + a)
        rw [inner_add_right, hz'] at e2
        rw [hu, inner_sub_left]; linarith
      have h4 := h3 ((1 / α) • u)
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul,
        Real.norm_of_nonneg (by positivity), mul_pow] at h4
      have e3 : α / 2 * ((1 / α) ^ 2 * ‖u‖ ^ 2) = 1 / 2 * (1 / α * ‖u‖ ^ 2) := by
        field_simp
      rw [e3] at h4
      have h5 : 1 / α * ‖u‖ ^ 2 ≤ 0 := by linarith
      have h6 : ‖u‖ ^ 2 ≤ 0 := by
        by_contra! hlt
        have : 0 < 1 / α * ‖u‖ ^ 2 := by positivity
        linarith
      have h7 : ‖u‖ = 0 := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h6 (sq_nonneg _))
      exact sub_eq_zero.1 (norm_eq_zero.1 h7)
    rw [← h2]; exact ⟨hν', hz'⟩
  have hHq : H (z + (q + α • (z - y))) = q := by
    have h2 := proj_add_eq huniq hsub.1 hsub.2
    change p _ - α • ((_ - p _) - pK ((α / (α - 2 * β)) • (_ - p _))) = q
    rw [h2, add_sub_cancel_right, ← eq_proj hαβ hy hmax hpK hvarK, add_sub_cancel_right]
  have hdiff : DifferentiableAt ℝ p (z + (q + α • (z - y))) := by
    by_contra hnd
    exact hq ⟨z + (q + α • (z - y)), hnd, hHq⟩
  have hzC : z ∉ C := by
    intro hzC
    have hcon : IsContact Λ α z (q + α • (z - y)) := ⟨hsub.1, hsub.2, hub⟩
    exact hqC ⟨contactShift Λ α z, ⟨z, ⟨⟨_, hcon⟩, hzC⟩, rfl⟩,
      by rw [contactShift_eq hα hcon]; exact hHq⟩
  obtain ⟨S, hS⟩ := second_order hp hvar huniq (by positivity : (0 : ℝ) < α / 2) hub
    hsub.1 hsub.2 hdiff
  exact ⟨q, z, y, S, hzC, by simpa [dist_zero_left] using hqd, hy, hmax, hsub.1, hsub.2, hS⟩


/-- **Selection of a contact with second-order expansion.** -/
theorem exists_contact [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (Λ : E →L[ℝ] F) {K : Set E} (hK : IsCompact K) (hconv : Convex ℝ K) (hne : K.Nonempty)
    {α β τ : ℝ} (hβ : 0 ≤ β) (hαβ : 2 * β < α) (hτ : 0 < τ) :
    ∃ q z y : E, ∃ S : E →L[ℝ] E, ‖q‖ < τ ∧ y ∈ K ∧
      (∀ z' : E, ∀ y' ∈ K, obj Λ α β q z' y' ≤ obj Λ α β q z y) ∧
      q + α • (z - y) ∈ dualBall Λ ∧ ⟪q + α • (z - y), z⟫ = ‖Λ z‖ ∧
      ∀ δ : ℝ, 0 < δ → ∃ r : ℝ, 0 < r ∧ ∀ a : E, ‖a‖ ≤ r →
        |‖Λ (z + a)‖ - ‖Λ z‖ - ⟪q + α • (z - y), a⟫ - 1 / 2 * ⟪S a, a⟫| ≤ δ * ‖a‖ ^ 2 := by
  obtain ⟨q, z, y, S, -, h⟩ := exists_contact_avoid Λ hK hconv hne hβ hαβ hτ (C := ∅) measure_empty
  exact ⟨q, z, y, S, h⟩

end FiniteRankC0Subspaces.GoodPoint
