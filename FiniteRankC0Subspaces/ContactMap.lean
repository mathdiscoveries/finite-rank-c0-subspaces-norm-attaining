/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FiniteRankC0Subspaces.GoodPoint

/-!
# A linear map near the identity with a nondegenerate contact

`E` is a finite-dimensional real inner product space, `N u = ‖Λ u‖`, and `K ⊆ E` is compact,
convex and symmetric with `max_K N = 1`. For every `ε > 0` there is a linear map `G` with
`‖G u - u‖ ≤ ε ‖u‖` such that `G '' K` lies in the unit ball of `N`, touches its boundary at
`± ω` with a quadratic margin, and `N` has a second-order expansion at `ω`
(`exists_contact_map`). `exists_contact_map_avoid` also keeps `ω` out of a prescribed null
cone, through `GoodPoint.exists_contact_avoid`.

-/

@[expose] public section

open Set
open scoped RealInnerProductSpace MeasureTheory

namespace FiniteRankC0Subspaces.ContactMap

open SecondOrder GoodPoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Component of `u` along the kernel of `⟪η, ·⟫`, parallel to `y`. -/
noncomputable def kerPart (η y : E) (θ : ℝ) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E - (θ⁻¹ • innerSL ℝ η).smulRight y

theorem kerPart_apply (η y : E) (θ : ℝ) (u : E) :
    kerPart η y θ u = u - (θ⁻¹ * ⟪η, u⟫) • y := rfl

/-- The map `y ↦ z`, corrected along the kernel of `⟪η, ·⟫` by the functional `⟪ζ, ·⟫`. -/
noncomputable def contactMap (η ζ z y : E) (ρ θ : ℝ) : E →L[ℝ] E :=
  (θ⁻¹ • innerSL ℝ η).smulRight z + kerPart η y θ -
    ((ρ⁻¹ • innerSL ℝ ζ).comp (kerPart η y θ)).smulRight z

theorem contactMap_apply (η ζ z y : E) (ρ θ : ℝ) (u : E) :
    contactMap η ζ z y ρ θ u = (θ⁻¹ * ⟪η, u⟫) • z + (u - (θ⁻¹ * ⟪η, u⟫) • y) -
      (ρ⁻¹ * ⟪ζ, u - (θ⁻¹ * ⟪η, u⟫) • y⟫) • z := rfl

theorem contactMap_sub (η ζ z y : E) (ρ θ : ℝ) (u : E) :
    contactMap η ζ z y ρ θ u - u = (θ⁻¹ * ⟪η, u⟫) • (z - y) -
      (ρ⁻¹ * ⟪ζ, u - (θ⁻¹ * ⟪η, u⟫) • y⟫) • z := by
  rw [contactMap_apply]; module

theorem contactMap_contact {η ζ z y : E} {ρ θ : ℝ} (hθ : θ ≠ 0) (hy : ⟪η, y⟫ = θ) :
    contactMap η ζ z y ρ θ y = z := by
  rw [contactMap_apply, hy, inv_mul_cancel₀ hθ, one_smul, one_smul, sub_self, inner_zero_right,
    mul_zero, zero_smul, add_zero, sub_zero]

theorem inner_contactMap {ν η ζ z y : E} {ρ θ : ℝ} (hρ : ρ ≠ 0) (hθ : θ ≠ 0)
    (hν : ν = η + ζ) (hz : ⟪ν, z⟫ = ρ) (hy : ⟪η, y⟫ = θ) (u : E) :
    ⟪ν, contactMap η ζ z y ρ θ u⟫ = ρ * (θ⁻¹ * ⟪η, u⟫) := by
  rw [contactMap_apply]
  set w := u - (θ⁻¹ * ⟪η, u⟫) • y with hw
  have h1 : ⟪η, w⟫ = 0 := by
    rw [hw, inner_sub_right, real_inner_smul_right, hy]
    field_simp
    ring
  have h2 : ⟪ν, w⟫ = ⟪ζ, w⟫ := by rw [hν, inner_add_left, h1, zero_add]
  rw [inner_sub_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, hz, h2]
  field_simp
  ring

/-- Quadratic margin of the contact map at a comparison point `y + b`. -/
theorem curvature {Λ : E →L[ℝ] F} {ν η ζ z y b : E} {α β ρ θ c : ℝ}
    (hα : 0 < α) (hρ : 0 < ρ) (hθ : 0 < θ) (hν : ν = η + ζ)
    (hz : ⟪ν, z⟫ = ρ) (hy : ⟪η, y⟫ = θ) (hmem : ν ∈ dualBall Λ) (hβ : 0 ≤ β)
    (hcmp : ∀ a, ‖Λ (z + a)‖ ≤ ρ + ⟪ν, a⟫ - β * ‖b‖ ^ 2 - ⟪η, b⟫ + α / 2 * ‖a - b‖ ^ 2)
    (hpos : 0 ≤ ⟪η, y + b⟫)
    (h1 : 3 / 4 * (α * ‖z - y‖) ^ 2 ≤ α * (ρ - θ))
    (h2 : ‖(ρ⁻¹ * ⟪ζ, b - (θ⁻¹ * ⟪η, b⟫) • y⟫) • z‖ ≤ c * ‖b‖) (h3 : 3 * α * c ^ 2 ≤ β) :
    ‖Λ (contactMap η ζ z y ρ θ (y + b))‖ ≤ ρ - β / 2 * ‖b‖ ^ 2 := by
  rw [map_add (contactMap η ζ z y ρ θ), contactMap_contact hθ.ne' hy]
  set a := contactMap η ζ z y ρ θ b with ha
  set v := (ρ⁻¹ * ⟪ζ, b - (θ⁻¹ * ⟪η, b⟫) • y⟫) • z with hv
  set s : ℝ := -(θ⁻¹ * ⟪η, b⟫) with hs
  have hηb : ⟪η, b⟫ = -(θ * s) := by rw [hs]; field_simp
  have hs0 : 0 ≤ s := by
    have e1 := hcmp b
    have e2 := hmem (z + b)
    rw [inner_add_right, hz] at e2
    rw [sub_self, norm_zero] at e1
    have e3 : 0 ≤ θ * s := by nlinarith [mul_nonneg hβ (sq_nonneg ‖b‖)]
    exact nonneg_of_mul_nonneg_right e3 hθ
  have hs1 : s ≤ 1 := by
    rw [inner_add_right, hy, hηb] at hpos
    have : θ * s ≤ θ * 1 := by linarith
    exact le_of_mul_le_mul_left this hθ
  have hνa : ⟪ν, a⟫ = -(ρ * s) := by
    rw [ha, inner_contactMap hρ.ne' hθ.ne' hν hz hy, hs]; ring
  have hab : a - b = (-s) • (z - y) - v := by rw [ha, contactMap_sub, hs, neg_neg]
  have hn : ‖a - b‖ ^ 2 ≤ 3 / 2 * (s ^ 2 * ‖z - y‖ ^ 2) + 3 * (c ^ 2 * ‖b‖ ^ 2) := by
    have e1 : ‖a - b‖ ≤ s * ‖z - y‖ + c * ‖b‖ := by
      rw [hab]
      refine (norm_sub_le _ _).trans (add_le_add ?_ h2)
      rw [norm_smul, norm_neg, Real.norm_of_nonneg hs0]
    have e2 := pow_le_pow_left₀ (norm_nonneg _) e1 2
    nlinarith [sq_nonneg (s * ‖z - y‖ - 2 * (c * ‖b‖))]
  have hd : 3 / 4 * α * ‖z - y‖ ^ 2 ≤ ρ - θ := by
    have e1 : α * (3 / 4 * α * ‖z - y‖ ^ 2) ≤ α * (ρ - θ) := by
      calc α * (3 / 4 * α * ‖z - y‖ ^ 2) = 3 / 4 * (α * ‖z - y‖) ^ 2 := by ring
        _ ≤ _ := h1
    exact le_of_mul_le_mul_left e1 hα
  have hdn : 0 ≤ ρ - θ := le_trans (by positivity) hd
  have k1 : α / 2 * (3 / 2 * (s ^ 2 * ‖z - y‖ ^ 2)) ≤ s * (ρ - θ) := by
    have e1 : s ^ 2 ≤ s := by nlinarith
    calc α / 2 * (3 / 2 * (s ^ 2 * ‖z - y‖ ^ 2)) = s ^ 2 * (3 / 4 * α * ‖z - y‖ ^ 2) := by ring
      _ ≤ s ^ 2 * (ρ - θ) := mul_le_mul_of_nonneg_left hd (sq_nonneg s)
      _ ≤ s * (ρ - θ) := mul_le_mul_of_nonneg_right e1 hdn
  have k2 : α / 2 * (3 * (c ^ 2 * ‖b‖ ^ 2)) ≤ β / 2 * ‖b‖ ^ 2 := by
    calc α / 2 * (3 * (c ^ 2 * ‖b‖ ^ 2)) = 3 * α * c ^ 2 / 2 * ‖b‖ ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have k3 := mul_le_mul_of_nonneg_left hn (by positivity : (0 : ℝ) ≤ α / 2)
  have h := hcmp a
  rw [hνa, hηb] at h
  rw [mul_add] at k3
  nlinarith

theorem norm_le_of_mem_dualBall {Λ : E →L[ℝ] F} {ν : E} (hν : ν ∈ dualBall Λ) : ‖ν‖ ≤ ‖Λ‖ := by
  by_contra! hlt
  have h1 : 0 < ‖ν‖ := (norm_nonneg _).trans_lt hlt
  have h2 := (hν ν).trans (Λ.le_opNorm ν)
  rw [real_inner_self_eq_norm_sq, sq] at h2
  exact absurd (le_of_mul_le_mul_right h2 h1) (not_le.2 hlt)

/-- Scalar constants used in `exists_contact_map`. -/
theorem exists_constants {L R ε : ℝ} (hL0 : 0 ≤ L) (hR1 : 1 ≤ R) (hε : 0 < ε) :
    ∃ c₁ e C₀ α i β : ℝ,
      (0 < c₁ ∧ (1 + 2 * R) * (1 + 2 * (L + 1 + 2 * R) * R) * (2 * (R + 1)) = c₁) ∧
      (0 < e ∧ e * (3 * c₁ ^ 2) ≤ 1 ∧ e * (16 * (R + 1) ^ 2 * (L + 1 + R + 2 * R ^ 2)) ≤ 1 ∧
        e * (R + 1) ≤ 1 / 4) ∧
      (L + 1 ≤ C₀ ∧ (R + 1) ^ 2 ≤ C₀ ∧ L * (L + 1) ≤ C₀ ∧
        L * (L + 1) + (1 + 2 * R) * R ≤ C₀) ∧
      (0 < α ∧ 0 < i ∧ i * α = 1 ∧ C₀ * i ≤ 1 / 8 ∧
        (4 * (L + 1 + 2 * R) * (L + 1) + 2 * c₁ + 2 * C₀) * i ≤ ε) ∧
      (0 < β ∧ β ≤ i ∧ β ≤ e ∧ β ≤ 1 ∧ α * β = e ∧ 2 * β < α) := by
  have hR0 : 0 < R := by linarith
  have hLL : 0 ≤ L * (L + 1) := by positivity
  have hRR : 0 ≤ R ^ 2 := sq_nonneg R
  obtain ⟨c₁, hc₁e⟩ : ∃ c : ℝ,
    (1 + 2 * R) * (1 + 2 * (L + 1 + 2 * R) * R) * (2 * (R + 1)) = c := ⟨_, rfl⟩
  have hc₁ : 0 < c₁ := by rw [← hc₁e]; positivity
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 3 * c₁ ^ 2 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 16 * (R + 1) ^ 2 * (L + 1 + R + 2 * R ^ 2) := ⟨_, rfl⟩
  have hA0 : 0 < A := by rw [hA]; positivity
  have hB0 : 0 < B := by rw [hB]; positivity
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = A + B + 4 * (R + 1) := ⟨_, rfl⟩
  have hD0 : 0 < D := by rw [hD]; positivity
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = D⁻¹ := ⟨_, rfl⟩
  have he0 : 0 < e := by rw [he]; exact inv_pos.2 hD0
  have heD : e * A + e * B + e * (4 * (R + 1)) = 1 := by
    have : e * D = 1 := by rw [he]; exact inv_mul_cancel₀ hD0.ne'
    rw [hD, mul_add, mul_add] at this; exact this
  have p1 : 0 ≤ e * A := by positivity
  have p2 : 0 ≤ e * B := by positivity
  have p3 : 0 ≤ e * (4 * (R + 1)) := by positivity
  have he4 : e * (R + 1) ≤ 1 / 4 := by linarith
  have he1 : e ≤ 1 := by
    have : 0 ≤ e * R := by positivity
    linarith
  obtain ⟨C₀, hC₀⟩ : ∃ C : ℝ, C = L * (L + 1) + (L + 1) + 3 * (R + 1) ^ 2 := ⟨_, rfl⟩
  obtain ⟨C₄, hC₄⟩ : ∃ C : ℝ, C = 4 * (L + 1 + 2 * R) * (L + 1) + 2 * c₁ + 2 * C₀ := ⟨_, rfl⟩
  have hC₀1 : 1 ≤ C₀ := by rw [hC₀]; linarith [sq_nonneg (R + 1)]
  have hC₄0 : 0 < C₄ := by
    have : 0 ≤ 4 * (L + 1 + 2 * R) * (L + 1) := by positivity
    linarith
  obtain ⟨α, hα⟩ : ∃ a : ℝ, a = 8 * C₀ + C₄ / ε := ⟨_, rfl⟩
  have hq0 : 0 < C₄ / ε := div_pos hC₄0 hε
  have hα8 : 8 * C₀ ≤ α := by linarith
  have hα0 : 0 < α := by linarith
  obtain ⟨i, hi⟩ : ∃ i : ℝ, i = α⁻¹ := ⟨_, rfl⟩
  have hi0 : 0 < i := by rw [hi]; exact inv_pos.2 hα0
  have hiα : i * α = 1 := by rw [hi]; exact inv_mul_cancel₀ hα0.ne'
  have hC₀i : C₀ * i ≤ 1 / 8 := by
    have := mul_le_mul_of_nonneg_left hα8 hi0.le
    linarith
  have hC₄i : C₄ * i ≤ ε := by
    have e2 : C₄ ≤ α * ε := (div_le_iff₀ hε).1 (by linarith)
    calc C₄ * i ≤ α * ε * i := mul_le_mul_of_nonneg_right e2 hi0.le
      _ = ε * (i * α) := by ring
      _ = ε := by rw [hiα, mul_one]
  have hi1 : i ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hC₀1 hi0.le
    linarith
  have hβi : e * i ≤ i := by
    have := mul_le_mul_of_nonneg_right he1 hi0.le
    linarith
  have hβe : e * i ≤ e := by
    have := mul_le_mul_of_nonneg_left hi1 he0.le
    linarith
  refine ⟨c₁, e, C₀, α, i, e * i, ⟨hc₁, hc₁e⟩, ⟨he0, ?_, ?_, he4⟩, ⟨?_, ?_, ?_, ?_⟩,
    ⟨hα0, hi0, hiα, hC₀i, ?_⟩, ⟨by positivity, hβi, hβe, hβe.trans he1, ?_, ?_⟩⟩
  · rw [← hA]; linarith
  · rw [← hB]; linarith
  · rw [hC₀]; linarith [sq_nonneg (R + 1)]
  · rw [hC₀]; linarith [sq_nonneg (R + 1)]
  · rw [hC₀]; linarith [sq_nonneg (R + 1)]
  · rw [hC₀]; linarith
  · rw [← hC₄]; exact hC₄i
  · calc α * (e * i) = e * (i * α) := by ring
      _ = e := by rw [hiα, mul_one]
  · linarith

/-- The displacement `z - y` is controlled by the drop from `ρ` to `θ`. -/
theorem margin {q g y z ν ζ : E} {α β e ρ θ L R : ℝ} (hα : 0 < α) (he : 0 < e)
    (hβe : β ≤ e) (hαβ : α * β = e) (hR1 : 1 ≤ R) (hq : ‖q‖ ≤ β)
    (hyR : ‖y‖ ≤ R) (hzR : ‖z‖ ≤ R + 1) (hg : g = α • (z - y)) (hν : ν = q + g)
    (hζ : ζ = q - (2 * β) • y) (hνz : ⟪ν, z⟫ = ρ) (hρ : 3 / 4 ≤ ρ) (hgL : ‖g‖ ≤ L + 1)
    (hdiff : ρ - θ = ⟪ν, z - y⟫ + ⟪ζ, y⟫)
    (he2 : e * (16 * (R + 1) ^ 2 * (L + 1 + R + 2 * R ^ 2)) ≤ 1) (he3 : e * (R + 1) ≤ 1 / 4) :
    3 / 4 * (α * ‖z - y‖) ^ 2 ≤ α * (ρ - θ) := by
  have hR0 : 0 < R + 1 := by linarith
  have hgn : ‖g‖ = α * ‖z - y‖ := by rw [hg, norm_smul, Real.norm_of_nonneg hα.le]
  have k1 : α * (ρ - θ) = ‖g‖ ^ 2 + ⟪q, g⟫ + α * ⟪q, y⟫ - 2 * e * ‖y‖ ^ 2 := by
    have e1 : α * ⟪ν, z - y⟫ = ⟪q, g⟫ + ‖g‖ ^ 2 := by
      rw [← real_inner_smul_right, ← hg, hν, inner_add_left, real_inner_self_eq_norm_sq]
    have e2 : ⟪ζ, y⟫ = ⟪q, y⟫ - 2 * β * ‖y‖ ^ 2 := by
      rw [hζ, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    rw [hdiff, mul_add, e1, e2, ← hαβ]; ring
  have k2 : -(e * (L + 1)) ≤ ⟪q, g⟫ := by
    have := (abs_real_inner_le_norm q g).trans
      (mul_le_mul (hq.trans hβe) hgL (norm_nonneg _) he.le)
    exact (abs_le.1 this).1
  have k3 : -(e * R) ≤ α * ⟪q, y⟫ := by
    have h1 := (abs_real_inner_le_norm q y).trans
      (mul_le_mul hq hyR (norm_nonneg _) ((norm_nonneg _).trans hq))
    have h2 := mul_le_mul_of_nonneg_left (abs_le.1 h1).1 hα.le
    calc -(e * R) = α * -(β * R) := by rw [← hαβ]; ring
      _ ≤ _ := h2
  have k4 : 2 * e * ‖y‖ ^ 2 ≤ 2 * e * R ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hyR 2) (by positivity)
  have k5 : 1 / 2 ≤ ‖g‖ * (R + 1) := by
    have e1 : ρ ≤ ‖ν‖ * (R + 1) := by
      rw [← hνz]
      exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hzR (norm_nonneg _))
    have e2 : ‖ν‖ * (R + 1) ≤ (‖q‖ + ‖g‖) * (R + 1) :=
      mul_le_mul_of_nonneg_right (by rw [hν]; exact norm_add_le _ _) hR0.le
    have e3 : ‖q‖ * (R + 1) ≤ 1 / 4 :=
      (mul_le_mul_of_nonneg_right (hq.trans hβe) hR0.le).trans he3
    rw [add_mul] at e2
    linarith
  have k6 : e * (L + 1 + R + 2 * R ^ 2) ≤ 1 / 4 * ‖g‖ ^ 2 := by
    have e1 : (1 / 2 : ℝ) ^ 2 ≤ (‖g‖ * (R + 1)) ^ 2 := pow_le_pow_left₀ (by norm_num) k5 2
    have e2 : (R + 1) ^ 2 * (e * (L + 1 + R + 2 * R ^ 2)) ≤
        (R + 1) ^ 2 * (1 / 4 * ‖g‖ ^ 2) := by
      have e3 : 16 * ((R + 1) ^ 2 * (e * (L + 1 + R + 2 * R ^ 2))) ≤ 1 := by
        calc _ = e * (16 * (R + 1) ^ 2 * (L + 1 + R + 2 * R ^ 2)) := by ring
          _ ≤ 1 := he2
      have e4 : (R + 1) ^ 2 * (1 / 4 * ‖g‖ ^ 2) = 1 / 4 * (‖g‖ * (R + 1)) ^ 2 := by ring
      rw [e4]; linarith
    exact le_of_mul_le_mul_left e2 (by positivity)
  have k7 : e * (L + 1 + R + 2 * R ^ 2) = e * (L + 1) + e * R + 2 * e * R ^ 2 := by ring
  rw [← hgn, k1]
  linarith

/-- Size of the correction term of `contactMap`. -/
theorem remainder {η ζ z y : E} {ρ θ β R P c₁ : ℝ} (hβ : 0 ≤ β) (hR0 : 0 ≤ R) (hP : 0 ≤ P)
    (hρi0 : 0 < ρ⁻¹) (hρi : ρ⁻¹ ≤ 2) (hyR : ‖y‖ ≤ R) (hzR : ‖z‖ ≤ R + 1)
    (hζ : ‖ζ‖ ≤ β * (1 + 2 * R)) (hηu : ∀ u, |θ⁻¹ * ⟪η, u⟫| ≤ 2 * P * ‖u‖)
    (hc₁ : (1 + 2 * R) * (1 + 2 * P * R) * (2 * (R + 1)) = c₁) (u : E) :
    ‖(ρ⁻¹ * ⟪ζ, u - (θ⁻¹ * ⟪η, u⟫) • y⟫) • z‖ ≤ β * c₁ * ‖u‖ := by
  have h1 : ‖u - (θ⁻¹ * ⟪η, u⟫) • y‖ ≤ (1 + 2 * P * R) * ‖u‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    have := mul_le_mul (hηu u) hyR (norm_nonneg _) (by positivity)
    calc ‖u‖ + |θ⁻¹ * ⟪η, u⟫| * ‖y‖ ≤ ‖u‖ + 2 * P * ‖u‖ * R := by linarith
      _ = _ := by ring
  have h2 : |⟪ζ, u - (θ⁻¹ * ⟪η, u⟫) • y⟫| ≤ β * (1 + 2 * R) * ((1 + 2 * P * R) * ‖u‖) :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul hζ h1 (norm_nonneg _) (by positivity))
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hρi0]
  calc ρ⁻¹ * |⟪ζ, u - (θ⁻¹ * ⟪η, u⟫) • y⟫| * ‖z‖
      ≤ 2 * (β * (1 + 2 * R) * ((1 + 2 * P * R) * ‖u‖)) * (R + 1) :=
        mul_le_mul (mul_le_mul hρi h2 (abs_nonneg _) two_pos.le) hzR (norm_nonneg _)
          (by positivity)
    _ = β * c₁ * ‖u‖ := by rw [← hc₁]; ring

/-- The rescaled contact map is close to the identity. -/
theorem near_id {η ζ z y : E} {ρ θ β i L P C₀ c₁ : ℝ} (hP : 0 ≤ P)
    (hc₁ : 0 ≤ c₁) (hρ0 : 0 < ρ) (hρi : ρ⁻¹ ≤ 2) (hβi : β ≤ i)
    (hzy : ‖z - y‖ ≤ (L + 1) * i) (hρlo : 1 - C₀ * i ≤ ρ) (hρhi : ρ ≤ 1 + C₀ * i)
    (hηu : ∀ u, |θ⁻¹ * ⟪η, u⟫| ≤ 2 * P * ‖u‖)
    (hrem : ∀ u, ‖(ρ⁻¹ * ⟪ζ, u - (θ⁻¹ * ⟪η, u⟫) • y⟫) • z‖ ≤ β * c₁ * ‖u‖) (u : E) :
    ‖ρ⁻¹ • contactMap η ζ z y ρ θ u - u‖ ≤
      (4 * P * (L + 1) + 2 * c₁ + 2 * C₀) * i * ‖u‖ := by
  have hρi0 : 0 < ρ⁻¹ := inv_pos.2 hρ0
  have e1 : ρ⁻¹ • contactMap η ζ z y ρ θ u - u =
      ρ⁻¹ • (contactMap η ζ z y ρ θ u - u) + (ρ⁻¹ * (1 - ρ)) • u := by
    have : ρ⁻¹ * (1 - ρ) = ρ⁻¹ - 1 := by rw [mul_sub, mul_one, inv_mul_cancel₀ hρ0.ne']
    rw [this, smul_sub, sub_smul, one_smul]; abel
  have e2 : ‖contactMap η ζ z y ρ θ u - u‖ ≤ (2 * P * (L + 1) + c₁) * i * ‖u‖ := by
    rw [contactMap_sub]
    refine (norm_sub_le _ _).trans ?_
    have k1 : ‖(θ⁻¹ * ⟪η, u⟫) • (z - y)‖ ≤ 2 * P * ‖u‖ * ((L + 1) * i) := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hηu u) hzy (norm_nonneg _) (by positivity)
    have k2 : β * c₁ * ‖u‖ ≤ i * c₁ * ‖u‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hβi hc₁) (norm_nonneg _)
    calc _ ≤ 2 * P * ‖u‖ * ((L + 1) * i) + i * c₁ * ‖u‖ :=
          add_le_add k1 ((hrem u).trans k2)
      _ = _ := by ring
  have e3 : |ρ⁻¹ * (1 - ρ)| ≤ 2 * (C₀ * i) := by
    rw [abs_mul, abs_of_pos hρi0]
    refine mul_le_mul hρi ?_ (abs_nonneg _) two_pos.le
    rw [abs_le]; constructor <;> linarith
  rw [e1]
  calc ‖ρ⁻¹ • (contactMap η ζ z y ρ θ u - u) + (ρ⁻¹ * (1 - ρ)) • u‖
      ≤ ρ⁻¹ * ‖contactMap η ζ z y ρ θ u - u‖ + |ρ⁻¹ * (1 - ρ)| * ‖u‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hρi0.le, Real.norm_eq_abs]
    _ ≤ 2 * ((2 * P * (L + 1) + c₁) * i * ‖u‖) + 2 * (C₀ * i) * ‖u‖ :=
        add_le_add (mul_le_mul hρi e2 (norm_nonneg _) two_pos.le)
          (mul_le_mul_of_nonneg_right e3 (norm_nonneg _))
    _ = _ := by ring

/-- The second-order expansion after the rescaling `z ↦ ρ⁻¹ z`. -/
theorem expansion_smul {Λ : E →L[ℝ] F} {z ν : E} {S : E →L[ℝ] E} {ρ : ℝ} (hρ0 : 0 < ρ)
    (hexp : ∀ δ : ℝ, 0 < δ → ∃ r : ℝ, 0 < r ∧ ∀ a : E, ‖a‖ ≤ r →
      |‖Λ (z + a)‖ - ρ - ⟪ν, a⟫ - 1 / 2 * ⟪S a, a⟫| ≤ δ * ‖a‖ ^ 2) (δ : ℝ) (hδ : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ ∀ a : E, ‖a‖ ≤ r →
      |‖Λ (ρ⁻¹ • z + a)‖ - 1 - ⟪ν, a⟫ - 1 / 2 * ⟪(ρ • S) a, a⟫| ≤ δ * ‖a‖ ^ 2 := by
  have hρi0 : 0 < ρ⁻¹ := inv_pos.2 hρ0
  obtain ⟨r, hr, h⟩ := hexp (ρ⁻¹ * δ) (by positivity)
  refine ⟨ρ⁻¹ * r, by positivity, fun a ha => ?_⟩
  have ha' : ‖ρ • a‖ ≤ r := by
    rw [norm_smul, Real.norm_of_nonneg hρ0.le]
    calc ρ * ‖a‖ ≤ ρ * (ρ⁻¹ * r) := mul_le_mul_of_nonneg_left ha hρ0.le
      _ = r := by rw [← mul_assoc, mul_inv_cancel₀ hρ0.ne', one_mul]
  have h4 := h (ρ • a) ha'
  have e1 : ρ⁻¹ • z + a = ρ⁻¹ • (z + ρ • a) := by
    rw [smul_add, smul_smul, inv_mul_cancel₀ hρ0.ne', one_smul]
  have e2 : ‖Λ (ρ⁻¹ • z + a)‖ - 1 - ⟪ν, a⟫ - 1 / 2 * ⟪(ρ • S) a, a⟫ =
      ρ⁻¹ * (‖Λ (z + ρ • a)‖ - ρ - ⟪ν, ρ • a⟫ - 1 / 2 * ⟪S (ρ • a), ρ • a⟫) := by
    have e3 : ⟪(ρ • S) a, a⟫ = ρ * ⟪S a, a⟫ := by
      change ⟪ρ • S a, a⟫ = _; rw [real_inner_smul_left]
    rw [e1, map_smul, norm_smul, Real.norm_of_nonneg hρi0.le, e3, map_smul,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_right]
    field_simp
  rw [e2, abs_mul, abs_of_pos hρi0]
  calc _ ≤ ρ⁻¹ * (ρ⁻¹ * δ * ‖ρ • a‖ ^ 2) := mul_le_mul_of_nonneg_left h4 hρi0.le
    _ = δ * ‖a‖ ^ 2 := by
        rw [norm_smul, Real.norm_of_nonneg hρ0.le]; field_simp

set_option maxHeartbeats 800000 in
/-- **Near-identity map with a nondegenerate contact, away from a null cone.** -/
theorem exists_contact_map_avoid [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (Λ : E →L[ℝ] F) {K : Set E} (hK : IsCompact K) (hconv : Convex ℝ K)
    (hle : ∀ u ∈ K, ‖Λ u‖ ≤ 1) {y₀ : E} (hy₀ : y₀ ∈ K) (hy₀1 : ‖Λ y₀‖ = 1)
    {ε : ℝ} (hε : 0 < ε) {C : Set E} (hC : μH[(Module.finrank ℝ E : ℝ)] C = 0)
    (hcone : ∀ t : ℝ, 0 < t → ∀ x ∈ C, t • x ∈ C) :
    ∃ G : E →L[ℝ] E, ∃ ω ν y : E, ∃ κ : ℝ, ∃ S : E →L[ℝ] E, ω ∉ C ∧
      (∀ u, ‖G u - u‖ ≤ ε * ‖u‖) ∧ 0 < κ ∧ y ∈ K ∧ G y = ω ∧ ⟪ν, ω⟫ = 1 ∧ ‖Λ ω‖ = 1 ∧
      ν ∈ dualBall Λ ∧
      (∀ u ∈ K, 0 ≤ ⟪ν, G u⟫ → ‖Λ (G u)‖ ≤ 1 - κ * ‖u - y‖ ^ 2) ∧
      ∀ δ : ℝ, 0 < δ → ∃ r : ℝ, 0 < r ∧ ∀ a : E, ‖a‖ ≤ r →
        |‖Λ (ω + a)‖ - 1 - ⟪ν, a⟫ - 1 / 2 * ⟪S a, a⟫| ≤ δ * ‖a‖ ^ 2 := by
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.exists_norm_le
  obtain ⟨R, hR1, hR⟩ : ∃ R : ℝ, 1 ≤ R ∧ ∀ u ∈ K, ‖u‖ ≤ R :=
    ⟨max 1 R₀, le_max_left _ _, fun u hu => (hR₀ u hu).trans (le_max_right _ _)⟩
  have hR0 : 0 < R := by linarith
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = ‖Λ‖ := ⟨_, rfl⟩
  have hL0 : 0 ≤ L := by rw [hL]; exact norm_nonneg _
  obtain ⟨c₁, e, C₀, α, i, β, ⟨hc₁, hc₁e⟩, ⟨he, he1, he2, he3⟩, ⟨hC1, hC2, hC3, hC4⟩,
    ⟨hα, hi0, hiα, hC₀i, hC₄i⟩, ⟨hβ, hβi, hβe, hβ1, hαβ, h2β⟩⟩ := exists_constants hL0 hR1 hε
  obtain ⟨q, z, y, S, hzC, hq, hy, hmax, hmem, hνz, hexp⟩ :=
    exists_contact_avoid Λ hK hconv ⟨y₀, hy₀⟩ hβ.le h2β hβ hC
  have hcmp := fun a b hb => comparison hmax a b hb
  obtain ⟨g, hg⟩ : ∃ g : E, g = α • (z - y) := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = ‖Λ z‖ := ⟨_, rfl⟩
  simp only [← hg, ← hρ] at hcmp hmem hνz hexp
  obtain ⟨ν, hν⟩ : ∃ ν : E, ν = q + g := ⟨_, rfl⟩
  simp only [← hν] at hcmp hmem hνz hexp
  obtain ⟨ζ, hζd⟩ : ∃ ζ : E, ζ = q - (2 * β) • y := ⟨_, rfl⟩
  obtain ⟨η, hηd⟩ : ∃ η : E, η = g + (2 * β) • y := ⟨_, rfl⟩
  simp only [← hηd] at hcmp
  have hνηζ : ν = η + ζ := by rw [hν, hηd, hζd]; abel
  have hyR := hR y hy
  have hνL : ‖ν‖ ≤ L := by rw [hL]; exact norm_le_of_mem_dualBall hmem
  have hgL : ‖g‖ ≤ L + 1 := by
    have : g = ν - q := by rw [hν]; abel
    rw [this]
    exact (norm_sub_le _ _).trans (by linarith)
  have hgn : ‖g‖ = α * ‖z - y‖ := by rw [hg, norm_smul, Real.norm_of_nonneg hα.le]
  have hzy : ‖z - y‖ ≤ (L + 1) * i := by
    calc ‖z - y‖ = (i * α) * ‖z - y‖ := by rw [hiα, one_mul]
      _ = i * ‖g‖ := by rw [hgn]; ring
      _ ≤ i * (L + 1) := mul_le_mul_of_nonneg_left hgL hi0.le
      _ = _ := mul_comm _ _
  have hLi : (L + 1) * i ≤ 1 / 8 := (mul_le_mul_of_nonneg_right hC1 hi0.le).trans hC₀i
  have hzR : ‖z‖ ≤ R + 1 := by
    have : z = y + (z - y) := by abel
    rw [this]; exact (norm_add_le _ _).trans (by linarith)
  have hρlo : 1 - C₀ * i ≤ ρ := by
    have h1 := hmax y₀ y₀ hy₀
    unfold obj at h1
    rw [sub_self, norm_zero, hy₀1, ← hρ] at h1
    have h2 : ⟪q, y₀⟫ ≤ β * R :=
      (real_inner_le_norm _ _).trans (mul_le_mul hq.le (hR _ hy₀) (norm_nonneg _) hβ.le)
    have h3 : -(β * (R + 1)) ≤ ⟪q, z⟫ := by
      have := (abs_real_inner_le_norm q z).trans
        (mul_le_mul hq.le hzR (norm_nonneg _) hβ.le)
      exact (abs_le.1 this).1
    have h4 : β * ‖y‖ ^ 2 ≤ β * R ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hyR 2) hβ.le
    have h5 : 0 ≤ α / 2 * ‖z - y‖ ^ 2 := by positivity
    have h6 : 0 ≤ β * ‖y₀‖ ^ 2 := by positivity
    have h7 : β * (R + 1) ^ 2 ≤ C₀ * i := by
      calc β * (R + 1) ^ 2 ≤ i * (R + 1) ^ 2 :=
            mul_le_mul_of_nonneg_right hβi (sq_nonneg _)
        _ = (R + 1) ^ 2 * i := mul_comm _ _
        _ ≤ C₀ * i := mul_le_mul_of_nonneg_right hC2 hi0.le
    have h8 : β * (R + 1) ^ 2 = β * R ^ 2 + β * R + β * (R + 1) := by ring
    have h9 : α / 2 * (0 : ℝ) ^ 2 = 0 := by ring
    linarith
  have hρhi : ρ ≤ 1 + C₀ * i := by
    have e1 : Λ z = Λ y + Λ (z - y) := by rw [map_sub]; abel
    have e2 : ρ ≤ ‖Λ y‖ + ‖Λ (z - y)‖ := by rw [hρ, e1]; exact norm_add_le _ _
    have e3 : ‖Λ (z - y)‖ ≤ L * ((L + 1) * i) := by
      refine (Λ.le_opNorm _).trans ?_
      rw [← hL]; exact mul_le_mul_of_nonneg_left hzy hL0
    have e4 : L * ((L + 1) * i) ≤ C₀ * i := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hC3 hi0.le
    linarith [hle y hy]
  have hρ0 : 0 < ρ := by linarith
  have h2βy : ‖(2 * β) • y‖ ≤ 2 * β * R := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left hyR (by positivity)
  have hζ : ‖ζ‖ ≤ β * (1 + 2 * R) := by
    rw [hζd]
    refine (norm_sub_le _ _).trans ?_
    have : β * (1 + 2 * R) = β + 2 * β * R := by ring
    linarith
  have hη : ‖η‖ ≤ L + 1 + 2 * R := by
    rw [hηd]
    refine (norm_add_le _ _).trans ?_
    have : β * R ≤ 1 * R := mul_le_mul_of_nonneg_right hβ1 hR0.le
    linarith
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, ⟪η, y⟫ = θ := ⟨_, rfl⟩
  have hdiff : ρ - θ = ⟪ν, z - y⟫ + ⟪ζ, y⟫ := by
    have : ⟪ν, y⟫ = ⟪η, y⟫ + ⟪ζ, y⟫ := by rw [hνηζ, inner_add_left]
    rw [inner_sub_right, hνz, this, hθ]; ring
  have hθlo : 3 / 4 ≤ θ := by
    have h1 : ⟪ν, z - y⟫ ≤ L * ((L + 1) * i) :=
      (real_inner_le_norm _ _).trans (mul_le_mul hνL hzy (norm_nonneg _) hL0)
    have h2 : ⟪ζ, y⟫ ≤ i * (1 + 2 * R) * R := by
      refine (real_inner_le_norm _ _).trans (mul_le_mul (hζ.trans ?_) hyR (norm_nonneg _)
        (by positivity))
      exact mul_le_mul_of_nonneg_right hβi (by positivity)
    have h3 : L * ((L + 1) * i) + i * (1 + 2 * R) * R ≤ C₀ * i := by
      calc _ = (L * (L + 1) + (1 + 2 * R) * R) * i := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hC4 hi0.le
    linarith
  have hθ0 : 0 < θ := by linarith
  have hθi : θ⁻¹ ≤ 2 := by rw [inv_le_comm₀ hθ0 two_pos]; linarith
  have hρi : ρ⁻¹ ≤ 2 := by rw [inv_le_comm₀ hρ0 two_pos]; linarith
  have hθi0 : 0 < θ⁻¹ := inv_pos.2 hθ0
  have hρi0 : 0 < ρ⁻¹ := inv_pos.2 hρ0
  have hP : 0 ≤ L + 1 + 2 * R := by positivity
  have hηu : ∀ u, |θ⁻¹ * ⟪η, u⟫| ≤ 2 * (L + 1 + 2 * R) * ‖u‖ := by
    intro u
    rw [abs_mul, abs_of_pos hθi0, mul_assoc]
    exact mul_le_mul hθi ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right hη (norm_nonneg _))) (abs_nonneg _) two_pos.le
  have hrem : ∀ u, ‖(ρ⁻¹ * ⟪ζ, u - (θ⁻¹ * ⟪η, u⟫) • y⟫) • z‖ ≤ β * c₁ * ‖u‖ :=
    remainder hβ.le hR0.le hP hρi0 hρi hyR hzR hζ hηu hc₁e
  have h3 : 3 * α * (β * c₁) ^ 2 ≤ β := by
    calc 3 * α * (β * c₁) ^ 2 = β * ((α * β) * (3 * c₁ ^ 2)) := by ring
      _ = β * (e * (3 * c₁ ^ 2)) := by rw [hαβ]
      _ ≤ β * 1 := mul_le_mul_of_nonneg_left he1 hβ.le
      _ = β := mul_one β
  have h1 : 3 / 4 * (α * ‖z - y‖) ^ 2 ≤ α * (ρ - θ) :=
    margin hα he hβe hαβ hR1 hq.le hyR hzR hg hν hζd hνz (by linarith) hgL hdiff he2 he3
  refine ⟨ρ⁻¹ • contactMap η ζ z y ρ θ, ρ⁻¹ • z, ν, y, ρ⁻¹ * (β / 2), ρ • S, ?_, ?_,
    by positivity, hy, ?_, ?_, ?_, hmem, ?_, expansion_smul hρ0 hexp⟩
  · intro hω
    have h := hcone ρ hρ0 _ hω
    rw [smul_smul, mul_inv_cancel₀ hρ0.ne', one_smul] at h
    exact hzC h
  · intro u
    exact (near_id hP hc₁.le hρ0 hρi hβi hzy hρlo hρhi hηu hrem u).trans
      (mul_le_mul_of_nonneg_right hC₄i (norm_nonneg _))
  · change ρ⁻¹ • contactMap η ζ z y ρ θ y = _
    rw [contactMap_contact hθ0.ne' hθ]
  · rw [real_inner_smul_right, hνz, inv_mul_cancel₀ hρ0.ne']
  · rw [map_smul, norm_smul, Real.norm_of_nonneg hρi0.le, ← hρ, inv_mul_cancel₀ hρ0.ne']
  · intro u hu hpos
    have hbu : y + (u - y) = u := by abel
    have hηpos : 0 ≤ ⟪η, y + (u - y)⟫ := by
      rw [hbu]
      change 0 ≤ ⟪ν, ρ⁻¹ • contactMap η ζ z y ρ θ u⟫ at hpos
      rw [real_inner_smul_right, inner_contactMap hρ0.ne' hθ0.ne' hνηζ hνz hθ, ← mul_assoc,
        inv_mul_cancel₀ hρ0.ne', one_mul] at hpos
      exact nonneg_of_mul_nonneg_right hpos hθi0
    have hk := curvature (Λ := Λ) (b := u - y) hα hρ0 hθ0 hνηζ hνz hθ hmem hβ.le
      (fun a => hcmp a (u - y) (by rw [hbu]; exact hu)) hηpos h1 (hrem _) h3
    rw [hbu] at hk
    change ‖Λ (ρ⁻¹ • contactMap η ζ z y ρ θ u)‖ ≤ _
    rw [map_smul, norm_smul, Real.norm_of_nonneg hρi0.le]
    calc ρ⁻¹ * ‖Λ (contactMap η ζ z y ρ θ u)‖ ≤ ρ⁻¹ * (ρ - β / 2 * ‖u - y‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hk hρi0.le
      _ = 1 - ρ⁻¹ * (β / 2) * ‖u - y‖ ^ 2 := by
          rw [mul_sub, inv_mul_cancel₀ hρ0.ne']; ring


/-- **Near-identity map with a nondegenerate contact.** -/
theorem exists_contact_map [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (Λ : E →L[ℝ] F) {K : Set E} (hK : IsCompact K) (hconv : Convex ℝ K)
    (hle : ∀ u ∈ K, ‖Λ u‖ ≤ 1) {y₀ : E} (hy₀ : y₀ ∈ K) (hy₀1 : ‖Λ y₀‖ = 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ G : E →L[ℝ] E, ∃ ω ν y : E, ∃ κ : ℝ, ∃ S : E →L[ℝ] E,
      (∀ u, ‖G u - u‖ ≤ ε * ‖u‖) ∧ 0 < κ ∧ y ∈ K ∧ G y = ω ∧ ⟪ν, ω⟫ = 1 ∧ ‖Λ ω‖ = 1 ∧
      ν ∈ dualBall Λ ∧
      (∀ u ∈ K, 0 ≤ ⟪ν, G u⟫ → ‖Λ (G u)‖ ≤ 1 - κ * ‖u - y‖ ^ 2) ∧
      ∀ δ : ℝ, 0 < δ → ∃ r : ℝ, 0 < r ∧ ∀ a : E, ‖a‖ ≤ r →
        |‖Λ (ω + a)‖ - 1 - ⟪ν, a⟫ - 1 / 2 * ⟪S a, a⟫| ≤ δ * ‖a‖ ^ 2 := by
  obtain ⟨G, ω, ν, y, κ, S, -, h⟩ := exists_contact_map_avoid Λ hK hconv hle hy₀ hy₀1 hε
    (C := ∅) MeasureTheory.measure_empty (fun _ _ _ hx => absurd hx (Set.notMem_empty _))
  exact ⟨G, ω, ν, y, κ, S, h⟩

end FiniteRankC0Subspaces.ContactMap
