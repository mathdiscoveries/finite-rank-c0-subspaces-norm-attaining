/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith

/-!
# Local dual radius recovery and slab-cut threshold (the core construction & the core construction)

This module integrates the pure-kernel Lean 4 formalizations of:
* `extend_radius` and `recover_pair` (the core construction): if `(f, b P)` lies in `closure (Attaining s)`
  for some `s > 0` for every `b ∈ (0, 1)`, then `(f, P) ∈ closure (Attaining r)`.
* `cap_threshold` (the core construction, equation (2)): scalar slab-cut estimate showing
  `c ^ 2 + h ^ 2 ≤ 1` from `(c + u * v) ^ 2 ≤ 1 + u ^ 2` for `0 ≤ u ≤ r`.

-/

@[expose] public section

open Set

namespace FiniteRankC0Subspaces.LocalDual

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {n : ℕ}

/-- Coefficient space `ℓ₂ⁿ` for the remaining `n` rows. -/
abbrev Coeff (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Row pair `(f, P)` consisting of a functional `f : X →L[ℝ] ℝ` and a linear map
`P : ℓ₂ⁿ →L[ℝ] X*` representing the remaining rows. -/
abbrev Rows (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] (n : ℕ) :=
  (X →L[ℝ] ℝ) × (Coeff n →L[ℝ] (X →L[ℝ] ℝ))

/-- Local dual cap condition on radius `r`: `‖f‖ = 1` and `‖f + P t‖² ≤ 1 + ‖t‖²` for `‖t‖ ≤ r`. -/
def Cap (r : ℝ) (a : Rows X n) : Prop :=
  ‖a.1‖ = 1 ∧ ∀ t : Coeff n, ‖t‖ ≤ r → ‖a.1 + a.2 t‖ ^ 2 ≤ 1 + ‖t‖ ^ 2

/-- Attaining pairs in `Cap r`: the first functional attains `1` on the closed unit ball of `X`. -/
def Attaining (r : ℝ) : Set (Rows X n) :=
  {a | Cap r a ∧ ∃ x : X, ‖x‖ ≤ 1 ∧ a.1 x = 1}

/-- Radial shrinking of the auxiliary rows by `b : ℝ`. -/
noncomputable def shrink (a : Rows X n) (b : ℝ) : Rows X n := (a.1, b • a.2)

set_option maxHeartbeats 800000 in
/-- **the core construction (radius extension).** Shrinking the auxiliary rows by `b ∈ (0, 1)` turns
approximation in `Attaining s` (for any `s > 0`) into approximation in `Attaining r`. -/
theorem extend_radius {a : Rows X n} {r s b : ℝ} (ha : Cap r a)
    (hs : 0 < s) (hb : b ∈ Ioo (0 : ℝ) 1)
    (hl : shrink a b ∈ closure (Attaining s)) :
    shrink a b ∈ closure (Attaining r) := by
  let K := {t : Coeff n | s ≤ ‖t‖} ∩ Metric.closedBall 0 r
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_left
    (isClosed_le continuous_const continuous_norm)
  let G := {z : Rows X n × Coeff n | ‖z.1.1 + z.1.2 z.2‖ ^ 2 < 1 + ‖z.2‖ ^ 2}
  have ho : IsOpen G := isOpen_lt
    ((continuous_fst.fst.add (continuous_fst.snd.clm_apply continuous_snd)).norm.pow 2)
    (continuous_const.add (continuous_snd.norm.pow 2))
  have hsub : ({shrink a b} : Set (Rows X n)) ×ˢ K ⊆ G := by
    rintro ⟨z, t⟩ ⟨hz, ht⟩
    change z = shrink a b at hz
    subst z
    have hlow : 0 < ‖t‖ := hs.trans_le ht.1
    have hu : ‖t‖ ≤ r := by simpa using ht.2
    have hlt : ‖b • t‖ < ‖t‖ := by
      rw [norm_smul, Real.norm_of_nonneg hb.1.le]
      exact mul_lt_of_lt_one_left hlow hb.2
    change ‖a.1 + b • a.2 t‖ ^ 2 < 1 + ‖t‖ ^ 2
    rw [← map_smul]
    exact lt_of_le_of_lt (ha.2 _ (hlt.le.trans hu))
      (add_lt_add_right (pow_lt_pow_left₀ hlt (norm_nonneg _) (by decide : 2 ≠ 0)) _)
  obtain ⟨U, V, hU, _, h1, h2, h3⟩ := generalized_tube_lemma isCompact_singleton hK ho hsub
  rw [mem_closure_iff]
  intro W hW hw
  obtain ⟨z, ⟨hzW, hzU⟩, hz⟩ := mem_closure_iff.mp hl (W ∩ U) (hW.inter hU)
    ⟨hw, h1 (mem_singleton _)⟩
  refine ⟨z, hzW, ⟨hz.1.1, ?_⟩, hz.2⟩
  intro t ht
  rcases le_total ‖t‖ s with h | h
  · exact hz.1.2 t h
  · have htK : t ∈ K := ⟨h, by simpa using ht⟩
    have hh : (z, t) ∈ G := h3 (show (z, t) ∈ U ×ˢ V from ⟨hzU, h2 htK⟩)
    change ‖z.1 + z.2 t‖ ^ 2 < 1 + ‖t‖ ^ 2 at hh
    exact hh.le

/-- **the core construction (radius recovery).** If every shrink `b ∈ (0, 1)` admits some `s > 0` with
`shrink a b ∈ closure (Attaining s)`, then `a ∈ closure (Attaining r)`. -/
theorem recover_pair {a : Rows X n} {r : ℝ} (ha : Cap r a)
    (hl : ∀ b ∈ Ioo (0 : ℝ) 1, ∃ s > 0, shrink a b ∈ closure (Attaining s)) :
    a ∈ closure (Attaining r) := by
  have hc : Continuous (shrink a) := continuous_const.prodMk (continuous_id.smul continuous_const)
  have hclosed : IsClosed (shrink a ⁻¹' closure (Attaining r)) := isClosed_closure.preimage hc
  have hsub : Ioo (0 : ℝ) 1 ⊆ shrink a ⁻¹' closure (Attaining r) := by
    intro b hb
    obtain ⟨s, hs, h⟩ := hl b hb
    exact extend_radius ha hs hb h
  have hone : (1 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo zero_ne_one]
    exact ⟨zero_le_one, le_rfl⟩
  have h : shrink a 1 ∈ closure (Attaining r) := closure_minimal hsub hclosed hone
  simpa [shrink] using h

/-- **the core construction, equation (2) (scalar slab-cut threshold).**
Take `c = |f x|`, `v = ‖P x‖`. Using `h = v` on the cut ball and the slab threshold `h` outside it,
the squared radius condition `h²(1 + r²) ≤ r²` gives `c² + h² ≤ 1`. -/
theorem cap_threshold {c v r h : ℝ} (hc : 0 ≤ c) (hr : 0 < r)
    (hh : 0 ≤ h) (hv : h ≤ v) (hd : h ^ 2 * (1 + r ^ 2) ≤ r ^ 2)
    (cap : ∀ u : ℝ, 0 ≤ u → u ≤ r → (c + u * v) ^ 2 ≤ 1 + u ^ 2) :
    c ^ 2 + h ^ 2 ≤ 1 := by
  have hsmall : h ^ 2 < 1 := by
    by_contra! hlarge
    nlinarith [mul_nonneg (sub_nonneg.mpr hlarge) (sq_nonneg r)]
  let q := Real.sqrt (1 - h ^ 2)
  have hq : 0 < q := Real.sqrt_pos.mpr (sub_pos.mpr hsmall)
  have hq2 : q ^ 2 = 1 - h ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hsmall.le)
  have hrq : h ≤ r * q := by
    have hsq : h ^ 2 ≤ (r * q) ^ 2 := by
      rw [mul_pow, hq2]
      nlinarith
    exact le_of_sq_le_sq hsq (mul_pos hr hq).le
  let u := h / q
  have hu : 0 ≤ u := div_nonneg hh hq.le
  have huq : u * q = h := div_mul_cancel₀ h hq.ne'
  have bound := cap u hu ((div_le_iff₀ hq).mpr hrq)
  have hs := mul_le_mul_of_nonneg_right bound (sq_nonneg q)
  rw [← mul_pow, add_mul, mul_right_comm u v q, huq,
      add_mul, one_mul, ← mul_pow, huq] at hs
  have hle : c * q + h * v ≤ 1 := by nlinarith
  have hmul : c * q ≤ q * q := by nlinarith [mul_le_mul_of_nonneg_left hv hh]
  have hcq : c ≤ q := (mul_le_mul_iff_left₀ hq).mp hmul
  nlinarith [pow_le_pow_left₀ hc hcq 2]

end FiniteRankC0Subspaces.LocalDual
