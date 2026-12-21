/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.MeasureTheory.Covering.DensityTheorem
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! A common summand at nearby contacts and the resulting local cap. -/
@[expose] public section
namespace FiniteRankC0Subspaces.CommonHead

open Set Filter Metric MeasureTheory
open scoped Topology

theorem positive_piece {ι : Type*} [Countable ι] (C : Set ℝ)
    (S : ι → Set ℝ) (hp : volume C ≠ 0) (hc : C ⊆ ⋃ i, S i) :
    ∃ i, volume (S i) ≠ 0 := by
  by_contra! h
  exact hp (measure_mono_null hc (measure_iUnion_null h))

theorem dilation (h s : ℝ) (hh : h ≠ 0)
    (hs : |s - 3*h/16| ≤ |h|/16) :
    ∃ c : ℝ, 4 ≤ c ∧ c ≤ 8 ∧ h = c*s := by
  rcases lt_or_gt_of_ne hh with hn|hp
  · rw [abs_of_neg hn] at hs
    obtain ⟨h₁,h₂⟩ := abs_le.mp hs
    have hn' : s < 0 := by linarith
    exact ⟨h/s, (le_div_iff_of_neg hn').2 (by linarith),
      (div_le_iff_of_neg hn').2 (by linarith), (div_mul_cancel₀ h hn'.ne).symm⟩
  · rw [abs_of_pos hp] at hs
    obtain ⟨h₁,h₂⟩ := abs_le.mp hs
    have hp' : 0 < s := by linarith
    exact ⟨h/s, (le_div_iff₀ hp').2 (by linarith),
      (div_le_iff₀ hp').2 (by linarith), (div_mul_cancel₀ h hp'.ne').symm⟩

theorem nearby (S : Set ℝ) (hp : volume S ≠ 0) :
    ∃ t ∈ S, ∀ᶠ h : ℝ in 𝓝[≠] 0, ∃ s c : ℝ,
      t+s ∈ S ∧ 4 ≤ c ∧ c ≤ 8 ∧ h = c*s := by
  obtain ⟨t,ht,hd⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hp
    (IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div volume S 3)
  refine ⟨t,ht,?_⟩
  have hr : Tendsto (fun h : ℝ => |h|/16) (𝓝[≠] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · have hc : Continuous (fun h : ℝ => |h|/16) :=
        continuous_id.abs.div_const 16
      have hh : Tendsto (fun h : ℝ => |h|/16) (𝓝 0) (𝓝 0) := by
        simpa only [abs_zero, zero_div] using hc.tendsto 0
      exact hh.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with h hh
      change h ≠ 0 at hh
      exact div_pos (abs_pos.mpr hh) (by norm_num)
  have hc : ∀ᶠ h : ℝ in 𝓝[≠] 0,
      t ∈ closedBall (t+3*h/16) (3*(|h|/16)) := by
    filter_upwards with h
    rw [mem_closedBall, Real.dist_eq, show t-(t+3*h/16) = -(3*h/16) by ring,
      abs_neg, abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<3),
      abs_of_pos (by norm_num : (0:ℝ)<16)]
    exact le_of_eq (by ring)
  have hd' := hd (fun h : ℝ => t+3*h/16) (fun h => |h|/16) hr hc
  filter_upwards [hd'.eventually (lt_mem_nhds zero_lt_one), self_mem_nhdsWithin]
    with h hh hne
  have hne' : (S ∩ closedBall (t+3*h/16) (|h|/16)).Nonempty := by
    by_contra h0
    rw [not_nonempty_iff_eq_empty] at h0
    simp [h0] at hh
  obtain ⟨x,hx,hdist⟩ := hne'
  rw [mem_closedBall, Real.dist_eq, show x-(t+3*h/16) = x-t-3*h/16 by ring] at hdist
  obtain ⟨c,h4,h8,he⟩ := dilation h (x-t) hne hdist
  exact ⟨x-t,c,by simpa using hx,h4,h8,he⟩

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

noncomputable def row (x p : V) : V := p + (8 : ℝ) • (x-p)

theorem row_norm (x p : V) (hx : ‖x‖ = ‖p‖ + ‖x-p‖) :
    ‖row x p‖ = ‖p‖ + 8*‖x-p‖ := by
  have hu := norm_add_le p ((8:ℝ) • (x-p))
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ)<8)] at hu
  have hl := norm_add_le (row x p) ((7:ℝ) • p)
  rw [show row x p + (7:ℝ) • p = (8:ℝ) • x by unfold row; module,
    norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs] at hl
  norm_num at hl
  exact le_antisymm hu (by linarith)

theorem close (x p : V) : ‖row x p - x‖ = 7*‖x-p‖ := by
  rw [show row x p - x = (7:ℝ) • (x-p) by unfold row; module,
    norm_smul, Real.norm_eq_abs]
  norm_num

theorem outer (x p g : V) (h m A : ℝ) (hx : ‖x‖ = ‖p‖ + ‖x-p‖)
    (hu : ‖x+h • g‖ ≤ ‖x‖+m*h+A*h^2/2) :
    ‖row x p+h • g‖ ≤ ‖row x p‖+m*h+A*h^2/2 := by
  have hb := norm_add_le (x+h • g) ((7:ℝ) • (x-p))
  rw [show x+h • g+(7:ℝ) • (x-p) = row x p+h • g by unfold row; module,
    norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ)<7)] at hb
  rw [row_norm x p hx]
  linarith

theorem inner_cap (x p g : V) (s c m A : ℝ) (ha : 0 < A)
    (h4 : 4 ≤ c) (h8 : c ≤ 8) (hx : ‖x‖ = ‖p‖ + ‖x-p‖)
    (hs : ‖x+s • g‖ = ‖p‖ + ‖x+s • g-p‖)
    (hu : ‖x+s • g‖ ≤ ‖x‖+m*s+A*s^2/2) :
    ‖row x p+(c*s) • g‖ ≤ ‖row x p‖+m*(c*s)+(A/4)*(c*s)^2/2 := by
  have hc : 0 ≤ c := by linarith
  have h8' : 0 ≤ 8-c := by linarith
  have ht := norm_add_le (p+c • (x+s • g-p)) ((8-c) • (x-p))
  have hl := norm_add_le p (c • (x+s • g-p))
  rw [show p+c • (x+s • g-p)+(8-c) • (x-p) = row x p+(c*s) • g by
    unfold row; module, norm_smul, Real.norm_eq_abs, abs_of_nonneg h8'] at ht
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc] at hl
  rw [row_norm x p hx]
  have hb : ‖x+s • g-p‖ ≤ ‖x-p‖+m*s+A*s^2/2 := by linarith
  have hq := mul_nonneg (sub_nonneg.mpr h4)
    (mul_nonneg (mul_nonneg ha.le hc) (sq_nonneg s))
  linarith only [ht, hl, mul_le_mul_of_nonneg_left hb hc, hq]

/-- The local estimate applies at all sufficiently small nonzero steps
in both directions. The only cap required is at the chosen base. -/
theorem common_head (S : Set ℝ) (hp : volume S ≠ 0) (f p g : V)
    (hs : ∀ t ∈ S, ‖f+t • g‖ = ‖p‖ + ‖f+t • g-p‖) :
    ∃ t ∈ S, ∀ m A : ℝ, 0 < A →
      (∀ s : ℝ, t+s ∈ S → ‖f+(t+s) • g‖ ≤ ‖f+t • g‖+m*s+A*s^2/2) →
      ∀ᶠ h : ℝ in 𝓝[≠] 0, ‖row (f+t • g) p+h • g‖ ≤
        ‖row (f+t • g) p‖+m*h+(A/4)*h^2/2 := by
  obtain ⟨t,ht,he⟩ := nearby S hp
  refine ⟨t,ht,?_⟩
  intro m A ha hu
  filter_upwards [he] with h hh
  obtain ⟨s,c,hts,h4,h8,rfl⟩ := hh
  have hc := hs _ hts
  have hb := hu s hts
  rw [add_smul, ← add_assoc] at hc hb
  exact inner_cap _ _ _ s c m A ha h4 h8 (hs t ht) hc hb

/-- Restricting two summands of a norm-preserving lift preserves
both norms when the sum has additive norm. -/
theorem restrict_parts {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (L : U →ₗ[ℝ] V) (hc : ∀ u, ‖L u‖ ≤ ‖u‖) (u a : U)
    (he : ‖L u‖ = ‖u‖) (ha : ‖u‖ = ‖a‖ + ‖u-a‖) :
    ‖L a‖ = ‖a‖ ∧ ‖L u - L a‖ = ‖u-a‖ ∧ ‖L u‖ = ‖L a‖ + ‖L u - L a‖ := by
  have h₁ := hc a
  have h₂ := hc (u-a)
  rw [map_sub] at h₂
  have h₃ := norm_add_le (L a) (L u-L a)
  rw [add_sub_cancel] at h₃
  constructor
  · linarith
  constructor <;> linarith

/-- A countable cover by small remainders of exact summands suffices.
The maximizing comparison is only assumed on [-1,1]. -/
theorem two_caps {ι : Type*} [Countable ι]
    (K : Set ℝ) (hk : volume K ≠ 0) (hf : ∀ t ∈ K, |t| ≤ 1/4)
    (f g : V) (P : ι → V) (m : ℝ → ℝ) (ε A : ℝ) (ha : 0 < A)
    (hs : ∀ t ∈ K, ∃ i, ‖f+t • g‖ = ‖P i‖ + ‖f+t • g-P i‖ ∧
      ‖f+t • g-P i‖ ≤ ε)
    (hu : ∀ t ∈ K, ∀ h : ℝ, |t+h| ≤ 1 →
      ‖f+(t+h) • g‖ ≤ ‖f+t • g‖+m t*h+A*h^2/2) :
    ∃ t ∈ K, ∃ R : V, ‖R-(f+t • g)‖ ≤ 7*ε ∧
      (∀ h : ℝ, |h| ≤ 1/2 → ‖R+h • g‖ ≤ ‖R‖+m t*h+A*h^2/2) ∧
      (∀ᶠ h : ℝ in 𝓝[≠] 0, ‖R+h • g‖ ≤ ‖R‖+m t*h+(A/4)*h^2/2) := by
  let S := fun i => {t : ℝ | t ∈ K ∧ ‖f+t • g‖ = ‖P i‖ + ‖f+t • g-P i‖ ∧
    ‖f+t • g-P i‖ ≤ ε}
  have hsub : K ⊆ ⋃ i, S i := by
    intro t ht
    obtain ⟨i,hi⟩ := hs t ht
    exact mem_iUnion.mpr ⟨i,ht,hi⟩
  obtain ⟨i,hi⟩ := positive_piece K S hk hsub
  obtain ⟨t,ht,hlocal⟩ := common_head (S i) hi f (P i) g (fun _ hx => hx.2.1)
  refine ⟨t,ht.1,row (f+t • g) (P i),?_,?_,?_⟩
  · rw [close]
    exact mul_le_mul_of_nonneg_left ht.2.2 (by norm_num)
  · intro h hh
    have hI : |t+h| ≤ 1 := by linarith [abs_add_le t h, hf t ht.1]
    have hbound := hu t ht.1 h hI
    rw [add_smul, ← add_assoc] at hbound
    exact outer _ _ _ _ _ _ ht.2.1 hbound
  · exact hlocal (m t) A ha fun s hts => hu t ht.1 s (by linarith [hf _ hts.1])

theorem local_budget (A : ℝ) (ha : 0 < A) :
    A/4 < A/3 ∧ (1+1/(2/3:ℝ))*(A/3) < A := by
  constructor <;> linarith

end FiniteRankC0Subspaces.CommonHead
