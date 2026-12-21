/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty

/-!
# Core definitions for finite-rank norm-attaining operators on subspaces of `c₀(Γ)`

Defines `AttainsNorm`, `IsFiniteRank`, and the Banach space `C0Space Γ = c0Submodule Γ`
inside `ℓ_∞(Γ, ℝ)` (`lp (fun _ : Γ => ℝ) ⊤`).
-/

set_option autoImplicit false

@[expose] public section

namespace FiniteRankC0Subspaces

open Filter Metric Set Topology

section Defs

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- `S` attains its norm: some `x` in the closed unit ball satisfies `‖S x‖ = ‖S‖`. -/
def AttainsNorm (S : X →L[ℝ] Y) : Prop :=
  ∃ x : X, ‖x‖ ≤ 1 ∧ ‖S x‖ = ‖S‖

/-- `T` has finite rank: its range is a finite-dimensional real subspace of `Y`. -/
def IsFiniteRank (T : X →L[ℝ] Y) : Prop :=
  FiniteDimensional ℝ (LinearMap.range (T : X →ₗ[ℝ] Y))

end Defs

/-- Closed subspace `c₀(Γ, ℝ) ⊆ ℓ_∞(Γ, ℝ)` of bounded real functions vanishing along `cofinite`. -/
noncomputable def c0Submodule (Γ : Type*) : Submodule ℝ (lp (fun _ : Γ => ℝ) ⊤) where
  carrier := {x | Tendsto (fun j : Γ => x j) cofinite (𝓝 (0 : ℝ))}
  add_mem' := fun {_ _} hx hy => add_zero (0 : ℝ) ▸ hx.add hy
  zero_mem' := tendsto_const_nhds
  smul_mem' := fun r _ hx => mul_zero r ▸ hx.const_mul r

/-- Real Banach space `c₀(Γ, ℝ)` as a subtype of `ℓ_∞(Γ, ℝ)`. -/
abbrev C0Space (Γ : Type*) : Type _ := c0Submodule Γ

theorem isClosed_c0Submodule (Γ : Type*) :
    IsClosed (c0Submodule Γ : Set (lp (fun _ : Γ => ℝ) ⊤)) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u x hu hux
  change Tendsto (fun j : Γ => x j) cofinite (𝓝 (0 : ℝ))
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_nhds.1 hux (ε / 2) (half_pos hε)).exists_forall_of_atTop
  have huxN : ‖u N - x‖ < ε / 2 := by simpa [dist_eq_norm] using hN N le_rfl
  have huN : ∀ᶠ j in cofinite, dist (u N j) 0 < ε / 2 :=
    Metric.tendsto_nhds.1 (hu N) (ε / 2) (half_pos hε)
  filter_upwards [huN] with j hj
  rw [Real.dist_eq, sub_zero] at hj ⊢
  have hdiff : |u N j - x j| < ε / 2 := by
    have h1 : ‖(u N - x) j‖ ≤ ‖u N - x‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero (u N - x) j
    change |u N j - x j| ≤ ‖u N - x‖ at h1
    exact lt_of_le_of_lt h1 huxN
  have htri : |x j| ≤ |u N j - x j| + |u N j| := by
    calc |x j| = |-(u N j - x j) + u N j| := by ring_nf
      _ ≤ |-(u N j - x j)| + |u N j| := abs_add_le _ _
      _ = |u N j - x j| + |u N j| := by rw [abs_neg]
  linarith

noncomputable instance instCompleteSpaceC0Space (Γ : Type*) : CompleteSpace (C0Space Γ) :=
  (isClosed_c0Submodule Γ).completeSpace_coe

end FiniteRankC0Subspaces
