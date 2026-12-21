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
set_option autoImplicit false
@[expose] public section
namespace FiniteRankC0Subspaces
open Filter Topology

/-- `S` attains its norm: some `x` in the closed unit ball satisfies `‖S x‖ = ‖S‖`. -/
def AttainsNorm {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (S : X →L[ℝ] Y) : Prop :=
  ∃ x : X, ‖x‖ ≤ 1 ∧ ‖S x‖ = ‖S‖
/-- `T` has finite rank: its range is a finite-dimensional real subspace of `Y`. -/
def IsFiniteRank {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (T : X →L[ℝ] Y) : Prop :=
  FiniteDimensional ℝ (LinearMap.range (T : X →ₗ[ℝ] Y))
/-- Closed subspace `c₀(Γ, ℝ) ⊆ ℓ_∞(Γ, ℝ)` of bounded real functions vanishing along `cofinite`. -/
noncomputable def c0Submodule (Γ : Type*) : Submodule ℝ (lp (fun _ : Γ => ℝ) ⊤) where
  carrier := {x | Tendsto (fun j : Γ => x j) cofinite (𝓝 (0 : ℝ))}
  add_mem' := fun {_ _} hx hy => add_zero (0 : ℝ) ▸ hx.add hy
  zero_mem' := tendsto_const_nhds
  smul_mem' := fun r _ hx => mul_zero r ▸ hx.const_mul r
/-- Real Banach space `c₀(Γ, ℝ)` as a subtype of `ℓ_∞(Γ, ℝ)`. -/
abbrev C0Space (Γ : Type*) : Type _ := c0Submodule Γ

theorem klmw313_finiteRank_sameRange_lp {Γ X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (j : X →ₗᵢ[ℝ] lp (fun _ : Γ => ℝ) ⊤)
    (hj : ∀ x : X, Tendsto (fun γ : Γ => j x γ) cofinite (𝓝 (0 : ℝ)))
    (T : X →L[ℝ] Y) (hT : IsFiniteRank T) :
    T ∈ closure {S : X →L[ℝ] Y | LinearMap.range S.toLinearMap ≤ LinearMap.range T.toLinearMap ∧
      IsFiniteRank S ∧ AttainsNorm S} := by sorry

theorem klmw313_finiteRank_zeroAtInfty {Γ E Y : Type} [TopologicalSpace Γ] [DiscreteTopology Γ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (j : E →ₗᵢ[ℝ] ZeroAtInftyContinuousMap Γ ℝ) (T : E →L[ℝ] Y) (hT : IsFiniteRank T) :
    T ∈ closure {S : E →L[ℝ] Y | LinearMap.range S.toLinearMap ≤ LinearMap.range T.toLinearMap ∧
      IsFiniteRank S ∧ AttainsNorm S} := by sorry

theorem klmw313_finiteRank_c0 {Γ E Y : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (j : E →ₗᵢ[ℝ] C0Space Γ) (T : E →L[ℝ] Y) (hT : IsFiniteRank T) :
    T ∈ closure {S : E →L[ℝ] Y | LinearMap.range S.toLinearMap ≤ LinearMap.range T.toLinearMap ∧
      IsFiniteRank S ∧ AttainsNorm S} := by sorry

theorem klmw313_approximable_zeroAtInfty {Γ E Y : Type} [TopologicalSpace Γ] [DiscreteTopology Γ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (j : E →ₗᵢ[ℝ] ZeroAtInftyContinuousMap Γ ℝ) (T : E →L[ℝ] Y)
    (hT : T ∈ closure {F : E →L[ℝ] Y | IsFiniteRank F}) :
    T ∈ closure {S : E →L[ℝ] Y | IsFiniteRank S ∧ AttainsNorm S} := by sorry

theorem klmw313_euclidean_c0 (k : ℕ) {Γ E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (j : E →ₗᵢ[ℝ] C0Space Γ) (T : E →L[ℝ] EuclideanSpace ℝ (Fin k)) :
    T ∈ closure {S : E →L[ℝ] EuclideanSpace ℝ (Fin k) | AttainsNorm S} := by sorry

theorem klmw313_plane_lp {Γ X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (j : X →ₗᵢ[ℝ] lp (fun _ : Γ => ℝ) ⊤)
    (hj : ∀ x : X, Tendsto (fun γ : Γ => j x γ) cofinite (𝓝 (0 : ℝ)))
    (T : X →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
    T ∈ closure {S : X →L[ℝ] EuclideanSpace ℝ (Fin 2) | AttainsNorm S} := by sorry

end FiniteRankC0Subspaces
