/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FiniteRankC0Subspaces.AngularMesh
public import FiniteRankC0Subspaces.AngularPrices
public import FiniteRankC0Subspaces.BishopPhelps
public import FiniteRankC0Subspaces.Brouwer
public import FiniteRankC0Subspaces.C0Splitting
public import FiniteRankC0Subspaces.CommonHead
public import FiniteRankC0Subspaces.ContactMap
public import FiniteRankC0Subspaces.ContactMeasure
public import FiniteRankC0Subspaces.Defs
public import FiniteRankC0Subspaces.GaussianMoments
public import FiniteRankC0Subspaces.GaussianPriceField
public import FiniteRankC0Subspaces.GaussianSlopeLimit
public import FiniteRankC0Subspaces.GoodPoint
public import FiniteRankC0Subspaces.HighDimContact
public import FiniteRankC0Subspaces.KLMW313FiniteRank
public import FiniteRankC0Subspaces.KLMW313Plane
public import FiniteRankC0Subspaces.LocalDual
public import FiniteRankC0Subspaces.LocalGaussian
public import FiniteRankC0Subspaces.RangeReduction
public import FiniteRankC0Subspaces.RowNorm
public import FiniteRankC0Subspaces.SecondOrder

/-!
# Density of Finite-Rank Norm-Attaining Operators on Subspaces of `c₀(Γ)`

Standalone pure-kernel Lean 4 library resolving Kadets–López–Martín–Werner (2020) Problem 3.13
for every index set `Γ`, every closed real linear subspace `X ⊆ c₀(Γ, ℝ)`, and every real
normed/Banach target space `Y`.
-/

set_option autoImplicit false

@[expose] public section

namespace FiniteRankC0Subspaces

open Filter Topology

theorem klmw313_finiteRank_sameRange_lp {Γ X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (j : X →ₗᵢ[ℝ] lp (fun _ : Γ => ℝ) ⊤)
    (hj : ∀ x : X, Tendsto (fun γ : Γ => j x γ) cofinite (𝓝 (0 : ℝ)))
    (T : X →L[ℝ] Y) (hT : IsFiniteRank T) :
    T ∈ closure {S : X →L[ℝ] Y |
      LinearMap.range S.toLinearMap ≤ LinearMap.range T.toLinearMap ∧
      IsFiniteRank S ∧ AttainsNorm S} :=
  KLMW313FiniteRank.klmw313_finiteRank_sameRange_lp j hj T hT

theorem klmw313_finiteRank_zeroAtInfty {Γ E Y : Type}
    [TopologicalSpace Γ] [DiscreteTopology Γ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (j : E →ₗᵢ[ℝ] ZeroAtInftyContinuousMap Γ ℝ)
    (T : E →L[ℝ] Y) (hT : IsFiniteRank T) :
    T ∈ closure {S : E →L[ℝ] Y |
      LinearMap.range S.toLinearMap ≤ LinearMap.range T.toLinearMap ∧
      IsFiniteRank S ∧ AttainsNorm S} :=
  KLMW313FiniteRank.klmw313_finiteRank_zeroAtInfty Γ E Y j T hT

theorem klmw313_finiteRank_c0 {Γ E Y : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (j : E →ₗᵢ[ℝ] C0Space Γ) (T : E →L[ℝ] Y) (hT : IsFiniteRank T) :
    T ∈ closure {S : E →L[ℝ] Y |
      LinearMap.range S.toLinearMap ≤ LinearMap.range T.toLinearMap ∧
      IsFiniteRank S ∧ AttainsNorm S} :=
  KLMW313FiniteRank.klmw313_finiteRank_c0 Γ E Y j T hT

theorem klmw313_approximable_zeroAtInfty {Γ E Y : Type}
    [TopologicalSpace Γ] [DiscreteTopology Γ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (j : E →ₗᵢ[ℝ] ZeroAtInftyContinuousMap Γ ℝ)
    (T : E →L[ℝ] Y) (hT : T ∈ closure {F : E →L[ℝ] Y | IsFiniteRank F}) :
    T ∈ closure {S : E →L[ℝ] Y | IsFiniteRank S ∧ AttainsNorm S} := by
  have hsub : {F : E →L[ℝ] Y | IsFiniteRank F} ⊆
      closure {S : E →L[ℝ] Y | IsFiniteRank S ∧ AttainsNorm S} := by
    intro F hF
    exact closure_mono (fun _ h => h.2) (klmw313_finiteRank_zeroAtInfty j F hF)
  exact (closure_minimal hsub isClosed_closure) hT

theorem klmw313_euclidean_c0 (k : ℕ) {Γ E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (j : E →ₗᵢ[ℝ] C0Space Γ) (T : E →L[ℝ] EuclideanSpace ℝ (Fin k)) :
    T ∈ closure {S : E →L[ℝ] EuclideanSpace ℝ (Fin k) | AttainsNorm S} :=
  KLMW313FiniteRank.klmw313_euclidean_c0 k Γ E j T

theorem klmw313_plane_lp {Γ X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (j : X →ₗᵢ[ℝ] lp (fun _ : Γ => ℝ) ⊤)
    (hj : ∀ x : X, Tendsto (fun γ : Γ => j x γ) cofinite (𝓝 (0 : ℝ)))
    (T : X →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
    T ∈ closure {S : X →L[ℝ] EuclideanSpace ℝ (Fin 2) | AttainsNorm S} :=
  KLMW313Plane.klmw313_plane_lp j hj T

end FiniteRankC0Subspaces
