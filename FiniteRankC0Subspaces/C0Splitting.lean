/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FiniteRankC0Subspaces.Defs
public import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Group.Submodule
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Splitting, bidual normer distance, finite head, and attainment (the core construction)

Formalizes Section 2 of the formal proof manuscript (Shadow-UPHELD `df9a0feb4`)
for any index set `Γ` (countable or uncountable) and any real Banach space `X` embedded linearly
isometrically into `c₀(Γ, ℝ)` (`j : X →ₗᵢ[ℝ] lp (fun _ : Γ => ℝ) ⊤` vanishing along `cofinite`):

* `exists_l1_lift`: every `φ : X →L[ℝ] ℝ` lifts to a summable `u : Γ → ℝ` with
  `∑' γ, |u γ| = ‖φ‖` and `φ x = ∑' γ, u γ * j x γ`.
* `uniform_splitting` (the core construction (3)`): for any affine line `L t = f + t • g` and `ε > 0`,
  there is a finite-dimensional `E : Submodule ℝ X` such that `‖L t‖ + ‖p‖ - ε ≤ ‖L t + p‖`
  uniformly for `t ∈ [-1, 1]` and `p ∈ E⊥` with `‖p‖ ≤ 4`.
* `exists_bidual_normer_dist_le`: any `R : X →L[ℝ] ℝ` obeying the `δ`-variational bound
  `‖R‖ ≤ ‖R + q‖ + δ ‖q‖` for all `q ∈ E⊥` admits `z ∈ B_{X**}` and `e ∈ E` with `z R = ‖R‖`
  and `|z φ - φ e| ≤ δ ‖φ‖` for all `φ ∈ X*`.
* `exists_finite_head_and_attains` (the core construction (5)` + attainment): for finite-dimensional `E`
  and `0 < δ < 1`, there is a single finite `J : Finset Γ` such that every `R` with a bidual
  normer at distance `≤ δ` from `E` lies in `span {e_γ^* ∘ j | γ ∈ J}` and attains its norm
  on `B_X` (proved via direct `ℓ¹` head/tail bounds and finite-dimensional Hahn–Banach
  separation, bypassing double-adjoint `ℓ_∞(Γ)` embeddings and weak*-Goldstine).

-/

@[expose] public section

open Filter Metric Set Topology
open FiniteRankC0Subspaces

namespace FiniteRankC0Subspaces.C0Splitting

/-! ### Part 1: Coordinate subspace `c₀(Γ, ℝ)` and `ℓ¹` dual lifts -/

/-- Closed subspace `c₀(Γ, ℝ) ⊆ ℓ_∞(Γ, ℝ)` of bounded real functions vanishing along `cofinite`. -/
noncomputable def c0Sub (Γ : Type*) : Submodule ℝ (lp (fun _ : Γ => ℝ) ⊤) where
  carrier := {x | Tendsto (fun γ : Γ => x γ) cofinite (𝓝 (0 : ℝ))}
  add_mem' := fun {x y} hx hy => by
    change Tendsto (fun γ : Γ => x γ + y γ) cofinite (𝓝 (0 : ℝ))
    simpa only [add_zero] using hx.add hy
  zero_mem' := tendsto_const_nhds
  smul_mem' := fun r x hx => by
    change Tendsto (fun γ : Γ => r * x γ) cofinite (𝓝 (0 : ℝ))
    simpa only [mul_zero] using hx.const_mul r

/-- Standard basis vector `e_γ ∈ c₀(Γ, ℝ)`. -/
noncomputable def c0Single {Γ : Type*} [DecidableEq Γ] (γ : Γ) : c0Sub Γ :=
  ⟨⟨fun i => if i = γ then (1 : ℝ) else 0,
      memℓp_infty ⟨1, by rintro _ ⟨i, rfl⟩; dsimp; split_ifs <;> norm_num⟩⟩,
    (tendsto_const_nhds (x := (0 : ℝ))).congr' (Filter.eventually_cofinite.2
      ((Set.finite_singleton γ).subset fun i hi => by
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff] at hi ⊢
        by_contra hne; exact hi (ite_eq_right hne).symm))⟩

theorem c0Single_apply {Γ : Type*} [DecidableEq Γ] (γ i : Γ) :
    (c0Single γ).1 i = if i = γ then 1 else 0 := rfl

/-- Coordinate evaluation functional `e_γ^* : c₀(Γ, ℝ) →L[ℝ] ℝ` (norm `≤ 1`). -/
noncomputable def c0Coord {Γ : Type*} (γ : Γ) : c0Sub Γ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun x => x.1 γ
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 fun x => by
      rw [one_mul]
      exact lp.norm_apply_le_norm ENNReal.top_ne_zero x.1 γ

@[simp]
theorem c0Coord_apply {Γ : Type*} (γ : Γ) (x : c0Sub Γ) : c0Coord γ x = x.1 γ := rfl

theorem c0Sub_norm_coord_le {Γ : Type*} (x : c0Sub Γ) (γ : Γ) : |x.1 γ| ≤ ‖x‖ := by
  simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero x.1 γ

theorem c0Sub_norm_le {Γ : Type*} {x : c0Sub Γ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ γ : Γ, |x.1 γ| ≤ c) : ‖x‖ ≤ c :=
  lp.norm_le_of_forall_le hc fun γ => by simpa [Real.norm_eq_abs] using h γ

theorem c0Sub_finset_sum_apply {Γ : Type*} [DecidableEq Γ] (F : Finset Γ) (a : Γ → ℝ) (i : Γ) :
    (∑ γ ∈ F, a γ • c0Single γ).1 i = if i ∈ F then a i else 0 := by
  induction F using Finset.induction_on with
  | empty => simp
  | insert γ₀ s hγ₀ ih =>
    rw [Finset.sum_insert hγ₀]
    change a γ₀ * (c0Single γ₀).1 i + (∑ γ ∈ s, a γ • c0Single γ).1 i = _
    rw [ih, c0Single_apply]
    by_cases hi : i = γ₀
    · subst hi; simp [hγ₀]
    · simp [hi]

theorem c0Sub_norm_finset_sum_le {Γ : Type*} [DecidableEq Γ] (F : Finset Γ) (a : Γ → ℝ)
    {c : ℝ} (hc : 0 ≤ c) (ha : ∀ γ ∈ F, |a γ| ≤ c) :
    ‖∑ γ ∈ F, a γ • c0Single γ‖ ≤ c := by
  refine c0Sub_norm_le hc fun i => ?_
  rw [c0Sub_finset_sum_apply]
  split_ifs with hi
  · exact ha i hi
  · simpa using hc

/-- Every `x ∈ c₀(Γ, ℝ)` is approximated arbitrarily closely by its finite coordinate truncations. -/
theorem c0Sub_trunc_tendsto {Γ : Type*} [DecidableEq Γ] (x : c0Sub Γ) :
    Tendsto (fun F : Finset Γ => ∑ γ ∈ F, x.1 γ • c0Single γ) atTop (𝓝 x) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hfin : {γ : Γ | ¬ dist (x.1 γ) 0 < ε / 2}.Finite :=
    Filter.eventually_cofinite.1 (Metric.tendsto_nhds.1 x.2 (ε / 2) (half_pos hε))
  refine Filter.eventually_atTop.2 ⟨hfin.toFinset, fun F hF => ?_⟩
  rw [dist_eq_norm]
  have hle : ‖(∑ γ ∈ F, x.1 γ • c0Single γ) - x‖ ≤ ε / 2 := by
    refine c0Sub_norm_le (half_pos hε).le fun i => ?_
    change |(∑ γ ∈ F, x.1 γ • c0Single γ).1 i - x.1 i| ≤ ε / 2
    rw [c0Sub_finset_sum_apply]
    by_cases hi : i ∈ F
    · simp [hi, (half_pos hε).le]
    · simp only [hi, ↓reduceIte, zero_sub, abs_neg]
      have hnot : i ∉ hfin.toFinset := fun h => hi (hF h)
      have hlt : dist (x.1 i) 0 < ε / 2 := by
        by_contra hc
        exact hnot (hfin.mem_toFinset.2 hc)
      simpa [Real.dist_eq] using hlt.le
  linarith

/-- Every `Φ : c₀(Γ, ℝ) →L[ℝ] ℝ` is represented isometrically by its `ℓ¹` coefficients
`u γ = Φ (c0Single γ)`. -/
theorem c0Sub_dual_l1 {Γ : Type*} [DecidableEq Γ] (Φ : c0Sub Γ →L[ℝ] ℝ) :
    Summable (fun γ : Γ => |Φ (c0Single γ)|) ∧
    (∑' γ : Γ, |Φ (c0Single γ)|) = ‖Φ‖ ∧
    ∀ x : c0Sub Γ, Φ x = ∑' γ : Γ, Φ (c0Single γ) * x.1 γ := by
  let u : Γ → ℝ := fun γ => Φ (c0Single γ)
  have hfin_le : ∀ F : Finset Γ, ∑ γ ∈ F, |u γ| ≤ ‖Φ‖ := by
    intro F
    let sgn : Γ → ℝ := fun γ => if 0 ≤ u γ then 1 else -1
    have hsgn_abs : ∀ γ ∈ F, |sgn γ| ≤ 1 := fun γ _ => by
      dsimp only [sgn]; split_ifs <;> norm_num
    let v : c0Sub Γ := ∑ γ ∈ F, sgn γ • c0Single γ
    have hv_norm : ‖v‖ ≤ 1 := c0Sub_norm_finset_sum_le F sgn zero_le_one hsgn_abs
    have hv_eval : Φ v = ∑ γ ∈ F, |u γ| := by
      simp only [v, map_sum, map_smul, smul_eq_mul]
      refine Finset.sum_congr rfl fun γ _ => ?_
      dsimp only [sgn, u]
      split_ifs with h
      · rw [one_mul, abs_of_nonneg h]
      · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]
    calc ∑ γ ∈ F, |u γ| = Φ v := hv_eval.symm
      _ ≤ |Φ v| := le_abs_self _
      _ = ‖Φ v‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖Φ‖ * ‖v‖ := Φ.le_opNorm v
      _ ≤ ‖Φ‖ * 1 := mul_le_mul_of_nonneg_left hv_norm (norm_nonneg Φ)
      _ = ‖Φ‖ := mul_one _
  have hsum : Summable (fun γ : Γ => |u γ|) :=
    summable_of_sum_le (fun γ => abs_nonneg _) hfin_le
  have htsum_le : ∑' γ : Γ, |u γ| ≤ ‖Φ‖ := hsum.tsum_le_of_sum_le hfin_le
  have heval : ∀ x : c0Sub Γ, Φ x = ∑' γ : Γ, u γ * x.1 γ := by
    intro x
    have hprod_sum : Summable (fun γ : Γ => u γ * x.1 γ) := by
      refine Summable.of_norm_bounded (g := fun γ => |u γ| * ‖x‖) (hsum.mul_right ‖x‖) fun γ => ?_
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (c0Sub_norm_coord_le x γ) (abs_nonneg _)
    have h1 : Tendsto (fun F : Finset Γ => Φ (∑ γ ∈ F, x.1 γ • c0Single γ)) atTop (𝓝 (Φ x)) :=
      Φ.continuous.tendsto x |>.comp (c0Sub_trunc_tendsto x)
    have heq : (fun F : Finset Γ => Φ (∑ γ ∈ F, x.1 γ • c0Single γ)) =
        (fun F : Finset Γ => ∑ γ ∈ F, u γ * x.1 γ) := by
      ext F
      simp only [map_sum, map_smul, smul_eq_mul, u]
      refine Finset.sum_congr rfl fun γ _ => mul_comm _ _
    rw [heq] at h1
    exact tendsto_nhds_unique h1 hprod_sum.hasSum
  have hnorm_le : ‖Φ‖ ≤ ∑' γ : Γ, |u γ| := by
    refine ContinuousLinearMap.opNorm_le_bound _ (tsum_nonneg fun _ => abs_nonneg _) fun x => ?_
    rw [heval x, Real.norm_eq_abs]
    have hprod_sum : Summable (fun γ : Γ => u γ * x.1 γ) := by
      refine Summable.of_norm_bounded (g := fun γ => |u γ| * ‖x‖) (hsum.mul_right ‖x‖) fun γ => ?_
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (c0Sub_norm_coord_le x γ) (abs_nonneg _)
    calc |∑' γ : Γ, u γ * x.1 γ| = ‖∑' γ : Γ, u γ * x.1 γ‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' γ : Γ, ‖u γ * x.1 γ‖ := norm_tsum_le_tsum_norm hprod_sum.norm
      _ ≤ ∑' γ : Γ, |u γ| * ‖x‖ := by
          refine hprod_sum.norm.tsum_le_tsum (fun γ => ?_) (hsum.mul_right ‖x‖)
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_left (c0Sub_norm_coord_le x γ) (abs_nonneg _)
      _ = (∑' γ : Γ, |u γ|) * ‖x‖ := tsum_mul_right
  exact ⟨hsum, le_antisymm htsum_le hnorm_le, heval⟩

/-- Construct a `c0Sub Γ →L[ℝ] ℝ` functional from summable `ℓ¹` coefficients `u : Γ → ℝ`. -/
noncomputable def l1Dual {Γ : Type*} (u : Γ → ℝ) (hu : Summable (fun γ => |u γ|)) :
    c0Sub Γ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun x => ∑' γ : Γ, u γ * x.1 γ
      map_add' := fun x y => by
        have hx : Summable (fun γ => u γ * x.1 γ) :=
          Summable.of_norm_bounded (g := fun γ => |u γ| * ‖x‖) (hu.mul_right ‖x‖) fun γ => by
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul_of_nonneg_left (c0Sub_norm_coord_le x γ) (abs_nonneg _)
        have hy : Summable (fun γ => u γ * y.1 γ) :=
          Summable.of_norm_bounded (g := fun γ => |u γ| * ‖y‖) (hu.mul_right ‖y‖) fun γ => by
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul_of_nonneg_left (c0Sub_norm_coord_le y γ) (abs_nonneg _)
        simp only [← hx.tsum_add hy]
        congr 1; ext γ; change u γ * (x.1 γ + y.1 γ) = _; ring
      map_smul' := fun r x => by
        simp only [RingHom.id_apply, smul_eq_mul, ← tsum_mul_left]
        congr 1; ext γ; change u γ * (r * x.1 γ) = _; ring }
    (∑' γ : Γ, |u γ|) fun x => by
      have hx : Summable (fun γ => u γ * x.1 γ) :=
        Summable.of_norm_bounded (g := fun γ => |u γ| * ‖x‖) (hu.mul_right ‖x‖) fun γ => by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_left (c0Sub_norm_coord_le x γ) (abs_nonneg _)
      calc ‖∑' γ : Γ, u γ * x.1 γ‖ ≤ ∑' γ : Γ, ‖u γ * x.1 γ‖ := norm_tsum_le_tsum_norm hx.norm
        _ ≤ ∑' γ : Γ, |u γ| * ‖x‖ := hx.norm.tsum_le_tsum (fun γ => by
              rw [Real.norm_eq_abs, abs_mul]
              exact mul_le_mul_of_nonneg_left (c0Sub_norm_coord_le x γ) (abs_nonneg _))
            (hu.mul_right ‖x‖)
        _ = (∑' γ : Γ, |u γ|) * ‖x‖ := tsum_mul_right

theorem l1Dual_norm_le {Γ : Type*} (u : Γ → ℝ) (hu : Summable (fun γ => |u γ|)) :
    ‖l1Dual u hu‖ ≤ ∑' γ : Γ, |u γ| :=
  LinearMap.mkContinuous_norm_le _ (tsum_nonneg fun _ => abs_nonneg _) _

/-- Given a linear isometry `j : X →ₗᵢ[ℝ] lp (fun _ : Γ => ℝ) ⊤` vanishing along `cofinite`,
package it as a linear isometry into `c0Sub Γ`. -/
noncomputable def toC0Sub {Γ X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (j : X →ₗᵢ[ℝ] lp (fun _ : Γ => ℝ) ⊤)
    (hj : ∀ x : X, Tendsto (fun γ : Γ => j x γ) cofinite (𝓝 (0 : ℝ))) :
    X →ₗᵢ[ℝ] c0Sub Γ where
  toFun x := ⟨j x, hj x⟩
  map_add' x y := Subtype.ext (j.map_add x y)
  map_smul' r x := Subtype.ext (j.map_smul r x)
  norm_map' x := j.norm_map x

/-- Hahn–Banach lift of any `φ : X →L[ℝ] ℝ` to `Φ : c0Sub Γ →L[ℝ] ℝ` with `‖Φ‖ = ‖φ‖`. -/
theorem exists_c0Sub_lift {Γ X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (j : X →ₗᵢ[ℝ] lp (fun _ : Γ => ℝ) ⊤)
    (hj : ∀ x : X, Tendsto (fun γ : Γ => j x γ) cofinite (𝓝 (0 : ℝ)))
    (φ : X →L[ℝ] ℝ) :
    ∃ Φ : c0Sub Γ →L[ℝ] ℝ, (∀ x : X, Φ (toC0Sub j hj x) = φ x) ∧ ‖Φ‖ = ‖φ‖ := by
  let R : Subspace ℝ (lp (fun _ : Γ => ℝ) ⊤) := LinearMap.range j.toLinearMap
  let e : X ≃ₗᵢ[ℝ] R := j.equivRange
  let ψ : StrongDual ℝ R := φ.comp e.symm.toLinearIsometry.toContinuousLinearMap
  have hψ_norm : ‖ψ‖ = ‖φ‖ := by
    apply le_antisymm
    · exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg φ) fun y => by
        simpa [ψ, e.symm.norm_map] using φ.le_opNorm (e.symm y)
    · exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg ψ) fun x => by
        have h := ψ.le_opNorm (e x)
        simpa [ψ, e.symm_apply_apply, e.norm_map] using h
  obtain ⟨Φ_lp, hΦ_ext, hΦ_norm⟩ := exists_extension_norm_eq R ψ
  let Φ : c0Sub Γ →L[ℝ] ℝ := Φ_lp.comp (c0Sub Γ).subtypeL
  have hΦ_on_X : ∀ x : X, Φ (toC0Sub j hj x) = φ x := fun x => by
    have hx : Φ_lp (e x : lp (fun _ : Γ => ℝ) ⊤) = ψ (e x) := hΦ_ext (e x)
    have hcoe : ((e x : R) : lp (fun _ : Γ => ℝ) ⊤) = j x := rfl
    change Φ_lp (j x) = φ x
    rw [← hcoe, hx]
    change φ (e.symm (e x)) = φ x
    rw [e.symm_apply_apply]
  have hΦ_le : ‖Φ‖ ≤ ‖φ‖ := by
    calc ‖Φ‖ ≤ ‖Φ_lp‖ * ‖(c0Sub Γ).subtypeL‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖Φ_lp‖ * 1 := mul_le_mul_of_nonneg_left (Submodule.norm_subtypeL_le _) (norm_nonneg _)
      _ = ‖φ‖ := by rw [mul_one, hΦ_norm, hψ_norm]
  have hφ_le : ‖φ‖ ≤ ‖Φ‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg Φ) fun x => ?_
    rw [← hΦ_on_X x]
    calc ‖Φ (toC0Sub j hj x)‖ ≤ ‖Φ‖ * ‖toC0Sub j hj x‖ := Φ.le_opNorm _
      _ = ‖Φ‖ * ‖x‖ := by rw [(toC0Sub j hj).norm_map]
  exact ⟨Φ, hΦ_on_X, le_antisymm hΦ_le hφ_le⟩

/-- Every `φ : X →L[ℝ] ℝ` lifts to a summable `u : Γ → ℝ` with `∑' γ, |u γ| = ‖φ‖` and
`φ x = ∑' γ, u γ * j x γ`. -/
theorem exists_l1_lift {Γ X : Type*} [DecidableEq Γ] [NormedAddCommGroup X] [NormedSpace ℝ X]
    (j : X →ₗᵢ[ℝ] lp (fun _ : Γ => ℝ) ⊤)
    (hj : ∀ x : X, Tendsto (fun γ : Γ => j x γ) cofinite (𝓝 (0 : ℝ)))
    (φ : X →L[ℝ] ℝ) :
    ∃ u : Γ → ℝ, Summable (fun γ => |u γ|) ∧ (∑' γ, |u γ|) = ‖φ‖ ∧
      ∀ x : X, φ x = ∑' γ, u γ * j x γ := by
  obtain ⟨Φ, hΦ_ext, hΦ_norm⟩ := exists_c0Sub_lift j hj φ
  obtain ⟨hsum, htsum, heval⟩ := c0Sub_dual_l1 Φ
  refine ⟨fun γ => Φ (c0Single γ), hsum, htsum.trans hΦ_norm, fun x => ?_⟩
  rw [← hΦ_ext x]
  exact heval (toC0Sub j hj x)

/-! ### Part 2: Uniform `ℓ¹`-splitting along finite-dimensional exhaustions (the core construction (3)`) -/

/-- Banach–Alaoglu formulated directly with `‖·‖ ≤ M` (avoiding `closedBall` instance diamonds
when `Y` is a concrete `Submodule` of `lp ... ⊤`). -/
theorem weakDual_isCompact_norm_le {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (M : ℝ) :
    IsCompact {w : WeakDual ℝ Y | ‖WeakDual.toStrongDual w‖ ≤ M} := by
  have heq : {w : WeakDual ℝ Y | ‖WeakDual.toStrongDual w‖ ≤ M} =
      WeakDual.toStrongDual ⁻¹' closedBall (0 : StrongDual ℝ Y) M := by
    ext w; simp
  rw [heq]
  exact WeakDual.isCompact_closedBall (0 : StrongDual ℝ Y) M

/-- **the core construction (3)` (uniform splitting along finite-dimensional subspaces):**
For any `f, g : X →L[ℝ] ℝ` and `ε > 0`, there is a finite-dimensional subspace
`E : Submodule ℝ X` such that for all `t ∈ [-1, 1]` and all `p : X →L[ℝ] ℝ` annihilating `E`
with `‖p‖ ≤ 4`, `‖f + t • g‖ + ‖p‖ - ε ≤ ‖f + t • g + p‖`. -/
theorem uniform_splitting {Γ X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (j : X →ₗᵢ[ℝ] lp (fun _ : Γ => ℝ) ⊤)
    (hj : ∀ x : X, Tendsto (fun γ : Γ => j x γ) cofinite (𝓝 (0 : ℝ)))
    (f g : X →L[ℝ] ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ E : Submodule ℝ X, FiniteDimensional ℝ E ∧
      ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ p : X →L[ℝ] ℝ,
        (∀ x ∈ E, p x = 0) → ‖p‖ ≤ 4 →
        ‖f + t • g‖ + ‖p‖ - ε ≤ ‖f + t • g + p‖ := by
  classical
  by_contra hfail
  push Not at hfail
  let Fd := {E : Submodule ℝ X // FiniteDimensional ℝ E}
  let : SemilatticeSup Fd :=
    { sup := fun A B =>
        have := A.2
        have := B.2
        ⟨A.1 ⊔ B.1, Submodule.finiteDimensional_sup A.1 B.1⟩
      le_sup_left := fun A B => le_sup_left (a := A.1) (b := B.1)
      le_sup_right := fun A B => le_sup_right (a := A.1) (b := B.1)
      sup_le := fun A B C h1 h2 => show A.1 ⊔ B.1 ≤ C.1 from sup_le h1 h2 }
  have : Nonempty Fd := ⟨⟨⊥, inferInstance⟩⟩
  have hpick : ∀ E : Fd, ∃ t ∈ Set.Icc (-1 : ℝ) 1, ∃ p : X →L[ℝ] ℝ,
      (∀ x ∈ E.1, p x = 0) ∧ ‖p‖ ≤ 4 ∧ ‖f + t • g + p‖ < ‖f + t • g‖ + ‖p‖ - ε :=
    fun E => hfail E.1 E.2
  choose t_of ht_mem p_of hp_ann hp_norm hbad using hpick
  -- Norm-preserving Hahn–Banach lifts of `f + t_E • g + p_E` to `c0Sub Γ`
  have hlift : ∀ E : Fd, ∃ Φ : c0Sub Γ →L[ℝ] ℝ,
      (∀ x : X, Φ (toC0Sub j hj x) = (f + t_of E • g + p_of E) x) ∧
      ‖Φ‖ = ‖f + t_of E • g + p_of E‖ :=
    fun E => exists_c0Sub_lift j hj (f + t_of E • g + p_of E)
  choose Φ_of hΦ_ext hΦ_norm using hlift
  let M : ℝ := ‖f‖ + ‖g‖ + 4
  have hΦ_le : ∀ E : Fd, ‖Φ_of E‖ ≤ M := by
    intro E
    rw [hΦ_norm E]
    have ht1 : |t_of E| ≤ 1 := abs_le.mpr (ht_mem E)
    calc ‖f + t_of E • g + p_of E‖
        ≤ ‖f + t_of E • g‖ + ‖p_of E‖ := norm_add_le _ _
      _ ≤ (‖f‖ + ‖t_of E • g‖) + 4 := add_le_add (norm_add_le _ _) (hp_norm E)
      _ = ‖f‖ + |t_of E| * ‖g‖ + 4 := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ‖f‖ + 1 * ‖g‖ + 4 := by gcongr
      _ = M := by simp [M]
  -- Compactness of `[-1, 1] × {w | ‖w‖ ≤ M}` gives a cluster point `(t₀, Φ₀)` along `atTop`
  let K : Set (ℝ × WeakDual ℝ (c0Sub Γ)) :=
    Set.Icc (-1 : ℝ) 1 ×ˢ {w : WeakDual ℝ (c0Sub Γ) | ‖WeakDual.toStrongDual w‖ ≤ M}
  have hK_comp : IsCompact K :=
    isCompact_Icc.prod (weakDual_isCompact_norm_le (Y := c0Sub Γ) M)
  let seq : Fd → ℝ × WeakDual ℝ (c0Sub Γ) :=
    fun E => (t_of E, StrongDual.toWeakDual (Φ_of E))
  have hseq_mem : ∀ E : Fd, seq E ∈ K := fun E => ⟨ht_mem E, hΦ_le E⟩
  obtain ⟨⟨t₀, w₀⟩, hw₀K, hclust⟩ :=
    hK_comp.exists_clusterPt (f := Filter.map seq atTop)
      (le_principal_iff.mpr (Filter.eventually_map.mpr (Eventually.of_forall hseq_mem)))
  let Φ₀ : c0Sub Γ →L[ℝ] ℝ := WeakDual.toStrongDual w₀
  -- On `X`, `Φ₀ ∘ toC0Sub = f + t₀ • g`
  have hΦ₀_eq : ∀ x : X, Φ₀ (toC0Sub j hj x) = (f + t₀ • g) x := by
    intro x
    by_contra hne
    set δx : ℝ := |Φ₀ (toC0Sub j hj x) - (f + t₀ • g) x|
    have hδx : 0 < δx := abs_pos.mpr (sub_ne_zero.mpr hne)
    let Ex : Fd := ⟨Submodule.span ℝ {x}, inferInstance⟩
    let U : Set (ℝ × WeakDual ℝ (c0Sub Γ)) :=
      {q | |q.1 - t₀| * (‖g x‖ + 1) < δx / 2 ∧
        |WeakDual.toStrongDual q.2 (toC0Sub j hj x) - Φ₀ (toC0Sub j hj x)| < δx / 2}
    have hU_nhds : U ∈ 𝓝 (t₀, w₀) := by
      have h1 : {q : ℝ × WeakDual ℝ (c0Sub Γ) | |q.1 - t₀| * (‖g x‖ + 1) < δx / 2} ∈ 𝓝 (t₀, w₀) := by
        have hc : Continuous (fun q : ℝ × WeakDual ℝ (c0Sub Γ) => |q.1 - t₀| * (‖g x‖ + 1)) :=
          ((continuous_fst.sub continuous_const).abs).mul continuous_const
        exact hc.continuousAt.preimage_mem_nhds (Iio_mem_nhds (by simp; linarith))
      have h2 : {q : ℝ × WeakDual ℝ (c0Sub Γ) |
          |WeakDual.toStrongDual q.2 (toC0Sub j hj x) - Φ₀ (toC0Sub j hj x)| < δx / 2} ∈
          𝓝 (t₀, w₀) := by
        have hc : Continuous (fun q : ℝ × WeakDual ℝ (c0Sub Γ) =>
            |WeakDual.toStrongDual q.2 (toC0Sub j hj x) - Φ₀ (toC0Sub j hj x)|) :=
          ((WeakDual.eval_continuous (toC0Sub j hj x)).comp continuous_snd |>.sub
            continuous_const).abs
        exact hc.continuousAt.preimage_mem_nhds (Iio_mem_nhds (by simp [Φ₀]; linarith))
      exact Filter.inter_mem h1 h2
    have hfreq : ∃ E : Fd, Ex ≤ E ∧ seq E ∈ U := by
      have hne_f : (𝓝 (t₀, w₀) ⊓ Filter.map seq atTop).NeBot := hclust
      have hmem : (U ∩ (seq '' Set.Ici Ex)) ∈ 𝓝 (t₀, w₀) ⊓ Filter.map seq atTop :=
        Filter.inter_mem_inf hU_nhds
          (Filter.mem_map.mpr (Filter.eventually_atTop.mpr ⟨Ex, fun E hE => ⟨E, hE, rfl⟩⟩))
      obtain ⟨_, hqU, ⟨E, hExE, rfl⟩⟩ := hne_f.nonempty_of_mem hmem
      exact ⟨E, hExE, hqU⟩
    obtain ⟨E, hExE, h1, h2⟩ := hfreq
    have hpx : p_of E x = 0 := hp_ann E x (hExE (Submodule.subset_span (Set.mem_singleton x)))
    have hev : Φ_of E (toC0Sub j hj x) = (f + t_of E • g) x := by
      rw [hΦ_ext E x]
      simp [hpx]
    have hdiff : |(f + t_of E • g) x - (f + t₀ • g) x| < δx / 2 := by
      have hrw : (f + t_of E • g) x - (f + t₀ • g) x = (t_of E - t₀) * g x := by
        simp; ring
      rw [hrw, abs_mul]
      calc |t_of E - t₀| * |g x| ≤ |t_of E - t₀| * (‖g x‖ + 1) := by
            gcongr; rw [Real.norm_eq_abs]; linarith
        _ < δx / 2 := h1
    have h2' : |(f + t_of E • g) x - Φ₀ (toC0Sub j hj x)| < δx / 2 := by
      simpa [seq, hev] using h2
    have htri : δx ≤ |(f + t_of E • g) x - Φ₀ (toC0Sub j hj x)| +
        |(f + t_of E • g) x - (f + t₀ • g) x| := by
      dsimp only [δx]
      rw [abs_sub_comm ((f + t_of E • g) x) (Φ₀ (toC0Sub j hj x))]
      exact abs_sub_le (Φ₀ (toC0Sub j hj x)) ((f + t_of E • g) x) ((f + t₀ • g) x)
    linarith
  -- Truncate `Φ₀`'s `ℓ¹` representation to a finite set `F` with tail `< ε / 8`
  obtain ⟨hsum0, htsum0, _⟩ := c0Sub_dual_l1 Φ₀
  have htail : ∃ F : Finset Γ, (∑' γ : Γ, |Φ₀ (c0Single γ)|) -
      ∑ γ ∈ F, |Φ₀ (c0Single γ)| < ε / 8 := by
    have htend : Tendsto (fun s : Finset Γ => ∑ γ ∈ s, |Φ₀ (c0Single γ)|) atTop
        (𝓝 (∑' γ : Γ, |Φ₀ (c0Single γ)|)) := hsum0.hasSum
    rw [Metric.tendsto_nhds] at htend
    obtain ⟨F, hF⟩ := (htend (ε / 8) (by linarith)).exists_forall_of_atTop
    refine ⟨F, ?_⟩
    have hdist := hF F le_rfl
    rw [Real.dist_eq, abs_sub_comm] at hdist
    exact (le_abs_self _).trans_lt hdist
  obtain ⟨F, hF_tail⟩ := htail
  -- Pick `E` in the cluster-point neighborhood matching `t₀` and `Φ₀` on `F`
  let δc : ℝ := ε / (8 * ((F.card : ℝ) + 1))
  have hF1_pos : (0 : ℝ) < (F.card : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) F.card]
  have hδc : 0 < δc := div_pos hε (mul_pos (by norm_num) hF1_pos)
  let V : Set (ℝ × WeakDual ℝ (c0Sub Γ)) :=
    {q | |q.1 - t₀| * (‖g‖ + 1) < ε / 8 ∧
      ∀ γ ∈ F, |WeakDual.toStrongDual q.2 (c0Single γ) - Φ₀ (c0Single γ)| < δc}
  have hV_nhds : V ∈ 𝓝 (t₀, w₀) := by
    have h1 : {q : ℝ × WeakDual ℝ (c0Sub Γ) | |q.1 - t₀| * (‖g‖ + 1) < ε / 8} ∈ 𝓝 (t₀, w₀) := by
      have hc : Continuous (fun q : ℝ × WeakDual ℝ (c0Sub Γ) => |q.1 - t₀| * (‖g‖ + 1)) :=
        ((continuous_fst.sub continuous_const).abs).mul continuous_const
      exact hc.continuousAt.preimage_mem_nhds
        (Iio_mem_nhds (by simp only [sub_self, abs_zero, zero_mul]; linarith))
    have h2 : {q : ℝ × WeakDual ℝ (c0Sub Γ) |
        ∀ γ ∈ F, |WeakDual.toStrongDual q.2 (c0Single γ) - Φ₀ (c0Single γ)| < δc} ∈ 𝓝 (t₀, w₀) := by
      rw [show {q : ℝ × WeakDual ℝ (c0Sub Γ) |
          ∀ γ ∈ F, |WeakDual.toStrongDual q.2 (c0Single γ) - Φ₀ (c0Single γ)| < δc} =
          ⋂ γ ∈ F, {q | |WeakDual.toStrongDual q.2 (c0Single γ) - Φ₀ (c0Single γ)| < δc} by
        ext q; simp]
      exact Filter.biInter_mem F.finite_toSet |>.mpr fun γ _ => by
        have hc : Continuous (fun q : ℝ × WeakDual ℝ (c0Sub Γ) =>
            |WeakDual.toStrongDual q.2 (c0Single γ) - Φ₀ (c0Single γ)|) :=
          ((WeakDual.eval_continuous (c0Single γ)).comp continuous_snd |>.sub
            continuous_const).abs
        exact hc.continuousAt.preimage_mem_nhds (Iio_mem_nhds (by simp [Φ₀, hδc]))
    exact Filter.inter_mem h1 h2
  have hne_f : (𝓝 (t₀, w₀) ⊓ Filter.map seq atTop).NeBot := hclust
  have hmemV : (V ∩ Set.range seq) ∈ 𝓝 (t₀, w₀) ⊓ Filter.map seq atTop :=
    Filter.inter_mem_inf hV_nhds (Filter.mem_map.mpr (Eventually.of_forall fun E => ⟨E, rfl⟩))
  obtain ⟨_, ⟨htE, hFE⟩, ⟨E, rfl⟩⟩ := hne_f.nonempty_of_mem hmemV
  -- `ℓ¹` splitting contradiction at `E`
  obtain ⟨hsumE, htsumE, _⟩ := c0Sub_dual_l1 (Φ_of E)
  obtain ⟨hsumD, htsumD, _⟩ := c0Sub_dual_l1 (Φ_of E - Φ₀)
  have hhead_err : ∑ γ ∈ F, |Φ_of E (c0Single γ) - Φ₀ (c0Single γ)| < ε / 8 := by
    calc ∑ γ ∈ F, |Φ_of E (c0Single γ) - Φ₀ (c0Single γ)|
        ≤ ∑ _γ ∈ F, δc := Finset.sum_le_sum fun γ hγ => (hFE γ hγ).le
      _ = (F.card : ℝ) * δc := by simp only [Finset.sum_const, nsmul_eq_mul]
      _ < ((F.card : ℝ) + 1) * δc := by nlinarith
      _ = ε / 8 := by
          dsimp only [δc]
          rw [← div_div, mul_div_cancel₀ _ hF1_pos.ne']
  have hL_diff : ‖(f + t_of E • g) - (f + t₀ • g)‖ < ε / 8 := by
    have hrw : (f + t_of E • g) - (f + t₀ • g) = (t_of E - t₀) • g := by module
    rw [hrw, norm_smul, Real.norm_eq_abs]
    calc |t_of E - t₀| * ‖g‖ ≤ |t_of E - t₀| * (‖g‖ + 1) := by gcongr; linarith
      _ < ε / 8 := htE
  have hΦ₀_ge : ‖f + t₀ • g‖ ≤ ‖Φ₀‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg Φ₀) fun x => ?_
    rw [← hΦ₀_eq x]
    calc ‖Φ₀ (toC0Sub j hj x)‖ ≤ ‖Φ₀‖ * ‖toC0Sub j hj x‖ := Φ₀.le_opNorm _
      _ = ‖Φ₀‖ * ‖x‖ := by rw [(toC0Sub j hj).norm_map]
  have hdiff_ge : ‖p_of E‖ - ε / 8 ≤ ‖Φ_of E - Φ₀‖ := by
    have hrest_le : ‖(f + t_of E • g + p_of E) - (f + t₀ • g)‖ ≤ ‖Φ_of E - Φ₀‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (Φ_of E - Φ₀)) fun x => ?_
      have heq : ((f + t_of E • g + p_of E) - (f + t₀ • g)) x = (Φ_of E - Φ₀) (toC0Sub j hj x) := by
        simp [hΦ_ext E x, hΦ₀_eq x]
      rw [heq]
      calc ‖(Φ_of E - Φ₀) (toC0Sub j hj x)‖ ≤ ‖Φ_of E - Φ₀‖ * ‖toC0Sub j hj x‖ :=
            (Φ_of E - Φ₀).le_opNorm _
        _ = ‖Φ_of E - Φ₀‖ * ‖x‖ := by rw [(toC0Sub j hj).norm_map]
    have htri : ‖p_of E‖ ≤ ‖(f + t_of E • g + p_of E) - (f + t₀ • g)‖ +
        ‖(f + t_of E • g) - (f + t₀ • g)‖ := by
      have hrw : p_of E = ((f + t_of E • g + p_of E) - (f + t₀ • g)) -
          ((f + t_of E • g) - (f + t₀ • g)) := by abel
      conv_lhs => rw [hrw]
      exact norm_sub_le _ _
    linarith
  -- Split `∑' |Φ_of E|` into `F` and `Fᶜ`:
  -- `∑_{γ ∈ F} |u_E| ≥ ∑_{γ ∈ F} |u₀| - ∑_{γ ∈ F} |u_E - u₀|`
  -- `∑_{γ ∉ F} |u_E| ≥ ∑_{γ ∉ F} |u_E - u₀| - ∑_{γ ∉ F} |u₀|`
  have hhead_ge : ∑ γ ∈ F, |Φ₀ (c0Single γ)| - ∑ γ ∈ F, |Φ_of E (c0Single γ) - Φ₀ (c0Single γ)| ≤
      ∑ γ ∈ F, |Φ_of E (c0Single γ)| := by
    rw [sub_le_iff_le_add, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun γ _ => ?_
    have h := abs_sub_le (Φ₀ (c0Single γ)) (Φ_of E (c0Single γ)) 0
    rw [sub_zero, sub_zero, abs_sub_comm (Φ₀ (c0Single γ)) (Φ_of E (c0Single γ))] at h
    linarith
  have htail_eq (v : Γ → ℝ) (hv : Summable (fun γ => |v γ|)) :
      ∑' γ : Γ, (if γ ∈ F then (0 : ℝ) else |v γ|) = (∑' γ : Γ, |v γ|) - ∑ γ ∈ F, |v γ| := by
    have h1 : Summable (fun γ : Γ => if γ ∈ F then |v γ| else 0) :=
      summable_of_ne_finset_zero (s := F) fun γ hγ => by simp [hγ]
    have h2 : Summable (fun γ : Γ => if γ ∈ F then (0 : ℝ) else |v γ|) :=
      hv.of_nonneg_of_le (fun _ => by split_ifs <;> positivity) (fun _ => by split_ifs <;> simp)
    have hadd : (∑' γ : Γ, if γ ∈ F then |v γ| else 0) +
        (∑' γ : Γ, if γ ∈ F then (0 : ℝ) else |v γ|) = ∑' γ : Γ, |v γ| := by
      rw [← h1.tsum_add h2]
      congr 1; ext γ; split_ifs <;> ring
    have hfin : (∑' γ : Γ, if γ ∈ F then |v γ| else 0) = ∑ γ ∈ F, |v γ| := by
      rw [tsum_eq_sum (s := F) (fun γ hγ => by simp [hγ])]
      exact Finset.sum_congr rfl fun γ hγ => by simp [hγ]
    linarith
  have htail_ge : (∑' γ : Γ, (if γ ∈ F then (0 : ℝ) else |(Φ_of E - Φ₀) (c0Single γ)|)) -
      (∑' γ : Γ, (if γ ∈ F then (0 : ℝ) else |Φ₀ (c0Single γ)|)) ≤
      ∑' γ : Γ, (if γ ∈ F then (0 : ℝ) else |Φ_of E (c0Single γ)|) := by
    rw [sub_le_iff_le_add]
    have h1 : Summable (fun γ : Γ => if γ ∈ F then (0 : ℝ) else |(Φ_of E - Φ₀) (c0Single γ)|) :=
      hsumD.of_nonneg_of_le (fun _ => by split_ifs <;> positivity) (fun _ => by split_ifs <;> simp)
    have h2 : Summable (fun γ : Γ => if γ ∈ F then (0 : ℝ) else |Φ_of E (c0Single γ)|) :=
      hsumE.of_nonneg_of_le (fun _ => by split_ifs <;> positivity) (fun _ => by split_ifs <;> simp)
    have h3 : Summable (fun γ : Γ => if γ ∈ F then (0 : ℝ) else |Φ₀ (c0Single γ)|) :=
      hsum0.of_nonneg_of_le (fun _ => by split_ifs <;> positivity) (fun _ => by split_ifs <;> simp)
    rw [← h2.tsum_add h3]
    refine h1.tsum_le_tsum (fun γ => ?_) (h2.add h3)
    by_cases hγ : γ ∈ F
    · simp [hγ]
    · simp only [hγ, ↓reduceIte, sub_apply]
      exact abs_sub _ _
  have hE_split := htail_eq (fun γ => Φ_of E (c0Single γ)) hsumE
  have h0_split := htail_eq (fun γ => Φ₀ (c0Single γ)) hsum0
  have hD_split := htail_eq (fun γ => (Φ_of E - Φ₀) (c0Single γ)) hsumD
  have hhead_D : ∑ γ ∈ F, |(Φ_of E - Φ₀) (c0Single γ)| =
      ∑ γ ∈ F, |Φ_of E (c0Single γ) - Φ₀ (c0Single γ)| := rfl
  have hL_tri : ‖f + t_of E • g‖ ≤ ‖f + t₀ • g‖ + ‖(f + t_of E • g) - (f + t₀ • g)‖ := by
    have hrw : f + t_of E • g = (f + t₀ • g) + ((f + t_of E • g) - (f + t₀ • g)) := by abel
    conv_lhs => rw [hrw]
    exact norm_add_le _ _
  have hbadE := hbad E
  rw [← hΦ_norm E, ← htsumE] at hbadE
  rw [htsum0] at h0_split hF_tail
  rw [htsumD, hhead_D] at hD_split
  linarith

/-! ### Part 3: Bidual normer at distance `≤ δ` from `E` (the core construction) -/

/-- **the core construction (bidual normer at distance `≤ δ` from `E`):**
If `E : Submodule ℝ X` is finite-dimensional, `0 < δ`, and `R : X →L[ℝ] ℝ` satisfies
`‖R‖ ≤ ‖R + q‖ + δ * ‖q‖` for every `q ∈ E⊥`, then there exist `z : StrongDual ℝ (StrongDual ℝ X)`
and `e ∈ E` such that `‖z‖ ≤ 1`, `z R = ‖R‖`, and `|z φ - φ e| ≤ δ * ‖φ‖` for all `φ ∈ X*`. -/
theorem exists_bidual_normer_dist_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (E : Submodule ℝ X) [FiniteDimensional ℝ E] {δ : ℝ} (hδ : 0 ≤ δ) (R : X →L[ℝ] ℝ)
    (hmin : ∀ q : X →L[ℝ] ℝ, (∀ x ∈ E, q x = 0) → ‖R‖ ≤ ‖R + q‖ + δ * ‖q‖) :
    ∃ (z : StrongDual ℝ (StrongDual ℝ X)) (e : X),
      e ∈ E ∧ ‖z‖ ≤ 1 ∧ z R = ‖R‖ ∧ ∀ φ : X →L[ℝ] ℝ, |z φ - φ e| ≤ δ * ‖φ‖ := by
  let D : Submodule ℝ (X →L[ℝ] ℝ) :=
    { carrier := {q | ∀ x ∈ E, q x = 0}
      add_mem' := fun {a b} ha hb x hx => by simp [ha x hx, hb x hx]
      zero_mem' := fun _ _ => rfl
      smul_mem' := fun r a ha x hx => by simp [ha x hx] }
  let P : (X →L[ℝ] ℝ) → ℝ := fun φ => ⨅ q : D, (‖φ + q.1‖ + δ * ‖q.1‖)
  have hbdd (φ : X →L[ℝ] ℝ) : BddBelow (Set.range fun q : D => ‖φ + q.1‖ + δ * ‖q.1‖) :=
    ⟨0, by rintro _ ⟨q, rfl⟩; positivity⟩
  have hP_le (φ : X →L[ℝ] ℝ) (q : D) : P φ ≤ ‖φ + q.1‖ + δ * ‖q.1‖ := ciInf_le (hbdd φ) q
  have hP_le_norm (φ : X →L[ℝ] ℝ) : P φ ≤ ‖φ‖ := by
    simpa using hP_le φ 0
  have hP_le_D (q : D) : P q.1 ≤ δ * ‖q.1‖ := by
    have h := hP_le q.1 (-q)
    simpa [norm_neg] using h
  have hP_add (φ ψ : X →L[ℝ] ℝ) : P (φ + ψ) ≤ P φ + P ψ := by
    have h1 : ∀ q₁ q₂ : D, P (φ + ψ) ≤ (‖φ + q₁.1‖ + δ * ‖q₁.1‖) + (‖ψ + q₂.1‖ + δ * ‖q₂.1‖) := by
      intro q₁ q₂
      calc P (φ + ψ) ≤ ‖(φ + ψ) + (q₁ + q₂).1‖ + δ * ‖(q₁ + q₂).1‖ := hP_le (φ + ψ) (q₁ + q₂)
        _ = ‖(φ + q₁.1) + (ψ + q₂.1)‖ + δ * ‖q₁.1 + q₂.1‖ := by
            have h1' : (φ + ψ) + (q₁ + q₂).1 = (φ + q₁.1) + (ψ + q₂.1) := by
              change (φ + ψ) + (q₁.1 + q₂.1) = _; abel
            rw [h1']; rfl
        _ ≤ (‖φ + q₁.1‖ + ‖ψ + q₂.1‖) + δ * (‖q₁.1‖ + ‖q₂.1‖) :=
            add_le_add (norm_add_le _ _) (mul_le_mul_of_nonneg_left (norm_add_le _ _) hδ)
        _ = (‖φ + q₁.1‖ + δ * ‖q₁.1‖) + (‖ψ + q₂.1‖ + δ * ‖q₂.1‖) := by ring
    have h2 : ∀ q₁ : D, P (φ + ψ) - (‖φ + q₁.1‖ + δ * ‖q₁.1‖) ≤ P ψ :=
      fun q₁ => le_ciInf fun q₂ => by linarith [h1 q₁ q₂]
    have h3 : P (φ + ψ) - P ψ ≤ P φ := le_ciInf fun q₁ => by linarith [h2 q₁]
    linarith
  have hP_smul (c : ℝ) (hc : 0 < c) (φ : X →L[ℝ] ℝ) : P (c • φ) = c * P φ := by
    apply le_antisymm
    · have h1 : ∀ q : D, P (c • φ) ≤ c * (‖φ + q.1‖ + δ * ‖q.1‖) := by
        intro q
        calc P (c • φ) ≤ ‖c • φ + (c • q).1‖ + δ * ‖(c • q).1‖ := hP_le (c • φ) (c • q)
          _ = ‖c • (φ + q.1)‖ + δ * ‖c • q.1‖ := by
              change ‖c • φ + c • q.1‖ + δ * ‖c • q.1‖ = _
              rw [← smul_add]
          _ = c * (‖φ + q.1‖ + δ * ‖q.1‖) := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg hc.le]; ring
      rw [← mul_div_cancel₀ (P (c • φ)) hc.ne']
      refine mul_le_mul_of_nonneg_left (le_ciInf fun q => ?_) hc.le
      exact (div_le_iff₀ hc).mpr (by linarith [h1 q])
    · refine le_ciInf fun q => ?_
      have hq : ‖c • φ + q.1‖ + δ * ‖q.1‖ = c * (‖φ + (c⁻¹ • q).1‖ + δ * ‖(c⁻¹ • q).1‖) := by
        change _ = c * (‖φ + c⁻¹ • q.1‖ + δ * ‖c⁻¹ • q.1‖)
        calc ‖c • φ + q.1‖ + δ * ‖q.1‖
            = ‖c • (φ + c⁻¹ • q.1)‖ + δ * ‖c • (c⁻¹ • q.1)‖ := by
                rw [smul_add, smul_inv_smul₀ hc.ne']
          _ = c * (‖φ + c⁻¹ • q.1‖ + δ * ‖c⁻¹ • q.1‖) := by
                rw [norm_smul, norm_smul, Real.norm_of_nonneg hc.le]; ring
      rw [hq]
      exact mul_le_mul_of_nonneg_left (hP_le φ (c⁻¹ • q)) hc.le
  have hP_zero : P 0 = 0 := le_antisymm (by simpa using hP_le_norm 0)
    (le_ciInf fun q => by positivity)
  have hP_R : P R = ‖R‖ :=
    le_antisymm (hP_le_norm R) (le_ciInf fun q => hmin q.1 q.2)
  -- Apply Hahn–Banach (`exists_extension_of_le_sublinear`) on `span {R}` dominated by `P`
  let S : Submodule ℝ (X →L[ℝ] ℝ) := Submodule.span ℝ {R}
  have hf_exists : ∃ f₀ : S →ₗ[ℝ] ℝ, f₀ ⟨R, Submodule.subset_span (Set.mem_singleton R)⟩ = ‖R‖ ∧
      ∀ y : S, f₀ y ≤ P y.1 := by
    by_cases hR0 : R = 0
    · refine ⟨0, by simp [hR0], fun y => le_ciInf fun q => by positivity⟩
    · have hcancel : ∀ a b : ℝ, a • R = b • R → a = b := by
        intro a b hab
        have hx : ∃ x : X, R x ≠ 0 := by
          by_contra hall; push Not at hall; exact hR0 (by ext x; exact hall x)
        obtain ⟨x, hRx⟩ := hx
        have h1 : a * R x = b * R x := by
          have := congrArg (fun f : X →L[ℝ] ℝ => f x) hab
          simpa [smul_apply, smul_eq_mul] using this
        exact mul_right_cancel₀ hRx h1
      let f₀ : S →ₗ[ℝ] ℝ :=
        { toFun := fun y =>
            let c := Classical.choose (Submodule.mem_span_singleton.mp y.2)
            c * ‖R‖
          map_add' := fun y₁ y₂ => by
            have h1 := Classical.choose_spec (Submodule.mem_span_singleton.mp y₁.2)
            have h2 := Classical.choose_spec (Submodule.mem_span_singleton.mp y₂.2)
            have h12 := Classical.choose_spec (Submodule.mem_span_singleton.mp (y₁ + y₂).2)
            have heq : Classical.choose (Submodule.mem_span_singleton.mp (y₁ + y₂).2) • R =
                (Classical.choose (Submodule.mem_span_singleton.mp y₁.2) +
                 Classical.choose (Submodule.mem_span_singleton.mp y₂.2)) • R := by
              rw [add_smul, h1, h2]; exact h12
            have hceq := hcancel _ _ heq
            dsimp only; rw [hceq]; ring
          map_smul' := fun r y => by
            have h1 := Classical.choose_spec (Submodule.mem_span_singleton.mp y.2)
            have h2 := Classical.choose_spec (Submodule.mem_span_singleton.mp (r • y).2)
            have heq : Classical.choose (Submodule.mem_span_singleton.mp (r • y).2) • R =
                (r * Classical.choose (Submodule.mem_span_singleton.mp y.2)) • R := by
              rw [mul_smul, h1]; exact h2
            have hceq := hcancel _ _ heq
            dsimp only [RingHom.id_apply, smul_eq_mul]; rw [hceq]; ring }
      have hfR : f₀ ⟨R, Submodule.subset_span (Set.mem_singleton R)⟩ = ‖R‖ := by
        have hmem : R ∈ S := Submodule.subset_span (Set.mem_singleton R)
        have h1 := Classical.choose_spec (Submodule.mem_span_singleton.mp hmem)
        have hceq := hcancel (Classical.choose (Submodule.mem_span_singleton.mp hmem)) (1 : ℝ)
          (by rw [one_smul]; exact h1)
        change Classical.choose (Submodule.mem_span_singleton.mp hmem) * ‖R‖ = ‖R‖
        rw [hceq, one_mul]
      refine ⟨f₀, hfR, fun y => ?_⟩
      set c := Classical.choose (Submodule.mem_span_singleton.mp y.2)
      have hc : c • R = y.1 := Classical.choose_spec (Submodule.mem_span_singleton.mp y.2)
      change c * ‖R‖ ≤ P y.1
      rw [← hc]
      rcases lt_trichotomy c 0 with hneg | hzero | hpos
      · have hnn : 0 ≤ P (c • R) := le_ciInf fun q => by positivity
        have hle0 : c * ‖R‖ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hneg.le (norm_nonneg R)
        linarith
      · rw [hzero]; simp [hP_zero]
      · rw [hP_smul c hpos R, hP_R]
  obtain ⟨f₀, hf₀R, hf₀le⟩ := hf_exists
  obtain ⟨zlin, hz_ext, hz_le⟩ := exists_extension_of_le_sublinear ⟨S, f₀⟩ P
    (fun c hc φ => hP_smul c hc φ) hP_add (fun y => hf₀le y)
  have hz_bound : ∀ φ : X →L[ℝ] ℝ, ‖zlin φ‖ ≤ 1 * ‖φ‖ := by
    intro φ
    rw [one_mul, Real.norm_eq_abs, abs_le]
    refine ⟨?_, (hz_le φ).trans (hP_le_norm φ)⟩
    have hneg := (hz_le (-φ)).trans (hP_le_norm (-φ))
    rw [map_neg, norm_neg] at hneg
    linarith
  let z : StrongDual ℝ (StrongDual ℝ X) := zlin.mkContinuous 1 hz_bound
  have hz_norm : ‖z‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one hz_bound
  have hzR : z R = ‖R‖ := by
    change zlin R = ‖R‖
    have h := hz_ext ⟨R, Submodule.subset_span (Set.mem_singleton R)⟩
    exact h.trans hf₀R
  -- Extend `z|_D` (dominated by `δ ‖·‖`) to `w : StrongDual ℝ (StrongDual ℝ X)` via Hahn–Banach
  have hzD_le : ∀ q : D, z.toLinearMap.domRestrict D q ≤ δ * ‖q.1‖ :=
    fun q => (hz_le q.1).trans (hP_le_D q)
  obtain ⟨wlin, hw_ext, hw_le⟩ := exists_extension_of_le_sublinear
    ⟨D, z.toLinearMap.domRestrict D⟩ (fun φ : X →L[ℝ] ℝ => δ * ‖φ‖)
    (fun c hc φ => by rw [norm_smul, Real.norm_of_nonneg hc.le]; ring)
    (fun φ ψ => by nlinarith [norm_add_le φ ψ]) hzD_le
  have hw_bound : ∀ φ : X →L[ℝ] ℝ, ‖wlin φ‖ ≤ δ * ‖φ‖ := by
    intro φ
    rw [Real.norm_eq_abs, abs_le]
    refine ⟨?_, hw_le φ⟩
    have hneg := hw_le (-φ)
    rw [map_neg, norm_neg] at hneg
    linarith
  let w : StrongDual ℝ (StrongDual ℝ X) := wlin.mkContinuous δ hw_bound
  have hw_norm : ‖w‖ ≤ δ := ContinuousLinearMap.opNorm_le_bound _ hδ hw_bound
  -- Identify `(z - w) ∈ D⊥` with evaluation at some `e ∈ E` using a finite basis of `E`
  let d : ℕ := Module.finrank ℝ E
  let b : Module.Basis (Fin d) ℝ E := Module.finBasis ℝ E
  have hdual_ext : ∀ i : Fin d, ∃ ψ : X →L[ℝ] ℝ, ∀ j : Fin d, ψ (b j).1 = if j = i then 1 else 0 := by
    intro i
    let coord : StrongDual ℝ E := (b.coord i).toContinuousLinearMap
    obtain ⟨ψ, hψ_ext, _⟩ := exists_extension_norm_eq E coord
    refine ⟨ψ, fun j => ?_⟩
    have h1 := hψ_ext (b j)
    simpa [coord, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply, eq_comm]
      using h1
  choose ψ hψ using hdual_ext
  let e : X := ∑ i : Fin d, (z (ψ i) - w (ψ i)) • (b i).1
  have he_mem : e ∈ E := E.sum_mem fun i _ => E.smul_mem _ (b i).2
  have hzw_eq : ∀ φ : X →L[ℝ] ℝ, z φ - w φ = φ e := by
    intro φ
    let r : X →L[ℝ] ℝ := φ - ∑ i : Fin d, (φ (b i).1) • ψ i
    have hrD : r ∈ D := by
      intro x hx
      have hrep : (⟨x, hx⟩ : E) = ∑ j : Fin d, (b.repr ⟨x, hx⟩ j) • b j :=
        (b.sum_repr ⟨x, hx⟩).symm
      have hx_eq : x = ∑ j : Fin d, (b.repr ⟨x, hx⟩ j) • (b j).1 := by
        simpa only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] using congrArg Subtype.val hrep
      rw [hx_eq]
      simp only [r, sub_apply, FunLike.coe_sum,
        Finset.sum_apply, smul_apply, smul_eq_mul, map_sum, map_smul]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hinner : ∑ i : Fin d, φ (b i).1 * ψ i (b j).1 = φ (b j).1 := by
        rw [Finset.sum_eq_single j]
        · simp [hψ j j]
        · intro i _ hij; simp [hψ i j, Ne.symm hij]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      rw [hinner, sub_self, mul_zero]
    have hzw_r : z r - w r = 0 := by
      have h1 : w r = z r := hw_ext ⟨r, hrD⟩
      linarith
    have hφ_eq : φ = r + ∑ i : Fin d, (φ (b i).1) • ψ i := by dsimp only [r]; abel
    have hφe : φ e = ∑ i : Fin d, (z (ψ i) - w (ψ i)) * φ (b i).1 := by
      simp only [e, map_sum, map_smul, smul_eq_mul]
    rw [hφe]
    conv_lhs => rw [hφ_eq]
    rw [map_add, map_add, map_sum, map_sum]
    simp only [map_smul, smul_eq_mul]
    have hsum_eq : (∑ i : Fin d, φ (b i).1 * z (ψ i)) - (∑ i : Fin d, φ (b i).1 * w (ψ i)) =
        ∑ i : Fin d, (z (ψ i) - w (ψ i)) * φ (b i).1 := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    linarith
  refine ⟨z, e, he_mem, hz_norm, hzR, fun φ => ?_⟩
  rw [← hzw_eq φ, show z φ - (z φ - w φ) = w φ by ring]
  calc |w φ| = ‖w φ‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖w‖ * ‖φ‖ := w.le_opNorm φ
    _ ≤ δ * ‖φ‖ := mul_le_mul_of_nonneg_right hw_norm (norm_nonneg φ)

/-! ### Part 4: Finite head `J`, head-supported span, and attainment (the core construction) -/

/-- Finite-dimensional Hahn–Banach replacement for infinite-dimensional weak*-Goldstine:
for `π : X →L[ℝ] W` and `v ∈ W` obeying `c v ≤ lam * ‖c ∘L π‖` for all `c : W →L[ℝ] ℝ`,
`v ∈ closure (π '' closedBall 0 lam)`. -/
theorem finite_goldstine_closure {X W : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (π : X →L[ℝ] W) (v : W) {lam : ℝ} (hlam : 0 < lam)
    (hz : ∀ c : W →L[ℝ] ℝ, c v ≤ lam * ‖c.comp π‖) :
    v ∈ closure (π '' closedBall (0 : X) lam) := by
  by_contra hv
  have hconv : Convex ℝ (closure (π '' closedBall (0 : X) lam)) :=
    ((convex_closedBall (0 : X) lam).linear_image π.toLinearMap).closure
  obtain ⟨c, α, hC, hαv⟩ :=
    geometric_hahn_banach_closed_point hconv isClosed_closure hv
  have hnorm : ‖c.comp π‖ ≤ α / lam := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by
      have h0 : (0 : W) ∈ closure (π '' closedBall (0 : X) lam) :=
        subset_closure ⟨0, mem_closedBall_self hlam.le, map_zero π⟩
      have h0α : 0 < α := by simpa using hC 0 h0
      exact div_nonneg h0α.le hlam.le)
    intro x
    by_cases hx0 : x = 0
    · simp [hx0]
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hbd (s : ℝ) (hs : |s| = 1) : c (π ((s * lam / ‖x‖) • x)) < α := by
      refine hC _ (subset_closure ⟨(s * lam / ‖x‖) • x, ?_, rfl⟩)
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_div, abs_mul,
        hs, one_mul, abs_of_pos hlam, abs_of_pos hxpos, div_mul_cancel₀ _ hxpos.ne']
    have hpos_val : c (π x) ≤ (α / lam) * ‖x‖ := by
      have h1 := hbd 1 (by norm_num)
      rw [one_mul, map_smul, map_smul, smul_eq_mul] at h1
      have h2 := mul_le_mul_of_nonneg_left h1.le (div_nonneg hxpos.le hlam.le)
      have hcancel : (‖x‖ / lam) * ((lam / ‖x‖) * c (π x)) = c (π x) := by
        field_simp [hlam.ne', hxpos.ne']
      rw [hcancel] at h2
      linarith [show (‖x‖ / lam) * α = (α / lam) * ‖x‖ by ring]
    have hneg_val : -(c (π x)) ≤ (α / lam) * ‖x‖ := by
      have h1 := hbd (-1) (by norm_num)
      rw [map_smul, map_smul, smul_eq_mul] at h1
      have hmul : (-(lam / ‖x‖)) * c (π x) ≤ α := by
        have : -1 * lam / ‖x‖ = -(lam / ‖x‖) := by ring
        rw [this] at h1
        exact h1.le
      have h2 := mul_le_mul_of_nonneg_left hmul (div_nonneg hxpos.le hlam.le)
      have hcancel : (‖x‖ / lam) * (-(lam / ‖x‖) * c (π x)) = -c (π x) := by
        field_simp [hlam.ne', hxpos.ne']
      rw [hcancel] at h2
      linarith [show (‖x‖ / lam) * α = (α / lam) * ‖x‖ by ring]
    rw [ContinuousLinearMap.comp_apply, Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith, hpos_val⟩
  have hcv : c v ≤ α := by
    calc c v ≤ lam * ‖c.comp π‖ := hz c
      _ ≤ lam * (α / lam) := mul_le_mul_of_nonneg_left hnorm hlam.le
      _ = α := mul_div_cancel₀ α hlam.ne'
  linarith

/-- Weighted map on `X` scaling coordinates in a finite set `J` by `1 / 2` and keeping `Jᶜ`
at weight `1`, landing directly in `lp (fun _ : Γ => ℝ) ⊤` (single-level subtype for `range`). -/
noncomputable def weightedMap {Γ X : Type*} [DecidableEq Γ]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (j : X →ₗᵢ[ℝ] lp (fun _ : Γ => ℝ) ⊤) (J : Finset Γ) :
    X →ₗ[ℝ] lp (fun _ : Γ => ℝ) ⊤ where
  toFun x :=
    ⟨fun γ => (if γ ∈ J then (1 / 2 : ℝ) else 1) * j x γ,
      memℓp_infty ⟨‖x‖, by
        rintro _ ⟨γ, rfl⟩
        dsimp only
        rw [Real.norm_eq_abs, abs_mul]
        have h1 : |if γ ∈ J then (1 / 2 : ℝ) else 1| ≤ 1 := by split_ifs <;> norm_num
        have h2 : |j x γ| ≤ ‖x‖ := by
          simpa [Real.norm_eq_abs, j.norm_map] using lp.norm_apply_le_norm ENNReal.top_ne_zero (j x) γ
        calc |if γ ∈ J then (1 / 2 : ℝ) else 1| * |j x γ| ≤ 1 * ‖x‖ :=
              mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
          _ = ‖x‖ := one_mul _⟩⟩
  map_add' x y := by
    ext γ
    simp only [lp.coeFn_add, Pi.add_apply, map_add]
    ring
  map_smul' r x := by
    ext γ
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, map_smul, RingHom.id_apply]
    ring

theorem weightedMap_mem_c0Sub {Γ X : Type*} [DecidableEq Γ]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (j : X →ₗᵢ[ℝ] lp (fun _ : Γ => ℝ) ⊤)
    (hj : ∀ x : X, Tendsto (fun γ : Γ => j x γ) cofinite (𝓝 (0 : ℝ)))
    (J : Finset Γ) (x : X) :
    weightedMap j J x ∈ c0Sub Γ := by
  have hev : ∀ᶠ γ : Γ in cofinite, (if γ ∈ J then (1 / 2 : ℝ) else 1) * j x γ = j x γ := by
    have hfin : {γ : Γ | ¬ (if γ ∈ J then (1 / 2 : ℝ) else 1) * j x γ = j x γ}.Finite :=
      J.finite_toSet.subset fun γ hγ => by
        by_contra hnot
        simp only [Finset.mem_coe] at hnot
        exact hγ (by simp [hnot])
    exact Filter.eventually_cofinite.2 hfin
  exact (hj x).congr' (hev.mono fun _ h => h.symm)

/-- Coordinate restriction of `j` to a finite set `J : Finset Γ`. -/
noncomputable def headProj {Γ X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (j : X →ₗᵢ[ℝ] lp (fun _ : Γ => ℝ) ⊤) (J : Finset Γ) : X →L[ℝ] (J → ℝ) :=
  ({ toFun := fun x γ => j x γ.1
     map_add' := fun x y => by ext γ; rw [map_add]; rfl
     map_smul' := fun r x => by ext γ; rw [map_smul]; rfl } : X →ₗ[ℝ] (J → ℝ)).mkContinuous
    1 fun x => by
      rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg x)]
      intro γ
      change ‖j x γ.1‖ ≤ ‖x‖
      rw [← j.norm_map]
      exact lp.norm_apply_le_norm ENNReal.top_ne_zero (j x) γ.1

/-- Coordinate functional `e_γ^* ∘ j : X →L[ℝ] ℝ`. -/
noncomputable def coordDual {Γ X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (j : X →ₗᵢ[ℝ] lp (fun _ : Γ => ℝ) ⊤) (γ : Γ) : X →L[ℝ] ℝ :=
  ({ toFun := fun x => j x γ
     map_add' := fun x y => by rw [map_add]; rfl
     map_smul' := fun r x => by rw [map_smul]; rfl } : X →ₗ[ℝ] ℝ).mkContinuous
    1 fun x => by
      change ‖j x γ‖ ≤ 1 * ‖x‖
      rw [one_mul, ← j.norm_map]
      exact lp.norm_apply_le_norm ENNReal.top_ne_zero (j x) γ

theorem coordDual_norm_le {Γ X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (j : X →ₗᵢ[ℝ] lp (fun _ : Γ => ℝ) ⊤) (γ : Γ) : ‖coordDual j γ‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    change ‖j x γ‖ ≤ 1 * ‖x‖
    rw [one_mul, ← j.norm_map]
    exact lp.norm_apply_le_norm ENNReal.top_ne_zero (j x) γ

/-- **Uniform finite tail set for a finite-dimensional subspace `E ⊆ X`:**
for any `η > 0`, there exists a finite `J : Finset Γ` such that `|j e γ| ≤ η` for all `e ∈ E`
with `‖e‖ ≤ 2` and all `γ ∉ J`. -/
theorem exists_finite_tail_bound {Γ X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (j : X →ₗᵢ[ℝ] lp (fun _ : Γ => ℝ) ⊤)
    (hj : ∀ x : X, Tendsto (fun γ : Γ => j x γ) cofinite (𝓝 (0 : ℝ)))
    (E : Submodule ℝ X) [FiniteDimensional ℝ E] {η : ℝ} (hη : 0 < η) :
    ∃ J : Finset Γ, ∀ e ∈ E, ‖e‖ ≤ 2 → ∀ γ : Γ, γ ∉ J → |j e γ| ≤ η := by
  classical
  have hcomp : IsCompact (closedBall (0 : E) 2) := isCompact_closedBall (0 : E) 2
  obtain ⟨S, hScov⟩ := hcomp.elim_finite_subcover
    (fun e : E => Metric.ball e (η / 2)) (fun _ => isOpen_ball)
    (fun e _ => Set.mem_iUnion.mpr ⟨e, Metric.mem_ball_self (half_pos hη)⟩)
  have hfin_each : ∀ e ∈ S, {γ : Γ | ¬ dist (j e.1 γ) 0 < η / 2}.Finite :=
    fun e _ => Filter.eventually_cofinite.1 (Metric.tendsto_nhds.1 (hj e.1) (η / 2) (half_pos hη))
  let J : Finset Γ := S.biUnion fun e =>
    if h : e ∈ S then (hfin_each e h).toFinset else ∅
  refine ⟨J, fun e heE he2 γ hγ => ?_⟩
  have hmem : (⟨e, heE⟩ : E) ∈ closedBall (0 : E) 2 := by simpa [mem_closedBall_zero_iff] using he2
  have hcov := hScov hmem
  simp only [Set.mem_iUnion, exists_prop] at hcov
  obtain ⟨e₀, he₀S, hdist⟩ := hcov
  have hnot_e₀ : γ ∉ (hfin_each e₀ he₀S).toFinset := by
    intro hmem0
    apply hγ
    refine Finset.mem_biUnion.mpr ⟨e₀, he₀S, ?_⟩
    simpa [he₀S] using hmem0
  have he₀_small : |j e₀.1 γ| < η / 2 := by
    by_contra hc
    apply hnot_e₀
    exact (hfin_each e₀ he₀S).mem_toFinset.2 (by simpa [Real.dist_eq] using hc)
  have hdiff : |j e γ - j e₀.1 γ| < η / 2 := by
    have h1 : |j (e - e₀.1) γ| ≤ ‖e - e₀.1‖ := by
      rw [← j.norm_map]
      simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero (j (e - e₀.1)) γ
    have h2 : ‖e - e₀.1‖ < η / 2 := by simpa [dist_eq_norm] using hdist
    have h3 : j (e - e₀.1) γ = j e γ - j e₀.1 γ := by rw [map_sub]; rfl
    rw [h3] at h1
    linarith
  have htri : |j e γ| ≤ |j e γ - j e₀.1 γ| + |j e₀.1 γ| := by
    simpa using abs_add_le (j e γ - j e₀.1 γ) (j e₀.1 γ)
  linarith

/-- Step 1 of the core construction: any tail-supported `ℓ¹` functional `v` vanishing on `J` obeys
`|z (v|_X)| ≤ ((1 + δ) / 2) * ∑' γ, |v γ|`. -/
theorem bidual_normer_tail_bound {Γ X : Type*} [DecidableEq Γ]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (j : X →ₗᵢ[ℝ] lp (fun _ : Γ => ℝ) ⊤)
    (hj : ∀ x : X, Tendsto (fun γ : Γ => j x γ) cofinite (𝓝 (0 : ℝ)))
    (E : Submodule ℝ X) {δ : ℝ} (_hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (J : Finset Γ) (hJ : ∀ e ∈ E, ‖e‖ ≤ 2 → ∀ γ : Γ, γ ∉ J → |j e γ| ≤ (1 - δ) / 2)
    (z : StrongDual ℝ (StrongDual ℝ X)) (e : X)
    (heE : e ∈ E) (hz1 : ‖z‖ ≤ 1)
    (hz_dist : ∀ φ : X →L[ℝ] ℝ, |z φ - φ e| ≤ δ * ‖φ‖)
    (v : Γ → ℝ) (hv : Summable (fun γ => |v γ|)) (hvJ : ∀ γ ∈ J, v γ = 0) :
    |z ((l1Dual v hv).comp (toC0Sub j hj).toContinuousLinearMap)| ≤
      ((1 + δ) / 2) * ∑' γ, |v γ| := by
  have he_norm : ‖e‖ ≤ 2 := by
    by_contra hgt
    push Not at hgt
    obtain ⟨φ, hφ1, hφe⟩ := exists_dual_vector ℝ e (by
      intro h0; simp [h0] at hgt; linarith)
    have h2 : |z φ| ≤ 1 := by
      calc |z φ| = ‖z φ‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖z‖ * ‖φ‖ := z.le_opNorm φ
        _ ≤ 1 * 1 := mul_le_mul hz1 hφ1.le (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have h3 : ‖e‖ - |z φ| ≤ |z φ - ‖e‖| := by
      rw [abs_sub_comm]
      have habs := abs_sub_abs_le_abs_sub ‖e‖ (z φ)
      rw [abs_of_nonneg (norm_nonneg e)] at habs
      exact habs
    have h4 : |z φ - ‖e‖| ≤ δ := by
      have h1' := hz_dist φ
      rw [hφe, hφ1, mul_one] at h1'
      exact h1'
    linarith
  let φ : X →L[ℝ] ℝ := (l1Dual v hv).comp (toC0Sub j hj).toContinuousLinearMap
  have hφ_norm : ‖φ‖ ≤ ∑' γ, |v γ| := by
    calc ‖φ‖ ≤ ‖l1Dual v hv‖ * ‖(toC0Sub j hj).toContinuousLinearMap‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (∑' γ, |v γ|) * 1 := mul_le_mul (l1Dual_norm_le v hv)
          (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
            simp [(toC0Sub j hj).norm_map]) (ContinuousLinearMap.opNorm_nonneg _)
          (tsum_nonneg fun _ => abs_nonneg _)
      _ = ∑' γ, |v γ| := mul_one _
  have hφe : |φ e| ≤ ((1 - δ) / 2) * ∑' γ, |v γ| := by
    change |∑' γ, v γ * j e γ| ≤ _
    have hprod : Summable (fun γ => v γ * j e γ) :=
      Summable.of_norm_bounded (g := fun γ => |v γ| * ‖e‖) (hv.mul_right ‖e‖) fun γ => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left
          (by simpa [Real.norm_eq_abs, j.norm_map] using
            lp.norm_apply_le_norm ENNReal.top_ne_zero (j e) γ) (abs_nonneg _)
    calc |∑' γ, v γ * j e γ| = ‖∑' γ, v γ * j e γ‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' γ, ‖v γ * j e γ‖ := norm_tsum_le_tsum_norm hprod.norm
      _ ≤ ∑' γ, ((1 - δ) / 2) * |v γ| := by
          refine hprod.norm.tsum_le_tsum (fun γ => ?_) (hv.mul_left _)
          rw [Real.norm_eq_abs, abs_mul]
          by_cases hγ : γ ∈ J
          · simp [hvJ γ hγ]
          · have hb := hJ e heE he_norm γ hγ
            nlinarith [abs_nonneg (v γ)]
      _ = ((1 - δ) / 2) * ∑' γ, |v γ| := tsum_mul_left
  have hzd := hz_dist φ
  have htri : |z φ| ≤ |z φ - φ e| + |φ e| := by simpa using abs_add_le (z φ - φ e) (φ e)
  nlinarith

/-- Step 2 of the core construction: finite-head expansion `R = ∑ γ ∈ J, u γ • coordDual j γ` from a
bidual normer at distance `≤ δ < 1` from `E`. -/
theorem head_expansion_of_bidual_normer {Γ X : Type*} [DecidableEq Γ]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (j : X →ₗᵢ[ℝ] lp (fun _ : Γ => ℝ) ⊤)
    (hj : ∀ x : X, Tendsto (fun γ : Γ => j x γ) cofinite (𝓝 (0 : ℝ)))
    (E : Submodule ℝ X) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (J : Finset Γ) (hJ : ∀ e ∈ E, ‖e‖ ≤ 2 → ∀ γ : Γ, γ ∉ J → |j e γ| ≤ (1 - δ) / 2)
    (R : X →L[ℝ] ℝ) (z : StrongDual ℝ (StrongDual ℝ X)) (e : X)
    (heE : e ∈ E) (hz1 : ‖z‖ ≤ 1) (hzR : z R = ‖R‖)
    (hz_dist : ∀ φ : X →L[ℝ] ℝ, |z φ - φ e| ≤ δ * ‖φ‖) :
    ∃ u : Γ → ℝ, R = ∑ γ ∈ J, u γ • coordDual j γ := by
  let lam : ℝ := (1 + δ) / 2
  have hlam_lt1 : lam < 1 := by dsimp only [lam]; linarith
  obtain ⟨u, hu_sum, hu_norm, hu_eval⟩ := exists_l1_lift j hj R
  let uJ : Γ → ℝ := fun γ => if γ ∈ J then u γ else 0
  let uT : Γ → ℝ := fun γ => if γ ∈ J then 0 else u γ
  have huJ_sum : Summable (fun γ => |uJ γ|) :=
    summable_of_ne_finset_zero (s := J) fun γ hγ => by simp [uJ, hγ]
  have huT_sum : Summable (fun γ => |uT γ|) :=
    hu_sum.of_nonneg_of_le (fun _ => abs_nonneg _) (fun γ => by dsimp only [uT]; split_ifs <;> simp)
  let RJ : X →L[ℝ] ℝ := (l1Dual uJ huJ_sum).comp (toC0Sub j hj).toContinuousLinearMap
  let RT : X →L[ℝ] ℝ := (l1Dual uT huT_sum).comp (toC0Sub j hj).toContinuousLinearMap
  have hR_eq : R = RJ + RT := by
    ext x
    rw [hu_eval x]
    change ∑' γ, u γ * j x γ = (∑' γ, uJ γ * j x γ) + ∑' γ, uT γ * j x γ
    have h1 : Summable (fun γ => uJ γ * j x γ) :=
      summable_of_ne_finset_zero (s := J) fun γ hγ => by simp [uJ, hγ]
    have h2 : Summable (fun γ => uT γ * j x γ) :=
      Summable.of_norm_bounded (g := fun γ => |uT γ| * ‖x‖) (huT_sum.mul_right ‖x‖) fun γ => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left
          (by simpa [Real.norm_eq_abs, j.norm_map] using
            lp.norm_apply_le_norm ENNReal.top_ne_zero (j x) γ) (abs_nonneg _)
    rw [← h1.tsum_add h2]
    congr 1; ext γ; dsimp only [uJ, uT]; split_ifs <;> ring
  have hsum_split : (∑' γ, |uJ γ|) + (∑' γ, |uT γ|) = ∑' γ, |u γ| := by
    rw [← huJ_sum.tsum_add huT_sum]
    congr 1; ext γ; dsimp only [uJ, uT]; split_ifs <;> simp
  have hzRJ : z RJ ≤ ∑' γ, |uJ γ| := by
    have hRJ_norm : ‖RJ‖ ≤ ∑' γ, |uJ γ| := by
      calc ‖RJ‖ ≤ ‖l1Dual uJ huJ_sum‖ * ‖(toC0Sub j hj).toContinuousLinearMap‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (∑' γ, |uJ γ|) * 1 := mul_le_mul (l1Dual_norm_le uJ huJ_sum)
            (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
              simp [(toC0Sub j hj).norm_map]) (ContinuousLinearMap.opNorm_nonneg _)
            (tsum_nonneg fun _ => abs_nonneg _)
        _ = ∑' γ, |uJ γ| := mul_one _
    calc z RJ ≤ |z RJ| := le_abs_self _
      _ = ‖z RJ‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖z‖ * ‖RJ‖ := z.le_opNorm RJ
      _ ≤ 1 * ∑' γ, |uJ γ| := mul_le_mul hz1 hRJ_norm (norm_nonneg _) zero_le_one
      _ = ∑' γ, |uJ γ| := one_mul _
  have hzRT : z RT ≤ lam * ∑' γ, |uT γ| :=
    (le_abs_self _).trans
      (bidual_normer_tail_bound j hj E hδ0 hδ1 J hJ z e heE hz1 hz_dist uT huT_sum
        fun γ hγ => by simp [uT, hγ])
  have huT_zero_sum : ∑' γ, |uT γ| = 0 := by
    have h1 : (∑' γ, |uJ γ|) + (∑' γ, |uT γ|) = z RJ + z RT := by
      rw [hsum_split, hu_norm, ← hzR, hR_eq, map_add]
    have hnn : 0 ≤ ∑' γ, |uT γ| := tsum_nonneg fun _ => abs_nonneg _
    nlinarith
  have huT_zero : ∀ γ, uT γ = 0 := by
    intro γ
    have hle : |uT γ| ≤ ∑' i, |uT i| :=
      huT_sum.le_tsum γ (fun _ _ => abs_nonneg _)
    rw [huT_zero_sum] at hle
    exact abs_nonpos_iff.mp hle
  have hRT_zero : RT = 0 := by
    ext x; change ∑' γ, uT γ * j x γ = 0; simp [huT_zero]
  refine ⟨u, ?_⟩
  rw [hR_eq, hRT_zero, add_zero]
  ext x
  change ∑' γ, uJ γ * j x γ = (∑ γ ∈ J, u γ • coordDual j γ) x
  rw [tsum_eq_sum (s := J) (fun γ hγ => by simp [uJ, hγ])]
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun γ hγ => by simp [uJ, hγ, coordDual]

/-- Step 3 of the core construction: given a finite-head functional `R = ∑ γ ∈ J, u γ • coordDual j γ`
and a bidual normer `z` at distance `≤ δ < 1` from `E`, `R` attains its norm on the closed unit
ball of `X`. -/
theorem attains_of_head_expansion_bidual_normer {Γ X : Type*} [DecidableEq Γ]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (j : X →ₗᵢ[ℝ] lp (fun _ : Γ => ℝ) ⊤)
    (hj : ∀ x : X, Tendsto (fun γ : Γ => j x γ) cofinite (𝓝 (0 : ℝ)))
    (E : Submodule ℝ X) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (J : Finset Γ) (hJ : ∀ e ∈ E, ‖e‖ ≤ 2 → ∀ γ : Γ, γ ∉ J → |j e γ| ≤ (1 - δ) / 2)
    (R : X →L[ℝ] ℝ) (u : Γ → ℝ) (hR_fin : R = ∑ γ ∈ J, u γ • coordDual j γ)
    (z : StrongDual ℝ (StrongDual ℝ X)) (e : X)
    (heE : e ∈ E) (hz1 : ‖z‖ ≤ 1) (hzR : z R = ‖R‖)
    (hz_dist : ∀ φ : X →L[ℝ] ℝ, |z φ - φ e| ≤ δ * ‖φ‖) :
    ∃ x : X, ‖x‖ ≤ 1 ∧ R x = ‖R‖ := by
  let lam : ℝ := (1 + δ) / 2
  have hlam_pos : 0 < lam := by dsimp only [lam]; linarith
  have hlam_lt1 : lam < 1 := by dsimp only [lam]; linarith
  let W_sub : Submodule ℝ (lp (fun _ : Γ => ℝ) ⊤) := LinearMap.range (weightedMap j J)
  let πw : W_sub →L[ℝ] (J → ℝ) :=
    ({ toFun := fun y γ => 2 * y.1 γ.1
       map_add' := fun y₁ y₂ => by
         ext γ; simp only [Submodule.coe_add, lp.coeFn_add, Pi.add_apply]; ring
       map_smul' := fun r y => by
         ext γ; simp only [SetLike.val_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
           RingHom.id_apply]; ring } : W_sub →ₗ[ℝ] (J → ℝ)).mkContinuous
      2 fun y => by
        rw [pi_norm_le_iff_of_nonneg (by positivity)]
        intro γ
        change |2 * y.1 γ.1| ≤ 2 * ‖y‖
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hy : |y.1 γ.1| ≤ ‖y‖ := by
          simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero y.1 γ.1
        exact mul_le_mul_of_nonneg_left hy (by norm_num)
  let v : J → ℝ := fun γ => z (coordDual j γ.1)
  have hv_gold : ∀ c : (J → ℝ) →L[ℝ] ℝ, c v ≤ lam * ‖c.comp πw‖ := by
    intro c
    obtain ⟨Ψ_lp, hΨ_ext, hΨ_norm⟩ := exists_extension_norm_eq W_sub (c.comp πw)
    let Ψ : c0Sub Γ →L[ℝ] ℝ := Ψ_lp.comp (c0Sub Γ).subtypeL
    have hΨ_le : ‖Ψ‖ ≤ ‖c.comp πw‖ := by
      calc ‖Ψ‖ ≤ ‖Ψ_lp‖ * ‖(c0Sub Γ).subtypeL‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖Ψ_lp‖ * 1 := mul_le_mul_of_nonneg_left (Submodule.norm_subtypeL_le _) (norm_nonneg _)
        _ = ‖c.comp πw‖ := by rw [mul_one, hΨ_norm]
    obtain ⟨hΨ_sum, hΨ_tsum, hΨ_eval⟩ := c0Sub_dual_l1 Ψ
    let coeff : Γ → ℝ := fun γ => (if γ ∈ J then (1 / 2 : ℝ) else 1) * Ψ (c0Single γ)
    let cHead : Γ → ℝ := fun γ => if γ ∈ J then coeff γ else 0
    let cTail : Γ → ℝ := fun γ => if γ ∈ J then 0 else coeff γ
    have hcHead_sum : Summable (fun γ => |cHead γ|) :=
      summable_of_ne_finset_zero (s := J) fun γ hγ => by simp [cHead, hγ]
    have hcTail_sum : Summable (fun γ => |cTail γ|) :=
      hΨ_sum.of_nonneg_of_le (fun _ => abs_nonneg _) fun γ => by
        dsimp only [cTail, coeff]; split_ifs <;> simp
    let φHead : X →L[ℝ] ℝ := (l1Dual cHead hcHead_sum).comp (toC0Sub j hj).toContinuousLinearMap
    let φTail : X →L[ℝ] ℝ := (l1Dual cTail hcTail_sum).comp (toC0Sub j hj).toContinuousLinearMap
    have hφ_eq : φHead + φTail = ∑ γ : J, c (Pi.single γ 1) • coordDual j γ.1 := by
      ext x
      have h1 : (φHead + φTail) x = Ψ ⟨weightedMap j J x, weightedMap_mem_c0Sub j hj J x⟩ := by
        rw [hΨ_eval ⟨weightedMap j J x, weightedMap_mem_c0Sub j hj J x⟩]
        change (∑' γ, cHead γ * j x γ) + (∑' γ, cTail γ * j x γ) =
          ∑' γ, Ψ (c0Single γ) * ((if γ ∈ J then (1 / 2 : ℝ) else 1) * j x γ)
        have hs1 : Summable (fun γ => cHead γ * j x γ) :=
          summable_of_ne_finset_zero (s := J) fun γ hγ => by simp [cHead, hγ]
        have hs2 : Summable (fun γ => cTail γ * j x γ) :=
          Summable.of_norm_bounded (g := fun γ => |cTail γ| * ‖x‖) (hcTail_sum.mul_right ‖x‖) fun γ => by
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul_of_nonneg_left
              (by simpa [Real.norm_eq_abs, j.norm_map] using
                lp.norm_apply_le_norm ENNReal.top_ne_zero (j x) γ) (abs_nonneg _)
        rw [← hs1.tsum_add hs2]
        congr 1; ext γ; dsimp only [cHead, cTail, coeff]; split_ifs <;> ring
      rw [h1]
      have h2 : Ψ ⟨weightedMap j J x, weightedMap_mem_c0Sub j hj J x⟩ = c (headProj j J x) := by
        have hxW : weightedMap j J x ∈ W_sub := ⟨x, rfl⟩
        have he : Ψ_lp (weightedMap j J x) = c (πw ⟨weightedMap j J x, hxW⟩) := hΨ_ext ⟨weightedMap j J x, hxW⟩
        have hπ : πw ⟨weightedMap j J x, hxW⟩ = headProj j J x := by
          ext γ; change 2 * ((if γ.1 ∈ J then (1 / 2 : ℝ) else 1) * j x γ.1) = j x γ.1
          simp [γ.2]
        simpa [Ψ, hπ] using he
      rw [h2]
      have hdecomp : headProj j J x = ∑ γ : J, (j x γ.1) • Pi.single γ (1 : ℝ) := by
        ext γ
        simp [headProj, Finset.sum_apply, Pi.single_apply]
      rw [hdecomp, map_sum]
      simp only [map_smul, smul_eq_mul, FunLike.coe_sum, Finset.sum_apply, smul_apply, coordDual]
      refine Finset.sum_congr rfl fun γ _ => mul_comm _ _
    have hcv_eq : c v = z φHead + z φTail := by
      have hv_decomp : v = ∑ γ : J, v γ • Pi.single γ (1 : ℝ) := by
        ext γ; simp [Finset.sum_apply, Pi.single_apply]
      rw [hv_decomp, map_sum, ← map_add, hφ_eq, map_sum]
      refine Finset.sum_congr rfl fun γ _ => by
        simp only [map_smul, smul_eq_mul, v]; ring
    have hzHead : z φHead ≤ (1 / 2 : ℝ) * ∑' γ, (if γ ∈ J then |Ψ (c0Single γ)| else 0) := by
      have hnormH : ‖φHead‖ ≤ ∑' γ, |cHead γ| := by
        calc ‖φHead‖ ≤ ‖l1Dual cHead hcHead_sum‖ * ‖(toC0Sub j hj).toContinuousLinearMap‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ (∑' γ, |cHead γ|) * 1 := mul_le_mul (l1Dual_norm_le cHead hcHead_sum)
              (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
                simp [(toC0Sub j hj).norm_map]) (ContinuousLinearMap.opNorm_nonneg _)
              (tsum_nonneg fun _ => abs_nonneg _)
          _ = ∑' γ, |cHead γ| := mul_one _
      have hhalf : ∑' γ, |cHead γ| = (1 / 2 : ℝ) * ∑' γ, (if γ ∈ J then |Ψ (c0Single γ)| else 0) := by
        rw [← tsum_mul_left]
        congr 1; ext γ; dsimp only [cHead, coeff]
        by_cases hγ : γ ∈ J
        · simp only [hγ, ↓reduceIte, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        · simp [hγ]
      calc z φHead ≤ |z φHead| := le_abs_self _
        _ = ‖z φHead‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖z‖ * ‖φHead‖ := z.le_opNorm φHead
        _ ≤ 1 * ∑' γ, |cHead γ| := mul_le_mul hz1 hnormH (norm_nonneg _) zero_le_one
        _ = (1 / 2 : ℝ) * ∑' γ, (if γ ∈ J then |Ψ (c0Single γ)| else 0) := by rw [one_mul, hhalf]
    have hzTail : z φTail ≤ lam * ∑' γ, (if γ ∈ J then (0 : ℝ) else |Ψ (c0Single γ)|) := by
      have h1 := (le_abs_self _).trans
        (bidual_normer_tail_bound j hj E hδ0 hδ1 J hJ z e heE hz1 hz_dist cTail hcTail_sum
          fun γ hγ => by simp [cTail, hγ])
      have h2 : ∑' γ, |cTail γ| = ∑' γ, (if γ ∈ J then (0 : ℝ) else |Ψ (c0Single γ)|) := by
        congr 1; ext γ; dsimp only [cTail, coeff]
        by_cases hγ : γ ∈ J <;> simp [hγ]
      rwa [h2] at h1
    have hsplit_Ψ : (∑' γ, (if γ ∈ J then |Ψ (c0Single γ)| else 0)) +
        (∑' γ, (if γ ∈ J then (0 : ℝ) else |Ψ (c0Single γ)|)) ≤ ‖c.comp πw‖ := by
      have s1 : Summable (fun γ => if γ ∈ J then |Ψ (c0Single γ)| else 0) :=
        summable_of_ne_finset_zero (s := J) fun γ hγ => by simp [hγ]
      have s2 : Summable (fun γ => if γ ∈ J then (0 : ℝ) else |Ψ (c0Single γ)|) :=
        hΨ_sum.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
          (fun _ => by split_ifs <;> simp)
      rw [← s1.tsum_add s2]
      have heq : (∑' γ, ((if γ ∈ J then |Ψ (c0Single γ)| else 0) +
          if γ ∈ J then (0 : ℝ) else |Ψ (c0Single γ)|)) = ‖Ψ‖ := by
        rw [← hΨ_tsum]; congr 1; ext γ; split_ifs <;> ring
      rw [heq]; exact hΨ_le
    have hhalf_le_lam : (1 / 2 : ℝ) ≤ lam := by dsimp only [lam]; linarith
    have hnn1 : 0 ≤ ∑' γ, (if γ ∈ J then |Ψ (c0Single γ)| else 0) :=
      tsum_nonneg fun _ => by split_ifs <;> positivity
    rw [hcv_eq]
    nlinarith
  have hv_mem : v ∈ closure (πw '' closedBall (0 : W_sub) lam) :=
    finite_goldstine_closure πw v hlam_pos hv_gold
  -- Right inverse of `headProj j J : X →L[ℝ] (J → ℝ)` on its finite-dimensional range `ImJ`
  let ImJ : Submodule ℝ (J → ℝ) := LinearMap.range (headProj j J).toLinearMap
  have hImJ_closed : IsClosed (ImJ : Set (J → ℝ)) := ImJ.closed_of_finiteDimensional
  have hv_ImJ : v ∈ ImJ := by
    have hsub : πw '' closedBall (0 : W_sub) lam ⊆ (ImJ : Set (J → ℝ)) := by
      rintro _ ⟨⟨y, ⟨x, rfl⟩⟩, _, rfl⟩
      refine ⟨x, ?_⟩
      ext γ
      change j x γ.1 = 2 * ((if γ.1 ∈ J then (1 / 2 : ℝ) else 1) * j x γ.1)
      simp [γ.2]
    exact hImJ_closed.closure_subset_iff.mpr hsub hv_mem
  obtain ⟨Slin, hSlin⟩ := (LinearMap.rangeRestrict (headProj j J).toLinearMap).exists_rightInverse_of_surjective
    (LinearMap.range_rangeRestrict _)
  let S : ImJ →L[ℝ] X := Slin.toContinuousLinearMap
  have hgap : 0 < (1 - lam) / (‖S‖ + 1) := div_pos (by linarith) (by positivity)
  rw [Metric.mem_closure_iff] at hv_mem
  obtain ⟨w₀, ⟨⟨y₀, ⟨x₀, hy₀eq⟩⟩, hy₀norm, rfl⟩, hdist⟩ := hv_mem _ hgap
  have hπy₀ : πw ⟨y₀, ⟨x₀, hy₀eq⟩⟩ = headProj j J x₀ := by
    ext γ
    change 2 * y₀ γ.1 = j x₀ γ.1
    rw [← hy₀eq]
    change 2 * ((if γ.1 ∈ J then (1 / 2 : ℝ) else 1) * j x₀ γ.1) = j x₀ γ.1
    simp [γ.2]
  have hdiff_mem : v - headProj j J x₀ ∈ ImJ := ImJ.sub_mem hv_ImJ ⟨x₀, rfl⟩
  let corr : X := S ⟨v - headProj j J x₀, hdiff_mem⟩
  have hcorr_proj : headProj j J corr = v - headProj j J x₀ := by
    have h1 := congrArg (fun f => (f ⟨v - headProj j J x₀, hdiff_mem⟩ : J → ℝ)) hSlin
    simpa [S, corr] using h1
  have hcorr_norm : ‖corr‖ ≤ 1 - lam := by
    have hdn : ‖(⟨v - headProj j J x₀, hdiff_mem⟩ : ImJ)‖ < (1 - lam) / (‖S‖ + 1) := by
      change ‖v - headProj j J x₀‖ < _
      rw [← hπy₀, ← dist_eq_norm]
      exact hdist
    calc ‖corr‖ ≤ ‖S‖ * ‖(⟨v - headProj j J x₀, hdiff_mem⟩ : ImJ)‖ := S.le_opNorm _
      _ ≤ (‖S‖ + 1) * ((1 - lam) / (‖S‖ + 1)) := by
          have h1 : ‖S‖ ≤ ‖S‖ + 1 := by linarith
          exact mul_le_mul h1 hdn.le (norm_nonneg _) (by positivity)
      _ = 1 - lam := mul_div_cancel₀ _ (by positivity)
  let x : X := x₀ + corr
  have hx_head : ∀ γ : J, j x γ.1 = v γ := by
    intro γ
    have h1 := congrFun hcorr_proj γ
    change j corr γ.1 = v γ - j x₀ γ.1 at h1
    change j (x₀ + corr) γ.1 = v γ
    rw [map_add]; change j x₀ γ.1 + j corr γ.1 = v γ; linarith
  have hx_norm : ‖x‖ ≤ 1 := by
    rw [← j.norm_map]
    refine lp.norm_le_of_forall_le zero_le_one fun γ => ?_
    rw [Real.norm_eq_abs]
    by_cases hγ : γ ∈ J
    · rw [hx_head ⟨γ, hγ⟩]
      dsimp only [v]
      calc |z (coordDual j γ)| = ‖z (coordDual j γ)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖z‖ * ‖coordDual j γ‖ := z.le_opNorm _
        _ ≤ 1 * 1 := mul_le_mul hz1 (coordDual_norm_le j γ) (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    · have hx₀_tail : |j x₀ γ| ≤ lam := by
        have h1 : |y₀ γ| ≤ lam := by
          have hy := lp.norm_apply_le_norm ENNReal.top_ne_zero y₀ γ
          rw [Real.norm_eq_abs] at hy
          exact hy.trans (by simpa [mem_closedBall_zero_iff] using hy₀norm)
        rw [← hy₀eq] at h1
        change |(if γ ∈ J then (1 / 2 : ℝ) else 1) * j x₀ γ| ≤ lam at h1
        simpa [hγ] using h1
      have hcorr_le : |j corr γ| ≤ ‖corr‖ := by
        simpa [Real.norm_eq_abs, j.norm_map] using
          lp.norm_apply_le_norm ENNReal.top_ne_zero (j corr) γ
      have hcorr_tail : |j corr γ| ≤ 1 - lam := hcorr_le.trans hcorr_norm
      have htri : |j x γ| ≤ |j x₀ γ| + |j corr γ| := by
        change |j (x₀ + corr) γ| ≤ _; rw [map_add]; exact abs_add_le _ _
      linarith
  refine ⟨x, hx_norm, ?_⟩
  have hRx : R x = ∑ γ ∈ J, u γ * j x γ := by
    rw [hR_fin]
    simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
    rfl
  rw [hRx]
  have h1 : ∑ γ ∈ J, u γ * j x γ = ∑ γ ∈ J, u γ * z (coordDual j γ) :=
    Finset.sum_congr rfl fun γ hγ => by rw [hx_head ⟨γ, hγ⟩]
  rw [h1]
  have h2 : ∑ γ ∈ J, u γ * z (coordDual j γ) = z (∑ γ ∈ J, u γ • coordDual j γ) := by
    rw [map_sum]; refine Finset.sum_congr rfl fun γ _ => by simp [map_smul]
  rw [h2, ← hR_fin, hzR]

/-- **the core construction (finite-head support + attainment from a bidual normer at distance `≤ δ`):**
Fix a finite-dimensional `E : Submodule ℝ X`, `0 < δ < 1`, and a finite head `J : Finset Γ`
with `|j e γ| ≤ (1 - δ) / 2` off `J` for all `e ∈ E` of norm `≤ 2`.
Then EVERY `R : X →L[ℝ] ℝ` admitting `z ∈ B_{X**}` and `e ∈ E` with `z R = ‖R‖` and
`∀ φ, |z φ - φ e| ≤ δ * ‖φ‖` satisfies:
1. `R ∈ Submodule.span ℝ (Set.image (coordDual j) (J : Set Γ))`, and
2. `∃ x : X, ‖x‖ ≤ 1 ∧ R x = ‖R‖`. -/
theorem head_support_and_attains_of_bidual_normer {Γ X : Type*} [DecidableEq Γ]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (j : X →ₗᵢ[ℝ] lp (fun _ : Γ => ℝ) ⊤)
    (hj : ∀ x : X, Tendsto (fun γ : Γ => j x γ) cofinite (𝓝 (0 : ℝ)))
    (E : Submodule ℝ X) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (J : Finset Γ) (hJ : ∀ e ∈ E, ‖e‖ ≤ 2 → ∀ γ : Γ, γ ∉ J → |j e γ| ≤ (1 - δ) / 2)
    (R : X →L[ℝ] ℝ) (z : StrongDual ℝ (StrongDual ℝ X)) (e : X)
    (heE : e ∈ E) (hz1 : ‖z‖ ≤ 1) (hzR : z R = ‖R‖)
    (hz_dist : ∀ φ : X →L[ℝ] ℝ, |z φ - φ e| ≤ δ * ‖φ‖) :
    R ∈ Submodule.span ℝ (Set.image (coordDual j) (J : Set Γ)) ∧
    ∃ x : X, ‖x‖ ≤ 1 ∧ R x = ‖R‖ := by
  obtain ⟨u, hR_fin⟩ := head_expansion_of_bidual_normer j hj E hδ0 hδ1 J hJ R z e heE hz1 hzR hz_dist
  refine ⟨?_, attains_of_head_expansion_bidual_normer j hj E hδ0 hδ1 J hJ R u hR_fin z e heE hz1 hzR hz_dist⟩
  rw [hR_fin]
  exact Submodule.sum_mem _ fun γ hγ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨γ, hγ, rfl⟩)

end FiniteRankC0Subspaces.C0Splitting
