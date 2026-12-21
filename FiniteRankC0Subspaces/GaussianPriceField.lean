/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FiniteRankC0Subspaces.AngularMesh
public import FiniteRankC0Subspaces.Brouwer
public import FiniteRankC0Subspaces.C0Splitting
public import FiniteRankC0Subspaces.GaussianMoments
public import FiniteRankC0Subspaces.LocalGaussian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Topology.Compactness.Compact

/-!
# Gaussian-Averaged Price Field (the core construction)

Formalizes Section 3 of the core construction-local-gaussian.md`:
1. Finite separating family `x : Fin m → X` (`‖x i‖ ≤ 1`) for any finite-dimensional subspace
   `V ⊆ X*`, quadratic regularizer `J_reg β x p = β ∑ i, (p (x i))²`, explicit Fréchet
   derivative `J_grad β x p` with `‖J_grad β x p‖ ≤ 2 β m ‖p‖`, strict convexity on `V`, and
   joint convexity of `W_obj u p = ‖R + T u + p‖ + J_reg β x p`.
2. Unique globally continuous regularized response `regResp` over finite-dimensional coordinates
   `Fin mV → ℝ`, global growth bounds `(6)` (`LocalGaussian.growth`), multidimensional uniform
   `ℓ¹`-splitting on compact balls, splitting price bounds (`LocalGaussian.small_price`), and
   the `δ = 3 / 4` global annihilator inequality on `‖u‖ ≤ 1` via weak*-compact global
   minimization on `E⊥` and `C0Splitting`.
3. Pure-kernel finite-grid Brouwer fixed-point construction (`Brouwer.brouwer_pi_finiteDimensional`
   + product clamped hat interpolation + Cantor diagonal limit on `Fin d → ℚ` +
   `GaussianMoments.gaussConv_lipschitzOn_closedBall` + `gaussConv_tendsto_of_dominated`)
   yielding a continuous equilibrium field `p : ℝ^d → (Fin mV → ℝ)` solving
   `p u = regResp (R + T u) (gaussConv τ p u)` everywhere on `ℝ^d`, together with the
   iterated semigroup inequality `(7)`:
   `(1 / 2) * ‖ι (gaussConv (k * τ) p u) - ι (p u)‖ ≤ gaussConv (k * τ) G u - G u`.
-/

@[expose] public section

namespace FiniteRankC0Subspaces.GaussianPriceField

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace Topology
open FiniteRankC0Subspaces
open FiniteRankC0Subspaces.AngularMesh
open FiniteRankC0Subspaces.Brouwer
open FiniteRankC0Subspaces.C0Splitting
open FiniteRankC0Subspaces.GaussianMoments
open FiniteRankC0Subspaces.LocalGaussian

/-! ### Part 1: Finite separating points and quadratic regularizer `J_reg`, `J_grad` -/

/-- Any sub-submodule `A ⊓ B` of a finite-dimensional subspace `A` is finite-dimensional. -/
theorem finiteDimensional_inf_left {E : Type*} [AddCommGroup E] [Module ℝ E]
    (A B : Submodule ℝ E) [FiniteDimensional ℝ A] :
    FiniteDimensional ℝ (A ⊓ B : Submodule ℝ E) :=
  FiniteDimensional.of_injective (Submodule.inclusion (inf_le_left : A ⊓ B ≤ A))
    (Submodule.inclusion_injective _)

/-- Every finite-dimensional subspace `V ⊆ X*` with `finrank ℝ V ≤ k` is separated by `k`
points in `B_X`. -/
theorem exists_separating_points_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    ∀ (k : ℕ) (V : Submodule ℝ (X →L[ℝ] ℝ)), FiniteDimensional ℝ V → Module.finrank ℝ V ≤ k →
      ∃ x : Fin k → X, (∀ i : Fin k, ‖x i‖ ≤ 1) ∧
        ∀ p ∈ V, (∀ i : Fin k, p (x i) = 0) → p = 0
  | 0, V, _, hdim => by
    have hbot : V = ⊥ := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hdim)
    refine ⟨Fin.elim0, fun i => Fin.elim0 i, fun p hp _ => ?_⟩
    rw [hbot] at hp
    exact hp
  | k + 1, V, hfin, hdim => by
    by_cases hbot : V = ⊥
    · refine ⟨fun _ => 0, fun _ => by simp, fun p hp _ => ?_⟩
      rw [hbot] at hp
      exact hp
    · have hne : ∃ p₀ ∈ V, p₀ ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hbot (le_antisymm (fun p hp => hall p hp) bot_le)
      obtain ⟨p₀, hp₀V, hp₀_ne⟩ := hne
      have hx_ex : ∃ x_raw : X, p₀ x_raw ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hp₀_ne (by ext x; exact hall x)
      obtain ⟨x_raw, hx_ne⟩ := hx_ex
      have hx_raw_ne : x_raw ≠ 0 := fun h0 => hx_ne (by simp [h0])
      have hx_norm_pos : 0 < ‖x_raw‖ := norm_pos_iff.mpr hx_raw_ne
      let x₀ : X := ‖x_raw‖⁻¹ • x_raw
      have hx₀_norm : ‖x₀‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_norm_pos.le),
          inv_mul_cancel₀ hx_norm_pos.ne']
      have hp₀x₀ : p₀ x₀ ≠ 0 := by
        dsimp only [x₀]
        rw [map_smul, smul_eq_mul]
        exact mul_ne_zero (inv_ne_zero hx_norm_pos.ne') hx_ne
      let kerX₀ : Submodule ℝ (X →L[ℝ] ℝ) :=
        { carrier := {p | p x₀ = 0}
          add_mem' := fun {a b} ha hb => by change a x₀ + b x₀ = 0; rw [ha, hb, add_zero]
          zero_mem' := rfl
          smul_mem' := fun c {a} ha => by change c * a x₀ = 0; rw [ha, mul_zero] }
      let V' : Submodule ℝ (X →L[ℝ] ℝ) := V ⊓ kerX₀
      have hV'_le : V' ≤ V := inf_le_left
      have hV'_lt : V' < V := lt_of_le_of_ne hV'_le fun heq => by
        have hp₀' : p₀ ∈ V' := heq ▸ hp₀V
        exact hp₀x₀ hp₀'.2
      have hV'_fin : FiniteDimensional ℝ V' :=
        @finiteDimensional_inf_left (X →L[ℝ] ℝ) _ _ V kerX₀ hfin
      have hV'_dim : Module.finrank ℝ V' ≤ k := by
        have hlt : Module.finrank ℝ V' < Module.finrank ℝ V :=
          Submodule.finrank_lt_finrank_of_lt hV'_lt
        omega
      obtain ⟨x', hx'_norm, hx'_sep⟩ := exists_separating_points_le k V' hV'_fin hV'_dim
      refine ⟨Fin.cons x₀ x', fun i => ?_, fun p hpV hp0 => ?_⟩
      · refine Fin.cases ?_ ?_ i
        · exact hx₀_norm
        · intro j; exact hx'_norm j
      · have hpx₀ : p x₀ = 0 := by simpa using hp0 0
        have hpV' : p ∈ V' := ⟨hpV, hpx₀⟩
        exact hx'_sep p hpV' fun j => by simpa using hp0 j.succ

/-- Every finite-dimensional subspace `V ⊆ X*` admits finitely many points in `B_X`
separating `V`. -/
theorem exists_separating_points {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (V : Submodule ℝ (X →L[ℝ] ℝ)) [FiniteDimensional ℝ V] :
    ∃ (m : ℕ) (x : Fin m → X), (∀ i : Fin m, ‖x i‖ ≤ 1) ∧
      ∀ p ∈ V, (∀ i : Fin m, p (x i) = 0) → p = 0 := by
  obtain ⟨x, hxn, hxs⟩ := exists_separating_points_le (Module.finrank ℝ V) V inferInstance le_rfl
  exact ⟨Module.finrank ℝ V, x, hxn, hxs⟩

/-- Quadratic regularizer `J(p) = β ∑ i, (p (x i))²` on `X*`. -/
noncomputable def J_reg {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (β : ℝ) {m : ℕ} (x : Fin m → X) (p : X →L[ℝ] ℝ) : ℝ :=
  β * ∑ i : Fin m, (p (x i)) ^ 2

/-- Explicit Fréchet derivative `J'(p) : X**` sending `q ↦ 2 β ∑ i, p (x i) * q (x i)`. -/
noncomputable def J_grad {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (β : ℝ) {m : ℕ} (x : Fin m → X) (p : X →L[ℝ] ℝ) : StrongDual ℝ (X →L[ℝ] ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun q => 2 * β * ∑ i : Fin m, p (x i) * q (x i)
      map_add' := fun q₁ q₂ => by
        simp only [add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c q => by
        simp only [smul_apply, smul_eq_mul, RingHom.id_apply]
        have : ∑ i : Fin m, p (x i) * (c * q (x i)) = c * ∑ i : Fin m, p (x i) * q (x i) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
        rw [this]; ring }
    (2 * |β| * ∑ i : Fin m, |p (x i)| * ‖x i‖)
    fun q => by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hsum : |∑ i : Fin m, p (x i) * q (x i)| ≤ (∑ i : Fin m, |p (x i)| * ‖x i‖) * ‖q‖ := by
        calc |∑ i : Fin m, p (x i) * q (x i)|
            ≤ ∑ i : Fin m, |p (x i) * q (x i)| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ i : Fin m, |p (x i)| * |q (x i)| := Finset.sum_congr rfl fun i _ => abs_mul _ _
          _ ≤ ∑ i : Fin m, |p (x i)| * (‖q‖ * ‖x i‖) := Finset.sum_le_sum fun i _ =>
                mul_le_mul_of_nonneg_left
                  (by simpa [Real.norm_eq_abs] using q.le_opNorm (x i)) (abs_nonneg _)
          _ = (∑ i : Fin m, |p (x i)| * ‖x i‖) * ‖q‖ := by
                rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
      calc 2 * |β| * |∑ i : Fin m, p (x i) * q (x i)|
          ≤ 2 * |β| * ((∑ i : Fin m, |p (x i)| * ‖x i‖) * ‖q‖) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = 2 * |β| * (∑ i : Fin m, |p (x i)| * ‖x i‖) * ‖q‖ := by ring

theorem J_grad_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (β : ℝ) {m : ℕ} (x : Fin m → X) (p q : X →L[ℝ] ℝ) :
    J_grad β x p q = 2 * β * ∑ i : Fin m, p (x i) * q (x i) := rfl

theorem J_reg_nonneg {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {β : ℝ} (hβ : 0 ≤ β) {m : ℕ} (x : Fin m → X) (p : X →L[ℝ] ℝ) :
    0 ≤ J_reg β x p :=
  mul_nonneg hβ (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem J_reg_zero {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (β : ℝ) {m : ℕ} (x : Fin m → X) :
    J_reg β x 0 = 0 := by
  simp [J_reg]

theorem J_reg_add {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (β : ℝ) {m : ℕ} (x : Fin m → X) (p q : X →L[ℝ] ℝ) :
    J_reg β x (p + q) = J_reg β x p + J_grad β x p q + J_reg β x q := by
  dsimp only [J_reg, J_grad_apply]
  have h1 : ∑ i : Fin m, (p (x i) + q (x i)) ^ 2 =
      (∑ i : Fin m, (p (x i)) ^ 2) + 2 * (∑ i : Fin m, p (x i) * q (x i)) +
      (∑ i : Fin m, (q (x i)) ^ 2) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  change β * ∑ i : Fin m, (p (x i) + q (x i)) ^ 2 = _
  rw [h1]; ring

theorem J_reg_subgrad {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {β : ℝ} (hβ : 0 ≤ β) {m : ℕ} (x : Fin m → X) (p q : X →L[ℝ] ℝ) :
    J_reg β x p + J_grad β x p q ≤ J_reg β x (p + q) := by
  rw [J_reg_add]; linarith [J_reg_nonneg hβ x q]

theorem J_grad_norm_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {β : ℝ} (hβ : 0 ≤ β) {m : ℕ} {x : Fin m → X} (hx : ∀ i : Fin m, ‖x i‖ ≤ 1)
    (p : X →L[ℝ] ℝ) :
    ‖J_grad β x p‖ ≤ 2 * β * (m : ℝ) * ‖p‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun q => ?_
  rw [J_grad_apply, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_of_nonneg hβ]
  have hsum : |∑ i : Fin m, p (x i) * q (x i)| ≤ (m : ℝ) * ‖p‖ * ‖q‖ := by
    calc |∑ i : Fin m, p (x i) * q (x i)|
        ≤ ∑ i : Fin m, |p (x i) * q (x i)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin m, |p (x i)| * |q (x i)| := Finset.sum_congr rfl fun i _ => abs_mul _ _
      _ ≤ ∑ _i : Fin m, ‖p‖ * ‖q‖ := Finset.sum_le_sum fun i _ => by
            have hp : |p (x i)| ≤ ‖p‖ := by
              calc |p (x i)| = ‖p (x i)‖ := (Real.norm_eq_abs _).symm
                _ ≤ ‖p‖ * ‖x i‖ := p.le_opNorm (x i)
                _ ≤ ‖p‖ * 1 := mul_le_mul_of_nonneg_left (hx i) (norm_nonneg p)
                _ = ‖p‖ := mul_one _
            have hq : |q (x i)| ≤ ‖q‖ := by
              calc |q (x i)| = ‖q (x i)‖ := (Real.norm_eq_abs _).symm
                _ ≤ ‖q‖ * ‖x i‖ := q.le_opNorm (x i)
                _ ≤ ‖q‖ * 1 := mul_le_mul_of_nonneg_left (hx i) (norm_nonneg q)
                _ = ‖q‖ := mul_one _
            exact mul_le_mul hp hq (abs_nonneg _) (norm_nonneg p)
      _ = (m : ℝ) * ‖p‖ * ‖q‖ := by simp [Finset.sum_const, mul_assoc]
  calc 2 * β * |∑ i : Fin m, p (x i) * q (x i)|
      ≤ 2 * β * ((m : ℝ) * ‖p‖ * ‖q‖) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 2 * β * (m : ℝ) * ‖p‖ * ‖q‖ := by ring

theorem J_grad_continuous {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (β : ℝ) {m : ℕ} {x : Fin m → X} (hx : ∀ i : Fin m, ‖x i‖ ≤ 1) (hβ : 0 ≤ β) :
    Continuous (J_grad β x) := by
  let L : (X →L[ℝ] ℝ) →L[ℝ] StrongDual ℝ (X →L[ℝ] ℝ) :=
    LinearMap.mkContinuous
      { toFun := J_grad β x
        map_add' := fun p₁ p₂ => by
          ext r
          simp only [add_apply, J_grad_apply]
          rw [← mul_add, ← Finset.sum_add_distrib]
          congr 1; exact Finset.sum_congr rfl fun i _ => by ring
        map_smul' := fun c p => by
          ext r
          simp only [smul_apply, J_grad_apply, smul_eq_mul, RingHom.id_apply]
          have : ∑ i : Fin m, (c * p (x i)) * r (x i) = c * ∑ i : Fin m, p (x i) * r (x i) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
          rw [this]; ring }
      (2 * β * (m : ℝ)) (J_grad_norm_le hβ hx)
  exact L.continuous

theorem J_reg_continuous {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (β : ℝ) {m : ℕ} (x : Fin m → X) :
    Continuous (J_reg β x) := by
  unfold J_reg
  refine continuous_const.mul (continuous_finsetSum _ fun i _ => ?_)
  exact (ContinuousLinearMap.apply ℝ ℝ (x i)).continuous.pow 2

theorem J_reg_weakDual_continuous {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (β : ℝ) {m : ℕ} (x : Fin m → X) :
    Continuous (fun w : WeakDual ℝ X => J_reg β x (WeakDual.toStrongDual w)) := by
  unfold J_reg
  refine continuous_const.mul (continuous_finsetSum _ fun i _ => ?_)
  exact (WeakDual.eval_continuous (x i)).pow 2

theorem J_reg_convex {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {β : ℝ} (hβ : 0 ≤ β) {m : ℕ} (x : Fin m → X)
    (p₁ p₂ : X →L[ℝ] ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    J_reg β x (a • p₁ + b • p₂) ≤ a * J_reg β x p₁ + b * J_reg β x p₂ := by
  unfold J_reg
  have hterm : ∀ i : Fin m, (a * p₁ (x i) + b * p₂ (x i)) ^ 2 ≤
      a * (p₁ (x i)) ^ 2 + b * (p₂ (x i)) ^ 2 := by
    intro i
    have hdiff : a * (p₁ (x i)) ^ 2 + b * (p₂ (x i)) ^ 2 - (a * p₁ (x i) + b * p₂ (x i)) ^ 2 =
        a * b * (p₁ (x i) - p₂ (x i)) ^ 2 := by
      have ha1 : a = 1 - b := by linarith
      rw [ha1]; ring
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (p₁ (x i) - p₂ (x i)))]
  have hsum : ∑ i : Fin m, ((a • p₁ + b • p₂) (x i)) ^ 2 ≤
      a * ∑ i : Fin m, (p₁ (x i)) ^ 2 + b * ∑ i : Fin m, (p₂ (x i)) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => by simpa [smul_eq_mul] using hterm i
  calc β * ∑ i : Fin m, ((a • p₁ + b • p₂) (x i)) ^ 2
      ≤ β * (a * ∑ i : Fin m, (p₁ (x i)) ^ 2 + b * ∑ i : Fin m, (p₂ (x i)) ^ 2) :=
        mul_le_mul_of_nonneg_left hsum hβ
    _ = a * (β * ∑ i : Fin m, (p₁ (x i)) ^ 2) + b * (β * ∑ i : Fin m, (p₂ (x i)) ^ 2) := by ring

theorem J_reg_strict_midpoint {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {β : ℝ} (hβ : 0 < β) {m : ℕ} {x : Fin m → X}
    {V : Submodule ℝ (X →L[ℝ] ℝ)}
    (hsep : ∀ p ∈ V, (∀ i : Fin m, p (x i) = 0) → p = 0)
    {p₁ p₂ : X →L[ℝ] ℝ} (hp₁ : p₁ ∈ V) (hp₂ : p₂ ∈ V) (hne : p₁ ≠ p₂) :
    J_reg β x ((2 : ℝ)⁻¹ • (p₁ + p₂)) < (J_reg β x p₁ + J_reg β x p₂) / 2 := by
  have hdiff_ne : ∃ i₀ : Fin m, p₁ (x i₀) ≠ p₂ (x i₀) := by
    by_contra hall
    push Not at hall
    have h0 : p₁ - p₂ = 0 := hsep (p₁ - p₂) (V.sub_mem hp₁ hp₂) fun i => by
      change p₁ (x i) - p₂ (x i) = 0; linarith [hall i]
    exact hne (sub_eq_zero.mp h0)
  obtain ⟨i₀, hi₀⟩ := hdiff_ne
  unfold J_reg
  have hterm : ∀ i : Fin m, (((2 : ℝ)⁻¹ • (p₁ + p₂)) (x i)) ^ 2 =
      ((p₁ (x i)) ^ 2 + (p₂ (x i)) ^ 2) / 2 - ((p₁ (x i) - p₂ (x i)) / 2) ^ 2 := by
    intro i; simp only [smul_apply, add_apply, smul_eq_mul]
    ring
  have hsum : ∑ i : Fin m, (((2 : ℝ)⁻¹ • (p₁ + p₂)) (x i)) ^ 2 =
      ((∑ i : Fin m, (p₁ (x i)) ^ 2) + (∑ i : Fin m, (p₂ (x i)) ^ 2)) / 2 -
      ∑ i : Fin m, ((p₁ (x i) - p₂ (x i)) / 2) ^ 2 := by
    rw [← Finset.sum_add_distrib, Finset.sum_div, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => hterm i
  have hpos : 0 < ∑ i : Fin m, ((p₁ (x i) - p₂ (x i)) / 2) ^ 2 := by
    have h1 : 0 < ((p₁ (x i₀) - p₂ (x i₀)) / 2) ^ 2 :=
      sq_pos_of_ne_zero (div_ne_zero (sub_ne_zero.mpr hi₀) (by norm_num))
    have h2 : ((p₁ (x i₀) - p₂ (x i₀)) / 2) ^ 2 ≤ ∑ i : Fin m, ((p₁ (x i) - p₂ (x i)) / 2) ^ 2 :=
      Finset.single_le_sum (f := fun i => ((p₁ (x i) - p₂ (x i)) / 2) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i₀)
    linarith
  rw [hsum]
  nlinarith

/-- Regularized objective `W(L₀, p) + (1 / 2) * ‖p - v‖`. -/
noncomputable def respObj {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (L₀ : X →L[ℝ] ℝ) (β : ℝ) {m : ℕ} (x : Fin m → X) (p v : X →L[ℝ] ℝ) : ℝ :=
  ‖L₀ + p‖ + J_reg β x p + (1 / 2 : ℝ) * ‖p - v‖

/-- Global bounds `(6)` from comparing any candidate `p` against `0` in `respObj`. -/
theorem respObj_growth {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (L₀ : X →L[ℝ] ℝ) {β : ℝ} (hβ : 0 ≤ β) {m : ℕ} (x : Fin m → X) (p v : X →L[ℝ] ℝ)
    (hle : respObj L₀ β x p v ≤ respObj L₀ β x 0 v) :
    (‖L₀ + p‖ + J_reg β x p ≤ ‖L₀‖ + (1 / 2 : ℝ) * ‖p‖) ∧
    ‖p‖ ≤ 4 * ‖L₀‖ ∧
    ‖L₀ + p‖ + J_reg β x p ≤ 3 * ‖L₀‖ := by
  dsimp only [respObj] at hle
  rw [add_zero, J_reg_zero, add_zero, zero_sub, norm_neg] at hle
  have h1 : ‖L₀ + p‖ + J_reg β x p ≤ ‖L₀‖ + (1 / 2 : ℝ) * ‖p‖ := by
    have htri : ‖v‖ - ‖p - v‖ ≤ ‖p‖ := by
      have : v = p - (p - v) := by abel
      have hnv : ‖v‖ ≤ ‖p‖ + ‖p - v‖ := by
        conv_lhs => rw [this]
        exact norm_sub_le p (p - v)
      linarith
    linarith
  have hrev : ‖p‖ - ‖L₀‖ ≤ ‖L₀ + p‖ := by
    have : p = (L₀ + p) - L₀ := by abel
    have hnp : ‖p‖ ≤ ‖L₀ + p‖ + ‖L₀‖ := by
      conv_lhs => rw [this]
      exact norm_sub_le (L₀ + p) L₀
    linarith
  have hW_ge : ‖p‖ - ‖L₀‖ ≤ ‖L₀ + p‖ + J_reg β x p := by linarith [J_reg_nonneg hβ x p]
  obtain ⟨hp4, hW3⟩ := LocalGaussian.growth ‖L₀‖ ‖p‖ (‖L₀ + p‖ + J_reg β x p) hW_ge (by linarith)
  exact ⟨h1, hp4, hW3⟩

/-! ### Part 2: Unique continuous regularized response `regResp` over `Fin mV → ℝ` -/

/-- Existence and uniqueness of the global minimizer of `respObj L₀ β x (ι ·) (ι v)` over
`Fin mV → ℝ`. -/
theorem existsUnique_regResp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {mV m : ℕ} (ι : (Fin mV → ℝ) →L[ℝ] (X →L[ℝ] ℝ)) (hι_inj : Function.Injective ι)
    {β : ℝ} (hβ : 0 < β) {x : Fin m → X}
    (hsep : ∀ p ∈ LinearMap.range ι.toLinearMap, (∀ i : Fin m, p (x i) = 0) → p = 0)
    (L₀ : X →L[ℝ] ℝ) (v : Fin mV → ℝ) :
    ∃! p₀ : Fin mV → ℝ, ∀ q : Fin mV → ℝ,
      respObj L₀ β x (ι p₀) (ι v) ≤ respObj L₀ β x (ι q) (ι v) := by
  obtain ⟨c_coerc, hc_pos, hc_bd⟩ := exists_coercive_bound ι hι_inj
  let R : ℝ := (4 * ‖L₀‖ + 1) / c_coerc
  let K : Set (Fin mV → ℝ) := closedBall (0 : Fin mV → ℝ) R
  have hK_ne : K.Nonempty := ⟨0, mem_closedBall_self (div_nonneg (by positivity) hc_pos.le)⟩
  have hK_comp : IsCompact K := isCompact_closedBall 0 R
  have hcont : Continuous (fun q : Fin mV → ℝ => respObj L₀ β x (ι q) (ι v)) := by
    unfold respObj
    exact (((continuous_const.add ι.continuous).norm).add
      ((J_reg_continuous β x).comp ι.continuous)).add
      (continuous_const.mul (ι.continuous.sub continuous_const).norm)
  obtain ⟨p₀, hp₀K, hp₀min⟩ := hK_comp.exists_isMinOn hK_ne hcont.continuousOn
  have hp₀_glob : ∀ q : Fin mV → ℝ, respObj L₀ β x (ι p₀) (ι v) ≤ respObj L₀ β x (ι q) (ι v) := by
    intro q
    by_cases hqK : q ∈ K
    · exact hp₀min hqK
    · have h0K : (0 : Fin mV → ℝ) ∈ K := mem_closedBall_self (div_nonneg (by positivity) hc_pos.le)
      have hp₀_le0 : respObj L₀ β x (ι p₀) (ι v) ≤ respObj L₀ β x 0 (ι v) := by
        simpa using hp₀min h0K
      by_contra hlt
      push Not at hlt
      have hq_le0 : respObj L₀ β x (ι q) (ι v) ≤ respObj L₀ β x 0 (ι v) := by linarith
      have hq4 := (respObj_growth L₀ hβ.le x (ι q) (ι v) hq_le0).2.1
      have hq_norm : ‖q‖ ≤ R := by
        rw [le_div_iff₀ hc_pos]
        linarith [hc_bd q]
      exact hqK (mem_closedBall_zero_iff.mpr hq_norm)
  refine ⟨p₀, hp₀_glob, fun p₁ hp₁_glob => ?_⟩
  by_contra hne
  have hι_ne : ι p₁ ≠ ι p₀ := fun h => hne (hι_inj h)
  let mid : Fin mV → ℝ := (2 : ℝ)⁻¹ • (p₁ + p₀)
  have hnorm1 : ‖L₀ + ι mid‖ ≤ (‖L₀ + ι p₁‖ + ‖L₀ + ι p₀‖) / 2 := by
    have hm : L₀ + ι mid = (2 : ℝ)⁻¹ • ((L₀ + ι p₁) + (L₀ + ι p₀)) := by
      dsimp only [mid]; rw [map_smul, map_add]; module
    rw [hm, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)]
    linarith [norm_add_le (L₀ + ι p₁) (L₀ + ι p₀)]
  have hnorm2 : ‖ι mid - ι v‖ ≤ (‖ι p₁ - ι v‖ + ‖ι p₀ - ι v‖) / 2 := by
    have hm : ι mid - ι v = (2 : ℝ)⁻¹ • ((ι p₁ - ι v) + (ι p₀ - ι v)) := by
      dsimp only [mid]; rw [map_smul, map_add]; module
    rw [hm, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)]
    linarith [norm_add_le (ι p₁ - ι v) (ι p₀ - ι v)]
  have hJlt : J_reg β x (ι mid) < (J_reg β x (ι p₁) + J_reg β x (ι p₀)) / 2 := by
    have hmeq : ι mid = (2 : ℝ)⁻¹ • (ι p₁ + ι p₀) := by dsimp only [mid]; rw [map_smul, map_add]
    rw [hmeq]
    exact J_reg_strict_midpoint hβ hsep ⟨p₁, rfl⟩ ⟨p₀, rfl⟩ hι_ne
  have hobj_lt : respObj L₀ β x (ι mid) (ι v) <
      (respObj L₀ β x (ι p₁) (ι v) + respObj L₀ β x (ι p₀) (ι v)) / 2 := by
    unfold respObj; linarith
  have h1 := hp₀_glob p₁
  have h2 := hp₁_glob p₀
  have h3 := hp₀_glob mid
  linarith

/-- Unique regularized response `regResp` over `Fin mV → ℝ`. -/
noncomputable def regResp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {mV m : ℕ} (ι : (Fin mV → ℝ) →L[ℝ] (X →L[ℝ] ℝ)) (hι_inj : Function.Injective ι)
    {β : ℝ} (hβ : 0 < β) {x : Fin m → X}
    (hsep : ∀ p ∈ LinearMap.range ι.toLinearMap, (∀ i : Fin m, p (x i) = 0) → p = 0)
    (L₀ : X →L[ℝ] ℝ) (v : Fin mV → ℝ) : Fin mV → ℝ :=
  (existsUnique_regResp ι hι_inj hβ hsep L₀ v).choose

theorem regResp_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {mV m : ℕ} (ι : (Fin mV → ℝ) →L[ℝ] (X →L[ℝ] ℝ)) (hι_inj : Function.Injective ι)
    {β : ℝ} (hβ : 0 < β) {x : Fin m → X}
    (hsep : ∀ p ∈ LinearMap.range ι.toLinearMap, (∀ i : Fin m, p (x i) = 0) → p = 0)
    (L₀ : X →L[ℝ] ℝ) (v q : Fin mV → ℝ) :
    respObj L₀ β x (ι (regResp ι hι_inj hβ hsep L₀ v)) (ι v) ≤
      respObj L₀ β x (ι q) (ι v) :=
  (existsUnique_regResp ι hι_inj hβ hsep L₀ v).choose_spec.1 q

theorem regResp_unique {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {mV m : ℕ} (ι : (Fin mV → ℝ) →L[ℝ] (X →L[ℝ] ℝ)) (hι_inj : Function.Injective ι)
    {β : ℝ} (hβ : 0 < β) {x : Fin m → X}
    (hsep : ∀ p ∈ LinearMap.range ι.toLinearMap, (∀ i : Fin m, p (x i) = 0) → p = 0)
    (L₀ : X →L[ℝ] ℝ) (v p₁ : Fin mV → ℝ)
    (hmin : ∀ q : Fin mV → ℝ, respObj L₀ β x (ι p₁) (ι v) ≤ respObj L₀ β x (ι q) (ι v)) :
    p₁ = regResp ι hι_inj hβ hsep L₀ v :=
  (existsUnique_regResp ι hι_inj hβ hsep L₀ v).choose_spec.2 p₁ hmin

theorem regResp_growth {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {mV m : ℕ} (ι : (Fin mV → ℝ) →L[ℝ] (X →L[ℝ] ℝ)) (hι_inj : Function.Injective ι)
    {β : ℝ} (hβ : 0 < β) {x : Fin m → X}
    (hsep : ∀ p ∈ LinearMap.range ι.toLinearMap, (∀ i : Fin m, p (x i) = 0) → p = 0)
    (L₀ : X →L[ℝ] ℝ) (v : Fin mV → ℝ) :
    (‖L₀ + ι (regResp ι hι_inj hβ hsep L₀ v)‖ + J_reg β x (ι (regResp ι hι_inj hβ hsep L₀ v)) ≤
      ‖L₀‖ + (1 / 2 : ℝ) * ‖ι (regResp ι hι_inj hβ hsep L₀ v)‖) ∧
    ‖ι (regResp ι hι_inj hβ hsep L₀ v)‖ ≤ 4 * ‖L₀‖ ∧
    ‖L₀ + ι (regResp ι hι_inj hβ hsep L₀ v)‖ + J_reg β x (ι (regResp ι hι_inj hβ hsep L₀ v)) ≤
      3 * ‖L₀‖ := by
  have h0 := regResp_le ι hι_inj hβ hsep L₀ v 0
  rw [map_zero] at h0
  exact respObj_growth L₀ hβ.le x _ (ι v) h0

/-- Joint continuity of `(u, v) ↦ regResp (R + T u) v`. -/
theorem regResp_continuous {d : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {mV m : ℕ} (ι : (Fin mV → ℝ) →L[ℝ] (X →L[ℝ] ℝ)) (hι_inj : Function.Injective ι)
    {β : ℝ} (hβ : 0 < β) {x : Fin m → X}
    (hsep : ∀ p ∈ LinearMap.range ι.toLinearMap, (∀ i : Fin m, p (x i) = 0) → p = 0)
    (R : X →L[ℝ] ℝ) (T : EuclideanSpace ℝ (Fin d) →L[ℝ] (X →L[ℝ] ℝ)) :
    Continuous (fun uv : EuclideanSpace ℝ (Fin d) × (Fin mV → ℝ) =>
      regResp ι hι_inj hβ hsep (R + T uv.1) uv.2) := by
  obtain ⟨c_coerc, hc_pos, hc_bd⟩ := exists_coercive_bound ι hι_inj
  rw [continuous_iff_continuousAt]
  intro ⟨u₀, v₀⟩
  let F : EuclideanSpace ℝ (Fin d) × (Fin mV → ℝ) → (Fin mV → ℝ) :=
    fun uv => regResp ι hι_inj hβ hsep (R + T uv.1) uv.2
  by_contra hnot
  rw [ContinuousAt, Filter.tendsto_iff_forall_eventually_mem] at hnot
  push Not at hnot
  obtain ⟨U, hU_nhds, hfreq⟩ := hnot
  obtain ⟨W₀, hW_sub, hW_open, hFW⟩ := _root_.mem_nhds_iff.mp hU_nhds
  let B : Set (EuclideanSpace ℝ (Fin d) × (Fin mV → ℝ)) :=
    closedBall (u₀, v₀) 1
  have hB_nhds : B ∈ 𝓝 (u₀, v₀) := closedBall_mem_nhds _ zero_lt_one
  let filt : Filter (EuclideanSpace ℝ (Fin d) × (Fin mV → ℝ)) :=
    𝓝 (u₀, v₀) ⊓ 𝓟 (B ∩ F ⁻¹' W₀ᶜ)
  have hfilt_ne : filt.NeBot := by
    rw [Filter.inf_principal_neBot_iff]
    intro S hS
    have hSB : S ∩ B ∈ 𝓝 (u₀, v₀) := Filter.inter_mem hS hB_nhds
    have hnot_ev : ¬ ∀ᶠ uv in 𝓝 (u₀, v₀), uv ∈ S ∩ B → F uv ∈ W₀ := by
      intro hev
      apply hfreq
      filter_upwards [hev, hSB] with uv huv hmem
      exact not_not.mpr (hW_sub (huv hmem))
    rw [Filter.not_eventually] at hnot_ev
    obtain ⟨uv, huv⟩ := hnot_ev.exists
    push Not at huv
    exact ⟨uv, huv.1.1, huv.1.2, huv.2⟩
  let M_L : ℝ := ‖R‖ + ‖T‖ * (‖u₀‖ + 1)
  let K : Set (Fin mV → ℝ) := closedBall (0 : Fin mV → ℝ) (4 * M_L / c_coerc)
  have hK_comp : IsCompact K := isCompact_closedBall 0 _
  have hmap_K : Filter.map F filt ≤ 𝓟 K := by
    rw [Filter.le_principal_iff, Filter.mem_map]
    refine Filter.mem_inf_of_right (Filter.mem_principal.mpr ?_)
    intro uv huv
    have hu_le : ‖uv.1‖ ≤ ‖u₀‖ + 1 := by
      have hd : dist uv.1 u₀ ≤ 1 := (le_max_left _ _).trans (mem_closedBall.mp huv.1)
      rw [dist_eq_norm] at hd
      have htri : ‖uv.1‖ ≤ ‖uv.1 - u₀‖ + ‖u₀‖ := by
        have h1 : uv.1 = (uv.1 - u₀) + u₀ := by abel
        conv_lhs => rw [h1]
        exact norm_add_le (uv.1 - u₀) u₀
      linarith
    have hL_le : ‖R + T uv.1‖ ≤ M_L := by
      have h1 : ‖R + T uv.1‖ ≤ ‖R‖ + ‖T uv.1‖ := norm_add_le R (T uv.1)
      have h2 : ‖T uv.1‖ ≤ ‖T‖ * ‖uv.1‖ := T.le_opNorm uv.1
      have h3 : ‖T‖ * ‖uv.1‖ ≤ ‖T‖ * (‖u₀‖ + 1) := mul_le_mul_of_nonneg_left hu_le (norm_nonneg T)
      dsimp only [M_L]; linarith
    have h4 := (regResp_growth ι hι_inj hβ hsep (R + T uv.1) uv.2).2.1
    show F uv ∈ K
    rw [mem_closedBall_zero_iff, le_div_iff₀ hc_pos]
    linarith [hc_bd (F uv)]
  obtain ⟨qstar, _, hclust⟩ := hK_comp.exists_clusterPt hmap_K
  have hqstar_notW : qstar ∉ W₀ := by
    intro hmem
    have hW_mem : W₀ ∈ 𝓝 qstar := hW_open.mem_nhds hmem
    have hWc_mem : W₀ᶜ ∈ Filter.map F filt := by
      rw [Filter.mem_map]
      exact Filter.mem_inf_of_right (Filter.mem_principal.mpr fun uv huv => huv.2)
    have hbot := hclust.nonempty_of_mem (Filter.inter_mem_inf hW_mem hWc_mem)
    obtain ⟨w, hw, hwn⟩ := hbot
    exact hwn hw
  have hqstar_min : ∀ q : Fin mV → ℝ,
      respObj (R + T u₀) β x (ι qstar) (ι v₀) ≤ respObj (R + T u₀) β x (ι q) (ι v₀) := by
    intro q
    by_contra hgt
    push Not at hgt
    set gap : ℝ := respObj (R + T u₀) β x (ι qstar) (ι v₀) - respObj (R + T u₀) β x (ι q) (ι v₀)
    have hgap : 0 < gap := sub_pos.mpr hgt
    let Ψ : (EuclideanSpace ℝ (Fin d) × (Fin mV → ℝ)) × (Fin mV → ℝ) → ℝ :=
      fun z => respObj (R + T z.1.1) β x (ι z.2) (ι z.1.2) -
        respObj (R + T z.1.1) β x (ι q) (ι z.1.2)
    have hΨ_cont : Continuous Ψ := by
      unfold Ψ respObj
      have hL : Continuous (fun z : (EuclideanSpace ℝ (Fin d) × (Fin mV → ℝ)) × (Fin mV → ℝ) =>
          R + T z.1.1) := continuous_const.add (T.continuous.comp (continuous_fst.comp continuous_fst))
      have hιq : Continuous (fun z : (EuclideanSpace ℝ (Fin d) × (Fin mV → ℝ)) × (Fin mV → ℝ) =>
          ι z.2) := ι.continuous.comp continuous_snd
      have hιv : Continuous (fun z : (EuclideanSpace ℝ (Fin d) × (Fin mV → ℝ)) × (Fin mV → ℝ) =>
          ι z.1.2) := ι.continuous.comp (continuous_snd.comp continuous_fst)
      exact (((hL.add hιq).norm.add ((J_reg_continuous β x).comp hιq)).add
        (continuous_const.mul (hιq.sub hιv).norm)).sub
        (((hL.add continuous_const).norm.add continuous_const).add
        (continuous_const.mul (continuous_const.sub hιv).norm))
    have hnhds : {z | 0 < Ψ z} ∈ 𝓝 ((u₀, v₀), qstar) :=
      hΨ_cont.continuousAt.preimage_mem_nhds (Ioi_mem_nhds (show 0 < gap from hgap))
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hnhds
    obtain ⟨S₁, hS₁, S₂, hS₂, hprod⟩ := hnhds
    have hne : (𝓝 qstar ⊓ Filter.map F filt).NeBot := hclust
    have hS₁_filt : S₁ ∈ filt := Filter.mem_inf_of_left hS₁
    have hmem : (S₂ ∩ F '' S₁) ∈ 𝓝 qstar ⊓ Filter.map F filt :=
      Filter.inter_mem_inf hS₂ (Filter.mem_map.mpr (Filter.mem_of_superset hS₁_filt fun uv huv => ⟨uv, huv, rfl⟩))
    obtain ⟨_, h2, ⟨uv, h1, rfl⟩⟩ := hne.nonempty_of_mem hmem
    have hpos : 0 < Ψ (uv, F uv) := hprod ⟨h1, h2⟩
    have hle := regResp_le ι hι_inj hβ hsep (R + T uv.1) uv.2 q
    dsimp only [Ψ, F] at hpos
    linarith
  have heq : qstar = F (u₀, v₀) := regResp_unique ι hι_inj hβ hsep (R + T u₀) v₀ qstar hqstar_min
  exact hqstar_notW (heq ▸ hFW)

/-- Composition helper for `regResp_continuous` avoiding `Prod` topology unification overhead. -/
theorem regResp_continuous_comp {d mV m : ℕ} {α : Type*} [TopologicalSpace α]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (ι : (Fin mV → ℝ) →L[ℝ] (X →L[ℝ] ℝ)) (hι_inj : Function.Injective ι)
    {β : ℝ} (hβ : 0 < β) {x : Fin m → X}
    (hsep : ∀ p ∈ LinearMap.range ι.toLinearMap, (∀ i : Fin m, p (x i) = 0) → p = 0)
    (R : X →L[ℝ] ℝ) (T : EuclideanSpace ℝ (Fin d) →L[ℝ] (X →L[ℝ] ℝ))
    {f : α → EuclideanSpace ℝ (Fin d)} {g : α → (Fin mV → ℝ)}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun a => regResp ι hι_inj hβ hsep (R + T (f a)) (g a)) := by
  have hrc := Metric.continuous_iff.mp (regResp_continuous ι hι_inj hβ hsep R T)
  rw [continuous_iff_continuousAt]
  intro a₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hδ_le⟩ := hrc (f a₀, g a₀) ε hε
  have hf_ev : ∀ᶠ a in 𝓝 a₀, dist (f a) (f a₀) < δ :=
    Metric.tendsto_nhds.mp (hf.continuousAt (x := a₀)) δ hδ
  have hg_ev : ∀ᶠ a in 𝓝 a₀, dist (g a) (g a₀) < δ :=
    Metric.tendsto_nhds.mp (hg.continuousAt (x := a₀)) δ hδ
  filter_upwards [hf_ev, hg_ev] with a hfa hga
  exact hδ_le (f a, g a) (by rw [Prod.dist_eq]; exact max_lt hfa hga)

/-! ### Part 3: Multidimensional uniform splitting & global `δ = 3/4` annihilator inequality -/

/-- Multidimensional uniform `ℓ¹`-splitting on any closed ball `‖u‖ ≤ R₀` and price norm `‖p‖ ≤ B`. -/
theorem multidim_uniform_splitting {Γ X : Type*} {d : ℕ}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (j : X →ₗᵢ[ℝ] lp (fun _ : Γ => ℝ) ⊤)
    (hj : ∀ x : X, Tendsto (fun γ : Γ => j x γ) cofinite (𝓝 (0 : ℝ)))
    (R : X →L[ℝ] ℝ) (T : EuclideanSpace ℝ (Fin d) →L[ℝ] (X →L[ℝ] ℝ))
    {R₀ B ε : ℝ} (_hR₀ : 0 ≤ R₀) (_hB : 0 ≤ B) (hε : 0 < ε) :
    ∃ E : Submodule ℝ X, FiniteDimensional ℝ E ∧
      ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ ≤ R₀ → ∀ p : X →L[ℝ] ℝ,
        (∀ x ∈ E, p x = 0) → ‖p‖ ≤ B →
        ‖R + T u‖ + ‖p‖ - ε ≤ ‖R + T u + p‖ := by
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
  have hpick : ∀ E : Fd, ∃ u : EuclideanSpace ℝ (Fin d), ‖u‖ ≤ R₀ ∧ ∃ p : X →L[ℝ] ℝ,
      (∀ x ∈ E.1, p x = 0) ∧ ‖p‖ ≤ B ∧ ‖R + T u + p‖ < ‖R + T u‖ + ‖p‖ - ε :=
    fun E => hfail E.1 E.2
  choose u_of hu_mem p_of hp_ann hp_norm hbad using hpick
  have hlift : ∀ E : Fd, ∃ Φ : c0Sub Γ →L[ℝ] ℝ,
      (∀ x : X, Φ (toC0Sub j hj x) = (R + T (u_of E) + p_of E) x) ∧
      ‖Φ‖ = ‖R + T (u_of E) + p_of E‖ :=
    fun E => exists_c0Sub_lift j hj (R + T (u_of E) + p_of E)
  choose Φ_of hΦ_ext hΦ_norm using hlift
  let M : ℝ := ‖R‖ + ‖T‖ * R₀ + B
  have hΦ_le : ∀ E : Fd, ‖Φ_of E‖ ≤ M := by
    intro E
    rw [hΦ_norm E]
    calc ‖R + T (u_of E) + p_of E‖
        ≤ ‖R + T (u_of E)‖ + ‖p_of E‖ := norm_add_le _ _
      _ ≤ (‖R‖ + ‖T (u_of E)‖) + B := add_le_add (norm_add_le _ _) (hp_norm E)
      _ ≤ ‖R‖ + ‖T‖ * ‖u_of E‖ + B := by linarith [T.le_opNorm (u_of E)]
      _ ≤ ‖R‖ + ‖T‖ * R₀ + B := by
            have := mul_le_mul_of_nonneg_left (hu_mem E) (norm_nonneg T); linarith
  let K : Set (EuclideanSpace ℝ (Fin d) × WeakDual ℝ (c0Sub Γ)) :=
    closedBall (0 : EuclideanSpace ℝ (Fin d)) R₀ ×ˢ
      {w : WeakDual ℝ (c0Sub Γ) | ‖WeakDual.toStrongDual w‖ ≤ M}
  have hK_comp : IsCompact K :=
    (isCompact_closedBall 0 R₀).prod (weakDual_isCompact_norm_le (Y := c0Sub Γ) M)
  let seq : Fd → EuclideanSpace ℝ (Fin d) × WeakDual ℝ (c0Sub Γ) :=
    fun E => (u_of E, StrongDual.toWeakDual (Φ_of E))
  have hseq_mem : ∀ E : Fd, seq E ∈ K := fun E => ⟨mem_closedBall_zero_iff.mpr (hu_mem E), hΦ_le E⟩
  obtain ⟨⟨u₀, w₀⟩, _, hclust⟩ :=
    hK_comp.exists_clusterPt (f := Filter.map seq atTop)
      (le_principal_iff.mpr (Filter.eventually_map.mpr (Eventually.of_forall hseq_mem)))
  let Φ₀ : c0Sub Γ →L[ℝ] ℝ := WeakDual.toStrongDual w₀
  have hΦ₀_eq : ∀ x : X, Φ₀ (toC0Sub j hj x) = (R + T u₀) x := by
    intro x
    by_contra hne
    set δx : ℝ := |Φ₀ (toC0Sub j hj x) - (R + T u₀) x|
    have hδx : 0 < δx := abs_pos.mpr (sub_ne_zero.mpr hne)
    let Ex : Fd := ⟨Submodule.span ℝ {x}, inferInstance⟩
    let U : Set (EuclideanSpace ℝ (Fin d) × WeakDual ℝ (c0Sub Γ)) :=
      {q | ‖q.1 - u₀‖ * (‖T‖ * ‖x‖ + 1) < δx / 2 ∧
        |WeakDual.toStrongDual q.2 (toC0Sub j hj x) - Φ₀ (toC0Sub j hj x)| < δx / 2}
    have hU_nhds : U ∈ 𝓝 (u₀, w₀) := by
      have h1 : {q : EuclideanSpace ℝ (Fin d) × WeakDual ℝ (c0Sub Γ) |
          ‖q.1 - u₀‖ * (‖T‖ * ‖x‖ + 1) < δx / 2} ∈ 𝓝 (u₀, w₀) := by
        have hc : Continuous (fun q : EuclideanSpace ℝ (Fin d) × WeakDual ℝ (c0Sub Γ) =>
            ‖q.1 - u₀‖ * (‖T‖ * ‖x‖ + 1)) :=
          ((continuous_fst.sub continuous_const).norm).mul continuous_const
        exact hc.continuousAt.preimage_mem_nhds (Iio_mem_nhds (by simp; linarith))
      have h2 : {q : EuclideanSpace ℝ (Fin d) × WeakDual ℝ (c0Sub Γ) |
          |WeakDual.toStrongDual q.2 (toC0Sub j hj x) - Φ₀ (toC0Sub j hj x)| < δx / 2} ∈
          𝓝 (u₀, w₀) := by
        have hc : Continuous (fun q : EuclideanSpace ℝ (Fin d) × WeakDual ℝ (c0Sub Γ) =>
            |WeakDual.toStrongDual q.2 (toC0Sub j hj x) - Φ₀ (toC0Sub j hj x)|) :=
          ((WeakDual.eval_continuous (toC0Sub j hj x)).comp continuous_snd |>.sub
            continuous_const).abs
        exact hc.continuousAt.preimage_mem_nhds (Iio_mem_nhds (by simp [Φ₀]; linarith))
      exact Filter.inter_mem h1 h2
    have hmem : (U ∩ (seq '' Set.Ici Ex)) ∈ 𝓝 (u₀, w₀) ⊓ Filter.map seq atTop :=
      Filter.inter_mem_inf hU_nhds
        (Filter.mem_map.mpr (Filter.eventually_atTop.mpr ⟨Ex, fun E hE => ⟨E, hE, rfl⟩⟩))
    obtain ⟨_, ⟨h1, h2⟩, ⟨E, hExE, rfl⟩⟩ := hclust.nonempty_of_mem hmem
    have hpx : p_of E x = 0 := hp_ann E x (hExE (Submodule.subset_span (Set.mem_singleton x)))
    have hev : Φ_of E (toC0Sub j hj x) = (R + T (u_of E)) x := by
      rw [hΦ_ext E x]; simp [hpx]
    have hdiff : |(R + T (u_of E)) x - (R + T u₀) x| < δx / 2 := by
      have hrw : (R + T (u_of E)) x - (R + T u₀) x = T (u_of E - u₀) x := by
        simp [map_sub]
      rw [hrw]
      calc |T (u_of E - u₀) x| = ‖T (u_of E - u₀) x‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖T (u_of E - u₀)‖ * ‖x‖ := (T _).le_opNorm x
        _ ≤ (‖T‖ * ‖u_of E - u₀‖) * ‖x‖ :=
              mul_le_mul_of_nonneg_right (T.le_opNorm _) (norm_nonneg x)
        _ = ‖u_of E - u₀‖ * (‖T‖ * ‖x‖) := by ring
        _ ≤ ‖u_of E - u₀‖ * (‖T‖ * ‖x‖ + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
        _ < δx / 2 := h1
    have h2' : |(R + T (u_of E)) x - Φ₀ (toC0Sub j hj x)| < δx / 2 := by
      simpa [seq, hev] using h2
    have htri : δx ≤ |(R + T (u_of E)) x - Φ₀ (toC0Sub j hj x)| +
        |(R + T (u_of E)) x - (R + T u₀) x| := by
      dsimp only [δx]
      rw [abs_sub_comm ((R + T (u_of E)) x) (Φ₀ (toC0Sub j hj x))]
      exact abs_sub_le (Φ₀ (toC0Sub j hj x)) ((R + T (u_of E)) x) ((R + T u₀) x)
    linarith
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
  let δc : ℝ := ε / (8 * ((F.card : ℝ) + 1))
  have hF1_pos : (0 : ℝ) < (F.card : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) F.card]
  have hδc : 0 < δc := div_pos hε (mul_pos (by norm_num) hF1_pos)
  let V : Set (EuclideanSpace ℝ (Fin d) × WeakDual ℝ (c0Sub Γ)) :=
    {q | ‖q.1 - u₀‖ * (‖T‖ + 1) < ε / 8 ∧
      ∀ γ ∈ F, |WeakDual.toStrongDual q.2 (c0Single γ) - Φ₀ (c0Single γ)| < δc}
  have hV_nhds : V ∈ 𝓝 (u₀, w₀) := by
    have h1 : {q : EuclideanSpace ℝ (Fin d) × WeakDual ℝ (c0Sub Γ) |
        ‖q.1 - u₀‖ * (‖T‖ + 1) < ε / 8} ∈ 𝓝 (u₀, w₀) := by
      have hc : Continuous (fun q : EuclideanSpace ℝ (Fin d) × WeakDual ℝ (c0Sub Γ) =>
          ‖q.1 - u₀‖ * (‖T‖ + 1)) :=
        ((continuous_fst.sub continuous_const).norm).mul continuous_const
      exact hc.continuousAt.preimage_mem_nhds (Iio_mem_nhds (by simp; linarith))
    have h2 : {q : EuclideanSpace ℝ (Fin d) × WeakDual ℝ (c0Sub Γ) |
        ∀ γ ∈ F, |WeakDual.toStrongDual q.2 (c0Single γ) - Φ₀ (c0Single γ)| < δc} ∈ 𝓝 (u₀, w₀) := by
      rw [show {q : EuclideanSpace ℝ (Fin d) × WeakDual ℝ (c0Sub Γ) |
          ∀ γ ∈ F, |WeakDual.toStrongDual q.2 (c0Single γ) - Φ₀ (c0Single γ)| < δc} =
          ⋂ γ ∈ F, {q | |WeakDual.toStrongDual q.2 (c0Single γ) - Φ₀ (c0Single γ)| < δc} by
        ext q; simp]
      exact (Filter.biInter_mem F.finite_toSet).mpr fun γ _ => by
        have hc : Continuous (fun q : EuclideanSpace ℝ (Fin d) × WeakDual ℝ (c0Sub Γ) =>
            |WeakDual.toStrongDual q.2 (c0Single γ) - Φ₀ (c0Single γ)|) :=
          ((WeakDual.eval_continuous (c0Single γ)).comp continuous_snd |>.sub
            continuous_const).abs
        exact hc.continuousAt.preimage_mem_nhds (Iio_mem_nhds (by simp [Φ₀, hδc]))
    exact Filter.inter_mem h1 h2
  have hmemV : (V ∩ Set.range seq) ∈ 𝓝 (u₀, w₀) ⊓ Filter.map seq atTop :=
    Filter.inter_mem_inf hV_nhds (Filter.mem_map.mpr (Eventually.of_forall fun E => ⟨E, rfl⟩))
  obtain ⟨_, ⟨huE, hFE⟩, ⟨E, rfl⟩⟩ := hclust.nonempty_of_mem hmemV
  obtain ⟨hsumE, htsumE, _⟩ := c0Sub_dual_l1 (Φ_of E)
  obtain ⟨hsumD, htsumD, _⟩ := c0Sub_dual_l1 (Φ_of E - Φ₀)
  have hhead_err : ∑ γ ∈ F, |Φ_of E (c0Single γ) - Φ₀ (c0Single γ)| < ε / 8 := by
    calc ∑ γ ∈ F, |Φ_of E (c0Single γ) - Φ₀ (c0Single γ)|
        ≤ ∑ _γ ∈ F, δc := Finset.sum_le_sum fun γ hγ => (hFE γ hγ).le
      _ = (F.card : ℝ) * δc := by simp only [Finset.sum_const, nsmul_eq_mul]
      _ < ((F.card : ℝ) + 1) * δc := by nlinarith
      _ = ε / 8 := by dsimp only [δc]; rw [← div_div, mul_div_cancel₀ _ hF1_pos.ne']
  have hL_diff : ‖(R + T (u_of E)) - (R + T u₀)‖ < ε / 8 := by
    have hrw : (R + T (u_of E)) - (R + T u₀) = T (u_of E - u₀) := by rw [map_sub]; abel
    rw [hrw]
    calc ‖T (u_of E - u₀)‖ ≤ ‖T‖ * ‖u_of E - u₀‖ := T.le_opNorm _
      _ ≤ (‖T‖ + 1) * ‖u_of E - u₀‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ = ‖u_of E - u₀‖ * (‖T‖ + 1) := mul_comm _ _
      _ < ε / 8 := huE
  have hΦ₀_ge : ‖R + T u₀‖ ≤ ‖Φ₀‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg Φ₀) fun x => ?_
    rw [← hΦ₀_eq x]
    calc ‖Φ₀ (toC0Sub j hj x)‖ ≤ ‖Φ₀‖ * ‖toC0Sub j hj x‖ := Φ₀.le_opNorm _
      _ = ‖Φ₀‖ * ‖x‖ := by rw [(toC0Sub j hj).norm_map]
  have hdiff_ge : ‖p_of E‖ - ε / 8 ≤ ‖Φ_of E - Φ₀‖ := by
    have hrest_le : ‖(R + T (u_of E) + p_of E) - (R + T u₀)‖ ≤ ‖Φ_of E - Φ₀‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (Φ_of E - Φ₀)) fun x => ?_
      have heq : ((R + T (u_of E) + p_of E) - (R + T u₀)) x = (Φ_of E - Φ₀) (toC0Sub j hj x) := by
        simp [hΦ_ext E x, hΦ₀_eq x]
      rw [heq]
      calc ‖(Φ_of E - Φ₀) (toC0Sub j hj x)‖ ≤ ‖Φ_of E - Φ₀‖ * ‖toC0Sub j hj x‖ :=
            (Φ_of E - Φ₀).le_opNorm _
        _ = ‖Φ_of E - Φ₀‖ * ‖x‖ := by rw [(toC0Sub j hj).norm_map]
    have htri : ‖p_of E‖ ≤ ‖(R + T (u_of E) + p_of E) - (R + T u₀)‖ +
        ‖(R + T (u_of E)) - (R + T u₀)‖ := by
      have hrw : p_of E = ((R + T (u_of E) + p_of E) - (R + T u₀)) -
          ((R + T (u_of E)) - (R + T u₀)) := by abel
      conv_lhs => rw [hrw]
      exact norm_sub_le _ _
    linarith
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
      rw [← h1.tsum_add h2]; congr 1; ext γ; split_ifs <;> ring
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
    · simp only [hγ, ↓reduceIte, sub_apply]; exact abs_sub _ _
  have hE_split := htail_eq (fun γ => Φ_of E (c0Single γ)) hsumE
  have h0_split := htail_eq (fun γ => Φ₀ (c0Single γ)) hsum0
  have hD_split := htail_eq (fun γ => (Φ_of E - Φ₀) (c0Single γ)) hsumD
  have hD_head : ∑ γ ∈ F, |(Φ_of E - Φ₀) (c0Single γ)| =
      ∑ γ ∈ F, |Φ_of E (c0Single γ) - Φ₀ (c0Single γ)| :=
    Finset.sum_congr rfl fun _ _ => rfl
  have hnorm_diff : ‖R + T (u_of E)‖ ≤ ‖R + T u₀‖ + ε / 8 := by
    have : R + T (u_of E) = (R + T u₀) + ((R + T (u_of E)) - (R + T u₀)) := by abel
    have htri := norm_add_le (R + T u₀) ((R + T (u_of E)) - (R + T u₀))
    rw [← this] at htri; linarith
  have hbadE := hbad E
  rw [hΦ_norm E] at htsumE
  linarith

/-- Splitting bounds on price norm and regularized value (the core construction via `LocalGaussian.small_price`). -/
theorem splitting_price_bounds {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {L₀ p : X →L[ℝ] ℝ} {Jval e : ℝ}
    (hJnn : 0 ≤ Jval) (hsplit : ‖L₀‖ + ‖p‖ - e ≤ ‖L₀ + p‖)
    (hupper : ‖L₀ + p‖ + Jval ≤ ‖L₀‖ + (1 / 2 : ℝ) * ‖p‖) :
    ‖p‖ ≤ 2 * e ∧ |‖L₀ + p‖ + Jval - ‖L₀‖| ≤ e := by
  have hlower : ‖L₀‖ + ‖p‖ - e ≤ ‖L₀ + p‖ + Jval := by linarith
  obtain ⟨hp2e, hhi⟩ := LocalGaussian.small_price e ‖L₀‖ ‖p‖ (‖L₀ + p‖ + Jval) hlower (by linarith)
  exact ⟨hp2e, abs_le.mpr ⟨by linarith [norm_nonneg p], by linarith⟩⟩

/-- **the core construction (`δ = 3 / 4` global annihilator inequality on `‖u‖ ≤ 1`):**
For finite-dimensional `E : Submodule ℝ X`, `δ = 3 / 4` finite head `J_E`,
`V = E⊥ ⊓ span ({R} ∪ range T ∪ coordDual j '' J_E)`, injective `ι : (Fin mV → ℝ) →L[ℝ] X*`
with `range ι = V`, separating `x : Fin m → X` (`‖x i‖ ≤ 1`), and `β > 0` small enough that
`2 * β * m * (4 * (‖R‖ + ‖T‖)) ≤ 1 / 4`, for EVERY `u` with `‖u‖ ≤ 1` and EVERY `v : Fin mV → ℝ`,
the unique `V`-minimizer `p = ι (regResp (R + T u) v)` satisfies the global `3/4`-annihilator
inequality `∀ w ∈ E⊥, ‖(R + T u) + p‖ ≤ ‖(R + T u) + p + w‖ + (3 / 4) * ‖w‖`. -/
theorem regResp_global_annihilator_gap {Γ X : Type*} {d mV m : ℕ} [DecidableEq Γ]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (j : X →ₗᵢ[ℝ] lp (fun _ : Γ => ℝ) ⊤)
    (hj : ∀ x : X, Tendsto (fun γ : Γ => j x γ) cofinite (𝓝 (0 : ℝ)))
    (E : Submodule ℝ X) [FiniteDimensional ℝ E]
    (J_E : Finset Γ)
    (hJ_E : ∀ e ∈ E, ‖e‖ ≤ 2 → ∀ γ : Γ, γ ∉ J_E → |j e γ| ≤ (1 - (3 / 4 : ℝ)) / 2)
    (R : X →L[ℝ] ℝ) (T : EuclideanSpace ℝ (Fin d) →L[ℝ] (X →L[ℝ] ℝ))
    (ι : (Fin mV → ℝ) →L[ℝ] (X →L[ℝ] ℝ)) (hι_inj : Function.Injective ι)
    (hι_ann : ∀ q : Fin mV → ℝ, ∀ e ∈ E, ι q e = 0)
    (hι_head : ∀ p : X →L[ℝ] ℝ, (∀ e ∈ E, p e = 0) →
      p ∈ Submodule.span ℝ (({R} ∪ Set.range T) ∪ Set.image (coordDual j) (J_E : Set Γ)) →
      p ∈ LinearMap.range ι.toLinearMap)
    {β : ℝ} (hβ : 0 < β) {x : Fin m → X} (hx : ∀ i : Fin m, ‖x i‖ ≤ 1)
    (hsep : ∀ p ∈ LinearMap.range ι.toLinearMap, (∀ i : Fin m, p (x i) = 0) → p = 0)
    (hβ_small : 2 * β * (m : ℝ) * (4 * (‖R‖ + ‖T‖)) ≤ 1 / 4)
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ ≤ 1) (v : Fin mV → ℝ) :
    ∀ w : X →L[ℝ] ℝ, (∀ e ∈ E, w e = 0) →
      ‖(R + T u) + ι (regResp ι hι_inj hβ hsep (R + T u) v)‖ ≤
        ‖(R + T u) + ι (regResp ι hι_inj hβ hsep (R + T u) v) + w‖ + (3 / 4 : ℝ) * ‖w‖ := by
  set L₀ : X →L[ℝ] ℝ := R + T u
  -- Minimize `respObj L₀ β x · (ι v)` over the weak*-compact set `K_D = {p ∈ E⊥ | ‖p‖ ≤ 4 ‖L₀‖}`
  let K_D : Set (WeakDual ℝ X) :=
    {w : WeakDual ℝ X | ‖WeakDual.toStrongDual w‖ ≤ 4 * ‖L₀‖ ∧
      ∀ e ∈ E, WeakDual.toStrongDual w e = 0}
  have hKD_ne : K_D.Nonempty := ⟨0, ⟨by simp, fun _ _ => rfl⟩⟩
  have hKD_closed : IsClosed K_D := by
    have h1 : IsClosed {w : WeakDual ℝ X | ‖WeakDual.toStrongDual w‖ ≤ 4 * ‖L₀‖} :=
      (weakDual_isCompact_norm_le (Y := X) (4 * ‖L₀‖)).isClosed
    have h2 : IsClosed {w : WeakDual ℝ X | ∀ e ∈ E, WeakDual.toStrongDual w e = 0} := by
      rw [show {w : WeakDual ℝ X | ∀ e ∈ E, WeakDual.toStrongDual w e = 0} =
          ⋂ e : E, {w : WeakDual ℝ X | WeakDual.toStrongDual w e.1 = 0} by ext w; simp]
      exact isClosed_iInter fun e => isClosed_eq (WeakDual.eval_continuous e.1) continuous_const
    exact h1.inter h2
  have hKD_comp : IsCompact K_D :=
    (weakDual_isCompact_norm_le (Y := X) (4 * ‖L₀‖)).of_isClosed_subset hKD_closed fun _ hw => hw.1
  -- Weak*-lower semicontinuity of `w ↦ respObj L₀ β x (toStrongDual w) (ι v)`
  have hlsc_norm : ∀ a : X →L[ℝ] ℝ,
      LowerSemicontinuous (fun w : WeakDual ℝ X => ‖WeakDual.toStrongDual w + a‖) := by
    intro a
    rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro r
    have heq : (fun w : WeakDual ℝ X => ‖WeakDual.toStrongDual w + a‖) ⁻¹' Set.Iic r =
        ⋂ x : {y : X // ‖y‖ ≤ 1}, {w : WeakDual ℝ X | |WeakDual.toStrongDual w x.1 + a x.1| ≤ r} := by
      ext w
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_iInter, Set.mem_ofPred_eq]
      constructor
      · intro h ⟨y, hy⟩
        calc |WeakDual.toStrongDual w y + a y| = ‖(WeakDual.toStrongDual w + a) y‖ :=
              (Real.norm_eq_abs _).symm
          _ ≤ ‖WeakDual.toStrongDual w + a‖ * ‖y‖ := (WeakDual.toStrongDual w + a).le_opNorm y
          _ ≤ ‖WeakDual.toStrongDual w + a‖ * 1 :=
                mul_le_mul_of_nonneg_left hy (norm_nonneg _)
          _ ≤ r := by linarith
      · intro h
        have hr0 : 0 ≤ r := by
          have h0 := h ⟨0, by simp⟩
          simpa using h0
        refine ContinuousLinearMap.opNorm_le_bound _ hr0 fun y => ?_
        by_cases hy0 : y = 0
        · simp [hy0]
        · have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
          have hu_le : ‖‖y‖⁻¹ • y‖ ≤ 1 := by
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hypos.le), inv_mul_cancel₀ hypos.ne']
          have h1 := h ⟨‖y‖⁻¹ • y, hu_le⟩
          rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← mul_add, abs_mul,
            abs_of_pos (inv_pos.mpr hypos)] at h1
          have h2 := mul_le_mul_of_nonneg_left h1 hypos.le
          rw [← mul_assoc, mul_inv_cancel₀ hypos.ne', one_mul] at h2
          rw [Real.norm_eq_abs]
          simpa [mul_comm] using h2
    rw [heq]
    exact isClosed_iInter fun y =>
      isClosed_le ((WeakDual.eval_continuous y.1).add continuous_const).abs continuous_const
  have hlsc_obj : LowerSemicontinuous
      (fun w : WeakDual ℝ X => respObj L₀ β x (WeakDual.toStrongDual w) (ι v)) := by
    have h1 : LowerSemicontinuous (fun w : WeakDual ℝ X => ‖L₀ + WeakDual.toStrongDual w‖) := by
      simpa [add_comm] using hlsc_norm L₀
    have h2 : LowerSemicontinuous (fun w : WeakDual ℝ X => J_reg β x (WeakDual.toStrongDual w)) :=
      (J_reg_weakDual_continuous β x).lowerSemicontinuous
    have h3 : LowerSemicontinuous
        (fun w : WeakDual ℝ X => (1 / 2 : ℝ) * ‖WeakDual.toStrongDual w - ι v‖) := by
      have hsub : LowerSemicontinuous (fun w : WeakDual ℝ X => ‖WeakDual.toStrongDual w - ι v‖) := by
        simpa [sub_eq_add_neg] using hlsc_norm (-ι v)
      rw [lowerSemicontinuous_iff_isClosed_preimage] at hsub ⊢
      intro r
      have heq : (fun w : WeakDual ℝ X => (1 / 2 : ℝ) * ‖WeakDual.toStrongDual w - ι v‖) ⁻¹' Set.Iic r =
          (fun w : WeakDual ℝ X => ‖WeakDual.toStrongDual w - ι v‖) ⁻¹' Set.Iic (2 * r) := by
        ext w; simp only [Set.mem_preimage, Set.mem_Iic]; constructor <;> intro h <;> linarith
      rw [heq]; exact hsub (2 * r)
    exact (h1.add h2).add h3
  -- Compact attainment of a nonnegative lower-semicontinuous function on `K_D`
  let obj : WeakDual ℝ X → ℝ := fun w => respObj L₀ β x (WeakDual.toStrongDual w) (ι v)
  have hobj_nn : ∀ w, 0 ≤ obj w := fun w => by
    dsimp only [obj, respObj]
    have h1 := norm_nonneg (L₀ + WeakDual.toStrongDual w)
    have h2 := J_reg_nonneg hβ.le x (WeakDual.toStrongDual w)
    have h3 := norm_nonneg (WeakDual.toStrongDual w - ι v)
    linarith
  have hobj_bdd : BddBelow (obj '' K_D) := ⟨0, by rintro _ ⟨w, _, rfl⟩; exact hobj_nn w⟩
  set infVal : ℝ := sInf (obj '' K_D)
  have hsub_ne : ∀ n : ℕ, (K_D ∩ obj ⁻¹' Set.Iic (infVal + 1 / ((n : ℝ) + 1))).Nonempty := by
    intro n
    have hlt : infVal < infVal + 1 / ((n : ℝ) + 1) := by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    obtain ⟨y, ⟨w, hwK, rfl⟩, hy⟩ := exists_lt_of_csInf_lt (hKD_ne.image obj) hlt
    exact ⟨w, hwK, hy.le⟩
  have hsub_closed : ∀ n : ℕ, IsClosed (K_D ∩ obj ⁻¹' Set.Iic (infVal + 1 / ((n : ℝ) + 1))) :=
    fun n => hKD_closed.inter ((lowerSemicontinuous_iff_isClosed_preimage.mp hlsc_obj) _)
  have hsub_comp : ∀ n : ℕ, IsCompact (K_D ∩ obj ⁻¹' Set.Iic (infVal + 1 / ((n : ℝ) + 1))) :=
    fun n => hKD_comp.of_isClosed_subset (hsub_closed n) Set.inter_subset_left
  have hsub_anti : Antitone (fun n : ℕ => K_D ∩ obj ⁻¹' Set.Iic (infVal + 1 / ((n : ℝ) + 1))) := by
    intro a b hab w hw
    refine ⟨hw.1, le_trans hw.2 ?_⟩
    have h1 : (a : ℝ) + 1 ≤ (b : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hab 1
    have h2 : 1 / ((b : ℝ) + 1) ≤ 1 / ((a : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) h1
    linarith
  obtain ⟨w₀, hw₀_inter⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    _ (fun n => hsub_anti (Nat.le_succ n)) hsub_ne (hsub_comp 0) hsub_closed
  have hw₀K : w₀ ∈ K_D := (Set.mem_iInter.mp hw₀_inter 0).1
  have hw₀_le_inf : obj w₀ ≤ infVal := by
    have hstep : ∀ n : ℕ, obj w₀ ≤ infVal + 1 / ((n : ℝ) + 1) :=
      fun n => (Set.mem_iInter.mp hw₀_inter n).2
    have htend : Tendsto (fun n : ℕ => infVal + 1 / ((n : ℝ) + 1)) atTop (𝓝 (infVal + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
    rw [add_zero] at htend
    exact ge_of_tendsto htend (Eventually.of_forall hstep)
  have hw₀min : ∀ w ∈ K_D, obj w₀ ≤ obj w :=
    fun w hw => hw₀_le_inf.trans (csInf_le hobj_bdd ⟨w, hw, rfl⟩)
  set p₀ : X →L[ℝ] ℝ := WeakDual.toStrongDual w₀
  have hp₀_ann : ∀ e ∈ E, p₀ e = 0 := hw₀K.2
  have hp₀_glob : ∀ p : X →L[ℝ] ℝ, (∀ e ∈ E, p e = 0) →
      respObj L₀ β x p₀ (ι v) ≤ respObj L₀ β x p (ι v) := by
    intro p hp_ann
    by_cases hp4 : ‖p‖ ≤ 4 * ‖L₀‖
    · exact hw₀min (StrongDual.toWeakDual p) ⟨hp4, hp_ann⟩
    · have hle0 : respObj L₀ β x p₀ (ι v) ≤ respObj L₀ β x 0 (ι v) :=
        hw₀min 0 ⟨by simp, fun _ _ => rfl⟩
      by_contra hlt
      push Not at hlt
      have hp_le0 : respObj L₀ β x p (ι v) ≤ respObj L₀ β x 0 (ι v) := by linarith
      exact hp4 (respObj_growth L₀ hβ.le x p (ι v) hp_le0).2.1
  have hp₀_norm : ‖p₀‖ ≤ 4 * (‖R‖ + ‖T‖) := by
    have hL₀ : ‖L₀‖ ≤ ‖R‖ + ‖T‖ := by
      have h1 := norm_add_le R (T u)
      have h2 := T.le_opNorm u
      have h3 := mul_le_mul_of_nonneg_left hu (norm_nonneg T)
      dsimp only [L₀]; linarith
    linarith [hw₀K.1]
  have hgrad_le : ‖J_grad β x p₀‖ ≤ 1 / 4 := by
    calc ‖J_grad β x p₀‖ ≤ 2 * β * (m : ℝ) * ‖p₀‖ := J_grad_norm_le hβ.le hx p₀
      _ ≤ 2 * β * (m : ℝ) * (4 * (‖R‖ + ‖T‖)) := mul_le_mul_of_nonneg_left hp₀_norm (by positivity)
      _ ≤ 1 / 4 := hβ_small
  -- First-order directional optimality along `p₀ + t • w` (`t ↓ 0`) gives the `3/4` gap!
  have hp₀_gap : ∀ w : X →L[ℝ] ℝ, (∀ e ∈ E, w e = 0) →
      ‖L₀ + p₀‖ ≤ ‖L₀ + p₀ + w‖ + (3 / 4 : ℝ) * ‖w‖ := by
    intro w hw_ann
    have hstep : ∀ t : ℝ, 0 < t → t ≤ 1 →
        ‖L₀ + p₀‖ ≤ ‖L₀ + p₀ + w‖ + (3 / 4 : ℝ) * ‖w‖ + t * J_reg β x w := by
      intro t ht0 ht1
      have hmin_t := hp₀_glob (p₀ + t • w) fun e he => by
        simp [hp₀_ann e he, hw_ann e he]
      dsimp only [respObj] at hmin_t
      have hconv_norm : ‖L₀ + (p₀ + t • w)‖ ≤ (1 - t) * ‖L₀ + p₀‖ + t * ‖L₀ + p₀ + w‖ := by
        have hrew : L₀ + (p₀ + t • w) = (1 - t) • (L₀ + p₀) + t • (L₀ + p₀ + w) := by module
        rw [hrew]
        calc ‖(1 - t) • (L₀ + p₀) + t • (L₀ + p₀ + w)‖
            ≤ ‖(1 - t) • (L₀ + p₀)‖ + ‖t • (L₀ + p₀ + w)‖ := norm_add_le _ _
          _ = (1 - t) * ‖L₀ + p₀‖ + t * ‖L₀ + p₀ + w‖ := by
                rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
                  Real.norm_of_nonneg ht0.le]
      have hJ_exp : J_reg β x (p₀ + t • w) =
          J_reg β x p₀ + t * J_grad β x p₀ w + t ^ 2 * J_reg β x w := by
        rw [J_reg_add, map_smul, smul_eq_mul]
        have hJ_smul : J_reg β x (t • w) = t ^ 2 * J_reg β x w := by
          unfold J_reg
          have : ∑ i : Fin m, ((t • w) (x i)) ^ 2 = t ^ 2 * ∑ i : Fin m, (w (x i)) ^ 2 := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => by simp [smul_eq_mul]; ring
          rw [this]; ring
        rw [hJ_smul]
      have hv_tri : ‖(p₀ + t • w) - ι v‖ ≤ ‖p₀ - ι v‖ + t * ‖w‖ := by
        have hrew : (p₀ + t • w) - ι v = (p₀ - ι v) + t • w := by abel
        rw [hrew]
        calc ‖(p₀ - ι v) + t • w‖ ≤ ‖p₀ - ι v‖ + ‖t • w‖ := norm_add_le _ _
          _ = ‖p₀ - ι v‖ + t * ‖w‖ := by rw [norm_smul, Real.norm_of_nonneg ht0.le]
      have hgrad_w : J_grad β x p₀ w ≤ (1 / 4 : ℝ) * ‖w‖ := by
        calc J_grad β x p₀ w ≤ |J_grad β x p₀ w| := le_abs_self _
          _ = ‖J_grad β x p₀ w‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖J_grad β x p₀‖ * ‖w‖ := (J_grad β x p₀).le_opNorm w
          _ ≤ (1 / 4 : ℝ) * ‖w‖ := mul_le_mul_of_nonneg_right hgrad_le (norm_nonneg w)
      have hcomb : t * ‖L₀ + p₀‖ ≤
          t * ‖L₀ + p₀ + w‖ + t * ((3 / 4 : ℝ) * ‖w‖) + t ^ 2 * J_reg β x w := by
        nlinarith [mul_le_mul_of_nonneg_left hgrad_w ht0.le]
      have hdiv := div_le_div_of_nonneg_right hcomb ht0.le
      have hlhs : t * ‖L₀ + p₀‖ / t = ‖L₀ + p₀‖ := mul_div_cancel_left₀ _ ht0.ne'
      have hrhs : (t * ‖L₀ + p₀ + w‖ + t * ((3 / 4 : ℝ) * ‖w‖) + t ^ 2 * J_reg β x w) / t =
          ‖L₀ + p₀ + w‖ + (3 / 4 : ℝ) * ‖w‖ + t * J_reg β x w := by
        field_simp [ht0.ne']
      linarith
    by_contra hlt
    push Not at hlt
    set δ : ℝ := ‖L₀ + p₀‖ - (‖L₀ + p₀ + w‖ + (3 / 4 : ℝ) * ‖w‖)
    have hδ : 0 < δ := sub_pos.mpr hlt
    set t : ℝ := min 1 (δ / (2 * (J_reg β x w + 1)))
    have ht0 : 0 < t := lt_min zero_lt_one (div_pos hδ (by linarith [J_reg_nonneg hβ.le x w]))
    have ht1 : t ≤ 1 := min_le_left _ _
    have ht_le : t ≤ δ / (2 * (J_reg β x w + 1)) := min_le_right _ _
    have hJnn : 0 ≤ J_reg β x w := J_reg_nonneg hβ.le x w
    have htJ : t * J_reg β x w ≤ δ / 2 := by
      calc t * J_reg β x w ≤ (δ / (2 * (J_reg β x w + 1))) * (J_reg β x w + 1) :=
            mul_le_mul ht_le (by linarith) hJnn (by positivity)
        _ = δ / 2 := by field_simp [show J_reg β x w + 1 ≠ 0 by linarith]
    have hst := hstep t ht0 ht1
    dsimp only [δ] at hδ htJ
    linarith
  -- Extract bidual normer at distance ≤ 3/4 from `E` -> `L₀ + p₀ ∈ span (coordDual j '' J_E)` -> `p₀ ∈ V`
  obtain ⟨z, e, heE, hz1, hzR, hz_dist⟩ :=
    exists_bidual_normer_dist_le E (by norm_num : (0 : ℝ) ≤ 3 / 4) (L₀ + p₀) hp₀_gap
  have hhead_mem := (head_support_and_attains_of_bidual_normer j hj E
    (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num : (3 / 4 : ℝ) < 1)
    J_E hJ_E (L₀ + p₀) z e heE hz1 hzR hz_dist).1
  have hp₀_span : p₀ ∈ Submodule.span ℝ
      (({R} ∪ Set.range T) ∪ Set.image (coordDual j) (J_E : Set Γ)) := by
    have h1 : L₀ + p₀ ∈ Submodule.span ℝ
        (({R} ∪ Set.range T) ∪ Set.image (coordDual j) (J_E : Set Γ)) :=
      Submodule.span_mono Set.subset_union_right hhead_mem
    have hR_mem : R ∈ Submodule.span ℝ
        (({R} ∪ Set.range T) ∪ Set.image (coordDual j) (J_E : Set Γ)) :=
      Submodule.subset_span (Or.inl (Or.inl (Set.mem_singleton R)))
    have hTu_mem : T u ∈ Submodule.span ℝ
        (({R} ∪ Set.range T) ∪ Set.image (coordDual j) (J_E : Set Γ)) :=
      Submodule.subset_span (Or.inl (Or.inr ⟨u, rfl⟩))
    have hL₀_mem : L₀ ∈ Submodule.span ℝ
        (({R} ∪ Set.range T) ∪ Set.image (coordDual j) (J_E : Set Γ)) :=
      Submodule.add_mem _ hR_mem hTu_mem
    have hsub : p₀ = (L₀ + p₀) - L₀ := by abel
    rw [hsub]
    exact Submodule.sub_mem _ h1 hL₀_mem
  obtain ⟨q₀, hq₀⟩ := hι_head p₀ hp₀_ann hp₀_span
  have hq₀_eq : q₀ = regResp ι hι_inj hβ hsep L₀ v := by
    refine regResp_unique ι hι_inj hβ hsep L₀ v q₀ fun q => ?_
    rw [show ι q₀ = p₀ from hq₀]
    exact hp₀_glob (ι q) (hι_ann q)
  have hι_reg : ι (regResp ι hι_inj hβ hsep L₀ v) = p₀ := by rw [← hq₀_eq]; exact hq₀
  rw [hι_reg]
  exact hp₀_gap

/-! ### Part 4: Pure-kernel finite-grid Brouwer fixed point & Gaussian equilibrium field (`§3`) -/

/-- Uniform 1D grid coordinate on `[-N, N]` with spacing `1 / N` (`2 N² + 1` nodes). -/
noncomputable def gridCoord (N : ℕ) (k : Fin (2 * N * N + 1)) : ℝ :=
  -(N : ℝ) + (k.1 : ℝ) / (N : ℝ)

/-- Uniform `d`-dimensional grid point on `[-N, N]^d`. -/
noncomputable def gridPt (d N : ℕ) (g : Fin d → Fin (2 * N * N + 1)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i : Fin d => gridCoord N (g i))

/-- Clamped 1D piecewise-linear hat function at node `k` on `[-N, N]`. -/
noncomputable def hat1D (N : ℕ) (k : Fin (2 * N * N + 1)) (t : ℝ) : ℝ :=
  max 0 (1 - (N : ℝ) * |max (-(N : ℝ)) (min (N : ℝ) t) - gridCoord N k|)

theorem hat1D_nonneg (N : ℕ) (k : Fin (2 * N * N + 1)) (t : ℝ) : 0 ≤ hat1D N k t :=
  le_max_left _ _

theorem hat1D_continuous (N : ℕ) (k : Fin (2 * N * N + 1)) : Continuous (hat1D N k) := by
  unfold hat1D
  exact continuous_const.max (continuous_const.sub (continuous_const.mul
    (((continuous_const.max (continuous_const.min continuous_id)).sub continuous_const).abs)))

theorem hat1D_sum_eq_one {N : ℕ} (hN : 0 < N) (t : ℝ) :
    ∑ k : Fin (2 * N * N + 1), hat1D N k t = 1 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  set c : ℝ := max (-(N : ℝ)) (min (N : ℝ) t)
  have hc_lo : -(N : ℝ) ≤ c := le_max_left _ _
  have hc_hi : c ≤ (N : ℝ) := max_le (by linarith) (min_le_left _ _)
  set s : ℝ := (c + (N : ℝ)) * (N : ℝ)
  have hs0 : 0 ≤ s := mul_nonneg (by linarith) hNpos.le
  have hs_hi : s ≤ ((2 * N * N : ℕ) : ℝ) := by
    have h1 : c + (N : ℝ) ≤ 2 * (N : ℝ) := by linarith
    have h2 : (c + (N : ℝ)) * (N : ℝ) ≤ 2 * (N : ℝ) * (N : ℝ) :=
      mul_le_mul_of_nonneg_right h1 hNpos.le
    simpa [Nat.cast_mul, mul_assoc] using h2
  have hhat_eq : ∀ k : Fin (2 * N * N + 1), hat1D N k t = max 0 (1 - |s - (k.1 : ℝ)|) := by
    intro k
    unfold hat1D gridCoord
    congr 2
    have heq : (N : ℝ) * |c - (-(N : ℝ) + (k.1 : ℝ) / (N : ℝ))| = |s - (k.1 : ℝ)| := by
      rw [← abs_of_pos hNpos, ← abs_mul]
      congr 1
      rw [abs_of_pos hNpos]
      dsimp only [s]
      field_simp [hNpos.ne']
      ring
    exact heq
  simp_rw [hhat_eq]
  have h2NN_pos : 0 < 2 * N * N := by positivity
  set j : ℕ := min (Nat.floor s) (2 * N * N - 1)
  have hj_lt : j < 2 * N * N := by omega
  have hj_le_s : (j : ℝ) ≤ s := by
    calc (j : ℝ) ≤ (Nat.floor s : ℝ) := Nat.cast_le.mpr (min_le_left _ _)
      _ ≤ s := Nat.floor_le hs0
  have hs_le_j1 : s ≤ (j : ℝ) + 1 := by
    by_cases hfl : Nat.floor s ≤ 2 * N * N - 1
    · have hj_eq : j = Nat.floor s := min_eq_left hfl
      rw [hj_eq]; linarith [Nat.lt_floor_add_one s]
    · have hj_eq : j = 2 * N * N - 1 := min_eq_right (by omega)
      have hcast : ((2 * N * N - 1 : ℕ) : ℝ) + 1 = ((2 * N * N : ℕ) : ℝ) := by
        exact_mod_cast Nat.sub_add_cancel h2NN_pos
      rw [hj_eq, hcast]; exact hs_hi
  let k₀ : Fin (2 * N * N + 1) := ⟨j, by omega⟩
  let k₁ : Fin (2 * N * N + 1) := ⟨j + 1, by omega⟩
  have hk01 : k₀ ≠ k₁ := by intro h; have := congrArg Fin.val h; dsimp [k₀, k₁] at this; omega
  have hzero : ∀ k : Fin (2 * N * N + 1), k ≠ k₀ → k ≠ k₁ → max 0 (1 - |s - (k.1 : ℝ)|) = 0 := by
    intro k hk0 hk1
    have hval0 : k.1 ≠ j := fun h => hk0 (Fin.ext h)
    have hval1 : k.1 ≠ j + 1 := fun h => hk1 (Fin.ext h)
    have hge1 : 1 ≤ |s - (k.1 : ℝ)| := by
      rcases lt_or_gt_of_ne hval0 with hlt | hgt
      · have hle : (k.1 : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hlt
        rw [abs_of_nonneg (by linarith)]; linarith
      · have hge2 : j + 2 ≤ k.1 := by omega
        have hcast : (j : ℝ) + 2 ≤ (k.1 : ℝ) := by exact_mod_cast hge2
        rw [abs_of_nonpos (by linarith)]; linarith
    exact max_eq_left (by linarith)
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k₀)]
  have hk1_mem : k₁ ∈ Finset.univ.erase k₀ :=
    Finset.mem_erase.mpr ⟨hk01.symm, Finset.mem_univ k₁⟩
  rw [← Finset.add_sum_erase (Finset.univ.erase k₀) _ hk1_mem]
  have hrest : ∑ k ∈ (Finset.univ.erase k₀).erase k₁, max 0 (1 - |s - (k.1 : ℝ)|) = 0 :=
    Finset.sum_eq_zero fun k hk => by
      simp only [Finset.mem_erase] at hk
      exact hzero k hk.2.1 hk.1
  rw [hrest, add_zero]
  have h0_eq : max 0 (1 - |s - (k₀.1 : ℝ)|) = 1 - (s - (j : ℝ)) := by
    dsimp only [k₀]
    rw [abs_of_nonneg (by linarith)]
    exact max_eq_right (by linarith)
  have h1_eq : max 0 (1 - |s - (k₁.1 : ℝ)|) = s - (j : ℝ) := by
    dsimp only [k₁]
    push_cast
    rw [abs_of_nonpos (by linarith)]
    have : 1 - -(s - ((j : ℝ) + 1)) = s - (j : ℝ) := by ring
    rw [this]
    exact max_eq_right (by linarith)
  rw [h0_eq, h1_eq]; ring

theorem hat1D_support {N : ℕ} (hN : 0 < N) (k : Fin (2 * N * N + 1)) (t : ℝ)
    (hpos : 0 < hat1D N k t) :
    |max (-(N : ℝ)) (min (N : ℝ) t) - gridCoord N k| < 1 / (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  unfold hat1D at hpos
  have h1 : 0 < 1 - (N : ℝ) * |max (-(N : ℝ)) (min (N : ℝ) t) - gridCoord N k| :=
    (lt_max_iff.mp hpos).resolve_left (lt_irrefl 0)
  rw [lt_div_iff₀ hNpos]
  linarith

/-- Product hat weight on `ℝ^d`. -/
noncomputable def hatProd (d N : ℕ) (g : Fin d → Fin (2 * N * N + 1))
    (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∏ i : Fin d, hat1D N (g i) (u i)

theorem hatProd_nonneg (d N : ℕ) (g : Fin d → Fin (2 * N * N + 1))
    (u : EuclideanSpace ℝ (Fin d)) :
    0 ≤ hatProd d N g u :=
  Finset.prod_nonneg fun i _ => hat1D_nonneg N (g i) (u i)

theorem hatProd_continuous (d N : ℕ) (g : Fin d → Fin (2 * N * N + 1)) :
    Continuous (hatProd d N g) :=
  continuous_finsetProd _ fun i _ => (hat1D_continuous N (g i)).comp (PiLp.continuous_apply 2 _ i)

theorem hatProd_sum_eq_one {d N : ℕ} (hN : 0 < N) (u : EuclideanSpace ℝ (Fin d)) :
    ∑ g : Fin d → Fin (2 * N * N + 1), hatProd d N g u = 1 := by
  unfold hatProd
  rw [← Fintype.prod_sum (fun i k => hat1D N k (u i))]
  exact Finset.prod_eq_one fun i _ => hat1D_sum_eq_one hN (u i)

theorem hatProd_support_norm_le {d N : ℕ} (hN : 0 < N) {g : Fin d → Fin (2 * N * N + 1)}
    {u : EuclideanSpace ℝ (Fin d)} (hpos : 0 < hatProd d N g u) :
    ‖gridPt d N g‖ ≤ ‖u‖ + Real.sqrt (d : ℝ) / (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hcoord : ∀ i : Fin d, |gridCoord N (g i)| ≤ |u i| + 1 / (N : ℝ) := by
    intro i
    have hhi : 0 < hat1D N (g i) (u i) := by
      by_contra hle
      push Not at hle
      have h0 : hat1D N (g i) (u i) = 0 := le_antisymm hle (hat1D_nonneg N (g i) (u i))
      have hprod0 : hatProd d N g u = 0 := Finset.prod_eq_zero (Finset.mem_univ i) h0
      linarith
    have hsup := hat1D_support hN (g i) (u i) hhi
    set c : ℝ := max (-(N : ℝ)) (min (N : ℝ) (u i))
    have hc_abs : |c| ≤ |u i| := by
      rw [abs_le]
      constructor
      · refine le_max_iff.mpr ?_
        by_cases h1 : -(N : ℝ) ≤ u i
        · right; exact le_min (by linarith [abs_nonneg (u i), hNpos.le]) (neg_abs_le (u i))
        · left; linarith [neg_abs_le (u i)]
      · refine max_le (by linarith [abs_nonneg (u i)]) ?_
        exact (min_le_right _ _).trans (le_abs_self _)
    have htri : |gridCoord N (g i)| ≤ |c| + |c - gridCoord N (g i)| := by
      have : gridCoord N (g i) = c - (c - gridCoord N (g i)) := by ring
      conv_lhs => rw [this]
      exact abs_sub _ _
    linarith
  let w : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i : Fin d => |u i|)
  let e : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ : Fin d => (1 : ℝ) / (N : ℝ))
  have hw_norm : ‖w‖ = ‖u‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1; exact Finset.sum_congr rfl fun i _ => by simp [w, Real.norm_eq_abs]
  have he_norm : ‖e‖ = Real.sqrt (d : ℝ) / (N : ℝ) := by
    rw [EuclideanSpace.norm_eq]
    have hsum : ∑ _i : Fin d, ‖(1 : ℝ) / (N : ℝ)‖ ^ 2 = (d : ℝ) * (1 / (N : ℝ)) ^ 2 := by
      simp [Finset.sum_const]
    change Real.sqrt (∑ _i : Fin d, ‖(1 : ℝ) / (N : ℝ)‖ ^ 2) = _
    rw [hsum, Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (by positivity), mul_one_div]
  have hle_we : ‖gridPt d N g‖ ≤ ‖w + e‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
    change ‖gridCoord N (g i)‖ ^ 2 ≤ ‖|u i| + 1 / (N : ℝ)‖ ^ 2
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hcoord i) 2
  calc ‖gridPt d N g‖ ≤ ‖w + e‖ := hle_we
    _ ≤ ‖w‖ + ‖e‖ := norm_add_le w e
    _ = ‖u‖ + Real.sqrt (d : ℝ) / (N : ℝ) := by rw [hw_norm, he_norm]

theorem hatProd_support_dist_le {d N : ℕ} (hN : 0 < N) {g : Fin d → Fin (2 * N * N + 1)}
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ ≤ (N : ℝ)) (hpos : 0 < hatProd d N g u) :
    ‖gridPt d N g - u‖ ≤ Real.sqrt (d : ℝ) / (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hcoord : ∀ i : Fin d, |gridCoord N (g i) - u i| ≤ 1 / (N : ℝ) := by
    intro i
    have hhi : 0 < hat1D N (g i) (u i) := by
      by_contra hle
      push Not at hle
      have h0 : hat1D N (g i) (u i) = 0 := le_antisymm hle (hat1D_nonneg N (g i) (u i))
      have hprod0 : hatProd d N g u = 0 := Finset.prod_eq_zero (Finset.mem_univ i) h0
      linarith
    have hsup := hat1D_support hN (g i) (u i) hhi
    have hui : |u i| ≤ (N : ℝ) :=
      (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u i : |u i| ≤ ‖u‖).trans hu
    have hclamp : max (-(N : ℝ)) (min (N : ℝ) (u i)) = u i := by
      rw [min_eq_right (abs_le.mp hui).2, max_eq_right (abs_le.mp hui).1]
    rw [hclamp, abs_sub_comm] at hsup
    exact hsup.le
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ i : Fin d, ‖(gridPt d N g - u) i‖ ^ 2 ≤ (d : ℝ) * (1 / (N : ℝ)) ^ 2 := by
    calc ∑ i : Fin d, ‖(gridPt d N g - u) i‖ ^ 2
        ≤ ∑ _i : Fin d, (1 / (N : ℝ)) ^ 2 := Finset.sum_le_sum fun i _ => by
            change ‖gridCoord N (g i) - u i‖ ^ 2 ≤ _
            rw [Real.norm_eq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hcoord i) 2
      _ = (d : ℝ) * (1 / (N : ℝ)) ^ 2 := by simp [Finset.sum_const]
  calc Real.sqrt (∑ i : Fin d, ‖(gridPt d N g - u) i‖ ^ 2)
      ≤ Real.sqrt ((d : ℝ) * (1 / (N : ℝ)) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt (d : ℝ) / (N : ℝ) := by
        rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (by positivity), mul_one_div]

/-- Continuous product-hat interpolation from grid values to `ℝ^d → (Fin mV → ℝ)`. -/
noncomputable def gridInterp (d N mV : ℕ)
    (q : (Fin d → Fin (2 * N * N + 1)) → (Fin mV → ℝ))
    (u : EuclideanSpace ℝ (Fin d)) : Fin mV → ℝ :=
  ∑ g : Fin d → Fin (2 * N * N + 1), hatProd d N g u • q g

theorem gridInterp_continuous_u (d N mV : ℕ)
    (q : (Fin d → Fin (2 * N * N + 1)) → (Fin mV → ℝ)) :
    Continuous (gridInterp d N mV q) :=
  continuous_finsetSum _ fun g _ => (hatProd_continuous d N g).smul continuous_const

theorem hatProd_le_one (d N : ℕ) (g : Fin d → Fin (2 * N * N + 1))
    (u : EuclideanSpace ℝ (Fin d)) :
    hatProd d N g u ≤ 1 := by
  unfold hatProd
  have h1 : ∀ i : Fin d, hat1D N (g i) (u i) ≤ 1 := fun i => by
    unfold hat1D
    have hnn : 0 ≤ (N : ℝ) * |max (-(N : ℝ)) (min (N : ℝ) (u i)) - gridCoord N (g i)| :=
      mul_nonneg (Nat.cast_nonneg (α := ℝ) N) (abs_nonneg _)
    exact max_le zero_le_one (by linarith)
  have hgen : ∀ s : Finset (Fin d), ∏ i ∈ s, hat1D N (g i) (u i) ≤ 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have hnn : 0 ≤ ∏ i ∈ s, hat1D N (g i) (u i) :=
        Finset.prod_nonneg fun i _ => hat1D_nonneg N (g i) (u i)
      calc hat1D N (g a) (u a) * ∏ i ∈ s, hat1D N (g i) (u i)
          ≤ 1 * 1 := mul_le_mul (h1 a) ih hnn zero_le_one
        _ = 1 := one_mul 1
  exact hgen Finset.univ

/-- Continuity of `q ↦ gaussConv τ (gridInterp d N mV q) u₀` in the finite-dimensional
grid array `q`. -/
theorem gaussConv_gridInterp_continuous (d N mV : ℕ) (τ : ℝ)
    (u₀ : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun q : (Fin d → Fin (2 * N * N + 1)) → (Fin mV → ℝ) =>
      gaussConv τ (gridInterp d N mV q) u₀) := by
  have := isProbabilityMeasure_gaussMeas d τ
  have hrew : (fun q : (Fin d → Fin (2 * N * N + 1)) → (Fin mV → ℝ) =>
      gaussConv τ (gridInterp d N mV q) u₀) =
      fun q => ∑ g : Fin d → Fin (2 * N * N + 1),
        (∫ z, hatProd d N g (u₀ + z) ∂gaussMeas d τ) • q g := by
    funext q
    dsimp only [gaussConv, gridInterp]
    have hint : ∀ g : Fin d → Fin (2 * N * N + 1),
        Integrable (fun z => hatProd d N g (u₀ + z) • q g) (gaussMeas d τ) := by
      intro g
      have hbd : ∀ z, ‖hatProd d N g (u₀ + z) • q g‖ ≤ 1 * ‖q g‖ := by
        intro z
        rw [norm_smul, Real.norm_of_nonneg (hatProd_nonneg d N g _)]
        exact mul_le_mul_of_nonneg_right (hatProd_le_one d N g _) (norm_nonneg _)
      exact (integrable_const (1 * ‖q g‖)).mono'
        (((hatProd_continuous d N g).comp (continuous_const.add continuous_id)).smul
          continuous_const).aestronglyMeasurable
        (Eventually.of_forall hbd)
    rw [integral_finsetSum _ fun g _ => hint g]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [integral_smul_const]
  rw [hrew]
  refine continuous_finsetSum _ fun g _ => ?_
  exact (continuous_const (y := ∫ z, hatProd d N g (u₀ + z) ∂gaussMeas d τ)).smul (continuous_apply g)

/-- Uniform linear growth of `gridInterp d N mV q` whenever `∀ g, ‖ι (q g)‖ ≤ 4 * ‖R + T (gridPt d N g)‖`. -/
theorem gridInterp_uniform_growth {d N mV : ℕ} (hN : 0 < N)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (R : X →L[ℝ] ℝ) (T : EuclideanSpace ℝ (Fin d) →L[ℝ] (X →L[ℝ] ℝ))
    (ι : (Fin mV → ℝ) →L[ℝ] (X →L[ℝ] ℝ))
    {q : (Fin d → Fin (2 * N * N + 1)) → (Fin mV → ℝ)}
    (hq : ∀ g, ‖ι (q g)‖ ≤ 4 * ‖R + T (gridPt d N g)‖)
    (u : EuclideanSpace ℝ (Fin d)) :
    ‖ι (gridInterp d N mV q u)‖ ≤
      4 * (‖R‖ + ‖T‖ * Real.sqrt (d : ℝ)) + (4 * ‖T‖) * ‖u‖ := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  dsimp only [gridInterp]
  rw [map_sum]
  calc ‖∑ g, ι (hatProd d N g u • q g)‖
      ≤ ∑ g, ‖ι (hatProd d N g u • q g)‖ := norm_sum_le _ _
    _ = ∑ g, hatProd d N g u * ‖ι (q g)‖ := Finset.sum_congr rfl fun g _ => by
          rw [map_smul, norm_smul, Real.norm_of_nonneg (hatProd_nonneg d N g u)]
    _ ≤ ∑ g, hatProd d N g u * (4 * (‖R‖ + ‖T‖ * Real.sqrt (d : ℝ)) + (4 * ‖T‖) * ‖u‖) := by
          refine Finset.sum_le_sum fun g _ => ?_
          by_cases hpos : 0 < hatProd d N g u
          · refine mul_le_mul_of_nonneg_left ?_ hpos.le
            have hgp := hatProd_support_norm_le hN hpos
            have hdiv : Real.sqrt (d : ℝ) / (N : ℝ) ≤ Real.sqrt (d : ℝ) :=
              div_le_self (Real.sqrt_nonneg _) hN1
            have hL : ‖R + T (gridPt d N g)‖ ≤ ‖R‖ + ‖T‖ * (‖u‖ + Real.sqrt (d : ℝ)) := by
              have h1 := norm_add_le R (T (gridPt d N g))
              have h2 := T.le_opNorm (gridPt d N g)
              have h3 := mul_le_mul_of_nonneg_left (show ‖gridPt d N g‖ ≤ ‖u‖ + Real.sqrt (d : ℝ) by linarith)
                (norm_nonneg T)
              linarith
            linarith [hq g]
          · have h0 : hatProd d N g u = 0 := le_antisymm (not_lt.mp hpos) (hatProd_nonneg d N g u)
            simp [h0]
    _ = (∑ g, hatProd d N g u) * (4 * (‖R‖ + ‖T‖ * Real.sqrt (d : ℝ)) + (4 * ‖T‖) * ‖u‖) :=
          (Finset.sum_mul _ _ _).symm
    _ = 4 * (‖R‖ + ‖T‖ * Real.sqrt (d : ℝ)) + (4 * ‖T‖) * ‖u‖ := by
          rw [hatProd_sum_eq_one hN u, one_mul]

/-- Cantor diagonal subsequence on a countable type `α` for functions `f : ℕ → α → E` valued
in compact balls `closedBall 0 (M a)` of a finite-dimensional normed space `E`. -/
theorem exists_diagonal_subseq {α E : Type*} [Countable α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (f : ℕ → α → E) (M : α → ℝ) (hbd : ∀ n a, ‖f n a‖ ≤ M a) :
    ∃ (φ : ℕ → ℕ), StrictMono φ ∧ ∀ a : α, ∃ y : E, Tendsto (fun k => f (φ k) a) atTop (𝓝 y) := by
  by_cases hne : IsEmpty α
  · exact ⟨id, strictMono_id, fun a => hne.elim a⟩
  have : Nonempty α := not_isEmpty_iff.mp hne
  obtain ⟨e, he_surj⟩ := exists_surjective_nat α
  -- Inductively build nested strictly increasing subsequences `sub n` converging at `e 0, ..., e n`
  have hstep : ∀ (ψ : ℕ → ℕ) (a : α), StrictMono ψ →
      ∃ (ρ : ℕ → ℕ) (y : E), StrictMono ρ ∧
        Tendsto (fun k => f (ψ (ρ k)) a) atTop (𝓝 y) := by
    intro ψ a _
    have hmem : ∀ k, f (ψ k) a ∈ closedBall (0 : E) (M a) :=
      fun k => mem_closedBall_zero_iff.mpr (hbd (ψ k) a)
    obtain ⟨y, _, ρ, hρ_mono, hρ_lim⟩ :=
      (isCompact_closedBall (0 : E) (M a)).tendsto_subseq hmem
    exact ⟨ρ, y, hρ_mono, hρ_lim⟩
  let next : ℕ → {ψ : ℕ → ℕ // StrictMono ψ} :=
    Nat.rec
      (let h0 := hstep id (e 0) strictMono_id
       ⟨h0.choose, h0.choose_spec.choose_spec.1⟩)
      (fun n prev =>
       let hn := hstep prev.1 (e (n + 1)) prev.2
       ⟨prev.1 ∘ hn.choose, prev.2.comp hn.choose_spec.choose_spec.1⟩)
  have hconv_at : ∀ n : ℕ, ∃ y : E, Tendsto (fun k => f ((next n).1 k) (e n)) atTop (𝓝 y) := by
    intro n
    cases n with
    | zero =>
      exact ⟨(hstep id (e 0) strictMono_id).choose_spec.choose,
        (hstep id (e 0) strictMono_id).choose_spec.choose_spec.2⟩
    | succ n =>
      exact ⟨(hstep (next n).1 (e (n + 1)) (next n).2).choose_spec.choose,
        (hstep (next n).1 (e (n + 1)) (next n).2).choose_spec.choose_spec.2⟩
  -- For `m ≥ n`, `next m` is a subsequence of `next n` via a strictly increasing index map
  have hsub_le : ∀ n m : ℕ, n ≤ m → ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ (next m).1 = (next n).1 ∘ ρ := by
    intro n m hnm
    induction hnm with
    | refl => exact ⟨id, strictMono_id, rfl⟩
    | @step m _ ih =>
      obtain ⟨ρ, hρ_mono, hρ_eq⟩ := ih
      let ρ' := (hstep (next m).1 (e (m + 1)) (next m).2).choose
      have hρ'_mono := (hstep (next m).1 (e (m + 1)) (next m).2).choose_spec.choose_spec.1
      refine ⟨ρ ∘ ρ', hρ_mono.comp hρ'_mono, ?_⟩
      change (next m).1 ∘ ρ' = (next n).1 ∘ (ρ ∘ ρ')
      rw [hρ_eq]; rfl
  let φ : ℕ → ℕ := fun k => (next k).1 k
  have hφ_mono : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun k => ?_
    let ρ' := (hstep (next k).1 (e (k + 1)) (next k).2).choose
    have hρ'_mono := (hstep (next k).1 (e (k + 1)) (next k).2).choose_spec.choose_spec.1
    have hle : k + 1 ≤ ρ' (k + 1) := hρ'_mono.id_le (k + 1)
    have hlt : k < ρ' (k + 1) := by omega
    exact (next k).2 hlt
  refine ⟨φ, hφ_mono, fun a => ?_⟩
  obtain ⟨n, rfl⟩ := he_surj a
  obtain ⟨y, hy⟩ := hconv_at n
  refine ⟨y, ?_⟩
  rw [Metric.tendsto_atTop] at hy ⊢
  intro ε hε
  obtain ⟨K, hK⟩ := hy ε hε
  refine ⟨max n K, fun k hk => ?_⟩
  have hnk : n ≤ k := le_trans (le_max_left n K) hk
  have hKk : K ≤ k := le_trans (le_max_right n K) hk
  obtain ⟨ρ, hρ_mono, hρ_eq⟩ := hsub_le n k hnk
  have hφk : φ k = (next n).1 (ρ k) := congrFun hρ_eq k
  rw [hφk]
  exact hK (ρ k) (hKk.trans (hρ_mono.id_le k))

/-- Abstract finite-grid Brouwer fixed-point step (factored over abstract `[Fintype G]`
so typeclass synthesis on `G → (Fin mV → ℝ)` never unfolds `Fin d → Fin (2*N*N+1)`). -/
theorem exists_abstract_grid_fixed_point {G : Type} [Fintype G] [DecidableEq G]
    {mV : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (ι : (Fin mV → ℝ) →L[ℝ] (X →L[ℝ] ℝ)) (hι_inj : Function.Injective ι)
    (bound : G → ℝ) (hbound : ∀ g, 0 ≤ bound g)
    (Φ : (G → (Fin mV → ℝ)) → (G → (Fin mV → ℝ)))
    (hΦ_cont : ∀ g : G, Continuous (fun q : G → (Fin mV → ℝ) => Φ q g))
    (hΦ_maps : ∀ q : G → (Fin mV → ℝ), (∀ g, ‖ι (q g)‖ ≤ bound g) → ∀ g, ‖ι (Φ q g)‖ ≤ bound g) :
    ∃ q : G → (Fin mV → ℝ), (∀ g, ‖ι (q g)‖ ≤ bound g) ∧ Φ q = q := by
  obtain ⟨c_coerc, hc_pos, hc_bd⟩ := exists_coercive_bound ι hι_inj
  let Ki : G → Set (Fin mV → ℝ) := fun g => {w : Fin mV → ℝ | ‖ι w‖ ≤ bound g}
  have hKi_comp : ∀ g, IsCompact (Ki g) := fun g => by
    have hcl : IsClosed (Ki g) := isClosed_le ι.continuous.norm continuous_const
    have hsub : Ki g ⊆ closedBall (0 : Fin mV → ℝ) (bound g / c_coerc) := by
      intro w hw
      rw [mem_closedBall_zero_iff, le_div_iff₀ hc_pos]
      linarith [hc_bd w, show ‖ι w‖ ≤ bound g from hw]
    exact (isCompact_closedBall 0 _).of_isClosed_subset hcl hsub
  have hKi_conv : ∀ g, Convex ℝ (Ki g) := fun g => by
    intro w₁ hw₁ w₂ hw₂ a b ha hb hab
    show ‖ι (a • w₁ + b • w₂)‖ ≤ bound g
    rw [map_add, map_smul, map_smul]
    calc ‖a • ι w₁ + b • ι w₂‖ ≤ ‖a • ι w₁‖ + ‖b • ι w₂‖ := norm_add_le _ _
      _ = a * ‖ι w₁‖ + b * ‖ι w₂‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * bound g + b * bound g :=
            add_le_add (mul_le_mul_of_nonneg_left hw₁ ha) (mul_le_mul_of_nonneg_left hw₂ hb)
      _ = bound g := by rw [← add_mul, hab, one_mul]
  let Kprod : Set (G → (Fin mV → ℝ)) := Set.univ.pi Ki
  have hKp_ne : Kprod.Nonempty := ⟨fun _ => 0, fun g _ => by show ‖ι 0‖ ≤ bound g; simpa using hbound g⟩
  have hKp_comp : IsCompact Kprod := isCompact_univ_pi hKi_comp
  have hKp_conv : Convex ℝ Kprod := convex_pi fun g _ => hKi_conv g
  have hmaps : MapsTo Φ Kprod Kprod := fun q hq g _ => hΦ_maps q (fun g' => hq g' (Set.mem_univ g')) g
  obtain ⟨q, hqK, hq_fix⟩ := brouwer_finiteDimensional hKp_ne hKp_comp hKp_conv
    (continuous_pi hΦ_cont).continuousOn hmaps
  exact ⟨q, fun g => hqK g (Set.mem_univ g), hq_fix⟩

/-- Arzelà–Ascoli subsequence on `ℝ^d → (Fin mV → ℝ)` from pointwise bounds and uniform local
Lipschitz constants on every ball `closedBall 0 R₀` (pure-kernel via Cantor diagonalization on
`Fin d → ℚ`). -/
theorem exists_equicont_subseq {d mV : ℕ}
    (v_seq : ℕ → EuclideanSpace ℝ (Fin d) → (Fin mV → ℝ))
    (M : EuclideanSpace ℝ (Fin d) → ℝ)
    (hv_bd : ∀ n u, ‖v_seq n u‖ ≤ M u)
    (hv_lip : ∀ R₀ : ℝ, 0 ≤ R₀ → ∃ L : ℝ, 0 ≤ L ∧
      ∀ n u₁ u₂, ‖u₁‖ ≤ R₀ → ‖u₂‖ ≤ R₀ → ‖v_seq n u₁ - v_seq n u₂‖ ≤ L * ‖u₁ - u₂‖) :
    ∃ (φ : ℕ → ℕ) (v : EuclideanSpace ℝ (Fin d) → (Fin mV → ℝ)),
      StrictMono φ ∧ Continuous v ∧
      ∀ u : EuclideanSpace ℝ (Fin d), Tendsto (fun k => v_seq (φ k) u) atTop (𝓝 (v u)) := by
  let ratPt : (Fin d → ℚ) → EuclideanSpace ℝ (Fin d) :=
    fun q => WithLp.toLp 2 (fun i : Fin d => (q i : ℝ))
  obtain ⟨φ, hφ_mono, hφ_rat⟩ := exists_diagonal_subseq
    (fun n (q : Fin d → ℚ) => v_seq n (ratPt q))
    (fun q => M (ratPt q))
    (fun n q => hv_bd n (ratPt q))
  have hv_cauchy : ∀ u : EuclideanSpace ℝ (Fin d), CauchySeq (fun k => v_seq (φ k) u) := by
    intro u
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨L, hL0, hL⟩ := hv_lip (‖u‖ + 1) (by positivity)
    set δ : ℝ := min 1 (ε / (3 * (L + 1)))
    have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε (by positivity))
    have hrat_near : ∃ q : Fin d → ℚ, ‖ratPt q - u‖ < δ := by
      have hcoord : ∀ i : Fin d, ∃ r : ℚ, |(r : ℝ) - u i| < δ / ((d : ℝ) + 1) := by
        intro i
        obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn
          (show u i - δ / ((d : ℝ) + 1) < u i + δ / ((d : ℝ) + 1) by
            have : 0 < δ / ((d : ℝ) + 1) := div_pos hδ (by positivity); linarith)
        exact ⟨r, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
      choose q hq using hcoord
      refine ⟨q, ?_⟩
      rw [EuclideanSpace.norm_eq]
      have hsum : ∑ i : Fin d, ‖(ratPt q - u) i‖ ^ 2 < δ ^ 2 := by
        calc ∑ i : Fin d, ‖(ratPt q - u) i‖ ^ 2
            ≤ ∑ _i : Fin d, (δ / ((d : ℝ) + 1)) ^ 2 := Finset.sum_le_sum fun i _ => by
                change ‖(q i : ℝ) - u i‖ ^ 2 ≤ _
                rw [Real.norm_eq_abs]
                exact pow_le_pow_left₀ (abs_nonneg _) (hq i).le 2
          _ = (d : ℝ) * (δ / ((d : ℝ) + 1)) ^ 2 := by simp [Finset.sum_const]
          _ < ((d : ℝ) + 1) ^ 2 * (δ / ((d : ℝ) + 1)) ^ 2 := by
                have hpos : 0 < (δ / ((d : ℝ) + 1)) ^ 2 := sq_pos_of_pos (div_pos hδ (by positivity))
                have hlt : (d : ℝ) < ((d : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) d]
                exact mul_lt_mul_of_pos_right hlt hpos
          _ = δ ^ 2 := by
                have hne : ((d : ℝ) + 1) ≠ 0 := by positivity
                field_simp [hne]
      calc Real.sqrt (∑ i : Fin d, ‖(ratPt q - u) i‖ ^ 2)
          < Real.sqrt (δ ^ 2) := Real.sqrt_lt_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _) hsum
        _ = δ := Real.sqrt_sq hδ.le
    obtain ⟨q, hq_dist⟩ := hrat_near
    have hq_norm : ‖ratPt q‖ ≤ ‖u‖ + 1 := by
      have : ratPt q = (ratPt q - u) + u := by abel
      have htri := norm_add_le (ratPt q - u) u
      rw [← this] at htri
      linarith [min_le_left (1 : ℝ) (ε / (3 * (L + 1)))]
    obtain ⟨y, hy⟩ := hφ_rat q
    have hcq := hy.cauchySeq
    rw [Metric.cauchySeq_iff] at hcq
    obtain ⟨N₀, hN₀⟩ := hcq (ε / 3) (by linarith)
    refine ⟨N₀, fun k hk l hl => ?_⟩
    rw [dist_eq_norm]
    have h1 := hL (φ k) u (ratPt q) (by linarith) hq_norm
    have h2 := hL (φ l) (ratPt q) u hq_norm (by linarith)
    have h3 : ‖v_seq (φ k) (ratPt q) - v_seq (φ l) (ratPt q)‖ < ε / 3 := by
      simpa [dist_eq_norm] using hN₀ k hk l hl
    have hLd : L * ‖u - ratPt q‖ < ε / 3 := by
      rw [norm_sub_rev]
      calc L * ‖ratPt q - u‖ ≤ (L + 1) * ‖ratPt q - u‖ :=
            mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        _ < (L + 1) * δ := mul_lt_mul_of_pos_left hq_dist (by positivity)
        _ ≤ (L + 1) * (ε / (3 * (L + 1))) :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
        _ = ε / 3 := by field_simp [show L + 1 ≠ 0 by positivity]
    have htri : ‖v_seq (φ k) u - v_seq (φ l) u‖ ≤
        ‖v_seq (φ k) u - v_seq (φ k) (ratPt q)‖ +
        ‖v_seq (φ k) (ratPt q) - v_seq (φ l) (ratPt q)‖ +
        ‖v_seq (φ l) (ratPt q) - v_seq (φ l) u‖ := by
      have hrew : v_seq (φ k) u - v_seq (φ l) u =
          ((v_seq (φ k) u - v_seq (φ k) (ratPt q)) +
           (v_seq (φ k) (ratPt q) - v_seq (φ l) (ratPt q))) +
          (v_seq (φ l) (ratPt q) - v_seq (φ l) u) := by abel
      rw [hrew]
      have h1' := norm_add_le
        ((v_seq (φ k) u - v_seq (φ k) (ratPt q)) + (v_seq (φ k) (ratPt q) - v_seq (φ l) (ratPt q)))
        (v_seq (φ l) (ratPt q) - v_seq (φ l) u)
      have h2' := norm_add_le
        (v_seq (φ k) u - v_seq (φ k) (ratPt q))
        (v_seq (φ k) (ratPt q) - v_seq (φ l) (ratPt q))
      linarith
    rw [norm_sub_rev (ratPt q) u] at h2
    linarith
  have hv_exists : ∀ u : EuclideanSpace ℝ (Fin d),
      ∃ y : Fin mV → ℝ, Tendsto (fun k => v_seq (φ k) u) atTop (𝓝 y) :=
    fun u => cauchySeq_tendsto_of_complete (hv_cauchy u)
  choose v hv_lim using hv_exists
  have hv_cont : Continuous v := by
    rw [continuous_iff_continuousAt]
    intro u₀
    obtain ⟨L, hL0, hL⟩ := hv_lip (‖u₀‖ + 1) (by positivity)
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨min 1 (ε / (L + 1)), lt_min zero_lt_one (div_pos hε (by positivity)), fun u hu => ?_⟩
    rw [dist_eq_norm] at hu ⊢
    have hu_norm : ‖u‖ ≤ ‖u₀‖ + 1 := by
      have : u = (u - u₀) + u₀ := by abel
      have htri := norm_add_le (u - u₀) u₀
      rw [← this] at htri
      linarith [lt_of_lt_of_le hu (min_le_left _ _)]
    have hlim_norm : Tendsto (fun k => ‖v_seq (φ k) u - v_seq (φ k) u₀‖) atTop (𝓝 ‖v u - v u₀‖) :=
      ((hv_lim u).sub (hv_lim u₀)).norm
    have hle : ‖v u - v u₀‖ ≤ L * ‖u - u₀‖ :=
      le_of_tendsto hlim_norm (Eventually.of_forall fun k => hL (φ k) u u₀ hu_norm (by linarith))
    calc ‖v u - v u₀‖ ≤ L * ‖u - u₀‖ := hle
      _ ≤ (L + 1) * ‖u - u₀‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (L + 1) * (ε / (L + 1)) :=
            mul_lt_mul_of_pos_left (lt_of_lt_of_le hu (min_le_right _ _)) (by positivity)
      _ = ε := mul_div_cancel₀ _ (by positivity)
  exact ⟨φ, v, hφ_mono, hv_cont, hv_lim⟩

/-- Single-grid Brouwer fixed point on `[-N, N]^d` (`N = n + 1`). -/
theorem exists_grid_fixed_point_one {d mV m : ℕ}
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (ι : (Fin mV → ℝ) →L[ℝ] (X →L[ℝ] ℝ)) (hι_inj : Function.Injective ι)
    {β : ℝ} (hβ : 0 < β) {x : Fin m → X}
    (hsep : ∀ p ∈ LinearMap.range ι.toLinearMap, (∀ i : Fin m, p (x i) = 0) → p = 0)
    (R : X →L[ℝ] ℝ) (T : EuclideanSpace ℝ (Fin d) →L[ℝ] (X →L[ℝ] ℝ))
    (τ : ℝ) (N : ℕ) :
    ∃ q : (Fin d → Fin (2 * N * N + 1)) → (Fin mV → ℝ),
      (∀ g, ‖ι (q g)‖ ≤ 4 * ‖R + T (gridPt d N g)‖) ∧
      ∀ g, q g = regResp ι hι_inj hβ hsep (R + T (gridPt d N g))
        (gaussConv τ (gridInterp d N mV q) (gridPt d N g)) := by
  have hresp_v : ∀ u : EuclideanSpace ℝ (Fin d),
      Continuous (fun v : Fin mV → ℝ => regResp ι hι_inj hβ hsep (R + T u) v) := fun u =>
    regResp_continuous_comp ι hι_inj hβ hsep R T continuous_const continuous_id
  let Φ : ((Fin d → Fin (2 * N * N + 1)) → (Fin mV → ℝ)) →
      ((Fin d → Fin (2 * N * N + 1)) → (Fin mV → ℝ)) :=
    fun q g => regResp ι hι_inj hβ hsep (R + T (gridPt d N g))
      (gaussConv τ (gridInterp d N mV q) (gridPt d N g))
  obtain ⟨q, hq_bd, hq_fix⟩ := exists_abstract_grid_fixed_point ι hι_inj
    (fun g => 4 * ‖R + T (gridPt d N g)‖) (fun _ => by positivity) Φ
    (fun g => (hresp_v (gridPt d N g)).comp (gaussConv_gridInterp_continuous d N mV τ (gridPt d N g)))
    fun _ _ g => (regResp_growth ι hι_inj hβ hsep (R + T (gridPt d N g)) _).2.1
  exact ⟨q, hq_bd, fun g => (congrFun hq_fix g).symm⟩

/-- Pointwise convergence of hat-interpolated grid fixed points `gridInterp d (φ k + 1) mV (q_seq (φ k)) u`
to `regResp (R + T u) (v u)` whenever the smoothed fields converge locally Lipschitz-equicontinuously. -/
theorem gridInterp_tendsto_regResp {d mV m : ℕ}
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (ι : (Fin mV → ℝ) →L[ℝ] (X →L[ℝ] ℝ)) (hι_inj : Function.Injective ι)
    {β : ℝ} (hβ : 0 < β) {x : Fin m → X}
    (hsep : ∀ p ∈ LinearMap.range ι.toLinearMap, (∀ i : Fin m, p (x i) = 0) → p = 0)
    (R : X →L[ℝ] ℝ) (T : EuclideanSpace ℝ (Fin d) →L[ℝ] (X →L[ℝ] ℝ))
    (τ : ℝ)
    (q_seq : ∀ n : ℕ, (Fin d → Fin (2 * (n + 1) * (n + 1) + 1)) → (Fin mV → ℝ))
    (hq_fix : ∀ n g, q_seq n g = regResp ι hι_inj hβ hsep (R + T (gridPt d (n + 1) g))
      (gaussConv τ (gridInterp d (n + 1) mV (q_seq n)) (gridPt d (n + 1) g)))
    {φ : ℕ → ℕ} (hφ_mono : StrictMono φ)
    (v : EuclideanSpace ℝ (Fin d) → (Fin mV → ℝ))
    (hv_lip : ∀ R₀ : ℝ, 0 ≤ R₀ → ∃ L : ℝ, 0 ≤ L ∧
      ∀ n u₁ u₂, ‖u₁‖ ≤ R₀ → ‖u₂‖ ≤ R₀ →
        ‖gaussConv τ (gridInterp d (n + 1) mV (q_seq n)) u₁ -
         gaussConv τ (gridInterp d (n + 1) mV (q_seq n)) u₂‖ ≤ L * ‖u₁ - u₂‖)
    (hv_lim : ∀ u, Tendsto (fun k => gaussConv τ (gridInterp d (φ k + 1) mV (q_seq (φ k))) u)
      atTop (𝓝 (v u)))
    (u : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun k => gridInterp d (φ k + 1) mV (q_seq (φ k)) u) atTop
      (𝓝 (regResp ι hι_inj hβ hsep (R + T u) (v u))) := by
  let p_seq : ℕ → EuclideanSpace ℝ (Fin d) → (Fin mV → ℝ) :=
    fun n => gridInterp d (n + 1) mV (q_seq n)
  let v_seq : ℕ → EuclideanSpace ℝ (Fin d) → (Fin mV → ℝ) :=
    fun n => gaussConv τ (p_seq n)
  set pu : Fin mV → ℝ := regResp ι hι_inj hβ hsep (R + T u) (v u)
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hrc := (regResp_continuous ι hι_inj hβ hsep R T).continuousAt (x := (u, v u))
  rw [Metric.continuousAt_iff] at hrc
  obtain ⟨δ, hδ, hδ_resp⟩ := hrc ε hε
  obtain ⟨L, hL0, hL⟩ := hv_lip (‖u‖ + Real.sqrt (d : ℝ) + 1) (by positivity)
  obtain ⟨K₁, hK₁⟩ := (Metric.tendsto_atTop.mp (hv_lim u)) (δ / 2) (half_pos hδ)
  obtain ⟨K₂, hK₂⟩ := exists_nat_gt (max (‖u‖ + 1)
    ((Real.sqrt (d : ℝ) + 1) * (L + 1) / (δ / 2)))
  refine ⟨max K₁ K₂, fun k hk => ?_⟩
  set N : ℕ := φ k + 1
  have hNpos : 0 < N := Nat.succ_pos _
  have hN_ge_k : k < N := lt_of_le_of_lt (hφ_mono.id_le k) (Nat.lt_succ_self _)
  have hN_gt_K₂ : K₂ < N := lt_of_le_of_lt ((le_max_right K₁ K₂).trans hk) hN_ge_k
  have hN_real : max (‖u‖ + 1) ((Real.sqrt (d : ℝ) + 1) * (L + 1) / (δ / 2)) < (N : ℝ) :=
    hK₂.trans (Nat.cast_lt.mpr hN_gt_K₂)
  have hu_le_N : ‖u‖ ≤ (N : ℝ) := by
    linarith [(le_max_left _ _).trans_lt hN_real]
  have hstep_small : Real.sqrt (d : ℝ) / (N : ℝ) < min δ (δ / (2 * (L + 1))) := by
    have hN_gt2 : (Real.sqrt (d : ℝ) + 1) * (L + 1) / (δ / 2) < (N : ℝ) :=
      (le_max_right _ _).trans_lt hN_real
    have hNposR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
    have hprod : (Real.sqrt (d : ℝ) + 1) * (L + 1) < (N : ℝ) * (δ / 2) :=
      (div_lt_iff₀ (half_pos hδ)).mp hN_gt2
    have hlt2 : Real.sqrt (d : ℝ) / (N : ℝ) < δ / (2 * (L + 1)) := by
      rw [div_lt_div_iff₀ hNposR (by positivity)]
      nlinarith [Real.sqrt_nonneg (d : ℝ)]
    have hlt1 : Real.sqrt (d : ℝ) / (N : ℝ) < δ :=
      hlt2.trans_le (div_le_self hδ.le (by linarith))
    exact lt_min hlt1 hlt2
  have hvk_u : ‖v_seq (φ k) u - v u‖ < δ / 2 := by
    simpa [dist_eq_norm, v_seq, p_seq] using hK₁ k ((le_max_left K₁ K₂).trans hk)
  have hnode_close : ∀ g : Fin d → Fin (2 * N * N + 1), 0 < hatProd d N g u →
      ‖q_seq (φ k) g - pu‖ < ε := by
    intro g hg_pos
    have hg_dist : ‖gridPt d N g - u‖ ≤ Real.sqrt (d : ℝ) / (N : ℝ) :=
      hatProd_support_dist_le hNpos hu_le_N hg_pos
    have hg_dist_lt : ‖gridPt d N g - u‖ < δ := hg_dist.trans_lt (hstep_small.trans_le (min_le_left _ _))
    have hg_norm : ‖gridPt d N g‖ ≤ ‖u‖ + Real.sqrt (d : ℝ) + 1 := by
      have h1 := hatProd_support_norm_le hNpos hg_pos
      have h2 : Real.sqrt (d : ℝ) / (N : ℝ) ≤ Real.sqrt (d : ℝ) :=
        div_le_self (Real.sqrt_nonneg _) (by exact_mod_cast hNpos)
      linarith
    have hvg_dist : ‖v_seq (φ k) (gridPt d N g) - v u‖ < δ := by
      have hlip_g := hL (φ k) (gridPt d N g) u hg_norm (by linarith [Real.sqrt_nonneg (d : ℝ)])
      have hLv : L * ‖gridPt d N g - u‖ < δ / 2 := by
        calc L * ‖gridPt d N g - u‖ ≤ (L + 1) * (Real.sqrt (d : ℝ) / (N : ℝ)) :=
              mul_le_mul (by linarith) hg_dist (norm_nonneg _) (by positivity)
          _ < (L + 1) * (δ / (2 * (L + 1))) :=
              mul_lt_mul_of_pos_left (hstep_small.trans_le (min_le_right _ _)) (by positivity)
          _ = δ / 2 := by field_simp [show L + 1 ≠ 0 by positivity]
      have htri : ‖v_seq (φ k) (gridPt d N g) - v u‖ ≤
          ‖v_seq (φ k) (gridPt d N g) - v_seq (φ k) u‖ + ‖v_seq (φ k) u - v u‖ := by
        have : v_seq (φ k) (gridPt d N g) - v u =
            (v_seq (φ k) (gridPt d N g) - v_seq (φ k) u) + (v_seq (φ k) u - v u) := by abel
        rw [this]; exact norm_add_le _ _
      linarith
    rw [hq_fix (φ k) g]
    have hpair : dist (gridPt d N g, v_seq (φ k) (gridPt d N g)) (u, v u) < δ := by
      rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]
      exact max_lt hg_dist_lt hvg_dist
    simpa [dist_eq_norm, pu, v_seq, p_seq] using hδ_resp hpair
  rw [dist_eq_norm]
  have hdiff : p_seq (φ k) u - pu =
      ∑ g : Fin d → Fin (2 * N * N + 1), hatProd d N g u • (q_seq (φ k) g - pu) := by
    dsimp only [p_seq, gridInterp]
    simp_rw [smul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_smul, hatProd_sum_eq_one hNpos u, one_smul]
  rw [hdiff]
  have hnorm_sum : ‖∑ g, hatProd d N g u • (q_seq (φ k) g - pu)‖ ≤
      ∑ g, hatProd d N g u * ‖q_seq (φ k) g - pu‖ := by
    calc ‖∑ g, hatProd d N g u • (q_seq (φ k) g - pu)‖
        ≤ ∑ g, ‖hatProd d N g u • (q_seq (φ k) g - pu)‖ := norm_sum_le _ _
      _ = ∑ g, hatProd d N g u * ‖q_seq (φ k) g - pu‖ :=
            Finset.sum_congr rfl fun g _ => by
              rw [norm_smul, Real.norm_of_nonneg (hatProd_nonneg d N g u)]
  have hex_pos : ∃ g₀ : Fin d → Fin (2 * N * N + 1), 0 < hatProd d N g₀ u := by
    by_contra hall
    push Not at hall
    have hsum0 : ∑ g : Fin d → Fin (2 * N * N + 1), hatProd d N g u = 0 :=
      Finset.sum_eq_zero fun g _ => le_antisymm (hall g) (hatProd_nonneg d N g u)
    linarith [hatProd_sum_eq_one hNpos u]
  obtain ⟨g₀, hg₀⟩ := hex_pos
  have hlt_sum : ∑ g, hatProd d N g u * ‖q_seq (φ k) g - pu‖ <
      ∑ g, hatProd d N g u * ε := by
    refine Finset.sum_lt_sum (fun g _ => ?_) ⟨g₀, Finset.mem_univ g₀,
      mul_lt_mul_of_pos_left (hnode_close g₀ hg₀) hg₀⟩
    by_cases hg : 0 < hatProd d N g u
    · exact mul_le_mul_of_nonneg_left (hnode_close g hg).le hg.le
    · have h0 : hatProd d N g u = 0 := le_antisymm (not_lt.mp hg) (hatProd_nonneg d N g u)
      simp [h0]
  rw [← Finset.sum_mul, hatProd_sum_eq_one hNpos u, one_mul] at hlt_sum
  exact hnorm_sum.trans_lt hlt_sum

/-- **the core construction (existence of continuous Gaussian equilibrium price field):**
For any `τ > 0`, there exists a continuous field `p : ℝ^d → (Fin mV → ℝ)` solving the
continuum fixed-point equation `p u = regResp (R + T u) (gaussConv τ p u)` everywhere on `ℝ^d`. -/
theorem exists_gaussian_price_field {d mV m : ℕ}
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (ι : (Fin mV → ℝ) →L[ℝ] (X →L[ℝ] ℝ)) (hι_inj : Function.Injective ι)
    {β : ℝ} (hβ : 0 < β) {x : Fin m → X}
    (hsep : ∀ p ∈ LinearMap.range ι.toLinearMap, (∀ i : Fin m, p (x i) = 0) → p = 0)
    (R : X →L[ℝ] ℝ) (T : EuclideanSpace ℝ (Fin d) →L[ℝ] (X →L[ℝ] ℝ))
    {τ : ℝ} (hτ : 0 < τ) :
    ∃ p : EuclideanSpace ℝ (Fin d) → (Fin mV → ℝ),
      Continuous p ∧
      ∀ u : EuclideanSpace ℝ (Fin d),
        p u = regResp ι hι_inj hβ hsep (R + T u) (gaussConv τ p u) := by
  obtain ⟨c_coerc, hc_pos, hc_bd⟩ := exists_coercive_bound ι hι_inj
  have hgrid_fp : ∀ n : ℕ, ∃ q : (Fin d → Fin (2 * (n + 1) * (n + 1) + 1)) → (Fin mV → ℝ),
      (∀ g, ‖ι (q g)‖ ≤ 4 * ‖R + T (gridPt d (n + 1) g)‖) ∧
      ∀ g, q g = regResp ι hι_inj hβ hsep (R + T (gridPt d (n + 1) g))
        (gaussConv τ (gridInterp d (n + 1) mV q) (gridPt d (n + 1) g)) :=
    fun n => exists_grid_fixed_point_one ι hι_inj hβ hsep R T τ (n + 1)
  choose q_seq hq_bd hq_fix using hgrid_fp
  let p_seq : ℕ → EuclideanSpace ℝ (Fin d) → (Fin mV → ℝ) :=
    fun n => gridInterp d (n + 1) mV (q_seq n)
  let v_seq : ℕ → EuclideanSpace ℝ (Fin d) → (Fin mV → ℝ) :=
    fun n => gaussConv τ (p_seq n)
  set A₀ : ℝ := 4 * (‖R‖ + ‖T‖ * Real.sqrt (d : ℝ)) / c_coerc
  set B₀ : ℝ := 4 * ‖T‖ / c_coerc
  have hA₀ : 0 ≤ A₀ := by positivity
  have hB₀ : 0 ≤ B₀ := by positivity
  have hp_cont : ∀ n, Continuous (p_seq n) := fun n => gridInterp_continuous_u d (n + 1) mV (q_seq n)
  have hp_bd : ∀ n y, ‖p_seq n y‖ ≤ A₀ + B₀ * ‖y‖ := by
    intro n y
    have hι_bd := gridInterp_uniform_growth (Nat.succ_pos n) R T ι (hq_bd n) y
    have h1 := hc_bd (p_seq n y)
    have hdiv := div_le_div_of_nonneg_right (h1.trans hι_bd) hc_pos.le
    rw [mul_div_cancel_left₀ _ hc_pos.ne'] at hdiv
    have hrw : (4 * (‖R‖ + ‖T‖ * Real.sqrt (d : ℝ)) + 4 * ‖T‖ * ‖y‖) / c_coerc =
        A₀ + B₀ * ‖y‖ := by dsimp only [A₀, B₀]; ring
    linarith
  have hv_bd : ∀ n u, ‖v_seq n u‖ ≤ A₀ + B₀ * (‖u‖ + Real.sqrt ((d : ℝ) * τ)) :=
    fun n u => gaussConv_linear_growth hτ.le hB₀ (hp_cont n) (hp_bd n) u
  have hv_lip : ∀ R₀ : ℝ, 0 ≤ R₀ → ∃ L : ℝ, 0 ≤ L ∧
      ∀ n u₁ u₂, ‖u₁‖ ≤ R₀ → ‖u₂‖ ≤ R₀ → ‖v_seq n u₁ - v_seq n u₂‖ ≤ L * ‖u₁ - u₂‖ := by
    intro R₀ hR₀
    obtain ⟨L, hL0, hL⟩ := gaussConv_lipschitzOn_closedBall (d := d) (E := Fin mV → ℝ) hτ hR₀ hA₀ hB₀
    exact ⟨L, hL0, fun n u₁ u₂ hu₁ hu₂ => hL (p_seq n) (hp_cont n) (hp_bd n) u₁ u₂ hu₁ hu₂⟩
  obtain ⟨φ, v, hφ_mono, hv_cont, hv_lim⟩ := exists_equicont_subseq v_seq
    (fun u => A₀ + B₀ * (‖u‖ + Real.sqrt ((d : ℝ) * τ))) hv_bd hv_lip
  let p : EuclideanSpace ℝ (Fin d) → (Fin mV → ℝ) :=
    fun u => regResp ι hι_inj hβ hsep (R + T u) (v u)
  have hp_lim_cont : Continuous p :=
    regResp_continuous_comp ι hι_inj hβ hsep R T continuous_id hv_cont
  have hp_tendsto : ∀ u : EuclideanSpace ℝ (Fin d),
      Tendsto (fun k => p_seq (φ k) u) atTop (𝓝 (p u)) :=
    fun u => gridInterp_tendsto_regResp ι hι_inj hβ hsep R T τ q_seq hq_fix hφ_mono v hv_lip hv_lim u
  refine ⟨p, hp_lim_cont, fun u => ?_⟩
  have hdom := gaussConv_tendsto_of_dominated τ
    (fun k => hp_cont (φ k)) (fun k y => hp_bd (φ k) y) hp_tendsto u
  have hv_eq : v u = gaussConv τ p u := tendsto_nhds_unique (hv_lim u) hdom
  dsimp only [p]
  rw [hv_eq]

/-! ### Part 5: Jensen & iterated semigroup inequality `(7)` -/

/-- One-step semigroup inequality: `G u + (1 / 2) * ‖ι (gaussConv τ p u) - ι (p u)‖ ≤ gaussConv τ G u`. -/
theorem gaussian_price_field_one_step {d mV m : ℕ}
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (ι : (Fin mV → ℝ) →L[ℝ] (X →L[ℝ] ℝ)) (hι_inj : Function.Injective ι)
    {β : ℝ} (hβ : 0 < β) {x : Fin m → X}
    (hsep : ∀ p ∈ LinearMap.range ι.toLinearMap, (∀ i : Fin m, p (x i) = 0) → p = 0)
    (R : X →L[ℝ] ℝ) (T : EuclideanSpace ℝ (Fin d) →L[ℝ] (X →L[ℝ] ℝ))
    {τ : ℝ} (_hτ : 0 < τ)
    {p : EuclideanSpace ℝ (Fin d) → (Fin mV → ℝ)}
    (hp_cont : Continuous p)
    (hp_eq : ∀ u, p u = regResp ι hι_inj hβ hsep (R + T u) (gaussConv τ p u))
    (u : EuclideanSpace ℝ (Fin d)) :
    let G : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun y => ‖(R + T y) + ι (p y)‖ + J_reg β x (ι (p y))
    G u + (1 / 2 : ℝ) * ‖ι (gaussConv τ p u) - ι (p u)‖ ≤ gaussConv τ G u := by
  have := isProbabilityMeasure_gaussMeas d τ
  obtain ⟨c_coerc, hc_pos, hc_bd⟩ := exists_coercive_bound ι hι_inj
  intro G
  -- Linear growth of `p` and `ι ∘ p`
  have hιp_bd : ∀ y, ‖ι (p y)‖ ≤ 4 * ‖R‖ + (4 * ‖T‖) * ‖y‖ := by
    intro y
    have h1 := (regResp_growth ι hι_inj hβ hsep (R + T y) (gaussConv τ p y)).2.1
    rw [← hp_eq y] at h1
    have hL : ‖R + T y‖ ≤ ‖R‖ + ‖T‖ * ‖y‖ := by linarith [norm_add_le R (T y), T.le_opNorm y]
    linarith
  have hp_bd : ∀ y, ‖p y‖ ≤ (4 * ‖R‖ / c_coerc) + (4 * ‖T‖ / c_coerc) * ‖y‖ := by
    intro y
    have h1 := (hc_bd (p y)).trans (hιp_bd y)
    have h2 := div_le_div_of_nonneg_right h1 hc_pos.le
    rw [mul_div_cancel_left₀ _ hc_pos.ne'] at h2
    linarith [show (4 * ‖R‖ + 4 * ‖T‖ * ‖y‖) / c_coerc =
      4 * ‖R‖ / c_coerc + 4 * ‖T‖ / c_coerc * ‖y‖ by ring]
  -- Step 1: Compare `p u` against `gaussConv τ p u` in `regResp_le`
  have hcmp := regResp_le ι hι_inj hβ hsep (R + T u) (gaussConv τ p u) (gaussConv τ p u)
  rw [← hp_eq u] at hcmp
  dsimp only [respObj] at hcmp
  rw [sub_self, norm_zero, mul_zero, add_zero, norm_sub_rev (ι (p u))] at hcmp
  -- Step 2: Jensen for `‖(R + T u) + ι (gaussConv τ p u)‖ ≤ ∫ ‖(R + T (u + z)) + ι (p (u + z))‖`
  have hint_p : Integrable (fun z => p (u + z)) (gaussMeas d τ) :=
    integrable_of_linear_growth τ hp_cont hp_bd u
  have hι_comm : ι (gaussConv τ p u) = ∫ z, ι (p (u + z)) ∂gaussMeas d τ :=
    (ι.integral_comp_comm hint_p).symm
  have hTz_int : Integrable (fun z : EuclideanSpace ℝ (Fin d) => T z) (gaussMeas d τ) :=
    (integrable_of_linear_growth τ T.continuous (A := 0) (B := ‖T‖)
      (fun y => by simpa using T.le_opNorm y) 0).congr
      (Eventually.of_forall fun z => by simp)
  have hTz_zero : ∫ z : EuclideanSpace ℝ (Fin d), T z ∂gaussMeas d τ = 0 := by
    have hbasis : (fun z : EuclideanSpace ℝ (Fin d) => T z) =
        fun z => ∑ i : Fin d, z i • T (EuclideanSpace.single i 1) := by
      funext z
      have hz : z = ∑ i : Fin d, z i • EuclideanSpace.single i (1 : ℝ) := by
        simpa [EuclideanSpace.basisFun_apply] using ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr z).symm
      conv_lhs => rw [hz]
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => map_smul T (z i) _
    rw [hbasis]
    have hint_i : ∀ i : Fin d, Integrable
        (fun z : EuclideanSpace ℝ (Fin d) => z i • T (EuclideanSpace.single i 1)) (gaussMeas d τ) := by
      intro i
      have h1 : Integrable (fun z : EuclideanSpace ℝ (Fin d) => z i) (gaussMeas d τ) :=
        ((integrable_norm_pow_gaussMeas d τ 1).congr (Eventually.of_forall fun z => pow_one ‖z‖)).mono'
          (PiLp.continuous_apply 2 _ i).aestronglyMeasurable
          (Eventually.of_forall fun z => PiLp.norm_apply_le z i)
      exact h1.smul_const _
    rw [integral_finsetSum _ fun i _ => hint_i i]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [integral_smul_const, integral_coord_gaussMeas, zero_smul]
  have h12_int : Integrable (fun z : EuclideanSpace ℝ (Fin d) => (R + T u) + T z) (gaussMeas d τ) :=
    (integrable_const (R + T u)).add hTz_int
  have hint_L : Integrable (fun z : EuclideanSpace ℝ (Fin d) => (R + T (u + z)) + ι (p (u + z)))
      (gaussMeas d τ) := by
    have h2 : Integrable (fun z => ι (p (u + z))) (gaussMeas d τ) := ι.integrable_comp hint_p
    refine (h12_int.add h2).congr (Eventually.of_forall fun z => ?_)
    show ((R + T u) + T z) + ι (p (u + z)) = (R + T (u + z)) + ι (p (u + z))
    rw [map_add]; abel
  have hmean_eq : (R + T u) + ι (gaussConv τ p u) =
      ∫ z, ((R + T (u + z)) + ι (p (u + z))) ∂gaussMeas d τ := by
    have hrew : (fun z => (R + T (u + z)) + ι (p (u + z))) =
        fun z => ((R + T u) + T z) + ι (p (u + z)) := by
      ext z; rw [map_add]; abel
    rw [hrew, integral_add h12_int (ι.integrable_comp hint_p),
      integral_add (integrable_const (R + T u)) hTz_int, integral_const, probReal_univ, one_smul,
      hTz_zero, add_zero, hι_comm]
  have hjensen_norm : ‖(R + T u) + ι (gaussConv τ p u)‖ ≤
      ∫ z, ‖(R + T (u + z)) + ι (p (u + z))‖ ∂gaussMeas d τ := by
    rw [hmean_eq]
    exact norm_integral_le_integral_norm _
  -- Step 3: Jensen for `J_reg β x (ι (gaussConv τ p u)) ≤ ∫ J_reg β x (ι (p (u + z)))`
  have hint_coord_sq : ∀ i : Fin m,
      Integrable (fun z => (ι (p (u + z)) (x i)) ^ 2) (gaussMeas d τ) := by
    intro i
    have hf : Continuous (fun z => (ι (p (u + z)) (x i)) ^ 2) :=
      (((ContinuousLinearMap.apply ℝ ℝ (x i)).continuous.comp
        (ι.continuous.comp (hp_cont.comp (continuous_const.add continuous_id)))).pow 2)
    set hM : ℝ := (4 * ‖R‖ + 4 * ‖T‖ * ‖u‖) * ‖x i‖
    set hK : ℝ := (4 * ‖T‖) * ‖x i‖
    have h1 : Integrable (fun z : EuclideanSpace ℝ (Fin d) =>
        (2 * hM ^ 2) + (2 * hK ^ 2) * ‖z‖ ^ 2) (gaussMeas d τ) :=
      (integrable_const _).add ((integrable_norm_pow_gaussMeas d τ 2).const_mul _)
    refine h1.mono' hf.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hval : |ι (p (u + z)) (x i)| ≤ hM + hK * ‖z‖ := by
      have h1 := (ι (p (u + z))).le_opNorm (x i)
      rw [Real.norm_eq_abs] at h1
      have h2 := hιp_bd (u + z)
      have htri : ‖u + z‖ ≤ ‖u‖ + ‖z‖ := norm_add_le u z
      have h3 : ‖ι (p (u + z))‖ ≤ (4 * ‖R‖ + 4 * ‖T‖ * ‖u‖) + (4 * ‖T‖) * ‖z‖ := by
        nlinarith [norm_nonneg T]
      have h4 := mul_le_mul_of_nonneg_right h3 (norm_nonneg (x i))
      dsimp only [hM, hK]; linarith
    have hsq : (ι (p (u + z)) (x i)) ^ 2 ≤ (hM + hK * ‖z‖) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hval 2
    nlinarith [sq_nonneg (hM - hK * ‖z‖)]
  have hjensen_J : J_reg β x (ι (gaussConv τ p u)) ≤
      ∫ z, J_reg β x (ι (p (u + z))) ∂gaussMeas d τ := by
    unfold J_reg
    rw [integral_const_mul, integral_finsetSum _ fun i _ => hint_coord_sq i]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) hβ.le
    let ev : (Fin mV → ℝ) →L[ℝ] ℝ := (ContinuousLinearMap.apply ℝ ℝ (x i)).comp ι
    have hev_eq : ι (gaussConv τ p u) (x i) = ∫ z, ev (p (u + z)) ∂gaussMeas d τ :=
      (ev.integral_comp_comm hint_p).symm
    rw [hev_eq]
    set μ_i : ℝ := ∫ z, ev (p (u + z)) ∂gaussMeas d τ
    have hvar : 0 ≤ ∫ z, (ev (p (u + z)) - μ_i) ^ 2 ∂gaussMeas d τ :=
      integral_nonneg fun _ => sq_nonneg _
    have hint_ev : Integrable (fun z => ev (p (u + z))) (gaussMeas d τ) := ev.integrable_comp hint_p
    have hint_ev_sq : Integrable (fun z => (ev (p (u + z))) ^ 2) (gaussMeas d τ) := hint_coord_sq i
    have hexp : ∀ z, (ev (p (u + z)) - μ_i) ^ 2 =
        ((ev (p (u + z))) ^ 2 - (2 * μ_i) * ev (p (u + z))) + μ_i ^ 2 := fun z => by ring
    simp_rw [hexp] at hvar
    have hsub_int : Integrable (fun z => (ev (p (u + z))) ^ 2 - (2 * μ_i) * ev (p (u + z)))
        (gaussMeas d τ) := hint_ev_sq.sub (hint_ev.const_mul (2 * μ_i))
    rw [integral_add hsub_int (integrable_const _),
      integral_sub hint_ev_sq (hint_ev.const_mul (2 * μ_i)),
      integral_const_mul, integral_const, probReal_univ, one_smul] at hvar
    change μ_i ^ 2 ≤ ∫ z, (ev (p (u + z))) ^ 2 ∂gaussMeas d τ
    linarith
  have hint_J : Integrable (fun z => J_reg β x (ι (p (u + z)))) (gaussMeas d τ) := by
    unfold J_reg
    exact (integrable_finsetSum _ fun i _ => hint_coord_sq i).const_mul β
  have hG_add : gaussConv τ G u =
      (∫ z, ‖(R + T (u + z)) + ι (p (u + z))‖ ∂gaussMeas d τ) +
      (∫ z, J_reg β x (ι (p (u + z))) ∂gaussMeas d τ) :=
    integral_add hint_L.norm hint_J
  dsimp only [G]
  linarith

/-- Zero-variance Gaussian convolution is the identity `gaussConv 0 f u = f u`. -/
theorem gaussConv_zero_eq {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : EuclideanSpace ℝ (Fin d) → E) (u : EuclideanSpace ℝ (Fin d)) :
    gaussConv 0 f u = f u := by
  dsimp only [gaussConv, gaussMeas]
  have hpi : Measure.pi (fun _ : Fin d => ProbabilityTheory.gaussianReal 0 (0 : ℝ).toNNReal) =
      Measure.dirac (0 : Fin d → ℝ) := by
    simp only [Real.toNNReal_zero, ProbabilityTheory.gaussianReal_zero_var]
    refine Measure.pi_eq (μ := fun _ : Fin d => Measure.dirac (0 : ℝ)) fun S hS => ?_
    rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hS)]
    by_cases h0 : (0 : Fin d → ℝ) ∈ Set.univ.pi S
    · rw [Set.indicator_of_mem h0, Pi.one_apply]
      symm
      exact Finset.prod_eq_one fun i _ => by
        have hi : (0 : ℝ) ∈ S i := h0 i (Set.mem_univ i)
        rw [Measure.dirac_apply' _ (hS i), Set.indicator_of_mem hi]; rfl
    · rw [Set.indicator_of_notMem h0]
      simp only [Set.mem_univ_pi, not_forall] at h0
      obtain ⟨i₀, hi₀⟩ := h0
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by
        have hi : (0 : ℝ) ∉ S i₀ := hi₀
        rw [Measure.dirac_apply' _ (hS i₀), Set.indicator_of_notMem hi])
  have hmap_dirac : (Measure.dirac (0 : Fin d → ℝ)).map (WithLp.toLp 2) =
      Measure.dirac (0 : EuclideanSpace ℝ (Fin d)) := by
    refine Measure.ext fun S hS => ?_
    rw [Measure.map_apply (continuous_toLp d).measurable hS,
      Measure.dirac_apply' _ ((continuous_toLp d).measurable hS),
      Measure.dirac_apply' _ hS]
    rfl
  rw [hpi, hmap_dirac, integral_dirac, add_zero]

/-- **the core construction (7)` (iterated semigroup inequality for `s = k * τ`):**
For every `k : ℕ` and `u ∈ ℝ^d`,
`(1 / 2) * ‖ι (gaussConv (k * τ) p u) - ι (p u)‖ ≤ gaussConv (k * τ) G u - G u`. -/
theorem gaussian_price_field_semigroup_ineq {d mV m : ℕ}
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (ι : (Fin mV → ℝ) →L[ℝ] (X →L[ℝ] ℝ)) (hι_inj : Function.Injective ι)
    {β : ℝ} (hβ : 0 < β) {x : Fin m → X}
    (hsep : ∀ p ∈ LinearMap.range ι.toLinearMap, (∀ i : Fin m, p (x i) = 0) → p = 0)
    (R : X →L[ℝ] ℝ) (T : EuclideanSpace ℝ (Fin d) →L[ℝ] (X →L[ℝ] ℝ))
    {τ : ℝ} (hτ : 0 < τ)
    {p : EuclideanSpace ℝ (Fin d) → (Fin mV → ℝ)}
    (hp_cont : Continuous p)
    (hp_eq : ∀ u, p u = regResp ι hι_inj hβ hsep (R + T u) (gaussConv τ p u)) :
    let G : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun y => ‖(R + T y) + ι (p y)‖ + J_reg β x (ι (p y))
    ∀ (k : ℕ) (u : EuclideanSpace ℝ (Fin d)),
      (1 / 2 : ℝ) * ‖ι (gaussConv ((k : ℝ) * τ) p u) - ι (p u)‖ ≤
        gaussConv ((k : ℝ) * τ) G u - G u := by
  have := isProbabilityMeasure_gaussMeas d τ
  obtain ⟨c_coerc, hc_pos, hc_bd⟩ := exists_coercive_bound ι hι_inj
  intro G
  have hG_cont : Continuous G :=
    ((continuous_const.add T.continuous).add (ι.continuous.comp hp_cont)).norm.add
      ((J_reg_continuous β x).comp (ι.continuous.comp hp_cont))
  have hG_bd : ∀ y, ‖G y‖ ≤ 3 * ‖R‖ + (3 * ‖T‖) * ‖y‖ := by
    intro y
    have hnn : 0 ≤ G y := add_nonneg (norm_nonneg _) (J_reg_nonneg hβ.le x _)
    rw [Real.norm_of_nonneg hnn]
    have h3 := (regResp_growth ι hι_inj hβ hsep (R + T y) (gaussConv τ p y)).2.2
    rw [← hp_eq y] at h3
    have hL : ‖R + T y‖ ≤ ‖R‖ + ‖T‖ * ‖y‖ := by linarith [norm_add_le R (T y), T.le_opNorm y]
    linarith
  have hp_bd : ∀ y, ‖p y‖ ≤ (4 * ‖R‖ / c_coerc) + (4 * ‖T‖ / c_coerc) * ‖y‖ := by
    intro y
    have h4 := (regResp_growth ι hι_inj hβ hsep (R + T y) (gaussConv τ p y)).2.1
    rw [← hp_eq y] at h4
    have hL : ‖R + T y‖ ≤ ‖R‖ + ‖T‖ * ‖y‖ := by linarith [norm_add_le R (T y), T.le_opNorm y]
    have h1 : c_coerc * ‖p y‖ ≤ 4 * ‖R‖ + 4 * ‖T‖ * ‖y‖ := by linarith [hc_bd (p y)]
    have h2 := div_le_div_of_nonneg_right h1 hc_pos.le
    rw [mul_div_cancel_left₀ _ hc_pos.ne'] at h2
    linarith [show (4 * ‖R‖ + 4 * ‖T‖ * ‖y‖) / c_coerc =
      4 * ‖R‖ / c_coerc + 4 * ‖T‖ / c_coerc * ‖y‖ by ring]
  intro k
  induction k with
  | zero =>
    intro u
    rw [Nat.cast_zero, zero_mul, gaussConv_zero_eq p u, gaussConv_zero_eq G u,
      sub_self, norm_zero, mul_zero, sub_self]
  | succ k ih =>
    intro u
    have hstep1 := gaussian_price_field_one_step ι hι_inj hβ hsep R T hτ hp_cont hp_eq u
    have hkt_nn : 0 ≤ (k : ℝ) * τ := by positivity
    have hcast : (((k + 1 : ℕ) : ℝ) * τ) = τ + (k : ℝ) * τ := by push_cast; ring
    rw [hcast]
    have hsemi_p : gaussConv (τ + (k : ℝ) * τ) p u = gaussConv τ (gaussConv ((k : ℝ) * τ) p) u :=
      (gaussConv_semigroup hτ.le hkt_nn hp_cont hp_bd u).symm
    have hsemi_G : gaussConv (τ + (k : ℝ) * τ) G u = gaussConv τ (gaussConv ((k : ℝ) * τ) G) u :=
      (gaussConv_semigroup hτ.le hkt_nn hG_cont hG_bd u).symm
    rw [hsemi_p, hsemi_G]
    -- Continuity and linear growth of `gaussConv (k * τ) p` and `gaussConv (k * τ) G`
    have hcp_cont : Continuous (gaussConv ((k : ℝ) * τ) p) := by
      by_cases hk0 : k = 0
      · subst hk0
        have heq : gaussConv (((0 : ℕ) : ℝ) * τ) p = p := by
          ext y; rw [Nat.cast_zero, zero_mul, gaussConv_zero_eq]
        rw [heq]; exact hp_cont
      · have hkt_pos : 0 < (k : ℝ) * τ := mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)) hτ
        rw [continuous_iff_continuousAt]
        intro u₀
        obtain ⟨L, hL0, hL⟩ := gaussConv_lipschitzOn_closedBall (d := d) (E := Fin mV → ℝ)
          (A := 4 * ‖R‖ / c_coerc) (B := 4 * ‖T‖ / c_coerc)
          hkt_pos (by positivity : 0 ≤ ‖u₀‖ + 1) (by positivity) (by positivity)
        rw [Metric.continuousAt_iff]
        intro ε hε
        refine ⟨min 1 (ε / (L + 1)), lt_min zero_lt_one (div_pos hε (by positivity)), fun y hy => ?_⟩
        rw [dist_eq_norm] at hy ⊢
        have hy_norm : ‖y‖ ≤ ‖u₀‖ + 1 := by
          have h1 : y = (y - u₀) + u₀ := by abel
          have htri := norm_add_le (y - u₀) u₀
          rw [← h1] at htri; linarith [lt_of_lt_of_le hy (min_le_left _ _)]
        have h1 := hL p hp_cont hp_bd y u₀ hy_norm (by linarith)
        calc ‖gaussConv ((k : ℝ) * τ) p y - gaussConv ((k : ℝ) * τ) p u₀‖
            ≤ (L + 1) * ‖y - u₀‖ := h1.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
          _ < (L + 1) * (ε / (L + 1)) :=
                mul_lt_mul_of_pos_left (lt_of_lt_of_le hy (min_le_right _ _)) (by positivity)
          _ = ε := mul_div_cancel₀ _ (by positivity)
    have hcp_bd : ∀ y, ‖gaussConv ((k : ℝ) * τ) p y‖ ≤
        (4 * ‖R‖ / c_coerc + (4 * ‖T‖ / c_coerc) * Real.sqrt ((d : ℝ) * ((k : ℝ) * τ))) +
        (4 * ‖T‖ / c_coerc) * ‖y‖ := by
      intro y
      have h1 := gaussConv_linear_growth hkt_nn (by positivity) hp_cont hp_bd y
      linarith
    have hcG_cont : Continuous (gaussConv ((k : ℝ) * τ) G) := by
      by_cases hk0 : k = 0
      · subst hk0
        have heq : gaussConv (((0 : ℕ) : ℝ) * τ) G = G := by
          ext y; rw [Nat.cast_zero, zero_mul, gaussConv_zero_eq]
        rw [heq]; exact hG_cont
      · have hkt_pos : 0 < (k : ℝ) * τ := mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)) hτ
        rw [continuous_iff_continuousAt]
        intro u₀
        obtain ⟨L, hL0, hL⟩ := gaussConv_lipschitzOn_closedBall (d := d) (E := ℝ)
          (A := 3 * ‖R‖) (B := 3 * ‖T‖)
          hkt_pos (by positivity : 0 ≤ ‖u₀‖ + 1) (by positivity) (by positivity)
        rw [Metric.continuousAt_iff]
        intro ε hε
        refine ⟨min 1 (ε / (L + 1)), lt_min zero_lt_one (div_pos hε (by positivity)), fun y hy => ?_⟩
        rw [dist_eq_norm] at hy ⊢
        have hy_norm : ‖y‖ ≤ ‖u₀‖ + 1 := by
          have h1 : y = (y - u₀) + u₀ := by abel
          have htri := norm_add_le (y - u₀) u₀
          rw [← h1] at htri; linarith [lt_of_lt_of_le hy (min_le_left _ _)]
        have h1 := hL G hG_cont hG_bd y u₀ hy_norm (by linarith)
        calc ‖gaussConv ((k : ℝ) * τ) G y - gaussConv ((k : ℝ) * τ) G u₀‖
            ≤ (L + 1) * ‖y - u₀‖ := h1.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
          _ < (L + 1) * (ε / (L + 1)) :=
                mul_lt_mul_of_pos_left (lt_of_lt_of_le hy (min_le_right _ _)) (by positivity)
          _ = ε := mul_div_cancel₀ _ (by positivity)
    have hcG_bd : ∀ y, ‖gaussConv ((k : ℝ) * τ) G y‖ ≤
        (3 * ‖R‖ + (3 * ‖T‖) * Real.sqrt ((d : ℝ) * ((k : ℝ) * τ))) + (3 * ‖T‖) * ‖y‖ := by
      intro y
      have h1 := gaussConv_linear_growth hkt_nn (by positivity) hG_cont hG_bd y
      linarith
    have hint_cp : Integrable (fun z => gaussConv ((k : ℝ) * τ) p (u + z)) (gaussMeas d τ) :=
      integrable_of_linear_growth τ hcp_cont hcp_bd u
    have hint_p : Integrable (fun z => p (u + z)) (gaussMeas d τ) :=
      integrable_of_linear_growth τ hp_cont hp_bd u
    have hint_cG : Integrable (fun z => gaussConv ((k : ℝ) * τ) G (u + z)) (gaussMeas d τ) :=
      integrable_of_linear_growth τ hcG_cont hcG_bd u
    have hint_G : Integrable (fun z => G (u + z)) (gaussMeas d τ) :=
      integrable_of_linear_growth τ hG_cont hG_bd u
    have htri_main : ‖ι (gaussConv τ (gaussConv ((k : ℝ) * τ) p) u) - ι (p u)‖ ≤
        ‖ι (gaussConv τ (gaussConv ((k : ℝ) * τ) p) u) - ι (gaussConv τ p u)‖ +
        ‖ι (gaussConv τ p u) - ι (p u)‖ := by
      have : ι (gaussConv τ (gaussConv ((k : ℝ) * τ) p) u) - ι (p u) =
          (ι (gaussConv τ (gaussConv ((k : ℝ) * τ) p) u) - ι (gaussConv τ p u)) +
          (ι (gaussConv τ p u) - ι (p u)) := by abel
      rw [this]; exact norm_add_le _ _
    have hdiff_int : (1 / 2 : ℝ) * ‖ι (gaussConv τ (gaussConv ((k : ℝ) * τ) p) u) -
          ι (gaussConv τ p u)‖ ≤
        gaussConv τ (gaussConv ((k : ℝ) * τ) G) u - gaussConv τ G u := by
      have hsub_eq : ι (gaussConv τ (gaussConv ((k : ℝ) * τ) p) u) - ι (gaussConv τ p u) =
          ∫ z, (ι (gaussConv ((k : ℝ) * τ) p (u + z)) - ι (p (u + z))) ∂gaussMeas d τ := by
        rw [← map_sub]
        change ι ((∫ z, gaussConv ((k : ℝ) * τ) p (u + z) ∂gaussMeas d τ) -
          (∫ z, p (u + z) ∂gaussMeas d τ)) = _
        have hdiff_int_p : Integrable
            (fun z => gaussConv ((k : ℝ) * τ) p (u + z) - p (u + z)) (gaussMeas d τ) :=
          hint_cp.sub hint_p
        rw [← integral_sub hint_cp hint_p, ← ι.integral_comp_comm hdiff_int_p]
        congr 1; funext z; exact map_sub ι _ _
      rw [hsub_eq]
      have hnorm_le : ‖∫ z, (ι (gaussConv ((k : ℝ) * τ) p (u + z)) - ι (p (u + z))) ∂gaussMeas d τ‖ ≤
          ∫ z, ‖ι (gaussConv ((k : ℝ) * τ) p (u + z)) - ι (p (u + z))‖ ∂gaussMeas d τ :=
        norm_integral_le_integral_norm _
      have hint_diff_norm : Integrable (fun z =>
          (1 / 2 : ℝ) * ‖ι (gaussConv ((k : ℝ) * τ) p (u + z)) - ι (p (u + z))‖) (gaussMeas d τ) :=
        ((ι.integrable_comp hint_cp).sub (ι.integrable_comp hint_p)).norm.const_mul (1 / 2)
      calc (1 / 2 : ℝ) * ‖∫ z, (ι (gaussConv ((k : ℝ) * τ) p (u + z)) - ι (p (u + z))) ∂gaussMeas d τ‖
          ≤ (1 / 2 : ℝ) * ∫ z, ‖ι (gaussConv ((k : ℝ) * τ) p (u + z)) - ι (p (u + z))‖ ∂gaussMeas d τ :=
            mul_le_mul_of_nonneg_left hnorm_le (by norm_num)
        _ = ∫ z, (1 / 2 : ℝ) * ‖ι (gaussConv ((k : ℝ) * τ) p (u + z)) - ι (p (u + z))‖ ∂gaussMeas d τ :=
            (integral_const_mul _ _).symm
        _ ≤ ∫ z, (gaussConv ((k : ℝ) * τ) G (u + z) - G (u + z)) ∂gaussMeas d τ :=
            integral_mono hint_diff_norm (hint_cG.sub hint_G) fun z => ih (u + z)
        _ = gaussConv τ (gaussConv ((k : ℝ) * τ) G) u - gaussConv τ G u :=
            integral_sub hint_cG hint_G
    linarith

end FiniteRankC0Subspaces.GaussianPriceField
