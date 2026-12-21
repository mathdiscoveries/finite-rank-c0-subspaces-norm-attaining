/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FiniteRankC0Subspaces.C0Splitting
public import FiniteRankC0Subspaces.CommonHead
public import FiniteRankC0Subspaces.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Contact Angles, Common Finite Head, and Two-Scale Caps (the core construction)

Formalizes §§1–4 of the core construction-common-head.md`:
1. Orthogonal rotation and normalization of a rank-2 operator `T : X →L[ℝ] EuclideanSpace ℝ (Fin 2)`
   into rows `f, g : X →L[ℝ] ℝ` with `‖f‖ = 1` and `‖f + t • g‖ ≤ √(1 + t²)`.
2. Positive Lebesgue measure of the tilt contact set `K ⊆ [-1/4, 1/4]` via convexity of `t ↦ ‖f + t • g‖`
   and `lipschitz_volume_ne_zero` (no derivative API required).
3. Common countable support `J ⊆ Γ` for norm-preserving `ℓ¹`-lifts of the entire segment
   `{f + t • g : t ∈ [-1, 1]}`, countable `Finsupp J ℚ` cover via `CommonHead.restrict_parts`,
   and invocation of `CommonHead.two_caps` producing `R` arbitrarily close to `f` with both the
   outer curvature cap `A` on `|h| ≤ 1/2` and the inner curvature cap `A / 4` on `𝓝[≠] 0`.
-/

@[expose] public section

namespace FiniteRankC0Subspaces.ContactMeasure

open Filter MeasureTheory Metric Set Topology
open scoped Topology
open FiniteRankC0Subspaces
open FiniteRankC0Subspaces.C0Splitting
open FiniteRankC0Subspaces.CommonHead

/-! ### Part 1: Euclidean plane operators, rotations, and normalization (the core construction) -/

/-- Pair two continuous linear functionals `f, g : X →L[ℝ] ℝ` into an operator into `ℓ₂²`. -/
noncomputable def pairOp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f g : X →L[ℝ] ℝ) : X →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ({ toFun := fun x => (EuclideanSpace.equiv (Fin 2) ℝ).symm ![f x, g x]
     map_add' := fun x y => by
       ext i; fin_cases i <;> simp [EuclideanSpace.equiv]
     map_smul' := fun r x => by
       ext i; fin_cases i <;> simp [EuclideanSpace.equiv] } :
      X →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).mkContinuous (‖f‖ + ‖g‖) fun x => by
    have hsq : ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm ![f x, g x]‖ ^ 2 = (f x) ^ 2 + (g x) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_two, EuclideanSpace.equiv]
    have hle : (f x) ^ 2 + (g x) ^ 2 ≤ ((‖f‖ + ‖g‖) * ‖x‖) ^ 2 := by
      have hf : |f x| ≤ ‖f‖ * ‖x‖ := by simpa [Real.norm_eq_abs] using f.le_opNorm x
      have hg : |g x| ≤ ‖g‖ * ‖x‖ := by simpa [Real.norm_eq_abs] using g.le_opNorm x
      have h1 : (f x) ^ 2 ≤ (‖f‖ * ‖x‖) ^ 2 := by
        rw [← sq_abs (f x)]
        exact pow_le_pow_left₀ (abs_nonneg _) hf 2
      have h2 : (g x) ^ 2 ≤ (‖g‖ * ‖x‖) ^ 2 := by
        rw [← sq_abs (g x)]
        exact pow_le_pow_left₀ (abs_nonneg _) hg 2
      have hcross : 0 ≤ 2 * (‖f‖ * ‖x‖) * (‖g‖ * ‖x‖) := by positivity
      nlinarith
    have hnn : 0 ≤ (‖f‖ + ‖g‖) * ‖x‖ := by positivity
    change ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm ![f x, g x]‖ ≤ (‖f‖ + ‖g‖) * ‖x‖
    nlinarith [sq_nonneg (‖(EuclideanSpace.equiv (Fin 2) ℝ).symm ![f x, g x]‖ - (‖f‖ + ‖g‖) * ‖x‖),
      norm_nonneg ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![f x, g x])]

theorem pairOp_apply_zero {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f g : X →L[ℝ] ℝ) (x : X) : pairOp f g x 0 = f x := rfl

theorem pairOp_apply_one {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f g : X →L[ℝ] ℝ) (x : X) : pairOp f g x 1 = g x := rfl

theorem pairOp_norm_sq {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f g : X →L[ℝ] ℝ) (x : X) : ‖pairOp f g x‖ ^ 2 = (f x) ^ 2 + (g x) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two, pairOp_apply_zero, pairOp_apply_one]

theorem pairOp_sub {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f₁ g₁ f₂ g₂ : X →L[ℝ] ℝ) :
    pairOp f₁ g₁ - pairOp f₂ g₂ = pairOp (f₁ - f₂) (g₁ - g₂) := by
  ext x i
  fin_cases i <;> simp [pairOp_apply_zero, pairOp_apply_one]

theorem pairOp_norm_le_add {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f g : X →L[ℝ] ℝ) : ‖pairOp f g‖ ≤ ‖f‖ + ‖g‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  have hsq := pairOp_norm_sq f g x
  have hf : |f x| ≤ ‖f‖ * ‖x‖ := by simpa [Real.norm_eq_abs] using f.le_opNorm x
  have hg : |g x| ≤ ‖g‖ * ‖x‖ := by simpa [Real.norm_eq_abs] using g.le_opNorm x
  have h1 : (f x) ^ 2 ≤ (‖f‖ * ‖x‖) ^ 2 := by
    rw [← sq_abs (f x)]; exact pow_le_pow_left₀ (abs_nonneg _) hf 2
  have h2 : (g x) ^ 2 ≤ (‖g‖ * ‖x‖) ^ 2 := by
    rw [← sq_abs (g x)]; exact pow_le_pow_left₀ (abs_nonneg _) hg 2
  have hnn : 0 ≤ (‖f‖ + ‖g‖) * ‖x‖ := by positivity
  have hcross : 0 ≤ 2 * (‖f‖ * ‖x‖) * (‖g‖ * ‖x‖) := by positivity
  nlinarith [sq_nonneg (‖pairOp f g x‖ - (‖f‖ + ‖g‖) * ‖x‖), norm_nonneg (pairOp f g x)]

/-- If `‖f + t • g‖ ≤ √(1 + t²)` for all `t : ℝ` and `‖g‖ ≤ 1`, then `‖pairOp f g‖ ≤ 1`. -/
theorem pairOp_norm_le_one {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f g : X →L[ℝ] ℝ) (hlines : ∀ t : ℝ, ‖f + t • g‖ ≤ Real.sqrt (1 + t ^ 2))
    (hg : ‖g‖ ≤ 1) : ‖pairOp f g‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  have hsq := pairOp_norm_sq f g x
  by_cases hfx : f x = 0
  · rw [hfx, zero_pow two_ne_zero, zero_add] at hsq
    have hgx : |g x| ≤ ‖x‖ := by
      calc |g x| = ‖g x‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖g‖ * ‖x‖ := g.le_opNorm x
        _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hg (norm_nonneg x)
        _ = ‖x‖ := one_mul _
    have h1 : (g x) ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [← sq_abs (g x)]; exact pow_le_pow_left₀ (abs_nonneg _) hgx 2
    nlinarith [sq_nonneg (‖pairOp f g x‖ - ‖x‖), norm_nonneg (pairOp f g x), norm_nonneg x]
  · set t : ℝ := g x / f x
    have hline := hlines t
    have heval : |(f + t • g) x| ≤ Real.sqrt (1 + t ^ 2) * ‖x‖ := by
      calc |(f + t • g) x| = ‖(f + t • g) x‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖f + t • g‖ * ‖x‖ := (f + t • g).le_opNorm x
        _ ≤ Real.sqrt (1 + t ^ 2) * ‖x‖ := mul_le_mul_of_nonneg_right hline (norm_nonneg x)
    have hprod : (f x) ^ 2 + (g x) ^ 2 = f x * (f + t • g) x := by
      simp only [add_apply, smul_apply, smul_eq_mul, t]
      field_simp [hfx]
    have hmul : (f x) ^ 2 + (g x) ^ 2 ≤ |f x| * (Real.sqrt (1 + t ^ 2) * ‖x‖) := by
      calc (f x) ^ 2 + (g x) ^ 2 = |f x * (f + t • g) x| := by
            rw [← hprod, abs_of_nonneg (by positivity)]
        _ = |f x| * |(f + t • g) x| := abs_mul _ _
        _ ≤ |f x| * (Real.sqrt (1 + t ^ 2) * ‖x‖) := mul_le_mul_of_nonneg_left heval (abs_nonneg _)
    have hsqrt : |f x| * Real.sqrt (1 + t ^ 2) = ‖pairOp f g x‖ := by
      have hpos_lhs : 0 ≤ |f x| * Real.sqrt (1 + t ^ 2) := by positivity
      have hsq_lhs : (|f x| * Real.sqrt (1 + t ^ 2)) ^ 2 = ‖pairOp f g x‖ ^ 2 := by
        rw [mul_pow, sq_abs, Real.sq_sqrt (by positivity), hsq]
        dsimp only [t]; field_simp [hfx]
      nlinarith [sq_nonneg (|f x| * Real.sqrt (1 + t ^ 2) - ‖pairOp f g x‖),
        norm_nonneg (pairOp f g x)]
    have hle : ‖pairOp f g x‖ ^ 2 ≤ ‖pairOp f g x‖ * ‖x‖ := by
      rw [hsq, ← hsqrt]; linarith
    have hpos_n : 0 < ‖pairOp f g x‖ := by
      have : 0 < ‖pairOp f g x‖ ^ 2 := by rw [hsq]; positivity
      nlinarith [norm_nonneg (pairOp f g x)]
    nlinarith

/-- If `‖pairOp f g‖ ≤ 1` and `y ∈ closedBall 0 1` satisfies `f y = 1` and `g y = 0`, then
`pairOp f g` attains its operator norm (equal to `1`) at `y`. -/
theorem pairOp_attainsNorm_of_unit {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f g : X →L[ℝ] ℝ) (h1 : ‖pairOp f g‖ ≤ 1) {y : X} (hy : ‖y‖ ≤ 1)
    (hfy : f y = 1) (hgy : g y = 0) : AttainsNorm (pairOp f g) := by
  have hny : ‖pairOp f g y‖ = 1 := by
    have hsq := pairOp_norm_sq f g y
    rw [hfy, hgy] at hsq
    nlinarith [sq_nonneg (‖pairOp f g y‖ - 1), norm_nonneg (pairOp f g y)]
  have hge1 : 1 ≤ ‖pairOp f g‖ := by
    have h := (pairOp f g).le_opNorm y
    rw [hny] at h
    nlinarith [norm_nonneg (pairOp f g)]
  have hop : ‖pairOp f g‖ = 1 := le_antisymm h1 hge1
  exact ⟨y, hy, by rw [hny, hop]⟩

/-- Orthogonal rotation on `EuclideanSpace ℝ (Fin 2)` by angle `θ`. -/
noncomputable def rot2D (θ : ℝ) : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun u := (EuclideanSpace.equiv (Fin 2) ℝ).symm
    ![Real.cos θ * u 0 - Real.sin θ * u 1, Real.sin θ * u 0 + Real.cos θ * u 1]
  invFun u := (EuclideanSpace.equiv (Fin 2) ℝ).symm
    ![Real.cos θ * u 0 + Real.sin θ * u 1, -Real.sin θ * u 0 + Real.cos θ * u 1]
  map_add' u v := by
    ext i; fin_cases i <;> simp [EuclideanSpace.equiv] <;> ring
  map_smul' r u := by
    ext i; fin_cases i <;> simp [EuclideanSpace.equiv] <;> ring
  left_inv u := by
    ext i
    have hcs := Real.cos_sq_add_sin_sq θ
    fin_cases i <;> simp [EuclideanSpace.equiv]
    · calc Real.cos θ * (Real.cos θ * u.ofLp 0 - Real.sin θ * u.ofLp 1) +
            Real.sin θ * (Real.sin θ * u.ofLp 0 + Real.cos θ * u.ofLp 1)
          = (Real.cos θ ^ 2 + Real.sin θ ^ 2) * u.ofLp 0 := by ring
        _ = u.ofLp 0 := by rw [hcs, one_mul]
    · calc -(Real.sin θ * (Real.cos θ * u.ofLp 0 - Real.sin θ * u.ofLp 1)) +
            Real.cos θ * (Real.sin θ * u.ofLp 0 + Real.cos θ * u.ofLp 1)
          = (Real.cos θ ^ 2 + Real.sin θ ^ 2) * u.ofLp 1 := by ring
        _ = u.ofLp 1 := by rw [hcs, one_mul]
  right_inv u := by
    ext i
    have hcs := Real.cos_sq_add_sin_sq θ
    fin_cases i <;> simp [EuclideanSpace.equiv]
    · calc Real.cos θ * (Real.cos θ * u.ofLp 0 + Real.sin θ * u.ofLp 1) -
            Real.sin θ * (-(Real.sin θ * u.ofLp 0) + Real.cos θ * u.ofLp 1)
          = (Real.cos θ ^ 2 + Real.sin θ ^ 2) * u.ofLp 0 := by ring
        _ = u.ofLp 0 := by rw [hcs, one_mul]
    · calc Real.sin θ * (Real.cos θ * u.ofLp 0 + Real.sin θ * u.ofLp 1) +
            Real.cos θ * (-(Real.sin θ * u.ofLp 0) + Real.cos θ * u.ofLp 1)
          = (Real.cos θ ^ 2 + Real.sin θ ^ 2) * u.ofLp 1 := by ring
        _ = u.ofLp 1 := by rw [hcs, one_mul]
  norm_map' u := by
    have hcs := Real.cos_sq_add_sin_sq θ
    have hsq : ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm
        ![Real.cos θ * u 0 - Real.sin θ * u 1, Real.sin θ * u 0 + Real.cos θ * u 1]‖ ^ 2 =
        ‖u‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_two, EuclideanSpace.equiv, Real.norm_eq_abs, sq_abs]
      change (Real.cos θ * u.ofLp 0 - Real.sin θ * u.ofLp 1) ^ 2 +
          (Real.sin θ * u.ofLp 0 + Real.cos θ * u.ofLp 1) ^ 2 =
          u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2
      calc (Real.cos θ * u.ofLp 0 - Real.sin θ * u.ofLp 1) ^ 2 +
            (Real.sin θ * u.ofLp 0 + Real.cos θ * u.ofLp 1) ^ 2
          = (Real.cos θ ^ 2 + Real.sin θ ^ 2) * (u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2) := by ring
        _ = u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2 := by rw [hcs, one_mul]
    change ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm
        ![Real.cos θ * u 0 - Real.sin θ * u 1, Real.sin θ * u 0 + Real.cos θ * u 1]‖ = ‖u‖
    nlinarith [sq_nonneg (‖(EuclideanSpace.equiv (Fin 2) ℝ).symm
        ![Real.cos θ * u 0 - Real.sin θ * u 1, Real.sin θ * u 0 + Real.cos θ * u 1]‖ - ‖u‖),
      norm_nonneg u, norm_nonneg ((EuclideanSpace.equiv (Fin 2) ℝ).symm
        ![Real.cos θ * u 0 - Real.sin θ * u 1, Real.sin θ * u 0 + Real.cos θ * u 1])]

/-- **the core construction (orthogonal rotation normal form):**
Every norm-one operator `T : X →L[ℝ] EuclideanSpace ℝ (Fin 2)` factors as
`T = (rot2D θ).toContinuousLinearMap ∘L pairOp f g` with `‖f‖ = 1`, `‖g‖ ≤ 1`, and
`∀ t : ℝ, ‖f + t • g‖ ≤ √(1 + t²)`. -/
theorem exists_normal_form {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (T : X →L[ℝ] EuclideanSpace ℝ (Fin 2)) (hT : ‖T‖ = 1) :
    ∃ (θ : ℝ) (f g : X →L[ℝ] ℝ),
      ‖f‖ = 1 ∧ ‖g‖ ≤ 1 ∧ (∀ t : ℝ, ‖f + t • g‖ ≤ Real.sqrt (1 + t ^ 2)) ∧
      T = (rot2D θ).toLinearIsometry.toContinuousLinearMap.comp (pairOp f g) := by
  let e0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
  let e1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
  let T0 : X →L[ℝ] ℝ := e0.comp T
  let T1 : X →L[ℝ] ℝ := e1.comp T
  let ψ : ℝ → ℝ := fun θ => ‖Real.cos θ • T0 + Real.sin θ • T1‖
  have hψ_cont : Continuous ψ :=
    ((Real.continuous_cos.smul continuous_const).add (Real.continuous_sin.smul continuous_const)).norm
  have hne : (Set.Icc (0 : ℝ) (2 * Real.pi)).Nonempty := ⟨0, le_rfl, by positivity⟩
  obtain ⟨θ, hθ_mem, hθ_max⟩ := isCompact_Icc.exists_isMaxOn hne hψ_cont.continuousOn
  let f : X →L[ℝ] ℝ := Real.cos θ • T0 + Real.sin θ • T1
  let g : X →L[ℝ] ℝ := (-Real.sin θ) • T0 + Real.cos θ • T1
  have hT_eq : T = (rot2D θ).toLinearIsometry.toContinuousLinearMap.comp (pairOp f g) := by
    ext x i
    have hcs := Real.cos_sq_add_sin_sq θ
    fin_cases i
    · change T x 0 = Real.cos θ * (Real.cos θ * T x 0 + Real.sin θ * T x 1) -
        Real.sin θ * ((-Real.sin θ) * T x 0 + Real.cos θ * T x 1)
      symm
      calc Real.cos θ * (Real.cos θ * T x 0 + Real.sin θ * T x 1) -
            Real.sin θ * ((-Real.sin θ) * T x 0 + Real.cos θ * T x 1)
          = (Real.cos θ ^ 2 + Real.sin θ ^ 2) * T x 0 := by ring
        _ = T x 0 := by rw [hcs, one_mul]
    · change T x 1 = Real.sin θ * (Real.cos θ * T x 0 + Real.sin θ * T x 1) +
        Real.cos θ * ((-Real.sin θ) * T x 0 + Real.cos θ * T x 1)
      symm
      calc Real.sin θ * (Real.cos θ * T x 0 + Real.sin θ * T x 1) +
            Real.cos θ * ((-Real.sin θ) * T x 0 + Real.cos θ * T x 1)
          = (Real.cos θ ^ 2 + Real.sin θ ^ 2) * T x 1 := by ring
        _ = T x 1 := by rw [hcs, one_mul]
  have hpair_sq : ∀ x : X, (f x) ^ 2 + (g x) ^ 2 = ‖T x‖ ^ 2 := by
    intro x
    rw [hT_eq]
    simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.norm_map]
    exact (pairOp_norm_sq f g x).symm
  have hlines : ∀ t : ℝ, ‖f + t • g‖ ≤ Real.sqrt (1 + t ^ 2) := by
    intro t
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
    rw [Real.norm_eq_abs]
    have hcs : ((f + t • g) x) ^ 2 ≤ (1 + t ^ 2) * ((f x) ^ 2 + (g x) ^ 2) := by
      simp only [add_apply, smul_apply, smul_eq_mul]
      nlinarith [sq_nonneg (t * f x - g x)]
    have hTx : ‖T x‖ ≤ ‖x‖ := by simpa [hT] using T.le_opNorm x
    have hTx2 : (f x) ^ 2 + (g x) ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [hpair_sq x]; exact pow_le_pow_left₀ (norm_nonneg _) hTx 2
    have hbound : ((f + t • g) x) ^ 2 ≤ (Real.sqrt (1 + t ^ 2) * ‖x‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      exact hcs.trans (mul_le_mul_of_nonneg_left hTx2 (by positivity))
    have hnn : 0 ≤ Real.sqrt (1 + t ^ 2) * ‖x‖ := by positivity
    rw [← sq_abs ((f + t • g) x)] at hbound
    nlinarith [sq_nonneg (|(f + t • g) x| - Real.sqrt (1 + t ^ 2) * ‖x‖), abs_nonneg ((f + t • g) x)]
  have hg1 : ‖g‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    rw [one_mul, Real.norm_eq_abs]
    have hTx : ‖T x‖ ≤ ‖x‖ := by simpa [hT] using T.le_opNorm x
    have hgx2 : (g x) ^ 2 ≤ ‖x‖ ^ 2 := by
      have h1 : (g x) ^ 2 ≤ (f x) ^ 2 + (g x) ^ 2 := by nlinarith [sq_nonneg (f x)]
      rw [hpair_sq x] at h1
      exact h1.trans (pow_le_pow_left₀ (norm_nonneg _) hTx 2)
    rw [← sq_abs (g x)] at hgx2
    nlinarith [sq_nonneg (|g x| - ‖x‖), abs_nonneg (g x), norm_nonneg x]
  have hf1 : ‖f‖ = 1 := by
    apply le_antisymm
    · simpa using hlines 0
    · -- Every unit vector `v = (cos α, sin α)` obeys `‖cos α • T0 + sin α • T1‖ ≤ ψ θ = ‖f‖`, so `‖T‖ ≤ ‖f‖`
      have hT_le_f : ‖T‖ ≤ ‖f‖ := by
        refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f) fun x => ?_
        by_cases hTx0 : ‖T x‖ = 0
        · rw [hTx0]; positivity
        have hTxpos : 0 < ‖T x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hTx0)
        -- Pick angle `α ∈ [0, 2π]` with `(cos α, sin α) = (T0 x / ‖T x‖, T1 x / ‖T x‖)`
        let c : ℝ := T0 x / ‖T x‖
        let s : ℝ := T1 x / ‖T x‖
        have hcs : c ^ 2 + s ^ 2 = 1 := by
          have hsq : (T0 x) ^ 2 + (T1 x) ^ 2 = ‖T x‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, T0, T1, e0, e1]
          dsimp only [c, s]; field_simp [hTxpos.ne']; exact hsq
        have hα_ex : ∃ α ∈ Set.Icc (0 : ℝ) (2 * Real.pi), Real.cos α = c ∧ Real.sin α = s := by
          have hc_le : c ∈ Set.Icc (-1 : ℝ) 1 := by
            have : c ^ 2 ≤ 1 := by nlinarith [sq_nonneg s]
            rw [← sq_abs c] at this
            exact abs_le.mp (by nlinarith [sq_nonneg (|c| - 1), abs_nonneg c])
          by_cases hs0 : 0 ≤ s
          · refine ⟨Real.arccos c, ⟨Real.arccos_nonneg c, (Real.arccos_le_pi c).trans (by linarith [Real.pi_pos])⟩,
              Real.cos_arccos hc_le.1 hc_le.2, ?_⟩
            rw [Real.sin_arccos]
            have : 1 - c ^ 2 = s ^ 2 := by linarith
            rw [this, Real.sqrt_sq hs0]
          · push Not at hs0
            refine ⟨2 * Real.pi - Real.arccos c,
              ⟨by linarith [Real.arccos_le_pi c, Real.pi_pos], by linarith [Real.arccos_nonneg c]⟩, ?_, ?_⟩
            · rw [Real.cos_two_pi_sub, Real.cos_arccos hc_le.1 hc_le.2]
            · rw [Real.sin_two_pi_sub, Real.sin_arccos]
              have : 1 - c ^ 2 = (-s) ^ 2 := by linarith
              rw [this, Real.sqrt_sq (by linarith)]; ring
        obtain ⟨α, hα_mem, hcosα, hsinα⟩ := hα_ex
        have heval : (Real.cos α • T0 + Real.sin α • T1) x = ‖T x‖ := by
          simp only [add_apply, smul_apply, smul_eq_mul, hcosα, hsinα, c, s]
          have hsq : (T0 x) ^ 2 + (T1 x) ^ 2 = ‖T x‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, T0, T1, e0, e1]
          field_simp [hTxpos.ne']; exact hsq
        calc ‖T x‖ = |(Real.cos α • T0 + Real.sin α • T1) x| := by
              rw [heval, abs_of_pos hTxpos]
          _ = ‖(Real.cos α • T0 + Real.sin α • T1) x‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖Real.cos α • T0 + Real.sin α • T1‖ * ‖x‖ := (Real.cos α • T0 + Real.sin α • T1).le_opNorm x
          _ ≤ ‖f‖ * ‖x‖ := mul_le_mul_of_nonneg_right (hθ_max hα_mem) (norm_nonneg x)
      linarith
  exact ⟨θ, f, g, hf1, hg1, hlines, hT_eq⟩

/-! ### Part 2: Contact angle set `K` with positive Lebesgue measure (the core construction) -/

/-- Any `A`-Lipschitz map sending `K ⊆ ℝ` onto `[-η, η]` (`η > 0`) forces `volume K ≠ 0`. -/
theorem lipschitz_volume_ne_zero {K : Set ℝ} {f : ℝ → ℝ} {A : NNReal} {η : ℝ}
    (hη : 0 < η) (hf : LipschitzOnWith A f K) (hsurj : Set.Icc (-η) η ⊆ f '' K) :
    volume K ≠ 0 := by
  intro hK0
  have h1 : volume (Set.Icc (-η) η) ≤ volume (f '' K) := measure_mono hsurj
  have h2 : volume (f '' K) ≤ (A : ENNReal) * volume K := by
    simpa [hausdorffMeasure_real, ENNReal.rpow_one] using
      hf.hausdorffMeasure_image_le (d := 1) zero_le_one
  have h3 : volume (Set.Icc (-η) η) = 0 := by
    rw [hK0, mul_zero] at h2
    exact le_antisymm (h1.trans h2) zero_le
  rw [Real.volume_Icc] at h3
  have hpos : (0 : ℝ) < η - -η := by linarith
  exact (ENNReal.ofReal_pos.mpr hpos).ne' h3

/-- Convexity of the line norm `t ↦ ‖f + t • g‖` on `ℝ`. -/
theorem line_norm_convexOn {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f g : X →L[ℝ] ℝ) : ConvexOn ℝ Set.univ (fun t : ℝ => ‖f + t • g‖) := by
  refine ⟨convex_univ, fun t₁ _ t₂ _ a b ha hb hab => ?_⟩
  have heq : f + (a • t₁ + b • t₂) • g = a • (f + t₁ • g) + b • (f + t₂ • g) := by
    have h1 : a • f + b • f = f := by rw [← add_smul, hab, one_smul]
    simp only [smul_eq_mul, smul_add, smul_smul, add_smul]
    conv_lhs => rw [← h1]
    abel
  change ‖f + (a • t₁ + b • t₂) • g‖ ≤ a • ‖f + t₁ • g‖ + b • ‖f + t₂ • g‖
  rw [heq]
  simp only [smul_eq_mul]
  calc ‖a • (f + t₁ • g) + b • (f + t₂ • g)‖
      ≤ ‖a • (f + t₁ • g)‖ + ‖b • (f + t₂ • g)‖ := norm_add_le _ _
    _ = a * ‖f + t₁ • g‖ + b * ‖f + t₂ • g‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]

/-- **the core construction (positive-measure set of contact angles):**
Given `f, g : X →L[ℝ] ℝ` with `‖f‖ = 1` and `∀ t, ‖f + t • g‖ ≤ √(1 + t²)`, `1 < A`, and
`0 < η ≤ (A - 1) / 8`, there exist a set `K ⊆ [-1/4, 1/4]` and a slope function `m : ℝ → ℝ`
such that:
1. `volume K ≠ 0`,
2. `∀ t ∈ K, |t| ≤ 2 * η / (A - 1)` (hence `|t| ≤ 1 / 4`),
3. `∀ t ∈ K, |m t| ≤ A * (2 * η / (A - 1)) + η`,
4. `∀ t ∈ K, ∀ h : ℝ, |t + h| ≤ 1 → ‖f + (t + h) • g‖ ≤ ‖f + t • g‖ + m t * h + A * h ^ 2 / 2`. -/
theorem exists_contact_set {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f g : X →L[ℝ] ℝ) (hf1 : ‖f‖ = 1) (hlines : ∀ t : ℝ, ‖f + t • g‖ ≤ Real.sqrt (1 + t ^ 2))
    {A η : ℝ} (hA : 1 < A) (hη : 0 < η) (hη_small : 2 * η / (A - 1) ≤ 1 / 4) :
    ∃ (K : Set ℝ) (m : ℝ → ℝ),
      volume K ≠ 0 ∧
      (∀ t ∈ K, |t| ≤ 2 * η / (A - 1)) ∧
      (∀ t ∈ K, |m t| ≤ A * (2 * η / (A - 1)) + η) ∧
      (∀ t ∈ K, ∀ h : ℝ, |t + h| ≤ 1 →
        ‖f + (t + h) • g‖ ≤ ‖f + t • g‖ + m t * h + A * h ^ 2 / 2) := by
  let N : ℝ → ℝ := fun t => ‖f + t • g‖
  let K : Set ℝ :=
    {t ∈ Set.Icc (-1 : ℝ) 1 | ∃ v ∈ Set.Icc (-η) η,
      ∀ s ∈ Set.Icc (-1 : ℝ) 1, N s - A * s ^ 2 / 2 + v * s ≤ N t - A * t ^ 2 / 2 + v * t}
  have hA0 : 0 < A := by linarith
  have hAm1 : 0 < A - 1 := by linarith
  -- Bound `|t| ≤ 2 * η / (A - 1) ≤ 1 / 4` on `K`
  have ht_bound : ∀ t ∈ K, |t| ≤ 2 * η / (A - 1) := by
    rintro t ⟨_, v, hv, hmax⟩
    have h0 := hmax 0 ⟨by norm_num, by norm_num⟩
    simp only [N, zero_smul, add_zero, hf1, zero_pow two_ne_zero, mul_zero, zero_div, sub_zero] at h0
    have hsqrt : Real.sqrt (1 + t ^ 2) ≤ 1 + t ^ 2 / 2 := by
      have hsq : 1 + t ^ 2 ≤ (1 + t ^ 2 / 2) ^ 2 := by nlinarith [sq_nonneg (t ^ 2)]
      exact (Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩)
    have hNt : N t ≤ 1 + t ^ 2 / 2 := (hlines t).trans hsqrt
    have hvt : v * t ≤ η * |t| := by
      have h1 : |v| ≤ η := abs_le.mpr hv
      calc v * t ≤ |v * t| := le_abs_self _
        _ = |v| * |t| := abs_mul _ _
        _ ≤ η * |t| := mul_le_mul_of_nonneg_right h1 (abs_nonneg t)
    have hquad : (A - 1) * t ^ 2 / 2 ≤ η * |t| := by linarith
    by_cases ht0 : t = 0
    · rw [ht0, abs_zero]; positivity
    have htabs : 0 < |t| := abs_pos.mpr ht0
    rw [← sq_abs t] at hquad
    rw [le_div_iff₀ hAm1]
    nlinarith
  -- Key convexity comparison: if `(t₁, v₁)` and `(t₂, v₂)` are contacts with `t₁ ≤ t₂`,
  -- then `A * t₁ - v₁ ≤ A * t₂ - v₂`!
  have hslope_mono : ∀ {t₁ t₂ v₁ v₂ : ℝ},
      t₁ ∈ K → t₂ ∈ K → t₁ ≤ t₂ →
      (∀ s ∈ Set.Icc (-1 : ℝ) 1, N s - A * s ^ 2 / 2 + v₁ * s ≤ N t₁ - A * t₁ ^ 2 / 2 + v₁ * t₁) →
      (∀ s ∈ Set.Icc (-1 : ℝ) 1, N s - A * s ^ 2 / 2 + v₂ * s ≤ N t₂ - A * t₂ ^ 2 / 2 + v₂ * t₂) →
      A * t₁ - v₁ ≤ A * t₂ - v₂ := by
    intro t₁ t₂ v₁ v₂ ht₁ ht₂ hle hmax₁ hmax₂
    have ht₁_abs : |t₁| ≤ 1 / 4 := (ht_bound t₁ ht₁).trans hη_small
    have ht₂_abs : |t₂| ≤ 1 / 4 := (ht_bound t₂ ht₂).trans hη_small
    have hconv : ConvexOn ℝ Set.univ N := line_norm_convexOn f g
    -- For every `0 < δ ≤ 1 / 2`, `N (t₁ - δ)` and `N (t₂ + δ)` give `m₁ - A δ / 2 ≤ m₂ + A δ / 2`
    have hfor : ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 → (A * t₁ - v₁) - A * δ / 2 ≤ (A * t₂ - v₂) + A * δ / 2 := by
      intro δ hδ0 hδhalf
      have h1_mem : t₁ - δ ∈ Set.Icc (-1 : ℝ) 1 := by
        have := abs_le.mp ht₁_abs; constructor <;> linarith
      have h2_mem : t₂ + δ ∈ Set.Icc (-1 : ℝ) 1 := by
        have := abs_le.mp ht₂_abs; constructor <;> linarith
      have hup₁ : N (t₁ - δ) ≤ N t₁ - (A * t₁ - v₁) * δ + A * δ ^ 2 / 2 := by
        have := hmax₁ (t₁ - δ) h1_mem; linarith
      have hup₂ : N (t₂ + δ) ≤ N t₂ + (A * t₂ - v₂) * δ + A * δ ^ 2 / 2 := by
        have := hmax₂ (t₂ + δ) h2_mem; linarith
      -- Convexity of `N` on `t₁ - δ < t₁ ≤ t₂ < t₂ + δ`:
      -- `(N t₁ - N (t₁ - δ)) / δ ≤ (N (t₂ + δ) - N t₂) / δ`
      have hsec : N t₁ - N (t₁ - δ) ≤ N (t₂ + δ) - N t₂ := by
        have hlen : 0 < t₂ - t₁ + 2 * δ := by linarith
        have hc1 : t₁ = ((t₂ - t₁ + δ) / (t₂ - t₁ + 2 * δ)) • (t₁ - δ) +
            (δ / (t₂ - t₁ + 2 * δ)) • (t₂ + δ) := by
          simp only [smul_eq_mul]; field_simp [hlen.ne']; ring
        have hc2 : t₂ = (δ / (t₂ - t₁ + 2 * δ)) • (t₁ - δ) +
            ((t₂ - t₁ + δ) / (t₂ - t₁ + 2 * δ)) • (t₂ + δ) := by
          simp only [smul_eq_mul]; field_simp [hlen.ne']; ring
        have hsum1 : (t₂ - t₁ + δ) / (t₂ - t₁ + 2 * δ) + δ / (t₂ - t₁ + 2 * δ) = 1 := by
          field_simp [hlen.ne']; ring
        have hsum2 : δ / (t₂ - t₁ + 2 * δ) + (t₂ - t₁ + δ) / (t₂ - t₁ + 2 * δ) = 1 := by
          field_simp [hlen.ne']; ring
        have ha1 : 0 ≤ (t₂ - t₁ + δ) / (t₂ - t₁ + 2 * δ) := by positivity
        have hb1 : 0 ≤ δ / (t₂ - t₁ + 2 * δ) := by positivity
        have h1 := hconv.2 (Set.mem_univ (t₁ - δ)) (Set.mem_univ (t₂ + δ)) ha1 hb1 hsum1
        have h2 := hconv.2 (Set.mem_univ (t₁ - δ)) (Set.mem_univ (t₂ + δ)) hb1 ha1 hsum2
        rw [← hc1] at h1
        rw [← hc2] at h2
        simp only [smul_eq_mul] at h1 h2
        have hadd := add_le_add h1 h2
        have hlin : ((t₂ - t₁ + δ) / (t₂ - t₁ + 2 * δ) * N (t₁ - δ) +
              δ / (t₂ - t₁ + 2 * δ) * N (t₂ + δ)) +
            (δ / (t₂ - t₁ + 2 * δ) * N (t₁ - δ) +
              (t₂ - t₁ + δ) / (t₂ - t₁ + 2 * δ) * N (t₂ + δ)) =
            N (t₁ - δ) + N (t₂ + δ) := by
          linear_combination N (t₁ - δ) * hsum1 + N (t₂ + δ) * hsum2
        linarith
      nlinarith
    by_contra hgt
    push Not at hgt
    let δ : ℝ := min (1 / 2) (((A * t₁ - v₁) - (A * t₂ - v₂)) / (2 * A))
    have hδ0 : 0 < δ := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
    have hδhalf : δ ≤ 1 / 2 := min_le_left _ _
    have hδbound : A * δ ≤ ((A * t₁ - v₁) - (A * t₂ - v₂)) / 2 := by
      have h1 : δ ≤ ((A * t₁ - v₁) - (A * t₂ - v₂)) / (2 * A) := min_le_right _ _
      have h2 := mul_le_mul_of_nonneg_left h1 hA0.le
      have hcancel : A * (((A * t₁ - v₁) - (A * t₂ - v₂)) / (2 * A)) =
          ((A * t₁ - v₁) - (A * t₂ - v₂)) / 2 := by field_simp [hA0.ne']
      linarith
    have hcontra := hfor δ hδ0 hδhalf
    linarith
  -- Unique tilt `v_of t` on `K`
  classical
  let v_of : ℝ → ℝ := fun t =>
    if ht : t ∈ K then ht.2.choose else 0
  have hv_spec : ∀ t (ht : t ∈ K), v_of t ∈ Set.Icc (-η) η ∧
      ∀ s ∈ Set.Icc (-1 : ℝ) 1, N s - A * s ^ 2 / 2 + v_of t * s ≤ N t - A * t ^ 2 / 2 + v_of t * t :=
    fun t ht => by simp only [v_of, ht, ↓reduceDIte]; exact ht.2.choose_spec
  have hv_unique : ∀ t ∈ K, ∀ v : ℝ,
      (∀ s ∈ Set.Icc (-1 : ℝ) 1, N s - A * s ^ 2 / 2 + v * s ≤ N t - A * t ^ 2 / 2 + v * t) →
      v = v_of t := by
    intro t ht v hmax
    have h1 := hslope_mono ht ht le_rfl hmax (hv_spec t ht).2
    have h2 := hslope_mono ht ht le_rfl (hv_spec t ht).2 hmax
    linarith
  -- `v_of` is `A`-Lipschitz on `K` and maps `K` onto `[-η, η]`!
  have hv_lip : LipschitzOnWith (Real.toNNReal A) v_of K := by
    refine lipschitzOnWith_iff_dist_le_mul.mpr fun t₁ ht₁ t₂ ht₂ => ?_
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal A hA0.le]
    have hord : ∀ a b : ℝ, a ∈ K → b ∈ K → a ≤ b →
        0 ≤ v_of b - v_of a ∧ v_of b - v_of a ≤ A * (b - a) := by
      intro a b ha hb hab
      have hle_slope := hslope_mono ha hb hab (hv_spec a ha).2 (hv_spec b hb).2
      have hadd1 := (hv_spec a ha).2 b hb.1
      have hadd2 := (hv_spec b hb).2 a ha.1
      constructor
      · rcases eq_or_lt_of_le hab with rfl | hlt
        · simp
        · nlinarith
      · linarith
    rcases le_total t₁ t₂ with hle | hle
    · obtain ⟨h0, h1⟩ := hord t₁ t₂ ht₁ ht₂ hle
      rw [abs_sub_comm (v_of t₁), abs_sub_comm t₁, abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.mpr hle)]
      exact h1
    · obtain ⟨h0, h1⟩ := hord t₂ t₁ ht₂ ht₁ hle
      rw [abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.mpr hle)]
      exact h1
  have hv_surj : Set.Icc (-η) η ⊆ v_of '' K := by
    intro v hv
    let Φ : ℝ → ℝ := fun s => N s - A * s ^ 2 / 2 + v * s
    have hΦ_cont : Continuous Φ :=
      (((continuous_const.add (continuous_id.smul continuous_const)).norm.sub
        ((continuous_const.mul (continuous_id.pow 2)).div_const 2)).add
        (continuous_const.mul continuous_id))
    have hneI : (Set.Icc (-1 : ℝ) 1).Nonempty := ⟨0, by norm_num, by norm_num⟩
    obtain ⟨t, htI, htmax⟩ := isCompact_Icc.exists_isMaxOn hneI hΦ_cont.continuousOn
    have htK : t ∈ K := ⟨htI, v, hv, fun s hs => htmax hs⟩
    exact ⟨t, htK, (hv_unique t htK v fun s hs => htmax hs).symm⟩
  have hvol : volume K ≠ 0 := lipschitz_volume_ne_zero hη hv_lip hv_surj
  -- Define slope `m t = A * t - v_of t` and verify all 4 properties
  let m : ℝ → ℝ := fun t => A * t - v_of t
  refine ⟨K, m, hvol, ht_bound, ?_, ?_⟩
  · intro t ht
    have ht' := ht_bound t ht
    have hv' : |v_of t| ≤ η := abs_le.mpr (hv_spec t ht).1
    dsimp only [m]
    calc |A * t - v_of t| ≤ |A * t| + |v_of t| := abs_sub _ _
      _ = A * |t| + |v_of t| := by rw [abs_mul, abs_of_pos hA0]
      _ ≤ A * (2 * η / (A - 1)) + η := add_le_add (mul_le_mul_of_nonneg_left ht' hA0.le) hv'
  · intro t ht h hth
    have hmem : t + h ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp hth
    have hmax := (hv_spec t ht).2 (t + h) hmem
    dsimp only [N, m] at hmax ⊢
    linarith

/-! ### Part 3: Countable common support `J ⊆ Γ` and rational `ℓ¹`-head cover (the core construction) -/

/-- Support `{γ : Γ | u γ ≠ 0}` of any absolutely summable `u : Γ → ℝ` is countable. -/
theorem countable_support_of_summable_abs {Γ : Type*} {u : Γ → ℝ}
    (hu : Summable (fun γ => |u γ|)) : {γ : Γ | u γ ≠ 0}.Countable := by
  have hsub : {γ : Γ | u γ ≠ 0} ⊆ ⋃ n : ℕ, {γ : Γ | 1 / ((n : ℝ) + 1) ≤ |u γ|} := by
    intro γ hγ
    have hpos : 0 < |u γ| := abs_pos.mpr hγ
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
    exact Set.mem_iUnion.mpr ⟨n, hn.le⟩
  refine (Set.countable_iUnion fun n : ℕ => ?_).mono hsub
  have h0 : Tendsto (fun γ : Γ => |u γ|) cofinite (𝓝 (0 : ℝ)) := hu.tendsto_cofinite_zero
  have hev : ∀ᶠ γ : Γ in cofinite, |u γ| < 1 / ((n : ℝ) + 1) :=
    h0.eventually (Iio_mem_nhds (by positivity))
  have hfin : {γ : Γ | ¬ |u γ| < 1 / ((n : ℝ) + 1)}.Finite := Filter.eventually_cofinite.1 hev
  exact (hfin.subset fun γ hγ => not_lt.mpr hγ).countable

/-- **the core construction (common countable support `J ⊆ Γ` for the line segment `{f + t • g}`):**
There exists a countable subset `J ⊆ Γ` such that EVERY `f + t • g` (`t ∈ [-1, 1]`) has a
norm-preserving `ℓ¹`-lift `u : Γ → ℝ` vanishing outside `J`. -/
theorem exists_countable_common_support {Γ X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (j : X →ₗᵢ[ℝ] lp (fun _ : Γ => ℝ) ⊤)
    (hj : ∀ x : X, Tendsto (fun γ : Γ => j x γ) cofinite (𝓝 (0 : ℝ)))
    (f g : X →L[ℝ] ℝ) :
    ∃ J : Set Γ, J.Countable ∧
      ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∃ u : Γ → ℝ,
        (∀ γ, γ ∉ J → u γ = 0) ∧
        Summable (fun γ => |u γ|) ∧
        (∑' γ : Γ, |u γ| = ‖f + t • g‖) ∧
        (∀ x : X, (f + t • g) x = ∑' γ : Γ, u γ * j x γ) := by
  classical
  have hqlift : ∀ q : ℚ, ∃ u : Γ → ℝ,
      Summable (fun γ => |u γ|) ∧
      (∑' γ : Γ, |u γ| = ‖f + (q : ℝ) • g‖) ∧
      (∀ x : X, (f + (q : ℝ) • g) x = ∑' γ : Γ, u γ * j x γ) :=
    fun q => exists_l1_lift j hj (f + (q : ℝ) • g)
  choose uq huq_sum huq_norm huq_eval using hqlift
  let J : Set Γ := ⋃ q : ℚ, {γ : Γ | uq q γ ≠ 0}
  have hJ_count : J.Countable :=
    Set.countable_iUnion fun q => countable_support_of_summable_abs (huq_sum q)
  refine ⟨J, hJ_count, fun t ht => ?_⟩
  -- Pick rationals `qn n → t` with `|(qn n : ℝ) - t| ≤ 1 / (n + 1)`
  have hqseq : ∀ n : ℕ, ∃ q : ℚ, |(q : ℝ) - t| < 1 / ((n : ℝ) + 1) := by
    intro n
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show t - 1 / ((n : ℝ) + 1) < t + 1 / ((n : ℝ) + 1) by
      linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
    exact ⟨q, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  choose qn hqn using hqseq
  have hqn_tend : Tendsto (fun n : ℕ => (qn n : ℝ)) atTop (𝓝 t) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt hε
    filter_upwards [Filter.Ici_mem_atTop N₀] with n hn
    rw [Real.dist_eq]
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N₀ : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
    exact (hqn n).trans (h1.trans_lt hN₀)
  -- Sequence of bounded functionals `Φn n := l1Dual (uq (qn n))` in `WeakDual ℝ (c0Sub Γ)`
  let Φn : ℕ → c0Sub Γ →L[ℝ] ℝ := fun n => l1Dual (uq (qn n)) (huq_sum (qn n))
  let M : ℝ := ‖f‖ + 2 * ‖g‖
  have hΦn_norm : ∀ n : ℕ, ‖Φn n‖ = ‖f + (qn n : ℝ) • g‖ := by
    intro n
    apply le_antisymm
    · exact (l1Dual_norm_le _ _).trans_eq (huq_norm (qn n))
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (Φn n)) fun x => ?_
      have heq : (f + (qn n : ℝ) • g) x = Φn n (toC0Sub j hj x) := huq_eval (qn n) x
      rw [heq]
      calc ‖Φn n (toC0Sub j hj x)‖ ≤ ‖Φn n‖ * ‖toC0Sub j hj x‖ := (Φn n).le_opNorm _
        _ = ‖Φn n‖ * ‖x‖ := by rw [(toC0Sub j hj).norm_map]
  have hΦn_le : ∀ n : ℕ, ‖Φn n‖ ≤ M := by
    intro n
    rw [hΦn_norm n]
    have hq_abs : |(qn n : ℝ)| ≤ 2 := by
      have ht1 : |t| ≤ 1 := abs_le.mpr ht
      have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      have htri : |(qn n : ℝ)| ≤ |(qn n : ℝ) - t| + |t| := by
        simpa using abs_add_le ((qn n : ℝ) - t) t
      linarith [hqn n]
    calc ‖f + (qn n : ℝ) • g‖ ≤ ‖f‖ + ‖(qn n : ℝ) • g‖ := norm_add_le _ _
      _ = ‖f‖ + |(qn n : ℝ)| * ‖g‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ‖f‖ + 2 * ‖g‖ := by gcongr
  let B : Set (WeakDual ℝ (c0Sub Γ)) :=
    {w : WeakDual ℝ (c0Sub Γ) | ‖WeakDual.toStrongDual w‖ ≤ M}
  have hB_comp : IsCompact B := weakDual_isCompact_norm_le (Y := c0Sub Γ) M
  obtain ⟨w₀, hw₀B, hclust⟩ :=
    hB_comp.exists_clusterPt (f := Filter.map (fun n => StrongDual.toWeakDual (Φn n)) atTop)
      (le_principal_iff.mpr (Filter.eventually_map.mpr (Eventually.of_forall fun n => hΦn_le n)))
  let Φ₀ : c0Sub Γ →L[ℝ] ℝ := WeakDual.toStrongDual w₀
  -- Step A: `Φ₀ (c0Single γ) = 0` for all `γ ∉ J`
  have hΦ₀_offJ : ∀ γ, γ ∉ J → Φ₀ (c0Single γ) = 0 := by
    intro γ hγ
    by_contra hne
    have hpos : 0 < |Φ₀ (c0Single γ)| := abs_pos.mpr hne
    let U : Set (WeakDual ℝ (c0Sub Γ)) := {w | |WeakDual.toStrongDual w (c0Single γ) - Φ₀ (c0Single γ)| < |Φ₀ (c0Single γ)|}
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
        rw [tsum_eq_single γ (fun i hi => by simp [hi])]
        simp
      rw [h1]
      by_contra hne'
      exact hγ (Set.mem_iUnion.mpr ⟨qn n, hne'⟩)
    change |Φn n (c0Single γ) - Φ₀ (c0Single γ)| < |Φ₀ (c0Single γ)| at hU1
    rw [hzero, zero_sub, abs_neg] at hU1
    exact lt_irrefl _ hU1
  -- Step B: `Φ₀ (toC0Sub j hj x) = (f + t • g) x` for all `x : X`
  have hΦ₀_eq : ∀ x : X, Φ₀ (toC0Sub j hj x) = (f + t • g) x := by
    intro x
    by_contra hne
    set gap : ℝ := |Φ₀ (toC0Sub j hj x) - (f + t • g) x|
    have hgap : 0 < gap := abs_pos.mpr (sub_ne_zero.mpr hne)
    let U : Set (WeakDual ℝ (c0Sub Γ)) :=
      {w | |WeakDual.toStrongDual w (toC0Sub j hj x) - Φ₀ (toC0Sub j hj x)| < gap / 2}
    have hU : U ∈ 𝓝 w₀ := by
      have hc : Continuous (fun w : WeakDual ℝ (c0Sub Γ) =>
          |WeakDual.toStrongDual w (toC0Sub j hj x) - Φ₀ (toC0Sub j hj x)|) :=
        ((WeakDual.eval_continuous (toC0Sub j hj x)).sub continuous_const).abs
      exact hc.continuousAt.preimage_mem_nhds
        (Iio_mem_nhds (by simp only [Φ₀, sub_self, abs_zero]; linarith))
    have hev : ∀ᶠ n : ℕ in atTop, |(f + (qn n : ℝ) • g) x - (f + t • g) x| < gap / 2 := by
      have htend_eval : Tendsto (fun n : ℕ => (f + (qn n : ℝ) • g) x) atTop (𝓝 ((f + t • g) x)) := by
        simp only [add_apply, smul_apply, smul_eq_mul]
        exact tendsto_const_nhds.add (hqn_tend.mul tendsto_const_nhds)
      filter_upwards [htend_eval.eventually (Metric.ball_mem_nhds _ (by linarith : 0 < gap / 2))] with n hn
      simpa [Real.dist_eq] using hn
    have hne_f : (𝓝 w₀ ⊓ Filter.map (fun n => StrongDual.toWeakDual (Φn n)) atTop).NeBot := hclust
    have hmem : U ∩ (fun n => StrongDual.toWeakDual (Φn n)) ''
        {n | |(f + (qn n : ℝ) • g) x - (f + t • g) x| < gap / 2} ∈
        𝓝 w₀ ⊓ Filter.map (fun n => StrongDual.toWeakDual (Φn n)) atTop :=
      Filter.inter_mem_inf hU (Filter.mem_map.mpr (hev.mono fun n hn => ⟨n, hn, rfl⟩))
    obtain ⟨_, hU1, n, hn_close, rfl⟩ := hne_f.nonempty_of_mem hmem
    have heval_n : Φn n (toC0Sub j hj x) = (f + (qn n : ℝ) • g) x := (huq_eval (qn n) x).symm
    change |Φn n (toC0Sub j hj x) - Φ₀ (toC0Sub j hj x)| < gap / 2 at hU1
    change |(f + (qn n : ℝ) • g) x - (f + t • g) x| < gap / 2 at hn_close
    rw [heval_n] at hU1
    have htri := abs_sub_le (Φ₀ (toC0Sub j hj x)) ((f + (qn n : ℝ) • g) x) ((f + t • g) x)
    rw [abs_sub_comm (Φ₀ (toC0Sub j hj x)) ((f + (qn n : ℝ) • g) x)] at htri
    change gap ≤ _ at htri
    linarith
  -- Step C: `‖Φ₀‖ = ‖f + t • g‖`
  have hΦ₀_norm : ‖Φ₀‖ = ‖f + t • g‖ := by
    apply le_antisymm
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y => ?_
      by_contra hgt; push Not at hgt
      set gap : ℝ := ‖Φ₀ y‖ - ‖f + t • g‖ * ‖y‖
      have hgap : 0 < gap := sub_pos.mpr hgt
      let U : Set (WeakDual ℝ (c0Sub Γ)) := {w | |WeakDual.toStrongDual w y - Φ₀ y| < gap / 2}
      have hU : U ∈ 𝓝 w₀ := by
        have hc : Continuous (fun w : WeakDual ℝ (c0Sub Γ) =>
            |WeakDual.toStrongDual w y - Φ₀ y|) :=
          ((WeakDual.eval_continuous y).sub continuous_const).abs
        exact hc.continuousAt.preimage_mem_nhds
          (Iio_mem_nhds (by simp only [Φ₀, sub_self, abs_zero]; linarith))
      have hev : ∀ᶠ n : ℕ in atTop, ‖Φn n‖ * ‖y‖ < ‖f + t • g‖ * ‖y‖ + gap / 2 := by
        have htend_n : Tendsto (fun n : ℕ => ‖Φn n‖ * ‖y‖) atTop (𝓝 (‖f + t • g‖ * ‖y‖)) := by
          simp_rw [hΦn_norm]
          exact ((tendsto_const_nhds.add (hqn_tend.smul tendsto_const_nhds)).norm).mul tendsto_const_nhds
        exact htend_n.eventually (Iio_mem_nhds (by linarith))
      have hne_f : (𝓝 w₀ ⊓ Filter.map (fun n => StrongDual.toWeakDual (Φn n)) atTop).NeBot := hclust
      have hmem : U ∩ (fun n => StrongDual.toWeakDual (Φn n)) ''
          {n | ‖Φn n‖ * ‖y‖ < ‖f + t • g‖ * ‖y‖ + gap / 2} ∈
          𝓝 w₀ ⊓ Filter.map (fun n => StrongDual.toWeakDual (Φn n)) atTop :=
        Filter.inter_mem_inf hU (Filter.mem_map.mpr (hev.mono fun n hn => ⟨n, hn, rfl⟩))
      obtain ⟨_, hU1, n, hn_bd, rfl⟩ := hne_f.nonempty_of_mem hmem
      have h1 : ‖Φn n y‖ ≤ ‖Φn n‖ * ‖y‖ := (Φn n).le_opNorm y
      have h2 : ‖Φ₀ y‖ - ‖Φn n y‖ ≤ |Φn n y - Φ₀ y| := by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm]
        exact abs_sub_abs_le_abs_sub _ _
      change |Φn n y - Φ₀ y| < gap / 2 at hU1
      change ‖Φn n‖ * ‖y‖ < ‖f + t • g‖ * ‖y‖ + gap / 2 at hn_bd
      linarith
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg Φ₀) fun x => ?_
      rw [← hΦ₀_eq x]
      calc ‖Φ₀ (toC0Sub j hj x)‖ ≤ ‖Φ₀‖ * ‖toC0Sub j hj x‖ := Φ₀.le_opNorm _
        _ = ‖Φ₀‖ * ‖x‖ := by rw [(toC0Sub j hj).norm_map]
  obtain ⟨hsum0, htsum0, heval0⟩ := c0Sub_dual_l1 Φ₀
  refine ⟨fun γ => Φ₀ (c0Single γ), hΦ₀_offJ, hsum0, htsum0.trans hΦ₀_norm, fun x => ?_⟩
  rw [← hΦ₀_eq x]
  exact heval0 (toC0Sub j hj x)

/-- Round a real number `r` toward zero to a rational `q` within `δ > 0`, preserving sign so
`|r| = |q| + |r - q|` and `|r - q| ≤ δ`. -/
theorem exists_rat_toward_zero (r : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ q : ℚ, |r| = |(q : ℝ)| + |r - (q : ℝ)| ∧ |r - (q : ℝ)| ≤ δ := by
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  have hNp : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  by_cases hr0 : 0 ≤ r
  · let k : ℕ := Nat.floor (r * ((N : ℝ) + 1))
    let q : ℚ := (k : ℚ) / ((N + 1 : ℕ) : ℚ)
    have hq_eq : (q : ℝ) = (k : ℝ) / ((N : ℝ) + 1) := by dsimp only [q]; push_cast; ring
    have hq0 : 0 ≤ (q : ℝ) := by rw [hq_eq]; positivity
    have hq_le : (q : ℝ) ≤ r := by
      rw [hq_eq, div_le_iff₀ hNp]
      exact Nat.floor_le (mul_nonneg hr0 hNp.le)
    have hr_lt : r - (q : ℝ) ≤ δ := by
      have h1 : r * ((N : ℝ) + 1) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2 : r - (k : ℝ) / ((N : ℝ) + 1) < 1 / ((N : ℝ) + 1) := by
        have h3 : (r * ((N : ℝ) + 1) - (k : ℝ)) / ((N : ℝ) + 1) < 1 / ((N : ℝ) + 1) :=
          div_lt_div_of_pos_right (by linarith) hNp
        have h4 : (r * ((N : ℝ) + 1) - (k : ℝ)) / ((N : ℝ) + 1) = r - (k : ℝ) / ((N : ℝ) + 1) := by
          field_simp [hNp.ne']
        linarith
      rw [hq_eq]; linarith
    refine ⟨q, ?_, ?_⟩
    · rw [abs_of_nonneg hr0, abs_of_nonneg hq0, abs_of_nonneg (sub_nonneg.mpr hq_le)]; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr hq_le)]; exact hr_lt
  · push Not at hr0
    let k : ℕ := Nat.floor ((-r) * ((N : ℝ) + 1))
    let q : ℚ := -((k : ℚ) / ((N + 1 : ℕ) : ℚ))
    have hq_eq : (q : ℝ) = -((k : ℝ) / ((N : ℝ) + 1)) := by dsimp only [q]; push_cast; ring
    have hq0 : (q : ℝ) ≤ 0 := by rw [hq_eq]; linarith [show (0 : ℝ) ≤ (k : ℝ) / ((N : ℝ) + 1) by positivity]
    have hr_le_q : r ≤ (q : ℝ) := by
      rw [hq_eq]
      have h1 : (k : ℝ) / ((N : ℝ) + 1) ≤ -r := (div_le_iff₀ hNp).mpr (Nat.floor_le (by nlinarith))
      linarith
    have hdiff : (q : ℝ) - r ≤ δ := by
      have h1 : (-r) * ((N : ℝ) + 1) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2 : (-r) - (k : ℝ) / ((N : ℝ) + 1) < 1 / ((N : ℝ) + 1) := by
        have h3 : ((-r) * ((N : ℝ) + 1) - (k : ℝ)) / ((N : ℝ) + 1) < 1 / ((N : ℝ) + 1) :=
          div_lt_div_of_pos_right (by linarith) hNp
        have h4 : ((-r) * ((N : ℝ) + 1) - (k : ℝ)) / ((N : ℝ) + 1) = (-r) - (k : ℝ) / ((N : ℝ) + 1) := by
          field_simp [hNp.ne']
        linarith
      rw [hq_eq]; linarith
    refine ⟨q, ?_, ?_⟩
    · rw [abs_of_neg hr0, abs_of_nonpos hq0, abs_of_nonpos (sub_nonpos.mpr hr_le_q)]; ring
    · rw [abs_of_nonpos (sub_nonpos.mpr hr_le_q)]; linarith

/-- **the core construction (Two-scale caps on a perturbed line):**
Given `j, hj` embedding `X` into `c₀(Γ)`, `f, g : X →L[ℝ] ℝ` with `‖f‖ = 1` and
`∀ t, ‖f + t • g‖ ≤ √(1 + t²)`, `1 < A`, and any accuracy `τ > 0`, there exist `R : X →L[ℝ] ℝ`
and `m : ℝ` such that:
1. `‖R - f‖ < τ`,
2. `|‖R‖ - 1| < τ`,
3. `|m| < τ`,
4. `∀ h : ℝ, |h| ≤ 1 / 2 → ‖R + h • g‖ ≤ ‖R‖ + m * h + A * h ^ 2 / 2`,
5. `∀ᶠ h : ℝ in 𝓝[≠] 0, ‖R + h • g‖ ≤ ‖R‖ + m * h + (A / 4) * h ^ 2 / 2`. -/
theorem exists_two_scale_line {Γ X : Type*} [DecidableEq Γ]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (j : X →ₗᵢ[ℝ] lp (fun _ : Γ => ℝ) ⊤)
    (hj : ∀ x : X, Tendsto (fun γ : Γ => j x γ) cofinite (𝓝 (0 : ℝ)))
    (f g : X →L[ℝ] ℝ) (hf1 : ‖f‖ = 1) (hlines : ∀ t : ℝ, ‖f + t • g‖ ≤ Real.sqrt (1 + t ^ 2))
    {A τ : ℝ} (hA : 1 < A) (hτ : 0 < τ) :
    ∃ (R : X →L[ℝ] ℝ) (m : ℝ),
      ‖R - f‖ < τ ∧
      |‖R‖ - 1| < τ ∧
      |m| < τ ∧
      (∀ h : ℝ, |h| ≤ 1 / 2 → ‖R + h • g‖ ≤ ‖R‖ + m * h + A * h ^ 2 / 2) ∧
      (∀ᶠ h : ℝ in 𝓝[≠] 0, ‖R + h • g‖ ≤ ‖R‖ + m * h + (A / 4) * h ^ 2 / 2) := by
  have hA0 : 0 < A := by linarith
  have hAm1 : 0 < A - 1 := by linarith
  -- Choose `η > 0` and `ε > 0` small enough that all three closeness bounds `< τ` hold!
  let Cη : ℝ := (2 / (A - 1)) * (‖g‖ + A + 1) + 1
  have hCη : 0 < Cη := by positivity
  let η : ℝ := min ((A - 1) / 8) (τ / (4 * Cη))
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hη_small : 2 * η / (A - 1) ≤ 1 / 4 := by
    have h1 : η ≤ (A - 1) / 8 := min_le_left _ _
    rw [div_le_iff₀ hAm1]; linarith
  let ε : ℝ := τ / 16
  have hε : 0 < ε := by positivity
  -- Step 1: Contact angle set `K` of positive measure (the core construction)
  obtain ⟨K, m_of, hK_vol, hK_t, hK_m, hK_cap⟩ :=
    exists_contact_set f g hf1 hlines hA hη hη_small
  -- Step 2: Common countable support `J ⊆ Γ` (the core construction)
  obtain ⟨J, hJ_count, hJ_lift⟩ := exists_countable_common_support j hj f g
  have : Countable J := hJ_count.to_subtype
  -- Step 3: Countable family `P : (J →₀ ℚ) → (X →L[ℝ] ℝ)` covering `K` via `CommonHead.restrict_parts`
  let P : (J →₀ ℚ) → (X →L[ℝ] ℝ) := fun a =>
    ∑ γ ∈ a.support, ((a γ : ℚ) : ℝ) • coordDual j γ.1
  let L_res : (c0Sub Γ →L[ℝ] ℝ) →ₗ[ℝ] (X →L[ℝ] ℝ) :=
    { toFun := fun Φ => Φ.comp (toC0Sub j hj).toContinuousLinearMap
      map_add' := fun Φ₁ Φ₂ => by ext x; simp
      map_smul' := fun r Φ => by ext x; simp }
  have hL_contr : ∀ Φ : c0Sub Γ →L[ℝ] ℝ, ‖L_res Φ‖ ≤ ‖Φ‖ := by
    intro Φ
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg Φ) fun x => ?_
    change ‖Φ (toC0Sub j hj x)‖ ≤ ‖Φ‖ * ‖x‖
    calc ‖Φ (toC0Sub j hj x)‖ ≤ ‖Φ‖ * ‖toC0Sub j hj x‖ := Φ.le_opNorm _
      _ = ‖Φ‖ * ‖x‖ := by rw [(toC0Sub j hj).norm_map]
  have hcover : ∀ t ∈ K, ∃ a : J →₀ ℚ,
      ‖f + t • g‖ = ‖P a‖ + ‖f + t • g - P a‖ ∧ ‖f + t • g - P a‖ ≤ ε := by
    intro t ht
    have ht1 : t ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp ((hK_t t ht).trans (hη_small.trans (by norm_num)))
    obtain ⟨u, hu_offJ, hu_sum, hu_norm, hu_eval⟩ := hJ_lift t ht1
    -- Truncate `u` to a finite set `F : Finset Γ` with tail `< ε / 2`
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
    -- Round each `u γ` (`γ ∈ F`) toward zero to a rational within `ε / (2 * (F.card + 1))`
    let δr : ℝ := ε / (2 * ((F.card : ℝ) + 1))
    have hF1_pos : (0 : ℝ) < (F.card : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) F.card]
    have hδr : 0 < δr := div_pos hε (mul_pos (by norm_num) hF1_pos)
    have hround : ∀ γ : Γ, ∃ q : ℚ, |u γ| = |(q : ℝ)| + |u γ - (q : ℝ)| ∧ |u γ - (q : ℝ)| ≤ δr :=
      fun γ => exists_rat_toward_zero (u γ) hδr
    choose q_of hq_add hq_err using hround
    -- Keep only `γ ∈ F` with `u γ ≠ 0` (which automatically lie in `J`!)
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
    have hdiff_sum : Summable (fun γ => |u γ - a_ext γ|) := by
      refine (hu_sum.add ha_sum).of_nonneg_of_le (fun _ => abs_nonneg _) fun γ => ?_
      exact abs_sub (u γ) (a_ext γ)
    let Φu : c0Sub Γ →L[ℝ] ℝ := l1Dual u hu_sum
    let Φa : c0Sub Γ →L[ℝ] ℝ := l1Dual a_ext ha_sum
    have hL_Φu : L_res Φu = f + t • g := by
      ext x; exact (hu_eval x).symm
    have hL_Φa : L_res Φa = P a := by
      ext x
      change ∑' γ : Γ, a_ext γ * j x γ = (∑ γ ∈ a.support, ((a γ : ℚ) : ℝ) • coordDual j γ.1) x
      rw [tsum_eq_sum (s := F_nz) (fun γ hγ => by simp [ha_val, hγ])]
      simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
      -- Match the two finite sums over `F_nz` and `a.support`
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
      rw [← hts]
      congr 1; ext γ
      have h1 : Φu (c0Single γ) = u γ := by
        change ∑' i : Γ, u i * (if i = γ then (1 : ℝ) else 0) = u γ
        rw [tsum_eq_single γ (fun i hi => by simp [hi])]; simp
      rw [h1]
    have hΦa_norm : ‖Φa‖ = ∑' γ : Γ, |a_ext γ| := by
      obtain ⟨_, hts, _⟩ := c0Sub_dual_l1 Φa
      rw [← hts]
      congr 1; ext γ
      have h1 : Φa (c0Single γ) = a_ext γ := by
        change ∑' i : Γ, a_ext i * (if i = γ then (1 : ℝ) else 0) = a_ext γ
        rw [tsum_eq_single γ (fun i hi => by simp [hi])]; simp
      rw [h1]
    have hΦd_norm : ‖Φu - Φa‖ = ∑' γ : Γ, |u γ - a_ext γ| := by
      obtain ⟨_, hts, _⟩ := c0Sub_dual_l1 (Φu - Φa)
      rw [← hts]
      congr 1; ext γ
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
    have hL_eq_norm : ‖L_res Φu‖ = ‖Φu‖ := by
      rw [hL_Φu, hΦu_norm, hu_norm]
    have hdiff_le : ‖Φu - Φa‖ ≤ ε := by
      rw [hΦd_norm]
      have h1 : Summable (fun γ : Γ => if γ ∈ F then |u γ - a_ext γ| else 0) :=
        summable_of_ne_finset_zero (s := F) fun γ hγ => by simp [hγ]
      have h2 : Summable (fun γ : Γ => if γ ∈ F then (0 : ℝ) else |u γ|) :=
        hu_sum.of_nonneg_of_le (fun _ => by split_ifs <;> positivity) (fun _ => by split_ifs <;> simp)
      have hsplit : ∑' γ : Γ, |u γ - a_ext γ| =
          (∑' γ : Γ, if γ ∈ F then |u γ - a_ext γ| else 0) +
          (∑' γ : Γ, if γ ∈ F then (0 : ℝ) else |u γ|) := by
        rw [← h1.tsum_add h2]
        congr 1; ext γ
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
          _ = ε / 2 := by
              dsimp only [δr]
              rw [← div_div, mul_div_cancel₀ _ hF1_pos.ne']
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
  -- Step 4: Invoke `CommonHead.two_caps`!
  obtain ⟨t, htK, R, hR_close, hR_outer, hR_inner⟩ :=
    two_caps K hK_vol (fun t ht => (hK_t t ht).trans hη_small) f g P m_of ε A hA0 hcover hK_cap
  -- Verify closeness bounds `< τ`
  have hη_bound : η ≤ τ / (4 * Cη) := min_le_right _ _
  have ht_le : |t| ≤ 2 * η / (A - 1) := hK_t t htK
  have hm_le : |m_of t| ≤ A * (2 * η / (A - 1)) + η := hK_m t htK
  have hRf : ‖R - f‖ < τ := by
    have htri : ‖R - f‖ ≤ ‖R - (f + t • g)‖ + ‖t • g‖ := by
      have : R - f = (R - (f + t • g)) + t • g := by abel
      conv_lhs => rw [this]
      exact norm_add_le _ _
    have htg : ‖t • g‖ = |t| * ‖g‖ := by rw [norm_smul, Real.norm_eq_abs]
    have htg_le : |t| * ‖g‖ ≤ (2 * η / (A - 1)) * ‖g‖ :=
      mul_le_mul_of_nonneg_right ht_le (norm_nonneg g)
    have h1 : (2 * η / (A - 1)) * ‖g‖ ≤ Cη * η := by
      have : (2 * η / (A - 1)) * ‖g‖ = ((2 / (A - 1)) * ‖g‖) * η := by ring
      rw [this]
      refine mul_le_mul_of_nonneg_right ?_ hη.le
      dsimp only [Cη]
      have : 0 ≤ (2 / (A - 1)) * (A + 1) := by positivity
      linarith
    have h2 : Cη * η ≤ τ / 4 := by
      calc Cη * η ≤ Cη * (τ / (4 * Cη)) := mul_le_mul_of_nonneg_left hη_bound hCη.le
        _ = τ / 4 := by field_simp [hCη.ne']
    have h3 : 7 * ε < τ / 2 := by dsimp only [ε]; linarith
    linarith
  have hR_norm : |‖R‖ - 1| < τ := by
    rw [← hf1]
    exact (abs_norm_sub_norm_le R f).trans_lt hRf
  have hm_lt : |m_of t| < τ := by
    have h1 : A * (2 * η / (A - 1)) + η ≤ Cη * η := by
      have : A * (2 * η / (A - 1)) + η = ((2 / (A - 1)) * A + 1) * η := by ring
      rw [this]
      refine mul_le_mul_of_nonneg_right ?_ hη.le
      dsimp only [Cη]
      have : 0 ≤ (2 / (A - 1)) * (‖g‖ + 1) := by positivity
      linarith
    have h2 : Cη * η ≤ τ / 4 := by
      calc Cη * η ≤ Cη * (τ / (4 * Cη)) := mul_le_mul_of_nonneg_left hη_bound hCη.le
        _ = τ / 4 := by field_simp [hCη.ne']
    linarith
  exact ⟨R, m_of t, hRf, hR_norm, hm_lt, hR_outer, hR_inner⟩

end FiniteRankC0Subspaces.ContactMeasure
