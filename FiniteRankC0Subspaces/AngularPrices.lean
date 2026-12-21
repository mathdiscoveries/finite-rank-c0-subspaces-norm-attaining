/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Module

/-! Estimates for a line of functionals corrected on a uniform mesh. -/
@[expose] public section

namespace FiniteRankC0Subspaces.AngularPrices

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

omit [NormedSpace ℝ X] in
theorem small_price (H : ℝ) (p v : X) (F δ e : ℝ) (hd : 0 ≤ δ)
    (split : H + ‖p‖ - e ≤ F)
    (test : F + δ * ‖p-v‖ ≤ H + δ * ‖v‖) :
    (1-δ) * ‖p‖ ≤ e := by
  have tr : ‖v‖ ≤ ‖p-v‖ + ‖p‖ := by
    rw [norm_sub_rev]
    exact norm_le_norm_sub_add v p
  linarith [mul_le_mul_of_nonneg_left tr hd]

/-- Compare the minimizer with its neighbor average. -/
theorem mesh_bound (l p r : X) (L F R δ : ℝ)
    (test : F + δ * ‖p - (2:ℝ)⁻¹ • (l+r)‖ ≤ (L+R)/2) :
    δ * ‖(r-p)-(p-l)‖ ≤ (R-F)-(F-L) := by
  have h : (r-p)-(p-l) = (-2:ℝ) • (p - (2:ℝ)⁻¹ • (l+r)) := by module
  rw [h, norm_smul, norm_neg, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  linarith

theorem mesh_order (l p r : X) (L F R δ : ℝ) (hd : 0 ≤ δ)
    (h : δ * ‖(r-p)-(p-l)‖ ≤ (R-F)-(F-L))
    (a : X →L[ℝ] ℝ) (ha : ‖a‖ ≤ 1) :
    F + δ*a p - (L + δ*a l) ≤ R + δ*a r - (F + δ*a p) := by
  have aux : -a ((r-p)-(p-l)) ≤ ‖(r-p)-(p-l)‖ := by
    refine (neg_le_abs _).trans ?_
    rw [← Real.norm_eq_abs]
    exact (a.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) ha)
  have hv := mul_le_mul_of_nonneg_left aux hd
  simp only [map_sub] at hv
  linarith

theorem contact_interior (F F₀ t A e : ℝ)
    (h : F - A*t^2/2 ≥ F₀) (h₀ : 1-e ≤ F₀) (hf : F ≤ 1+t^2/2+e) :
    (A-1)*t^2 ≤ 4*e := by linarith

/-- Opposite secants of the price field at an upper contact. -/
theorem secants (u v : X) (a b A M m F G δ : ℝ) (ha : 0 < a) (hb : 0 < b)
    (h : δ * ‖b • (a • u) + a • ((-b) • v)‖ ≤ b*(F-M)+a*(G-M))
    (hr : F ≤ M + m*a + A*a^2/2) (hl : G ≤ M - m*b + A*b^2/2) :
    δ * ‖u-v‖ ≤ A*(a+b)/2 := by
  have eq : b • (a • u) + a • ((-b) • v) = (a*b) • (u-v) := by module
  rw [eq, norm_smul, Real.norm_of_nonneg (mul_pos ha hb).le] at h
  apply le_of_mul_le_mul_left _ (mul_pos ha hb)
  linarith only [h, mul_le_mul_of_nonneg_left hr hb.le,
    mul_le_mul_of_nonneg_left hl ha.le]

theorem slope_small (p q v : X) (a B e : ℝ) (ha : 0 < a)
    (hp : ‖p‖ ≤ e) (hq : ‖q‖ ≤ e)
    (ht : ‖q-p-a • v‖ ≤ B*a^2/2) :
    a * ‖v‖ ≤ 2*e+B*a^2/2 := by
  have h := norm_le_norm_sub_add (a • v) (q-p)
  rw [norm_smul, Real.norm_of_nonneg ha.le, norm_sub_rev (a • v)] at h
  linarith [norm_sub_le q p]

/-- Turn a tangent error into the common quadratic bound on all input vectors. -/
theorem tangent (R Q E : X →L[ℝ] ℝ) (M m h A δ : ℝ) (hd : 0 < δ)
    (cost : δ * ‖E‖ ≤ A*h^2/2)
    (bound : ‖R + h • Q + E‖ ≤ M + m*h + A*h^2/2) :
    ‖R + h • Q‖ ≤ M + m*h + (1+1/δ)*A*h^2/2 := by
  have h₁ : ‖E‖ ≤ (A*h^2/2)/δ := (le_div_iff₀ hd).mpr (by linarith)
  have h₂ : ‖R + h • Q‖ ≤ ‖R + h • Q + E‖ + ‖E‖ := by
    simpa using norm_sub_le (R + h • Q + E) E
  linarith only [h₁, h₂, bound, show (1+1/δ)*A*h^2/2 =
    A*h^2/2 + (A*h^2/2)/δ by ring]

theorem normer_slope (q m B : ℝ)
    (test : ∀ a : ℝ, 0 < a → a ≤ 1 → |q-m| ≤ B*a) : q = m := by
  by_contra h
  have hh : 0 < |q-m| := abs_pos.mpr (sub_ne_zero.mpr h)
  have hb : 0 < B := by linarith [test 1 (by norm_num) le_rfl]
  let a := |q-m| / (2*B)
  have hpos : 0 < a := by unfold a; positivity
  have ha : a ≤ 1 := (div_le_iff₀ (by positivity : 0 < 2*B)).mpr
    (by linarith [test 1 (by norm_num) le_rfl])
  have he : B*a = |q-m|/2 := by unfold a; field_simp
  linarith [test a hpos ha]

/-- Center the second row at the attaining point and change the slope parameter. -/
theorem center (R Q : X →L[ℝ] ℝ) (M m B b t D h c : ℝ)
    (hd : 0 < D) (hd' : D = 1-t*b*m) (hh : D*h = t*b*M)
    (hM : 0 < M) (hc : B*b^2*M ≤ c*D)
    (cap : ‖R+h • Q‖ ≤ M + m*h + B*h^2/2) :
    ‖M⁻¹ • R + t • (b • (Q - (m/M) • R))‖ ≤ 1 + c*t^2/2 := by
  have he : M⁻¹ • R + t • (b • (Q - (m/M) • R)) = (D/M) • (R+h • Q) := by
    rw [smul_add, smul_sub, smul_sub, smul_smul, smul_smul, smul_smul, smul_smul]
    have heq : D/M*h = t*b := by field_simp; linarith
    rw [heq]
    have hed : D/M = M⁻¹ - t*(b*(m/M)) := by rw [hd']; field_simp
    rw [hed, sub_smul, mul_assoc t b (m/M)]
    abel
  rw [he, norm_smul, Real.norm_of_nonneg (div_pos hd hM).le]
  refine (mul_le_mul_of_nonneg_left cap (div_pos hd hM).le).trans ?_
  apply le_of_mul_le_mul_left _ (mul_pos hd hM)
  have heq : D*M*(D/M*(M+m*h+B*h^2/2)) = D*M + B*(t*b*M)^2/2 := by
    rw [← hh]
    have hi : D*M + m*(D*h) = M := by rw [hh]; linarith [congrArg (· * M) hd']
    field_simp
    linarith only [hi]
  rw [heq]
  linarith only [mul_le_mul_of_nonneg_right hc (show 0 ≤ M*t^2 by positivity)]

theorem disk (c t : ℝ) (h : c+c^2*t^2/4 ≤ 1) :
    (1+c*t^2/2)^2 ≤ 1+t^2 := by
  linarith [mul_le_mul_of_nonneg_right h (sq_nonneg t)]

theorem exterior (b r t : ℝ) (hb : b^2 ≤ 1) (hr : r^2 ≤ t^2) :
    (1+b^2*t^2)*(1+r^2) ≤ (1+b^2*r^2)*(1+t^2) := by
  linarith [mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr hb)]

/-- On the input ball the operator bound controls both signs at once. -/
theorem signed_gap (R Q : X →L[ℝ] ℝ) (M m B a : ℝ)
    (x : X) (hx : ‖x‖ ≤ 1)
    (hpos : ‖R + a • Q‖ ≤ M + m*a + B*a^2/2)
    (hneg : ‖R + (-a) • Q‖ ≤ M - m*a + B*a^2/2) :
    a * |Q x - m| ≤ (M-R x)+B*a^2/2 := by
  have eval (T : X →L[ℝ] ℝ) : T x ≤ ‖T‖ := by
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    exact (T.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) hx)
  have hr := (eval _).trans hpos
  have hl := (eval _).trans hneg
  simp only [add_apply, smul_apply,
    smul_eq_mul] at hr hl
  rcases le_total 0 (Q x - m) with he | he
  · rw [abs_of_nonneg he]; linarith
  · rw [abs_of_nonpos he]; linarith

theorem gap_square (a q d B : ℝ) (ha : 0 < a)
    (hs : B*a^2 = 2*d) (h : a * |q| ≤ d+B*a^2/2) :
    q^2 ≤ 2*B*d := by
  have hs' := pow_le_pow_left₀ (mul_nonneg ha.le (abs_nonneg q))
    (show a*|q| ≤ B*a^2 by linarith) 2
  rw [mul_pow, sq_abs] at hs'
  apply le_of_mul_le_mul_left _ (pow_pos ha 2)
  linarith only [hs', congrArg (fun z => B*a^2*z) hs]

end FiniteRankC0Subspaces.AngularPrices
