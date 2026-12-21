/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-! Norm and scale inequalities for local Gaussian price estimates. -/
@[expose] public section
namespace FiniteRankC0Subspaces.LocalGaussian

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

noncomputable def radial (x p : V) (a : ℝ) : V := p + a • (x-p)

theorem radial_norm (x p : V) (a : ℝ) (ha : 1 ≤ a)
    (he : ‖x‖ = ‖p‖ + ‖x-p‖) :
    ‖radial x p a‖ = ‖p‖ + a*‖x-p‖ := by
  have hu := norm_add_le p (a • (x-p))
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ a)] at hu
  have hl := norm_add_le (radial x p a) ((a-1) • p)
  rw [show radial x p a + (a-1) • p = a • x by unfold radial; module,
    norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (by linarith : 0 ≤ a), abs_of_nonneg (sub_nonneg.mpr ha)] at hl
  exact le_antisymm hu (by linarith [congrArg (fun z : ℝ => a*z) he])

theorem preserve (x p v : V) (a : ℝ) (ha : 1 ≤ a)
    (he : ‖x‖ = ‖p‖ + ‖x-p‖) :
    ‖radial x p a+v‖-‖radial x p a‖ ≤ ‖x+v‖-‖x‖ := by
  have h := norm_add_le (x+v) ((a-1) • (x-p))
  rw [show x+v+(a-1) • (x-p) = radial x p a+v by unfold radial; module,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ha)] at h
  rw [radial_norm x p a ha he]
  linarith

theorem sample (x p v : V) (a : ℝ) (ha : 1 ≤ a)
    (he : ‖x‖ = ‖p‖ + ‖x-p‖) (hv : ‖x+v‖ = ‖p‖ + ‖x+v-p‖) :
    ‖radial x p a+a • v‖-‖radial x p a‖ ≤ a*(‖x+v‖-‖x‖) := by
  rw [show radial x p a+a • v = radial (x+v) p a by unfold radial; module,
    radial_norm _ _ _ ha hv, radial_norm _ _ _ ha he, he, hv]
  exact le_of_eq (by ring)

theorem growth (L p W : ℝ) (h : p-L ≤ W) (hu : W ≤ L+p/2) :
    p ≤ 4*L ∧ W ≤ 3*L := by constructor <;> linarith

theorem small_price (e L p W : ℝ) (h : L+p-e ≤ W) (hu : W ≤ L+p/2) :
    p ≤ 2*e ∧ W ≤ L+e := by constructor <;> linarith

theorem pin (L G G₀ m l e r : ℝ) (h₁ : L-e ≤ G₀)
    (h₂ : G ≤ L+m+l*r^2/4+e) (hm : G₀ ≤ G-m-l*r^2/2) :
    l*r^2 ≤ 8*e := by linarith

theorem moment (K d l s : ℝ) (hs : 0 ≤ s) (hk : K*d*(d+2)*s ≤ l*d/2) :
    l*d*s/2 + K*d*(d+2)*s^2 ≤ l*d*s := by
  linarith only [mul_le_mul_of_nonneg_right hk hs]

theorem telescoping (w a b : ℝ) (ha : w ≤ 2*a) (hb : a ≤ 3*b) :
    w ≤ 6*b := by linarith

theorem dyadic (x y : ℝ) (hy : 0 ≤ y) (he : y^2 = 2*x^2) :
    4*x ≤ 3*y := by
  have h : 4*x ≤ 3*y := by
    by_contra! hc
    nlinarith [mul_pos (sub_pos.mpr hc) (show 0 < 4*x+3*y by linarith)]
  exact h

theorem sum_step (x y b : ℝ) (hb : 0 ≤ b) (hs : 4*x ≤ 3*y) :
    18*b*x + 6*b*x ≤ 18*b*y := by
  linarith only [mul_le_mul_of_nonneg_left hs hb]

theorem signed_error (cost mean drift w : ℝ)
    (h : cost ≤ 2*w+2*(mean+drift)) (hm : mean ≤ 4*w)
    (hd : drift ≤ 18*w) : cost ≤ 46*w := by linarith

theorem select_scale (z gap w h c s : ℝ) (hc : 0 < c)
    (hz : 0 ≤ z) (hw : 0 ≤ w) (hl : c*h ≤ s) (hu : s^2 ≤ 2*c^2*h^2)
    (hb : s/c*z ≤ gap+46*w*s^2) : h*z ≤ gap+92*w*c^2*h^2 := by
  have hle := (le_div_iff₀ hc).mpr (by rw [mul_comm]; exact hl : h*c ≤ s)
  linarith only [hb, mul_le_mul_of_nonneg_right hle hz, mul_le_mul_of_nonneg_left hu hw]

theorem budget (A d C l : ℝ) (ha : 0 < A) (he : 512*d*C^2*l = A) :
    92*d*l*C^2 < A/2 := by linarith

theorem centered (v b k M B h D norm : ℝ) (hd : 0 < D) (hm : 0 < M)
    (he : D = 1-b*v*k) (hh : h = b*v*M/D)
    (hn : norm ≤ M+k*h+B*h^2/2) :
    D/M*norm ≤ 1+B*b^2*M/D*v^2/2 := by
  refine (mul_le_mul_of_nonneg_left hn (div_nonneg hd.le hm.le)).trans ?_
  rw [hh]
  apply le_of_eq
  field_simp
  rw [he]
  ring

end FiniteRankC0Subspaces.LocalGaussian
