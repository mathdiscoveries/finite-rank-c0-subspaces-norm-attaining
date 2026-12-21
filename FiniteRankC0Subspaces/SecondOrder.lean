/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Second-order expansion of a seminorm at a point touched from above by a quadratic

Let `E` be a finite-dimensional real inner product space and `N u = ‖Λ u‖` for a continuous
linear map `Λ : E → F`. The metric projection `p` onto the dual ball
`dualBall Λ = {ν | ∀ w, ⟪ν, w⟫ ≤ ‖Λ w‖}` is `1`-Lipschitz and encodes the subgradients of `N`:
`ν` is a subgradient at `z` exactly when `p (z + ν) = ν`. If `p` is differentiable at `z + ν` and
`N` has a quadratic upper bound at `z`, then `N` has a second-order expansion at `z`.

This replaces the use of Alexandrov's theorem in the core construction §3: differentiability of `p` almost
everywhere is Rademacher's theorem.

-/

@[expose] public section

open Set
open scoped RealInnerProductSpace

namespace FiniteRankC0Subspaces.SecondOrder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Metric projection onto a nonempty closed convex set, with its variational characterization. -/
theorem exists_proj [CompleteSpace E] {C : Set E} (hne : C.Nonempty) (hc : IsClosed C)
    (hconv : Convex ℝ C) :
    ∃ p : E → E, (∀ x, p x ∈ C) ∧ (∀ x, ∀ c ∈ C, ⟪x - p x, c - p x⟫ ≤ 0) ∧
      (∀ x, ∀ v ∈ C, (∀ c ∈ C, ⟪x - v, c - v⟫ ≤ 0) → p x = v) ∧ LipschitzWith 1 p := by
  choose p hp hmin using exists_norm_eq_iInf_of_complete_convex hne hc.isComplete hconv
  have hvar : ∀ x, ∀ c ∈ C, ⟪x - p x, c - p x⟫ ≤ 0 := fun x =>
    (norm_eq_iInf_iff_real_inner_le_zero hconv (hp x)).1 (hmin x)
  refine ⟨p, hp, hvar, ?_, ?_⟩
  · intro x v hv h
    have h1 := hvar x v hv
    have h2 := h (p x) (hp x)
    have h3 : ⟪x - p x, v - p x⟫ + ⟪x - v, p x - v⟫ = ‖p x - v‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_sub_left, inner_sub_right]
      rw [real_inner_comm v (p x)]
      ring
    have h4 : ‖p x - v‖ ^ 2 ≤ 0 := by linarith
    have h5 : ‖p x - v‖ = 0 := by
      have := sq_nonneg ‖p x - v‖
      exact pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm h4 this)
    exact sub_eq_zero.1 (norm_eq_zero.1 h5)
  · refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    have h1 := hvar x (p y) (hp y)
    have h2 := hvar y (p x) (hp x)
    have h3 : ⟪x - p x, p y - p x⟫ + ⟪y - p y, p x - p y⟫ =
        ‖p x - p y‖ ^ 2 - ⟪x - y, p x - p y⟫ := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_sub_left, inner_sub_right]
      ring
    have h4 := real_inner_le_norm (x - y) (p x - p y)
    by_contra! hlt
    have h5 : 0 < ‖p x - p y‖ := (norm_nonneg _).trans_lt hlt
    nlinarith [mul_lt_mul_of_pos_right hlt h5]

/-- The set of subgradients of `u ↦ ‖Λ u‖` at all points. -/
def dualBall (Λ : E →L[ℝ] F) : Set E := {ν | ∀ w, ⟪ν, w⟫ ≤ ‖Λ w‖}

theorem zero_mem_dualBall (Λ : E →L[ℝ] F) : (0 : E) ∈ dualBall Λ := fun w => by
  rw [inner_zero_left]; exact norm_nonneg _

theorem isClosed_dualBall (Λ : E →L[ℝ] F) : IsClosed (dualBall Λ) := by
  have : dualBall Λ = ⋂ w, {ν : E | ⟪ν, w⟫ ≤ ‖Λ w‖} := by ext; simp [dualBall]
  rw [this]
  exact isClosed_iInter fun w =>
    isClosed_le (continuous_id.inner continuous_const) continuous_const

theorem convex_dualBall (Λ : E →L[ℝ] F) : Convex ℝ (dualBall Λ) := by
  intro x hx y hy a b ha hb hab w
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  calc a * ⟪x, w⟫ + b * ⟪y, w⟫ ≤ a * ‖Λ w‖ + b * ‖Λ w‖ :=
        add_le_add (mul_le_mul_of_nonneg_left (hx w) ha) (mul_le_mul_of_nonneg_left (hy w) hb)
    _ = ‖Λ w‖ := by rw [← add_mul, hab, one_mul]

theorem exists_norming [CompleteSpace E] (Λ : E →L[ℝ] F) (z : E) :
    ∃ ν ∈ dualBall Λ, ⟪ν, z⟫ = ‖Λ z‖ := by
  obtain ⟨g, hg, hgz⟩ := exists_dual_vector'' ℝ (Λ z)
  refine ⟨(InnerProductSpace.toDual ℝ E).symm (g.comp Λ), fun w => ?_, ?_⟩
  · rw [InnerProductSpace.toDual_symm_apply, ContinuousLinearMap.comp_apply]
    calc g (Λ w) ≤ ‖g (Λ w)‖ := Real.le_norm_self _
      _ ≤ ‖g‖ * ‖Λ w‖ := g.le_opNorm _
      _ ≤ 1 * ‖Λ w‖ := mul_le_mul_of_nonneg_right hg (norm_nonneg _)
      _ = ‖Λ w‖ := one_mul _
  · rw [InnerProductSpace.toDual_symm_apply, ContinuousLinearMap.comp_apply, hgz]
    rfl

/-- `ν` is a subgradient at `z` iff the projection onto the dual ball sends `z + ν` to `ν`. -/
theorem proj_add_eq {Λ : E →L[ℝ] F} {p : E → E}
    (huniq : ∀ x, ∀ v ∈ dualBall Λ, (∀ c ∈ dualBall Λ, ⟪x - v, c - v⟫ ≤ 0) → p x = v)
    {z ν : E} (hν : ν ∈ dualBall Λ) (hz : ⟪ν, z⟫ = ‖Λ z‖) : p (z + ν) = ν := by
  refine huniq _ _ hν fun c hc => ?_
  rw [add_sub_cancel_right, inner_sub_right, real_inner_comm c z, real_inner_comm ν z, hz]
  linarith [hc z]

theorem norming_of_proj [CompleteSpace E] {Λ : E →L[ℝ] F} {p : E → E}
    (hp : ∀ x, p x ∈ dualBall Λ)
    (hvar : ∀ x, ∀ c ∈ dualBall Λ, ⟪x - p x, c - p x⟫ ≤ 0) (x : E) :
    ⟪p x, x - p x⟫ = ‖Λ (x - p x)‖ := by
  obtain ⟨c, hc, hcz⟩ := exists_norming Λ (x - p x)
  have h := hvar x c hc
  rw [inner_sub_right, real_inner_comm c, real_inner_comm (p x), hcz] at h
  exact le_antisymm (hp x _) (by linarith)

/-- A quadratic upper bound at `z` makes subgradients Lipschitz at `z`. -/
theorem subgradient_lipschitz {Λ : E →L[ℝ] F} {z ν : E} {C : ℝ} (hC : 0 < C)
    (hub : ∀ a, ‖Λ (z + a)‖ ≤ ‖Λ z‖ + ⟪ν, a⟫ + C * ‖a‖ ^ 2)
    (hν : ν ∈ dualBall Λ) (hz : ⟪ν, z⟫ = ‖Λ z‖)
    {a ν' : E} (hν' : ν' ∈ dualBall Λ) (hz' : ⟪ν', z + a⟫ = ‖Λ (z + a)‖) :
    ‖ν' - ν‖ ≤ 4 * C * ‖a‖ := by
  set u := ν' - ν with hu
  have h1 : ∀ w : E, ⟪u, w⟫ ≤ C * ‖a + w‖ ^ 2 := by
    intro w
    have e1 := hub (a + w)
    have e2 := hν' (z + (a + w))
    have e3 := hν (z + a)
    have e4 : ⟪ν', z + (a + w)⟫ = ⟪ν', z + a⟫ + ⟪ν', w⟫ := by
      rw [← add_assoc, inner_add_right]
    rw [inner_add_right] at e1 e3
    rw [hu, inner_sub_left]
    linarith
  have h2 := h1 ((1 / (4 * C)) • u)
  have h3 : ‖a + (1 / (4 * C)) • u‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ((1 / (4 * C)) ^ 2 * ‖u‖ ^ 2) := by
    have e1 := norm_add_le a ((1 / (4 * C)) • u)
    have e2 : ‖(1 / (4 * C)) • u‖ = (1 / (4 * C)) * ‖u‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    rw [e2] at e1
    have e3 := pow_le_pow_left₀ (norm_nonneg _) e1 2
    nlinarith [sq_nonneg (‖a‖ - (1 / (4 * C)) * ‖u‖)]
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq] at h2
  have h4 : 1 / (4 * C) * ‖u‖ ^ 2 ≤
      C * (2 * ‖a‖ ^ 2 + 2 * ((1 / (4 * C)) ^ 2 * ‖u‖ ^ 2)) :=
    h2.trans (mul_le_mul_of_nonneg_left h3 hC.le)
  have h5 : C * (2 * ‖a‖ ^ 2 + 2 * ((1 / (4 * C)) ^ 2 * ‖u‖ ^ 2)) =
      2 * C * ‖a‖ ^ 2 + 1 / (8 * C) * ‖u‖ ^ 2 := by field_simp; ring
  rw [h5] at h4
  have h6 : ‖u‖ ^ 2 ≤ (4 * C * ‖a‖) ^ 2 := by
    have e1 : 1 / (4 * C) * ‖u‖ ^ 2 - 1 / (8 * C) * ‖u‖ ^ 2 = 1 / (8 * C) * ‖u‖ ^ 2 := by
      field_simp; ring
    have e2 : 1 / (8 * C) * ‖u‖ ^ 2 ≤ 2 * C * ‖a‖ ^ 2 := by linarith
    have e3 := mul_le_mul_of_nonneg_left e2 (by positivity : (0 : ℝ) ≤ 8 * C)
    have e4 : 8 * C * (1 / (8 * C) * ‖u‖ ^ 2) = ‖u‖ ^ 2 := by field_simp
    rw [e4] at e3
    nlinarith
  exact le_of_sq_le_sq h6 (by positivity)

/-- If increments over `[s, t]` are at most `(t - s) c + (t - s)² B`, the total increment over
`[0, 1]` is at most `c`. -/
theorem increment_le {g : ℝ → ℝ} {c B : ℝ}
    (h : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 → |g t - g s| ≤ (t - s) * c + (t - s) ^ 2 * B) :
    |g 1 - g 0| ≤ c := by
  have key : ∀ n : ℕ, 0 < n → |g 1 - g 0| ≤ c + B * (1 / (n : ℝ)) := by
    intro n hn
    have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have hk : ∀ k : ℕ, k ≤ n →
        |g (k / n) - g 0| ≤ k * ((1 / (n : ℝ)) * c + (1 / (n : ℝ)) ^ 2 * B) := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have h1 := ih (Nat.le_of_succ_le hk)
        have hstep : ((k + 1 : ℕ) : ℝ) / n - (k : ℝ) / n = 1 / n := by
          push_cast; field_simp; ring
        have h2 := h ((k : ℝ) / n) (((k + 1 : ℕ) : ℝ) / n) (by positivity)
          (by have : (0 : ℝ) ≤ 1 / n := by positivity
              linarith)
          ((div_le_one hn').2 (by exact_mod_cast hk))
        rw [hstep] at h2
        have h3 := abs_sub_le (g (((k + 1 : ℕ) : ℝ) / n)) (g ((k : ℝ) / n)) (g 0)
        push_cast at h2 h3 ⊢
        linarith
    have h1 := hk n le_rfl
    rw [div_self hn'.ne'] at h1
    have h2 : (n : ℝ) * ((1 / (n : ℝ)) * c + (1 / (n : ℝ)) ^ 2 * B) = c + B * (1 / (n : ℝ)) := by
      field_simp
    rwa [h2] at h1
  have hlim : Filter.Tendsto (fun n : ℕ => c + B * (1 / (n : ℝ))) Filter.atTop (nhds (c + B * 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_one_div_atTop_nhds_zero_nat)
  rw [mul_zero, add_zero] at hlim
  exact ge_of_tendsto hlim (Filter.eventually_atTop.2 ⟨1, fun n hn => key n hn⟩)

/-- **Second-order expansion.** If the projection `p` onto the dual ball is differentiable at
`z + ν`, where `ν` is a subgradient at `z` and `‖Λ ·‖` has a quadratic upper bound at `z`, then
`‖Λ ·‖` has a second-order expansion at `z`. -/
theorem second_order [FiniteDimensional ℝ E] {Λ : E →L[ℝ] F} {p : E → E}
    (hp : ∀ x, p x ∈ dualBall Λ)
    (hvar : ∀ x, ∀ c ∈ dualBall Λ, ⟪x - p x, c - p x⟫ ≤ 0)
    (huniq : ∀ x, ∀ v ∈ dualBall Λ, (∀ c ∈ dualBall Λ, ⟪x - v, c - v⟫ ≤ 0) → p x = v)
    {z ν : E} {C : ℝ} (hC : 0 < C)
    (hub : ∀ a, ‖Λ (z + a)‖ ≤ ‖Λ z‖ + ⟪ν, a⟫ + C * ‖a‖ ^ 2)
    (hν : ν ∈ dualBall Λ) (hz : ⟪ν, z⟫ = ‖Λ z‖) (hd : DifferentiableAt ℝ p (z + ν)) :
    ∃ S : E →L[ℝ] E, ∀ δ : ℝ, 0 < δ → ∃ r : ℝ, 0 < r ∧ ∀ a : E, ‖a‖ ≤ r →
      |‖Λ (z + a)‖ - ‖Λ z‖ - ⟪ν, a⟫ - 1 / 2 * ⟪S a, a⟫| ≤ δ * ‖a‖ ^ 2 := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨L, hL⟩ := hd
  have hpx : p (z + ν) = ν := proj_add_eq huniq hν hz
  -- epsilon form of differentiability
  have hLε : ∀ δ : ℝ, 0 < δ → ∃ r : ℝ, 0 < r ∧ ∀ h : E, ‖h‖ ≤ r →
      ‖p (z + ν + h) - ν - L h‖ ≤ δ * ‖h‖ := by
    intro δ hδ
    have h1 := (hasFDerivAt_iff_isLittleO_nhds_zero.1 hL).def hδ
    obtain ⟨r, hr, h2⟩ := Metric.eventually_nhds_iff.1 h1
    refine ⟨r / 2, by positivity, fun h hh => ?_⟩
    have h3 := h2 (y := h) (by rw [dist_zero_right]; linarith)
    rwa [hpx] at h3
  -- `h ↦ h - L h` is injective
  let R : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - L
  have hRapp : ∀ u, R u = u - L u := fun u => rfl
  have hgrow : ∀ h : E, ‖h‖ ≤ (1 + 4 * C) * ‖h - (p (z + ν + h) - ν)‖ := by
    intro h
    set a := h - (p (z + ν + h) - ν) with ha
    have e1 : z + a = z + ν + h - p (z + ν + h) := by rw [ha]; abel
    have e2 : ⟪p (z + ν + h), z + a⟫ = ‖Λ (z + a)‖ := by
      rw [e1]; exact norming_of_proj hp hvar _
    have e3 := subgradient_lipschitz hC hub hν hz (hp _) e2
    have e4 : h = a + (p (z + ν + h) - ν) := by rw [ha]; abel
    calc ‖h‖ = ‖a + (p (z + ν + h) - ν)‖ := by rw [← e4]
      _ ≤ ‖a‖ + ‖p (z + ν + h) - ν‖ := norm_add_le _ _
      _ ≤ ‖a‖ + 4 * C * ‖a‖ := by linarith
      _ = (1 + 4 * C) * ‖a‖ := by ring
  have hRinj : ∀ u, R u = 0 → u = 0 := by
    intro u hu
    by_contra hne
    have hupos : 0 < ‖u‖ := norm_pos_iff.2 hne
    obtain ⟨r, hr, h1⟩ := hLε (1 / (2 * (1 + 4 * C))) (by positivity)
    set h := (r / ‖u‖) • u with hh
    have hhn : ‖h‖ = r := by
      rw [hh, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hupos.ne']
    have hRh : R h = 0 := by rw [hh, map_smul, hu, smul_zero]
    have h2 := h1 h hhn.le
    have h3 := hgrow h
    have h4 : h - (p (z + ν + h) - ν) = -(p (z + ν + h) - ν - L h) := by
      have : L h = h := by
        have := hRapp h
        rw [hRh] at this
        exact (sub_eq_zero.1 this.symm).symm
      rw [this]; abel
    rw [h4, norm_neg] at h3
    have h5 := h3.trans (mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 1 + 4 * C))
    have h6 : (1 + 4 * C) * (1 / (2 * (1 + 4 * C)) * ‖h‖) = ‖h‖ / 2 := by field_simp
    rw [h6, hhn] at h5
    linarith
  obtain ⟨R₀, hR₀⟩ := LinearMap.exists_leftInverse_of_injective (R : E →ₗ[ℝ] E)
    (LinearMap.ker_eq_bot'.2 hRinj)
  let R' : E →L[ℝ] E := LinearMap.toContinuousLinearMap R₀
  have hR' : ∀ u, R' (R u) = u := fun u => LinearMap.congr_fun hR₀ u
  let S : E →L[ℝ] E := L.comp R'
  -- subgradients near `z`
  have hgrad : ∀ δ : ℝ, 0 < δ → ∃ r : ℝ, 0 < r ∧ ∀ a : E, ‖a‖ ≤ r → ∀ ν' ∈ dualBall Λ,
      ⟪ν', z + a⟫ = ‖Λ (z + a)‖ → ‖ν' - ν - S a‖ ≤ δ * ‖a‖ := by
    intro δ hδ
    let m : ℝ := (1 + ‖S‖) * (1 + 4 * C)
    have hm : 0 < m := by positivity
    obtain ⟨r, hr, h1⟩ := hLε (δ / m) (by positivity)
    refine ⟨r / (1 + 4 * C), by positivity, fun a ha ν' hν' hz' => ?_⟩
    have e1 := subgradient_lipschitz hC hub hν hz hν' hz'
    set h := a + (ν' - ν) with hh
    have hhn : ‖h‖ ≤ (1 + 4 * C) * ‖a‖ := by
      calc ‖h‖ ≤ ‖a‖ + ‖ν' - ν‖ := norm_add_le _ _
        _ ≤ (1 + 4 * C) * ‖a‖ := by linarith
    have hhr : ‖h‖ ≤ r := hhn.trans (by
      rw [le_div_iff₀ (by positivity)] at ha
      linarith)
    have hph : p (z + ν + h) = ν' := by
      have : z + ν + h = (z + a) + ν' := by rw [hh]; abel
      rw [this]; exact proj_add_eq huniq hν' hz'
    have h2 := h1 h hhr
    rw [hph] at h2
    set e := ν' - ν - L h with he
    have hRa : R h = a + e := by rw [hRapp, he, hh]; abel
    have hSa : ν' - ν - S a = e + S e := by
      have e2 : S (a + e) = L h := by
        change L (R' (a + e)) = L h
        rw [← hRa, hR']
      rw [map_add] at e2
      have e3 : S a = L h - S e := by rw [← e2]; abel
      rw [e3, he]; abel
    rw [hSa]
    calc ‖e + S e‖ ≤ ‖e‖ + ‖S‖ * ‖e‖ := (norm_add_le _ _).trans (by linarith [S.le_opNorm e])
      _ = (1 + ‖S‖) * ‖e‖ := by ring
      _ ≤ (1 + ‖S‖) * (δ / m * ((1 + 4 * C) * ‖a‖)) := by
          refine mul_le_mul_of_nonneg_left (h2.trans ?_) (by positivity)
          exact mul_le_mul_of_nonneg_left hhn (by positivity)
      _ = δ * ‖a‖ := by
          change (1 + ‖S‖) * (δ / ((1 + ‖S‖) * (1 + 4 * C)) * ((1 + 4 * C) * ‖a‖)) = _
          have : (1 + ‖S‖) ≠ 0 := by positivity
          field_simp
  refine ⟨S, fun δ hδ => ?_⟩
  obtain ⟨r, hr, h1⟩ := hgrad δ hδ
  refine ⟨r, hr, fun a ha => ?_⟩
  let A : ℝ := ⟪S a, a⟫
  let g : ℝ → ℝ := fun t => ‖Λ (z + t • a)‖ - t * ⟪ν, a⟫ - t ^ 2 / 2 * A
  have hsub : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∃ ν' ∈ dualBall Λ, ⟪ν', z + t • a⟫ = ‖Λ (z + t • a)‖ ∧
      |⟪ν', a⟫ - ⟪ν, a⟫ - t * A| ≤ δ * ‖a‖ ^ 2 := by
    intro t ht0 ht1
    obtain ⟨ν', hν', hz'⟩ := exists_norming Λ (z + t • a)
    refine ⟨ν', hν', hz', ?_⟩
    have hta : ‖t • a‖ ≤ ‖a‖ := by
      rw [norm_smul, Real.norm_of_nonneg ht0]
      exact mul_le_of_le_one_left (norm_nonneg _) ht1
    have e1 := h1 (t • a) (hta.trans ha) ν' hν' hz'
    have e2 : ⟪ν', a⟫ - ⟪ν, a⟫ - t * A = ⟪ν' - ν - S (t • a), a⟫ := by
      rw [map_smul, inner_sub_left, inner_sub_left, real_inner_smul_left]
    rw [e2]
    calc |⟪ν' - ν - S (t • a), a⟫| ≤ ‖ν' - ν - S (t • a)‖ * ‖a‖ := abs_real_inner_le_norm _ _
      _ ≤ δ * ‖a‖ * ‖a‖ := mul_le_mul_of_nonneg_right
          (e1.trans (mul_le_mul_of_nonneg_left hta hδ.le)) (norm_nonneg _)
      _ = δ * ‖a‖ ^ 2 := by ring
  have hinc : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 →
      |g t - g s| ≤ (t - s) * (δ * ‖a‖ ^ 2) + (t - s) ^ 2 * (|A| / 2) := by
    intro s t hs hst ht
    have hts : 0 ≤ t - s := sub_nonneg.2 hst
    obtain ⟨νt, hνt, hzt, hat⟩ := hsub t (hs.trans hst) ht
    obtain ⟨νs, hνs, hzs, has⟩ := hsub s hs (hst.trans ht)
    have hexp : ∀ w : E, ∀ u v : ℝ, ⟪w, z + u • a⟫ = ⟪w, z + v • a⟫ + (u - v) * ⟪w, a⟫ := by
      intro w u v
      simp only [inner_add_right, real_inner_smul_right]
      ring
    have u1 : ‖Λ (z + t • a)‖ - ‖Λ (z + s • a)‖ ≤ (t - s) * ⟪νt, a⟫ := by
      have := hνt (z + s • a)
      rw [← hzt, hexp νt t s]
      linarith
    have u2 : (t - s) * ⟪νs, a⟫ ≤ ‖Λ (z + t • a)‖ - ‖Λ (z + s • a)‖ := by
      have := hνs (z + t • a)
      rw [hexp νs t s, hzs] at this
      linarith
    obtain ⟨_, hat2⟩ := abs_le.1 hat
    obtain ⟨has1, _⟩ := abs_le.1 has
    have v1 := mul_le_mul_of_nonneg_left hat2 hts
    have v2 := mul_le_mul_of_nonneg_left has1 hts
    have hA1 := mul_le_mul_of_nonneg_left (le_abs_self A) (sq_nonneg (t - s))
    have hA2 := mul_le_mul_of_nonneg_left (neg_abs_le A) (sq_nonneg (t - s))
    have hg : g t - g s = ‖Λ (z + t • a)‖ - ‖Λ (z + s • a)‖ - (t - s) * ⟪ν, a⟫ -
        (t ^ 2 - s ^ 2) / 2 * A := by
      change (‖Λ (z + t • a)‖ - t * ⟪ν, a⟫ - t ^ 2 / 2 * A) -
        (‖Λ (z + s • a)‖ - s * ⟪ν, a⟫ - s ^ 2 / 2 * A) = _
      ring
    rw [hg, abs_le]
    constructor <;> nlinarith
  have hfin := increment_le hinc
  have hg1 : g 1 - g 0 = ‖Λ (z + a)‖ - ‖Λ z‖ - ⟪ν, a⟫ - 1 / 2 * ⟪S a, a⟫ := by
    change (‖Λ (z + (1 : ℝ) • a)‖ - 1 * ⟪ν, a⟫ - (1 : ℝ) ^ 2 / 2 * A) -
      (‖Λ (z + (0 : ℝ) • a)‖ - 0 * ⟪ν, a⟫ - (0 : ℝ) ^ 2 / 2 * A) = _
    rw [one_smul, zero_smul, add_zero]
    ring
  rwa [hg1] at hfin

end FiniteRankC0Subspaces.SecondOrder
