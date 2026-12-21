/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FiniteRankC0Subspaces.Defs
public import FiniteRankC0Subspaces.LocalDual
public import FiniteRankC0Subspaces.RowNorm
public import FiniteRankC0Subspaces.ContactMap
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.EuclideanDist
public import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Range reduction: from local dual rows to arbitrary finite-rank operators

Let `X` be a real normed space and `W` a norm-dense subspace of `X*` such that every capped
row system with entries in `W` is a limit of attaining row systems. Then every finite-rank
operator from `X` to an arbitrary real normed space is an operator-norm limit of finite-rank
norm-attaining operators (`mem_closure_attainsNorm_of_dense_rows`).

The norm of the target enters only through `u ↦ ‖Λ u‖` on a Euclidean space. A linear map
close to the identity (`ContactMap.exists_contact_map`) produces a contact at which this norm
has a second-order expansion and the image has a quadratic margin; there the problem is the
Euclidean one for the rows of a square root of the second-order form.

-/

@[expose] public section

open Set Metric
open scoped RealInnerProductSpace

namespace FiniteRankC0Subspaces.RangeReduction

open SecondOrder RowNorm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-! ### Square root of a positive definite form -/

/-- A positive definite form `⟪B u, u⟫` is a sum of squares of coordinates `p i` with dual
basis `z i`. -/
theorem exists_diagonal [FiniteDimensional ℝ E] (B : E →L[ℝ] E)
    (hB : ∀ u, u ≠ 0 → 0 < ⟪B u, u⟫) :
    ∃ (n : ℕ) (p : Fin n → E →L[ℝ] ℝ) (z : Fin n → E),
      (∀ u, ∑ i, (p i u) ^ 2 = ⟪B u, u⟫) ∧ (∀ u, ∑ i, p i u • z i = u) ∧
      ∀ (w : Fin n → ℝ) (j : Fin n), p j (∑ i, w i • z i) = w j := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  let T : E →ₗ[ℝ] E := ((B + ContinuousLinearMap.adjoint B : E →L[ℝ] E) : E →ₗ[ℝ] E)
  have hTa : ∀ u v, ⟪T u, v⟫ = ⟪B u, v⟫ + ⟪u, B v⟫ := by
    intro u v
    change ⟪B u + ContinuousLinearMap.adjoint B u, v⟫ = _
    rw [inner_add_left, ContinuousLinearMap.adjoint_inner_left]
  have hT : T.IsSymmetric := by
    intro u v
    change ⟪T u, v⟫ = ⟪u, T v⟫
    have h1 := hTa u v
    have h2 := hTa v u
    have h3 := real_inner_comm u (T v)
    have h4 := real_inner_comm u (B v)
    have h5 := real_inner_comm (B u) v
    linarith
  let e := hT.eigenvectorBasis rfl
  let l : Fin (Module.finrank ℝ E) → ℝ := hT.eigenvalues rfl
  have hTe : ∀ i, T (e i) = l i • e i := fun i => hT.apply_eigenvectorBasis rfl i
  have hee : ∀ i j, ⟪e i, e j⟫ = if i = j then (1 : ℝ) else 0 := fun i j =>
    orthonormal_iff_ite.1 e.orthonormal i j
  have hl : ∀ i, 0 < l i / 2 := by
    intro i
    have hne : e i ≠ 0 := e.orthonormal.ne_zero i
    have h1 := hTa (e i) (e i)
    rw [hTe, real_inner_smul_left, hee, ite_eq_left rfl, mul_one,
      real_inner_comm (B (e i)) (e i)] at h1
    linarith [hB _ hne]
  let s : Fin (Module.finrank ℝ E) → ℝ := fun i => Real.sqrt (l i / 2)
  have hs : ∀ i, 0 < s i := fun i => Real.sqrt_pos.2 (hl i)
  have hs2 : ∀ i, s i ^ 2 = l i / 2 := fun i => Real.sq_sqrt (hl i).le
  refine ⟨_, fun i => s i • innerSL ℝ (e i), fun i => (s i)⁻¹ • e i, ?_, ?_, ?_⟩
  · intro u
    have h1 : ⟪T u, u⟫ = 2 * ⟪B u, u⟫ := by
      rw [hTa, real_inner_comm (B u) u]; ring
    have h2 : ⟪T u, u⟫ = ∑ i, l i * ⟪e i, u⟫ ^ 2 := by
      rw [← e.sum_inner_mul_inner (T u) u]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h3 : ⟪T u, e i⟫ = ⟪u, T (e i)⟫ := hT u (e i)
      rw [h3, hTe, real_inner_smul_right, real_inner_comm (e i) u]
      ring
    have h3 : ∑ i, (s i * ⟪e i, u⟫) ^ 2 = ∑ i, l i * ⟪e i, u⟫ ^ 2 / 2 :=
      Finset.sum_congr rfl fun i _ => by rw [mul_pow, hs2]; ring
    change ∑ i, (s i * ⟪e i, u⟫) ^ 2 = _
    rw [h3, ← Finset.sum_div, ← h2, h1]; ring
  · intro u
    have h1 : ∀ i, (s i * ⟪e i, u⟫) • (s i)⁻¹ • e i = ⟪e i, u⟫ • e i := by
      intro i
      rw [smul_smul, mul_right_comm, mul_inv_cancel₀ (hs i).ne', one_mul]
    change ∑ i, (s i * ⟪e i, u⟫) • (s i)⁻¹ • e i = u
    rw [Finset.sum_congr rfl fun i _ => h1 i]
    have h2 := e.sum_repr u
    simpa [OrthonormalBasis.repr_apply_apply] using h2
  · intro w j
    change s j * ⟪e j, ∑ i, w i • (s i)⁻¹ • e i⟫ = w j
    rw [inner_sum, Finset.sum_eq_single j]
    · rw [real_inner_smul_right, real_inner_smul_right, hee, ite_eq_left rfl]
      field_simp [(hs j).ne']
    · intro i _ hij
      rw [real_inner_smul_right, real_inner_smul_right, hee, ite_eq_right (Ne.symm hij), mul_zero,
        mul_zero]
    · intro hj; exact absurd (Finset.mem_univ j) hj

/-! ### Second-order expansion along the cone over the contact -/

/-- Homogeneous form of the second-order expansion at `ω`. -/
theorem cone_expansion {Λ : E →L[ℝ] F} {ω ν : E} {S : E →L[ℝ] E}
    (hexp : ∀ δ : ℝ, 0 < δ → ∃ r : ℝ, 0 < r ∧ ∀ a : E, ‖a‖ ≤ r →
      |‖Λ (ω + a)‖ - 1 - ⟪ν, a⟫ - 1 / 2 * ⟪S a, a⟫| ≤ δ * ‖a‖ ^ 2)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ ∀ (c : ℝ) (v : E), 1 / 2 ≤ c → ‖v‖ ≤ r → ⟪ν, v⟫ = 0 →
      |‖Λ (c • ω + v)‖ - c - ⟪S v, v⟫ / (2 * c)| ≤ 2 * δ * ‖v‖ ^ 2 := by
  obtain ⟨r, hr, h⟩ := hexp δ hδ
  refine ⟨r / 2, by positivity, fun c v hc hv hνv => ?_⟩
  have hc0 : 0 < c := by linarith
  have hci : c⁻¹ ≤ 2 := by rw [inv_le_comm₀ hc0 two_pos]; linarith
  have ha : ‖c⁻¹ • v‖ ≤ r := by
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hc0).le]
    calc c⁻¹ * ‖v‖ ≤ 2 * (r / 2) := mul_le_mul hci hv (norm_nonneg _) two_pos.le
      _ = r := by ring
  have h1 := h _ ha
  have e1 : c • ω + v = c • (ω + c⁻¹ • v) := by
    rw [smul_add, smul_smul, mul_inv_cancel₀ hc0.ne', one_smul]
  have e2 : ‖Λ (c • ω + v)‖ - c - ⟪S v, v⟫ / (2 * c) =
      c * (‖Λ (ω + c⁻¹ • v)‖ - 1 - ⟪ν, c⁻¹ • v⟫ - 1 / 2 * ⟪S (c⁻¹ • v), c⁻¹ • v⟫) := by
    rw [e1, map_smul, norm_smul, Real.norm_of_nonneg hc0.le, map_smul S,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, hνv]
    field_simp
    ring
  rw [e2, abs_mul, abs_of_pos hc0]
  calc c * _ ≤ c * (δ * ‖c⁻¹ • v‖ ^ 2) := mul_le_mul_of_nonneg_left h1 hc0.le
    _ = c⁻¹ * (δ * ‖v‖ ^ 2) := by
        rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hc0).le]; field_simp
    _ ≤ 2 * (δ * ‖v‖ ^ 2) := mul_le_mul_of_nonneg_right hci (by positivity)
    _ = _ := by ring

/-- The second-order form is nonnegative on the kernel of the supporting functional. -/
theorem form_nonneg {Λ : E →L[ℝ] F} {ω ν : E} {S : E →L[ℝ] E}
    (hω : ⟪ν, ω⟫ = 1) (hν : ν ∈ dualBall Λ)
    (hexp : ∀ δ : ℝ, 0 < δ → ∃ r : ℝ, 0 < r ∧ ∀ a : E, ‖a‖ ≤ r →
      |‖Λ (ω + a)‖ - 1 - ⟪ν, a⟫ - 1 / 2 * ⟪S a, a⟫| ≤ δ * ‖a‖ ^ 2)
    {v : E} (hv : ⟪ν, v⟫ = 0) : 0 ≤ ⟪S v, v⟫ := by
  by_contra! hneg
  have hv0 : v ≠ 0 := by rintro rfl; simp at hneg
  have hvp : 0 < ‖v‖ := norm_pos_iff.2 hv0
  let δ : ℝ := -⟪S v, v⟫ / (4 * ‖v‖ ^ 2)
  have hδ : 0 < δ := div_pos (by linarith) (by positivity)
  obtain ⟨r, hr, h⟩ := hexp δ hδ
  let s : ℝ := r / ‖v‖
  have hs : 0 < s := div_pos hr hvp
  have h1 := h (s • v) (by
    rw [norm_smul, Real.norm_of_nonneg hs.le, div_mul_cancel₀ _ hvp.ne'])
  have h2 := hν (ω + s • v)
  rw [inner_add_right, hω, real_inner_smul_right, hv, mul_zero, add_zero] at h2
  rw [real_inner_smul_right, hv, mul_zero, map_smul, real_inner_smul_left,
    real_inner_smul_right, norm_smul, Real.norm_of_nonneg hs.le] at h1
  have h3 := (abs_le.1 h1).2
  have h4 : δ * (s * ‖v‖) ^ 2 = s ^ 2 * (-⟪S v, v⟫ / 4) := by
    simp only [δ]; field_simp
  rw [h4] at h3
  nlinarith [mul_pos (sq_pos_of_pos hs) (by linarith : 0 < -⟪S v, v⟫)]

/-! ### Rows -/

/-- Every row system is `mkRows` of its values on the standard basis. -/
theorem eq_mkRows {n : ℕ} (a : LocalDual.Rows X n) :
    a = mkRows a.1 (fun i => a.2 (EuclideanSpace.single i 1)) := by
  refine Prod.ext rfl ?_
  refine ContinuousLinearMap.ext fun t => ContinuousLinearMap.ext fun x => ?_
  rw [mkRows_snd_apply]
  have h1 : t = ∑ i, t i • EuclideanSpace.single i (1 : ℝ) := by
    have := (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr t
    simpa using this.symm
  conv_lhs => rw [h1, map_sum]
  rw [_root_.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul]; rfl

theorem rowNormSq_neg {n : ℕ} (g : Fin n → (X →L[ℝ] ℝ)) (x : X) :
    rowNormSq g (-x) = rowNormSq g x := by
  simp only [rowNormSq, map_neg, neg_sq]

theorem rowNorm_neg {n : ℕ} (g : Fin n → (X →L[ℝ] ℝ)) (x : X) :
    rowNorm g (-x) = rowNorm g x := by
  simp only [rowNorm, rowNormSq_neg]

theorem abs_le_rowNorm {n : ℕ} (g : Fin n → (X →L[ℝ] ℝ)) (x : X) (i : Fin n) :
    |g i x| ≤ rowNorm g x := by
  refine Real.abs_le_sqrt ?_
  exact Finset.single_le_sum (f := fun j => (g j x) ^ 2) (fun j _ => sq_nonneg _)
    (Finset.mem_univ i)

theorem rowNorm_le_of_unit {n : ℕ} (g : Fin n → (X →L[ℝ] ℝ)) {x : X} (hx : ‖x‖ ≤ 1) :
    rowNorm g x ≤ ∑ i, ‖g i‖ := by
  refine (rowNorm_le_sum_abs g x).trans (Finset.sum_le_sum fun i _ => ?_)
  calc |g i x| ≤ ‖g i‖ * ‖x‖ := (g i).le_opNorm x
    _ ≤ ‖g i‖ * 1 := mul_le_mul_of_nonneg_left hx (norm_nonneg _)
    _ = _ := mul_one _

/-- A functional bounded by `c` on `x` and rows satisfying one of two scalar bounds give the
cap condition. -/
theorem cap_of_bounds {n : ℕ} {f : X →L[ℝ] ℝ} {g : Fin n → (X →L[ℝ] ℝ)} {r μ M : ℝ}
    (hf : ‖f‖ = 1) (hM : ∀ x, ‖x‖ ≤ 1 → rowNorm g x ≤ M) (hr0 : 0 ≤ r) (hrM : r * M ≤ μ)
    (h : ∀ x, ‖x‖ ≤ 1 → (f x) ^ 2 + rowNormSq g x ≤ 1 ∨ |f x| ≤ 1 - μ) :
    LocalDual.Cap r (mkRows f g) := by
  refine ⟨hf, fun t ht => ?_⟩
  have hle : ‖(mkRows f g).1 + (mkRows f g).2 t‖ ≤ Real.sqrt (1 + ‖t‖ ^ 2) := by
    refine ContinuousLinearMap.opNorm_le_of_unit_norm (Real.sqrt_nonneg _) fun x hx => ?_
    have e1 : ((mkRows f g).1 + (mkRows f g).2 t) x = f x + ∑ i, t i * g i x := by
      change f x + (mkRows f g).2 t x = _
      rw [mkRows_snd_apply]
    have e2 : |f x + ∑ i, t i * g i x| ≤ |f x| + ‖t‖ * rowNorm g x :=
      (abs_add_le _ _).trans (add_le_add le_rfl (abs_sum_mul_le_norm_mul_rowNorm t g x))
    rw [e1, Real.norm_eq_abs]
    refine e2.trans (Real.le_sqrt_of_sq_le ?_)
    have hρ := rowNorm_nonneg g x
    rcases h x hx.le with h1 | h1
    · rw [← rowNorm_sq, ← sq_abs (f x)] at h1
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 1 + ‖t‖ ^ 2)
      nlinarith [sq_nonneg (|f x| * ‖t‖ - rowNorm g x)]
    · have h2 : ‖t‖ * rowNorm g x ≤ r * M :=
        mul_le_mul ht (hM x hx.le) hρ hr0
      have h3 : |f x| + ‖t‖ * rowNorm g x ≤ 1 := by linarith
      have h4 : 0 ≤ |f x| + ‖t‖ * rowNorm g x := by positivity
      nlinarith [sq_nonneg ‖t‖]
  calc _ ≤ Real.sqrt (1 + ‖t‖ ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ = _ := Real.sq_sqrt (by positivity)

/-- In an attaining row system the remaining rows vanish at a point where the first functional
takes the value one. -/
theorem rows_eq_zero_of_attaining {n : ℕ} {f : X →L[ℝ] ℝ} {g : Fin n → (X →L[ℝ] ℝ)} {r : ℝ}
    (hr : 0 < r) (hcap : LocalDual.Cap r (mkRows f g)) {x : X} (hx : ‖x‖ ≤ 1) (hfx : f x = 1)
    (i : Fin n) : g i x = 0 := by
  have hd : 0 < r / Real.sqrt (1 + r ^ 2) := div_pos hr (Real.sqrt_pos.2 (by positivity))
  obtain ⟨h1, h2⟩ := cap_slab_bound hr hcap hx
  rcases le_total (rowNorm g x) (r / Real.sqrt (1 + r ^ 2)) with h | h
  · have h3 := h1 h
    rw [hfx, ← rowNorm_sq] at h3
    have h4 := abs_le_rowNorm g x i
    have h5 : rowNorm g x = 0 := by nlinarith [rowNorm_nonneg g x]
    rw [h5] at h4
    exact abs_nonpos_iff.1 h4
  · have h3 := h2 h
    rw [hfx, abs_one] at h3
    have h4 : Real.sqrt (1 - (r / Real.sqrt (1 + r ^ 2)) ^ 2) < 1 := by
      rw [Real.sqrt_lt' one_pos]
      nlinarith [pow_pos hd 2]
    linarith

/-- The operator into `E` assembled from a row system. -/
noncomputable def assemble {n : ℕ} (ω : E) (z : Fin n → E) (a : LocalDual.Rows X n) : X →L[ℝ] E :=
  a.1.smulRight ω + ∑ i, (a.2 (EuclideanSpace.single i 1)).smulRight (z i)

theorem assemble_apply {n : ℕ} (ω : E) (z : Fin n → E) (a : LocalDual.Rows X n) (x : X) :
    assemble ω z a x = a.1 x • ω + ∑ i, a.2 (EuclideanSpace.single i 1) x • z i := by
  unfold assemble
  rw [_root_.add_apply, _root_.sum_apply]
  rfl

theorem continuous_assemble {n : ℕ} (ω : E) (z : Fin n → E) :
    Continuous (assemble (X := X) ω z) := by
  have h : ∀ w : E, Continuous fun f : X →L[ℝ] ℝ => f.smulRight w := fun w =>
    ((ContinuousLinearMap.smulRightL ℝ X E).flip w).continuous
  unfold assemble
  refine ((h ω).comp continuous_fst).add (continuous_finsetSum _ fun i _ => (h (z i)).comp ?_)
  exact continuous_snd.clm_apply continuous_const

theorem mkRows_snd_single {n : ℕ} (f : X →L[ℝ] ℝ) (g : Fin n → (X →L[ℝ] ℝ)) (i : Fin n) :
    (mkRows f g).2 (EuclideanSpace.single i 1) = g i := by
  refine ContinuousLinearMap.ext fun x => ?_
  rw [mkRows_snd_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · intro h; exact absurd (Finset.mem_univ i) h

/-! ### The return step, scalar part -/

/-- Absorbing the quadratic error in the second-order expansion. -/
theorem return_scalar {c A V L s δ k : ℝ} (hc : 1 / 2 ≤ c) (hc1 : c ≤ 1) (hA : 0 ≤ A)
    (hV : 0 ≤ V) (hAs : A ≤ s * V) (hδ : 0 < δ) (hk : 16 * δ = k)
    (hsmall : (s + 2 * δ) ^ 2 * V ≤ k / 2)
    (hL : L ≤ c + A / (2 * c) + 2 * δ * V) (h : c ^ 2 + A + k * V ≤ 1) : L ≤ 1 := by
  have hc0 : 0 < c := by linarith
  set D := A / (2 * c) + 2 * δ * V with hD
  have hD0 : 0 ≤ D := by positivity
  have h1 : A / (2 * c) ≤ A := div_le_self hA (by linarith)
  have hDs : D ≤ (s + 2 * δ) * V := by rw [hD]; nlinarith
  have h2 : D ^ 2 ≤ k / 2 * V := by
    calc D ^ 2 ≤ ((s + 2 * δ) * V) ^ 2 := pow_le_pow_left₀ hD0 hDs 2
      _ = (s + 2 * δ) ^ 2 * V * V := by ring
      _ ≤ k / 2 * V := mul_le_mul_of_nonneg_right hsmall hV
  have h3 : 2 * c * D = A + 4 * c * δ * V := by rw [hD]; field_simp; ring
  have h4 : 4 * c * δ * V ≤ k / 4 * V := by
    refine mul_le_mul_of_nonneg_right ?_ hV
    nlinarith
  have h5 : (c + D) ^ 2 ≤ 1 := by
    have : 0 ≤ k * V := mul_nonneg (by linarith) hV
    nlinarith
  have h6 : c + D ≤ 1 := by nlinarith
  linarith

/-! ### The contact step -/

set_option maxHeartbeats 1600000 in
/-- **Local step.** If the image of the ball of `X` under `T₁` touches the unit ball of
`u ↦ ‖Λ u‖` at `± ω` with a quadratic margin, and this norm has a second-order expansion at
`ω`, then `Λ ∘ T₁` is a limit of finite-rank norm-attaining operators, provided the capped row
systems that factor through `T₁` are limits of attaining ones. -/
theorem mem_closure_of_contact [FiniteDimensional ℝ E] (T₁ : X →L[ℝ] E) (Λ : E →L[ℝ] F)
    {ω ν : E} {κ : ℝ} {S : E →L[ℝ] E}
    (hω : ⟪ν, ω⟫ = 1) (hN : ‖Λ ω‖ = 1) (hν : ν ∈ dualBall Λ) (hκ : 0 < κ)
    (hq : ∀ x, ‖x‖ ≤ 1 → ‖Λ (T₁ x)‖ ≤ 1 - κ * ‖T₁ x - ⟪ν, T₁ x⟫ • ω‖ ^ 2)
    (hcl : ω ∈ closure (T₁ '' closedBall 0 1))
    (hexp : ∀ δ : ℝ, 0 < δ → ∃ r : ℝ, 0 < r ∧ ∀ a : E, ‖a‖ ≤ r →
      |‖Λ (ω + a)‖ - 1 - ⟪ν, a⟫ - 1 / 2 * ⟪S a, a⟫| ≤ δ * ‖a‖ ^ 2)
    (hrows : ∀ (n : ℕ) (φ : E →L[ℝ] ℝ) (p : Fin n → E →L[ℝ] ℝ) (r : ℝ), 0 < r →
      LocalDual.Cap r (mkRows (φ.comp T₁) fun i => (p i).comp T₁) →
      mkRows (φ.comp T₁) (fun i => (p i).comp T₁) ∈ closure (LocalDual.Attaining r)) :
    Λ.comp T₁ ∈ closure {R : X →L[ℝ] F | IsFiniteRank R ∧ AttainsNorm R} := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  let P : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - (innerSL ℝ ν).smulRight ω
  have hP : ∀ u, P u = u - ⟪ν, u⟫ • ω := fun _ => rfl
  have hνP : ∀ u, ⟪ν, P u⟫ = 0 := fun u => by
    rw [hP, inner_sub_right, real_inner_smul_right, hω, mul_one, sub_self]
  have hPP : ∀ u, P (P u) = P u := fun u => by rw [hP (P u), hνP, zero_smul, sub_zero]
  have hdec : ∀ u, ⟪ν, u⟫ • ω + P u = u := fun u => by rw [hP]; abel
  have hQ : ∀ u, 0 ≤ ⟪S (P u), P u⟫ := fun u => form_nonneg hω hν hexp (hνP u)
  have hνabs : ∀ u, |⟪ν, u⟫| ≤ ‖Λ u‖ := by
    intro u
    rw [abs_le]
    refine ⟨?_, hν u⟩
    have := hν (-u)
    rw [inner_neg_right, map_neg, norm_neg] at this
    linarith
  -- square root of the second-order form
  let k : ℝ := κ / 2
  have hk : 0 < k := by positivity
  let B : E →L[ℝ] E :=
    (ContinuousLinearMap.adjoint P).comp ((S + k • ContinuousLinearMap.id ℝ E).comp P) +
      (innerSL ℝ ν).smulRight ν
  have hB : ∀ u, ⟪B u, u⟫ = ⟪S (P u), P u⟫ + k * ‖P u‖ ^ 2 + ⟪ν, u⟫ ^ 2 := by
    intro u
    change ⟪ContinuousLinearMap.adjoint P (S (P u) + k • P u) + ⟪ν, u⟫ • ν, u⟫ = _
    rw [inner_add_left, ContinuousLinearMap.adjoint_inner_left, inner_add_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    ring
  obtain ⟨n, p, z, hp2, hpz, hzp⟩ := exists_diagonal B (by
    intro u hu
    rw [hB]
    have h1 := hQ u
    by_cases h2 : ⟪ν, u⟫ = 0
    · have h3 : P u = u := by rw [hP, h2, zero_smul, sub_zero]
      have h4 : 0 < ‖u‖ := norm_pos_iff.2 hu
      rw [h3] at h1 ⊢
      rw [h2]; positivity
    · positivity)
  let f : X →L[ℝ] ℝ := (innerSL ℝ ν).comp T₁
  let g : Fin n → X →L[ℝ] ℝ := fun i => ((p i).comp P).comp T₁
  have hf : ∀ x, f x = ⟪ν, T₁ x⟫ := fun _ => rfl
  have hg2 : ∀ x, rowNormSq g x = ⟪S (P (T₁ x)), P (T₁ x)⟫ + k * ‖P (T₁ x)‖ ^ 2 := by
    intro x
    have h1 := hp2 (P (T₁ x))
    rw [hB, hPP, hνP] at h1
    change ∑ i, (p i (P (T₁ x))) ^ 2 = _
    rw [h1]; ring
  have hqP : ∀ x, ‖x‖ ≤ 1 → ‖Λ (T₁ x)‖ ≤ 1 - κ * ‖P (T₁ x)‖ ^ 2 := hq
  have hT1 : ∀ x, ‖x‖ ≤ 1 → ‖Λ (T₁ x)‖ ≤ 1 := fun x hx =>
    (hqP x hx).trans (by linarith [mul_nonneg hκ.le (sq_nonneg ‖P (T₁ x)‖)])
  -- the original rows satisfy a cap
  have hf1 : ‖f‖ = 1 := by
    apply le_antisymm
    · exact ContinuousLinearMap.opNorm_le_of_unit_norm zero_le_one fun x hx =>
        (hνabs (T₁ x)).trans (hT1 x hx.le)
    · have h1 : closure (T₁ '' closedBall 0 1) ⊆ {u : E | ⟪ν, u⟫ ≤ ‖f‖} := by
        refine closure_minimal ?_
          (isClosed_le (innerSL ℝ ν).continuous continuous_const)
        rintro _ ⟨x, hx, rfl⟩
        have hx' : ‖x‖ ≤ 1 := by simpa using hx
        change f x ≤ ‖f‖
        calc f x ≤ ‖f x‖ := Real.le_norm_self _
          _ ≤ ‖f‖ * ‖x‖ := f.le_opNorm x
          _ ≤ ‖f‖ * 1 := mul_le_mul_of_nonneg_left hx' (norm_nonneg _)
          _ = ‖f‖ := mul_one _
      have h2 : ⟪ν, ω⟫ ≤ ‖f‖ := h1 hcl
      rwa [hω] at h2
  obtain ⟨r₁, hr₁, hE₁⟩ := cone_expansion hexp (by positivity : 0 < κ / 8)
  have hnear : ∀ x, ‖x‖ ≤ 1 → 1 / 2 ≤ f x → ‖P (T₁ x)‖ ≤ r₁ →
      (f x) ^ 2 + rowNormSq g x ≤ 1 := by
    intro x hx hc hv
    have h1 := (abs_le.1 (hE₁ (f x) _ hc hv (hνP _))).1
    rw [hf x, hdec (T₁ x), ← hf x] at h1
    have h2 := hqP x hx
    have hc0 : 0 < f x := by linarith
    rw [hg2]
    set A := ⟪S (P (T₁ x)), P (T₁ x)⟫
    set V := ‖P (T₁ x)‖ ^ 2
    have hV : 0 ≤ V := sq_nonneg _
    have h3 : f x + A / (2 * f x) ≤ 1 - 3 / 4 * κ * V := by linarith
    have h4 := mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ 2 * f x)
    have h5 : 2 * f x * (f x + A / (2 * f x)) = 2 * f x ^ 2 + A := by field_simp
    rw [h5] at h4
    have h6 : 0 ≤ (f x - 1 / 2) * (κ * V) :=
      mul_nonneg (by linarith) (mul_nonneg hκ.le hV)
    simp only [k]
    nlinarith [sq_nonneg (f x - 1), mul_nonneg hκ.le hV]
  let μ : ℝ := min (1 / 2) (κ * r₁ ^ 2)
  have hμ : 0 < μ := lt_min (by norm_num) (by positivity)
  let M : ℝ := ∑ i, ‖g i‖
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => norm_nonneg _
  let r : ℝ := μ / (M + 1)
  have hr : 0 < r := by positivity
  have hrM : r * M ≤ μ := by
    calc r * M ≤ r * (M + 1) := mul_le_mul_of_nonneg_left (by linarith) hr.le
      _ = μ := div_mul_cancel₀ _ (by positivity)
  have hcap : LocalDual.Cap r (mkRows f g) := by
    refine cap_of_bounds hf1 (fun x hx => rowNorm_le_of_unit g hx) hr.le hrM ?_
    have key : ∀ x, ‖x‖ ≤ 1 → 0 ≤ f x →
        (f x) ^ 2 + rowNormSq g x ≤ 1 ∨ |f x| ≤ 1 - μ := by
      intro x hx hpos
      rw [abs_of_nonneg hpos]
      rcases le_total (1 / 2) (f x) with hc | hc
      · rcases le_total ‖P (T₁ x)‖ r₁ with hv | hv
        · exact Or.inl (hnear x hx hc hv)
        · right
          have h1 : f x ≤ ‖Λ (T₁ x)‖ := hν (T₁ x)
          have h2 := hqP x hx
          have h3 : κ * r₁ ^ 2 ≤ κ * ‖P (T₁ x)‖ ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr₁.le hv 2) hκ.le
          have h4 : μ ≤ κ * r₁ ^ 2 := min_le_right _ _
          linarith
      · right
        have h4 : μ ≤ 1 / 2 := min_le_left _ _
        linarith
    intro x hx
    rcases le_total 0 (f x) with h | h
    · exact key x hx h
    · have h1 := key (-x) (by rwa [norm_neg]) (by rw [map_neg]; linarith)
      rwa [map_neg, neg_sq, abs_neg, rowNormSq_neg] at h1
  have hmem : mkRows f g ∈ closure (LocalDual.Attaining r) := by
    exact hrows n (innerSL ℝ ν) (fun i => (p i).comp P) r hr hcap
  -- constants for the return step
  let s : ℝ := ‖S‖
  have hs : 0 ≤ s := norm_nonneg _
  have hAs : ∀ v : E, ⟪S v, v⟫ ≤ s * ‖v‖ ^ 2 := by
    intro v
    calc ⟪S v, v⟫ ≤ ‖S v‖ * ‖v‖ := real_inner_le_norm _ _
      _ ≤ (s * ‖v‖) * ‖v‖ := mul_le_mul_of_nonneg_right (S.le_opNorm v) (norm_nonneg _)
      _ = _ := by ring
  let δ : ℝ := k / 16
  have hδ : 0 < δ := by positivity
  obtain ⟨r₂, hr₂, hE₂⟩ := cone_expansion hexp hδ
  let c₂ : ℝ := (s + 2 * δ) ^ 2 + 1
  have hc₂ : 0 < c₂ := by positivity
  let r₃ : ℝ := min r₂ (min 1 (k / (2 * c₂)))
  have hr₃ : 0 < r₃ := lt_min hr₂ (lt_min one_pos (by positivity))
  let Z : ℝ := ∑ i, ‖P (z i)‖
  have hZ : 0 ≤ Z := Finset.sum_nonneg fun _ _ => norm_nonneg _
  let d : ℝ := r / Real.sqrt (1 + r ^ 2)
  have hd : 0 < d := div_pos hr (Real.sqrt_pos.2 (by positivity))
  let d₁ : ℝ := min d (min (r₃ / (Z + 1)) (1 / (2 * (‖Λ‖ * Z + 1))))
  have hd₁ : 0 < d₁ := lt_min hd (lt_min (by positivity) (by positivity))
  let m : ℝ := κ * ((d₁ / 2) ^ 2 / (s + k))
  have hm : 0 < m := by positivity
  -- the assembled operators
  let Ψ : LocalDual.Rows X n → X →L[ℝ] E := assemble ω fun i => P (z i)
  have hΨ : ∀ a x, Ψ a x = a.1 x • ω +
      P (∑ i, a.2 (EuclideanSpace.single i 1) x • z i) := by
    intro a x
    simp only [Ψ]
    rw [assemble_apply, map_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => (map_smul P _ _).symm
  have hΨ0 : Ψ (mkRows f g) = T₁ := by
    refine ContinuousLinearMap.ext fun x => ?_
    rw [hΨ]
    have h1 : ∑ i, (mkRows f g).2 (EuclideanSpace.single i 1) x • z i = P (T₁ x) := by
      rw [← hpz (P (T₁ x))]
      exact Finset.sum_congr rfl fun i _ => by rw [mkRows_snd_single]; rfl
    rw [h1, hPP]
    exact hdec (T₁ x)
  have hΨc : Continuous Ψ := continuous_assemble _ _
  let Φ : LocalDual.Rows X n → X →L[ℝ] F := fun a => Λ.comp (Ψ a)
  have hΦc : Continuous Φ :=
    (ContinuousLinearMap.compL ℝ X E F Λ).continuous.comp hΨc
  let U : Set (LocalDual.Rows X n) :=
    {a | ‖Φ a - Λ.comp T₁‖ < m} ∩
      {a | ∑ i, ‖g i - a.2 (EuclideanSpace.single i 1)‖ < d₁ / 2}
  have hU : IsOpen U := by
    refine (isOpen_lt (hΦc.sub continuous_const).norm continuous_const).inter
      (isOpen_lt (continuous_finsetSum _ fun i _ => ?_) continuous_const)
    exact (continuous_const.sub (continuous_snd.clm_apply continuous_const)).norm
  have haU : mkRows f g ∈ U := by
    constructor
    · change ‖Λ.comp (Ψ (mkRows f g)) - Λ.comp T₁‖ < m
      rw [hΨ0, sub_self, norm_zero]; exact hm
    · change ∑ i, ‖g i - (mkRows f g).2 (EuclideanSpace.single i 1)‖ < d₁ / 2
      simp only [mkRows_snd_single, sub_self, norm_zero, Finset.sum_const_zero]
      positivity
  have hmem' : mkRows f g ∈ closure (U ∩ LocalDual.Attaining r) :=
    hU.inter_closure ⟨haU, hmem⟩
  have hmaps : MapsTo Φ (U ∩ LocalDual.Attaining r)
      {R : X →L[ℝ] F | IsFiniteRank R ∧ AttainsNorm R} := by
    rintro a ⟨⟨haU1, haU2⟩, hacap, x₀, hx₀, hax₀⟩
    have haU1' : ‖Φ a - Λ.comp T₁‖ < m := haU1
    let g' : Fin n → X →L[ℝ] ℝ := fun i => a.2 (EuclideanSpace.single i 1)
    have haU2' : ∑ i, ‖g i - g' i‖ < d₁ / 2 := haU2
    have ha : a = mkRows a.1 g' := eq_mkRows a
    have hcap' : LocalDual.Cap r (mkRows a.1 g') := by rw [← ha]; exact hacap
    let w : X → E := fun x => ∑ i, g' i x • z i
    have hΦx : ∀ x, Φ a x = Λ (a.1 x • ω + P (w x)) := fun x => by
      change Λ (Ψ a x) = _; rw [hΨ]
    have hw2 : ∀ x, ⟪S (P (w x)), P (w x)⟫ + k * ‖P (w x)‖ ^ 2 ≤ rowNormSq g' x := by
      intro x
      have h1 := hp2 (w x)
      rw [hB] at h1
      have h2 : ∑ i, (p i (w x)) ^ 2 = rowNormSq g' x :=
        Finset.sum_congr rfl fun i _ => by rw [hzp fun i => g' i x]
      rw [h2] at h1
      linarith [sq_nonneg ⟪ν, w x⟫]
    have hwn : ∀ x, ‖P (w x)‖ ≤ rowNorm g' x * Z := by
      intro x
      simp only [w, Z]
      rw [map_sum, Finset.mul_sum]
      refine norm_sum_le_of_le _ fun i _ => ?_
      rw [map_smul, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (abs_le_rowNorm g' x i) (norm_nonneg _)
    -- near the poles
    have hpole : ∀ x, ‖x‖ ≤ 1 → rowNorm g' x ≤ d₁ → 0 ≤ a.1 x → ‖Φ a x‖ ≤ 1 := by
      intro x hx hρ hpos
      have hρ0 := rowNorm_nonneg g' x
      rw [hΦx]
      rcases le_total (1 / 2) (a.1 x) with hc | hc
      · have hc1 : a.1 x ≤ 1 := by
          calc a.1 x ≤ ‖a.1 x‖ := Real.le_norm_self _
            _ ≤ ‖a.1‖ * ‖x‖ := a.1.le_opNorm x
            _ ≤ 1 := by rw [hacap.1, one_mul]; exact hx
        have hv3 : ‖P (w x)‖ ≤ r₃ := by
          have h1 : d₁ ≤ r₃ / (Z + 1) := (min_le_right _ _).trans (min_le_left _ _)
          calc ‖P (w x)‖ ≤ rowNorm g' x * Z := hwn x
            _ ≤ r₃ / (Z + 1) * (Z + 1) :=
                mul_le_mul (hρ.trans h1) (by linarith) hZ (by positivity)
            _ = r₃ := div_mul_cancel₀ _ (by positivity)
        have h1 := (abs_le.1 (hE₂ (a.1 x) _ hc (hv3.trans (min_le_left _ _)) (hνP _))).2
        have h2 : (a.1 x) ^ 2 + rowNormSq g' x ≤ 1 :=
          (cap_slab_bound hr hcap' hx).1 (hρ.trans (min_le_left _ _))
        have hV : ‖P (w x)‖ ^ 2 ≤ k / (2 * c₂) := by
          have h3 : r₃ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
          have h4 : r₃ ≤ k / (2 * c₂) := (min_le_right _ _).trans (min_le_right _ _)
          calc ‖P (w x)‖ ^ 2 ≤ r₃ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hv3 2
            _ ≤ r₃ := by nlinarith
            _ ≤ _ := h4
        refine return_scalar (c := a.1 x) (A := ⟪S (P (w x)), P (w x)⟫)
          (V := ‖P (w x)‖ ^ 2) (s := s) (δ := δ) (k := k) hc hc1 (hQ _) (sq_nonneg _) (hAs _)
          hδ (by simp only [δ]; ring) ?_ (by linarith) (by linarith [hw2 x])
        calc (s + 2 * δ) ^ 2 * ‖P (w x)‖ ^ 2 ≤ c₂ * (k / (2 * c₂)) :=
              mul_le_mul (by simp only [c₂]; linarith) hV (sq_nonneg _) hc₂.le
          _ = k / 2 := by field_simp
      · have h1 : d₁ ≤ 1 / (2 * (‖Λ‖ * Z + 1)) := (min_le_right _ _).trans (min_le_right _ _)
        have h2 : ‖Λ (P (w x))‖ ≤ 1 / 2 := by
          calc ‖Λ (P (w x))‖ ≤ ‖Λ‖ * (rowNorm g' x * Z) :=
                (Λ.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hwn x) (norm_nonneg _))
            _ = rowNorm g' x * (‖Λ‖ * Z) := by ring
            _ ≤ 1 / (2 * (‖Λ‖ * Z + 1)) * (‖Λ‖ * Z + 1) :=
                mul_le_mul (hρ.trans h1) (by linarith) (by positivity) (by positivity)
            _ = 1 / 2 := by field_simp
        rw [map_add, map_smul]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, hN, mul_one, Real.norm_of_nonneg hpos]
        linarith
    have hball : ∀ x, ‖x‖ ≤ 1 → ‖Φ a x‖ ≤ 1 := by
      intro x hx
      rcases le_total (rowNorm g' x) d₁ with hρ | hρ
      · rcases le_total 0 (a.1 x) with hpos | hneg
        · exact hpole x hx hρ hpos
        · have h1 := hpole (-x) (by rwa [norm_neg]) (by rwa [rowNorm_neg])
            (by rw [map_neg]; linarith)
          rwa [map_neg, norm_neg] at h1
      · -- away from the poles the original operator has a margin
        have h1 : d₁ / 2 ≤ rowNorm g x := by
          have h2 := rowNorm_sub_le g' g x
          have h3 : rowNorm (fun i => g' i - g i) x ≤ ∑ i, ‖g' i - g i‖ :=
            rowNorm_le_of_unit (fun i => g' i - g i) hx
          have h4 : ∑ i, ‖g' i - g i‖ = ∑ i, ‖g i - g' i‖ :=
            Finset.sum_congr rfl fun i _ => norm_sub_rev _ _
          linarith
        have h2 : (d₁ / 2) ^ 2 ≤ (s + k) * ‖P (T₁ x)‖ ^ 2 := by
          calc (d₁ / 2) ^ 2 ≤ rowNorm g x ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
            _ = rowNormSq g x := rowNorm_sq g x
            _ ≤ _ := by rw [hg2]; linarith [hAs (P (T₁ x))]
        have h3 : (d₁ / 2) ^ 2 / (s + k) ≤ ‖P (T₁ x)‖ ^ 2 := by
          rw [div_le_iff₀ (by positivity)]; linarith
        have h4 : m ≤ κ * ‖P (T₁ x)‖ ^ 2 := mul_le_mul_of_nonneg_left h3 hκ.le
        have h5 : ‖(Φ a - Λ.comp T₁) x‖ ≤ m := by
          calc _ ≤ ‖Φ a - Λ.comp T₁‖ * ‖x‖ := (Φ a - Λ.comp T₁).le_opNorm x
            _ ≤ m * 1 := mul_le_mul haU1'.le hx (norm_nonneg _) hm.le
            _ = m := mul_one m
        have h6 : Φ a x = Λ (T₁ x) + (Φ a - Λ.comp T₁) x := by
          change _ = Λ (T₁ x) + (Φ a x - Λ (T₁ x)); abel
        rw [h6]
        linarith [norm_add_le (Λ (T₁ x)) ((Φ a - Λ.comp T₁) x), hqP x hx]
    refine ⟨?_, x₀, hx₀, ?_⟩
    · have h1 : LinearMap.range (Φ a : X →ₗ[ℝ] F) ≤ LinearMap.range (Λ : E →ₗ[ℝ] F) := by
        rintro _ ⟨x, rfl⟩
        exact ⟨Ψ a x, rfl⟩
      exact Submodule.finiteDimensional_of_le h1
    · have hz0 : w x₀ = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [rows_eq_zero_of_attaining hr hcap' hx₀ hax₀ i, zero_smul]
      have hval : ‖Φ a x₀‖ = 1 := by
        rw [hΦx, hz0, map_zero, add_zero, hax₀, one_smul, hN]
      refine le_antisymm ?_ ?_
      · calc ‖Φ a x₀‖ ≤ ‖Φ a‖ * ‖x₀‖ := (Φ a).le_opNorm x₀
          _ ≤ ‖Φ a‖ * 1 := mul_le_mul_of_nonneg_left hx₀ (norm_nonneg _)
          _ = _ := mul_one _
      · rw [hval]
        exact ContinuousLinearMap.opNorm_le_of_unit_norm zero_le_one fun x hx => hball x hx.le
  have hfin := map_mem_closure hΦc hmem' hmaps
  have hΦ0 : Φ (mkRows f g) = Λ.comp T₁ := by
    change Λ.comp (Ψ (mkRows f g)) = _; rw [hΨ0]
  rwa [hΦ0] at hfin

/-! ### Scaling and the reduction through a Euclidean space -/

theorem zero_mem_target : (0 : X →L[ℝ] F) ∈ {R : X →L[ℝ] F | IsFiniteRank R ∧ AttainsNorm R} := by
  constructor
  · change FiniteDimensional ℝ (LinearMap.range ((0 : X →L[ℝ] F) : X →ₗ[ℝ] F))
    have h : LinearMap.range ((0 : X →L[ℝ] F) : X →ₗ[ℝ] F) = ⊥ := by
      rw [eq_bot_iff]; rintro _ ⟨x, rfl⟩; exact Submodule.zero_mem _
    rw [h]; infer_instance
  · exact ⟨0, by simp, by simp⟩

theorem smul_mem_target {R : X →L[ℝ] F} (hR : IsFiniteRank R ∧ AttainsNorm R) (c : ℝ) :
    IsFiniteRank (c • R) ∧ AttainsNorm (c • R) := by
  obtain ⟨h1, x, hx, h2⟩ := hR
  constructor
  · have h3 : LinearMap.range ((c • R : X →L[ℝ] F) : X →ₗ[ℝ] F) ≤
        LinearMap.range (R : X →ₗ[ℝ] F) := by
      rintro _ ⟨y, rfl⟩
      exact ⟨c • y, by change R (c • y) = c • R y; rw [map_smul]⟩
    have : FiniteDimensional ℝ (LinearMap.range (R : X →ₗ[ℝ] F)) := h1
    exact Submodule.finiteDimensional_of_le h3
  · refine ⟨x, hx, ?_⟩
    change ‖c • R x‖ = _
    rw [norm_smul, norm_smul, h2]

theorem smul_mem_closure {R : X →L[ℝ] F}
    (hR : R ∈ closure {R : X →L[ℝ] F | IsFiniteRank R ∧ AttainsNorm R}) (c : ℝ) :
    c • R ∈ closure {R : X →L[ℝ] F | IsFiniteRank R ∧ AttainsNorm R} :=
  map_mem_closure (continuous_const_smul c) hR fun _ h => smul_mem_target h c

/-- **Range reduction, normalised form.** -/
theorem mem_closure_of_norm_eq_one [FiniteDimensional ℝ E] (T₀ : X →L[ℝ] E) (Λ : E →L[ℝ] F)
    (h1 : ‖Λ.comp T₀‖ = 1)
    (hrows : ∀ (n : ℕ) (φ : E →L[ℝ] ℝ) (p : Fin n → E →L[ℝ] ℝ) (r : ℝ), 0 < r →
      LocalDual.Cap r (mkRows (φ.comp T₀) fun i => (p i).comp T₀) →
      mkRows (φ.comp T₀) (fun i => (p i).comp T₀) ∈ closure (LocalDual.Attaining r)) :
    Λ.comp T₀ ∈ closure {R : X →L[ℝ] F | IsFiniteRank R ∧ AttainsNorm R} := by
  let _ : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  have : ProperSpace E := FiniteDimensional.proper_real E
  let K : Set E := closure (T₀ '' closedBall 0 1)
  have hbd : Bornology.IsBounded (T₀ '' closedBall 0 1) :=
    T₀.lipschitzWith.isBounded_image isBounded_closedBall
  have hK : IsCompact K := hbd.isCompact_closure
  have hconv : Convex ℝ K :=
    ((convex_closedBall (0 : X) 1).linear_image (T₀ : X →ₗ[ℝ] E)).closure
  have hsub : ∀ x : X, ‖x‖ ≤ 1 → T₀ x ∈ K := fun x hx =>
    subset_closure ⟨x, by simpa using hx, rfl⟩
  have hle : ∀ u ∈ K, ‖Λ u‖ ≤ 1 := by
    intro u hu
    have h2 : K ⊆ {u : E | ‖Λ u‖ ≤ 1} := by
      refine closure_minimal ?_ (isClosed_le Λ.continuous.norm continuous_const)
      rintro _ ⟨x, hx, rfl⟩
      have hx' : ‖x‖ ≤ 1 := by simpa using hx
      calc ‖(Λ.comp T₀) x‖ ≤ ‖Λ.comp T₀‖ * ‖x‖ := (Λ.comp T₀).le_opNorm x
        _ ≤ 1 := by rw [h1, one_mul]; exact hx'
    exact h2 hu
  obtain ⟨y₀, hy₀, hmax⟩ := hK.exists_isMaxOn ⟨T₀ 0, hsub 0 (by simp)⟩
    Λ.continuous.norm.continuousOn
  have hy₀1 : ‖Λ y₀‖ = 1 := by
    refine le_antisymm (hle _ hy₀) ?_
    rw [← h1]
    exact ContinuousLinearMap.opNorm_le_of_unit_norm (norm_nonneg _) fun x hx =>
      isMaxOn_iff.1 hmax _ (hsub x hx.le)
  rw [← closure_closure, Metric.mem_closure_iff]
  intro ε hε
  let C : ℝ := ‖Λ‖ * ‖T₀‖ + 1
  have hC : 0 < C := by positivity
  obtain ⟨G, ω, ν, y, κ, S, hG, hκ, hy, hGy, hω, hN, hν, hq, hexp⟩ :=
    ContactMap.exists_contact_map Λ hK hconv hle hy₀ hy₀1 (div_pos hε (mul_pos two_pos hC))
  refine ⟨Λ.comp (G.comp T₀), ?_, ?_⟩
  · let P : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - (innerSL ℝ ν).smulRight ω
    let a : ℝ := ‖P.comp G‖ ^ 2 + 1
    have ha : 0 < a := by positivity
    have hPω : P ω = 0 := by
      change ω - ⟪ν, ω⟫ • ω = 0; rw [hω, one_smul, sub_self]
    have hpos : ∀ x, ‖x‖ ≤ 1 → 0 ≤ ⟪ν, G (T₀ x)⟫ →
        ‖Λ (G (T₀ x))‖ ≤ 1 - κ / a * ‖P (G (T₀ x))‖ ^ 2 := by
      intro x hx h2
      refine (hq _ (hsub x hx) h2).trans ?_
      have h3 : P (G (T₀ x)) = (P.comp G) (T₀ x - y) := by
        change _ = P (G (T₀ x - y)); rw [map_sub, hGy, map_sub, hPω, sub_zero]
      have h4 : ‖P (G (T₀ x))‖ ^ 2 ≤ a * ‖T₀ x - y‖ ^ 2 := by
        rw [h3]
        calc _ ≤ (‖P.comp G‖ * ‖T₀ x - y‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) ((P.comp G).le_opNorm _) 2
          _ ≤ _ := by rw [mul_pow]; nlinarith [sq_nonneg ‖T₀ x - y‖]
      have h5 : κ / a * ‖P (G (T₀ x))‖ ^ 2 ≤ κ * ‖T₀ x - y‖ ^ 2 := by
        calc _ ≤ κ / a * (a * ‖T₀ x - y‖ ^ 2) :=
              mul_le_mul_of_nonneg_left h4 (by positivity)
          _ = _ := by field_simp
      linarith
    refine mem_closure_of_contact (G.comp T₀) Λ hω hN hν (div_pos hκ ha) ?_ ?_ hexp ?_
    · intro x hx
      change ‖Λ (G (T₀ x))‖ ≤ 1 - κ / a * ‖P (G (T₀ x))‖ ^ 2
      rcases le_total 0 ⟪ν, G (T₀ x)⟫ with h2 | h2
      · exact hpos x hx h2
      · have h3 := hpos (-x) (by rwa [norm_neg])
          (by rw [map_neg, map_neg, inner_neg_right]; linarith)
        simpa only [map_neg, norm_neg] using h3
    · rw [← hGy]
      have h2 : MapsTo G (T₀ '' closedBall 0 1) ((G.comp T₀) '' closedBall 0 1) := by
        rintro _ ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩
      exact map_mem_closure G.continuous hy h2
    · intro n φ p r hr hcap
      exact hrows n (φ.comp G) (fun i => (p i).comp G) r hr hcap
  · rw [dist_eq_norm]
    have h2 : ‖Λ.comp T₀ - Λ.comp (G.comp T₀)‖ ≤ ‖Λ‖ * (ε / (2 * C) * ‖T₀‖) := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
      change ‖Λ (T₀ x) - Λ (G (T₀ x))‖ ≤ _
      rw [← map_sub]
      calc _ ≤ ‖Λ‖ * ‖T₀ x - G (T₀ x)‖ := Λ.le_opNorm _
        _ ≤ ‖Λ‖ * (ε / (2 * C) * (‖T₀‖ * ‖x‖)) := by
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            rw [norm_sub_rev]
            exact (hG _).trans (mul_le_mul_of_nonneg_left (T₀.le_opNorm x) (by positivity))
        _ = _ := by ring
    calc _ ≤ ‖Λ‖ * (ε / (2 * C) * ‖T₀‖) := h2
      _ = ε / (2 * C) * (‖Λ‖ * ‖T₀‖) := by ring
      _ ≤ ε / (2 * C) * C :=
          mul_le_mul_of_nonneg_left (by simp only [C]; linarith) (by positivity)
      _ = ε / 2 := by field_simp
      _ < ε := by linarith

/-- **Range reduction through a Euclidean space.** -/
theorem mem_closure_comp [FiniteDimensional ℝ E] (T₀ : X →L[ℝ] E) (Λ : E →L[ℝ] F)
    (hrows : ∀ (n : ℕ) (φ : E →L[ℝ] ℝ) (p : Fin n → E →L[ℝ] ℝ) (r : ℝ), 0 < r →
      LocalDual.Cap r (mkRows (φ.comp T₀) fun i => (p i).comp T₀) →
      mkRows (φ.comp T₀) (fun i => (p i).comp T₀) ∈ closure (LocalDual.Attaining r)) :
    Λ.comp T₀ ∈ closure {R : X →L[ℝ] F | IsFiniteRank R ∧ AttainsNorm R} := by
  by_cases h0 : Λ.comp T₀ = 0
  · rw [h0]; exact subset_closure zero_mem_target
  have hpos : 0 < ‖Λ.comp T₀‖ := norm_pos_iff.2 h0
  have h1 : ‖(‖Λ.comp T₀‖⁻¹ • Λ).comp T₀‖ = 1 := by
    have : (‖Λ.comp T₀‖⁻¹ • Λ).comp T₀ = ‖Λ.comp T₀‖⁻¹ • Λ.comp T₀ := rfl
    rw [this, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
  have h2 := smul_mem_closure (mem_closure_of_norm_eq_one T₀ _ h1 hrows) ‖Λ.comp T₀‖
  have h3 : ‖Λ.comp T₀‖ • (‖Λ.comp T₀‖⁻¹ • Λ).comp T₀ = Λ.comp T₀ := by
    have : (‖Λ.comp T₀‖⁻¹ • Λ).comp T₀ = ‖Λ.comp T₀‖⁻¹ • Λ.comp T₀ := rfl
    rw [this, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
  rwa [h3] at h2

/-- **Range reduction.** Let `W` be a norm-dense subspace of `X*` such that every capped row
system with entries in `W` is a limit of attaining row systems. Then every finite-rank operator
from `X` to any real normed space is an operator-norm limit of finite-rank norm-attaining
operators. -/
theorem mem_closure_attainsNorm_of_dense_rows (W : Submodule ℝ (X →L[ℝ] ℝ))
    (hW : ∀ (f : X →L[ℝ] ℝ) (ε : ℝ), 0 < ε → ∃ g ∈ W, ‖f - g‖ < ε)
    (hrows : ∀ (n : ℕ) (f : X →L[ℝ] ℝ) (g : Fin n → X →L[ℝ] ℝ) (r : ℝ), 0 < r → f ∈ W →
      (∀ i, g i ∈ W) → LocalDual.Cap r (mkRows f g) →
      mkRows f g ∈ closure (LocalDual.Attaining r))
    (T : X →L[ℝ] F) (hT : IsFiniteRank T) :
    T ∈ closure {R : X →L[ℝ] F | IsFiniteRank R ∧ AttainsNorm R} := by
  let V : Submodule ℝ F := LinearMap.range (T : X →ₗ[ℝ] F)
  have : FiniteDimensional ℝ V := hT
  let k := Module.finrank ℝ V
  let e : V ≃L[ℝ] EuclideanSpace ℝ (Fin k) := toEuclidean
  let Λ : EuclideanSpace ℝ (Fin k) →L[ℝ] F := V.subtypeL.comp (e.symm : _ →L[ℝ] V)
  let T₀ : X →L[ℝ] EuclideanSpace ℝ (Fin k) :=
    (e : V →L[ℝ] _).comp (T.codRestrict V fun x => ⟨x, rfl⟩)
  have hfac : Λ.comp T₀ = T := by
    refine ContinuousLinearMap.ext fun x => ?_
    change ((e.symm (e ⟨T x, _⟩) : V) : F) = T x
    rw [ContinuousLinearEquiv.symm_apply_apply]
  let b : Fin k → EuclideanSpace ℝ (Fin k) := fun j => EuclideanSpace.single j 1
  have hb : ∀ u : EuclideanSpace ℝ (Fin k), ∑ j, u j • b j = u := by
    intro u
    have := (EuclideanSpace.basisFun (Fin k) ℝ).sum_repr u
    simpa using this
  let t : Fin k → X →L[ℝ] ℝ := fun j => (EuclideanSpace.proj j).comp T₀
  rw [← hfac, ← closure_closure, Metric.mem_closure_iff]
  intro ε hε
  let C : ℝ := ‖Λ‖ * k + 1
  have hC : 0 < C := by positivity
  have hη : 0 < ε / (2 * C) := by positivity
  choose s hsW hs using fun j => hW (t j) _ hη
  let T₁ : X →L[ℝ] EuclideanSpace ℝ (Fin k) := ∑ j, (s j).smulRight (b j)
  have hT₁ : ∀ x, T₁ x = ∑ j, s j x • b j := fun x => by
    simp only [T₁]; rw [_root_.sum_apply]; rfl
  have hcomp : ∀ p : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ, p.comp T₁ ∈ W := by
    intro p
    have h1 : p.comp T₁ = ∑ j, p (b j) • s j := by
      refine ContinuousLinearMap.ext fun x => ?_
      change p (T₁ x) = _
      rw [hT₁, map_sum, _root_.sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul]
      change s j x * p (b j) = p (b j) * s j x
      ring
    rw [h1]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hsW j)
  refine ⟨Λ.comp T₁, mem_closure_comp T₁ Λ fun n φ p r hr hcap =>
    hrows n _ _ r hr (hcomp φ) (fun i => hcomp (p i)) hcap, ?_⟩
  rw [dist_eq_norm]
  have h1 : ‖T₀ - T₁‖ ≤ k * (ε / (2 * C)) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
    have h2 : (T₀ - T₁) x = ∑ j, (t j - s j) x • b j := by
      change T₀ x - T₁ x = _
      rw [hT₁]
      conv_lhs => rw [← hb (T₀ x)]
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => (sub_smul _ _ _).symm
    rw [h2]
    calc _ ≤ ∑ _j : Fin k, ε / (2 * C) * ‖x‖ := by
          refine norm_sum_le_of_le _ fun j _ => ?_
          have h3 : ‖b j‖ = 1 := by simp [b]
          rw [norm_smul, h3, mul_one]
          exact ((t j - s j).le_opNorm x).trans
            (mul_le_mul_of_nonneg_right (hs j).le (norm_nonneg _))
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have h2 : Λ.comp T₀ - Λ.comp T₁ = Λ.comp (T₀ - T₁) :=
    ContinuousLinearMap.ext fun x => (map_sub Λ _ _).symm
  rw [h2]
  calc _ ≤ ‖Λ‖ * ‖T₀ - T₁‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖Λ‖ * (k * (ε / (2 * C))) := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    _ = ε / (2 * C) * (‖Λ‖ * k) := by ring
    _ ≤ ε / (2 * C) * C :=
        mul_le_mul_of_nonneg_left (by simp only [C]; linarith) hη.le
    _ = ε / 2 := by field_simp
    _ < ε := by linarith

end FiniteRankC0Subspaces.RangeReduction
