/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FiniteRankC0Subspaces.LocalDual
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Row-norm helpers for finite-dimensional local dual row systems

Assembles finite families of bounded linear functionals into `LocalDual.Rows` and establishes
Euclidean row-norm bounds and slab inequalities from `LocalDual.Cap`.
-/

set_option autoImplicit false

@[expose] public section

namespace FiniteRankC0Subspaces.RowNorm

open FiniteRankC0Subspaces


noncomputable section

section WeightedFaceShrinking

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Assemble `(f, g)` into `LocalDual.Rows X n` via `t ↦ ∑ i, t i • g i`. -/
def mkRows {n : ℕ} (f : X →L[ℝ] ℝ) (g : Fin n → (X →L[ℝ] ℝ)) : LocalDual.Rows X n :=
  (f, LinearMap.mkContinuous
    { toFun := fun t => ∑ i : Fin n, t i • g i
      map_add' := fun t₁ t₂ => by
        simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r t => by
        simp only [PiLp.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, ← Finset.smul_sum] }
    (∑ i : Fin n, ‖g i‖) fun t => by
      calc ‖∑ i : Fin n, t i • g i‖
          ≤ ∑ i : Fin n, ‖t i • g i‖ := norm_sum_le _ _
        _ = ∑ i : Fin n, |t i| * ‖g i‖ := by
            refine Finset.sum_congr rfl fun i _ => by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ∑ i : Fin n, ‖t‖ * ‖g i‖ :=
            Finset.sum_le_sum fun i _ =>
              mul_le_mul_of_nonneg_right (PiLp.norm_apply_le t i) (norm_nonneg _)
        _ = (∑ i : Fin n, ‖g i‖) * ‖t‖ := by rw [← Finset.mul_sum, mul_comm])

@[simp]
theorem mkRows_fst {n : ℕ} (f : X →L[ℝ] ℝ) (g : Fin n → (X →L[ℝ] ℝ)) :
    (mkRows f g).1 = f := rfl

@[simp]
theorem mkRows_snd_apply {n : ℕ} (f : X →L[ℝ] ℝ) (g : Fin n → (X →L[ℝ] ℝ))
    (t : LocalDual.Coeff n) (x : X) :
    (mkRows f g).2 t x = ∑ i : Fin n, t i * g i x := by
  change (∑ i : Fin n, t i • g i) x = _
  simp [smul_eq_mul]

/-- Euclidean norm squared of the row vector `(g_1 x, …, g_n x)`. -/
def rowNormSq {n : ℕ} (g : Fin n → (X →L[ℝ] ℝ)) (x : X) : ℝ :=
  ∑ i : Fin n, (g i x) ^ 2

/-- Euclidean norm of the row vector `(g_1 x, …, g_n x)`. -/
def rowNorm {n : ℕ} (g : Fin n → (X →L[ℝ] ℝ)) (x : X) : ℝ :=
  Real.sqrt (rowNormSq g x)

theorem rowNormSq_nonneg {n : ℕ} (g : Fin n → (X →L[ℝ] ℝ)) (x : X) :
    0 ≤ rowNormSq g x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem rowNorm_nonneg {n : ℕ} (g : Fin n → (X →L[ℝ] ℝ)) (x : X) :
    0 ≤ rowNorm g x :=
  Real.sqrt_nonneg _

theorem rowNorm_sq {n : ℕ} (g : Fin n → (X →L[ℝ] ℝ)) (x : X) :
    (rowNorm g x) ^ 2 = rowNormSq g x :=
  Real.sq_sqrt (rowNormSq_nonneg g x)

theorem rowNorm_sq_eq_sum {n : ℕ} (g : Fin n → (X →L[ℝ] ℝ)) (x : X) :
    (rowNorm g x) ^ 2 = ∑ i : Fin n, (g i x) ^ 2 :=
  rowNorm_sq g x

theorem rowNorm_le_sum_abs {n : ℕ} (g : Fin n → (X →L[ℝ] ℝ)) (x : X) :
    rowNorm g x ≤ ∑ i : Fin n, |g i x| := by
  have hsq : rowNormSq g x ≤ (∑ i : Fin n, |g i x|) ^ 2 := by
    dsimp only [rowNormSq]
    have h1 : ∀ i : Fin n, (g i x) ^ 2 ≤ |g i x| * (∑ j : Fin n, |g j x|) := fun i => by
      rw [← sq_abs (g i x), sq]
      exact mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun j _ => abs_nonneg (g j x)) (Finset.mem_univ i))
        (abs_nonneg _)
    calc ∑ i : Fin n, (g i x) ^ 2
        ≤ ∑ i : Fin n, |g i x| * (∑ j : Fin n, |g j x|) := Finset.sum_le_sum fun i _ => h1 i
      _ = (∑ i : Fin n, |g i x|) ^ 2 := by rw [← Finset.sum_mul, sq]
  exact Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun _ _ => abs_nonneg _, hsq⟩

theorem abs_sum_mul_le_norm_mul_rowNorm {n : ℕ} (t : LocalDual.Coeff n)
    (g : Fin n → (X →L[ℝ] ℝ)) (x : X) :
    |∑ i : Fin n, t i * g i x| ≤ ‖t‖ * rowNorm g x := by
  have hcs : (∑ i : Fin n, t i * g i x) ^ 2 ≤
      (∑ i : Fin n, (t i) ^ 2) * (∑ i : Fin n, (g i x) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => t i) (fun i => g i x)
  have ht2 : ∑ i : Fin n, (t i) ^ 2 = ‖t‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]
  rw [ht2, ← rowNorm_sq_eq_sum g x, ← mul_pow] at hcs
  exact abs_le_of_sq_le_sq hcs (mul_nonneg (norm_nonneg t) (rowNorm_nonneg g x))

theorem opNorm_mkRows_snd_le {n : ℕ} (g : Fin n → (X →L[ℝ] ℝ)) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ x : X, ‖x‖ ≤ 1 → rowNorm g x ≤ M) :
    ‖(mkRows (0 : X →L[ℝ] ℝ) g).2‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun t => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hM (norm_nonneg t)) fun x => ?_
  by_cases hx0 : x = 0
  · subst hx0; simp
  have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx0
  let u : X := ‖x‖⁻¹ • x
  have hu : ‖u‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hxpos.le), inv_mul_cancel₀ hxpos.ne']
  have h1 : |∑ i : Fin n, t i * g i u| ≤ M * ‖t‖ := by
    calc |∑ i : Fin n, t i * g i u| ≤ ‖t‖ * rowNorm g u := abs_sum_mul_le_norm_mul_rowNorm t g u
      _ ≤ ‖t‖ * M := mul_le_mul_of_nonneg_left (hb u hu) (norm_nonneg t)
      _ = M * ‖t‖ := mul_comm _ _
  have hscale : ‖(mkRows (0 : X →L[ℝ] ℝ) g).2 t x‖ = ‖x‖ * |∑ i : Fin n, t i * g i u| := by
    rw [mkRows_snd_apply, Real.norm_eq_abs]
    have hsum : ∑ i : Fin n, t i * g i x = ‖x‖ * ∑ i : Fin n, t i * g i u := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [u, map_smul, smul_eq_mul]
      field_simp [hxpos.ne']
    rw [hsum, abs_mul, abs_of_pos hxpos]
  rw [hscale, mul_comm (M * ‖t‖) ‖x‖]
  exact mul_le_mul_of_nonneg_left h1 hxpos.le

theorem rowNorm_le_opNorm_mkRows_snd {n : ℕ} (f : X →L[ℝ] ℝ) (g : Fin n → (X →L[ℝ] ℝ))
    {x : X} (hx : ‖x‖ ≤ 1) :
    rowNorm g x ≤ ‖(mkRows f g).2‖ := by
  by_cases hv : rowNorm g x = 0
  · rw [hv]; exact norm_nonneg (mkRows f g).2
  have hv_pos : 0 < rowNorm g x := lt_of_le_of_ne (rowNorm_nonneg g x) (Ne.symm hv)
  let t : LocalDual.Coeff n := WithLp.toLp 2 fun i => g i x / rowNorm g x
  have ht_norm : ‖t‖ = 1 := by
    have hsq : ‖t‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have h1 : ∑ i : Fin n, ‖t i‖ ^ 2 = ∑ i : Fin n, (g i x) ^ 2 / (rowNorm g x) ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => by
          change |g i x / rowNorm g x| ^ 2 = _
          rw [sq_abs, div_pow]
      rw [h1, ← Finset.sum_div, ← rowNorm_sq_eq_sum g x, div_self (sq_pos_of_pos hv_pos).ne']
    exact le_antisymm (le_of_sq_le_sq (by linarith) zero_le_one)
      (le_of_sq_le_sq (by linarith) (norm_nonneg t))
  have hval : (mkRows f g).2 t x = rowNorm g x := by
    rw [mkRows_snd_apply]
    have h1 : ∑ i : Fin n, (g i x / rowNorm g x) * g i x =
        (∑ i : Fin n, (g i x) ^ 2) / rowNorm g x := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => by ring
    change ∑ i : Fin n, (g i x / rowNorm g x) * g i x = rowNorm g x
    rw [h1, ← rowNorm_sq_eq_sum g x, sq, mul_div_cancel_right₀ _ hv_pos.ne']
  calc rowNorm g x = |(mkRows f g).2 t x| := by rw [hval, abs_of_pos hv_pos]
    _ ≤ ‖(mkRows f g).2 t‖ * ‖x‖ := ((mkRows f g).2 t).le_opNorm x
    _ ≤ (‖(mkRows f g).2‖ * ‖t‖) * 1 :=
        mul_le_mul ((mkRows f g).2.le_opNorm t) hx (norm_nonneg x) (by positivity)
    _ = ‖(mkRows f g).2‖ := by rw [ht_norm, mul_one, mul_one]

/-- Slab consequence of `LocalDual.Cap r (mkRows f g)` via `LocalDual.cap_threshold`. -/
theorem cap_slab_bound {n : ℕ} {f : X →L[ℝ] ℝ} {g : Fin n → (X →L[ℝ] ℝ)} {r : ℝ}
    (hr : 0 < r) (hcap : LocalDual.Cap r (mkRows f g)) {x : X} (hx : ‖x‖ ≤ 1) :
    let d := r / Real.sqrt (1 + r ^ 2)
    (rowNorm g x ≤ d → (f x) ^ 2 + rowNormSq g x ≤ 1) ∧
    (d ≤ rowNorm g x → |f x| ≤ Real.sqrt (1 - d ^ 2)) := by
  dsimp only
  set d : ℝ := r / Real.sqrt (1 + r ^ 2)
  have hden_pos : 0 < Real.sqrt (1 + r ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hd_pos : 0 < d := div_pos hr hden_pos
  have hd2_eq : d ^ 2 * (1 + r ^ 2) = r ^ 2 := by
    dsimp only [d]
    rw [div_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + r ^ 2)]
    field_simp [(by positivity : (0 : ℝ) < 1 + r ^ 2).ne']
  have hscalar : ∀ u : ℝ, 0 ≤ u → u ≤ r → (|f x| + u * rowNorm g x) ^ 2 ≤ 1 + u ^ 2 := by
    intro u hu0 hur
    by_cases hv : rowNorm g x = 0
    · rw [hv, mul_zero, add_zero, sq_abs]
      have hfx : |f x| ≤ 1 := by
        have := f.le_opNorm x
        have hf1 : ‖f‖ = 1 := hcap.1
        rw [hf1, one_mul, Real.norm_eq_abs] at this
        exact this.trans hx
      have h1 : (f x) ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hfx
      linarith [sq_nonneg u]
    have hv_pos : 0 < rowNorm g x := lt_of_le_of_ne (rowNorm_nonneg g x) (Ne.symm hv)
    let σ : ℝ := if 0 ≤ f x then 1 else -1
    have hσ_abs : |σ| = 1 := by by_cases h : 0 ≤ f x <;> simp [σ, h]
    have hσf : σ * f x = |f x| := by
      by_cases h : 0 ≤ f x
      · simp [σ, h, abs_of_nonneg h]
      · simp [σ, h, abs_of_neg (lt_of_not_ge h)]
    let t : LocalDual.Coeff n := WithLp.toLp 2 fun i => σ * u * g i x / rowNorm g x
    have ht_norm : ‖t‖ = u := by
      have hsq : ‖t‖ ^ 2 = u ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        have h1 : ∑ i : Fin n, ‖t i‖ ^ 2 =
            u ^ 2 * (∑ i : Fin n, (g i x) ^ 2) / (rowNorm g x) ^ 2 := by
          rw [Finset.mul_sum, Finset.sum_div]
          refine Finset.sum_congr rfl fun i _ => ?_
          change |σ * u * g i x / rowNorm g x| ^ 2 = _
          rw [sq_abs, div_pow, mul_pow, mul_pow]
          have hσ2 : σ ^ 2 = 1 := by rw [← sq_abs, hσ_abs, one_pow]
          rw [hσ2, one_mul]
        rw [h1, ← rowNorm_sq_eq_sum g x, mul_div_cancel_right₀ _ (sq_pos_of_pos hv_pos).ne']
      exact le_antisymm (le_of_sq_le_sq hsq.le hu0) (le_of_sq_le_sq hsq.ge (norm_nonneg t))
    have hval : σ * (f + (mkRows f g).2 t) x = |f x| + u * rowNorm g x := by
      change σ * (f x + (mkRows f g).2 t x) = _
      rw [mkRows_snd_apply, mul_add, hσf, Finset.mul_sum]
      congr 1
      have hσ2 : σ * σ = 1 := by rw [← sq, ← sq_abs, hσ_abs, one_pow]
      have h1 : ∑ i : Fin n, σ * ((σ * u * g i x / rowNorm g x) * g i x) =
          u * (∑ i : Fin n, (g i x) ^ 2) / rowNorm g x := by
        rw [Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => by
          have : σ * (σ * u * g i x / rowNorm g x * g i x) =
              (σ * σ) * (u * (g i x) ^ 2 / rowNorm g x) := by ring
          rw [this, hσ2, one_mul]
      change ∑ i : Fin n, σ * ((σ * u * g i x / rowNorm g x) * g i x) = _
      rw [h1, ← rowNorm_sq_eq_sum g x, sq, mul_div_assoc, mul_div_cancel_right₀ _ hv_pos.ne']
    have hle : |f x| + u * rowNorm g x ≤ ‖f + (mkRows f g).2 t‖ := by
      calc |f x| + u * rowNorm g x = |σ * (f + (mkRows f g).2 t) x| := by
            rw [hval, abs_of_nonneg (add_nonneg (abs_nonneg (f x)) (mul_nonneg hu0 (rowNorm_nonneg g x)))]
        _ = |(f + (mkRows f g).2 t) x| := by rw [abs_mul, hσ_abs, one_mul]
        _ ≤ ‖f + (mkRows f g).2 t‖ * ‖x‖ := (f + (mkRows f g).2 t).le_opNorm x
        _ ≤ ‖f + (mkRows f g).2 t‖ * 1 := mul_le_mul_of_nonneg_left hx (norm_nonneg _)
        _ = ‖f + (mkRows f g).2 t‖ := mul_one _
    have hcap_t := hcap.2 t (by rw [ht_norm]; exact hur)
    rw [ht_norm] at hcap_t
    exact (pow_le_pow_left₀ (by positivity) hle 2).trans hcap_t
  refine ⟨fun hle => ?_, fun hge => ?_⟩
  · have h1 := LocalDual.cap_threshold (abs_nonneg (f x)) hr (rowNorm_nonneg g x) le_rfl
      (by
        have hsq : (rowNorm g x) ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ (rowNorm_nonneg g x) hle 2
        calc (rowNorm g x) ^ 2 * (1 + r ^ 2) ≤ d ^ 2 * (1 + r ^ 2) :=
              mul_le_mul_of_nonneg_right hsq (by positivity)
          _ = r ^ 2 := hd2_eq)
      hscalar
    rwa [sq_abs, rowNorm_sq] at h1
  · have h1 := LocalDual.cap_threshold (abs_nonneg (f x)) hr hd_pos.le hge hd2_eq.le hscalar
    exact Real.le_sqrt_of_sq_le (by linarith [sq_abs (f x)])

/-- Row vector `(g_1 x, …, g_n x)` as an element of `EuclideanSpace ℝ (Fin n)`. -/
def rowVec {n : ℕ} (g : Fin n → (X →L[ℝ] ℝ)) (x : X) : LocalDual.Coeff n :=
  WithLp.toLp 2 fun i => g i x

theorem norm_rowVec {n : ℕ} (g : Fin n → (X →L[ℝ] ℝ)) (x : X) :
    ‖rowVec g x‖ = rowNorm g x := by
  have hsq : ‖rowVec g x‖ ^ 2 = (rowNorm g x) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, rowNorm_sq]
    refine Finset.sum_congr rfl fun i _ => ?_
    change |g i x| ^ 2 = (g i x) ^ 2
    exact sq_abs _
  exact le_antisymm (le_of_sq_le_sq hsq.le (rowNorm_nonneg g x))
    (le_of_sq_le_sq hsq.ge (norm_nonneg _))

theorem rowNorm_sub_le {n : ℕ} (u v : Fin n → (X →L[ℝ] ℝ)) (x : X) :
    rowNorm u x - rowNorm v x ≤ rowNorm (fun i => u i - v i) x := by
  have h1 : ‖rowVec u x‖ - ‖rowVec v x‖ ≤ ‖rowVec u x - rowVec v x‖ :=
    norm_sub_norm_le _ _
  have hsub : rowVec u x - rowVec v x = rowVec (fun i => u i - v i) x := by
    ext i; rfl
  rwa [hsub, norm_rowVec, norm_rowVec, norm_rowVec] at h1

theorem rowNorm_add_le {n : ℕ} (u v : Fin n → (X →L[ℝ] ℝ)) (x : X) :
    rowNorm (fun i => u i + v i) x ≤ rowNorm u x + rowNorm v x := by
  have h1 : ‖rowVec u x + rowVec v x‖ ≤ ‖rowVec u x‖ + ‖rowVec v x‖ :=
    norm_add_le _ _
  have hadd : rowVec u x + rowVec v x = rowVec (fun i => u i + v i) x := by
    ext i; rfl
  rwa [hadd, norm_rowVec, norm_rowVec, norm_rowVec] at h1

theorem rowNorm_smul {n : ℕ} (c : ℝ) (g : Fin n → (X →L[ℝ] ℝ)) (x : X) :
    rowNorm (fun i => c • g i) x = |c| * rowNorm g x := by
  have heq : rowVec (fun i => c • g i) x = c • rowVec g x := by
    ext i; rfl
  rw [← norm_rowVec, heq, norm_smul, Real.norm_eq_abs, norm_rowVec]

theorem rowNorm_le_sqrt_card_mul {n : ℕ} (u : Fin n → (X →L[ℝ] ℝ)) {M : ℝ} (hM : 0 ≤ M)
    (hu : ∀ i : Fin n, ‖u i‖ ≤ M) {x : X} (hx : ‖x‖ ≤ 1) :
    rowNorm u x ≤ Real.sqrt n * M := by
  have hsq : rowNormSq u x ≤ (Real.sqrt n * M) ^ 2 := by
    dsimp only [rowNormSq]
    have h1 : ∀ i : Fin n, (u i x) ^ 2 ≤ M ^ 2 := fun i => by
      have hux : |u i x| ≤ M := by
        calc |u i x| ≤ ‖u i‖ * ‖x‖ := (u i).le_opNorm x
          _ ≤ M * 1 := mul_le_mul (hu i) hx (norm_nonneg x) hM
          _ = M := mul_one M
      rw [← sq_abs (u i x)]
      exact pow_le_pow_left₀ (abs_nonneg _) hux 2
    calc ∑ i : Fin n, (u i x) ^ 2
        ≤ ∑ _i : Fin n, M ^ 2 := Finset.sum_le_sum fun i _ => h1 i
      _ = (n : ℝ) * M ^ 2 := by simp
      _ = (Real.sqrt n * M) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  exact Real.sqrt_le_iff.2 ⟨by positivity, hsq⟩

end WeightedFaceShrinking

end

end FiniteRankC0Subspaces.RowNorm
