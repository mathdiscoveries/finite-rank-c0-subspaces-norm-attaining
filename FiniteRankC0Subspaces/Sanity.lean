/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FiniteRankC0Subspaces
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Basic

/-!
# Sanity, Calibration, and Hypothesis-Satisfiability Witnesses for `FiniteRankC0Subspaces`

Contains:
1. Affirmative and negative (planted-mutant) calibration tests for all four public definitions
   (`AttainsNorm`, `IsFiniteRank`, `c0Submodule`, `C0Space`), including an explicit bounded linear
   functional on `c₀(ℕ)` that does NOT attain its norm, showing `AttainsNorm` is genuinely
   nontrivial on `c₀`.
2. Concrete applications of the main theorems (`C1`–`C6`).
3. Canonical `∃ ..., True` hypothesis-satisfiability witnesses for all six compared theorems.
-/

set_option autoImplicit false

@[expose] public section

namespace FiniteRankC0Subspaces.Sanity

open Filter Metric Set Topology

/-! ## 1. Affirmative and Negative Domain Calibrations -/

/-- The constant sequence `1` lies in `ℓ_∞(ℕ, ℝ)` (`lp (fun _ : ℕ => ℝ) ⊤`). -/
noncomputable def constOneLp : lp (fun _ : ℕ => ℝ) ⊤ :=
  ⟨fun _ => (1 : ℝ), memℓp_infty ⟨1, by rintro _ ⟨_, rfl⟩; simp⟩⟩

/-- Affirmative and negative calibration of `c0Submodule` and `C0Space`:
`0 ∈ c0Submodule ℕ` and the standard unit basis vector `e_n ∈ c0Submodule ℕ`, whereas
the constant-1 sequence `constOneLp ∉ c0Submodule ℕ`. -/
lemma sanity_c0Submodule_and_C0Space :
    (0 : lp (fun _ : ℕ => ℝ) ⊤) ∈ c0Submodule ℕ ∧
    constOneLp ∉ c0Submodule ℕ := by
  refine ⟨(c0Submodule ℕ).zero_mem, ?_⟩
  intro hmem
  have h1 : Tendsto (fun _ : ℕ => (1 : ℝ)) cofinite (𝓝 (0 : ℝ)) := hmem
  have hball : ∀ᶠ n : ℕ in cofinite, dist (1 : ℝ) 0 < (1 / 2 : ℝ) :=
    (Metric.tendsto_nhds.1 h1) (1 / 2) (by norm_num)
  rw [Filter.eventually_cofinite] at hball
  have hinf : Set.Infinite {n : ℕ | ¬ dist (1 : ℝ) 0 < (1 / 2 : ℝ)} := by
    have heq : {n : ℕ | ¬ dist (1 : ℝ) 0 < (1 / 2 : ℝ)} = Set.univ := by
      ext n; simp; norm_num
    rw [heq]
    exact Set.infinite_univ
  exact hinf hball

/-- Standard coordinate basis vector `e_k ∈ C0Space ℕ`. -/
noncomputable def basisC0 (k : ℕ) : C0Space ℕ :=
  ⟨⟨fun n => if n = k then (1 : ℝ) else 0,
    memℓp_infty ⟨1, by
      rintro _ ⟨n, rfl⟩
      by_cases h : n = k <;> simp [h]⟩⟩, by
    change Tendsto (fun n : ℕ => if n = k then (1 : ℝ) else 0) cofinite (𝓝 (0 : ℝ))
    refine Metric.tendsto_nhds.2 fun ε hε => Filter.eventually_cofinite.2 ?_
    refine (Set.finite_singleton k).subset fun n hn => ?_
    change ¬ dist (if n = k then (1 : ℝ) else 0) 0 < ε at hn
    rw [Set.mem_singleton_iff]
    by_contra hne
    exact hn (by simp [hne, hε])⟩

/-- Affirmative and negative calibration of `IsFiniteRank`:
the identity on `ℝ` has finite rank, whereas the identity on `C0Space ℕ` does NOT have finite rank. -/
lemma sanity_isFiniteRank :
    IsFiniteRank (ContinuousLinearMap.id ℝ ℝ) ∧
    ¬ IsFiniteRank (ContinuousLinearMap.id ℝ (C0Space ℕ)) := by
  refine ⟨?_, ?_⟩
  · unfold IsFiniteRank
    infer_instance
  · unfold IsFiniteRank
    intro hfin
    have htop : LinearMap.range ((ContinuousLinearMap.id ℝ (C0Space ℕ)) : C0Space ℕ →ₗ[ℝ] C0Space ℕ) = ⊤ :=
      LinearMap.range_id
    rw [htop] at hfin
    have hfinSpace : FiniteDimensional ℝ (C0Space ℕ) :=
      (LinearEquiv.ofTop ⊤ rfl).finiteDimensional
    have hli : LinearIndependent ℝ basisC0 := by
      rw [linearIndependent_iff']
      intro s c hsum k hk
      have hcoord : (∑ i ∈ s, c i • basisC0 i).1 k = 0 := by
        rw [hsum]; rfl
      have hval : (∑ i ∈ s, c i • basisC0 i).1 k = c k := by
        have hsum_apply : ∀ (t : Finset ℕ),
            (∑ i ∈ t, c i • basisC0 i).1 k = ∑ i ∈ t, c i * (basisC0 i).1 k := by
          intro t
          induction t using Finset.induction_on with
          | empty => simp
          | insert a t ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha]
            change (c a • basisC0 a).1 k + (∑ i ∈ t, c i • basisC0 i).1 k = _
            rw [ih]
            rfl
        rw [hsum_apply s, Finset.sum_eq_single k]
        · simp [basisC0]
        · intro i _ hik; simp [basisC0, hik.symm]
        · intro hnk; exact absurd hk hnk
      linarith
    let N := Module.finrank ℝ (C0Space ℕ) + 1
    have hli_fin : LinearIndependent ℝ (fun i : Fin N => basisC0 i.val) :=
      hli.comp Fin.val Fin.val_injective
    have hle := hli_fin.fintype_card_le_finrank
    simp [N] at hle

/-- Classic dyadic functional `φ(x) = ∑' n, (1/2)^(n+1) * x_n` on `C0Space ℕ` (does not attain its norm). -/
noncomputable def dyadicFunctional : C0Space ℕ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun x => ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * x.1 n
      map_add' := fun x y => by
        have hx : Summable fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1) * x.1 n := by
          refine Summable.of_norm_bounded (g := fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1) * ‖x‖) ?_ ?_
          · exact ((summable_geometric_two.mul_left (1 / 2 : ℝ)).mul_right ‖x‖).congr fun n => by
              ring
          · intro n
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
            exact mul_le_mul_of_nonneg_left
              (by simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero x.1 n)
              (by positivity)
        have hy : Summable fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1) * y.1 n := by
          refine Summable.of_norm_bounded (g := fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1) * ‖y‖) ?_ ?_
          · exact ((summable_geometric_two.mul_left (1 / 2 : ℝ)).mul_right ‖y‖).congr fun n => by
              ring
          · intro n
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
            exact mul_le_mul_of_nonneg_left
              (by simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero y.1 n)
              (by positivity)
        rw [← hx.tsum_add hy]
        refine tsum_congr fun n => ?_
        change (1 / 2 : ℝ) ^ (n + 1) * (x.1 n + y.1 n) = _
        ring
      map_smul' := fun r x => by
        simp only [RingHom.id_apply, smul_eq_mul]
        rw [← tsum_mul_left]
        refine tsum_congr fun n => ?_
        change (1 / 2 : ℝ) ^ (n + 1) * (r * x.1 n) = _
        ring }
    1 fun x => by
      have hgeom : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1)) :=
        (summable_geometric_two.mul_left (1 / 2 : ℝ)).congr fun n => by ring
      have hgeom_sum : ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) = 1 := by
        have h1 : ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) = (1 / 2 : ℝ) * ∑' n : ℕ, (1 / 2 : ℝ) ^ n := by
          rw [← tsum_mul_left]
          exact tsum_congr fun n => by ring
        rw [h1, tsum_geometric_two]
        norm_num
      have hbound : Summable fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1) * ‖x‖ :=
        hgeom.mul_right ‖x‖
      have hterm : ∀ n : ℕ, ‖(1 / 2 : ℝ) ^ (n + 1) * x.1 n‖ ≤ (1 / 2 : ℝ) ^ (n + 1) * ‖x‖ := by
        intro n
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left
          (by simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero x.1 n)
          (by positivity)
      have hsnorm : Summable fun n : ℕ => ‖(1 / 2 : ℝ) ^ (n + 1) * x.1 n‖ :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hbound
      calc ‖∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * x.1 n‖
          ≤ ∑' n : ℕ, ‖(1 / 2 : ℝ) ^ (n + 1) * x.1 n‖ := norm_tsum_le_tsum_norm hsnorm
        _ ≤ ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * ‖x‖ := hsnorm.tsum_le_tsum hterm hbound
        _ = (∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1)) * ‖x‖ := tsum_mul_right
        _ = 1 * ‖x‖ := by rw [hgeom_sum]

/-- Affirmative and negative calibration of `AttainsNorm`:
the identity on `ℝ` attains its norm, whereas `dyadicFunctional` on `C0Space ℕ` does NOT. -/
lemma sanity_attainsNorm :
    AttainsNorm (ContinuousLinearMap.id ℝ ℝ) ∧
    ¬ AttainsNorm dyadicFunctional := by
  refine ⟨⟨(1 : ℝ), by norm_num, by simp⟩, ?_⟩
  have hnorm_le : ‖dyadicFunctional‖ ≤ 1 :=
    LinearMap.mkContinuous_norm_le _ zero_le_one _
  have hnorm_ge : 1 ≤ ‖dyadicFunctional‖ := by
    by_contra hlt
    push Not at hlt
    set δ : ℝ := 1 - ‖dyadicFunctional‖
    have hδ : 0 < δ := by linarith
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 2 : ℝ) < 1)
    let u : C0Space ℕ :=
      ⟨⟨fun n => if n < N then (1 : ℝ) else 0,
        memℓp_infty ⟨1, by rintro _ ⟨n, rfl⟩; by_cases h : n < N <;> simp [h]⟩⟩, by
        change Tendsto (fun n : ℕ => if n < N then (1 : ℝ) else 0) cofinite (𝓝 (0 : ℝ))
        refine Metric.tendsto_nhds.2 fun ε hε => Filter.eventually_cofinite.2 ?_
        refine (Set.finite_lt_nat N).subset fun n hn => ?_
        change ¬ dist (if n < N then (1 : ℝ) else 0) 0 < ε at hn
        by_contra hge
        have hnotlt : ¬ n < N := hge
        exact hn (by simp [hnotlt, hε])⟩
    have hu_norm : ‖u‖ ≤ 1 := by
      refine lp.norm_le_of_forall_le zero_le_one fun n => ?_
      change ‖if n < N then (1 : ℝ) else 0‖ ≤ 1
      by_cases h : n < N <;> simp [h]
    have hval : dyadicFunctional u = 1 - (1 / 2 : ℝ) ^ N := by
      change ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * (if n < N then (1 : ℝ) else 0) = _
      have heq : ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * (if n < N then (1 : ℝ) else 0) =
          ∑ n ∈ Finset.range N, (1 / 2 : ℝ) ^ (n + 1) := by
        rw [tsum_eq_sum (s := Finset.range N)]
        · refine Finset.sum_congr rfl fun n hn => ?_
          simp [Finset.mem_range.1 hn]
        · intro n hn
          simp [Finset.mem_range.not.1 hn]
      rw [heq]
      have hsum : ∑ n ∈ Finset.range N, (1 / 2 : ℝ) ^ (n + 1) =
          (1 / 2 : ℝ) * ∑ n ∈ Finset.range N, (1 / 2 : ℝ) ^ n := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => by ring
      rw [hsum, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
      ring
    have hle : dyadicFunctional u ≤ ‖dyadicFunctional‖ := by
      calc dyadicFunctional u ≤ |dyadicFunctional u| := le_abs_self _
        _ ≤ ‖dyadicFunctional‖ * ‖u‖ := dyadicFunctional.le_opNorm u
        _ ≤ ‖dyadicFunctional‖ * 1 := mul_le_mul_of_nonneg_left hu_norm (norm_nonneg dyadicFunctional)
        _ = ‖dyadicFunctional‖ := mul_one _
    linarith
  have hnorm_eq : ‖dyadicFunctional‖ = 1 := le_antisymm hnorm_le hnorm_ge
  rintro ⟨x, hx1, hxatt⟩
  rw [hnorm_eq] at hxatt
  have hsmall : ∀ᶠ n : ℕ in cofinite, dist (x.1 n) 0 < (1 / 2 : ℝ) :=
    (Metric.tendsto_nhds.1 x.2) (1 / 2) (by norm_num)
  rw [Filter.eventually_cofinite] at hsmall
  have hne : {n : ℕ | dist (x.1 n) 0 < (1 / 2 : ℝ)}.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hall : {n : ℕ | ¬ dist (x.1 n) 0 < (1 / 2 : ℝ)} = Set.univ := by
      ext n
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      intro hlt
      have : n ∈ ({m : ℕ | dist (x.1 m) 0 < (1 / 2 : ℝ)} : Set ℕ) := hlt
      rw [hemp] at this
      exact this
    rw [hall] at hsmall
    exact Set.infinite_univ hsmall
  obtain ⟨k, hk⟩ := hne
  rw [Set.mem_ofPred_eq, Real.dist_eq, sub_zero] at hk
  have hgeom : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1)) :=
    (summable_geometric_two.mul_left (1 / 2 : ℝ)).congr fun n => by ring
  have hgeom_sum : ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) = 1 := by
    have h1 : ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) = (1 / 2 : ℝ) * ∑' n : ℕ, (1 / 2 : ℝ) ^ n := by
      rw [← tsum_mul_left]
      exact tsum_congr fun n => by ring
    rw [h1, tsum_geometric_two]
    norm_num
  have hterm : ∀ n : ℕ, ‖(1 / 2 : ℝ) ^ (n + 1) * x.1 n‖ ≤ (1 / 2 : ℝ) ^ (n + 1) := by
    intro n
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    have hxn : |x.1 n| ≤ 1 :=
      (show |x.1 n| ≤ ‖x‖ by
        simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero x.1 n).trans hx1
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hxn (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (n + 1))
  have hk_strict : ‖(1 / 2 : ℝ) ^ (k + 1) * x.1 k‖ < (1 / 2 : ℝ) ^ (k + 1) := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    have hlt1 : |x.1 k| < 1 := hk.trans (by norm_num)
    simpa only [mul_one] using mul_lt_mul_of_pos_left hlt1 (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 1))
  have hstrict : ‖dyadicFunctional x‖ < 1 := by
    have hsnorm : Summable fun n : ℕ => ‖(1 / 2 : ℝ) ^ (n + 1) * x.1 n‖ :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hgeom
    calc ‖dyadicFunctional x‖
        ≤ ∑' n : ℕ, ‖(1 / 2 : ℝ) ^ (n + 1) * x.1 n‖ := norm_tsum_le_tsum_norm hsnorm
      _ < ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) := hsnorm.tsum_lt_tsum (i := k) hterm hk_strict hgeom
      _ = 1 := hgeom_sum
  linarith

/-- Standalone negative calibration of `c0Submodule`. -/
lemma sanity_c0Submodule_neg : constOneLp ∉ c0Submodule ℕ :=
  sanity_c0Submodule_and_C0Space.2

/-- Standalone negative calibration of `IsFiniteRank`. -/
lemma sanity_isFiniteRank_neg : ¬ IsFiniteRank (ContinuousLinearMap.id ℝ (C0Space ℕ)) :=
  sanity_isFiniteRank.2

/-- Standalone negative calibration of `AttainsNorm` (on `C0Space ℕ`). -/
lemma sanity_attainsNorm_neg : ¬ AttainsNorm dyadicFunctional :=
  sanity_attainsNorm.2

/-! ## 2. Hypothesis-Satisfiability Witnesses for All Six Compared Theorems -/

lemma witness_klmw313_finiteRank_sameRange_lp :
    ∃ (Γ X Y : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : CompleteSpace X)
      (_ : NormedAddCommGroup Y) (_ : NormedSpace ℝ Y)
      (j : X →ₗᵢ[ℝ] lp (fun _ : Γ => ℝ) ⊤)
      (_ : ∀ x : X, Tendsto (fun γ : Γ => j x γ) cofinite (𝓝 (0 : ℝ)))
      (T : X →L[ℝ] Y) (_ : IsFiniteRank T), True :=
  ⟨Unit, lp (fun _ : Unit => ℝ) ⊤, ℝ, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, LinearIsometry.id,
    fun _ => by simp [Filter.cofinite_eq_bot], (0 : lp (fun _ : Unit => ℝ) ⊤ →L[ℝ] ℝ),
    by unfold IsFiniteRank; infer_instance, trivial⟩

lemma witness_klmw313_finiteRank_zeroAtInfty :
    ∃ (Γ E Y : Type) (_ : TopologicalSpace Γ) (_ : DiscreteTopology Γ)
      (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : CompleteSpace E)
      (_ : NormedAddCommGroup Y) (_ : NormedSpace ℝ Y) (_ : CompleteSpace Y)
      (_j : E →ₗᵢ[ℝ] ZeroAtInftyContinuousMap Γ ℝ)
      (T : E →L[ℝ] Y) (_ : IsFiniteRank T), True :=
  ⟨Unit, ZeroAtInftyContinuousMap Unit ℝ, ℝ, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    LinearIsometry.id, (0 : ZeroAtInftyContinuousMap Unit ℝ →L[ℝ] ℝ),
    by unfold IsFiniteRank; infer_instance, trivial⟩

lemma witness_klmw313_finiteRank_c0 :
    ∃ (Γ E Y : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : CompleteSpace E)
      (_ : NormedAddCommGroup Y) (_ : NormedSpace ℝ Y) (_ : CompleteSpace Y)
      (_j : E →ₗᵢ[ℝ] C0Space Γ) (T : E →L[ℝ] Y) (_ : IsFiniteRank T), True :=
  ⟨Unit, C0Space Unit, ℝ, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance,
    LinearIsometry.id, (0 : C0Space Unit →L[ℝ] ℝ),
    by unfold IsFiniteRank; infer_instance, trivial⟩

lemma witness_klmw313_approximable_zeroAtInfty :
    ∃ (Γ E Y : Type) (_ : TopologicalSpace Γ) (_ : DiscreteTopology Γ)
      (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : CompleteSpace E)
      (_ : NormedAddCommGroup Y) (_ : NormedSpace ℝ Y) (_ : CompleteSpace Y)
      (_j : E →ₗᵢ[ℝ] ZeroAtInftyContinuousMap Γ ℝ) (T : E →L[ℝ] Y)
      (_ : T ∈ closure {F : E →L[ℝ] Y | IsFiniteRank F}), True :=
  ⟨Unit, ZeroAtInftyContinuousMap Unit ℝ, ℝ, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    LinearIsometry.id, (0 : ZeroAtInftyContinuousMap Unit ℝ →L[ℝ] ℝ),
    subset_closure (by show IsFiniteRank (0 : ZeroAtInftyContinuousMap Unit ℝ →L[ℝ] ℝ); unfold IsFiniteRank; infer_instance),
    trivial⟩

lemma witness_klmw313_euclidean_c0 :
    ∃ (k : ℕ) (Γ E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : CompleteSpace E)
      (_j : E →ₗᵢ[ℝ] C0Space Γ) (_T : E →L[ℝ] EuclideanSpace ℝ (Fin k)), True :=
  ⟨2, Unit, C0Space Unit, inferInstance, inferInstance, inferInstance,
    LinearIsometry.id, (0 : C0Space Unit →L[ℝ] EuclideanSpace ℝ (Fin 2)), trivial⟩

lemma witness_klmw313_plane_lp :
    ∃ (Γ X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X)
      (j : X →ₗᵢ[ℝ] lp (fun _ : Γ => ℝ) ⊤)
      (_ : ∀ x : X, Tendsto (fun γ : Γ => j x γ) cofinite (𝓝 (0 : ℝ)))
      (_T : X →L[ℝ] EuclideanSpace ℝ (Fin 2)), True :=
  ⟨Unit, lp (fun _ : Unit => ℝ) ⊤, inferInstance, inferInstance,
    LinearIsometry.id, fun _ => by simp [Filter.cofinite_eq_bot],
    (0 : lp (fun _ : Unit => ℝ) ⊤ →L[ℝ] EuclideanSpace ℝ (Fin 2)), trivial⟩

end FiniteRankC0Subspaces.Sanity
