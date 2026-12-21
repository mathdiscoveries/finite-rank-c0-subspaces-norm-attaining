/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FiniteRankC0Subspaces.AngularPrices
public import FiniteRankC0Subspaces.Brouwer
public import FiniteRankC0Subspaces.C0Splitting
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Topology.Compactness.Compact

/-!
# Simultaneous Angular Prices and Mesh Limit (the core construction)

Given a closed subspace `X` of `c_0(Γ)` (via a linear isometry `j : X →ₗᵢ[ℝ] lp (fun _ => ℝ) ⊤`
whose coordinates vanish along `cofinite`), a line `L(u) = R + u • g` on `[-1, 1]` with endpoint
norms `< 2`, and parameters `0 < δ < 1`, `e > 0`, this module constructs a finite-dimensional
subspace `V : Submodule ℝ (X →L[ℝ] ℝ)` and a continuous curve `p : ℝ → (X →L[ℝ] ℝ)` such that
on `(-1, 1)`:
- `p u ∈ V` and `‖p u‖ ≤ e`,
- `L(u) + p u` attains its norm on `closedBall (0 : X) 1`,
- for every `a : StrongDual ℝ (StrongDual ℝ X)` with `‖a‖ ≤ 1`,
  `u ↦ ‖L u + p u‖ + δ * a (p u)` is convex on `(-1, 1)`.

Simultaneous mesh minimizers are obtained via a strictly convex Euclidean tie-breaker
`ε * eucSq q`, Brouwer's fixed-point theorem (`Brouwer.brouwer_finiteDimensional`), a limit
`ε ↓ 0`, and weak*-compact global minimization combined with `C0Splitting`.
-/

@[expose] public section

namespace FiniteRankC0Subspaces.AngularMesh

open Filter Metric Set Topology
open scoped Topology
open FiniteRankC0Subspaces.AngularPrices
open FiniteRankC0Subspaces.Brouwer
open FiniteRankC0Subspaces.C0Splitting

/-! ### Part 1: Strictly convex Euclidean tie-breaker on a finite-dimensional normed space -/

/-- Squared Euclidean norm on a finite-dimensional real normed space `V` in its `finBasis`. -/
noncomputable def eucSq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (q : V) : ℝ :=
  ∑ i : Fin (Module.finrank ℝ V), ((Module.finBasis ℝ V).repr q i) ^ 2

theorem eucSq_nonneg {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (q : V) : 0 ≤ eucSq q :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem eucSq_continuous {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] : Continuous (eucSq (V := V)) := by
  unfold eucSq
  refine continuous_finsetSum _ fun i _ => ?_
  have hc : Continuous (fun q : V => ((Module.finBasis ℝ V).coord i).toContinuousLinearMap q) :=
    ((Module.finBasis ℝ V).coord i).toContinuousLinearMap.continuous
  exact hc.pow 2

theorem eucSq_midpoint_lt {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {q₁ q₂ : V} (hne : q₁ ≠ q₂) :
    eucSq ((2 : ℝ)⁻¹ • (q₁ + q₂)) < (eucSq q₁ + eucSq q₂) / 2 := by
  set b := Module.finBasis ℝ V
  have hdiff : ∃ i : Fin (Module.finrank ℝ V), b.repr q₁ i ≠ b.repr q₂ i := by
    by_contra hall
    push Not at hall
    apply hne
    apply b.repr.injective
    ext i
    exact hall i
  obtain ⟨i₀, hi₀⟩ := hdiff
  have hterm (i : Fin (Module.finrank ℝ V)) :
      (b.repr ((2 : ℝ)⁻¹ • (q₁ + q₂)) i) ^ 2 =
        ((b.repr q₁ i) ^ 2 + (b.repr q₂ i) ^ 2) / 2 - ((b.repr q₁ i - b.repr q₂ i) / 2) ^ 2 := by
    simp only [map_smul, map_add, Finsupp.coe_smul, Finsupp.coe_add, Pi.smul_apply, Pi.add_apply,
      smul_eq_mul]
    ring
  have hsum : eucSq ((2 : ℝ)⁻¹ • (q₁ + q₂)) =
      (eucSq q₁ + eucSq q₂) / 2 -
        ∑ i : Fin (Module.finrank ℝ V), ((b.repr q₁ i - b.repr q₂ i) / 2) ^ 2 := by
    unfold eucSq
    rw [← Finset.sum_add_distrib, Finset.sum_div, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => hterm i
  have hpos : 0 < ∑ i : Fin (Module.finrank ℝ V), ((b.repr q₁ i - b.repr q₂ i) / 2) ^ 2 := by
    have h1 : 0 < ((b.repr q₁ i₀ - b.repr q₂ i₀) / 2) ^ 2 :=
      sq_pos_of_ne_zero (div_ne_zero (sub_ne_zero.mpr hi₀) (by norm_num))
    have h2 : ((b.repr q₁ i₀ - b.repr q₂ i₀) / 2) ^ 2 ≤
        ∑ i : Fin (Module.finrank ℝ V), ((b.repr q₁ i - b.repr q₂ i) / 2) ^ 2 :=
      Finset.single_le_sum (f := fun i => ((b.repr q₁ i - b.repr q₂ i) / 2) ^ 2)
        (fun i _ => sq_nonneg _) (Finset.mem_univ i₀)
    linarith
  linarith

/-- Compactness of `{q : V | ‖q.1‖ ≤ r}` for any finite-dimensional subspace `V` (avoids
`closedBall` `Zero` instance clashes on `Submodule`). -/
theorem isCompact_submodule_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V : Submodule ℝ E) [FiniteDimensional ℝ V] (r : ℝ) :
    IsCompact {q : V | ‖q.1‖ ≤ r} := by
  have heq : {q : V | ‖q.1‖ ≤ r} = closedBall (0 : V) r := by
    ext q
    show ‖q.1‖ ≤ r ↔ dist q 0 ≤ r
    rw [dist_eq_norm, sub_zero]
    rfl
  rw [heq]
  exact isCompact_closedBall (0 : V) r

/-- For a compact convex nonempty `K ⊆ W` (in a finite-dimensional real normed space `W`),
a continuous linear map `ι : W →L[ℝ] (X →L[ℝ] ℝ)`, `L₀ : X →L[ℝ] ℝ`, `0 ≤ δ`, `0 < ε`, and
`v : W`, the regularized objective `q ↦ ‖L₀ + ι q‖ + δ * ‖ι q - ι v‖ + ε * eucSq q` has a unique
minimizer in `K`. -/
theorem existsUnique_reg_minimizer {X W : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (ι : W →L[ℝ] (X →L[ℝ] ℝ))
    {K : Set W} (hne : K.Nonempty) (hcomp : IsCompact K) (hconv : Convex ℝ K)
    (L₀ : X →L[ℝ] ℝ) {δ ε : ℝ} (hδ : 0 ≤ δ) (hε : 0 < ε) (v : W) :
    ∃! q₀ : W, q₀ ∈ K ∧ ∀ q ∈ K,
      ‖L₀ + ι q₀‖ + δ * ‖ι q₀ - ι v‖ + ε * eucSq q₀ ≤
        ‖L₀ + ι q‖ + δ * ‖ι q - ι v‖ + ε * eucSq q := by
  let Ψ : W → ℝ := fun q => ‖L₀ + ι q‖ + δ * ‖ι q - ι v‖ + ε * eucSq q
  have hΨ_cont : Continuous Ψ :=
    ((continuous_const.add ι.continuous).norm.add
      (continuous_const.mul (ι.continuous.sub continuous_const).norm)).add
      (continuous_const.mul eucSq_continuous)
  obtain ⟨q₀, hq₀K, hq₀min⟩ := hcomp.exists_isMinOn hne hΨ_cont.continuousOn
  refine ⟨q₀, ⟨hq₀K, fun q hq => hq₀min hq⟩, ?_⟩
  rintro q₁ ⟨hq₁K, hq₁min⟩
  by_contra hne10
  let m : W := (2 : ℝ)⁻¹ • (q₁ + q₀)
  have hmK : m ∈ K := by
    have : m = (2 : ℝ)⁻¹ • q₁ + (2 : ℝ)⁻¹ • q₀ := by dsimp only [m]; rw [smul_add]
    rw [this]
    exact hconv hq₁K hq₀K (by norm_num) (by norm_num) (by norm_num)
  have hnorm1 : ‖L₀ + ι m‖ ≤ (‖L₀ + ι q₁‖ + ‖L₀ + ι q₀‖) / 2 := by
    have hm_eq : L₀ + ι m = (2 : ℝ)⁻¹ • ((L₀ + ι q₁) + (L₀ + ι q₀)) := by
      dsimp only [m]; rw [map_smul, map_add]; module
    rw [hm_eq, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)]
    have htri := norm_add_le (L₀ + ι q₁) (L₀ + ι q₀)
    linarith
  have hnorm2 : ‖ι m - ι v‖ ≤ (‖ι q₁ - ι v‖ + ‖ι q₀ - ι v‖) / 2 := by
    have hm_eq : ι m - ι v = (2 : ℝ)⁻¹ • ((ι q₁ - ι v) + (ι q₀ - ι v)) := by
      dsimp only [m]; rw [map_smul, map_add]; module
    rw [hm_eq, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)]
    have htri := norm_add_le (ι q₁ - ι v) (ι q₀ - ι v)
    linarith
  have heuc : eucSq m < (eucSq q₁ + eucSq q₀) / 2 := eucSq_midpoint_lt hne10
  have hlt : Ψ m < (Ψ q₁ + Ψ q₀) / 2 := by
    dsimp only [Ψ]
    nlinarith [mul_le_mul_of_nonneg_left hnorm2 hδ, mul_lt_mul_of_pos_left heuc hε]
  have h1 : Ψ q₀ ≤ Ψ q₁ := hq₀min hq₁K
  have h2 : Ψ q₁ ≤ Ψ q₀ := hq₁min q₀ hq₀K
  have h3 : Ψ q₀ ≤ Ψ m := hq₀min hmK
  linarith

/-- Unique regularized best-response map `v ↦ argmin_{q ∈ K} (‖L₀ + ι q‖ + δ ‖ι q - ι v‖ + ε eucSq q)`. -/
noncomputable def regMinimizer {X W : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (ι : W →L[ℝ] (X →L[ℝ] ℝ))
    {K : Set W} (hne : K.Nonempty) (hcomp : IsCompact K) (hconv : Convex ℝ K)
    (L₀ : X →L[ℝ] ℝ) {δ ε : ℝ} (hδ : 0 ≤ δ) (hε : 0 < ε) (v : W) : W :=
  (existsUnique_reg_minimizer ι hne hcomp hconv L₀ hδ hε v).choose

theorem regMinimizer_mem {X W : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (ι : W →L[ℝ] (X →L[ℝ] ℝ))
    {K : Set W} (hne : K.Nonempty) (hcomp : IsCompact K) (hconv : Convex ℝ K)
    (L₀ : X →L[ℝ] ℝ) {δ ε : ℝ} (hδ : 0 ≤ δ) (hε : 0 < ε) (v : W) :
    regMinimizer ι hne hcomp hconv L₀ hδ hε v ∈ K :=
  (existsUnique_reg_minimizer ι hne hcomp hconv L₀ hδ hε v).choose_spec.1.1

theorem regMinimizer_le {X W : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (ι : W →L[ℝ] (X →L[ℝ] ℝ))
    {K : Set W} (hne : K.Nonempty) (hcomp : IsCompact K) (hconv : Convex ℝ K)
    (L₀ : X →L[ℝ] ℝ) {δ ε : ℝ} (hδ : 0 ≤ δ) (hε : 0 < ε) (v : W) {q : W} (hq : q ∈ K) :
    ‖L₀ + ι (regMinimizer ι hne hcomp hconv L₀ hδ hε v)‖ +
      δ * ‖ι (regMinimizer ι hne hcomp hconv L₀ hδ hε v) - ι v‖ +
      ε * eucSq (regMinimizer ι hne hcomp hconv L₀ hδ hε v) ≤
      ‖L₀ + ι q‖ + δ * ‖ι q - ι v‖ + ε * eucSq q :=
  (existsUnique_reg_minimizer ι hne hcomp hconv L₀ hδ hε v).choose_spec.1.2 q hq

theorem regMinimizer_continuous {X W : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (ι : W →L[ℝ] (X →L[ℝ] ℝ))
    {K : Set W} (hne : K.Nonempty) (hcomp : IsCompact K) (hconv : Convex ℝ K)
    (L₀ : X →L[ℝ] ℝ) {δ ε : ℝ} (hδ : 0 ≤ δ) (hε : 0 < ε) :
    Continuous (regMinimizer ι hne hcomp hconv L₀ hδ hε) := by
  rw [continuous_iff_continuousAt]
  intro v₀
  set T := regMinimizer ι hne hcomp hconv L₀ hδ hε
  by_contra hnot
  rw [ContinuousAt, Filter.tendsto_iff_forall_eventually_mem] at hnot
  push Not at hnot
  obtain ⟨U, hU_nhds, hfreq⟩ := hnot
  obtain ⟨W₀, hW_sub, hW_open, hTv₀W⟩ := _root_.mem_nhds_iff.mp hU_nhds
  let filt : Filter W := 𝓝 v₀ ⊓ 𝓟 (T ⁻¹' W₀ᶜ)
  have hfilt_ne : filt.NeBot := by
    rw [Filter.inf_principal_neBot_iff]
    intro S hS
    have hnot_ev : ∃ᶠ v in 𝓝 v₀, T v ∉ W₀ := hfreq.mono fun v hv hW => hv (hW_sub hW)
    obtain ⟨v, hvW, hvS⟩ := (hnot_ev.and_eventually hS).exists
    exact ⟨v, hvS, hvW⟩
  have hmap_le : Filter.map T filt ≤ 𝓟 (K ∩ W₀ᶜ) := by
    rw [Filter.le_principal_iff, Filter.mem_map]
    exact Filter.mem_inf_of_right (fun v hv => ⟨regMinimizer_mem ι hne hcomp hconv L₀ hδ hε v, hv⟩)
  have hKW_comp : IsCompact (K ∩ W₀ᶜ) := hcomp.inter_right hW_open.isClosed_compl
  obtain ⟨q', ⟨hq'K, hq'nW⟩, hclust⟩ := hKW_comp.exists_clusterPt hmap_le
  have hq'_min : ∀ q ∈ K,
      ‖L₀ + ι q'‖ + δ * ‖ι q' - ι v₀‖ + ε * eucSq q' ≤
        ‖L₀ + ι q‖ + δ * ‖ι q - ι v₀‖ + ε * eucSq q := by
    intro q hq
    let F : W × W → ℝ := fun p =>
      (‖L₀ + ι p.1‖ + δ * ‖ι p.1 - ι p.2‖ + ε * eucSq p.1) -
        (‖L₀ + ι q‖ + δ * ‖ι q - ι p.2‖ + ε * eucSq q)
    have hF_cont : Continuous F :=
      (((continuous_const.add (ι.continuous.comp continuous_fst)).norm.add
        (continuous_const.mul ((ι.continuous.comp continuous_fst).sub
          (ι.continuous.comp continuous_snd)).norm)).add
        (continuous_const.mul (eucSq_continuous.comp continuous_fst))).sub
        ((continuous_const.add
          (continuous_const.mul (continuous_const.sub
            (ι.continuous.comp continuous_snd)).norm)).add continuous_const)
    have hle_zero : F (q', v₀) ≤ 0 := by
      by_contra hpos
      push Not at hpos
      have hU' : F ⁻¹' Set.Ioi 0 ∈ 𝓝 (q', v₀) :=
        hF_cont.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hpos)
      rw [nhds_prod_eq, Filter.mem_prod_iff] at hU'
      obtain ⟨U₁, hU₁, U₂, hU₂, hUsub⟩ := hU'
      have hne_f : (𝓝 q' ⊓ Filter.map T filt).NeBot := hclust
      have hU₂_filt : U₂ ∈ filt := Filter.mem_inf_of_left hU₂
      have hmem : U₁ ∩ T '' U₂ ∈ 𝓝 q' ⊓ Filter.map T filt :=
        Filter.inter_mem_inf hU₁ (Filter.mem_map.mpr (Filter.mem_of_superset hU₂_filt fun v hv => ⟨v, hv, rfl⟩))
      obtain ⟨_, hq1, v, hv2, rfl⟩ := hne_f.nonempty_of_mem hmem
      have hgt : 0 < F (T v, v) := hUsub (Set.mk_mem_prod hq1 hv2)
      have hle := regMinimizer_le ι hne hcomp hconv L₀ hδ hε v hq
      dsimp only [F, T] at hgt
      linarith
    dsimp only [F] at hle_zero
    linarith
  have hq'_eq : q' = T v₀ :=
    (existsUnique_reg_minimizer ι hne hcomp hconv L₀ hδ hε v₀).choose_spec.2 q' ⟨hq'K, hq'_min⟩
  rw [hq'_eq] at hq'nW
  exact hq'nW hTv₀W

/-! ### Part 2: Weak*-compact global minimizer over `D = E⊥` -/

/-- Dual norm of `φ : X →L[ℝ] ℝ` is characterized by `∀ x, ‖x‖ ≤ 1 → φ x ≤ c`. -/
theorem dual_norm_le_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (φ : X →L[ℝ] ℝ) {c : ℝ} (hc : 0 ≤ c) :
    ‖φ‖ ≤ c ↔ ∀ x : X, ‖x‖ ≤ 1 → φ x ≤ c := by
  constructor
  · intro h x hx
    calc φ x ≤ |φ x| := le_abs_self _
      _ = ‖φ x‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖φ‖ * ‖x‖ := φ.le_opNorm x
      _ ≤ c * 1 := mul_le_mul h hx (norm_nonneg x) hc
      _ = c := mul_one c
  · intro h
    refine ContinuousLinearMap.opNorm_le_bound _ hc fun x => ?_
    by_cases hx0 : x = 0
    · simp [hx0]
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have h1 : φ ((‖x‖⁻¹) • x) ≤ c := h _ (by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hxpos.le), inv_mul_cancel₀ hxpos.ne'])
    have h2 : φ ((-(‖x‖⁻¹)) • x) ≤ c := h _ (by
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (inv_nonneg.mpr hxpos.le),
        inv_mul_cancel₀ hxpos.ne'])
    rw [map_smul, smul_eq_mul] at h1 h2
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · have := mul_le_mul_of_nonneg_left h2 hxpos.le
      have hc2 : ‖x‖ * (-‖x‖⁻¹ * φ x) = -φ x := by field_simp [hxpos.ne']
      rw [hc2] at this; linarith
    · have := mul_le_mul_of_nonneg_left h1 hxpos.le
      have hc1 : ‖x‖ * (‖x‖⁻¹ * φ x) = φ x := by field_simp [hxpos.ne']
      rw [hc1] at this; linarith

/-- Sum of two dual norms `‖L₀ + φ‖ + δ * ‖φ - v‖` is bounded by `c` iff all pairings on
`B_X × B_X` are bounded by `c`. -/
theorem dual_sum_norm_le_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (L₀ v φ : X →L[ℝ] ℝ) {δ c : ℝ} (hδ : 0 ≤ δ) :
    ‖L₀ + φ‖ + δ * ‖φ - v‖ ≤ c ↔
      ∀ x y : X, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → (L₀ + φ) x + δ * (φ - v) y ≤ c := by
  constructor
  · intro h x y hx hy
    have h1 : (L₀ + φ) x ≤ ‖L₀ + φ‖ := (dual_norm_le_iff (L₀ + φ) (norm_nonneg _)).mp le_rfl x hx
    have h2 : (φ - v) y ≤ ‖φ - v‖ := (dual_norm_le_iff (φ - v) (norm_nonneg _)).mp le_rfl y hy
    nlinarith [mul_le_mul_of_nonneg_left h2 hδ]
  · intro h
    by_contra hgt
    push Not at hgt
    set gap : ℝ := (‖L₀ + φ‖ + δ * ‖φ - v‖ - c) / (2 * (1 + δ))
    have hgap : 0 < gap := div_pos (by linarith) (by linarith)
    have hx_ex : ∃ x : X, ‖x‖ ≤ 1 ∧ ‖L₀ + φ‖ - gap < (L₀ + φ) x := by
      by_contra hno; push Not at hno
      have hle : ‖L₀ + φ‖ ≤ max (‖L₀ + φ‖ - gap) 0 :=
        (dual_norm_le_iff (L₀ + φ) (le_max_right _ _)).mpr fun x hx =>
          (hno x hx).trans (le_max_left _ _)
      rcases max_cases (‖L₀ + φ‖ - gap) 0 with ⟨hm, _⟩ | ⟨hm, _⟩
      · rw [hm] at hle; linarith
      · rw [hm] at hle
        have h0 : ‖L₀ + φ‖ = 0 := le_antisymm hle (norm_nonneg _)
        have h0' := hno 0 (by simp)
        simp [h0] at h0'; linarith
    have hy_ex : ∃ y : X, ‖y‖ ≤ 1 ∧ ‖φ - v‖ - gap < (φ - v) y := by
      by_contra hno; push Not at hno
      have hle : ‖φ - v‖ ≤ max (‖φ - v‖ - gap) 0 :=
        (dual_norm_le_iff (φ - v) (le_max_right _ _)).mpr fun y hy =>
          (hno y hy).trans (le_max_left _ _)
      rcases max_cases (‖φ - v‖ - gap) 0 with ⟨hm, _⟩ | ⟨hm, _⟩
      · rw [hm] at hle; linarith
      · rw [hm] at hle
        have h0 : ‖φ - v‖ = 0 := le_antisymm hle (norm_nonneg _)
        have h0' := hno 0 (by simp)
        simp [h0] at h0'; linarith
    obtain ⟨x, hx1, hxb⟩ := hx_ex
    obtain ⟨y, hy1, hyb⟩ := hy_ex
    have hxy := h x y hx1 hy1
    have hgap_mul : (1 + δ) * gap = (‖L₀ + φ‖ + δ * ‖φ - v‖ - c) / 2 := by
      dsimp only [gap]; field_simp [show (1 + δ) ≠ 0 by linarith]
    nlinarith [mul_le_mul_of_nonneg_left hyb.le hδ]

/-- **Existence of a global minimizer over `D = E⊥`** of `q ↦ ‖L₀ + q‖ + δ * ‖q - v‖`
(weak*-compactness of bounded sublevel sets in `WeakDual ℝ X`). -/
theorem exists_global_minimizer_on_annihilator {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (E : Submodule ℝ X) (L₀ v : X →L[ℝ] ℝ) (hv : ∀ x ∈ E, v x = 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ q₀ : X →L[ℝ] ℝ, (∀ x ∈ E, q₀ x = 0) ∧
      ∀ q : X →L[ℝ] ℝ, (∀ x ∈ E, q x = 0) →
        ‖L₀ + q₀‖ + δ * ‖q₀ - v‖ ≤ ‖L₀ + q‖ + δ * ‖q - v‖ := by
  let Dset : Set (X →L[ℝ] ℝ) := {q | ∀ x ∈ E, q x = 0}
  let Φ : (X →L[ℝ] ℝ) → ℝ := fun q => ‖L₀ + q‖ + δ * ‖q - v‖
  let m : ℝ := sInf (Φ '' Dset)
  have hbdd : BddBelow (Φ '' Dset) := ⟨0, by rintro _ ⟨q, _, rfl⟩; dsimp only [Φ]; positivity⟩
  have hneD : (Φ '' Dset).Nonempty := ⟨Φ v, v, hv, rfl⟩
  let M : ℝ := ‖v‖ + (Φ v + 1) / δ
  let B : Set (WeakDual ℝ X) := {w : WeakDual ℝ X | ‖WeakDual.toStrongDual w‖ ≤ M}
  have hB_comp : IsCompact B := weakDual_isCompact_norm_le (Y := X) M
  let S : ℕ → Set (WeakDual ℝ X) := fun n =>
    {w : WeakDual ℝ X |
      (∀ x ∈ E, WeakDual.toStrongDual w x = 0) ∧
      Φ (WeakDual.toStrongDual w) ≤ m + 1 / ((n : ℝ) + 1)}
  have hS_sub : ∀ n : ℕ, S n ⊆ B := by
    intro n w ⟨_, hΦw⟩
    show ‖WeakDual.toStrongDual w‖ ≤ M
    have hm_le : m ≤ Φ v := csInf_le hbdd ⟨v, hv, rfl⟩
    have hn_le : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    have hdist_le : δ * ‖WeakDual.toStrongDual w - v‖ ≤ Φ v + 1 := by
      have h0 : 0 ≤ ‖L₀ + WeakDual.toStrongDual w‖ := norm_nonneg _
      dsimp only [Φ] at hΦw
      linarith
    have hdiff : ‖WeakDual.toStrongDual w - v‖ ≤ (Φ v + 1) / δ :=
      (le_div_iff₀ hδ).mpr (by linarith)
    have htri : ‖WeakDual.toStrongDual w‖ ≤ ‖v‖ + ‖WeakDual.toStrongDual w - v‖ := by
      have : WeakDual.toStrongDual w = v + (WeakDual.toStrongDual w - v) := by abel
      conv_lhs => rw [this]
      exact norm_add_le _ _
    linarith
  have hS_closed : ∀ n : ℕ, IsClosed (S n) := by
    intro n
    have h1 : IsClosed {w : WeakDual ℝ X | ∀ x ∈ E, WeakDual.toStrongDual w x = 0} := by
      rw [show {w : WeakDual ℝ X | ∀ x ∈ E, WeakDual.toStrongDual w x = 0} =
          ⋂ x ∈ (E : Set X), {w : WeakDual ℝ X | WeakDual.toStrongDual w x = 0} by ext w; simp]
      exact isClosed_biInter fun x _ => isClosed_eq (WeakDual.eval_continuous x) continuous_const
    have h2 : IsClosed {w : WeakDual ℝ X | Φ (WeakDual.toStrongDual w) ≤ m + 1 / ((n : ℝ) + 1)} := by
      have heq : {w : WeakDual ℝ X | Φ (WeakDual.toStrongDual w) ≤ m + 1 / ((n : ℝ) + 1)} =
          ⋂ (x : {x : X // ‖x‖ ≤ 1}) (y : {y : X // ‖y‖ ≤ 1}),
            {w : WeakDual ℝ X |
              (L₀ + WeakDual.toStrongDual w) x.1 + δ * (WeakDual.toStrongDual w - v) y.1 ≤
                m + 1 / ((n : ℝ) + 1)} := by
        ext w
        simp only [Set.mem_ofPred_eq, Set.mem_iInter, Subtype.forall, Φ]
        constructor
        · intro hw x hx y hy
          exact (dual_sum_norm_le_iff L₀ v (WeakDual.toStrongDual w) hδ.le).mp hw x y hx hy
        · intro hw
          exact (dual_sum_norm_le_iff L₀ v (WeakDual.toStrongDual w) hδ.le).mpr
            fun x y hx hy => hw x hx y hy
      rw [heq]
      refine isClosed_iInter fun x => isClosed_iInter fun y => ?_
      have hc : Continuous (fun w : WeakDual ℝ X =>
          (L₀ + WeakDual.toStrongDual w) x.1 + δ * (WeakDual.toStrongDual w - v) y.1) := by
        have h' : (fun w : WeakDual ℝ X =>
            (L₀ + WeakDual.toStrongDual w) x.1 + δ * (WeakDual.toStrongDual w - v) y.1) =
            (fun w => (L₀ x.1 + WeakDual.toStrongDual w x.1) +
              δ * (WeakDual.toStrongDual w y.1 - v y.1)) := by
          ext w; simp [add_apply, sub_apply]
        rw [h']
        exact (continuous_const.add (WeakDual.eval_continuous x.1)).add
          (continuous_const.mul ((WeakDual.eval_continuous y.1).sub continuous_const))
      exact isClosed_le hc continuous_const
    exact h1.inter h2
  have hS_ne : ∀ n : ℕ, (S n).Nonempty := by
    intro n
    have hlt : m < m + 1 / ((n : ℝ) + 1) := by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    obtain ⟨_, ⟨q, hqD, rfl⟩, hqlt⟩ := exists_lt_of_csInf_lt hneD hlt
    exact ⟨StrongDual.toWeakDual q, hqD, hqlt.le⟩
  have hS_anti : Antitone S := by
    intro a b hab w ⟨hwD, hwΦ⟩
    refine ⟨hwD, hwΦ.trans ?_⟩
    have h1 : (a : ℝ) + 1 ≤ (b : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hab 1
    have h2 : 1 / ((b : ℝ) + 1) ≤ 1 / ((a : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) h1
    linarith
  have hS_comp : ∀ n : ℕ, IsCompact (S n) := fun n => hB_comp.of_isClosed_subset (hS_closed n) (hS_sub n)
  obtain ⟨w₀, hw₀⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    S (fun n => hS_anti (Nat.le_succ n)) hS_ne (hS_comp 0) hS_closed
  rw [Set.mem_iInter] at hw₀
  refine ⟨WeakDual.toStrongDual w₀, (hw₀ 0).1, fun q hqD => ?_⟩
  have hle_m : Φ (WeakDual.toStrongDual w₀) ≤ m := by
    by_contra hgt
    push Not at hgt
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hgt)
    have hwn := (hw₀ n).2
    linarith
  exact hle_m.trans (csInf_le hbdd ⟨q, hqD, rfl⟩)

/-! ### Part 3: Uniform mesh simultaneous minimizers via Brouwer + `ε ↓ 0` -/

/-- Mesh point `t_i = -1 + 2 * i / N` for `i : Fin (N + 1)`. -/
noncomputable def meshPt (N : ℕ) (i : Fin (N + 1)) : ℝ :=
  -1 + 2 * (i.1 : ℝ) / (N : ℝ)

theorem meshPt_mem_Icc {N : ℕ} (hN : 0 < N) (i : Fin (N + 1)) :
    meshPt N i ∈ Set.Icc (-1 : ℝ) 1 := by
  unfold meshPt
  have hNp : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hi : (i.1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.le_of_lt_succ i.2
  constructor
  · have : 0 ≤ 2 * (i.1 : ℝ) / (N : ℝ) := by positivity
    linarith
  · have : 2 * (i.1 : ℝ) / (N : ℝ) ≤ 2 := (div_le_iff₀ hNp).mpr (by linarith)
    linarith

theorem meshPt_zero (N : ℕ) : meshPt N ⟨0, Nat.zero_lt_succ N⟩ = -1 := by
  simp [meshPt]

theorem meshPt_last {N : ℕ} (hN : 0 < N) : meshPt N ⟨N, Nat.lt_succ_self N⟩ = 1 := by
  have hNp : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  simp [meshPt, hNp]
  norm_num

theorem meshPt_midpoint {N : ℕ} (i : Fin (N - 1)) (hN : 2 ≤ N) :
    meshPt N ⟨i.1 + 1, by omega⟩ =
      (meshPt N ⟨i.1, by omega⟩ + meshPt N ⟨i.1 + 2, by omega⟩) / 2 := by
  unfold meshPt
  push_cast
  ring

/-- Convexity bound for the line `R + t • g` on `[-1, 1]`. -/
theorem line_norm_le_max_endpoints {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (R g : X →L[ℝ] ℝ) {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    ‖R + t • g‖ ≤ max ‖R - g‖ ‖R + g‖ := by
  have hdecomp : R + t • g = ((1 - t) / 2) • (R - g) + ((1 + t) / 2) • (R + g) := by module
  rw [hdecomp]
  have h1 : 0 ≤ (1 - t) / 2 := by linarith [ht.2]
  have h2 : 0 ≤ (1 + t) / 2 := by linarith [ht.1]
  calc ‖((1 - t) / 2) • (R - g) + ((1 + t) / 2) • (R + g)‖
      ≤ ‖((1 - t) / 2) • (R - g)‖ + ‖((1 + t) / 2) • (R + g)‖ := norm_add_le _ _
    _ = ((1 - t) / 2) * ‖R - g‖ + ((1 + t) / 2) * ‖R + g‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg h1, Real.norm_of_nonneg h2]
    _ ≤ ((1 - t) / 2) * max ‖R - g‖ ‖R + g‖ + ((1 + t) / 2) * max ‖R - g‖ ‖R + g‖ :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) h1)
          (mul_le_mul_of_nonneg_left (le_max_right _ _) h2)
    _ = max ‖R - g‖ ‖R + g‖ := by ring

/-- Neighbor average for interior mesh nodes `i : Fin (N - 1)`, with zero boundary prices. -/
noncomputable def neighborAvg {V : Type*} [AddCommGroup V] [Module ℝ V]
    {N : ℕ} (_hN : 2 ≤ N) (p : Fin (N - 1) → V) (i : Fin (N - 1)) : V :=
  let left : V := if h : 0 < i.1 then p ⟨i.1 - 1, by omega⟩ else 0
  let right : V := if h : i.1 + 1 < N - 1 then p ⟨i.1 + 1, by omega⟩ else 0
  (2 : ℝ)⁻¹ • (left + right)

theorem neighborAvg_continuous {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {N : ℕ} (hN : 2 ≤ N) (i : Fin (N - 1)) :
    Continuous (fun p : Fin (N - 1) → V => neighborAvg hN p i) := by
  unfold neighborAvg
  refine continuous_const.smul (Continuous.add ?_ ?_)
  · by_cases h : 0 < i.1
    · simp only [h, ↓reduceDIte]; exact continuous_apply _
    · simp only [h, ↓reduceDIte]; exact continuous_const
  · by_cases h : i.1 + 1 < N - 1
    · simp only [h, ↓reduceDIte]; exact continuous_apply _
    · simp only [h, ↓reduceDIte]; exact continuous_const

/-- Extend interior prices `p : Fin (N - 1) → V` by `0` at the two endpoints `0` and `N`. -/
def padBoundary {V : Type*} [Zero V] {N : ℕ} (_hN : 2 ≤ N) (p : Fin (N - 1) → V) :
    Fin (N + 1) → V :=
  fun i => if h1 : 0 < i.1 then if h2 : i.1 < N then p ⟨i.1 - 1, by omega⟩ else 0 else 0

theorem padBoundary_zero {V : Type*} [Zero V] {N : ℕ} (hN : 2 ≤ N) (p : Fin (N - 1) → V) :
    padBoundary hN p ⟨0, Nat.zero_lt_succ N⟩ = 0 := by
  simp [padBoundary]

theorem padBoundary_last {V : Type*} [Zero V] {N : ℕ} (hN : 2 ≤ N) (p : Fin (N - 1) → V) :
    padBoundary hN p ⟨N, Nat.lt_succ_self N⟩ = 0 := by
  simp [padBoundary]

theorem padBoundary_interior {V : Type*} [Zero V] {N : ℕ} (hN : 2 ≤ N) (p : Fin (N - 1) → V)
    (i : Fin (N - 1)) :
    padBoundary hN p ⟨i.1 + 1, by omega⟩ = p i := by
  have h1 : 0 < i.1 + 1 := Nat.succ_pos _
  have h2 : i.1 + 1 < N := by omega
  simp [padBoundary, h1, h2]

theorem neighborAvg_eq_padBoundary {V : Type*} [AddCommGroup V] [Module ℝ V]
    {N : ℕ} (hN : 2 ≤ N) (p : Fin (N - 1) → V) (i : Fin (N - 1)) :
    neighborAvg hN p i =
      (2 : ℝ)⁻¹ • (padBoundary hN p ⟨i.1, by omega⟩ + padBoundary hN p ⟨i.1 + 2, by omega⟩) := by
  have hL : (if h : 0 < i.1 then p ⟨i.1 - 1, by omega⟩ else 0) =
      padBoundary hN p ⟨i.1, by omega⟩ := by
    unfold padBoundary
    by_cases h : 0 < i.1
    · have h2 : i.1 < N := by omega
      simp [h, h2]
    · simp [h]
  have hR : (if h : i.1 + 1 < N - 1 then p ⟨i.1 + 1, by omega⟩ else 0) =
      padBoundary hN p ⟨i.1 + 2, by omega⟩ := by
    unfold padBoundary
    have h1 : 0 < i.1 + 2 := by omega
    by_cases h : i.1 + 1 < N - 1
    · have h2 : i.1 + 2 < N := by omega
      simp [h, h1, h2]
    · have h2 : ¬ i.1 + 2 < N := by omega
      simp [h, h1, h2]
  unfold neighborAvg
  rw [hL, hR]

/-- Brouwer fixed-point theorem specialized to `Fin m → W` with abstract `W` (keeps `isDefEq`
between `Pi.topologicalSpace` and `Pi.normedAddCommGroup` instant without unfolding `W`). -/
theorem brouwer_pi_finiteDimensional {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {m : ℕ} {K : Set (Fin m → W)}
    (hne : K.Nonempty) (hcomp : IsCompact K) (hconv : Convex ℝ K)
    {f : (Fin m → W) → (Fin m → W)} (hf : Continuous f) (hmaps : MapsTo f K K) :
    ∃ x ∈ K, f x = x :=
  brouwer_finiteDimensional hne hcomp hconv hf.continuousOn hmaps

/-- Helper providing a `Fin d`-indexed basis for any finite-dimensional real normed space
(keeps `Submodule` instance synthesis clean). -/
noncomputable def normedFinBasis (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] : Module.Basis (Fin (Module.finrank ℝ W)) ℝ W :=
  Module.finBasis ℝ W

/-- Coercivity lower bound `∃ m > 0, ∀ c : Fin d → ℝ, m * ‖c‖ ≤ ‖ι c‖` for any injective linear
map `ι : (Fin d → ℝ) →L[ℝ] E`. -/
theorem exists_coercive_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} (ι : (Fin d → ℝ) →L[ℝ] E) (hinj : Function.Injective ι) :
    ∃ m : ℝ, 0 < m ∧ ∀ c : Fin d → ℝ, m * ‖c‖ ≤ ‖ι c‖ := by
  by_cases hd : d = 0
  · subst hd
    refine ⟨1, zero_lt_one, fun c => ?_⟩
    have hc0 : c = 0 := Subsingleton.elim c 0
    rw [hc0, map_zero, norm_zero, mul_zero, norm_zero]
  · have hne : (Metric.sphere (0 : Fin d → ℝ) 1).Nonempty := by
      refine ⟨Pi.single ⟨0, Nat.pos_of_ne_zero hd⟩ (1 : ℝ), ?_⟩
      rw [mem_sphere_zero_iff_norm, Pi.norm_single, norm_one]
    have hcomp : IsCompact (Metric.sphere (0 : Fin d → ℝ) 1) := isCompact_sphere (0 : Fin d → ℝ) 1
    obtain ⟨c₀, hc₀S, hc₀min⟩ := hcomp.exists_isMinOn hne ι.continuous.norm.continuousOn
    have hm_pos : 0 < ‖ι c₀‖ := by
      refine norm_pos_iff.mpr fun h0 => ?_
      have hc₀0 : c₀ = 0 := hinj (by rw [h0, map_zero])
      rw [mem_sphere_zero_iff_norm, hc₀0, norm_zero] at hc₀S
      norm_num at hc₀S
    refine ⟨‖ι c₀‖, hm_pos, fun c => ?_⟩
    by_cases hc0 : c = 0
    · simp [hc0]
    have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc0
    have hunit : (‖c‖⁻¹ • c) ∈ Metric.sphere (0 : Fin d → ℝ) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc_pos.le),
        inv_mul_cancel₀ hc_pos.ne']
    have hle : ‖ι c₀‖ ≤ ‖ι (‖c‖⁻¹ • c)‖ := hc₀min hunit
    rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc_pos.le)] at hle
    have hmul := mul_le_mul_of_nonneg_right hle hc_pos.le
    rwa [inv_mul_eq_div, div_mul_cancel₀ _ hc_pos.ne'] at hmul

/-- Step 1 of the core construction: Brouwer fixed point on `∏ K_i` in coordinates `Fin d → ℝ` with
`ε_n = 1/(n+1)` and limit `n → ∞`, yielding `pstar : Fin (N - 1) → V` simultaneously minimizing
over each compact convex `K_i`. -/
theorem exists_mesh_local_minimizer {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (R g : X →L[ℝ] ℝ) {δ : ℝ} (hδ0 : 0 < δ)
    (V : Submodule ℝ (X →L[ℝ] ℝ)) [FiniteDimensional ℝ V]
    (N : ℕ) (hN : 2 ≤ N) :
    ∃ pstar : Fin (N - 1) → V,
      (∀ i : Fin (N - 1), ‖R + meshPt N ⟨i.1 + 1, by omega⟩ • g + (pstar i).1‖ ≤ max ‖R - g‖ ‖R + g‖) ∧
      (∀ i : Fin (N - 1), ∀ q : V,
        ‖R + meshPt N ⟨i.1 + 1, by omega⟩ • g + q.1‖ ≤ max ‖R - g‖ ‖R + g‖ →
        ‖R + meshPt N ⟨i.1 + 1, by omega⟩ • g + (pstar i).1‖ +
          δ * ‖(pstar i).1 - (neighborAvg hN pstar i).1‖ ≤
        ‖R + meshPt N ⟨i.1 + 1, by omega⟩ • g + q.1‖ +
          δ * ‖q.1 - (neighborAvg hN pstar i).1‖) := by
  let C : ℝ := max ‖R - g‖ ‖R + g‖
  have hNpos : 0 < N := by omega
  let L : ℝ → X →L[ℝ] ℝ := fun t => R + t • g
  -- Work in diamond-free coordinates `Fin d → ℝ` via a finite basis `b` of `V`
  let d : ℕ := Module.finrank ℝ V
  let b : Module.Basis (Fin d) ℝ V := normedFinBasis V
  let e : V ≃ₗ[ℝ] (Fin d → ℝ) := b.equivFun
  let ι : (Fin d → ℝ) →L[ℝ] (X →L[ℝ] ℝ) := (V.subtype.comp e.symm.toLinearMap).toContinuousLinearMap
  have hι_eq : ∀ c : Fin d → ℝ, ι c = (e.symm c).1 := fun _ => rfl
  have hι_inj : Function.Injective ι :=
    Subtype.val_injective.comp e.symm.injective
  obtain ⟨m_coerc, hm_coerc_pos, hm_coerc⟩ := exists_coercive_bound ι hι_inj
  let Ki : Fin (N - 1) → Set (Fin d → ℝ) :=
    fun i => {c : Fin d → ℝ | ‖L (meshPt N ⟨i.1 + 1, by omega⟩) + ι c‖ ≤ C}
  have hKi_ne : ∀ i : Fin (N - 1), (Ki i).Nonempty := fun i =>
    ⟨0, by
      show ‖L (meshPt N ⟨i.1 + 1, by omega⟩) + ι 0‖ ≤ C
      rw [map_zero, add_zero]
      exact line_norm_le_max_endpoints R g (meshPt_mem_Icc hNpos _)⟩
  have hKi_conv : ∀ i : Fin (N - 1), Convex ℝ (Ki i) := fun i => by
    intro c₁ hc₁ c₂ hc₂ a b ha hb hab
    set L0 : X →L[ℝ] ℝ := L (meshPt N ⟨i.1 + 1, by omega⟩)
    show ‖L0 + ι (a • c₁ + b • c₂)‖ ≤ C
    have hsplit_L : L0 + ι (a • c₁ + b • c₂) = a • (L0 + ι c₁) + b • (L0 + ι c₂) := by
      have hL0 : L0 = a • L0 + b • L0 := by rw [← add_smul, hab, one_smul]
      rw [map_add, map_smul, map_smul]
      conv_lhs => rw [hL0]
      module
    rw [hsplit_L]
    calc ‖a • (L0 + ι c₁) + b • (L0 + ι c₂)‖
        ≤ ‖a • (L0 + ι c₁)‖ + ‖b • (L0 + ι c₂)‖ := norm_add_le _ _
      _ = a * ‖L0 + ι c₁‖ + b * ‖L0 + ι c₂‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * C + b * C := add_le_add (mul_le_mul_of_nonneg_left hc₁ ha)
          (mul_le_mul_of_nonneg_left hc₂ hb)
      _ = C := by rw [← add_mul, hab, one_mul]
  have hKi_comp : ∀ i : Fin (N - 1), IsCompact (Ki i) := fun i => by
    have hcl : IsClosed (Ki i) :=
      isClosed_le (continuous_const.add ι.continuous).norm continuous_const
    have hsub : Ki i ⊆ closedBall (0 : Fin d → ℝ) ((2 * C) / m_coerc) := by
      intro c hc
      rw [mem_closedBall_zero_iff]
      have hLle : ‖L (meshPt N ⟨i.1 + 1, by omega⟩)‖ ≤ C :=
        line_norm_le_max_endpoints R g (meshPt_mem_Icc hNpos _)
      have hι_le : ‖ι c‖ ≤ 2 * C := by
        have htri : ‖ι c‖ ≤ ‖L (meshPt N ⟨i.1 + 1, by omega⟩) + ι c‖ +
            ‖L (meshPt N ⟨i.1 + 1, by omega⟩)‖ := by
          have : ι c = (L (meshPt N ⟨i.1 + 1, by omega⟩) + ι c) -
              L (meshPt N ⟨i.1 + 1, by omega⟩) := by abel
          conv_lhs => rw [this]
          exact norm_sub_le _ _
        linarith [show ‖L (meshPt N ⟨i.1 + 1, by omega⟩) + ι c‖ ≤ C from hc]
      rw [le_div_iff₀ hm_coerc_pos]
      linarith [hm_coerc c]
    exact (isCompact_closedBall (0 : Fin d → ℝ) _).of_isClosed_subset hcl hsub
  let Kprod : Set (Fin (N - 1) → (Fin d → ℝ)) := Set.univ.pi Ki
  have hKp_ne : Kprod.Nonempty := ⟨fun _ => 0, fun i _ => by
    show ‖L (meshPt N ⟨i.1 + 1, by omega⟩) + ι 0‖ ≤ C
    rw [map_zero, add_zero]
    exact line_norm_le_max_endpoints R g (meshPt_mem_Icc hNpos _)⟩
  have hKp_comp : IsCompact Kprod := isCompact_univ_pi hKi_comp
  have hKp_conv : Convex ℝ Kprod := convex_pi fun i _ => hKi_conv i
  have hfp : ∀ n : ℕ, ∃ c : Fin (N - 1) → (Fin d → ℝ), c ∈ Kprod ∧
      ∀ i : Fin (N - 1), ∀ q ∈ Ki i,
        ‖L (meshPt N ⟨i.1 + 1, by omega⟩) + ι (c i)‖ + δ * ‖ι (c i) - ι (neighborAvg hN c i)‖ +
          (1 / ((n : ℝ) + 1)) * eucSq (c i) ≤
        ‖L (meshPt N ⟨i.1 + 1, by omega⟩) + ι q‖ + δ * ‖ι q - ι (neighborAvg hN c i)‖ +
          (1 / ((n : ℝ) + 1)) * eucSq q := by
    intro n
    have hεn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    let F : (Fin (N - 1) → (Fin d → ℝ)) → (Fin (N - 1) → (Fin d → ℝ)) := fun c i =>
      regMinimizer ι (hKi_ne i) (hKi_comp i) (hKi_conv i)
        (L (meshPt N ⟨i.1 + 1, by omega⟩)) hδ0.le hεn (neighborAvg hN c i)
    have hF_cont : Continuous F :=
      continuous_pi fun i =>
        (regMinimizer_continuous ι (hKi_ne i) (hKi_comp i) (hKi_conv i)
          (L (meshPt N ⟨i.1 + 1, by omega⟩)) hδ0.le hεn).comp (neighborAvg_continuous hN i)
    have hF_maps : MapsTo F Kprod Kprod :=
      fun c _ i _ => regMinimizer_mem ι (hKi_ne i) (hKi_comp i) (hKi_conv i)
        (L (meshPt N ⟨i.1 + 1, by omega⟩)) hδ0.le hεn (neighborAvg hN c i)
    obtain ⟨c, hcK, hFc⟩ := brouwer_pi_finiteDimensional hKp_ne hKp_comp hKp_conv hF_cont hF_maps
    refine ⟨c, hcK, fun i q hq => ?_⟩
    have hci : c i = F c i := (congrFun hFc i).symm
    rw [hci]
    exact regMinimizer_le ι (hKi_ne i) (hKi_comp i) (hKi_conv i)
      (L (meshPt N ⟨i.1 + 1, by omega⟩)) hδ0.le hεn (neighborAvg hN c i) hq
  choose cseq hcseq_mem hcseq_min using hfp
  obtain ⟨cstar, hcstar_mem, hclust⟩ :=
    hKp_comp.exists_clusterPt (f := Filter.map cseq atTop)
      (le_principal_iff.mpr (Filter.eventually_map.mpr (Eventually.of_forall hcseq_mem)))
  have hcstar_local : ∀ i : Fin (N - 1), ∀ q ∈ Ki i,
      ‖L (meshPt N ⟨i.1 + 1, by omega⟩) + ι (cstar i)‖ + δ * ‖ι (cstar i) - ι (neighborAvg hN cstar i)‖ ≤
      ‖L (meshPt N ⟨i.1 + 1, by omega⟩) + ι q‖ + δ * ‖ι q - ι (neighborAvg hN cstar i)‖ := by
    intro i q hq
    by_contra hgt
    push Not at hgt
    let G : (Fin (N - 1) → (Fin d → ℝ)) → ℝ := fun c =>
      (‖L (meshPt N ⟨i.1 + 1, by omega⟩) + ι (c i)‖ + δ * ‖ι (c i) - ι (neighborAvg hN c i)‖) -
      (‖L (meshPt N ⟨i.1 + 1, by omega⟩) + ι q‖ + δ * ‖ι q - ι (neighborAvg hN c i)‖)
    have hG_cont : Continuous G :=
      ((continuous_const.add (ι.continuous.comp (continuous_apply i))).norm.add
        (continuous_const.mul ((ι.continuous.comp (continuous_apply i)).sub
          (ι.continuous.comp (neighborAvg_continuous hN i))).norm)).sub
        (continuous_const.add
          (continuous_const.mul (continuous_const.sub
            (ι.continuous.comp (neighborAvg_continuous hN i))).norm))
    set gap : ℝ := G cstar
    have hgap : 0 < gap := by dsimp only [gap, G]; linarith
    have hU : G ⁻¹' Set.Ioi (gap / 2) ∈ 𝓝 cstar :=
      hG_cont.continuousAt.preimage_mem_nhds (Ioi_mem_nhds (by linarith))
    obtain ⟨n₀, hn₀⟩ := exists_nat_gt (2 * (eucSq q + 1) / gap)
    have hne_f : (𝓝 cstar ⊓ Filter.map cseq atTop).NeBot := hclust
    have hmem : (G ⁻¹' Set.Ioi (gap / 2)) ∩ cseq '' Set.Ici n₀ ∈
        𝓝 cstar ⊓ Filter.map cseq atTop :=
      Filter.inter_mem_inf hU (Filter.mem_map.mpr
        (Filter.mem_of_superset (Filter.Ici_mem_atTop n₀) fun n hn => ⟨n, hn, rfl⟩))
    obtain ⟨_, hGn, n, hn, rfl⟩ := hne_f.nonempty_of_mem hmem
    have hmin := hcseq_min n i q hq
    have h1 : 0 ≤ (1 / ((n : ℝ) + 1)) * eucSq (cseq n i) :=
      mul_nonneg (by positivity) (eucSq_nonneg _)
    have h2 : (1 / ((n : ℝ) + 1)) * eucSq q < gap / 2 := by
      have hn1 : (n₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hpos_n : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hgt_n : 2 * (eucSq q + 1) / gap < (n : ℝ) + 1 := by linarith
      have hmul : 2 * (eucSq q + 1) < ((n : ℝ) + 1) * gap := (div_lt_iff₀ hgap).mp hgt_n
      have heuc_nn : 0 ≤ eucSq q := eucSq_nonneg q
      rw [one_div, inv_mul_lt_iff₀ hpos_n]
      linarith
    have hGn' : gap / 2 < G (cseq n) := hGn
    dsimp only [G] at hGn'
    linarith
  -- Transfer `cstar : Fin (N - 1) → (Fin d → ℝ)` back to `pstar : Fin (N - 1) → V`
  let pstar : Fin (N - 1) → V := fun i => e.symm (cstar i)
  have havg_eq : ∀ i : Fin (N - 1), (neighborAvg hN pstar i).1 = ι (neighborAvg hN cstar i) := by
    intro i
    rw [hι_eq]
    congr 1
    unfold neighborAvg
    dsimp only
    rw [map_smul, map_add]
    congr 1
    apply congrArg₂ (· + ·)
    · split_ifs <;> simp [pstar]
    · split_ifs <;> simp [pstar]
  refine ⟨pstar, fun i => hcstar_mem i (Set.mem_univ _), fun i q hq => ?_⟩
  have heq_q : ι (e q) = q.1 := by rw [hι_eq, LinearEquiv.symm_apply_apply]
  have hloc := hcstar_local i (e q) (by show ‖L (meshPt N ⟨i.1 + 1, by omega⟩) + ι (e q)‖ ≤ C; rw [heq_q]; exact hq)
  rw [havg_eq i, ← heq_q]
  exact hloc

/-- **Simultaneous mesh minimizers (the core construction) for fixed `E`, `J`, `V`, and mesh size `N ≥ 2`:**
produces `p : Fin (N + 1) → V` with `p 0 = p N = 0`, norm bound `‖L(t_i) + p_i‖ ≤ C`,
small price `‖p_i‖ ≤ e`, second-difference bound `(6)`, and bidual normers at distance `≤ δ` from
`E` at every interior node. -/
theorem exists_mesh_solution {Γ X : Type*} [DecidableEq Γ]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (j : X →ₗᵢ[ℝ] lp (fun _ : Γ => ℝ) ⊤)
    (hj : ∀ x : X, Tendsto (fun γ : Γ => j x γ) cofinite (𝓝 (0 : ℝ)))
    (R g : X →L[ℝ] ℝ) (hC : max ‖R - g‖ ‖R + g‖ < 2)
    {δ e : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (he : 0 < e)
    (E : Submodule ℝ X) [FiniteDimensional ℝ E]
    (hsplit : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ p : X →L[ℝ] ℝ,
      (∀ x ∈ E, p x = 0) → ‖p‖ ≤ 4 →
      ‖R + t • g‖ + ‖p‖ - (1 - δ) * e ≤ ‖R + t • g + p‖)
    (J : Finset Γ) (hJ : ∀ e₀ ∈ E, ‖e₀‖ ≤ 2 → ∀ γ : Γ, γ ∉ J → |j e₀ γ| ≤ (1 - δ) / 2)
    (V : Submodule ℝ (X →L[ℝ] ℝ)) [FiniteDimensional ℝ V]
    (hV_ann : ∀ q : V, ∀ x ∈ E, q.1 x = 0)
    (hV_mem : ∀ q : X →L[ℝ] ℝ, (∀ x ∈ E, q x = 0) →
      q ∈ Submodule.span ℝ (({R, g} : Set (X →L[ℝ] ℝ)) ∪ Set.image (coordDual j) (J : Set Γ)) →
      q ∈ V)
    (N : ℕ) (hN : 2 ≤ N) :
    ∃ p : Fin (N + 1) → V,
      p ⟨0, Nat.zero_lt_succ N⟩ = 0 ∧
      p ⟨N, Nat.lt_succ_self N⟩ = 0 ∧
      (∀ i : Fin (N + 1), ‖R + meshPt N i • g + (p i).1‖ ≤ max ‖R - g‖ ‖R + g‖) ∧
      (∀ i : Fin (N + 1), ‖(p i).1‖ ≤ e) ∧
      (∀ i : Fin (N - 1),
        δ * ‖((p ⟨i.1 + 2, by omega⟩).1 - (p ⟨i.1 + 1, by omega⟩).1) -
              ((p ⟨i.1 + 1, by omega⟩).1 - (p ⟨i.1, by omega⟩).1)‖ ≤
          (‖R + meshPt N ⟨i.1 + 2, by omega⟩ • g + (p ⟨i.1 + 2, by omega⟩).1‖ -
            ‖R + meshPt N ⟨i.1 + 1, by omega⟩ • g + (p ⟨i.1 + 1, by omega⟩).1‖) -
          (‖R + meshPt N ⟨i.1 + 1, by omega⟩ • g + (p ⟨i.1 + 1, by omega⟩).1‖ -
            ‖R + meshPt N ⟨i.1, by omega⟩ • g + (p ⟨i.1, by omega⟩).1‖)) ∧
      (∀ i : Fin (N - 1), ∃ (z : StrongDual ℝ (StrongDual ℝ X)) (e₀ : X),
        e₀ ∈ E ∧ ‖z‖ ≤ 1 ∧
        z (R + meshPt N ⟨i.1 + 1, by omega⟩ • g + (p ⟨i.1 + 1, by omega⟩).1) =
          ‖R + meshPt N ⟨i.1 + 1, by omega⟩ • g + (p ⟨i.1 + 1, by omega⟩).1‖ ∧
        ∀ φ : X →L[ℝ] ℝ, |z φ - φ e₀| ≤ δ * ‖φ‖) := by
  let C : ℝ := max ‖R - g‖ ‖R + g‖
  have hNpos : 0 < N := by omega
  let L : ℝ → X →L[ℝ] ℝ := fun t => R + t • g
  obtain ⟨pstar, hpstar_C, hpstar_local⟩ := exists_mesh_local_minimizer R g hδ0 V N hN
  let p : Fin (N + 1) → V := padBoundary hN pstar
  have hp_norm_C : ∀ k : Fin (N + 1), ‖L (meshPt N k) + (p k).1‖ ≤ C := by
    intro k
    by_cases h1 : 0 < k.1
    · by_cases h2 : k.1 < N
      · have hmem := hpstar_C ⟨k.1 - 1, by omega⟩
        have ht_eq : meshPt N k = meshPt N ⟨(k.1 - 1) + 1, by omega⟩ :=
          congrArg (meshPt N) (Fin.ext (by dsimp only; omega))
        have hpk : p k = pstar ⟨k.1 - 1, by omega⟩ := by
          dsimp only [p, padBoundary]; simp [h1, h2]
        rw [hpk, ht_eq]
        exact hmem
      · have hpk : p k = 0 := by dsimp only [p, padBoundary]; simp [h1, h2]
        rw [hpk]; simp only [ZeroMemClass.coe_zero, add_zero]
        exact line_norm_le_max_endpoints R g (meshPt_mem_Icc hNpos k)
    · have hpk : p k = 0 := by dsimp only [p, padBoundary]; simp [h1]
      rw [hpk]; simp only [ZeroMemClass.coe_zero, add_zero]
      exact line_norm_le_max_endpoints R g (meshPt_mem_Icc hNpos k)
  have hv_norm_C : ∀ i : Fin (N - 1),
      ‖L (meshPt N ⟨i.1 + 1, by omega⟩) + (neighborAvg hN pstar i).1‖ ≤
        (‖L (meshPt N ⟨i.1, by omega⟩) + (p ⟨i.1, by omega⟩).1‖ +
          ‖L (meshPt N ⟨i.1 + 2, by omega⟩) + (p ⟨i.1 + 2, by omega⟩).1‖) / 2 := by
    intro i
    have hmid := meshPt_midpoint i hN
    have havg := neighborAvg_eq_padBoundary hN pstar i
    have heq : L (meshPt N ⟨i.1 + 1, by omega⟩) + (neighborAvg hN pstar i).1 =
        (2 : ℝ)⁻¹ • ((L (meshPt N ⟨i.1, by omega⟩) + (p ⟨i.1, by omega⟩).1) +
          (L (meshPt N ⟨i.1 + 2, by omega⟩) + (p ⟨i.1 + 2, by omega⟩).1)) := by
      rw [havg]
      change R + meshPt N ⟨i.1 + 1, by omega⟩ • g +
        (2 : ℝ)⁻¹ • ((p ⟨i.1, by omega⟩).1 + (p ⟨i.1 + 2, by omega⟩).1) = _
      rw [hmid]
      dsimp only [L]
      module
    rw [heq, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)]
    have htri := norm_add_le (L (meshPt N ⟨i.1, by omega⟩) + (p ⟨i.1, by omega⟩).1)
      (L (meshPt N ⟨i.1 + 2, by omega⟩) + (p ⟨i.1 + 2, by omega⟩).1)
    linarith
  have hpstar_global : ∀ i : Fin (N - 1), ∀ q : X →L[ℝ] ℝ, (∀ x ∈ E, q x = 0) →
      ‖L (meshPt N ⟨i.1 + 1, by omega⟩) + (pstar i).1‖ + δ * ‖(pstar i).1 - (neighborAvg hN pstar i).1‖ ≤
      ‖L (meshPt N ⟨i.1 + 1, by omega⟩) + q‖ + δ * ‖q - (neighborAvg hN pstar i).1‖ := by
    intro i q hqD
    obtain ⟨q₀, hq₀D, hq₀min⟩ :=
      exists_global_minimizer_on_annihilator E (L (meshPt N ⟨i.1 + 1, by omega⟩))
        (neighborAvg hN pstar i).1 (hV_ann _) hδ0
    have hq₀_bmin : ∀ w : X →L[ℝ] ℝ, (∀ x ∈ E, w x = 0) →
        ‖L (meshPt N ⟨i.1 + 1, by omega⟩) + q₀‖ ≤
          ‖(L (meshPt N ⟨i.1 + 1, by omega⟩) + q₀) + w‖ + δ * ‖w‖ := by
      intro w hwD
      have h1 := hq₀min (q₀ + w) (fun x hx => by simp [hq₀D x hx, hwD x hx])
      have htri : ‖(q₀ + w) - (neighborAvg hN pstar i).1‖ ≤
          ‖q₀ - (neighborAvg hN pstar i).1‖ + ‖w‖ := by
        have : (q₀ + w) - (neighborAvg hN pstar i).1 = (q₀ - (neighborAvg hN pstar i).1) + w := by abel
        rw [this]; exact norm_add_le _ _
      have hassoc : L (meshPt N ⟨i.1 + 1, by omega⟩) + (q₀ + w) =
          (L (meshPt N ⟨i.1 + 1, by omega⟩) + q₀) + w := by abel
      rw [hassoc] at h1
      nlinarith [mul_le_mul_of_nonneg_left htri hδ0.le]
    obtain ⟨z₀, e₀, he₀E, hz₀1, hz₀R, hz₀dist⟩ :=
      exists_bidual_normer_dist_le E hδ0.le (L (meshPt N ⟨i.1 + 1, by omega⟩) + q₀) hq₀_bmin
    obtain ⟨hspan₀, _⟩ := head_support_and_attains_of_bidual_normer j hj E hδ0.le hδ1 J hJ
      (L (meshPt N ⟨i.1 + 1, by omega⟩) + q₀) z₀ e₀ he₀E hz₀1 hz₀R hz₀dist
    have hq₀_span : q₀ ∈ Submodule.span ℝ
        (({R, g} : Set (X →L[ℝ] ℝ)) ∪ Set.image (coordDual j) (J : Set Γ)) := by
      have hL_span : L (meshPt N ⟨i.1 + 1, by omega⟩) ∈ Submodule.span ℝ
          (({R, g} : Set (X →L[ℝ] ℝ)) ∪ Set.image (coordDual j) (J : Set Γ)) :=
        Submodule.add_mem _ (Submodule.subset_span (Or.inl (Set.mem_insert R _)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl (Set.mem_insert_of_mem R (Set.mem_singleton g)))))
      have hsum_span : L (meshPt N ⟨i.1 + 1, by omega⟩) + q₀ ∈ Submodule.span ℝ
          (({R, g} : Set (X →L[ℝ] ℝ)) ∪ Set.image (coordDual j) (J : Set Γ)) :=
        Submodule.span_mono Set.subset_union_right hspan₀
      have hsub : (L (meshPt N ⟨i.1 + 1, by omega⟩) + q₀) - L (meshPt N ⟨i.1 + 1, by omega⟩) = q₀ := by
        abel
      rw [← hsub]
      exact Submodule.sub_mem _ hsum_span hL_span
    have hq₀V : q₀ ∈ V := hV_mem q₀ hq₀D hq₀_span
    have hq₀C : ‖L (meshPt N ⟨i.1 + 1, by omega⟩) + q₀‖ ≤ C := by
      have hcomp_v := hq₀min (neighborAvg hN pstar i).1 (hV_ann _)
      rw [sub_self, norm_zero, mul_zero, add_zero] at hcomp_v
      have hnn : 0 ≤ δ * ‖q₀ - (neighborAvg hN pstar i).1‖ := by positivity
      have h1 := hv_norm_C i
      have h2 := hp_norm_C ⟨i.1, by omega⟩
      have h3 := hp_norm_C ⟨i.1 + 2, by omega⟩
      linarith
    have hloc := hpstar_local i ⟨q₀, hq₀V⟩ hq₀C
    exact hloc.trans (hq₀min q hqD)
  refine ⟨p, padBoundary_zero hN pstar, padBoundary_last hN pstar, hp_norm_C, ?_, ?_, ?_⟩
  · intro k
    by_cases h1 : 0 < k.1
    · by_cases h2 : k.1 < N
      · let i : Fin (N - 1) := ⟨k.1 - 1, by omega⟩
        have hpk : p k = pstar i := by dsimp only [p, padBoundary, i]; simp [h1, h2]
        rw [hpk]
        have hp_le4 : ‖(pstar i).1‖ ≤ 4 := by
          have hLle : ‖L (meshPt N ⟨i.1 + 1, by omega⟩)‖ ≤ C :=
            line_norm_le_max_endpoints R g (meshPt_mem_Icc hNpos _)
          have hCpi : ‖L (meshPt N ⟨i.1 + 1, by omega⟩) + (pstar i).1‖ ≤ C := hpstar_C i
          have htri : ‖(pstar i).1‖ ≤ ‖L (meshPt N ⟨i.1 + 1, by omega⟩) + (pstar i).1‖ +
              ‖L (meshPt N ⟨i.1 + 1, by omega⟩)‖ := by
            have : (pstar i).1 = (L (meshPt N ⟨i.1 + 1, by omega⟩) + (pstar i).1) -
                L (meshPt N ⟨i.1 + 1, by omega⟩) := by abel
            conv_lhs => rw [this]
            exact norm_sub_le _ _
          linarith
        have hsp := hsplit (meshPt N ⟨i.1 + 1, by omega⟩) (meshPt_mem_Icc hNpos _)
          (pstar i).1 (hV_ann (pstar i)) hp_le4
        have htest := hpstar_global i 0 (fun _ _ => rfl)
        rw [add_zero, zero_sub, norm_neg] at htest
        have hsmall := small_price ‖L (meshPt N ⟨i.1 + 1, by omega⟩)‖
          (pstar i).1 (neighborAvg hN pstar i).1
          ‖L (meshPt N ⟨i.1 + 1, by omega⟩) + (pstar i).1‖ δ ((1 - δ) * e) hδ0.le hsp htest
        nlinarith
      · have hpk : p k = 0 := by dsimp only [p, padBoundary]; simp [h1, h2]
        rw [hpk]; simp [he.le]
    · have hpk : p k = 0 := by dsimp only [p, padBoundary]; simp [h1]
      rw [hpk]; simp [he.le]
  · intro i
    have htest := hpstar_global i (neighborAvg hN pstar i).1 (hV_ann _)
    rw [sub_self, norm_zero, mul_zero, add_zero] at htest
    have htest' : ‖L (meshPt N ⟨i.1 + 1, by omega⟩) + (p ⟨i.1 + 1, by omega⟩).1‖ +
        δ * ‖(p ⟨i.1 + 1, by omega⟩).1 -
          (2 : ℝ)⁻¹ • ((p ⟨i.1, by omega⟩).1 + (p ⟨i.1 + 2, by omega⟩).1)‖ ≤
        (‖L (meshPt N ⟨i.1, by omega⟩) + (p ⟨i.1, by omega⟩).1‖ +
          ‖L (meshPt N ⟨i.1 + 2, by omega⟩) + (p ⟨i.1 + 2, by omega⟩).1‖) / 2 := by
      have h1 : p ⟨i.1 + 1, by omega⟩ = pstar i := padBoundary_interior hN pstar i
      have h2 : (neighborAvg hN pstar i).1 =
          (2 : ℝ)⁻¹ • ((p ⟨i.1, by omega⟩).1 + (p ⟨i.1 + 2, by omega⟩).1) := by
        rw [neighborAvg_eq_padBoundary hN pstar i]; rfl
      rw [h1, ← h2]
      exact htest.trans (hv_norm_C i)
    exact mesh_bound (p ⟨i.1, by omega⟩).1 (p ⟨i.1 + 1, by omega⟩).1 (p ⟨i.1 + 2, by omega⟩).1
      ‖L (meshPt N ⟨i.1, by omega⟩) + (p ⟨i.1, by omega⟩).1‖
      ‖L (meshPt N ⟨i.1 + 1, by omega⟩) + (p ⟨i.1 + 1, by omega⟩).1‖
      ‖L (meshPt N ⟨i.1 + 2, by omega⟩) + (p ⟨i.1 + 2, by omega⟩).1‖ δ htest'
  · intro i
    have hpi : p ⟨i.1 + 1, by omega⟩ = pstar i := padBoundary_interior hN pstar i
    rw [hpi]
    refine exists_bidual_normer_dist_le E hδ0.le
      (L (meshPt N ⟨i.1 + 1, by omega⟩) + (pstar i).1) fun w hwD => ?_
    have h1 := hpstar_global i ((pstar i).1 + w)
      (fun x hx => by simp [hV_ann (pstar i) x hx, hwD x hx])
    have htri : ‖((pstar i).1 + w) - (neighborAvg hN pstar i).1‖ ≤
        ‖(pstar i).1 - (neighborAvg hN pstar i).1‖ + ‖w‖ := by
      have : ((pstar i).1 + w) - (neighborAvg hN pstar i).1 =
          ((pstar i).1 - (neighborAvg hN pstar i).1) + w := by abel
      rw [this]; exact norm_add_le _ _
    have hassoc : L (meshPt N ⟨i.1 + 1, by omega⟩) + ((pstar i).1 + w) =
        (L (meshPt N ⟨i.1 + 1, by omega⟩) + (pstar i).1) + w := by abel
    rw [hassoc] at h1
    nlinarith [mul_le_mul_of_nonneg_left htri hδ0.le]

/-! ### Part 4: Piecewise-linear interpolation, convexity, and local Lipschitz bounds -/

/-- Piecewise-linear interpolation on `[-1, 1]` of values `y : Fin (N + 1) → W` on the uniform
mesh `meshPt N`. -/
noncomputable def interpLin {W : Type*} [AddCommGroup W] [Module ℝ W]
    (N : ℕ) (hN : 0 < N) (y : Fin (N + 1) → W) (x : ℝ) : W :=
  let s : ℝ := (x + 1) / 2 * (N : ℝ)
  let k : ℕ := min (Nat.floor s) (N - 1)
  let θ : ℝ := s - (k : ℝ)
  (1 - θ) • y ⟨k, by omega⟩ + θ • y ⟨k + 1, by omega⟩

theorem interpLin_meshPt {W : Type*} [AddCommGroup W] [Module ℝ W]
    (N : ℕ) (hN : 0 < N) (y : Fin (N + 1) → W) (i : Fin (N + 1)) :
    interpLin N hN y (meshPt N i) = y i := by
  unfold interpLin meshPt
  have hNp : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hs : (-1 + 2 * (i.1 : ℝ) / (N : ℝ) + 1) / 2 * (N : ℝ) = (i.1 : ℝ) := by
    field_simp [hNp]; ring
  simp only [hs, Nat.floor_natCast]
  by_cases hi : i.1 < N
  · have hmin : min i.1 (N - 1) = i.1 := min_eq_left (by omega)
    simp only [hmin, sub_self, sub_zero, one_smul, zero_smul, add_zero]
  · have hiN : i.1 = N := by omega
    have hmin : min i.1 (N - 1) = N - 1 := min_eq_right (by omega)
    have hsub : (i.1 : ℝ) - ((N - 1 : ℕ) : ℝ) = 1 := by
      have : (N : ℝ) = ((N - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (Nat.sub_add_cancel hN).symm
      rw [hiN, this]; ring
    simp only [hmin, hsub, sub_self, zero_smul, one_smul, zero_add]
    congr 1; ext; dsimp only; omega

theorem interpLin_linear_map {W₁ W₂ : Type*} [AddCommGroup W₁] [Module ℝ W₁]
    [AddCommGroup W₂] [Module ℝ W₂] (f : W₁ →ₗ[ℝ] W₂)
    (N : ℕ) (hN : 0 < N) (y : Fin (N + 1) → W₁) (x : ℝ) :
    f (interpLin N hN y x) = interpLin N hN (fun i => f (y i)) x := by
  unfold interpLin
  simp [map_add, map_smul]

theorem interpLin_add {W : Type*} [AddCommGroup W] [Module ℝ W]
    (N : ℕ) (hN : 0 < N) (y₁ y₂ : Fin (N + 1) → W) (x : ℝ) :
    interpLin N hN y₁ x + interpLin N hN y₂ x = interpLin N hN (fun i => y₁ i + y₂ i) x := by
  unfold interpLin
  simp only [smul_add]
  abel

theorem interpLin_smul {W : Type*} [AddCommGroup W] [Module ℝ W]
    (N : ℕ) (hN : 0 < N) (c : ℝ) (y : Fin (N + 1) → W) (x : ℝ) :
    c • interpLin N hN y x = interpLin N hN (fun i => c • y i) x := by
  unfold interpLin
  rw [smul_add, smul_comm c, smul_comm c]

theorem interpLin_theta_bounds {N : ℕ} (hN : 0 < N) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    let s : ℝ := (x + 1) / 2 * (N : ℝ)
    let k : ℕ := min (Nat.floor s) (N - 1)
    0 ≤ s - (k : ℝ) ∧ s - (k : ℝ) ≤ 1 := by
  intro s k
  have hs0 : 0 ≤ s := mul_nonneg (by linarith [hx.1]) (Nat.cast_nonneg N)
  have hsN : s ≤ (N : ℝ) := mul_le_of_le_one_left (Nat.cast_nonneg N) (by linarith [hx.2])
  constructor
  · have h1 : (k : ℝ) ≤ (Nat.floor s : ℝ) := Nat.cast_le.mpr (min_le_left _ _)
    have h2 : (Nat.floor s : ℝ) ≤ s := Nat.floor_le hs0
    linarith
  · dsimp only [k]
    by_cases hle : Nat.floor s ≤ N - 1
    · rw [min_eq_left hle]
      linarith [Nat.lt_floor_add_one s]
    · rw [min_eq_right (by omega)]
      have hN1 : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast Nat.sub_add_cancel hN
      linarith

theorem interpLin_norm_le {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (N : ℕ) (hN : 0 < N) (y : Fin (N + 1) → W) {M : ℝ} (hM : ∀ i, ‖y i‖ ≤ M)
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    ‖interpLin N hN y x‖ ≤ M := by
  obtain ⟨hθ0, hθ1⟩ := interpLin_theta_bounds hN hx
  unfold interpLin
  set s : ℝ := (x + 1) / 2 * (N : ℝ)
  set k : ℕ := min (Nat.floor s) (N - 1)
  set θ : ℝ := s - (k : ℝ)
  calc ‖(1 - θ) • y ⟨k, by omega⟩ + θ • y ⟨k + 1, by omega⟩‖
      ≤ ‖(1 - θ) • y ⟨k, by omega⟩‖ + ‖θ • y ⟨k + 1, by omega⟩‖ := norm_add_le _ _
    _ = (1 - θ) * ‖y ⟨k, by omega⟩‖ + θ * ‖y ⟨k + 1, by omega⟩‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hθ0]
    _ ≤ (1 - θ) * M + θ * M := add_le_add (mul_le_mul_of_nonneg_left (hM _) (by linarith))
        (mul_le_mul_of_nonneg_left (hM _) hθ0)
    _ = M := by ring

theorem interpLin_nonneg (N : ℕ) (hN : 0 < N) (y : Fin (N + 1) → ℝ)
    (hy : ∀ i, 0 ≤ y i) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    0 ≤ interpLin N hN y x := by
  obtain ⟨hθ0, hθ1⟩ := interpLin_theta_bounds hN hx
  unfold interpLin
  set s : ℝ := (x + 1) / 2 * (N : ℝ)
  set k : ℕ := min (Nat.floor s) (N - 1)
  set θ : ℝ := s - (k : ℝ)
  have h1 : 0 ≤ (1 - θ) * y ⟨k, by omega⟩ := mul_nonneg (by linarith) (hy _)
  have h2 : 0 ≤ θ * y ⟨k + 1, by omega⟩ := mul_nonneg hθ0 (hy _)
  simpa only [smul_eq_mul] using add_nonneg h1 h2

/-- A piecewise-linear function on `[-1, 1]` with nondecreasing node slopes is the pointwise
maximum of its affine pieces, hence convex on `[-1, 1]`. -/
theorem interpLin_convexOn (N : ℕ) (hN : 2 ≤ N) (y : Fin (N + 1) → ℝ)
    (hmono : ∀ i : Fin (N - 1),
      y ⟨i.1 + 1, by omega⟩ - y ⟨i.1, by omega⟩ ≤
        y ⟨i.1 + 2, by omega⟩ - y ⟨i.1 + 1, by omega⟩) :
    ConvexOn ℝ (Set.Icc (-1 : ℝ) 1) (interpLin N (by omega) y) := by
  have hNpos : 0 < N := by omega
  let Δ : Fin N → ℝ := fun k => y ⟨k.1 + 1, by omega⟩ - y ⟨k.1, by omega⟩
  have hΔ_mono : ∀ (a b : Fin N), a ≤ b → Δ a ≤ Δ b := by
    intro a b hab
    have hstep : ∀ (n : ℕ) (hn : n < N), a.1 ≤ n → Δ a ≤ Δ ⟨n, hn⟩ := by
      intro n
      induction n with
      | zero =>
        intro hn han
        have ha0 : a = ⟨0, hn⟩ := Fin.ext (Nat.eq_zero_of_le_zero han)
        rw [ha0]
      | succ n ih =>
        intro hn han
        rcases eq_or_lt_of_le han with heq | hlt
        · have ha_eq : a = ⟨n + 1, hn⟩ := Fin.ext heq
          rw [ha_eq]
        · have han' : a.1 ≤ n := Nat.lt_succ_iff.mp hlt
          exact (ih (by omega) han').trans (hmono ⟨n, by omega⟩)
    exact hstep b.1 b.2 hab
  let s_of : ℝ → ℝ := fun x => (x + 1) / 2 * (N : ℝ)
  let aff : Fin N → ℝ → ℝ := fun k x => y ⟨k.1, by omega⟩ + Δ k * (s_of x - (k.1 : ℝ))
  have htelescope : ∀ (a b : ℕ) (hb : b ≤ N) (hab : a ≤ b),
      y ⟨b, by omega⟩ - y ⟨a, by omega⟩ =
        ∑ r ∈ Finset.Ico a b, (if h : r < N then Δ ⟨r, h⟩ else 0) := by
    intro a b hb hab
    induction b with
    | zero =>
      have ha0 : a = 0 := Nat.eq_zero_of_le_zero hab
      subst ha0; simp
    | succ b ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · simp
      · have hab' : a ≤ b := Nat.lt_succ_iff.mp hlt
        rw [Finset.sum_Ico_succ_top hab', ← ih (by omega) hab']
        have hbN : b < N := by omega
        simp only [hbN, ↓reduceDIte, Δ]
        ring
  have hge_aff : ∀ k : Fin N, ∀ x ∈ Set.Icc (-1 : ℝ) 1, aff k x ≤ interpLin N hNpos y x := by
    intro k x hx
    obtain ⟨hθ0, hθ1⟩ := interpLin_theta_bounds hNpos hx
    unfold interpLin
    set s : ℝ := s_of x
    set j : ℕ := min (Nat.floor s) (N - 1)
    set θ : ℝ := s - (j : ℝ)
    have hjlt : j < N := by omega
    have hrhs : (1 - θ) • y ⟨j, by omega⟩ + θ • y ⟨j + 1, by omega⟩ =
        y ⟨j, by omega⟩ + Δ ⟨j, hjlt⟩ * θ := by
      simp only [smul_eq_mul, Δ]; ring
    rw [hrhs]
    dsimp only [aff]
    rcases le_total k.1 j with hkj | hjk
    · have htel := htelescope k.1 j (by omega) hkj
      have hsum_ge : Δ k * ((j : ℝ) - (k.1 : ℝ)) ≤
          ∑ r ∈ Finset.Ico k.1 j, (if h : r < N then Δ ⟨r, h⟩ else 0) := by
        calc Δ k * ((j : ℝ) - (k.1 : ℝ))
            = ∑ _r ∈ Finset.Ico k.1 j, Δ k := by
                rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hkj, mul_comm]
          _ ≤ ∑ r ∈ Finset.Ico k.1 j, (if h : r < N then Δ ⟨r, h⟩ else 0) := by
                refine Finset.sum_le_sum fun r hr => ?_
                rw [Finset.mem_Ico] at hr
                have hrN : r < N := by omega
                simp only [hrN, ↓reduceDIte]
                exact hΔ_mono k ⟨r, hrN⟩ hr.1
      have hΔkj : Δ k ≤ Δ ⟨j, hjlt⟩ := hΔ_mono k ⟨j, hjlt⟩ hkj
      have hθ_ge : Δ k * θ ≤ Δ ⟨j, hjlt⟩ * θ := mul_le_mul_of_nonneg_right hΔkj hθ0
      have hdecomp : s - (k.1 : ℝ) = ((j : ℝ) - (k.1 : ℝ)) + θ := by dsimp only [θ]; ring
      rw [hdecomp]
      nlinarith
    · rcases eq_or_lt_of_le hjk with heq | hlt
      · have hk_eq : k = ⟨j, hjlt⟩ := Fin.ext heq.symm
        rw [hk_eq]
      · have htel' := htelescope (j + 1) k.1 (by omega) (by omega)
        have hsum_le' : ∑ r ∈ Finset.Ico (j + 1) k.1, (if h : r < N then Δ ⟨r, h⟩ else 0) ≤
            Δ k * ((k.1 : ℝ) - ((j + 1 : ℕ) : ℝ)) := by
          calc ∑ r ∈ Finset.Ico (j + 1) k.1, (if h : r < N then Δ ⟨r, h⟩ else 0)
              ≤ ∑ _r ∈ Finset.Ico (j + 1) k.1, Δ k := by
                  refine Finset.sum_le_sum fun r hr => ?_
                  rw [Finset.mem_Ico] at hr
                  have hrN : r < N := by omega
                  simp only [hrN, ↓reduceDIte]
                  exact hΔ_mono ⟨r, hrN⟩ k hr.2.le
            _ = Δ k * ((k.1 : ℝ) - ((j + 1 : ℕ) : ℝ)) := by
                  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub (by omega), mul_comm]
        have hΔjk : Δ ⟨j, hjlt⟩ ≤ Δ k := hΔ_mono ⟨j, hjlt⟩ k hjk
        have h1θ : Δ k * (θ - 1) ≤ Δ ⟨j, hjlt⟩ * (θ - 1) := by nlinarith
        have hyj1 : y ⟨j + 1, by omega⟩ = y ⟨j, by omega⟩ + Δ ⟨j, hjlt⟩ := by dsimp only [Δ]; ring
        have hdecomp : s - (k.1 : ℝ) = (θ - 1) - ((k.1 : ℝ) - ((j + 1 : ℕ) : ℝ)) := by
          dsimp only [θ]; push_cast; ring
        rw [hdecomp]
        nlinarith
  have heq_aff : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∃ k : Fin N, interpLin N hNpos y x = aff k x := by
    intro x _
    let j : ℕ := min (Nat.floor (s_of x)) (N - 1)
    refine ⟨⟨j, by omega⟩, ?_⟩
    unfold interpLin aff Δ s_of
    simp only [smul_eq_mul]
    ring
  refine ⟨convex_Icc (-1 : ℝ) 1, fun x hx y' hy' a b ha hb hab => ?_⟩
  obtain ⟨k, hk⟩ := heq_aff (a • x + b • y') (convex_Icc (-1 : ℝ) 1 hx hy' ha hb hab)
  rw [hk]
  have haff_lin : aff k (a • x + b • y') = a * aff k x + b * aff k y' := by
    simp only [aff, s_of, smul_eq_mul]
    have h1 : a * x + b * y' + 1 = a * (x + 1) + b * (y' + 1) := by
      calc a * x + b * y' + 1 = a * x + b * y' + (a + b) := by rw [hab]
        _ = a * (x + 1) + b * (y' + 1) := by ring
    have h2 : a * (k.1 : ℝ) + b * (k.1 : ℝ) = (k.1 : ℝ) := by rw [← add_mul, hab, one_mul]
    have h3 : a * y ⟨k.1, by omega⟩ + b * y ⟨k.1, by omega⟩ = y ⟨k.1, by omega⟩ := by
      rw [← add_mul, hab, one_mul]
    conv_lhs => rw [h1, ← h2, ← h3]
    ring
  rw [haff_lin]
  simp only [smul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (hge_aff k x hx) ha)
    (mul_le_mul_of_nonneg_left (hge_aff k y' hy') hb)

/-- Uniform local Lipschitz bound on `[-r, r] ⊂ (-1, 1)` for any bounded convex function on `[-1, 1]`. -/
theorem convexOn_Icc_lipschitz {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Icc (-1 : ℝ) 1) f)
    {M r : ℝ} (hM : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |f x| ≤ M) (hr : r < 1)
    {x y : ℝ} (hx : x ∈ Set.Icc (-r) r) (hy : y ∈ Set.Icc (-r) r) :
    |f y - f x| ≤ (2 * M / (1 - r)) * |y - x| := by
  have h1r : 0 < 1 - r := by linarith
  have hM0 : 0 ≤ M := (abs_nonneg (f 0)).trans (hM 0 ⟨by norm_num, by norm_num⟩)
  have hsub : ∀ u v : ℝ, u ∈ Set.Icc (-r) r → v ∈ Set.Icc (-r) r → u < v →
      |f v - f u| ≤ (2 * M / (1 - r)) * (v - u) := by
    intro u v hu hv huv
    have hu1 : u ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hv1 : v ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hv.1], by linarith [hv.2]⟩
    have hneg1 : (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
    have hpos1 : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
    have h1v : 0 < 1 - v := by linarith [hv.2]
    have h1u : 0 < 1 - u := by linarith [hu.2]
    have hv_comb : v = ((1 - v) / (1 - u)) • u + ((v - u) / (1 - u)) • (1 : ℝ) := by
      simp only [smul_eq_mul]; field_simp [h1u.ne']; ring
    have hconv1 := hf.2 hu1 hpos1 (div_nonneg h1v.le h1u.le)
      (div_nonneg (sub_nonneg.mpr huv.le) h1u.le) (by field_simp [h1u.ne']; ring)
    rw [← hv_comb] at hconv1
    simp only [smul_eq_mul] at hconv1
    have hup : f v - f u ≤ (2 * M / (1 - r)) * (v - u) := by
      have hmul := mul_le_mul_of_nonneg_left hconv1 h1u.le
      have hsimpl : (1 - u) * ((1 - v) / (1 - u) * f u + (v - u) / (1 - u) * f 1) =
          (1 - v) * f u + (v - u) * f 1 := by field_simp [h1u.ne']
      rw [hsimpl] at hmul
      have hfu : |f u| ≤ M := hM u hu1
      have hf1 : |f 1| ≤ M := hM 1 hpos1
      have hdiff_le : f 1 - f u ≤ 2 * M := by linarith [(abs_le.mp hfu).1, (abs_le.mp hf1).2]
      have h1u_ge : 1 - r ≤ 1 - u := by linarith [hu.2]
      have hdiv : (f 1 - f u) / (1 - u) ≤ 2 * M / (1 - r) := by
        calc (f 1 - f u) / (1 - u) ≤ (2 * M) / (1 - u) :=
              div_le_div_of_nonneg_right hdiff_le h1u.le
          _ ≤ (2 * M) / (1 - r) :=
              div_le_div_of_nonneg_left (by linarith) h1r h1u_ge
      have hslope : (f v - f u) ≤ ((f 1 - f u) / (1 - u)) * (v - u) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ h1u]
        linarith
      exact hslope.trans (mul_le_mul_of_nonneg_right hdiv (by linarith))
    have hu1' : 0 < u + 1 := by linarith [hu.1]
    have hv1' : 0 < v + 1 := by linarith [hv.1]
    have hu_comb : u = ((v - u) / (v + 1)) • (-1 : ℝ) + ((u + 1) / (v + 1)) • v := by
      simp only [smul_eq_mul]; field_simp [hv1'.ne']; ring
    have hconv2 := hf.2 hneg1 hv1 (div_nonneg (sub_nonneg.mpr huv.le) hv1'.le)
      (div_nonneg hu1'.le hv1'.le) (by field_simp [hv1'.ne']; ring)
    rw [← hu_comb] at hconv2
    simp only [smul_eq_mul] at hconv2
    have hlo : -((2 * M / (1 - r)) * (v - u)) ≤ f v - f u := by
      have hmul := mul_le_mul_of_nonneg_left hconv2 hv1'.le
      have hsimpl : (v + 1) * ((v - u) / (v + 1) * f (-1) + (u + 1) / (v + 1) * f v) =
          (v - u) * f (-1) + (u + 1) * f v := by field_simp [hv1'.ne']
      rw [hsimpl] at hmul
      have hfv : |f v| ≤ M := hM v hv1
      have hfn1 : |f (-1)| ≤ M := hM (-1) hneg1
      have hdiff_le : f (-1) - f v ≤ 2 * M := by linarith [(abs_le.mp hfv).1, (abs_le.mp hfn1).2]
      have hv1_ge : 1 - r ≤ v + 1 := by linarith [hv.1]
      have hdiv : (f (-1) - f v) / (v + 1) ≤ 2 * M / (1 - r) := by
        calc (f (-1) - f v) / (v + 1) ≤ (2 * M) / (v + 1) :=
              div_le_div_of_nonneg_right hdiff_le hv1'.le
          _ ≤ (2 * M) / (1 - r) :=
              div_le_div_of_nonneg_left (by linarith) h1r hv1_ge
      have hslope : f u - f v ≤ ((f (-1) - f v) / (v + 1)) * (v - u) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hv1']
        linarith
      linarith [mul_le_mul_of_nonneg_right hdiv (by linarith : 0 ≤ v - u)]
    exact abs_le.mpr ⟨hlo, hup⟩
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · rw [abs_of_pos (sub_pos.mpr hlt)]; exact hsub x y hx hy hlt
  · simp
  · rw [abs_sub_comm (f y), abs_sub_comm y, abs_of_pos (sub_pos.mpr hgt)]
    exact hsub y x hy hx hgt

/-! ### Part 5: Main Mesh-Limit Theorem (the core construction / the core construction) -/

/-- Any sub-submodule `A ⊓ B` of a finite-dimensional subspace `B` is finite-dimensional. -/
theorem finiteDimensional_inf_right {E : Type*} [AddCommGroup E] [Module ℝ E]
    (A B : Submodule ℝ E) [FiniteDimensional ℝ B] :
    FiniteDimensional ℝ (A ⊓ B : Submodule ℝ E) :=
  FiniteDimensional.of_injective (Submodule.inclusion (inf_le_right : A ⊓ B ≤ B))
    (Submodule.inclusion_injective _)

/-- **the core construction / the core construction (Angular Price Curve):**
Given a closed subspace `X` of `c_0(Γ)` (via `j, hj`), a line `L(u) = R + u • g` with
`max ‖R - g‖ ‖R + g‖ < 2`, and parameters `0 < δ < 1`, `0 < e`, there exist a finite-dimensional
subspace `V : Submodule ℝ (X →L[ℝ] ℝ)` and a function `p : ℝ → (X →L[ℝ] ℝ)` such that:
1. `ContinuousOn p (Set.Ioo (-1 : ℝ) 1)`,
2. `∀ u ∈ Set.Ioo (-1 : ℝ) 1, p u ∈ V ∧ ‖p u‖ ≤ e`,
3. `∀ u ∈ Set.Ioo (-1 : ℝ) 1, ∃ x : X, ‖x‖ ≤ 1 ∧ (R + u • g + p u) x = ‖R + u • g + p u‖`,
4. `∀ a : StrongDual ℝ (StrongDual ℝ X), ‖a‖ ≤ 1 → ConvexOn ℝ (Set.Ioo (-1 : ℝ) 1) (fun u => ‖R + u • g + p u‖ + δ * a (p u))`. -/
theorem exists_angular_price_curve {Γ X : Type*} [DecidableEq Γ]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (j : X →ₗᵢ[ℝ] lp (fun _ : Γ => ℝ) ⊤)
    (hj : ∀ x : X, Tendsto (fun γ : Γ => j x γ) cofinite (𝓝 (0 : ℝ)))
    (R g : X →L[ℝ] ℝ) (hC : max ‖R - g‖ ‖R + g‖ < 2)
    {δ e : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (he : 0 < e) :
    ∃ (V : Submodule ℝ (X →L[ℝ] ℝ)) (_ : FiniteDimensional ℝ V) (p : ℝ → (X →L[ℝ] ℝ)),
      ContinuousOn p (Set.Ioo (-1 : ℝ) 1) ∧
      (∀ u ∈ Set.Ioo (-1 : ℝ) 1, p u ∈ V ∧ ‖p u‖ ≤ e) ∧
      (∀ u ∈ Set.Ioo (-1 : ℝ) 1, ∃ x : X, ‖x‖ ≤ 1 ∧
        (R + u • g + p u) x = ‖R + u • g + p u‖) ∧
      (∀ a : StrongDual ℝ (StrongDual ℝ X), ‖a‖ ≤ 1 →
        ConvexOn ℝ (Set.Ioo (-1 : ℝ) 1) (fun u => ‖R + u • g + p u‖ + δ * a (p u))) := by
  let C : ℝ := max ‖R - g‖ ‖R + g‖
  have hC0 : 0 ≤ C := le_trans (norm_nonneg _) (le_max_left _ _)
  let L : ℝ → X →L[ℝ] ℝ := fun u => R + u • g
  obtain ⟨E, hE_fd, hsplit⟩ :=
    uniform_splitting j hj R g (ε := (1 - δ) * e) (mul_pos (by linarith) he)
  have : FiniteDimensional ℝ E := hE_fd
  obtain ⟨J, hJ⟩ := exists_finite_tail_bound j hj E (η := (1 - δ) / 2) (by linarith)
  let D : Submodule ℝ (X →L[ℝ] ℝ) :=
    { carrier := {q | ∀ x ∈ E, q x = 0}
      add_mem' := fun {a b} ha hb x hx => by simp [ha x hx, hb x hx]
      zero_mem' := fun _ _ => rfl
      smul_mem' := fun r a ha x hx => by simp [ha x hx] }
  let S_gen : Set (X →L[ℝ] ℝ) := ({R, g} : Set (X →L[ℝ] ℝ)) ∪ Set.image (coordDual j) (J : Set Γ)
  have hS_fin : S_gen.Finite :=
    ((Set.finite_singleton g).insert R).union (J.finite_toSet.image (coordDual j))
  let S_head : Submodule ℝ (X →L[ℝ] ℝ) := Submodule.span ℝ S_gen
  have : FiniteDimensional ℝ S_head := FiniteDimensional.span_of_finite ℝ hS_fin
  let V : Submodule ℝ (X →L[ℝ] ℝ) := D ⊓ S_head
  have : FiniteDimensional ℝ V := finiteDimensional_inf_right D S_head
  have hmesh : ∀ n : ℕ, ∃ pN : Fin (n + 3) → V,
      pN ⟨0, Nat.zero_lt_succ _⟩ = 0 ∧
      pN ⟨n + 2, Nat.lt_succ_self _⟩ = 0 ∧
      (∀ i : Fin (n + 3), ‖L (meshPt (n + 2) i) + (pN i).1‖ ≤ C) ∧
      (∀ i : Fin (n + 3), ‖(pN i).1‖ ≤ e) ∧
      (∀ i : Fin (n + 1),
        δ * ‖((pN ⟨i.1 + 2, by omega⟩).1 - (pN ⟨i.1 + 1, by omega⟩).1) -
              ((pN ⟨i.1 + 1, by omega⟩).1 - (pN ⟨i.1, by omega⟩).1)‖ ≤
          (‖L (meshPt (n + 2) ⟨i.1 + 2, by omega⟩) + (pN ⟨i.1 + 2, by omega⟩).1‖ -
            ‖L (meshPt (n + 2) ⟨i.1 + 1, by omega⟩) + (pN ⟨i.1 + 1, by omega⟩).1‖) -
          (‖L (meshPt (n + 2) ⟨i.1 + 1, by omega⟩) + (pN ⟨i.1 + 1, by omega⟩).1‖ -
            ‖L (meshPt (n + 2) ⟨i.1, by omega⟩) + (pN ⟨i.1, by omega⟩).1‖)) ∧
      (∀ i : Fin (n + 1), ∃ (z : StrongDual ℝ (StrongDual ℝ X)) (e₀ : X),
        e₀ ∈ E ∧ ‖z‖ ≤ 1 ∧
        z (L (meshPt (n + 2) ⟨i.1 + 1, by omega⟩) + (pN ⟨i.1 + 1, by omega⟩).1) =
          ‖L (meshPt (n + 2) ⟨i.1 + 1, by omega⟩) + (pN ⟨i.1 + 1, by omega⟩).1‖ ∧
        ∀ φ : X →L[ℝ] ℝ, |z φ - φ e₀| ≤ δ * ‖φ‖) :=
    fun n => exists_mesh_solution j hj R g hC hδ0 hδ1 he E hsplit J hJ V
      (fun q x hx => q.2.1 x hx) (fun q hqD hqS => ⟨hqD, hqS⟩) (n + 2) (by omega)
  choose pN hpN0 hpNN hpN_C hpN_e hpN_sec hpN_normer using hmesh
  let Fnode : (n : ℕ) → Fin (n + 3) → ℝ := fun n i => ‖L (meshPt (n + 2) i) + (pN n i).1‖
  let FN_lin : ℕ → ℝ → ℝ := fun n => interpLin (n + 2) (by omega) (Fnode n)
  let pN_lin : ℕ → ℝ → V := fun n => interpLin (n + 2) (by omega) (pN n)
  have hconv_n : ∀ (n : ℕ) (a : StrongDual ℝ (StrongDual ℝ X)), ‖a‖ ≤ 1 →
      ConvexOn ℝ (Set.Icc (-1 : ℝ) 1) (fun u => FN_lin n u + δ * a (pN_lin n u).1) := by
    intro n a ha
    have heq : (fun u => FN_lin n u + δ * a (pN_lin n u).1) =
        interpLin (n + 2) (by omega) (fun i => Fnode n i + δ * a (pN n i).1) := by
      ext u
      dsimp only [FN_lin, pN_lin]
      have hsub : (interpLin (n + 2) (by omega) (pN n) u).1 =
          interpLin (n + 2) (by omega) (fun i => (pN n i).1) u := by
        unfold interpLin; rfl
      rw [hsub]
      have ha_lin : a (interpLin (n + 2) (by omega) (fun i => (pN n i).1) u) =
          interpLin (n + 2) (by omega) (fun i => a (pN n i).1) u :=
        interpLin_linear_map a.toLinearMap (n + 2) (by omega) (fun i => (pN n i).1) u
      rw [ha_lin,
        show δ * interpLin (n + 2) (by omega) (fun i => a (pN n i).1) u =
          δ • interpLin (n + 2) (by omega) (fun i => a (pN n i).1) u from rfl,
        interpLin_smul, interpLin_add]
      rfl
    rw [heq]
    refine interpLin_convexOn (n + 2) (by omega) _ fun i => ?_
    exact mesh_order (pN n ⟨i.1, by omega⟩).1 (pN n ⟨i.1 + 1, by omega⟩).1 (pN n ⟨i.1 + 2, by omega⟩).1
      (Fnode n ⟨i.1, by omega⟩) (Fnode n ⟨i.1 + 1, by omega⟩) (Fnode n ⟨i.1 + 2, by omega⟩)
      δ hδ0.le (hpN_sec n i) a ha
  have hFN_bdd : ∀ n : ℕ, ∀ u ∈ Set.Icc (-1 : ℝ) 1, |FN_lin n u| ≤ C := fun n u hu => by
    have h1 := interpLin_norm_le (n + 2) (by omega) (Fnode n)
      (fun i => by rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; exact hpN_C n i) hu
    simpa [Real.norm_eq_abs] using h1
  have hpN_bdd : ∀ n : ℕ, ∀ u ∈ Set.Icc (-1 : ℝ) 1, ‖(pN_lin n u).1‖ ≤ e := fun n u hu =>
    interpLin_norm_le (n + 2) (by omega) (pN n) (hpN_e n) hu
  have hFN_lip : ∀ (n : ℕ) {r : ℝ}, r < 1 → ∀ u ∈ Set.Icc (-r) r, ∀ v ∈ Set.Icc (-r) r,
      |FN_lin n v - FN_lin n u| ≤ (2 * C / (1 - r)) * |v - u| := by
    intro n r hr u hu v hv
    have h0 := hconv_n n 0 (by rw [ContinuousLinearMap.opNorm_zero]; exact zero_le_one)
    simp only [zero_apply, mul_zero, add_zero] at h0
    exact convexOn_Icc_lipschitz h0 (hFN_bdd n) hr hu hv
  have hpN_lip : ∀ (n : ℕ) {r : ℝ}, r < 1 → ∀ u ∈ Set.Icc (-r) r, ∀ v ∈ Set.Icc (-r) r,
      ‖(pN_lin n v).1 - (pN_lin n u).1‖ ≤ (2 * (2 * C + δ * e) / (δ * (1 - r))) * |v - u| := by
    intro n r hr u hu v hv
    by_cases heq : (pN_lin n v).1 - (pN_lin n u).1 = 0
    · rw [heq, norm_zero]
      have : 0 < 1 - r := by linarith
      positivity
    obtain ⟨a, ha1, ha_eval⟩ :=
      exists_dual_vector ℝ ((pN_lin n v).1 - (pN_lin n u).1) (norm_ne_zero_iff.mpr heq)
    simp only [RCLike.ofReal_real_eq_id, id_eq] at ha_eval
    have hca := hconv_n n a ha1.le
    have hM : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |FN_lin n x + δ * a (pN_lin n x).1| ≤ C + δ * e := by
      intro x hx
      have h1 := hFN_bdd n x hx
      have h2 : |a (pN_lin n x).1| ≤ e := by
        calc |a (pN_lin n x).1| = ‖a (pN_lin n x).1‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖a‖ * ‖(pN_lin n x).1‖ := a.le_opNorm _
          _ ≤ 1 * e := mul_le_mul ha1.le (hpN_bdd n x hx) (norm_nonneg _) zero_le_one
          _ = e := one_mul e
      calc |FN_lin n x + δ * a (pN_lin n x).1|
          ≤ |FN_lin n x| + |δ * a (pN_lin n x).1| := abs_add_le _ _
        _ = |FN_lin n x| + δ * |a (pN_lin n x).1| := by rw [abs_mul, abs_of_pos hδ0]
        _ ≤ C + δ * e := by nlinarith
    have hlip_sum := convexOn_Icc_lipschitz hca hM hr hu hv
    have hlip_F := hFN_lip n hr u hu v hv
    have hdiff : δ * ‖(pN_lin n v).1 - (pN_lin n u).1‖ =
        (FN_lin n v + δ * a (pN_lin n v).1 - (FN_lin n u + δ * a (pN_lin n u).1)) -
        (FN_lin n v - FN_lin n u) := by
      rw [← ha_eval, map_sub]; ring
    have htri : δ * ‖(pN_lin n v).1 - (pN_lin n u).1‖ ≤
        |(FN_lin n v + δ * a (pN_lin n v).1) - (FN_lin n u + δ * a (pN_lin n u).1)| +
        |FN_lin n v - FN_lin n u| := by
      rw [hdiff]
      exact (le_abs_self _).trans (abs_sub _ _)
    have h1r : 0 < 1 - r := by linarith
    have hbound : δ * ‖(pN_lin n v).1 - (pN_lin n u).1‖ ≤
        (2 * (2 * C + δ * e) / (1 - r)) * |v - u| := by
      have : (2 * (C + δ * e) / (1 - r)) * |v - u| + (2 * C / (1 - r)) * |v - u| =
          (2 * (2 * C + δ * e) / (1 - r)) * |v - u| := by ring
      linarith
    have hrw_rhs : 2 * (2 * C + δ * e) / (δ * (1 - r)) * |v - u| =
        ((2 * (2 * C + δ * e) / (1 - r)) * |v - u|) / δ := by
      rw [mul_comm δ (1 - r), ← div_div, div_mul_eq_mul_div]
    rw [hrw_rhs]
    exact (le_div_iff₀ hδ0).mpr (by linarith)
  -- Extract cluster point `(Fstar, pstar)` on `Ioo (-1) 1` via Tychonoff compactness!
  let I : Type := Set.Ioo (-1 : ℝ) 1
  let Kpt : Set (ℝ × V) := Set.Icc (0 : ℝ) C ×ˢ {q : V | ‖q.1‖ ≤ e}
  have hKpt_comp : IsCompact Kpt := isCompact_Icc.prod (isCompact_submodule_norm_le V e)
  let Kbig : Set (I → ℝ × V) := Set.univ.pi (fun _ : I => Kpt)
  have hKbig_comp : IsCompact Kbig := isCompact_univ_pi (fun _ => hKpt_comp)
  let seq : ℕ → (I → ℝ × V) := fun n u => (FN_lin n u.1, pN_lin n u.1)
  have hseq_mem : ∀ n : ℕ, seq n ∈ Kbig := fun n u _ =>
    ⟨⟨interpLin_nonneg (n + 2) (by omega) (Fnode n) (fun _ => norm_nonneg _) ⟨u.2.1.le, u.2.2.le⟩,
      (le_abs_self _).trans (hFN_bdd n u.1 ⟨u.2.1.le, u.2.2.le⟩)⟩,
     hpN_bdd n u.1 ⟨u.2.1.le, u.2.2.le⟩⟩
  obtain ⟨lim, hlim_mem, hlim_clust⟩ :=
    hKbig_comp.exists_clusterPt (f := Filter.map seq atTop)
      (le_principal_iff.mpr (Filter.eventually_map.mpr (Eventually.of_forall hseq_mem)))
  let Fstar : ℝ → ℝ := fun u => if hu : u ∈ Set.Ioo (-1 : ℝ) 1 then (lim ⟨u, hu⟩).1 else 0
  let pstar : ℝ → (X →L[ℝ] ℝ) := fun u => if hu : u ∈ Set.Ioo (-1 : ℝ) 1 then (lim ⟨u, hu⟩).2.1 else 0
  have hpass_le : ∀ {ψ : (I → ℝ × V) → ℝ}, Continuous ψ → (∀ n, ψ (seq n) ≤ 0) → ψ lim ≤ 0 := by
    intro ψ hψ hle
    by_contra hpos
    push Not at hpos
    have hU : ψ ⁻¹' Set.Ioi 0 ∈ 𝓝 lim := hψ.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hpos)
    have hne_f : (𝓝 lim ⊓ Filter.map seq atTop).NeBot := hlim_clust
    have hmem : ψ ⁻¹' Set.Ioi 0 ∩ Set.range seq ∈ 𝓝 lim ⊓ Filter.map seq atTop :=
      Filter.inter_mem_inf hU (Filter.mem_map.mpr (Eventually.of_forall fun n => ⟨n, rfl⟩))
    obtain ⟨_, hgt, n, rfl⟩ := hne_f.nonempty_of_mem hmem
    exact not_lt_of_ge (hle n) hgt
  have hpstar_lip : ∀ {r : ℝ}, r < 1 → ∀ u ∈ Set.Icc (-r) r, ∀ v ∈ Set.Icc (-r) r,
      ‖pstar v - pstar u‖ ≤ (2 * (2 * C + δ * e) / (δ * (1 - r))) * |v - u| := by
    intro r hr u hu v hv
    have huI : u ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hvI : v ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hv.1], by linarith [hv.2]⟩
    let ψ : (I → ℝ × V) → ℝ := fun f =>
      ‖(f (⟨v, hvI⟩ : I)).2.1 - (f (⟨u, huI⟩ : I)).2.1‖ - (2 * (2 * C + δ * e) / (δ * (1 - r))) * |v - u|
    have hψ_cont : Continuous ψ :=
      ((continuous_subtype_val.comp (continuous_snd.comp (continuous_apply (⟨v, hvI⟩ : I)))).sub
        (continuous_subtype_val.comp (continuous_snd.comp (continuous_apply (⟨u, huI⟩ : I))))).norm.sub
        continuous_const
    have hψ_le : ψ lim ≤ 0 := hpass_le hψ_cont fun n => sub_nonpos.mpr (hpN_lip n hr u hu v hv)
    dsimp only [ψ] at hψ_le
    simp only [pstar, huI, hvI, ↓reduceDIte]
    linarith
  have hpstar_cont : ContinuousOn pstar (Set.Ioo (-1 : ℝ) 1) := by
    intro u hu
    rw [Metric.continuousWithinAt_iff]
    intro ε' hε'
    let r : ℝ := (|u| + 1) / 2
    have hu_abs : |u| < 1 := abs_lt.mpr hu
    have hr1 : r < 1 := by dsimp only [r]; linarith
    have hu_lt_r : |u| < r := by dsimp only [r]; linarith
    let Lr : ℝ := 2 * (2 * C + δ * e) / (δ * (1 - r)) + 1
    have hLr : 0 < Lr := by
      have : 0 < 1 - r := by linarith
      positivity
    refine ⟨min (r - |u|) (ε' / Lr), lt_min (by linarith) (div_pos hε' hLr), fun v _ hv => ?_⟩
    rw [Real.dist_eq] at hv
    have hv_abs : |v| ≤ r := by
      have h1 : |v| ≤ |v - u| + |u| := by simpa using abs_add_le (v - u) u
      linarith [lt_min_iff.mp hv]
    have huIcc : u ∈ Set.Icc (-r) r := abs_le.mp hu_lt_r.le
    have hvIcc : v ∈ Set.Icc (-r) r := abs_le.mp hv_abs
    have hlip := hpstar_lip hr1 u huIcc v hvIcc
    rw [dist_eq_norm]
    calc ‖pstar v - pstar u‖ ≤ (2 * (2 * C + δ * e) / (δ * (1 - r))) * |v - u| := hlip
      _ ≤ Lr * |v - u| := mul_le_mul_of_nonneg_right (by dsimp only [Lr]; linarith) (abs_nonneg _)
      _ < Lr * (ε' / Lr) := mul_lt_mul_of_pos_left (lt_min_iff.mp hv).2 hLr
      _ = ε' := mul_div_cancel₀ _ hLr.ne'
  have hpstar_mem_small : ∀ u ∈ Set.Ioo (-1 : ℝ) 1, pstar u ∈ V ∧ ‖pstar u‖ ≤ e := by
    intro u hu
    simp only [pstar, hu, ↓reduceDIte]
    exact ⟨(lim ⟨u, hu⟩).2.2, (hlim_mem ⟨u, hu⟩ (Set.mem_univ _)).2⟩
  have hFstar_eq_and_attains : ∀ u ∈ Set.Ioo (-1 : ℝ) 1,
      Fstar u = ‖L u + pstar u‖ ∧
      ∃ x : X, ‖x‖ ≤ 1 ∧ (L u + pstar u) x = ‖L u + pstar u‖ := by
    intro u hu
    let uI : I := ⟨u, hu⟩
    let filt : Filter ℕ :=
      Filter.comap (fun n => (FN_lin n u, pN_lin n u)) (𝓝 (lim uI)) ⊓ atTop
    have hfilt_ne : filt.NeBot := by
      have h1 : ClusterPt (lim uI) (Filter.map (fun n => (FN_lin n u, pN_lin n u)) atTop) :=
        hlim_clust.map (continuous_apply uI).continuousAt tendsto_map
      change (𝓝 (lim uI) ⊓ Filter.map (fun n => (FN_lin n u, pN_lin n u)) atTop).NeBot at h1
      rw [Filter.inf_neBot_iff]
      intro S hS T hT
      obtain ⟨U, hU, hUS⟩ := Filter.mem_comap.mp hS
      have hne_m : (U ∩ (fun n => (FN_lin n u, pN_lin n u)) '' T).Nonempty := h1.nonempty_of_mem
        (Filter.inter_mem_inf hU (Filter.mem_map.mpr (Filter.mem_of_superset hT fun n hn => ⟨n, hn, rfl⟩)))
      obtain ⟨_, hU', n, hnT, rfl⟩ := hne_m
      exact ⟨n, hUS hU', hnT⟩
    let idx_of (n : ℕ) : Fin (n + 1) :=
      let s : ℝ := (u + 1) / 2 * ((n + 2 : ℕ) : ℝ)
      let k : ℕ := min (max (Nat.floor s) 1) (n + 1)
      ⟨k - 1, by omega⟩
    let node_of (n : ℕ) : Fin (n + 3) := ⟨(idx_of n).1 + 1, by omega⟩
    have hnode_close : ∀ᶠ n : ℕ in atTop, |meshPt (n + 2) (node_of n) - u| ≤ 2 / ((n : ℝ) + 2) := by
      have hpos1 : 0 < (u + 1) / 2 := by linarith [hu.1]
      have hpos2 : 0 < (1 - u) / 2 := by linarith [hu.2]
      obtain ⟨N₁, hN₁⟩ := exists_nat_gt (1 / ((u + 1) / 2))
      obtain ⟨N₂, hN₂⟩ := exists_nat_gt (1 / ((1 - u) / 2))
      filter_upwards [Filter.Ici_mem_atTop (max N₁ N₂)] with n hn
      have hn1 : (N₁ : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hn
      have hn2 : (N₂ : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hn
      set s : ℝ := (u + 1) / 2 * ((n + 2 : ℕ) : ℝ)
      have hs_ge1 : 1 ≤ s := by
        have h1 : 1 < (u + 1) / 2 * (N₁ : ℝ) := (div_lt_iff₀ hpos1).mp hN₁ |>.trans_eq (mul_comm _ _)
        have h2 : (N₁ : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by push_cast; linarith
        dsimp only [s]
        nlinarith
      have hs_le : s < ((n + 2 : ℕ) : ℝ) - 1 := by
        have h1 : 1 < (1 - u) / 2 * (N₂ : ℝ) := (div_lt_iff₀ hpos2).mp hN₂ |>.trans_eq (mul_comm _ _)
        have h2 : (N₂ : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by push_cast; linarith
        have h3 : (1 - u) / 2 * ((n + 2 : ℕ) : ℝ) > 1 := by nlinarith
        have hsum : s + (1 - u) / 2 * ((n + 2 : ℕ) : ℝ) = ((n + 2 : ℕ) : ℝ) := by
          dsimp only [s]; ring
        linarith
      have hfl1 : 1 ≤ Nat.floor s := Nat.le_floor (by simpa using hs_ge1)
      have hfl2 : Nat.floor s ≤ n + 1 := by
        have : Nat.floor s < n + 2 := (Nat.floor_lt (by linarith)).mpr (by linarith)
        omega
      have hnode_val : (node_of n).1 = Nat.floor s := by
        dsimp only [node_of, idx_of]
        have hmax : max (Nat.floor s) 1 = Nat.floor s := max_eq_left hfl1
        have hmin : min (Nat.floor s) (n + 1) = Nat.floor s := min_eq_left hfl2
        rw [hmax, hmin]; omega
      unfold meshPt
      rw [hnode_val]
      have hNpos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
      have heq : -1 + 2 * (Nat.floor s : ℝ) / ((n + 2 : ℕ) : ℝ) - u =
          2 * ((Nat.floor s : ℝ) - s) / ((n + 2 : ℕ) : ℝ) := by
        dsimp only [s]; field_simp [hNpos.ne']; ring
      rw [heq, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hNpos]
      have hfl_diff : |(Nat.floor s : ℝ) - s| ≤ 1 := by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le (by linarith)))]
        linarith [Nat.lt_floor_add_one s]
      have hcast : ((n + 2 : ℕ) : ℝ) = (n : ℝ) + 2 := by push_cast; ring
      rw [hcast]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    have htend_node : Tendsto (fun n => meshPt (n + 2) (node_of n)) filt (𝓝 u) := by
      have htend_atTop : Tendsto (fun n => meshPt (n + 2) (node_of n)) atTop (𝓝 u) := by
        rw [Metric.tendsto_nhds]
        intro ε' hε'
        obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 / ε')
        filter_upwards [hnode_close, Filter.Ici_mem_atTop N₀] with n hn_cl hn0
        rw [Real.dist_eq]
        have h1 : 2 / ((n : ℝ) + 2) < ε' := by
          rw [div_lt_iff₀ (by positivity)]
          have h2 : 2 < ε' * (N₀ : ℝ) := (div_lt_iff₀ hε').mp hN₀ |>.trans_eq (mul_comm _ _)
          have h3 : (N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn0
          nlinarith
        exact hn_cl.trans_lt h1
      exact htend_atTop.mono_left inf_le_right
    have htend_Fp : Tendsto (fun n => (FN_lin n u, pN_lin n u)) filt (𝓝 (lim uI)) :=
      tendsto_comap.mono_left inf_le_left
    let r : ℝ := (|u| + 1) / 2
    have hu_abs : |u| < 1 := abs_lt.mpr hu
    have hr1 : r < 1 := by dsimp only [r]; linarith
    have hu_lt_r : |u| < r := by dsimp only [r]; linarith
    have hev_in_r : ∀ᶠ n in filt, meshPt (n + 2) (node_of n) ∈ Set.Icc (-r) r := by
      filter_upwards [htend_node.eventually (Metric.ball_mem_nhds u (sub_pos.mpr hu_lt_r))] with n hn
      rw [Real.dist_eq] at hn
      exact abs_le.mp (by have := abs_add_le (meshPt (n + 2) (node_of n) - u) u; simpa using this.trans (by linarith))
    have htend_Fnode : Tendsto (fun n => Fnode n (node_of n)) filt (𝓝 (lim uI).1) := by
      have hdiff0 : Tendsto (fun n => Fnode n (node_of n) - FN_lin n u) filt (𝓝 0) := by
        refine squeeze_zero_norm' ?_ (by
          simpa using ((htend_node.sub (tendsto_const_nhds (x := u))).norm.const_mul (2 * C / (1 - r))))
        filter_upwards [hev_in_r] with n hn
        rw [← interpLin_meshPt (n + 2) (by omega) (Fnode n) (node_of n)]
        exact hFN_lip n hr1 u (abs_le.mp hu_lt_r.le) (meshPt (n + 2) (node_of n)) hn
      have hF_lin : Tendsto (fun n => FN_lin n u) filt (𝓝 (lim uI).1) :=
        continuous_fst.continuousAt.tendsto.comp htend_Fp
      simpa using hdiff0.add hF_lin
    have htend_pnode : Tendsto (fun n => (pN n (node_of n)).1) filt (𝓝 (lim uI).2.1) := by
      have hdiff0 : Tendsto (fun n => (pN n (node_of n)).1 - (pN_lin n u).1) filt (𝓝 0) := by
        refine squeeze_zero_norm' ?_ (by
          simpa using ((htend_node.sub (tendsto_const_nhds (x := u))).norm.const_mul
            (2 * (2 * C + δ * e) / (δ * (1 - r)))))
        filter_upwards [hev_in_r] with n hn
        rw [← interpLin_meshPt (n + 2) (by omega) (pN n) (node_of n)]
        exact hpN_lip n hr1 u (abs_le.mp hu_lt_r.le) (meshPt (n + 2) (node_of n)) hn
      have hp_lin : Tendsto (fun n => (pN_lin n u).1) filt (𝓝 (lim uI).2.1) :=
        (continuous_subtype_val.comp continuous_snd).continuousAt.tendsto.comp htend_Fp
      simpa using hdiff0.add hp_lin
    have htend_row : Tendsto (fun n => L (meshPt (n + 2) (node_of n)) + (pN n (node_of n)).1)
        filt (𝓝 (L u + (lim uI).2.1)) :=
      (tendsto_const_nhds.add (htend_node.smul tendsto_const_nhds)).add htend_pnode
    have hF_eq : Fstar u = ‖L u + pstar u‖ := by
      simp only [Fstar, pstar, hu, ↓reduceDIte]
      exact tendsto_nhds_unique htend_Fnode htend_row.norm
    have hnormer_n : ∀ n : ℕ, ∃ (z : StrongDual ℝ (StrongDual ℝ X)) (e₀ : E),
        ‖z‖ ≤ 1 ∧ ‖e₀.1‖ ≤ 2 ∧
        z (L (meshPt (n + 2) (node_of n)) + (pN n (node_of n)).1) =
          ‖L (meshPt (n + 2) (node_of n)) + (pN n (node_of n)).1‖ ∧
        ∀ φ : X →L[ℝ] ℝ, |z φ - φ e₀.1| ≤ δ * ‖φ‖ := by
      intro n
      obtain ⟨z, e₀, he₀E, hz1, hzR, hzdist⟩ := hpN_normer n (idx_of n)
      have he2 : ‖e₀‖ ≤ 2 := by
        by_contra hgt; push Not at hgt
        obtain ⟨φ, hφ1, hφe⟩ := exists_dual_vector ℝ e₀ (by intro h0; simp [h0] at hgt; linarith)
        have h1 : |z φ| ≤ 1 := by
          calc |z φ| = ‖z φ‖ := (Real.norm_eq_abs _).symm
            _ ≤ ‖z‖ * ‖φ‖ := z.le_opNorm φ
            _ ≤ 1 * 1 := mul_le_mul hz1 hφ1.le (norm_nonneg _) zero_le_one
            _ = 1 := one_mul 1
        have h2 : |z φ - ‖e₀‖| ≤ δ := by
          have := hzdist φ; rw [hφe, hφ1, mul_one] at this; exact this
        have h3 : ‖e₀‖ - |z φ| ≤ |z φ - ‖e₀‖| := by
          rw [abs_sub_comm]
          have := abs_sub_abs_le_abs_sub ‖e₀‖ (z φ)
          rw [abs_of_nonneg (norm_nonneg e₀)] at this; exact this
        linarith
      exact ⟨z, ⟨e₀, he₀E⟩, hz1, he2, hzR, hzdist⟩
    choose zn en hzn1 hen2 hzn_eq hzn_dist using hnormer_n
    let Bz : Set (WeakDual ℝ (StrongDual ℝ X) × E) :=
      {w : WeakDual ℝ (StrongDual ℝ X) | ‖WeakDual.toStrongDual w‖ ≤ 1} ×ˢ
        {e₀ : E | ‖e₀.1‖ ≤ 2}
    have hBz_comp : IsCompact Bz :=
      (weakDual_isCompact_norm_le (Y := StrongDual ℝ X) 1).prod
        (isCompact_submodule_norm_le E 2)
    let zeSeq : ℕ → WeakDual ℝ (StrongDual ℝ X) × E :=
      fun n => (StrongDual.toWeakDual (zn n), en n)
    have hze_mem : ∀ n : ℕ, zeSeq n ∈ Bz := fun n => ⟨hzn1 n, hen2 n⟩
    obtain ⟨⟨wz, e_lim⟩, hze_lim_mem, hze_clust⟩ :=
      hBz_comp.exists_clusterPt (f := Filter.map zeSeq filt)
        (le_principal_iff.mpr (Filter.eventually_map.mpr (Eventually.of_forall hze_mem)))
    let z_lim : StrongDual ℝ (StrongDual ℝ X) := WeakDual.toStrongDual wz
    have hz_lim1 : ‖z_lim‖ ≤ 1 := hze_lim_mem.1
    have hz_lim_dist : ∀ φ : X →L[ℝ] ℝ, |z_lim φ - φ e_lim.1| ≤ δ * ‖φ‖ := by
      intro φ
      let ψ : WeakDual ℝ (StrongDual ℝ X) × E → ℝ :=
        fun q => |WeakDual.toStrongDual q.1 φ - φ q.2.1| - δ * ‖φ‖
      have hψ_cont : Continuous ψ :=
        (((WeakDual.eval_continuous φ).comp continuous_fst).sub
          (φ.continuous.comp (continuous_subtype_val.comp continuous_snd))).abs.sub continuous_const
      by_contra hgt; push Not at hgt
      have hU : ψ ⁻¹' Set.Ioi 0 ∈ 𝓝 (wz, e_lim) :=
        hψ_cont.continuousAt.preimage_mem_nhds (Ioi_mem_nhds (sub_pos.mpr hgt))
      have hne_f : (𝓝 (wz, e_lim) ⊓ Filter.map zeSeq filt).NeBot := hze_clust
      have hmem : ψ ⁻¹' Set.Ioi 0 ∩ Set.range zeSeq ∈ 𝓝 (wz, e_lim) ⊓ Filter.map zeSeq filt :=
        Filter.inter_mem_inf hU (Filter.mem_map.mpr (Eventually.of_forall fun n => ⟨n, rfl⟩))
      obtain ⟨_, hpos, n, rfl⟩ := hne_f.nonempty_of_mem hmem
      have hle := hzn_dist n φ
      have hpos' : 0 < |zn n φ - φ (en n).1| - δ * ‖φ‖ := hpos
      linarith
    have hz_lim_R : z_lim (L u + pstar u) = ‖L u + pstar u‖ := by
      set R0 : X →L[ℝ] ℝ := L u + pstar u
      have hR0_eq : R0 = L u + (lim uI).2.1 := by simp only [R0, pstar, uI, hu, ↓reduceDIte]
      by_contra hne
      set gap : ℝ := |z_lim R0 - ‖R0‖|
      have hgap : 0 < gap := abs_pos.mpr (sub_ne_zero.mpr hne)
      let U : Set (WeakDual ℝ (StrongDual ℝ X) × E) :=
        {q | |WeakDual.toStrongDual q.1 R0 - z_lim R0| < gap / 3}
      have hU_nhds : U ∈ 𝓝 (wz, e_lim) := by
        have hc : Continuous (fun q : WeakDual ℝ (StrongDual ℝ X) × E =>
            |WeakDual.toStrongDual q.1 R0 - z_lim R0|) :=
          (((WeakDual.eval_continuous R0).comp continuous_fst).sub continuous_const).abs
        exact hc.continuousAt.preimage_mem_nhds
          (Iio_mem_nhds (by simp only [z_lim, sub_self, abs_zero]; linarith))
      have hev_row : ∀ᶠ n in filt,
          ‖(L (meshPt (n + 2) (node_of n)) + (pN n (node_of n)).1) - R0‖ < gap / 3 := by
        rw [hR0_eq]
        filter_upwards [htend_row.eventually (Metric.ball_mem_nhds _ (by linarith : 0 < gap / 3))] with n hn
        simpa [dist_eq_norm] using hn
      have hne_f : (𝓝 (wz, e_lim) ⊓ Filter.map zeSeq filt).NeBot := hze_clust
      have hmem : U ∩ zeSeq '' {n | ‖(L (meshPt (n + 2) (node_of n)) + (pN n (node_of n)).1) - R0‖ < gap / 3} ∈
          𝓝 (wz, e_lim) ⊓ Filter.map zeSeq filt :=
        Filter.inter_mem_inf hU_nhds (Filter.mem_map.mpr (hev_row.mono fun n hn => ⟨n, hn, rfl⟩))
      obtain ⟨_, hU1, n, hrow_n, rfl⟩ := hne_f.nonempty_of_mem hmem
      set Rn : X →L[ℝ] ℝ := L (meshPt (n + 2) (node_of n)) + (pN n (node_of n)).1
      have h1 : |zn n R0 - z_lim R0| < gap / 3 := hU1
      have h2 : |zn n Rn - zn n R0| < gap / 3 := by
        rw [← map_sub]
        calc |zn n (Rn - R0)| = ‖zn n (Rn - R0)‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖zn n‖ * ‖Rn - R0‖ := (zn n).le_opNorm _
          _ ≤ 1 * ‖Rn - R0‖ := mul_le_mul_of_nonneg_right (hzn1 n) (norm_nonneg _)
          _ = ‖Rn - R0‖ := one_mul _
          _ < gap / 3 := hrow_n
      have h3 : |‖Rn‖ - ‖R0‖| < gap / 3 := (abs_norm_sub_norm_le Rn R0).trans_lt hrow_n
      have h4 : zn n Rn = ‖Rn‖ := hzn_eq n
      have htri : |z_lim R0 - ‖R0‖| ≤ |z_lim R0 - zn n R0| + |zn n R0 - zn n Rn| + |‖Rn‖ - ‖R0‖| := by
        rw [← h4]
        have := abs_sub_le (z_lim R0) (zn n R0) ‖R0‖
        have := abs_sub_le (zn n R0) (zn n Rn) ‖R0‖
        linarith
      rw [abs_sub_comm (z_lim R0) (zn n R0), abs_sub_comm (zn n R0) (zn n Rn)] at htri
      dsimp only [gap] at h1 h2 h3
      linarith
    exact ⟨hF_eq, (head_support_and_attains_of_bidual_normer j hj E hδ0.le hδ1 J hJ
      (L u + pstar u) z_lim e_lim.1 e_lim.2 hz_lim1 hz_lim_R hz_lim_dist).2⟩
  have hconv_star : ∀ a : StrongDual ℝ (StrongDual ℝ X), ‖a‖ ≤ 1 →
      ConvexOn ℝ (Set.Ioo (-1 : ℝ) 1) (fun u => ‖L u + pstar u‖ + δ * a (pstar u)) := by
    intro a ha
    refine ⟨convex_Ioo (-1 : ℝ) 1, fun x hx y hy c d hc hd hcd => ?_⟩
    have hxy : c • x + d • y ∈ Set.Ioo (-1 : ℝ) 1 := convex_Ioo (-1 : ℝ) 1 hx hy hc hd hcd
    dsimp only
    rw [← (hFstar_eq_and_attains x hx).1, ← (hFstar_eq_and_attains y hy).1,
      ← (hFstar_eq_and_attains (c • x + d • y) hxy).1]
    let ψ : (I → ℝ × V) → ℝ := fun f =>
      ((f ⟨c • x + d • y, hxy⟩).1 + δ * a (f ⟨c • x + d • y, hxy⟩).2.1) -
        (c * ((f ⟨x, hx⟩).1 + δ * a (f ⟨x, hx⟩).2.1) + d * ((f ⟨y, hy⟩).1 + δ * a (f ⟨y, hy⟩).2.1))
    have hψ_cont : Continuous ψ := by
      have hterm (u : I) : Continuous (fun f : I → ℝ × V => (f u).1 + δ * a (f u).2.1) :=
        (continuous_fst.comp (continuous_apply u)).add
          (continuous_const.mul (a.continuous.comp
            (continuous_subtype_val.comp (continuous_snd.comp (continuous_apply u)))))
      exact (hterm ⟨c • x + d • y, hxy⟩).sub
        ((continuous_const.mul (hterm ⟨x, hx⟩)).add (continuous_const.mul (hterm ⟨y, hy⟩)))
    have hψ_le : ψ lim ≤ 0 := hpass_le hψ_cont fun n => by
      have hcn := (hconv_n n a ha).2 ⟨hx.1.le, hx.2.le⟩ ⟨hy.1.le, hy.2.le⟩ hc hd hcd
      dsimp only [ψ, seq]
      simp only [smul_eq_mul] at hcn ⊢
      linarith
    dsimp only [ψ] at hψ_le
    simp only [Fstar, pstar, hx, hy, hxy, ↓reduceDIte]
    simp only [smul_eq_mul] at hψ_le ⊢
    linarith
  exact ⟨V, inferInstance, pstar, hpstar_cont, hpstar_mem_small,
    fun u hu => (hFstar_eq_and_attains u hu).2, hconv_star⟩

end FiniteRankC0Subspaces.AngularMesh
