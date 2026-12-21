/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Multivariate Gaussian Measure, Exact Moments, and Convolution Estimates (the core construction)

Provides the Gaussian calculus foundation for the core construction-local-gaussian.md`:
1. Centered `d`-dimensional Gaussian measure `gaussMeas d s` (covariance `s I_d`) and density
   `gaussDens d s z = ∏ i, gaussianPDFReal 0 s.toNNReal (z i)` on `EuclideanSpace ℝ (Fin d)`.
2. Exact moments (`mass = 1`, `mean = 0`, `covariance = s I_d`, `E[‖z‖²] = d s`,
   `E[‖z‖⁴] = d (d + 2) s²`, odd radial moments `= 0`), reflection invariance `gaussMeas_map_neg`,
   and convolution semigroup `gaussMeas_add_map`.
3. Elementary comparison `‖z‖ * gaussDens d s z ≤ gaussDimConst d * √s * gaussDens d (2 * s) z`
   with `gaussDimConst d = 2 * (√2)^d = 2^(1 + d / 2)`.
4. Linear-growth integrability, semigroup `gaussConv s (gaussConv t f) = gaussConv (s + t) f`,
   Jensen norm bound, uniform local Lipschitz equicontinuity on `closedBall 0 R₀`, dominated
   convergence, variance-exchange identity for `H_{2s} - H_s`, and signed-density monotonicity.
-/

@[expose] public section

namespace FiniteRankC0Subspaces.GaussianMoments

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace Topology

/-! ### Part 1: Centered `d`-dimensional Gaussian measure and density -/

/-- Centered `d`-dimensional Gaussian probability measure of covariance `s I_d` on
`EuclideanSpace ℝ (Fin d)` (for `s > 0`; Dirac at `0` for `s ≤ 0`). -/
noncomputable def gaussMeas (d : ℕ) (s : ℝ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (Measure.pi (fun _ : Fin d => gaussianReal 0 s.toNNReal)).map
    (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d))

/-- Centered `d`-dimensional Gaussian density of covariance `s I_d` on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def gaussDens (d : ℕ) (s : ℝ) (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∏ i : Fin d, gaussianPDFReal 0 s.toNNReal (z i)

/-- Dimension constant `C = 2 * (√2)^d = 2^(1 + d / 2)` from the core construction. -/
noncomputable def gaussDimConst (d : ℕ) : ℝ := 2 * (Real.sqrt 2) ^ d

/-- Gaussian convolution `(P_s f)(u) = ∫ z, f (u + z) ∂(gaussMeas d s)`. -/
noncomputable def gaussConv {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : ℝ) (f : EuclideanSpace ℝ (Fin d) → E) (u : EuclideanSpace ℝ (Fin d)) : E :=
  ∫ z, f (u + z) ∂gaussMeas d s

/-- Linear Gaussian moment map `H_s v = s⁻¹ • ∫ z, ⟪v, z⟫ • p (u₀ + z) ∂(gaussMeas d s)`. -/
noncomputable def momentMap {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : ℝ) (p : EuclideanSpace ℝ (Fin d) → E) (u₀ v : EuclideanSpace ℝ (Fin d)) : E :=
  s⁻¹ • ∫ z, ⟪v, z⟫ • p (u₀ + z) ∂gaussMeas d s

theorem gaussDimConst_pos (d : ℕ) : 0 < gaussDimConst d := by
  dsimp only [gaussDimConst]; positivity

theorem gaussDimConst_eq_rpow (d : ℕ) :
    gaussDimConst d = (2 : ℝ) ^ (1 + (d : ℝ) / 2) := by
  dsimp only [gaussDimConst]
  rw [Real.rpow_add zero_lt_two, Real.rpow_one, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
    ← Real.rpow_mul zero_le_two]
  congr 2; ring

theorem continuous_toLp (d : ℕ) :
    Continuous (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous

theorem measurable_gaussDens (d : ℕ) (s : ℝ) : Measurable (gaussDens d s) :=
  Finset.measurable_prod _ fun i _ =>
    (measurable_gaussianPDFReal 0 s.toNNReal).comp (PiLp.continuous_apply 2 _ i).measurable

theorem lintegral_fin_prod_eq_prod {n : ℕ} {μ : Fin n → Measure ℝ} [∀ i, SigmaFinite (μ i)]
    (f : Fin n → ℝ → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : Fin n → ℝ, ∏ i, f i (x i) ∂Measure.pi μ = ∏ i, ∫⁻ x, f i x ∂μ i := by
  induction n with
  | zero => simp
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    have hmp : MeasurePreserving e.symm ((μ 0).prod (Measure.pi fun i : Fin n => μ i.succ))
        (Measure.pi μ) := (measurePreserving_piFinSuccAbove μ 0).symm
    have hstep : ∫⁻ x : Fin (n + 1) → ℝ, ∏ i, f i (x i) ∂Measure.pi μ =
        ∫⁻ p : ℝ × (Fin n → ℝ), f 0 p.1 * ∏ i : Fin n, f i.succ (p.2 i)
          ∂(μ 0).prod (Measure.pi fun i : Fin n => μ i.succ) := by
      rw [← hmp.lintegral_comp_emb e.symm.measurableEmbedding]
      refine lintegral_congr fun p => ?_
      simp [e, Fin.prod_univ_succ]
    have hprod_meas : Measurable (fun x : Fin n → ℝ => ∏ i : Fin n, f i.succ (x i)) :=
      Finset.measurable_prod _ fun i _ => (hf i.succ).comp (measurable_pi_apply i)
    rw [hstep, lintegral_prod_mul (f := f 0) (g := fun x : Fin n → ℝ => ∏ i : Fin n, f i.succ (x i))
      (hf 0).aemeasurable hprod_meas.aemeasurable,
      ih (fun i => f i.succ) (fun i => hf i.succ), Fin.prod_univ_succ]

theorem isProbabilityMeasure_gaussMeas (d : ℕ) (s : ℝ) :
    IsProbabilityMeasure (gaussMeas d s) := by
  constructor
  rw [gaussMeas, Measure.map_apply (continuous_toLp d).measurable MeasurableSet.univ, Set.preimage_univ]
  exact measure_univ

theorem gaussDens_nonneg (d : ℕ) (s : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    0 ≤ gaussDens d s z :=
  Finset.prod_nonneg fun i _ => gaussianPDFReal_nonneg 0 s.toNNReal (z i)

theorem gaussDens_eq_exp (d : ℕ) {s : ℝ} (hs : 0 < s) (z : EuclideanSpace ℝ (Fin d)) :
    gaussDens d s z =
      ((Real.sqrt (2 * Real.pi * s)) ^ d)⁻¹ * Real.exp (-‖z‖ ^ 2 / (2 * s)) := by
  dsimp only [gaussDens]
  have hs_coe : ((s.toNNReal : NNReal) : ℝ) = s := Real.coe_toNNReal s hs.le
  have hterm : ∀ i : Fin d, gaussianPDFReal 0 s.toNNReal (z i) =
      (Real.sqrt (2 * Real.pi * s))⁻¹ * Real.exp (-(z i) ^ 2 / (2 * s)) := by
    intro i
    simp [gaussianPDFReal_def, hs_coe]
  simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    inv_pow, ← Real.exp_sum]
  congr 2
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs, neg_div, Finset.sum_neg_distrib, ← Finset.sum_div]

theorem norm_mul_gaussDens_le (d : ℕ) {s : ℝ} (hs : 0 < s) (z : EuclideanSpace ℝ (Fin d)) :
    ‖z‖ * gaussDens d s z ≤ gaussDimConst d * Real.sqrt s * gaussDens d (2 * s) z := by
  rw [gaussDens_eq_exp d hs, gaussDens_eq_exp d (by linarith : 0 < 2 * s)]
  set y : ℝ := ‖z‖ / Real.sqrt s
  have hsqrt_s : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  have hy_bound : y ≤ 2 * Real.exp (y ^ 2 / 4) := by
    have h1 : 1 + y ^ 2 / 4 ≤ Real.exp (y ^ 2 / 4) := by
      have := Real.add_one_le_exp (y ^ 2 / 4); linarith
    have h2 : y ≤ 2 * (1 + y ^ 2 / 4) := by nlinarith [sq_nonneg (y - 2)]
    linarith
  have hz_eq : ‖z‖ = y * Real.sqrt s := by dsimp only [y]; rw [div_mul_cancel₀ _ hsqrt_s.ne']
  have hy_sq : y ^ 2 / 4 = ‖z‖ ^ 2 / (4 * s) := by
    dsimp only [y]; rw [div_pow, Real.sq_sqrt hs.le]; ring
  have hexp_split : Real.exp (-‖z‖ ^ 2 / (2 * s)) * Real.exp (y ^ 2 / 4) =
      Real.exp (-‖z‖ ^ 2 / (2 * (2 * s))) := by
    rw [← Real.exp_add, hy_sq]; congr 1; ring
  have hsqrt_ratio : (Real.sqrt (2 * Real.pi * (2 * s))) ^ d =
      (Real.sqrt 2) ^ d * (Real.sqrt (2 * Real.pi * s)) ^ d := by
    rw [← mul_pow, ← Real.sqrt_mul zero_le_two]
    congr 2; ring
  have hden2_pos : 0 < (Real.sqrt 2) ^ d := by positivity
  have hinv_eq : ((Real.sqrt (2 * Real.pi * s)) ^ d)⁻¹ =
      (Real.sqrt 2) ^ d * ((Real.sqrt (2 * Real.pi * (2 * s))) ^ d)⁻¹ := by
    rw [hsqrt_ratio, mul_inv, ← mul_assoc, mul_inv_cancel₀ hden2_pos.ne', one_mul]
  dsimp only [gaussDimConst]
  have hstep : y * Real.sqrt s * ((Real.sqrt 2) ^ d * ((Real.sqrt (2 * Real.pi * (2 * s))) ^ d)⁻¹ *
      Real.exp (-‖z‖ ^ 2 / (2 * s))) ≤
      (2 * Real.exp (y ^ 2 / 4)) * Real.sqrt s * ((Real.sqrt 2) ^ d *
        ((Real.sqrt (2 * Real.pi * (2 * s))) ^ d)⁻¹ * Real.exp (-‖z‖ ^ 2 / (2 * s))) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hy_bound hsqrt_s.le) (by positivity)
  have hsimpl : (2 * Real.exp (y ^ 2 / 4)) * Real.sqrt s * ((Real.sqrt 2) ^ d *
      ((Real.sqrt (2 * Real.pi * (2 * s))) ^ d)⁻¹ * Real.exp (-‖z‖ ^ 2 / (2 * s))) =
      2 * (Real.sqrt 2) ^ d * Real.sqrt s *
        (((Real.sqrt (2 * Real.pi * (2 * s))) ^ d)⁻¹ * Real.exp (-‖z‖ ^ 2 / (2 * (2 * s)))) := by
    rw [← hexp_split]; ring
  calc ‖z‖ * (((Real.sqrt (2 * Real.pi * s)) ^ d)⁻¹ * Real.exp (-‖z‖ ^ 2 / (2 * s)))
      = y * Real.sqrt s * ((Real.sqrt 2) ^ d * ((Real.sqrt (2 * Real.pi * (2 * s))) ^ d)⁻¹ *
          Real.exp (-‖z‖ ^ 2 / (2 * s))) := by
            rw [hinv_eq]
            conv_lhs => arg 1; rw [hz_eq]
    _ ≤ 2 * (Real.sqrt 2) ^ d * Real.sqrt s *
          (((Real.sqrt (2 * Real.pi * (2 * s))) ^ d)⁻¹ * Real.exp (-‖z‖ ^ 2 / (2 * (2 * s)))) := by
            linarith

/-- Expressing `gaussMeas d s` (`s > 0`) as `volume.withDensity (ofReal ∘ gaussDens d s)`. -/
theorem gaussMeas_eq_withDensity (d : ℕ) {s : ℝ} (hs : 0 < s) :
    gaussMeas d s = volume.withDensity (fun z => ENNReal.ofReal (gaussDens d s z)) := by
  have hs_ne : s.toNNReal ≠ 0 := by
    intro h0
    have : s ≤ 0 := Real.toNNReal_eq_zero.mp h0
    linarith
  have hpi : Measure.pi (fun _ : Fin d => gaussianReal 0 s.toNNReal) =
      (volume : Measure (Fin d → ℝ)).withDensity
        (fun x => ENNReal.ofReal (∏ i : Fin d, gaussianPDFReal 0 s.toNNReal (x i))) := by
    refine Measure.pi_eq fun S hS => ?_
    have hmeas_set : MeasurableSet (Set.univ.pi S) := MeasurableSet.univ_pi hS
    rw [withDensity_apply _ hmeas_set]
    have hprod_ind : ∀ x : Fin d → ℝ,
        (Set.univ.pi S).indicator
          (fun x => ENNReal.ofReal (∏ i : Fin d, gaussianPDFReal 0 s.toNNReal (x i))) x =
        ∏ i : Fin d, (S i).indicator (fun r => ENNReal.ofReal (gaussianPDFReal 0 s.toNNReal r)) (x i) := by
      intro x
      by_cases hx : x ∈ Set.univ.pi S
      · rw [Set.indicator_of_mem hx, ENNReal.ofReal_prod_of_nonneg
          (fun i _ => gaussianPDFReal_nonneg 0 s.toNNReal (x i))]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [Set.indicator_of_mem (hx i (Set.mem_univ i))]
      · rw [Set.indicator_of_notMem hx]
        simp only [Set.mem_univ_pi, not_forall] at hx
        obtain ⟨i₀, hi₀⟩ := hx
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ _)
    rw [← lintegral_indicator hmeas_set]
    simp_rw [hprod_ind]
    rw [show (volume : Measure (Fin d → ℝ)) = Measure.pi (fun _ : Fin d => (volume : Measure ℝ)) from rfl]
    rw [lintegral_fin_prod_eq_prod _ fun i =>
      (measurable_gaussianPDFReal 0 s.toNNReal).ennreal_ofReal.indicator (hS i)]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [lintegral_indicator (hS i), gaussianReal_of_var_ne_zero 0 hs_ne,
      withDensity_apply _ (hS i)]
    rfl
  dsimp only [gaussMeas]
  rw [hpi]
  let e := (MeasurableEquiv.toLp 2 (Fin d → ℝ))
  have hmp : MeasurePreserving e volume volume := PiLp.volume_preserving_toLp (Fin d)
  ext A hA
  change (Measure.map e ((volume : Measure (Fin d → ℝ)).withDensity
    (fun x => ENNReal.ofReal (∏ i : Fin d, gaussianPDFReal 0 s.toNNReal (x i))))) A =
    (volume.withDensity (fun z => ENNReal.ofReal (gaussDens d s z))) A
  rw [Measure.map_apply e.measurable hA, withDensity_apply _ (e.measurable hA),
    withDensity_apply _ hA]
  have h1 := hmp.setLIntegral_comp_preimage_emb e.measurableEmbedding
    (fun z => ENNReal.ofReal (gaussDens d s z)) A
  simpa [e, gaussDens] using h1

/-- Integral against `gaussMeas d s` (`s > 0`) equals density-weighted Lebesgue integral. -/
theorem integral_gaussMeas_eq_density {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : ℝ} (hs : 0 < s) (f : EuclideanSpace ℝ (Fin d) → E) :
    ∫ z, f z ∂gaussMeas d s = ∫ z, gaussDens d s z • f z ∂volume := by
  rw [gaussMeas_eq_withDensity d hs, integral_withDensity_eq_integral_toReal_smul]
  · refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (gaussDens_nonneg d s z)]
  · exact (measurable_gaussDens d s).ennreal_ofReal
  · exact Eventually.of_forall fun _ => ENNReal.ofReal_lt_top

/-- Reflection invariance: `gaussMeas d s` is preserved by `z ↦ -z`. -/
theorem gaussMeas_map_neg (d : ℕ) (s : ℝ) :
    (gaussMeas d s).map (fun z => -z) = gaussMeas d s := by
  dsimp only [gaussMeas]
  rw [Measure.map_map continuous_neg.measurable (continuous_toLp d).measurable]
  have hcomp : (fun z : EuclideanSpace ℝ (Fin d) => -z) ∘
      (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) =
      (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) ∘ (fun x : Fin d → ℝ => -x) := by
    ext x i; rfl
  rw [hcomp, ← Measure.map_map (continuous_toLp d).measurable continuous_neg.measurable]
  congr 1
  symm
  refine Measure.pi_eq fun S hS => ?_
  rw [Measure.map_apply continuous_neg.measurable (MeasurableSet.univ_pi hS)]
  have hpre : (fun x : Fin d → ℝ => -x) ⁻¹' Set.univ.pi S = Set.univ.pi (fun i => Neg.neg ⁻¹' S i) := by
    ext x; simp
  rw [hpre, Measure.pi_pi]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hneg := gaussianReal_map_neg (μ := 0) (v := s.toNNReal)
  rw [neg_zero] at hneg
  have := Measure.ext_iff.mp hneg (S i) (hS i)
  rw [Measure.map_apply continuous_neg.measurable (hS i)] at this
  exact this

/-- Product `lintegral` over a finite `Fin d` product of probability measures. -/
theorem lintegral_fin_pi_prod : ∀ (d : ℕ) (ν : Fin d → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)]
    (f : Fin d → ℝ → ℝ≥0∞) (_hf : ∀ i, Measurable (f i)),
    ∫⁻ x : Fin d → ℝ, ∏ i : Fin d, f i (x i) ∂Measure.pi ν =
      ∏ i : Fin d, ∫⁻ r : ℝ, f i r ∂ν i
  | 0, ν, _, f, _ => by
    simp [Finset.univ_eq_empty, measure_univ]
  | d + 1, ν, _, f, hf => by
    have hmp := measurePreserving_piFinSuccAbove ν 0
    let g : ℝ × (Fin d → ℝ) → ℝ≥0∞ := fun p => f 0 p.1 * ∏ i : Fin d, f i.succ (p.2 i)
    have hsplit : (fun x : Fin (d + 1) → ℝ => ∏ i : Fin (d + 1), f i (x i)) =
        fun x => g ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0) x) := by
      ext x
      simp [g, Fin.prod_univ_succ, MeasurableEquiv.piFinSuccAbove]
      rfl
    have hemb := hmp.lintegral_comp_emb (MeasurableEquiv.piFinSuccAbove _ 0).measurableEmbedding g
    rw [hsplit, hemb]
    have hmeas : Measurable g :=
      ((hf 0).comp measurable_fst).mul
        (Finset.measurable_prod Finset.univ fun i _ =>
          (hf i.succ).comp ((measurable_pi_apply i).comp measurable_snd))
    rw [lintegral_prod _ hmeas.aemeasurable]
    dsimp only [g]
    have hmeas_prod : Measurable (fun y : Fin d → ℝ => ∏ i : Fin d, f i.succ (y i)) :=
      Finset.measurable_prod Finset.univ fun i _ => (hf i.succ).comp (measurable_pi_apply i)
    simp_rw [lintegral_const_mul _ hmeas_prod]
    rw [lintegral_mul_const _ (hf 0)]
    simp only [Fin.succAbove_zero]
    rw [lintegral_fin_pi_prod d (fun i => ν i.succ)
      (fun i => f i.succ) (fun i => hf i.succ), Fin.prod_univ_succ]

/-- Convolution semigroup: independent sum of `gaussMeas d s` and `gaussMeas d t` is
`gaussMeas d (s + t)`. -/
theorem gaussMeas_add_map (d : ℕ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ((gaussMeas d s).prod (gaussMeas d t)).map (fun p => p.1 + p.2) = gaussMeas d (s + t) := by
  have := isProbabilityMeasure_gaussMeas d s
  have := isProbabilityMeasure_gaussMeas d t
  let μs : Measure (Fin d → ℝ) := Measure.pi (fun _ : Fin d => gaussianReal 0 s.toNNReal)
  let μt : Measure (Fin d → ℝ) := Measure.pi (fun _ : Fin d => gaussianReal 0 t.toNNReal)
  have hprod_map : (gaussMeas d s).prod (gaussMeas d t) =
      (μs.prod μt).map (Prod.map (WithLp.toLp 2) (WithLp.toLp 2)) := by
    dsimp only [gaussMeas, μs, μt]
    exact (Measure.map_prod_map μs μt
      (continuous_toLp d).measurable (continuous_toLp d).measurable)
  rw [hprod_map, Measure.map_map continuous_add.measurable
    ((continuous_toLp d).measurable.prodMap (continuous_toLp d).measurable)]
  have hcomp : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) => p.1 + p.2) ∘
      Prod.map (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d))
        (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) =
      (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) ∘
        (fun p : (Fin d → ℝ) × (Fin d → ℝ) => p.1 + p.2) := by
    ext p i; rfl
  rw [hcomp, ← Measure.map_map (continuous_toLp d).measurable continuous_add.measurable]
  dsimp only [gaussMeas]
  congr 1
  have hst : (s + t).toNNReal = s.toNNReal + t.toNNReal := Real.toNNReal_add hs ht
  rw [hst]
  symm
  refine Measure.pi_eq fun S hS => ?_
  rw [Measure.map_apply continuous_add.measurable (MeasurableSet.univ_pi hS)]
  have hmeas_pre : MeasurableSet ((fun p : (Fin d → ℝ) × (Fin d → ℝ) => p.1 + p.2) ⁻¹' Set.univ.pi S) :=
    continuous_add.measurable (MeasurableSet.univ_pi hS)
  rw [← lintegral_indicator_one hmeas_pre, lintegral_prod _ (measurable_one.indicator hmeas_pre).aemeasurable]
  have hsplit : ∀ x y : Fin d → ℝ,
      ((fun p : (Fin d → ℝ) × (Fin d → ℝ) => p.1 + p.2) ⁻¹' Set.univ.pi S).indicator
        (1 : ((Fin d → ℝ) × (Fin d → ℝ)) → ℝ≥0∞) (x, y) =
      ∏ i : Fin d, (S i).indicator (1 : ℝ → ℝ≥0∞) (x i + y i) := by
    intro x y
    by_cases hxy : (x, y) ∈ (fun p : (Fin d → ℝ) × (Fin d → ℝ) => p.1 + p.2) ⁻¹' Set.univ.pi S
    · rw [Set.indicator_of_mem hxy, Pi.one_apply]
      symm
      exact Finset.prod_eq_one fun i _ => by
        have hi : x i + y i ∈ S i := hxy i (Set.mem_univ i)
        rw [Set.indicator_of_mem hi]; rfl
    · rw [Set.indicator_of_notMem hxy]
      simp only [Set.mem_preimage, Set.mem_univ_pi, not_forall] at hxy
      obtain ⟨i₀, hi₀⟩ := hxy
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ _)
  simp_rw [hsplit]
  have hinner : ∀ x : Fin d → ℝ,
      ∫⁻ y, ∏ i : Fin d, (S i).indicator (1 : ℝ → ℝ≥0∞) (x i + y i) ∂μt =
      ∏ i : Fin d, ∫⁻ yi, (S i).indicator (1 : ℝ → ℝ≥0∞) (x i + yi) ∂gaussianReal 0 t.toNNReal := by
    intro x
    dsimp only [μt]
    exact lintegral_fin_pi_prod d (fun _ => gaussianReal 0 t.toNNReal)
      (fun i yi => (S i).indicator (1 : ℝ → ℝ≥0∞) (x i + yi))
      fun i => (measurable_one.indicator (hS i)).comp (measurable_const.add measurable_id)
  simp_rw [hinner]
  dsimp only [μs]
  rw [lintegral_fin_pi_prod d (fun _ => gaussianReal 0 s.toNNReal)
    (fun i xi => ∫⁻ yi, (S i).indicator (1 : ℝ → ℝ≥0∞) (xi + yi) ∂gaussianReal 0 t.toNNReal)
    fun i => ((measurable_one.indicator (hS i)).comp continuous_add.measurable).lintegral_prod_right']
  refine Finset.prod_congr rfl fun i _ => ?_
  have hconv := gaussianReal_conv_gaussianReal (m₁ := 0) (m₂ := 0)
    (v₁ := s.toNNReal) (v₂ := t.toNNReal)
  rw [zero_add] at hconv
  rw [← hconv]
  change _ = ((gaussianReal 0 s.toNNReal).prod (gaussianReal 0 t.toNNReal)).map
    (fun p : ℝ × ℝ => p.1 + p.2) (S i)
  rw [Measure.map_apply continuous_add.measurable (hS i)]
  have hmeas_add : MeasurableSet ((fun p : ℝ × ℝ => p.1 + p.2) ⁻¹' S i) :=
    continuous_add.measurable (hS i)
  rw [← lintegral_indicator_one hmeas_add,
    lintegral_prod _ (measurable_one.indicator hmeas_add).aemeasurable]
  rfl

/-! ### Part 2: Exact 1D and `d`-dimensional Gaussian moments -/

theorem integral_sq_gaussianReal (v : ℝ≥0) :
    ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 v = (v : ℝ) := by
  have hvar := variance_id_gaussianReal (μ := 0) (v := v)
  rw [variance_eq_integral (memLp_id_gaussianReal 2).aemeasurable] at hvar
  simp only [integral_id_gaussianReal, sub_zero, id_eq] at hvar
  exact hvar

theorem integral_pow_four_gaussianReal {v : ℝ≥0} (hv : v ≠ 0) :
    ∫ x : ℝ, x ^ 4 ∂gaussianReal 0 v = 3 * (v : ℝ) ^ 2 := by
  have hvpos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  -- Integration by parts on `g(x) = x^3 * exp(-x^2 / (2v))`: `g'(x) = (3 x^2 - x^4 / v) * exp(-x^2/(2v))`
  let c : ℝ := (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹
  let g : ℝ → ℝ := fun x => x ^ 3 * Real.exp (-x ^ 2 / (2 * (v : ℝ)))
  let g' : ℝ → ℝ := fun x => (3 * x ^ 2 - x ^ 4 / (v : ℝ)) * Real.exp (-x ^ 2 / (2 * (v : ℝ)))
  have hderiv : ∀ x : ℝ, HasDerivAt g (g' x) x := by
    intro x
    have h1 : HasDerivAt (fun x : ℝ => x ^ 3) (3 * x ^ 2) x := by
      simpa using hasDerivAt_pow 3 x
    have h2 : HasDerivAt (fun x : ℝ => -x ^ 2 / (2 * (v : ℝ))) (-x / (v : ℝ)) x := by
      have hp : HasDerivAt (fun x : ℝ => -(x ^ 2)) (-(2 * x)) x := by
        have h := (hasDerivAt_pow 2 x).neg
        convert h using 1; ring
      convert hp.div_const (2 * (v : ℝ)) using 1
      field_simp [hvpos.ne']
    have h3 : HasDerivAt (fun x : ℝ => Real.exp (-x ^ 2 / (2 * (v : ℝ))))
        (Real.exp (-x ^ 2 / (2 * (v : ℝ))) * (-x / (v : ℝ))) x := h2.exp
    convert h1.mul h3 using 1
    dsimp only [g']; ring
  have hint_sq : Integrable (fun x : ℝ => x ^ 2 * Real.exp (-x ^ 2 / (2 * (v : ℝ)))) volume := by
    have h1 : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 v) :=
      (memLp_id_gaussianReal 2).integrable_sq
    rw [gaussianReal_of_var_ne_zero 0 hv, integrable_withDensity_iff
      (measurable_gaussianPDF 0 v) (Eventually.of_forall fun _ => gaussianPDF_lt_top)] at h1
    have h2 : Integrable (fun x : ℝ => c * (x ^ 2 * Real.exp (-x ^ 2 / (2 * (v : ℝ))))) volume := by
      refine h1.congr (Eventually.of_forall fun x => ?_)
      simp only [toReal_gaussianPDF, gaussianPDFReal_def, sub_zero, c]; ring
    have hc_ne : c ≠ 0 := by dsimp only [c]; positivity
    exact (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hc_ne) _).mp h2
  have hint_four : Integrable (fun x : ℝ => x ^ 4 * Real.exp (-x ^ 2 / (2 * (v : ℝ)))) volume := by
    have h1 : Integrable (fun x : ℝ => x ^ 4) (gaussianReal 0 v) := by
      have hm := memLp_id_gaussianReal (μ := 0) (v := v) 4
      have := hm.integrable_norm_rpow (by norm_num : (4 : ℝ≥0∞) ≠ 0) (by norm_num)
      refine this.congr (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [id_eq, Real.norm_eq_abs, show ((4 : ℝ≥0) : ℝ≥0∞).toReal = (4 : ℕ) by norm_num,
        Real.rpow_natCast, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
    rw [gaussianReal_of_var_ne_zero 0 hv, integrable_withDensity_iff
      (measurable_gaussianPDF 0 v) (Eventually.of_forall fun _ => gaussianPDF_lt_top)] at h1
    have h2 : Integrable (fun x : ℝ => c * (x ^ 4 * Real.exp (-x ^ 2 / (2 * (v : ℝ))))) volume := by
      refine h1.congr (Eventually.of_forall fun x => ?_)
      simp only [toReal_gaussianPDF, gaussianPDFReal_def, sub_zero, c]; ring
    have hc_ne : c ≠ 0 := by dsimp only [c]; positivity
    exact (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hc_ne) _).mp h2
  have hint_g' : Integrable g' volume := by
    have : g' = fun x => 3 * (x ^ 2 * Real.exp (-x ^ 2 / (2 * (v : ℝ)))) -
        (v : ℝ)⁻¹ * (x ^ 4 * Real.exp (-x ^ 2 / (2 * (v : ℝ)))) := by
      ext x; dsimp only [g']; ring
    rw [this]
    exact (hint_sq.const_mul 3).sub (hint_four.const_mul (v : ℝ)⁻¹)
  have hg_tend_top : Tendsto g atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun x : ℝ => (4 * (v : ℝ)) ^ 2 / x) ?_ ?_
    · filter_upwards [Filter.Ioi_mem_atTop (0 : ℝ)] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hx.le 3) (Real.exp_nonneg _))]
      have hexp : 1 + (x ^ 2 / (2 * (v : ℝ))) ^ 2 / 2 ≤ Real.exp (x ^ 2 / (2 * (v : ℝ))) := by
        have h1 := Real.sum_le_exp_of_nonneg (show 0 ≤ x ^ 2 / (2 * (v : ℝ)) by positivity) 3
        simp [Finset.sum_range_succ] at h1
        linarith [show 0 ≤ x ^ 2 / (2 * (v : ℝ)) by positivity]
      have hpos_e : 0 < Real.exp (x ^ 2 / (2 * (v : ℝ))) := Real.exp_pos _
      have heq_neg : Real.exp (-x ^ 2 / (2 * (v : ℝ))) = (Real.exp (x ^ 2 / (2 * (v : ℝ))))⁻¹ := by
        rw [← Real.exp_neg]; congr 1; ring
      rw [heq_neg, ← div_eq_mul_inv, div_le_div_iff₀ hpos_e hx]
      have h4 : (x ^ 2 / (2 * (v : ℝ))) ^ 2 / 2 = x ^ 4 / (8 * (v : ℝ) ^ 2) := by ring
      rw [h4] at hexp
      have hmul := mul_le_mul_of_nonneg_left hexp (show 0 ≤ (4 * (v : ℝ)) ^ 2 by positivity)
      have hcancel : (4 * (v : ℝ)) ^ 2 * (x ^ 4 / (8 * (v : ℝ) ^ 2)) = 2 * x ^ 4 := by
        field_simp [hvpos.ne']; ring
      nlinarith [pow_nonneg hx.le 4]
    · exact tendsto_const_nhds.div_atTop tendsto_id
  have hg_tend_bot : Tendsto (fun R : ℝ => g (-R)) atTop (𝓝 0) := by
    have : (fun R : ℝ => g (-R)) = fun R => -(g R) := by
      ext R; dsimp only [g]; rw [neg_pow, neg_sq]; ring
    rw [this]; simpa using hg_tend_top.neg
  have hlim_int : Tendsto (fun R : ℝ => ∫ x in (-R)..R, g' x) atTop (𝓝 (∫ x : ℝ, g' x)) :=
    intervalIntegral_tendsto_integral hint_g' tendsto_neg_atTop_atBot tendsto_id
  have hlim_ftc : Tendsto (fun R : ℝ => ∫ x in (-R)..R, g' x) atTop (𝓝 0) := by
    have heq : (fun R : ℝ => ∫ x in (-R)..R, g' x) = fun R => g R - g (-R) := by
      ext R
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x)
        (hint_g'.intervalIntegrable)
    rw [heq]
    simpa using hg_tend_top.sub hg_tend_bot
  have hint_zero : ∫ x : ℝ, g' x = 0 := tendsto_nhds_unique hlim_int hlim_ftc
  have hsplit_int : ∫ x : ℝ, g' x =
      3 * (∫ x : ℝ, x ^ 2 * Real.exp (-x ^ 2 / (2 * (v : ℝ)))) -
      (v : ℝ)⁻¹ * (∫ x : ℝ, x ^ 4 * Real.exp (-x ^ 2 / (2 * (v : ℝ)))) := by
    have : g' = fun x => 3 * (x ^ 2 * Real.exp (-x ^ 2 / (2 * (v : ℝ)))) -
        (v : ℝ)⁻¹ * (x ^ 4 * Real.exp (-x ^ 2 / (2 * (v : ℝ)))) := by
      ext x; dsimp only [g']; ring
    rw [this, integral_sub (hint_sq.const_mul 3) (hint_four.const_mul (v : ℝ)⁻¹),
      integral_const_mul, integral_const_mul]
  have hfour_eq : ∫ x : ℝ, x ^ 4 * Real.exp (-x ^ 2 / (2 * (v : ℝ))) =
      3 * (v : ℝ) * ∫ x : ℝ, x ^ 2 * Real.exp (-x ^ 2 / (2 * (v : ℝ))) := by
    have h0 : 3 * (∫ x : ℝ, x ^ 2 * Real.exp (-x ^ 2 / (2 * (v : ℝ)))) =
        (v : ℝ)⁻¹ * (∫ x : ℝ, x ^ 4 * Real.exp (-x ^ 2 / (2 * (v : ℝ)))) := by linarith
    have h1 := congrArg (fun t => (v : ℝ) * t) h0
    rw [← mul_assoc (v : ℝ) (v : ℝ)⁻¹, mul_inv_cancel₀ hvpos.ne', one_mul] at h1
    linarith
  rw [integral_gaussianReal_eq_integral_smul hv]
  have hsq_pdf : ∫ x : ℝ, gaussianPDFReal 0 v x * x ^ 2 = (v : ℝ) := by
    simpa [smul_eq_mul] using
      (integral_gaussianReal_eq_integral_smul (f := fun x : ℝ => x ^ 2) hv).symm.trans
        (integral_sq_gaussianReal v)
  have hrew4 : (fun x : ℝ => gaussianPDFReal 0 v x • x ^ 4) =
      fun x => c * (x ^ 4 * Real.exp (-x ^ 2 / (2 * (v : ℝ)))) := by
    ext x; simp only [gaussianPDFReal_def, sub_zero, c, smul_eq_mul]; ring
  have hrew2 : (fun x : ℝ => gaussianPDFReal 0 v x * x ^ 2) =
      fun x => c * (x ^ 2 * Real.exp (-x ^ 2 / (2 * (v : ℝ)))) := by
    ext x; simp only [gaussianPDFReal_def, sub_zero, c]; ring
  rw [hrew4, integral_const_mul, hfour_eq]
  rw [hrew2, integral_const_mul] at hsq_pdf
  calc c * (3 * (v : ℝ) * ∫ x : ℝ, x ^ 2 * Real.exp (-x ^ 2 / (2 * (v : ℝ))))
      = 3 * (v : ℝ) * (c * ∫ x : ℝ, x ^ 2 * Real.exp (-x ^ 2 / (2 * (v : ℝ)))) := by ring
    _ = 3 * (v : ℝ) * (v : ℝ) := by rw [hsq_pdf]
    _ = 3 * (v : ℝ) ^ 2 := by ring

theorem integrable_norm_pow_gaussMeas (d : ℕ) (s : ℝ) (k : ℕ) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) => ‖z‖ ^ k) (gaussMeas d s) := by
  have := isProbabilityMeasure_gaussMeas d s
  by_cases hk : k = 0
  · subst hk; simp
  dsimp only [gaussMeas]
  have hmeas_toLp := (continuous_toLp d).measurable
  refine (integrable_map_measure
    (g := fun z : EuclideanSpace ℝ (Fin d) => ‖z‖ ^ k)
    (f := (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)))
    (continuous_norm.pow k).aestronglyMeasurable hmeas_toLp.aemeasurable).mpr ?_
  let μ : Measure (Fin d → ℝ) := Measure.pi (fun _ : Fin d => gaussianReal 0 s.toNNReal)
  have hcoord : ∀ i : Fin d, Integrable (fun x : Fin d → ℝ => |x i| ^ k) μ := by
    intro i
    have h1 : Integrable (fun r : ℝ => |r| ^ k) (gaussianReal 0 s.toNNReal) := by
      have hm := memLp_id_gaussianReal (μ := 0) (v := s.toNNReal) k
      have := hm.integrable_norm_rpow (by exact_mod_cast hk) (by norm_num)
      refine this.congr (Eventually.of_forall fun r => ?_)
      simp [Real.norm_eq_abs]
    have hmp : MeasurePreserving (fun x : Fin d → ℝ => x i) μ (gaussianReal 0 s.toNNReal) :=
      measurePreserving_eval (fun _ : Fin d => gaussianReal 0 s.toNNReal) i
    exact hmp.integrable_comp_of_integrable h1
  have hbound : ∀ x : Fin d → ℝ,
      ‖WithLp.toLp 2 x‖ ^ k ≤ ((d : ℝ) + 1) ^ k * ∑ i : Fin d, |x i| ^ k := by
    intro x
    by_cases hd0 : d = 0
    · subst hd0
      have hz : WithLp.toLp 2 x = 0 := by ext i; exact Fin.elim0 i
      rw [hz, norm_zero, zero_pow hk]; simp
    · have hne : (Finset.univ : Finset (Fin d)).Nonempty :=
        ⟨⟨0, Nat.pos_of_ne_zero hd0⟩, Finset.mem_univ _⟩
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i => |x i|) hne
      have hnorm_le : ‖WithLp.toLp 2 x‖ ≤ ((d : ℝ) + 1) * |x i₀| := by
        have hsq : ‖WithLp.toLp 2 x‖ ^ 2 ≤ (((d : ℝ) + 1) * |x i₀|) ^ 2 := by
          rw [mul_pow, EuclideanSpace.norm_sq_eq]
          calc ∑ i : Fin d, ‖x i‖ ^ 2
              ≤ ∑ _i : Fin d, |x i₀| ^ 2 := Finset.sum_le_sum fun i _ => by
                  rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hi₀ i (Finset.mem_univ i)) 2
            _ = (d : ℝ) * |x i₀| ^ 2 := by simp [Finset.sum_const]
            _ ≤ ((d : ℝ) + 1) ^ 2 * |x i₀| ^ 2 :=
                  mul_le_mul_of_nonneg_right
                    (by nlinarith [Nat.cast_nonneg (α := ℝ) d]) (sq_nonneg _)
        have hrhs : 0 ≤ ((d : ℝ) + 1) * |x i₀| := by positivity
        nlinarith [sq_nonneg (‖WithLp.toLp 2 x‖ - ((d : ℝ) + 1) * |x i₀|),
          norm_nonneg (WithLp.toLp 2 x)]
      have hpow : ‖WithLp.toLp 2 x‖ ^ k ≤ ((d : ℝ) + 1) ^ k * |x i₀| ^ k := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hnorm_le k
      have hsum_ge : |x i₀| ^ k ≤ ∑ i : Fin d, |x i| ^ k :=
        Finset.single_le_sum (f := fun i => |x i| ^ k) (fun i _ => pow_nonneg (abs_nonneg _) k)
          (Finset.mem_univ i₀)
      exact hpow.trans (mul_le_mul_of_nonneg_left hsum_ge (by positivity))
  refine ((integrable_finsetSum Finset.univ fun i _ => hcoord i).const_mul (((d : ℝ) + 1) ^ k)).mono'
    ((continuous_norm.pow k).comp (continuous_toLp d)).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  dsimp only [Function.comp_apply]
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) k)]
  exact hbound x

theorem integral_coord_gaussMeas (d : ℕ) (s : ℝ) (i : Fin d) :
    ∫ z : EuclideanSpace ℝ (Fin d), z i ∂gaussMeas d s = 0 := by
  dsimp only [gaussMeas]
  rw [integral_map (φ := (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)))
    (f := fun z : EuclideanSpace ℝ (Fin d) => z i)
    (continuous_toLp d).measurable.aemeasurable
    (PiLp.continuous_apply 2 _ i).aestronglyMeasurable]
  let μ : Measure (Fin d → ℝ) := Measure.pi (fun _ : Fin d => gaussianReal 0 s.toNNReal)
  have hmp : MeasurePreserving (fun x : Fin d → ℝ => x i) μ (gaussianReal 0 s.toNNReal) :=
    measurePreserving_eval (fun _ : Fin d => gaussianReal 0 s.toNNReal) i
  have h := integral_map (μ := μ) (φ := fun x : Fin d → ℝ => x i) (f := fun r : ℝ => r)
    (measurable_pi_apply i).aemeasurable continuous_id.aestronglyMeasurable
  rw [hmp.map_eq, integral_id_gaussianReal] at h
  exact h.symm

theorem integral_inner_gaussMeas {d : ℕ} (s : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    ∫ z : EuclideanSpace ℝ (Fin d), ⟪v, z⟫ ∂gaussMeas d s = 0 := by
  have heq : (fun z : EuclideanSpace ℝ (Fin d) => ⟪v, z⟫) =
      fun z => ∑ i : Fin d, v i * z i := by
    ext z; rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ => ?_; simp [mul_comm]
  rw [heq, integral_finsetSum]
  · refine Finset.sum_eq_zero fun i _ => ?_
    rw [integral_const_mul, integral_coord_gaussMeas, mul_zero]
  · intro i _
    refine ((integrable_norm_pow_gaussMeas d s 1).const_mul |v i|).mono'
      ((continuous_const.mul (PiLp.continuous_apply 2 _ i)).aestronglyMeasurable)
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul, pow_one]
    exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z i)
      (abs_nonneg _)

theorem integral_coord_mul_gaussMeas (d : ℕ) {s : ℝ} (hs : 0 ≤ s) (i j : Fin d) :
    ∫ z : EuclideanSpace ℝ (Fin d), z i * z j ∂gaussMeas d s = if i = j then s else 0 := by
  dsimp only [gaussMeas]
  rw [integral_map (φ := (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)))
    (f := fun z : EuclideanSpace ℝ (Fin d) => z i * z j)
    (continuous_toLp d).measurable.aemeasurable
    ((PiLp.continuous_apply 2 _ i).mul (PiLp.continuous_apply 2 _ j)).aestronglyMeasurable]
  let μ : Measure (Fin d → ℝ) := Measure.pi (fun _ : Fin d => gaussianReal 0 s.toNNReal)
  change ∫ x : Fin d → ℝ, x i * x j ∂μ = if i = j then s else 0
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    have hmp : MeasurePreserving (fun x : Fin d → ℝ => x i) μ (gaussianReal 0 s.toNNReal) :=
      measurePreserving_eval (fun _ : Fin d => gaussianReal 0 s.toNNReal) i
    have h := integral_map (μ := μ) (φ := fun x : Fin d → ℝ => x i) (f := fun r : ℝ => r ^ 2)
      (measurable_pi_apply i).aemeasurable (continuous_pow 2).aestronglyMeasurable
    rw [hmp.map_eq, integral_sq_gaussianReal, Real.coe_toNNReal s hs] at h
    have h1 : (fun x : Fin d → ℝ => x i * x i) = fun x => (x i) ^ 2 := by ext x; ring
    rw [h1]
    exact h.symm
  · simp only [hij, ↓reduceIte]
    -- Product integral over independent coordinates
    let f : Fin d → ℝ → ℝ := fun k r => if k = i then r else if k = j then r else 1
    have hprod : (fun x : Fin d → ℝ => x i * x j) = fun x => ∏ k : Fin d, f k (x k) := by
      ext x
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
      rw [← Finset.mul_prod_erase (Finset.univ.erase i) _ hj_mem]
      have hrest : ∏ k ∈ (Finset.univ.erase i).erase j, f k (x k) = 1 :=
        Finset.prod_eq_one fun k hk => by
          simp only [Finset.mem_erase] at hk
          simp [f, hk.1, hk.2.1]
      rw [hrest, mul_one]
      simp [f, Ne.symm hij]
    rw [hprod]
    dsimp only [μ]
    rw [integral_fintype_prod_eq_prod f]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [f, integral_id_gaussianReal])

theorem integral_inner_mul_gaussMeas {d : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (v w : EuclideanSpace ℝ (Fin d)) :
    ∫ z : EuclideanSpace ℝ (Fin d), ⟪v, z⟫ * ⟪w, z⟫ ∂gaussMeas d s = s * ⟪v, w⟫ := by
  have hexp : (fun z : EuclideanSpace ℝ (Fin d) => ⟪v, z⟫ * ⟪w, z⟫) =
      fun z => ∑ i : Fin d, ∑ j : Fin d, (v i * w j) * (z i * z j) := by
    ext z
    rw [PiLp.inner_apply, PiLp.inner_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp; ring
  have hint_ij : ∀ i j : Fin d,
      Integrable (fun z : EuclideanSpace ℝ (Fin d) => (v i * w j) * (z i * z j)) (gaussMeas d s) := by
    intro i j
    refine ((integrable_norm_pow_gaussMeas d s 2).const_mul |v i * w j|).mono'
      ((continuous_const.mul ((PiLp.continuous_apply 2 _ i).mul
        (PiLp.continuous_apply 2 _ j))).aestronglyMeasurable)
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul (z i) (z j), sq]
    have hi : |z i| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z i
    have hj : |z j| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z j
    exact mul_le_mul_of_nonneg_left (mul_le_mul hi hj (abs_nonneg _) (norm_nonneg z)) (abs_nonneg _)
  rw [hexp, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint_ij i j]
  simp_rw [integral_finsetSum _ fun j _ => hint_ij _ j, integral_const_mul,
    integral_coord_mul_gaussMeas d hs]
  rw [PiLp.inner_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp; ring
  · intro j _ hji; simp [Ne.symm hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

theorem integral_norm_sq_gaussMeas (d : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    ∫ z : EuclideanSpace ℝ (Fin d), ‖z‖ ^ 2 ∂gaussMeas d s = (d : ℝ) * s := by
  have hexp : (fun z : EuclideanSpace ℝ (Fin d) => ‖z‖ ^ 2) =
      fun z => ∑ i : Fin d, z i * z i := by
    ext z; rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs, sq]
  rw [hexp, integral_finsetSum]
  · simp_rw [integral_coord_mul_gaussMeas d hs]
    simp [Finset.sum_const]
  · intro i _
    refine (integrable_norm_pow_gaussMeas d s 2).mono'
      (((PiLp.continuous_apply 2 _ i).mul (PiLp.continuous_apply 2 _ i)).aestronglyMeasurable)
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul, sq]
    have hi : |z i| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z i
    exact mul_le_mul hi hi (abs_nonneg _) (norm_nonneg z)

theorem integral_norm_pow_four_gaussMeas (d : ℕ) {s : ℝ} (hs : 0 < s) :
    ∫ z : EuclideanSpace ℝ (Fin d), ‖z‖ ^ 4 ∂gaussMeas d s = (d : ℝ) * ((d : ℝ) + 2) * s ^ 2 := by
  have hs_ne : s.toNNReal ≠ 0 := by
    intro h0; linarith [Real.toNNReal_eq_zero.mp h0]
  have hs_coe : ((s.toNNReal : NNReal) : ℝ) = s := Real.coe_toNNReal s hs.le
  have hexp : (fun z : EuclideanSpace ℝ (Fin d) => ‖z‖ ^ 4) =
      fun z => ∑ i : Fin d, ∑ j : Fin d, (z i) ^ 2 * (z j) ^ 2 := by
    ext z
    have hsq : ‖z‖ ^ 2 = ∑ i : Fin d, (z i) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq, sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
  have hint_ij : ∀ i j : Fin d,
      Integrable (fun z : EuclideanSpace ℝ (Fin d) => (z i) ^ 2 * (z j) ^ 2) (gaussMeas d s) := by
    intro i j
    refine (integrable_norm_pow_gaussMeas d s 4).mono'
      ((((PiLp.continuous_apply 2 _ i).pow 2).mul
        ((PiLp.continuous_apply 2 _ j).pow 2)).aestronglyMeasurable)
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    have hi : (z i) ^ 2 ≤ ‖z‖ ^ 2 := by
      rw [← sq_abs (z i)]; exact pow_le_pow_left₀ (abs_nonneg _)
        (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z i) 2
    have hj : (z j) ^ 2 ≤ ‖z‖ ^ 2 := by
      rw [← sq_abs (z j)]; exact pow_le_pow_left₀ (abs_nonneg _)
        (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z j) 2
    calc (z i) ^ 2 * (z j) ^ 2 ≤ ‖z‖ ^ 2 * ‖z‖ ^ 2 :=
          mul_le_mul hi hj (sq_nonneg _) (sq_nonneg _)
      _ = ‖z‖ ^ 4 := by ring
  have hterm : ∀ i j : Fin d,
      ∫ z : EuclideanSpace ℝ (Fin d), (z i) ^ 2 * (z j) ^ 2 ∂gaussMeas d s =
        if i = j then 3 * s ^ 2 else s ^ 2 := by
    intro i j
    dsimp only [gaussMeas]
    rw [integral_map (φ := (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)))
      (f := fun z : EuclideanSpace ℝ (Fin d) => (z i) ^ 2 * (z j) ^ 2)
      (continuous_toLp d).measurable.aemeasurable
      ((((PiLp.continuous_apply 2 _ i).pow 2).mul
        ((PiLp.continuous_apply 2 _ j).pow 2)).aestronglyMeasurable)]
    let μ : Measure (Fin d → ℝ) := Measure.pi (fun _ : Fin d => gaussianReal 0 s.toNNReal)
    change ∫ x : Fin d → ℝ, (x i) ^ 2 * (x j) ^ 2 ∂μ = _
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      have hmp : MeasurePreserving (fun x : Fin d → ℝ => x i) μ (gaussianReal 0 s.toNNReal) :=
        measurePreserving_eval (fun _ : Fin d => gaussianReal 0 s.toNNReal) i
      have h := integral_map (μ := μ) (φ := fun x : Fin d → ℝ => x i) (f := fun r : ℝ => r ^ 4)
        (measurable_pi_apply i).aemeasurable (continuous_pow 4).aestronglyMeasurable
      rw [hmp.map_eq, integral_pow_four_gaussianReal hs_ne, hs_coe] at h
      have h1 : (fun x : Fin d → ℝ => (x i) ^ 2 * (x i) ^ 2) = fun x => (x i) ^ 4 := by ext x; ring
      rw [h1]
      exact h.symm
    · simp only [hij, ↓reduceIte]
      let f : Fin d → ℝ → ℝ := fun k r => if k = i then r ^ 2 else if k = j then r ^ 2 else 1
      have hprod : (fun x : Fin d → ℝ => (x i) ^ 2 * (x j) ^ 2) = fun x => ∏ k : Fin d, f k (x k) := by
        ext x
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        have hj_mem : j ∈ Finset.univ.erase i :=
          Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
        rw [← Finset.mul_prod_erase (Finset.univ.erase i) _ hj_mem]
        have hrest : ∏ k ∈ (Finset.univ.erase i).erase j, f k (x k) = 1 :=
          Finset.prod_eq_one fun k hk => by
            simp only [Finset.mem_erase] at hk
            simp [f, hk.1, hk.2.1]
        rw [hrest, mul_one]
        simp [f, Ne.symm hij]
      rw [hprod]
      dsimp only [μ]
      rw [integral_fintype_prod_eq_prod f]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      have hj_mem : j ∈ Finset.univ.erase i :=
        Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
      rw [← Finset.mul_prod_erase (Finset.univ.erase i) _ hj_mem]
      have hrest : ∏ k ∈ (Finset.univ.erase i).erase j,
          ∫ r : ℝ, f k r ∂gaussianReal 0 s.toNNReal = 1 :=
        Finset.prod_eq_one fun k hk => by
          simp only [Finset.mem_erase] at hk
          simp [f, hk.1, hk.2.1]
      rw [hrest, mul_one]
      simp only [f, ↓reduceIte, Ne.symm hij]
      rw [integral_sq_gaussianReal, hs_coe, sq]
  rw [hexp, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint_ij i j]
  simp_rw [integral_finsetSum _ fun j _ => hint_ij _ j, hterm]
  have hrow : ∀ i : Fin d, (∑ j : Fin d, if i = j then 3 * s ^ 2 else s ^ 2) = ((d : ℝ) + 2) * s ^ 2 := by
    intro i
    have hsplit : (∑ j : Fin d, if i = j then 3 * s ^ 2 else s ^ 2) =
        (∑ j : Fin d, s ^ 2) + ∑ j : Fin d, if i = j then 2 * s ^ 2 else 0 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
    rw [hsplit, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.sum_ite_eq Finset.univ i]
    simp; ring
  simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Odd radial moments vanish by reflection invariance `gaussMeas_map_neg`. -/
theorem integral_inner_mul_radial_zero {d : ℕ} (s : ℝ) (v : EuclideanSpace ℝ (Fin d))
    (φ : ℝ → ℝ) (hφ : Continuous φ) :
    ∫ z : EuclideanSpace ℝ (Fin d), ⟪v, z⟫ * φ ‖z‖ ∂gaussMeas d s = 0 := by
  have hneg : ∫ z : EuclideanSpace ℝ (Fin d), ⟪v, z⟫ * φ ‖z‖ ∂gaussMeas d s =
      ∫ z : EuclideanSpace ℝ (Fin d), -(⟪v, z⟫ * φ ‖z‖) ∂gaussMeas d s := by
    have hmap := integral_map (μ := gaussMeas d s)
      (φ := fun z : EuclideanSpace ℝ (Fin d) => -z)
      (f := fun z : EuclideanSpace ℝ (Fin d) => ⟪v, z⟫ * φ ‖z‖)
      continuous_neg.measurable.aemeasurable
      ((continuous_const.inner continuous_id).mul (hφ.comp continuous_norm)).aestronglyMeasurable
    rw [gaussMeas_map_neg d s] at hmap
    rw [hmap]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp [inner_neg_right, norm_neg]
  rw [integral_neg] at hneg
  linarith

/-! ### Part 3: Linear-growth integrability, semigroup, Jensen, equicontinuity, and signed density -/

theorem integrable_of_linear_growth {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : ℝ) {f : EuclideanSpace ℝ (Fin d) → E} {A B : ℝ}
    (hf_cont : Continuous f) (hf_bound : ∀ y, ‖f y‖ ≤ A + B * ‖y‖)
    (u : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun z => f (u + z)) (gaussMeas d s) := by
  have := isProbabilityMeasure_gaussMeas d s
  have hB0 : 0 ≤ max B 0 := le_max_right _ _
  have hint_dom : Integrable (fun z : EuclideanSpace ℝ (Fin d) =>
      (|A| + max B 0 * ‖u‖) + max B 0 * ‖z‖) (gaussMeas d s) :=
    (integrable_const _).add ((integrable_norm_pow_gaussMeas d s 1).const_mul (max B 0) |>.congr
      (Eventually.of_forall fun z => by simp))
  refine hint_dom.mono' (hf_cont.comp (continuous_const.add continuous_id)).aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)
  have h1 := hf_bound (u + z)
  have h2 : ‖u + z‖ ≤ ‖u‖ + ‖z‖ := norm_add_le u z
  have h3 : B * ‖u + z‖ ≤ max B 0 * (‖u‖ + ‖z‖) := by
    calc B * ‖u + z‖ ≤ max B 0 * ‖u + z‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
      _ ≤ max B 0 * (‖u‖ + ‖z‖) := mul_le_mul_of_nonneg_left h2 hB0
  have h4 : A ≤ |A| := le_abs_self A
  linarith

theorem integrable_inner_smul_of_linear_growth {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (s : ℝ) {f : EuclideanSpace ℝ (Fin d) → E} {A B : ℝ}
    (hf_cont : Continuous f) (hf_bound : ∀ y, ‖f y‖ ≤ A + B * ‖y‖)
    (u v : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun z => ⟪v, z⟫ • f (u + z)) (gaussMeas d s) := by
  have hB0 : 0 ≤ max B 0 := le_max_right _ _
  have hint1 : Integrable (fun z : EuclideanSpace ℝ (Fin d) =>
      (‖v‖ * (|A| + max B 0 * ‖u‖)) * ‖z‖) (gaussMeas d s) :=
    ((integrable_norm_pow_gaussMeas d s 1).const_mul (‖v‖ * (|A| + max B 0 * ‖u‖))).congr
      (Eventually.of_forall fun z => by simp)
  have hint2 : Integrable (fun z : EuclideanSpace ℝ (Fin d) =>
      (‖v‖ * max B 0) * ‖z‖ ^ 2) (gaussMeas d s) :=
    (integrable_norm_pow_gaussMeas d s 2).const_mul _
  refine (hint1.add hint2).mono'
    (((continuous_const.inner continuous_id).smul
      (hf_cont.comp (continuous_const.add continuous_id))).aestronglyMeasurable)
    (Eventually.of_forall fun z => ?_)
  rw [norm_smul, Real.norm_eq_abs]
  have hcs : |⟪v, z⟫| ≤ ‖v‖ * ‖z‖ := abs_real_inner_le_norm v z
  have h1 := hf_bound (u + z)
  have h2 : ‖u + z‖ ≤ ‖u‖ + ‖z‖ := norm_add_le u z
  have hf_le : ‖f (u + z)‖ ≤ (|A| + max B 0 * ‖u‖) + max B 0 * ‖z‖ := by
    have h3 : B * ‖u + z‖ ≤ max B 0 * (‖u‖ + ‖z‖) := by
      calc B * ‖u + z‖ ≤ max B 0 * ‖u + z‖ :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
        _ ≤ max B 0 * (‖u‖ + ‖z‖) := mul_le_mul_of_nonneg_left h2 hB0
    linarith [le_abs_self A]
  calc |⟪v, z⟫| * ‖f (u + z)‖
      ≤ (‖v‖ * ‖z‖) * ((|A| + max B 0 * ‖u‖) + max B 0 * ‖z‖) :=
        mul_le_mul hcs hf_le (norm_nonneg _) (by positivity)
    _ = ‖v‖ * (|A| + max B 0 * ‖u‖) * ‖z‖ + ‖v‖ * max B 0 * ‖z‖ ^ 2 := by ring

theorem norm_gaussConv_le {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : ℝ) (f : EuclideanSpace ℝ (Fin d) → E) (u : EuclideanSpace ℝ (Fin d)) :
    ‖gaussConv s f u‖ ≤ gaussConv s (fun y => ‖f y‖) u :=
  norm_integral_le_integral_norm _

theorem gaussConv_linear_growth {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : ℝ} (hs : 0 ≤ s) {f : EuclideanSpace ℝ (Fin d) → E} {A B : ℝ}
    (hB : 0 ≤ B) (hf_cont : Continuous f) (hf_bound : ∀ y, ‖f y‖ ≤ A + B * ‖y‖)
    (u : EuclideanSpace ℝ (Fin d)) :
    ‖gaussConv s f u‖ ≤ A + B * (‖u‖ + Real.sqrt ((d : ℝ) * s)) := by
  have := isProbabilityMeasure_gaussMeas d s
  have hint_norm : Integrable (fun z : EuclideanSpace ℝ (Fin d) => ‖z‖) (gaussMeas d s) :=
    (integrable_norm_pow_gaussMeas d s 1).congr (Eventually.of_forall fun z => by simp)
  have hint_f : Integrable (fun z => ‖f (u + z)‖) (gaussMeas d s) :=
    (integrable_of_linear_growth s hf_cont hf_bound u).norm
  have h1 : ‖gaussConv s f u‖ ≤ ∫ z, (A + B * ‖u‖ + B * ‖z‖) ∂gaussMeas d s := by
    refine (norm_gaussConv_le s f u).trans (integral_mono hint_f
      ((integrable_const _).add (hint_norm.const_mul B)) fun z => ?_)
    have htri := norm_add_le u z
    have hmul := mul_le_mul_of_nonneg_left htri hB
    linarith [hf_bound (u + z)]
  rw [integral_add (integrable_const _) (hint_norm.const_mul B), integral_const,
    probReal_univ, one_smul, integral_const_mul] at h1
  -- Cauchy–Schwarz: `(∫ ‖z‖)^2 ≤ ∫ ‖z‖^2 = d * s`
  have hcs : ∫ z : EuclideanSpace ℝ (Fin d), ‖z‖ ∂gaussMeas d s ≤ Real.sqrt ((d : ℝ) * s) := by
    have hsq : (∫ z : EuclideanSpace ℝ (Fin d), ‖z‖ ∂gaussMeas d s) ^ 2 ≤ (d : ℝ) * s := by
      have hquad : ∀ t : ℝ, 0 ≤ ∫ z : EuclideanSpace ℝ (Fin d), (‖z‖ - t) ^ 2 ∂gaussMeas d s :=
        fun t => integral_nonneg fun z => sq_nonneg _
      set m : ℝ := ∫ z : EuclideanSpace ℝ (Fin d), ‖z‖ ∂gaussMeas d s
      have h0 := hquad m
      have hexp : ∀ z : EuclideanSpace ℝ (Fin d),
          (‖z‖ - m) ^ 2 = (‖z‖ ^ 2 - 2 * m * ‖z‖) + m ^ 2 := fun z => by ring
      have hint_sub : Integrable (fun z : EuclideanSpace ℝ (Fin d) => ‖z‖ ^ 2 - 2 * m * ‖z‖) (gaussMeas d s) :=
        (integrable_norm_pow_gaussMeas d s 2).sub (hint_norm.const_mul (2 * m))
      have hint_sq_sub : ∫ z : EuclideanSpace ℝ (Fin d), (‖z‖ ^ 2 - 2 * m * ‖z‖) ∂gaussMeas d s =
          (d : ℝ) * s - 2 * m * m := by
        rw [integral_sub (integrable_norm_pow_gaussMeas d s 2) (hint_norm.const_mul (2 * m)),
          integral_const_mul, integral_norm_sq_gaussMeas d hs]
      simp_rw [hexp] at h0
      rw [integral_add hint_sub (integrable_const (m ^ 2)), hint_sq_sub,
        integral_const, probReal_univ, one_smul] at h0
      linarith
    exact Real.le_sqrt_of_sq_le hsq
  have := mul_le_mul_of_nonneg_left hcs hB
  linarith

/-- Semigroup property `P_s (P_t f) = P_{s+t} f` for continuous functions of linear growth. -/
theorem gaussConv_semigroup {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    {f : EuclideanSpace ℝ (Fin d) → E} {A B : ℝ}
    (hf_cont : Continuous f) (hf_bound : ∀ y, ‖f y‖ ≤ A + B * ‖y‖)
    (u : EuclideanSpace ℝ (Fin d)) :
    gaussConv s (gaussConv t f) u = gaussConv (s + t) f u := by
  have := isProbabilityMeasure_gaussMeas d s
  have := isProbabilityMeasure_gaussMeas d t
  dsimp only [gaussConv]
  have hmap := integral_map (μ := (gaussMeas d s).prod (gaussMeas d t))
    (φ := fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) => p.1 + p.2)
    (f := fun z : EuclideanSpace ℝ (Fin d) => f (u + z))
    continuous_add.measurable.aemeasurable
    (hf_cont.comp (continuous_const.add continuous_id)).aestronglyMeasurable
  rw [gaussMeas_add_map d hs ht] at hmap
  rw [hmap]
  have hint_prod : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      f (u + (p.1 + p.2))) ((gaussMeas d s).prod (gaussMeas d t)) := by
    have hB0 : 0 ≤ max B 0 := le_max_right _ _
    have h1 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
        (|A| + max B 0 * ‖u‖) + max B 0 * ‖p.1‖ + max B 0 * ‖p.2‖)
        ((gaussMeas d s).prod (gaussMeas d t)) := by
      have ha : Integrable (fun _ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
          |A| + max B 0 * ‖u‖) ((gaussMeas d s).prod (gaussMeas d t)) := integrable_const _
      have hb : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
          max B 0 * ‖p.1‖) ((gaussMeas d s).prod (gaussMeas d t)) :=
        (((integrable_norm_pow_gaussMeas d s 1).congr
          (Eventually.of_forall fun z => by simp)).const_mul (max B 0)).comp_fst _
      have hc : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
          max B 0 * ‖p.2‖) ((gaussMeas d s).prod (gaussMeas d t)) :=
        (((integrable_norm_pow_gaussMeas d t 1).congr
          (Eventually.of_forall fun z => by simp)).const_mul (max B 0)).comp_snd _
      exact (ha.add hb).add hc
    refine h1.mono' (hf_cont.comp (continuous_const.add continuous_add)).aestronglyMeasurable
      (Eventually.of_forall fun p => ?_)
    have htri : ‖u + (p.1 + p.2)‖ ≤ ‖u‖ + ‖p.1‖ + ‖p.2‖ := by
      linarith [norm_add_le u (p.1 + p.2), norm_add_le p.1 p.2]
    have h3 : B * ‖u + (p.1 + p.2)‖ ≤ max B 0 * (‖u‖ + ‖p.1‖ + ‖p.2‖) := by
      calc B * ‖u + (p.1 + p.2)‖ ≤ max B 0 * ‖u + (p.1 + p.2)‖ :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
        _ ≤ max B 0 * (‖u‖ + ‖p.1‖ + ‖p.2‖) := mul_le_mul_of_nonneg_left htri hB0
    linarith [hf_bound (u + (p.1 + p.2)), le_abs_self A]
  rw [integral_prod _ hint_prod]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  dsimp only
  rw [add_assoc]

/-- **the core construction (exact variance-exchange identity for `H_{2s} - H_s`):**
For continuous `p : EuclideanSpace ℝ (Fin d) → E` of linear growth and `s > 0`,
`momentMap (2 * s) p u₀ v - momentMap s p u₀ v = s⁻¹ • ∫ z, ⟪v, z⟫ • (gaussConv s p (u₀ + z) - p (u₀ + z)) ∂gaussMeas d s`. -/
theorem momentMap_two_mul_sub {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {s : ℝ} (hs : 0 < s)
    {p : EuclideanSpace ℝ (Fin d) → E} {A B : ℝ}
    (hp_cont : Continuous p) (hp_bound : ∀ y, ‖p y‖ ≤ A + B * ‖y‖)
    (u₀ v : EuclideanSpace ℝ (Fin d)) :
    momentMap (2 * s) p u₀ v - momentMap s p u₀ v =
      s⁻¹ • ∫ z, ⟪v, z⟫ • (gaussConv s p (u₀ + z) - p (u₀ + z)) ∂gaussMeas d s := by
  have := isProbabilityMeasure_gaussMeas d s
  have h2s : 2 * s = s + s := by ring
  -- Rewrite `∫ z, ⟪v, z⟫ • p (u₀ + z) ∂gaussMeas d (2*s)` as double integral over `(z, w)`
  have hdouble : ∫ z, ⟪v, z⟫ • p (u₀ + z) ∂gaussMeas d (2 * s) =
      2 • ∫ z, ⟪v, z⟫ • gaussConv s p (u₀ + z) ∂gaussMeas d s := by
    have hmap := integral_map (μ := (gaussMeas d s).prod (gaussMeas d s))
      (φ := fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) => q.1 + q.2)
      (f := fun z : EuclideanSpace ℝ (Fin d) => ⟪v, z⟫ • p (u₀ + z))
      continuous_add.measurable.aemeasurable
      (((continuous_const.inner continuous_id).smul
        (hp_cont.comp (continuous_const.add continuous_id))).aestronglyMeasurable)
    rw [gaussMeas_add_map d hs.le hs.le, ← h2s] at hmap
    rw [hmap]
    -- Split `⟪v, z + w⟫ • p (u₀ + (z + w))` into two symmetric integrable terms
    have hint_first : Integrable
        (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
          ⟪v, q.1⟫ • p (u₀ + (q.1 + q.2))) ((gaussMeas d s).prod (gaussMeas d s)) := by
      have hB0 : 0 ≤ max B 0 := le_max_right _ _
      have ha : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
          (‖v‖ * (|A| + max B 0 * ‖u₀‖)) * ‖q.1‖) ((gaussMeas d s).prod (gaussMeas d s)) :=
        (((integrable_norm_pow_gaussMeas d s 1).congr
          (Eventually.of_forall fun z => by simp)).const_mul _).comp_fst _
      have hb : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
          (‖v‖ * max B 0) * ‖q.1‖ ^ 2) ((gaussMeas d s).prod (gaussMeas d s)) :=
        ((integrable_norm_pow_gaussMeas d s 2).const_mul _).comp_fst _
      have hc : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
          (‖v‖ * max B 0) * (‖q.1‖ * ‖q.2‖)) ((gaussMeas d s).prod (gaussMeas d s)) := by
        have h1 : Integrable (fun z : EuclideanSpace ℝ (Fin d) => ‖z‖) (gaussMeas d s) :=
          (integrable_norm_pow_gaussMeas d s 1).congr (Eventually.of_forall fun z => by simp)
        exact (h1.mul_prod h1).const_mul _
      refine ((ha.add hb).add hc).mono'
        (((continuous_const.inner continuous_fst).smul
          (hp_cont.comp (continuous_const.add continuous_add))).aestronglyMeasurable)
        (Eventually.of_forall fun q => ?_)
      rw [norm_smul, Real.norm_eq_abs]
      have hcs : |⟪v, q.1⟫| ≤ ‖v‖ * ‖q.1‖ := abs_real_inner_le_norm v q.1
      have htri : ‖u₀ + (q.1 + q.2)‖ ≤ ‖u₀‖ + ‖q.1‖ + ‖q.2‖ := by
        linarith [norm_add_le u₀ (q.1 + q.2), norm_add_le q.1 q.2]
      have hp_le : ‖p (u₀ + (q.1 + q.2))‖ ≤ (|A| + max B 0 * ‖u₀‖) + max B 0 * ‖q.1‖ + max B 0 * ‖q.2‖ := by
        have h3 : B * ‖u₀ + (q.1 + q.2)‖ ≤ max B 0 * (‖u₀‖ + ‖q.1‖ + ‖q.2‖) := by
          calc B * ‖u₀ + (q.1 + q.2)‖ ≤ max B 0 * ‖u₀ + (q.1 + q.2)‖ :=
                mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
            _ ≤ max B 0 * (‖u₀‖ + ‖q.1‖ + ‖q.2‖) := mul_le_mul_of_nonneg_left htri hB0
        linarith [hp_bound (u₀ + (q.1 + q.2)), le_abs_self A]
      calc |⟪v, q.1⟫| * ‖p (u₀ + (q.1 + q.2))‖
          ≤ (‖v‖ * ‖q.1‖) * ((|A| + max B 0 * ‖u₀‖) + max B 0 * ‖q.1‖ + max B 0 * ‖q.2‖) :=
            mul_le_mul hcs hp_le (norm_nonneg _) (by positivity)
        _ = ‖v‖ * (|A| + max B 0 * ‖u₀‖) * ‖q.1‖ + ‖v‖ * max B 0 * ‖q.1‖ ^ 2 +
              ‖v‖ * max B 0 * (‖q.1‖ * ‖q.2‖) := by ring
    have hint_second : Integrable
        (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
          ⟪v, q.2⟫ • p (u₀ + (q.1 + q.2))) ((gaussMeas d s).prod (gaussMeas d s)) := by
      have hswap := Measure.measurePreserving_swap (μ := gaussMeas d s) (ν := gaussMeas d s)
      exact (hswap.integrable_comp_of_integrable hint_first).congr
        (Eventually.of_forall fun q => by simp [add_comm])
    have hsplit : ∀ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        ⟪v, q.1 + q.2⟫ • p (u₀ + (q.1 + q.2)) =
        ⟪v, q.1⟫ • p (u₀ + (q.1 + q.2)) + ⟪v, q.2⟫ • p (u₀ + (q.1 + q.2)) :=
      fun q => by rw [inner_add_right, add_smul]
    simp_rw [hsplit]
    rw [integral_add hint_first hint_second]
    have hsym : ∫ q, ⟪v, q.2⟫ • p (u₀ + (q.1 + q.2)) ∂(gaussMeas d s).prod (gaussMeas d s) =
        ∫ q, ⟪v, q.1⟫ • p (u₀ + (q.1 + q.2)) ∂(gaussMeas d s).prod (gaussMeas d s) := by
      rw [integral_prod_symm _ hint_second, integral_prod _ hint_first]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      refine integral_congr_ae (Eventually.of_forall fun w => ?_)
      dsimp only
      rw [add_comm w z]
    rw [hsym, ← two_smul ℕ, integral_prod _ hint_first]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only
    rw [integral_smul]
    dsimp only [gaussConv]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    dsimp only
    rw [add_assoc]
  have hint_conv : Integrable (fun z => ⟪v, z⟫ • gaussConv s p (u₀ + z)) (gaussMeas d s) := by
    have hB0 : 0 ≤ max B 0 := le_max_right _ _
    have h1 : Integrable (fun z : EuclideanSpace ℝ (Fin d) =>
        (‖v‖ * (|A| + max B 0 * (‖u₀‖ + Real.sqrt ((d : ℝ) * s)))) * ‖z‖) (gaussMeas d s) :=
      ((integrable_norm_pow_gaussMeas d s 1).congr
        (Eventually.of_forall fun z => by simp)).const_mul _
    have h2 : Integrable (fun z : EuclideanSpace ℝ (Fin d) =>
        (‖v‖ * max B 0) * ‖z‖ ^ 2) (gaussMeas d s) :=
      (integrable_norm_pow_gaussMeas d s 2).const_mul _
    have hp_cont_conv : AEStronglyMeasurable
        (fun z => ⟪v, z⟫ • gaussConv s p (u₀ + z)) (gaussMeas d s) := by
      have hint_first : Integrable
          (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
            ⟪v, q.1⟫ • p (u₀ + (q.1 + q.2))) ((gaussMeas d s).prod (gaussMeas d s)) := by
        have ha : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
            (‖v‖ * (|A| + max B 0 * ‖u₀‖)) * ‖q.1‖) ((gaussMeas d s).prod (gaussMeas d s)) :=
          (((integrable_norm_pow_gaussMeas d s 1).congr
            (Eventually.of_forall fun z => by simp)).const_mul _).comp_fst _
        have hb : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
            (‖v‖ * max B 0) * ‖q.1‖ ^ 2) ((gaussMeas d s).prod (gaussMeas d s)) :=
          ((integrable_norm_pow_gaussMeas d s 2).const_mul _).comp_fst _
        have hc : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
            (‖v‖ * max B 0) * (‖q.1‖ * ‖q.2‖)) ((gaussMeas d s).prod (gaussMeas d s)) := by
          have h1' : Integrable (fun z : EuclideanSpace ℝ (Fin d) => ‖z‖) (gaussMeas d s) :=
            (integrable_norm_pow_gaussMeas d s 1).congr (Eventually.of_forall fun z => by simp)
          exact (h1'.mul_prod h1').const_mul _
        refine ((ha.add hb).add hc).mono'
          (((continuous_const.inner continuous_fst).smul
            (hp_cont.comp (continuous_const.add continuous_add))).aestronglyMeasurable)
          (Eventually.of_forall fun q => ?_)
        rw [norm_smul, Real.norm_eq_abs]
        have hcs : |⟪v, q.1⟫| ≤ ‖v‖ * ‖q.1‖ := abs_real_inner_le_norm v q.1
        have htri : ‖u₀ + (q.1 + q.2)‖ ≤ ‖u₀‖ + ‖q.1‖ + ‖q.2‖ := by
          linarith [norm_add_le u₀ (q.1 + q.2), norm_add_le q.1 q.2]
        have hp_le : ‖p (u₀ + (q.1 + q.2))‖ ≤ (|A| + max B 0 * ‖u₀‖) + max B 0 * ‖q.1‖ + max B 0 * ‖q.2‖ := by
          have h3 : B * ‖u₀ + (q.1 + q.2)‖ ≤ max B 0 * (‖u₀‖ + ‖q.1‖ + ‖q.2‖) := by
            calc B * ‖u₀ + (q.1 + q.2)‖ ≤ max B 0 * ‖u₀ + (q.1 + q.2)‖ :=
                  mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
              _ ≤ max B 0 * (‖u₀‖ + ‖q.1‖ + ‖q.2‖) := mul_le_mul_of_nonneg_left htri hB0
          linarith [hp_bound (u₀ + (q.1 + q.2)), le_abs_self A]
        calc |⟪v, q.1⟫| * ‖p (u₀ + (q.1 + q.2))‖
            ≤ (‖v‖ * ‖q.1‖) * ((|A| + max B 0 * ‖u₀‖) + max B 0 * ‖q.1‖ + max B 0 * ‖q.2‖) :=
              mul_le_mul hcs hp_le (norm_nonneg _) (by positivity)
          _ = ‖v‖ * (|A| + max B 0 * ‖u₀‖) * ‖q.1‖ + ‖v‖ * max B 0 * ‖q.1‖ ^ 2 +
                ‖v‖ * max B 0 * (‖q.1‖ * ‖q.2‖) := by ring
      have hmeas_int := hint_first.aestronglyMeasurable.integral_prod_right'
      refine hmeas_int.congr (Eventually.of_forall fun z => ?_)
      dsimp only
      rw [integral_smul]
      dsimp only [gaussConv]
      congr 1; refine integral_congr_ae (Eventually.of_forall fun w => ?_); dsimp only; rw [add_assoc]
    refine (h1.add h2).mono' hp_cont_conv (Eventually.of_forall fun z => ?_)
    rw [norm_smul, Real.norm_eq_abs]
    have hcs : |⟪v, z⟫| ≤ ‖v‖ * ‖z‖ := abs_real_inner_le_norm v z
    have hgrowth := gaussConv_linear_growth hs.le hB0 hp_cont
      (fun y => (hp_bound y).trans (add_le_add (le_abs_self A)
        (mul_le_mul_of_nonneg_right (le_max_left B 0) (norm_nonneg y)))) (u₀ + z)
    have htri : ‖u₀ + z‖ ≤ ‖u₀‖ + ‖z‖ := norm_add_le u₀ z
    have hgrowth' : ‖gaussConv s p (u₀ + z)‖ ≤
        (|A| + max B 0 * (‖u₀‖ + Real.sqrt ((d : ℝ) * s))) + max B 0 * ‖z‖ := by
      have := mul_le_mul_of_nonneg_left htri hB0
      linarith
    calc |⟪v, z⟫| * ‖gaussConv s p (u₀ + z)‖
        ≤ (‖v‖ * ‖z‖) * ((|A| + max B 0 * (‖u₀‖ + Real.sqrt ((d : ℝ) * s))) + max B 0 * ‖z‖) :=
          mul_le_mul hcs hgrowth' (norm_nonneg _) (by positivity)
      _ = ‖v‖ * (|A| + max B 0 * (‖u₀‖ + Real.sqrt ((d : ℝ) * s))) * ‖z‖ +
            ‖v‖ * max B 0 * ‖z‖ ^ 2 := by ring
  have hint_p := integrable_inner_smul_of_linear_growth s hp_cont hp_bound u₀ v
  dsimp only [momentMap]
  rw [hdouble, ← Nat.cast_smul_eq_nsmul ℝ 2, smul_smul]
  have hcancel : (2 * s)⁻¹ * ((2 : ℕ) : ℝ) = s⁻¹ := by push_cast; field_simp [hs.ne']
  rw [hcancel, ← smul_sub, ← integral_sub hint_conv hint_p]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  rw [smul_sub]

/-- **the core construction (signed-density integration monotonicity):**
For `0 < s`, unit `v` (`‖v‖ = 1`), `σ ∈ {1, -1}` (`|σ| ≤ 1`), and real functions `f ≤ h`
integrable against `gaussMeas d (2 * s)` and `⟪v, ·⟫` against `gaussMeas d s`,
`∫ f ∂μ_{2s} + σ (C √s)⁻¹ ∫ ⟪v, z⟫ f ∂μ_s ≤ ∫ h ∂μ_{2s} + σ (C √s)⁻¹ ∫ ⟪v, z⟫ h ∂μ_s`. -/
theorem integral_signed_density_le {d : ℕ} {s : ℝ} (hs : 0 < s)
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) {σ : ℝ} (hσ : |σ| ≤ 1)
    {f h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf2 : Integrable f (gaussMeas d (2 * s)))
    (hh2 : Integrable h (gaussMeas d (2 * s)))
    (hf1 : Integrable (fun z => ⟪v, z⟫ * f z) (gaussMeas d s))
    (hh1 : Integrable (fun z => ⟪v, z⟫ * h z) (gaussMeas d s))
    (hle : ∀ z, f z ≤ h z) :
    (∫ z, f z ∂gaussMeas d (2 * s)) +
      σ * (gaussDimConst d * Real.sqrt s)⁻¹ * (∫ z, ⟪v, z⟫ * f z ∂gaussMeas d s) ≤
    (∫ z, h z ∂gaussMeas d (2 * s)) +
      σ * (gaussDimConst d * Real.sqrt s)⁻¹ * (∫ z, ⟪v, z⟫ * h z ∂gaussMeas d s) := by
  have h2s : 0 < 2 * s := by linarith
  have hCs_pos : 0 < gaussDimConst d * Real.sqrt s :=
    mul_pos (gaussDimConst_pos d) (Real.sqrt_pos.mpr hs)
  -- Convert both integrals to density-weighted Lebesgue integrals
  have hconv_vol : ∀ (g : EuclideanSpace ℝ (Fin d) → ℝ),
      Integrable g (gaussMeas d (2 * s)) →
      Integrable (fun z => ⟪v, z⟫ * g z) (gaussMeas d s) →
      Integrable (fun z => (gaussDens d (2 * s) z +
          σ * (gaussDimConst d * Real.sqrt s)⁻¹ * (⟪v, z⟫ * gaussDens d s z)) * g z) volume ∧
      (∫ z, g z ∂gaussMeas d (2 * s)) +
        σ * (gaussDimConst d * Real.sqrt s)⁻¹ * (∫ z, ⟪v, z⟫ * g z ∂gaussMeas d s) =
      ∫ z, (gaussDens d (2 * s) z +
        σ * (gaussDimConst d * Real.sqrt s)⁻¹ * (⟪v, z⟫ * gaussDens d s z)) * g z ∂volume := by
    intro g hg2 hg1
    have hv2 : Integrable (fun z => gaussDens d (2 * s) z * g z) volume := by
      rw [gaussMeas_eq_withDensity d h2s, integrable_withDensity_iff
        (measurable_gaussDens d (2 * s)).ennreal_ofReal
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at hg2
      refine hg2.congr (Eventually.of_forall fun z => ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (gaussDens_nonneg d (2 * s) z), mul_comm]
    have hv1 : Integrable (fun z => gaussDens d s z * (⟪v, z⟫ * g z)) volume := by
      rw [gaussMeas_eq_withDensity d hs, integrable_withDensity_iff
        (measurable_gaussDens d s).ennreal_ofReal
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at hg1
      refine hg1.congr (Eventually.of_forall fun z => ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (gaussDens_nonneg d s z), mul_comm]
    have hrew : (fun z => (gaussDens d (2 * s) z +
        σ * (gaussDimConst d * Real.sqrt s)⁻¹ * (⟪v, z⟫ * gaussDens d s z)) * g z) =
        fun z => gaussDens d (2 * s) z * g z +
          (σ * (gaussDimConst d * Real.sqrt s)⁻¹) * (gaussDens d s z * (⟪v, z⟫ * g z)) := by
      ext z; ring
    refine ⟨?_, ?_⟩
    · rw [hrew]; exact hv2.add (hv1.const_mul _)
    · rw [hrew, integral_add hv2 (hv1.const_mul _), integral_const_mul,
        integral_gaussMeas_eq_density h2s, integral_gaussMeas_eq_density hs]
      simp [smul_eq_mul]
  obtain ⟨hint_f, heq_f⟩ := hconv_vol f hf2 hf1
  obtain ⟨hint_h, heq_h⟩ := hconv_vol h hh2 hh1
  rw [heq_f, heq_h]
  refine integral_mono hint_f hint_h fun z => ?_
  refine mul_le_mul_of_nonneg_left (hle z) ?_
  -- Density nonnegativity from `norm_mul_gaussDens_le`
  have hcomp := norm_mul_gaussDens_le d hs z
  have hcs : |⟪v, z⟫| ≤ ‖z‖ := by
    calc |⟪v, z⟫| ≤ ‖v‖ * ‖z‖ := abs_real_inner_le_norm v z
      _ = ‖z‖ := by rw [hv, one_mul]
  have habs : |σ * (gaussDimConst d * Real.sqrt s)⁻¹ * (⟪v, z⟫ * gaussDens d s z)| ≤
      gaussDens d (2 * s) z := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hCs_pos),
      abs_of_nonneg (gaussDens_nonneg d s z)]
    calc |σ| * (gaussDimConst d * Real.sqrt s)⁻¹ * (|⟪v, z⟫| * gaussDens d s z)
        ≤ 1 * (gaussDimConst d * Real.sqrt s)⁻¹ * (‖z‖ * gaussDens d s z) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hσ (inv_nonneg.mpr hCs_pos.le))
            (mul_le_mul_of_nonneg_right hcs (gaussDens_nonneg d s z))
            (mul_nonneg (abs_nonneg _) (gaussDens_nonneg d s z))
            (mul_nonneg zero_le_one (inv_nonneg.mpr hCs_pos.le))
      _ ≤ (gaussDimConst d * Real.sqrt s)⁻¹ *
            (gaussDimConst d * Real.sqrt s * gaussDens d (2 * s) z) := by
          rw [one_mul]
          exact mul_le_mul_of_nonneg_left hcomp (inv_nonneg.mpr hCs_pos.le)
      _ = gaussDens d (2 * s) z := by rw [← mul_assoc, inv_mul_cancel₀ hCs_pos.ne', one_mul]
  linarith [(abs_le.mp habs).1]

/-- Integral comparison `∫ ‖z‖ * g z ∂μ_s ≤ C √s ∫ g z ∂μ_{2s}` for nonnegative `g`. -/
theorem integral_norm_mul_le_gaussMeas {d : ℕ} {s : ℝ} (hs : 0 < s)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_nn : ∀ z, 0 ≤ g z)
    (hg2 : Integrable g (gaussMeas d (2 * s)))
    (hg1 : Integrable (fun z => ‖z‖ * g z) (gaussMeas d s)) :
    ∫ z, ‖z‖ * g z ∂gaussMeas d s ≤
      gaussDimConst d * Real.sqrt s * ∫ z, g z ∂gaussMeas d (2 * s) := by
  have h2s : 0 < 2 * s := by linarith
  rw [integral_gaussMeas_eq_density hs, integral_gaussMeas_eq_density h2s, ← integral_const_mul]
  have hv1 : Integrable (fun z => gaussDens d s z • (‖z‖ * g z)) volume := by
    rw [gaussMeas_eq_withDensity d hs, integrable_withDensity_iff
      (measurable_gaussDens d s).ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at hg1
    refine hg1.congr (Eventually.of_forall fun z => ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (gaussDens_nonneg d s z), smul_eq_mul, mul_comm]
  have hv2 : Integrable (fun z => gaussDimConst d * Real.sqrt s * (gaussDens d (2 * s) z • g z)) volume := by
    rw [gaussMeas_eq_withDensity d h2s, integrable_withDensity_iff
      (measurable_gaussDens d (2 * s)).ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at hg2
    exact (hg2.congr (Eventually.of_forall fun z => by
      dsimp only
      rw [ENNReal.toReal_ofReal (gaussDens_nonneg d (2 * s) z), smul_eq_mul, mul_comm])).const_mul _
  refine integral_mono hv1 hv2 fun z => ?_
  simp only [smul_eq_mul]
  have h1 := mul_le_mul_of_nonneg_right (norm_mul_gaussDens_le d hs z) (hg_nn z)
  linarith

/-- Uniform local Lipschitz bound for `u ↦ gaussConv τ g u` on `closedBall 0 R₀`
(depends ONLY on `d, τ, R₀, A, B` — supplies uniform equicontinuity for the Brouwer limit!). -/
theorem gaussConv_lipschitzOn_closedBall {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {τ R₀ A B : ℝ} (hτ : 0 < τ) (hR₀ : 0 ≤ R₀) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ L : ℝ, 0 ≤ L ∧
      ∀ (g : EuclideanSpace ℝ (Fin d) → E),
        Continuous g → (∀ y, ‖g y‖ ≤ A + B * ‖y‖) →
        ∀ u₁ u₂ : EuclideanSpace ℝ (Fin d), ‖u₁‖ ≤ R₀ → ‖u₂‖ ≤ R₀ →
          ‖gaussConv τ g u₁ - gaussConv τ g u₂‖ ≤ L * ‖u₁ - u₂‖ := by
  have := isProbabilityMeasure_gaussMeas d (2 * τ)
  have h2τ : 0 < 2 * τ := by linarith
  -- Pointwise Lipschitz estimate on `u ↦ gaussDens d τ (y - u)` over `‖u‖ ≤ R₀`
  let K_exp : ℝ := (Real.sqrt 2) ^ d * Real.exp (R₀ ^ 2 / (2 * τ)) / τ
  have hK_nn : 0 ≤ K_exp := by dsimp only [K_exp]; positivity
  have hdens_lip : ∀ (y u₁ u₂ : EuclideanSpace ℝ (Fin d)), ‖u₁‖ ≤ R₀ → ‖u₂‖ ≤ R₀ →
      |gaussDens d τ (y - u₁) - gaussDens d τ (y - u₂)| ≤
        K_exp * (‖y‖ + R₀) * gaussDens d (2 * τ) y * ‖u₁ - u₂‖ := by
    intro y u₁ u₂ hu₁ hu₂
    rw [gaussDens_eq_exp d hτ, gaussDens_eq_exp d hτ, gaussDens_eq_exp d h2τ, ← mul_sub]
    have hden_ratio : ((Real.sqrt (2 * Real.pi * τ)) ^ d)⁻¹ =
        (Real.sqrt 2) ^ d * ((Real.sqrt (2 * Real.pi * (2 * τ))) ^ d)⁻¹ := by
      have h1 : (Real.sqrt (2 * Real.pi * (2 * τ))) ^ d =
          (Real.sqrt 2) ^ d * (Real.sqrt (2 * Real.pi * τ)) ^ d := by
        rw [← mul_pow, ← Real.sqrt_mul zero_le_two]; congr 2; ring
      have hpos : 0 < (Real.sqrt 2) ^ d := by positivity
      rw [h1, mul_inv, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
    rw [abs_mul, abs_of_pos (by positivity : 0 < ((Real.sqrt (2 * Real.pi * τ)) ^ d)⁻¹),
      hden_ratio]
    -- Apply MVT to `t ↦ exp(-t)` between `a₁ = ‖y - u₁‖^2 / (2τ)` and `a₂ = ‖y - u₂‖^2 / (2τ)`
    set a₁ : ℝ := ‖y - u₁‖ ^ 2 / (2 * τ)
    set a₂ : ℝ := ‖y - u₂‖ ^ 2 / (2 * τ)
    have hlow : ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ ≤ R₀ →
        ‖y‖ ^ 2 / (4 * τ) - R₀ ^ 2 / (2 * τ) ≤ ‖y - u‖ ^ 2 / (2 * τ) := by
      intro u hu
      have h1 : ‖y‖ ^ 2 ≤ 2 * ‖y - u‖ ^ 2 + 2 * ‖u‖ ^ 2 := by
        have htri : ‖y‖ ≤ ‖y - u‖ + ‖u‖ := by
          have : y = (y - u) + u := by abel
          conv_lhs => rw [this]
          exact norm_add_le _ _
        nlinarith [sq_nonneg (‖y - u‖ - ‖u‖), norm_nonneg y]
      have hu2 : ‖u‖ ^ 2 ≤ R₀ ^ 2 := pow_le_pow_left₀ (norm_nonneg u) hu 2
      have h2 : ‖y‖ ^ 2 / 2 - R₀ ^ 2 ≤ ‖y - u‖ ^ 2 := by linarith
      have h3 := div_le_div_of_nonneg_right h2 (show 0 ≤ 2 * τ by positivity)
      linarith [show (‖y‖ ^ 2 / 2 - R₀ ^ 2) / (2 * τ) = ‖y‖ ^ 2 / (4 * τ) - R₀ ^ 2 / (2 * τ) by ring]
    have hmin_ge : ‖y‖ ^ 2 / (4 * τ) - R₀ ^ 2 / (2 * τ) ≤ min a₁ a₂ :=
      le_min (hlow u₁ hu₁) (hlow u₂ hu₂)
    have hexp_diff : |Real.exp (-a₁) - Real.exp (-a₂)| ≤
        Real.exp (R₀ ^ 2 / (2 * τ)) * Real.exp (-‖y‖ ^ 2 / (2 * (2 * τ))) * |a₁ - a₂| := by
      -- For `x₁, x₂ ≤ M`, `|exp x₁ - exp x₂| ≤ exp M * |x₁ - x₂|` via `Real.exp_sub` / `exp x - 1 ≤ x exp x`
      have hbase : ∀ x y : ℝ, x ≤ y → Real.exp y - Real.exp x ≤ Real.exp y * (y - x) := by
        intro x y hxy
        have h1 : 1 + (x - y) ≤ Real.exp (x - y) := by
          have := Real.add_one_le_exp (x - y); linarith
        have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos y).le
        rw [← Real.exp_add, add_sub_cancel] at h2
        linarith
      have hstep : |Real.exp (-a₁) - Real.exp (-a₂)| ≤ Real.exp (-min a₁ a₂) * |a₁ - a₂| := by
        rcases le_total a₁ a₂ with hle | hle
        · rw [min_eq_left hle, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg hle))),
            abs_of_nonpos (sub_nonpos.mpr hle)]
          have := hbase (-a₂) (-a₁) (neg_le_neg hle)
          linarith
        · rw [min_eq_right hle, abs_sub_comm,
            abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg hle))),
            abs_of_nonneg (sub_nonneg.mpr hle)]
          have := hbase (-a₁) (-a₂) (neg_le_neg hle)
          linarith
      have hmono : Real.exp (-min a₁ a₂) ≤
          Real.exp (R₀ ^ 2 / (2 * τ)) * Real.exp (-‖y‖ ^ 2 / (2 * (2 * τ))) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        linarith [show R₀ ^ 2 / (2 * τ) + -‖y‖ ^ 2 / (2 * (2 * τ)) =
            -(‖y‖ ^ 2 / (4 * τ) - R₀ ^ 2 / (2 * τ)) by ring]
      exact hstep.trans (mul_le_mul_of_nonneg_right hmono (abs_nonneg _))
    have ha_diff : |a₁ - a₂| ≤ (‖y‖ + R₀) / τ * ‖u₁ - u₂‖ := by
      dsimp only [a₁, a₂]
      rw [← sub_div, abs_div, abs_of_pos (show 0 < 2 * τ by positivity),
        show ‖y - u₁‖ ^ 2 - ‖y - u₂‖ ^ 2 = (‖y - u₁‖ + ‖y - u₂‖) * (‖y - u₁‖ - ‖y - u₂‖) by ring,
        abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      have hsum : ‖y - u₁‖ + ‖y - u₂‖ ≤ 2 * (‖y‖ + R₀) := by
        have h1 : ‖y - u₁‖ ≤ ‖y‖ + ‖u₁‖ := norm_sub_le _ _
        have h2 : ‖y - u₂‖ ≤ ‖y‖ + ‖u₂‖ := norm_sub_le _ _
        linarith
      have hsub : |‖y - u₁‖ - ‖y - u₂‖| ≤ ‖u₁ - u₂‖ := by
        calc |‖y - u₁‖ - ‖y - u₂‖| ≤ ‖(y - u₁) - (y - u₂)‖ := abs_norm_sub_norm_le _ _
          _ = ‖u₂ - u₁‖ := by congr 1; abel
          _ = ‖u₁ - u₂‖ := norm_sub_rev _ _
      have hmul := mul_le_mul hsum hsub (abs_nonneg _) (by positivity)
      have hdiv := div_le_div_of_nonneg_right hmul (show 0 ≤ 2 * τ by positivity)
      have hsimpl : 2 * (‖y‖ + R₀) * ‖u₁ - u₂‖ / (2 * τ) = (‖y‖ + R₀) / τ * ‖u₁ - u₂‖ := by
        field_simp [hτ.ne']
      linarith
    have hcomb := hexp_diff.trans (mul_le_mul_of_nonneg_left ha_diff (by positivity))
    have hmul_c := mul_le_mul_of_nonneg_left hcomb
      (show 0 ≤ (Real.sqrt 2) ^ d * ((Real.sqrt (2 * Real.pi * (2 * τ))) ^ d)⁻¹ by positivity)
    have hneg_eq : -‖y - u₁‖ ^ 2 / (2 * τ) = -a₁ := by dsimp only [a₁]; ring
    have hneg_eq2 : -‖y - u₂‖ ^ 2 / (2 * τ) = -a₂ := by dsimp only [a₂]; ring
    rw [hneg_eq, hneg_eq2]
    calc (Real.sqrt 2) ^ d * ((Real.sqrt (2 * Real.pi * (2 * τ))) ^ d)⁻¹ *
          |Real.exp (-a₁) - Real.exp (-a₂)|
        ≤ (Real.sqrt 2) ^ d * ((Real.sqrt (2 * Real.pi * (2 * τ))) ^ d)⁻¹ *
          (Real.exp (R₀ ^ 2 / (2 * τ)) * Real.exp (-‖y‖ ^ 2 / (2 * (2 * τ))) *
            ((‖y‖ + R₀) / τ * ‖u₁ - u₂‖)) := hmul_c
      _ = K_exp * (‖y‖ + R₀) *
          (((Real.sqrt (2 * Real.pi * (2 * τ))) ^ d)⁻¹ * Real.exp (-‖y‖ ^ 2 / (2 * (2 * τ)))) *
            ‖u₁ - u₂‖ := by dsimp only [K_exp]; ring
  -- Integrate `K_exp * (‖y‖ + R₀) * (A + B * ‖y‖)` against `gaussMeas d (2 * τ)`
  let L : ℝ := ∫ y, K_exp * (‖y‖ + R₀) * (A + B * ‖y‖) ∂gaussMeas d (2 * τ)
  have hint_L : Integrable (fun y : EuclideanSpace ℝ (Fin d) =>
      K_exp * (‖y‖ + R₀) * (A + B * ‖y‖)) (gaussMeas d (2 * τ)) := by
    have h1 : Integrable (fun y : EuclideanSpace ℝ (Fin d) => ‖y‖) (gaussMeas d (2 * τ)) :=
      (integrable_norm_pow_gaussMeas d (2 * τ) 1).congr (Eventually.of_forall fun z => by simp)
    have h2 := integrable_norm_pow_gaussMeas d (2 * τ) 2
    have hexp : (fun y : EuclideanSpace ℝ (Fin d) => K_exp * (‖y‖ + R₀) * (A + B * ‖y‖)) =
        fun y => (K_exp * R₀ * A) + (K_exp * (A + R₀ * B)) * ‖y‖ + (K_exp * B) * ‖y‖ ^ 2 := by
      ext y; ring
    rw [hexp]
    exact ((integrable_const _).add (h1.const_mul _)).add (h2.const_mul _)
  refine ⟨L, integral_nonneg fun y => by positivity, fun g hg_cont hg_bd u₁ u₂ hu₁ hu₂ => ?_⟩
  -- Rewrite `gaussConv τ g u` via shift `y = u + z` in Lebesgue integral
  have hshift : ∀ u : EuclideanSpace ℝ (Fin d),
      gaussConv τ g u = ∫ y, gaussDens d τ (y - u) • g y ∂volume ∧
      Integrable (fun y => gaussDens d τ (y - u) • g y) volume := by
    intro u
    have hint_z : Integrable (fun z => gaussDens d τ z • g (u + z)) volume := by
      have hz := (integrable_of_linear_growth τ hg_cont hg_bd u).norm
      rw [gaussMeas_eq_withDensity d hτ, integrable_withDensity_iff
        (measurable_gaussDens d τ).ennreal_ofReal
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at hz
      have hdom : Integrable (fun z => gaussDens d τ z * ‖g (u + z)‖) volume :=
        hz.congr (Eventually.of_forall fun z => by
          dsimp only
          rw [ENNReal.toReal_ofReal (gaussDens_nonneg d τ z), mul_comm])
      refine hdom.mono'
        ((measurable_gaussDens d τ).aestronglyMeasurable.smul
          (hg_cont.comp (continuous_const.add continuous_id)).aestronglyMeasurable)
        (Eventually.of_forall fun z => ?_)
      rw [norm_smul, Real.norm_of_nonneg (gaussDens_nonneg d τ z)]
    have hcomp := MeasureTheory.integral_add_left_eq_self
      (f := fun y => gaussDens d τ (y - u) • g y) (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) u
    have hcomp_int : Integrable (fun y => gaussDens d τ (y - u) • g y) volume := by
      have hmp := MeasureTheory.measurePreserving_add_left (volume : Measure (EuclideanSpace ℝ (Fin d))) u
      exact (hmp.integrable_comp_emb (measurableEmbedding_addLeft u)).mp
        (by simpa [Function.comp_def, add_sub_cancel_left] using hint_z)
    refine ⟨?_, hcomp_int⟩
    dsimp only [gaussConv]
    rw [integral_gaussMeas_eq_density hτ]
    simpa [add_sub_cancel_left] using hcomp
  obtain ⟨h1_eq, h1_int⟩ := hshift u₁
  obtain ⟨h2_eq, h2_int⟩ := hshift u₂
  rw [h1_eq, h2_eq, ← integral_sub h1_int h2_int]
  have hint_vol_L : Integrable (fun y : EuclideanSpace ℝ (Fin d) =>
      gaussDens d (2 * τ) y * (K_exp * (‖y‖ + R₀) * (A + B * ‖y‖)) * ‖u₁ - u₂‖) volume := by
    rw [gaussMeas_eq_withDensity d h2τ, integrable_withDensity_iff
      (measurable_gaussDens d (2 * τ)).ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at hint_L
    exact ((hint_L.congr (Eventually.of_forall fun y => by
      dsimp only
      rw [ENNReal.toReal_ofReal (gaussDens_nonneg d (2 * τ) y), mul_comm])).mul_const ‖u₁ - u₂‖)
  have hnorm_le : ‖∫ y, (gaussDens d τ (y - u₁) • g y - gaussDens d τ (y - u₂) • g y) ∂volume‖ ≤
      ∫ y, gaussDens d (2 * τ) y * (K_exp * (‖y‖ + R₀) * (A + B * ‖y‖)) * ‖u₁ - u₂‖ ∂volume := by
    refine (norm_integral_le_integral_norm _).trans
      (integral_mono (h1_int.sub h2_int).norm hint_vol_L fun y => ?_)
    rw [← sub_smul, norm_smul, Real.norm_eq_abs]
    have hdl := hdens_lip y u₁ u₂ hu₁ hu₂
    have hgb := hg_bd y
    have hdl_nn : 0 ≤ K_exp * (‖y‖ + R₀) * gaussDens d (2 * τ) y * ‖u₁ - u₂‖ :=
      mul_nonneg (mul_nonneg (mul_nonneg hK_nn (add_nonneg (norm_nonneg y) hR₀))
        (gaussDens_nonneg d (2 * τ) y)) (norm_nonneg _)
    calc |gaussDens d τ (y - u₁) - gaussDens d τ (y - u₂)| * ‖g y‖
        ≤ (K_exp * (‖y‖ + R₀) * gaussDens d (2 * τ) y * ‖u₁ - u₂‖) * (A + B * ‖y‖) :=
          mul_le_mul hdl hgb (norm_nonneg _) hdl_nn
      _ = gaussDens d (2 * τ) y * (K_exp * (‖y‖ + R₀) * (A + B * ‖y‖)) * ‖u₁ - u₂‖ := by ring
  refine hnorm_le.trans_eq ?_
  rw [integral_mul_const]
  congr 1
  dsimp only [L]
  rw [integral_gaussMeas_eq_density h2τ]
  simp [smul_eq_mul]

/-- Dominated convergence for `gaussConv s (f_n) u → gaussConv s f u` under common linear growth. -/
theorem gaussConv_tendsto_of_dominated {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : ℝ) {f_seq : ℕ → EuclideanSpace ℝ (Fin d) → E} {f : EuclideanSpace ℝ (Fin d) → E}
    {A B : ℝ} (h_cont : ∀ n, Continuous (f_seq n))
    (h_bd : ∀ n y, ‖f_seq n y‖ ≤ A + B * ‖y‖)
    (h_lim : ∀ y, Tendsto (fun n => f_seq n y) atTop (𝓝 (f y)))
    (u : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun n => gaussConv s (f_seq n) u) atTop (𝓝 (gaussConv s f u)) := by
  have := isProbabilityMeasure_gaussMeas d s
  have hB0 : 0 ≤ max B 0 := le_max_right _ _
  let bound : EuclideanSpace ℝ (Fin d) → ℝ := fun z => (|A| + max B 0 * ‖u‖) + max B 0 * ‖z‖
  have hbound_int : Integrable bound (gaussMeas d s) :=
    (integrable_const _).add ((integrable_norm_pow_gaussMeas d s 1).const_mul (max B 0) |>.congr
      (Eventually.of_forall fun z => by simp))
  refine MeasureTheory.tendsto_integral_of_dominated_convergence bound
    (fun n => ((h_cont n).comp (continuous_const.add continuous_id)).aestronglyMeasurable)
    hbound_int (fun n => Eventually.of_forall fun z => ?_)
    (Eventually.of_forall fun z => h_lim (u + z))
  have htri : ‖u + z‖ ≤ ‖u‖ + ‖z‖ := norm_add_le u z
  have h3 : B * ‖u + z‖ ≤ max B 0 * (‖u‖ + ‖z‖) := by
    calc B * ‖u + z‖ ≤ max B 0 * ‖u + z‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
      _ ≤ max B 0 * (‖u‖ + ‖z‖) := mul_le_mul_of_nonneg_left htri hB0
  dsimp only [bound]
  linarith [h_bd n (u + z), le_abs_self A]

end FiniteRankC0Subspaces.GaussianMoments
