/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FiniteRankC0Subspaces.AngularMesh
public import FiniteRankC0Subspaces.AngularPrices
public import FiniteRankC0Subspaces.C0Splitting
public import FiniteRankC0Subspaces.CommonHead
public import FiniteRankC0Subspaces.ContactMeasure
public import FiniteRankC0Subspaces.Defs
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty

/-!
# Density of Norm-Attaining Operators from Subspaces of `c₀(Γ)` into `ℓ₂²` (the core construction)

Completes the proof of Kadets–López–Martín–Werner (2020) Problem 3.13 for the Euclidean plane:
for every index set `Γ` (arbitrary cardinality) and every subspace `X` of `c₀(Γ, ℝ)` (with its
inherited supremum norm), the norm-attaining operators `NA(X, ℓ₂²)` are operator-norm dense in
`L(X, ℓ₂²)`.

Combines:
- `ContactMeasure.exists_two_scale_line` (the core construction),
- `AngularMesh.exists_angular_price_curve` (the core construction),
- `AngularPrices` (`secants`, `slope_small`, `tangent`, `signed_gap`, `normer_slope`, `center`,
  `disk`, `exterior`),
- `CommonHead.local_budget`.
-/

@[expose] public section

namespace FiniteRankC0Subspaces.KLMW313Plane

open Filter Metric Set Topology
open scoped Topology
open FiniteRankC0Subspaces
open FiniteRankC0Subspaces.AngularPrices
open FiniteRankC0Subspaces.C0Splitting
open FiniteRankC0Subspaces.CommonHead
open FiniteRankC0Subspaces.AngularMesh
open FiniteRankC0Subspaces.ContactMeasure

/-! ### Part 1: Attainment and quadratic cap from the mesh limit (the core construction) -/

/-- **the core construction / the core construction (opposite secants to a small tangent vector `w`):**
Given a curve `p : ℝ → (X →L[ℝ] ℝ)` bounded by `e` on `(-1, 1)` such that `u ↦ ‖R + u • g + p u‖ + δ * a (p u)`
is convex for every unit bidual functional `a`, and a local quadratic upper bound at `u₀ ∈ (-r, r)`
with curvature `l > 0`, the right secants converge to a tangent vector `w : X →L[ℝ] ℝ` obeying
`δ * ‖p (u₀ + h) - p u₀ - h • w‖ ≤ l * h^2 / 2` for all `|h| ≤ r`, and `‖w‖ ≤ η_w`. -/
theorem exists_tangent_of_price_curve {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (R g : X →L[ℝ] ℝ) (p : ℝ → X →L[ℝ] ℝ)
    {δ l r u₀ D₀ m₀ e η_w a_w : ℝ}
    (hδ0 : 0 < δ) (hl0 : 0 < l) (hr_pos : 0 < r)
    (h2r_sub : Set.Icc (-(2 * r)) (2 * r) ⊆ Set.Ioo (-1 : ℝ) 1)
    (hu₀_lt_r : |u₀| < r)
    (hD₀ : D₀ = ‖R + u₀ • g + p u₀‖)
    (hp_small : ∀ u ∈ Set.Ioo (-1 : ℝ) 1, ‖p u‖ ≤ e)
    (hp_conv : ∀ a : StrongDual ℝ (StrongDual ℝ X), ‖a‖ ≤ 1 →
      ConvexOn ℝ (Set.Ioo (-1 : ℝ) 1) (fun u => ‖R + u • g + p u‖ + δ * a (p u)))
    (hF_cap : ∀ h : ℝ, |h| ≤ r → ‖R + (u₀ + h) • g + p (u₀ + h)‖ ≤ D₀ + m₀ * h + l * h ^ 2 / 2)
    (ha_w_pos : 0 < a_w) (ha_w_le_r : a_w ≤ r)
    (he_w : e ≤ η_w * a_w / 4) (haw_w : a_w ≤ η_w * δ / l) :
    ∃ w : X →L[ℝ] ℝ,
      ‖w‖ ≤ η_w ∧
      ∀ h : ℝ, |h| ≤ r → δ * ‖p (u₀ + h) - p u₀ - h • w‖ ≤ l * h ^ 2 / 2 := by
  let F : ℝ → ℝ := fun u => ‖R + u • g + p u‖
  let u_sec : ℝ → (X →L[ℝ] ℝ) := fun a => a⁻¹ • (p (u₀ + a) - p u₀)
  let v_sec : ℝ → (X →L[ℝ] ℝ) := fun d => d⁻¹ • (p u₀ - p (u₀ - d))
  have hsec_bound : ∀ a d : ℝ, 0 < a → a ≤ r → 0 < d → d ≤ r →
      δ * ‖u_sec a - v_sec d‖ ≤ l * (a + d) / 2 := by
    intro a d ha har hd hdr
    let vec : X →L[ℝ] ℝ := d • (a • u_sec a) + a • ((-d) • v_sec d)
    have hvec_eq : vec = d • p (u₀ + a) + a • p (u₀ - d) - (a + d) • p u₀ := by
      dsimp only [vec, u_sec, v_sec]
      rw [smul_inv_smul₀ ha.ne', smul_smul, smul_smul, mul_assoc, neg_mul,
        mul_inv_cancel₀ hd.ne', mul_neg_one]
      module
    have hvec_norm : δ * ‖vec‖ ≤ d * (F (u₀ + a) - D₀) + a * (F (u₀ - d) - D₀) := by
      have had : 0 < a + d := by linarith
      have hu_a : u₀ + a ∈ Set.Ioo (-1 : ℝ) 1 :=
        h2r_sub (abs_le.mp (by have := abs_add_le u₀ a; rw [abs_of_pos ha] at this; linarith))
      have hu_d : u₀ - d ∈ Set.Ioo (-1 : ℝ) 1 :=
        h2r_sub (abs_le.mp (by
          have := abs_sub u₀ d; rw [abs_of_pos hd] at this; linarith))
      have hcomb : (a / (a + d)) • (u₀ - d) + (d / (a + d)) • (u₀ + a) = u₀ := by
        simp only [smul_eq_mul]; field_simp [had.ne']; ring
      have hsum1 : a / (a + d) + d / (a + d) = 1 := by field_simp [had.ne']
      by_cases hvec0 : vec = 0
      · rw [hvec0, ContinuousLinearMap.opNorm_zero, mul_zero]
        have hc0 := (hp_conv 0 (by rw [ContinuousLinearMap.opNorm_zero]; exact zero_le_one)).2
          hu_d hu_a (div_nonneg ha.le had.le) (div_nonneg hd.le had.le) hsum1
        rw [hcomb] at hc0
        simp only [zero_apply, mul_zero, add_zero, smul_eq_mul] at hc0
        have hmul := mul_le_mul_of_nonneg_left hc0 had.le
        have hsimpl : (a + d) * (a / (a + d) * F (u₀ - d) + d / (a + d) * F (u₀ + a)) =
            a * F (u₀ - d) + d * F (u₀ + a) := by field_simp [had.ne']
        rw [hsimpl] at hmul
        change (a + d) * F u₀ ≤ a * F (u₀ - d) + d * F (u₀ + a) at hmul
        rw [show F u₀ = D₀ from hD₀.symm] at hmul
        linarith only [hmul]
      · obtain ⟨φ, hφ1, hφ_vec⟩ := exists_dual_vector ℝ vec (norm_ne_zero_iff.mpr hvec0)
        simp only [RCLike.ofReal_real_eq_id, id_eq] at hφ_vec
        have hneg_norm : ‖-φ‖ ≤ 1 := by rw [norm_neg]; exact hφ1.le
        have hc := (hp_conv (-φ) hneg_norm).2 hu_d hu_a (div_nonneg ha.le had.le) (div_nonneg hd.le had.le) hsum1
        rw [hcomb] at hc
        simp only [neg_apply, smul_eq_mul] at hc
        have hmul := mul_le_mul_of_nonneg_left hc had.le
        have hsimpl : (a + d) * (a / (a + d) * (F (u₀ - d) + δ * -φ (p (u₀ - d))) +
            d / (a + d) * (F (u₀ + a) + δ * -φ (p (u₀ + a)))) =
            a * (F (u₀ - d) - δ * φ (p (u₀ - d))) + d * (F (u₀ + a) - δ * φ (p (u₀ + a))) := by
          field_simp [had.ne']; ring
        rw [hsimpl] at hmul
        have hφ_exp : φ vec = d * φ (p (u₀ + a)) + a * φ (p (u₀ - d)) - (a + d) * φ (p u₀) := by
          rw [hvec_eq, map_sub, map_add, map_smul, map_smul, map_smul]
          simp only [smul_eq_mul]
        change (a + d) * (F u₀ + δ * -φ (p u₀)) ≤ _ at hmul
        rw [show F u₀ = D₀ from hD₀.symm] at hmul
        rw [← hφ_vec, hφ_exp]
        linarith only [hmul]
    have hFr : F (u₀ + a) ≤ D₀ + m₀ * a + l * a ^ 2 / 2 :=
      hF_cap a (by rw [abs_of_pos ha]; exact har)
    have hFl : F (u₀ - d) ≤ D₀ - m₀ * d + l * d ^ 2 / 2 := by
      have h1 := hF_cap (-d) (by rw [abs_neg, abs_of_pos hd]; exact hdr)
      simpa [sub_eq_add_neg, neg_sq] using h1
    exact secants (u_sec a) (v_sec d) a d l D₀ m₀ (F (u₀ + a)) (F (u₀ - d)) δ ha hd hvec_norm hFr hFl
  let step : ℕ → ℝ := fun n => r / ((n : ℝ) + 1)
  have hstep_pos : ∀ n : ℕ, 0 < step n := fun n => div_pos hr_pos (by positivity)
  have hstep_le : ∀ n : ℕ, step n ≤ r := fun n =>
    div_le_self hr_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hcauchy : CauchySeq (fun n : ℕ => u_sec (step n)) := by
    rw [Metric.cauchySeq_iff]
    intro ε' hε'
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * l * r / (δ * ε'))
    refine ⟨N₀, fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    let d : ℝ := min (step m) (step n)
    have hd_pos : 0 < d := lt_min (hstep_pos m) (hstep_pos n)
    have hd_le : d ≤ r := (min_le_left _ _).trans (hstep_le m)
    have h1 := hsec_bound (step m) d (hstep_pos m) (hstep_le m) hd_pos hd_le
    have h2 := hsec_bound (step n) d (hstep_pos n) (hstep_le n) hd_pos hd_le
    have htri : ‖u_sec (step m) - u_sec (step n)‖ ≤
        ‖u_sec (step m) - v_sec d‖ + ‖u_sec (step n) - v_sec d‖ := by
      have : u_sec (step m) - u_sec (step n) =
          (u_sec (step m) - v_sec d) - (u_sec (step n) - v_sec d) := by abel
      conv_lhs => rw [this]
      exact norm_sub_le _ _
    have hstep_m : step m < δ * ε' / (2 * l) := by
      have hm' : (N₀ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hgt : 2 * l * r / (δ * ε') < (m : ℝ) + 1 := by linarith only [hN₀, hm']
      have hmul : 2 * l * r < ((m : ℝ) + 1) * (δ * ε') := (div_lt_iff₀ (mul_pos hδ0 hε')).mp hgt
      dsimp only [step]
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      linarith only [hmul]
    have hstep_n : step n < δ * ε' / (2 * l) := by
      have hn' : (N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hgt : 2 * l * r / (δ * ε') < (n : ℝ) + 1 := by linarith only [hN₀, hn']
      have hmul : 2 * l * r < ((n : ℝ) + 1) * (δ * ε') := (div_lt_iff₀ (mul_pos hδ0 hε')).mp hgt
      dsimp only [step]
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      linarith only [hmul]
    have hd_lt : d < δ * ε' / (2 * l) := (min_le_left _ _).trans_lt hstep_m
    have hmul_tri : δ * ‖u_sec (step m) - u_sec (step n)‖ ≤ l * (step m + step n + 2 * d) / 2 := by
      have := mul_le_mul_of_nonneg_left htri hδ0.le
      linarith only [this, h1, h2]
    have hsum_lt : l * (step m + step n + 2 * d) / 2 < δ * ε' := by
      have hcancel : l * (4 * (δ * ε' / (2 * l))) / 2 = δ * ε' := by field_simp [hl0.ne']; ring
      nlinarith only [hl0, hstep_m, hstep_n, hd_lt, hcancel]
    have hlt_mul : δ * ‖u_sec (step m) - u_sec (step n)‖ < δ * ε' := hmul_tri.trans_lt hsum_lt
    exact lt_of_mul_lt_mul_left hlt_mul hδ0.le
  obtain ⟨w, hw_tend⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hstep_zero : Tendsto step atTop (𝓝 (0 : ℝ)) := by
    simpa [step] using tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hw_left : ∀ d : ℝ, 0 < d → d ≤ r → δ * ‖w - v_sec d‖ ≤ l * d / 2 := by
    intro d hd hdr
    have hlim_l : Tendsto (fun n : ℕ => δ * ‖u_sec (step n) - v_sec d‖) atTop (𝓝 (δ * ‖w - v_sec d‖)) :=
      tendsto_const_nhds.mul ((hw_tend.sub tendsto_const_nhds).norm)
    have hlim_r : Tendsto (fun n : ℕ => l * (step n + d) / 2) atTop (𝓝 (l * d / 2)) := by
      simpa using ((tendsto_const_nhds.mul (hstep_zero.add tendsto_const_nhds)).div_const 2)
    exact le_of_tendsto_of_tendsto hlim_l hlim_r
      (Eventually.of_forall fun n => hsec_bound (step n) d (hstep_pos n) (hstep_le n) hd hdr)
  have hw_right : ∀ a : ℝ, 0 < a → a ≤ r → δ * ‖u_sec a - w‖ ≤ l * a / 2 := by
    intro a ha har
    have hbound_n : ∀ n : ℕ, δ * ‖u_sec a - w‖ ≤ l * (a + 2 * step n) / 2 := by
      intro n
      have h1 := hsec_bound a (step n) ha har (hstep_pos n) (hstep_le n)
      have h2 := hw_left (step n) (hstep_pos n) (hstep_le n)
      have htri : ‖u_sec a - w‖ ≤ ‖u_sec a - v_sec (step n)‖ + ‖w - v_sec (step n)‖ := by
        have : u_sec a - w = (u_sec a - v_sec (step n)) - (w - v_sec (step n)) := by abel
        conv_lhs => rw [this]
        exact norm_sub_le _ _
      have := mul_le_mul_of_nonneg_left htri hδ0.le
      linarith only [this, h1, h2]
    have hlim_r : Tendsto (fun n : ℕ => l * (a + 2 * step n) / 2) atTop (𝓝 (l * a / 2)) := by
      simpa using ((tendsto_const_nhds.mul
        (tendsto_const_nhds.add (tendsto_const_nhds.mul hstep_zero))).div_const 2)
    exact ge_of_tendsto' hlim_r hbound_n
  have htan_err : ∀ h : ℝ, |h| ≤ r → δ * ‖p (u₀ + h) - p u₀ - h • w‖ ≤ l * h ^ 2 / 2 := by
    intro h hh
    rcases lt_trichotomy h 0 with hneg | rfl | hpos
    · set d : ℝ := -h
      have hd : 0 < d := neg_pos.mpr hneg
      have hdr : d ≤ r := by rwa [abs_of_neg hneg] at hh
      have h1 := hw_left d hd hdr
      have heq : p (u₀ + h) - p u₀ - h • w = d • (w - v_sec d) := by
        dsimp only [v_sec, d]
        rw [smul_sub, smul_inv_smul₀ hd.ne', show u₀ + h = u₀ - (-h) by ring]
        module
      rw [heq, norm_smul, Real.norm_of_nonneg hd.le]
      have hsq : d ^ 2 = h ^ 2 := by dsimp only [d]; ring
      have := mul_le_mul_of_nonneg_left h1 hd.le
      nlinarith only [this, hsq]
    · simp
    · have har : h ≤ r := by rwa [abs_of_pos hpos] at hh
      have h1 := hw_right h hpos har
      have heq : p (u₀ + h) - p u₀ - h • w = h • (u_sec h - w) := by
        dsimp only [u_sec]
        rw [smul_sub, smul_inv_smul₀ hpos.ne']
      rw [heq, norm_smul, Real.norm_of_nonneg hpos.le]
      have := mul_le_mul_of_nonneg_left h1 hpos.le
      nlinarith only [this]
  have hw_small : ‖w‖ ≤ η_w := by
    have ht_aw : ‖p (u₀ + a_w) - p u₀ - a_w • w‖ ≤ (l / δ) * a_w ^ 2 / 2 := by
      have h1 := htan_err a_w (by rw [abs_of_pos ha_w_pos]; exact ha_w_le_r)
      rw [show (l / δ) * a_w ^ 2 / 2 = (l * a_w ^ 2 / 2) / δ by ring]
      exact (le_div_iff₀ hδ0).mpr (by linarith only [h1])
    have hp1 : ‖p u₀‖ ≤ e := hp_small u₀ (h2r_sub (abs_le.mp (by linarith only [hu₀_lt_r, hr_pos])))
    have hp2 : ‖p (u₀ + a_w)‖ ≤ e := hp_small (u₀ + a_w) (h2r_sub (abs_le.mp (by
      have := abs_add_le u₀ a_w; rw [abs_of_pos ha_w_pos] at this; linarith only [this, hu₀_lt_r, ha_w_le_r])))
    have hsl := slope_small (p u₀) (p (u₀ + a_w)) w a_w (l / δ) e ha_w_pos hp1 hp2 ht_aw
    have h1 : 2 * e ≤ (η_w / 2) * a_w := by linarith only [he_w]
    have h2 : (l / δ) * a_w ^ 2 / 2 ≤ (η_w / 2) * a_w := by
      have hmul : (l / δ) * a_w ≤ η_w := by
        have := mul_le_mul_of_nonneg_left haw_w (div_nonneg hl0.le hδ0.le)
        have hcancel : (l / δ) * (η_w * δ / l) = η_w := by field_simp [hδ0.ne', hl0.ne']
        linarith only [this, hcancel]
      nlinarith only [hmul, ha_w_pos]
    nlinarith only [hsl, h1, h2, ha_w_pos]
  exact ⟨w, hw_small, htan_err⟩

/-- **the core construction (local quadratic bound + attainment on the perturbed line):**
Given `j, hj` embedding `X` into `c₀(Γ)`, normal-form rows `f, g : X →L[ℝ] ℝ` (`‖f‖ = 1`,
`‖g‖ ≤ 1`, `∀ t, ‖f + t • g‖ ≤ √(1 + t²)`), curvatures `1 < A < B`, and accuracy `τ > 0`,
there exist `U Q : X →L[ℝ] ℝ`, `D₀ m₀ : ℝ`, and `y : X` such that:
- `‖U - f‖ < τ`, `‖Q - g‖ < τ`, `D₀ = ‖U‖`, `|D₀ - 1| < τ`, `|m₀| < τ`,
- `‖y‖ ≤ 1`, `U y = D₀`, `Q y = m₀`,
- `∀ h : ℝ, |h| ≤ 1 / 2 → ‖U + h • Q‖ ≤ D₀ + m₀ * h + B * h ^ 2 / 2`. -/
theorem exists_local_quadratic_attaining {Γ X : Type*} [DecidableEq Γ]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (j : X →ₗᵢ[ℝ] lp (fun _ : Γ => ℝ) ⊤)
    (hj : ∀ x : X, Tendsto (fun γ : Γ => j x γ) cofinite (𝓝 (0 : ℝ)))
    (f g : X →L[ℝ] ℝ) (hf1 : ‖f‖ = 1)
    (hlines : ∀ t : ℝ, ‖f + t • g‖ ≤ Real.sqrt (1 + t ^ 2))
    {A B τ : ℝ} (hA : 1 < A) (hAB : A < B) (hτ : 0 < τ) :
    ∃ (U Q : X →L[ℝ] ℝ) (D₀ m₀ : ℝ) (y : X),
      ‖U - f‖ < τ ∧
      ‖Q - g‖ < τ ∧
      D₀ = ‖U‖ ∧
      |D₀ - 1| < τ ∧
      |m₀| < τ ∧
      ‖y‖ ≤ 1 ∧ U y = D₀ ∧ Q y = m₀ ∧
      (∀ h : ℝ, |h| ≤ 1 / 2 → ‖U + h • Q‖ ≤ D₀ + m₀ * h + B * h ^ 2 / 2) := by
  have hA0 : 0 < A := by linarith
  have hB0 : 0 < B := by linarith
  -- Step 1: Obtain perturbed center `(R, m)` with outer cap `A` on `|h| ≤ 1/2` and inner cap `A/4`
  let τ₁ : ℝ := min (τ / 2) (1 / 4)
  have hτ₁ : 0 < τ₁ := lt_min (by positivity) (by norm_num)
  obtain ⟨R, m, hRf, hRnorm, hm_lt, hR_outer, hR_inner⟩ :=
    exists_two_scale_line j hj f g hf1 hlines hA hτ₁
  -- Endpoint norms of `L(u) = R + u • g` are `< 2`
  have hC_lt2 : max ‖R - g‖ ‖R + g‖ < 2 := by
    have hsqrt2 : Real.sqrt 2 < 3 / 2 := by
      have hsq : (2 : ℝ) < (3 / 2 : ℝ) ^ 2 := by norm_num
      exact (Real.sqrt_lt' (by norm_num)).mpr hsq
    have hRf_quarter : ‖R - f‖ < 1 / 4 := hRf.trans_le (min_le_right _ _)
    have hneg : ‖R - g‖ < 2 := by
      have hfg : ‖f - g‖ ≤ Real.sqrt 2 := by
        have h := hlines (-1)
        have heq : f + (-1 : ℝ) • g = f - g := by module
        rw [heq] at h
        norm_num at h
        exact h
      have htri : ‖R - g‖ ≤ ‖R - f‖ + ‖f - g‖ := by
        have : R - g = (R - f) + (f - g) := by abel
        conv_lhs => rw [this]
        exact norm_add_le _ _
      linarith
    have hpos : ‖R + g‖ < 2 := by
      have hfg : ‖f + g‖ ≤ Real.sqrt 2 := by
        have h := hlines 1
        rw [one_smul] at h
        norm_num at h
        exact h
      have htri : ‖R + g‖ ≤ ‖R - f‖ + ‖f + g‖ := by
        have : R + g = (R - f) + (f + g) := by abel
        conv_lhs => rw [this]
        exact norm_add_le _ _
      linarith
    exact max_lt hneg hpos
  -- Step 2: Fix `r ∈ (0, 1/8)` so the `A/4` inner cap holds throughout `[-2r, 2r]`
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hR_inner
  obtain ⟨r₀, hr₀, hr₀_cap⟩ := hR_inner
  let r : ℝ := min (r₀ / 4) (1 / 16)
  have hr_pos : 0 < r := lt_min (by positivity) (by norm_num)
  have hr_lt8 : r < 1 / 8 := (min_le_right _ _).trans_lt (by norm_num)
  have hinner_2r : ∀ u : ℝ, |u| ≤ 2 * r → ‖R + u • g‖ ≤ ‖R‖ + m * u + (A / 4) * u ^ 2 / 2 := by
    intro u hu
    by_cases hu0 : u = 0
    · simp [hu0]
    · apply hr₀_cap
      · rw [Real.dist_eq, sub_zero]
        have : 2 * r ≤ r₀ / 2 := by
          have := min_le_left (r₀ / 4) (1 / 16 : ℝ)
          linarith
        linarith
      · exact hu0
  -- Step 3: Parameters `δ = 2/3`, `l = A/3`, and explicit smallness target `η_out` for `E_out`
  let δ : ℝ := 2 / 3
  let l : ℝ := A / 3
  have hδ0 : 0 < δ := by dsimp only [δ]; norm_num
  have hδ1 : δ < 1 := by dsimp only [δ]; norm_num
  have hl0 : 0 < l := by dsimp only [l]; positivity
  obtain ⟨hl_gt, hbudget⟩ := local_budget A hA0
  let η_out : ℝ := min (τ / 2) ((B - A) * r ^ 2 / 2)
  have hη_out : 0 < η_out := lt_min (by positivity) (by positivity)
  -- Choose step `a_w ∈ (0, r]` first to control the slope `‖w‖`, then `e > 0` small enough
  let η_w : ℝ := η_out / 2
  have hη_w : 0 < η_w := by positivity
  let a_w : ℝ := min r (η_w * δ / l)
  have ha_w_pos : 0 < a_w := lt_min hr_pos (by positivity)
  have ha_w_le_r : a_w ≤ r := min_le_left _ _
  -- Control `|u₀| ≤ u_max` where `u_max < r` and `(2 * ‖g‖ + l / 2 + 1) * u_max + 2 * e < η_out / 2`
  let K_u : ℝ := 2 * ‖g‖ + l / 2 + 1
  have hK_u : 0 < K_u := by positivity
  let u_max : ℝ := min (r / 2) (η_out / (8 * K_u))
  have hu_max_pos : 0 < u_max := lt_min (by positivity) (by positivity)
  let e : ℝ := min (min ((l - A / 4) * u_max ^ 2 / 4) (η_w * a_w / 4)) (η_out / 16)
  have he_pos : 0 < e :=
    lt_min (lt_min (div_pos (mul_pos (by dsimp only [l]; linarith) (sq_pos_of_pos hu_max_pos)) (by norm_num))
      (by positivity)) (by positivity)
  -- Step 4: Invoke `AngularMesh.exists_angular_price_curve` for `(R, g, δ, e)`
  obtain ⟨_V, _hV_fd, p, hp_cont, hp_small, hp_attains, hp_conv⟩ :=
    exists_angular_price_curve j hj R g hC_lt2 hδ0 hδ1 he_pos
  let L : ℝ → X →L[ℝ] ℝ := fun u => R + u • g
  let F : ℝ → ℝ := fun u => ‖L u + p u‖
  -- Step 5: Maximize `Φ(u) = F(u) - m * u - l * u^2 / 2` on `[-2r, 2r] ⊂ (-1, 1)`
  have h2r_sub : Set.Icc (-(2 * r)) (2 * r) ⊆ Set.Ioo (-1 : ℝ) 1 := by
    intro u hu
    constructor <;> linarith [hu.1, hu.2]
  have hF_cont : ContinuousOn F (Set.Icc (-(2 * r)) (2 * r)) := by
    have hp_c : ContinuousOn p (Set.Icc (-(2 * r)) (2 * r)) := hp_cont.mono h2r_sub
    have hL_c : Continuous (fun u : ℝ => L u) :=
      continuous_const.add (continuous_id.smul continuous_const)
    exact (hL_c.continuousOn.add hp_c).norm
  let Φ : ℝ → ℝ := fun u => F u - m * u - l * u ^ 2 / 2
  have hΦ_cont : ContinuousOn Φ (Set.Icc (-(2 * r)) (2 * r)) :=
    (hF_cont.sub (continuous_const.mul continuous_id).continuousOn).sub
      ((continuous_const.mul (continuous_id.pow 2)).div_const 2).continuousOn
  have hne_2r : (Set.Icc (-(2 * r)) (2 * r)).Nonempty := ⟨0, by linarith, by linarith⟩
  obtain ⟨u₀, hu₀_mem, hu₀_max⟩ := isCompact_Icc.exists_isMaxOn hne_2r hΦ_cont
  -- Bound `|u₀| ≤ u_max < r` by comparing with `0`
  have hu₀_le_umax : |u₀| ≤ u_max := by
    have h0_mem : (0 : ℝ) ∈ Set.Icc (-(2 * r)) (2 * r) := ⟨by linarith, by linarith⟩
    have hcmp : Φ 0 ≤ Φ u₀ := hu₀_max h0_mem
    have hF0_ge : ‖R‖ - e ≤ F 0 := by
      have hp0 : ‖p 0‖ ≤ e := (hp_small 0 (h2r_sub h0_mem)).2
      have htri : ‖R‖ ≤ ‖R + p 0‖ + ‖p 0‖ := by
        have : R = (R + p 0) - p 0 := by abel
        conv_lhs => rw [this]
        exact norm_sub_le _ _
      change ‖R‖ - e ≤ ‖R + (0 : ℝ) • g + p 0‖
      rw [zero_smul, add_zero]
      linarith
    have hFu₀_le : F u₀ ≤ ‖R‖ + m * u₀ + (A / 4) * u₀ ^ 2 / 2 + e := by
      have hpu₀ : ‖p u₀‖ ≤ e := (hp_small u₀ (h2r_sub hu₀_mem)).2
      have htri : F u₀ ≤ ‖R + u₀ • g‖ + ‖p u₀‖ := norm_add_le _ _
      have hcap := hinner_2r u₀ (abs_le.mpr hu₀_mem)
      linarith
    have hΦ0 : Φ 0 = F 0 := by simp [Φ]
    have hquad : (l - A / 4) * u₀ ^ 2 ≤ 4 * e := by
      dsimp only [Φ] at hcmp hΦ0
      linarith
    have he_le : e ≤ (l - A / 4) * u_max ^ 2 / 4 :=
      (min_le_left _ _).trans (min_le_left _ _)
    have hsq_le : u₀ ^ 2 ≤ u_max ^ 2 := by
      have hpos_d : 0 < l - A / 4 := by dsimp only [l]; linarith
      nlinarith only [hquad, he_le, hpos_d]
    rw [← sq_abs u₀] at hsq_le
    nlinarith only [hsq_le, sq_nonneg (|u₀| - u_max), abs_nonneg u₀, hu_max_pos]
  have hu₀_lt_r : |u₀| < r := hu₀_le_umax.trans_lt ((min_le_left _ _).trans_lt (by linarith))
  -- Step 6: Local upper bound `F(u₀ + h) ≤ D₀ + m₀ * h + l * h^2 / 2` for `|h| ≤ r`
  let U : X →L[ℝ] ℝ := L u₀ + p u₀
  let D₀ : ℝ := ‖U‖
  let m₀ : ℝ := m + l * u₀
  have hF_u₀ : F u₀ = D₀ := rfl
  have hF_cap : ∀ h : ℝ, |h| ≤ r → F (u₀ + h) ≤ D₀ + m₀ * h + l * h ^ 2 / 2 := by
    intro h hh
    have hmem : u₀ + h ∈ Set.Icc (-(2 * r)) (2 * r) := by
      have h1 : |u₀ + h| ≤ |u₀| + |h| := abs_add_le u₀ h
      exact abs_le.mp (by linarith)
    have hcmp : Φ (u₀ + h) ≤ Φ u₀ := hu₀_max hmem
    dsimp only [Φ, m₀] at hcmp ⊢
    rw [hF_u₀] at hcmp
    linarith only [hcmp]
  -- Steps 7–8: Construct small tangent `w` via `exists_tangent_of_price_curve`
  obtain ⟨w, hw_small, htan_err⟩ :=
    exists_tangent_of_price_curve R g p hδ0 hl0 hr_pos h2r_sub hu₀_lt_r rfl
      (fun u hu => (hp_small u hu).2) hp_conv hF_cap ha_w_pos ha_w_le_r
      ((min_le_left _ _).trans (min_le_right _ _)) (min_le_right _ _)
  -- Step 9: Assemble `Q = g + w` and verify local + outer quadratic caps!
  let Q : X →L[ℝ] ℝ := g + w
  have hUR_le : ‖U - R‖ ≤ |u₀| * ‖g‖ + e := by
    have heq : U - R = u₀ • g + p u₀ := by dsimp only [U, L]; abel
    rw [heq]
    calc ‖u₀ • g + p u₀‖ ≤ ‖u₀ • g‖ + ‖p u₀‖ := norm_add_le _ _
      _ = |u₀| * ‖g‖ + ‖p u₀‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ |u₀| * ‖g‖ + e := by
            have := (hp_small u₀ (h2r_sub hu₀_mem)).2; linarith only [this]
  have hE_out_lt : ‖U - R‖ + (1 / 2 : ℝ) * ‖Q - g‖ + |D₀ - ‖R‖| + (1 / 2 : ℝ) * |m₀ - m| < η_out := by
    have hQg : ‖Q - g‖ = ‖w‖ := by
      have : Q - g = w := by dsimp only [Q]; abel
      rw [this]
    have hD0_diff : |D₀ - ‖R‖| ≤ ‖U - R‖ := abs_norm_sub_norm_le U R
    have hm0_diff : |m₀ - m| = l * |u₀| := by
      have : m₀ - m = l * u₀ := by dsimp only [m₀]; ring
      rw [this, abs_mul, abs_of_pos hl0]
    have he_16 : e ≤ η_out / 16 := min_le_right _ _
    have hu_bound : K_u * |u₀| ≤ η_out / 8 := by
      have h1 : |u₀| ≤ η_out / (8 * K_u) := hu₀_le_umax.trans (min_le_right _ _)
      have h2 := mul_le_mul_of_nonneg_left h1 hK_u.le
      have hcancel : K_u * (η_out / (8 * K_u)) = η_out / 8 := by field_simp [hK_u.ne']
      linarith
    have hKu_def : 2 * (|u₀| * ‖g‖) + (1 / 2 : ℝ) * (l * |u₀|) ≤ K_u * |u₀| := by
      dsimp only [K_u]; nlinarith [abs_nonneg u₀]
    dsimp only [η_w] at hw_small
    linarith
  have hcap_all : ∀ h : ℝ, |h| ≤ 1 / 2 → ‖U + h • Q‖ ≤ D₀ + m₀ * h + B * h ^ 2 / 2 := by
    intro h hh
    by_cases hhr : |h| ≤ r
    · let Eerr : X →L[ℝ] ℝ := p (u₀ + h) - p u₀ - h • w
      have hsum_eq : U + h • Q + Eerr = L (u₀ + h) + p (u₀ + h) := by
        dsimp only [U, Q, L, Eerr]
        module
      have hbound : ‖U + h • Q + Eerr‖ ≤ D₀ + m₀ * h + l * h ^ 2 / 2 := by
        rw [hsum_eq]; exact hF_cap h hhr
      have hcost : δ * ‖Eerr‖ ≤ l * h ^ 2 / 2 := htan_err h hhr
      have htan := tangent U Q Eerr D₀ m₀ h l δ hδ0 hcost hbound
      have hcoef : (1 + 1 / δ) * l ≤ B := by
        dsimp only [δ, l]; linarith only [hAB, hbudget]
      have hsq_nn : 0 ≤ h ^ 2 / 2 := div_nonneg (sq_nonneg h) (by norm_num : (0 : ℝ) ≤ 2)
      have hmul_c := mul_le_mul_of_nonneg_right hcoef hsq_nn
      linarith only [htan, hmul_c]
    · push Not at hhr
      have hout := hR_outer h hh
      have htri : ‖U + h • Q‖ ≤ ‖R + h • g‖ + ‖U - R‖ + |h| * ‖Q - g‖ := by
        have heq : U + h • Q = (R + h • g) + (U - R) + h • (Q - g) := by module
        rw [heq]
        calc ‖(R + h • g) + (U - R) + h • (Q - g)‖
            ≤ ‖(R + h • g) + (U - R)‖ + ‖h • (Q - g)‖ := norm_add_le _ _
          _ ≤ (‖R + h • g‖ + ‖U - R‖) + |h| * ‖Q - g‖ := by
              rw [norm_smul, Real.norm_eq_abs]
              have hna := norm_add_le (R + h • g) (U - R)
              linarith only [hna]
          _ = ‖R + h • g‖ + ‖U - R‖ + |h| * ‖Q - g‖ := by ring
      have h1 : |h| * ‖Q - g‖ ≤ (1 / 2 : ℝ) * ‖Q - g‖ :=
        mul_le_mul_of_nonneg_right hh (norm_nonneg _)
      have h2 : ‖R‖ - D₀ ≤ |D₀ - ‖R‖| := by
        rw [abs_sub_comm]; exact le_abs_self _
      have h3 : (m - m₀) * h ≤ (1 / 2 : ℝ) * |m₀ - m| := by
        calc (m - m₀) * h ≤ |(m - m₀) * h| := le_abs_self _
          _ = |m - m₀| * |h| := abs_mul _ _
          _ = |m₀ - m| * |h| := by rw [abs_sub_comm]
          _ ≤ |m₀ - m| * (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left hh (abs_nonneg _)
          _ = (1 / 2 : ℝ) * |m₀ - m| := mul_comm _ _
      have h4 : η_out ≤ (B - A) * r ^ 2 / 2 := min_le_right _ _
      have h5 : r ^ 2 ≤ h ^ 2 := by
        rw [← sq_abs h]
        exact pow_le_pow_left₀ hr_pos.le hhr.le 2
      have h6 : (B - A) * r ^ 2 / 2 ≤ (B - A) * h ^ 2 / 2 := by
        nlinarith only [hAB, h5]
      linarith only [htri, hout, h1, h2, h3, h4, h6, hE_out_lt]
  -- Step 10: Attainment `y ∈ B_X` with `U y = D₀` and `Q y = m₀` (`signed_gap` + `normer_slope`)
  obtain ⟨y, hy1, hUy⟩ := hp_attains u₀ (h2r_sub hu₀_mem)
  have hQy : Q y = m₀ := by
    refine normer_slope (Q y) m₀ (B / 2) fun a ha ha1 => ?_
    have ha_half : a / 2 ≤ 1 / 2 := by linarith only [ha1]
    have ha_pos : 0 < a / 2 := half_pos ha
    have hpos := hcap_all (a / 2) (by rw [abs_of_pos ha_pos]; exact ha_half)
    have hneg := hcap_all (-(a / 2)) (by rw [abs_neg, abs_of_pos ha_pos]; exact ha_half)
    have hneg' : ‖U + (-(a / 2)) • Q‖ ≤ D₀ - m₀ * (a / 2) + B * (a / 2) ^ 2 / 2 := by
      have hm_eq : m₀ * -(a / 2) = -(m₀ * (a / 2)) := by ring
      have hsq_eq : (-(a / 2)) ^ 2 = (a / 2) ^ 2 := by ring
      linarith only [hneg, hm_eq, hsq_eq]
    have hsg := signed_gap U Q D₀ m₀ B (a / 2) y hy1 hpos hneg'
    rw [hUy, sub_self, zero_add] at hsg
    nlinarith only [hsg, ha, hB0]
  -- Step 11: Final closeness bounds `< τ`
  have hUf : ‖U - f‖ < τ := by
    have htri : ‖U - f‖ ≤ ‖U - R‖ + ‖R - f‖ := by
      have : U - f = (U - R) + (R - f) := by abel
      conv_lhs => rw [this]
      exact norm_add_le _ _
    have h1 : ‖U - R‖ < η_out := by
      have : 0 ≤ (1 / 2 : ℝ) * ‖Q - g‖ + |D₀ - ‖R‖| + (1 / 2 : ℝ) * |m₀ - m| := by positivity
      linarith
    have h2 : η_out ≤ τ / 2 := min_le_left _ _
    have h3 : ‖R - f‖ < τ / 2 := hRf.trans_le (min_le_left _ _)
    linarith
  have hQg : ‖Q - g‖ < τ := by
    have h1 : ‖Q - g‖ = ‖w‖ := by
      have : Q - g = w := by dsimp only [Q]; abel
      rw [this]
    have h2 : η_out ≤ τ / 2 := min_le_left _ _
    dsimp only [η_w] at hw_small
    linarith
  have hD0_1 : |D₀ - 1| < τ := by
    rw [← hf1]
    exact (abs_norm_sub_norm_le U f).trans_lt hUf
  have hm0_lt : |m₀| < τ := by
    have htri : |m₀| ≤ |m₀ - m| + |m| := by
      have h := abs_add_le (m₀ - m) m
      rw [sub_add_cancel] at h
      exact h
    have h2 : |m₀ - m| ≤ τ / 2 := by
      have hu_bound : K_u * |u₀| ≤ η_out / 8 := by
        have h' : |u₀| ≤ η_out / (8 * K_u) := hu₀_le_umax.trans (min_le_right _ _)
        have h'' := mul_le_mul_of_nonneg_left h' hK_u.le
        have hcancel : K_u * (η_out / (8 * K_u)) = η_out / 8 := by field_simp [hK_u.ne']
        linarith only [h'', hcancel]
      have hm0_diff : |m₀ - m| = l * |u₀| := by
        have : m₀ - m = l * u₀ := by dsimp only [m₀]; ring
        rw [this, abs_mul, abs_of_pos hl0]
      have hle_Ku : (1 / 2 : ℝ) * (l * |u₀|) ≤ K_u * |u₀| := by
        dsimp only [K_u]; nlinarith only [abs_nonneg u₀, norm_nonneg g]
      have hη_le : η_out ≤ τ / 2 := min_le_left _ _
      linarith only [hu_bound, hm0_diff, hle_Ku, hη_le, hη_out]
    have h3 : |m| < τ / 2 := hm_lt.trans_le (min_le_left _ _)
    linarith only [htri, h2, h3]
  exact ⟨U, Q, D₀, m₀, y, hUf, hQg, rfl, hD0_1, hm0_lt, hy1, hUy, hQy, hcap_all⟩

/-! ### Part 2: Returning to the Euclidean disk (the core construction) -/

/-- **the core construction (approximating `pairOp f (b • g)` by a norm-attaining pair for `0 < b < 1`):**
Given normal-form rows `f, g` (`‖f‖ = 1`, `‖g‖ ≤ 1`, `∀ t, ‖f + t • g‖ ≤ √(1 + t²)`), `0 < b < 1`,
and `ε > 0`, there exist `U₁ U₂ : X →L[ℝ] ℝ` such that `AttainsNorm (pairOp U₁ U₂)` and
`‖pairOp U₁ U₂ - pairOp f (b • g)‖ < ε`. -/
theorem approx_pairOp_scaled {Γ X : Type*} [DecidableEq Γ]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (j : X →ₗᵢ[ℝ] lp (fun _ : Γ => ℝ) ⊤)
    (hj : ∀ x : X, Tendsto (fun γ : Γ => j x γ) cofinite (𝓝 (0 : ℝ)))
    (f g : X →L[ℝ] ℝ) (hf1 : ‖f‖ = 1) (hg1 : ‖g‖ ≤ 1)
    (hlines : ∀ t : ℝ, ‖f + t • g‖ ≤ Real.sqrt (1 + t ^ 2))
    {b ε : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (hε : 0 < ε) :
    ∃ U₁ U₂ : X →L[ℝ] ℝ,
      AttainsNorm (pairOp U₁ U₂) ∧ ‖pairOp U₁ U₂ - pairOp f (b • g)‖ < ε := by
  have hb2_lt1 : b ^ 2 < 1 := by nlinarith
  have hb2_pos : 0 < b ^ 2 := sq_pos_of_pos hb0
  have hbinv2 : 1 < (b ^ 2)⁻¹ := (one_lt_inv₀ hb2_pos).mpr hb2_lt1
  let B : ℝ := (1 + (b ^ 2)⁻¹) / 2
  let A : ℝ := (1 + B) / 2
  have hA1 : 1 < A := by dsimp only [A, B]; linarith
  have hAB : A < B := by dsimp only [A, B]; linarith
  have hBb2_lt1 : B * b ^ 2 < 1 := by
    have : B * b ^ 2 = (b ^ 2 + 1) / 2 := by dsimp only [B]; field_simp [hb2_pos.ne']
    linarith
  let c : ℝ := (B * b ^ 2 + 1) / 2
  have hc_gt : B * b ^ 2 < c := by dsimp only [c]; linarith
  have hc_lt1 : c < 1 := by dsimp only [c]; linarith
  have hc_pos : 0 < c := by
    have : 0 < B * b ^ 2 := mul_pos (by linarith) hb2_pos
    dsimp only [c]; linarith
  -- Fix `s > 0` with `s * b ≤ 1 / 4` and `c + c^2 * s^2 / 4 ≤ 1`
  let s : ℝ := min (1 / (4 * b)) (min 1 (2 * (1 - c) / c ^ 2))
  have hs_pos : 0 < s := lt_min (by positivity) (lt_min zero_lt_one (by positivity))
  have hsb_le : s * b ≤ 1 / 4 := by
    have h1 : s ≤ 1 / (4 * b) := min_le_left _ _
    have h2 := mul_le_mul_of_nonneg_right h1 hb0.le
    have hcancel : 1 / (4 * b) * b = 1 / 4 := by field_simp [hb0.ne']
    linarith
  have hdisk_s : c + c ^ 2 * s ^ 2 / 4 ≤ 1 := by
    have hs1 : s ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
    have hs2 : s ≤ 2 * (1 - c) / c ^ 2 := (min_le_right _ _).trans (min_le_right _ _)
    have hsq_le : s ^ 2 ≤ s := by nlinarith
    have hmul : c ^ 2 * s ≤ 2 * (1 - c) := by
      have h' := mul_le_mul_of_nonneg_left hs2 (sq_nonneg c)
      have hcancel : c ^ 2 * (2 * (1 - c) / c ^ 2) = 2 * (1 - c) := by field_simp [hc_pos.ne']
      linarith
    nlinarith
  -- Exterior gap `gap_ext = 1 - √((1 + b² s²) / (1 + s²)) > 0`
  let ρ : ℝ := Real.sqrt ((1 + b ^ 2 * s ^ 2) / (1 + s ^ 2))
  have hρ_lt1 : ρ < 1 := by
    dsimp only [ρ]
    rw [Real.sqrt_lt' zero_lt_one, one_pow, div_lt_one (by positivity)]
    nlinarith [sq_pos_of_pos hs_pos]
  have hρ_gt_b : b < ρ := by
    dsimp only [ρ]
    rw [Real.lt_sqrt hb0.le, lt_div_iff₀ (by positivity)]
    nlinarith
  let gap : ℝ := 1 - ρ
  have hgap_pos : 0 < gap := sub_pos.mpr hρ_lt1
  -- Choose `τ > 0` small enough for all inner and exterior requirements!
  let δ_err : ℝ := min ε gap
  have hδ_err : 0 < δ_err := lt_min hε hgap_pos
  let τ : ℝ := min (min (1 / 4) (δ_err / 16))
    ((c - B * b ^ 2) / (4 * (B * b ^ 2 + c + 1)))
  have hτ_pos : 0 < τ :=
    lt_min (lt_min (by norm_num) (by positivity)) (div_pos (by linarith) (by positivity))
  have hτ_quarter : τ ≤ 1 / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hτ_err : τ ≤ δ_err / 16 := (min_le_left _ _).trans (min_le_right _ _)
  have hτ_c : τ ≤ (c - B * b ^ 2) / (4 * (B * b ^ 2 + c + 1)) := min_le_right _ _
  -- Apply `exists_local_quadratic_attaining`
  obtain ⟨U, Q, D₀, m₀, y, hUf, hQg, hD0_eq, hD0_1, hm0_lt, hy1, hUy, hQy, hcap⟩ :=
    exists_local_quadratic_attaining j hj f g hf1 hlines hA1 hAB hτ_pos
  have hD0_ge : 3 / 4 < D₀ := by linarith [(abs_lt.mp hD0_1).1]
  have hD0_le : D₀ < 5 / 4 := by linarith [(abs_lt.mp hD0_1).2]
  have hD0_pos : 0 < D₀ := by linarith
  -- Define `U₁ = D₀⁻¹ • U` and `U₂ = b • (Q - (m₀ / D₀) • U)`
  let U₁ : X →L[ℝ] ℝ := D₀⁻¹ • U
  let U₂ : X →L[ℝ] ℝ := b • (Q - (m₀ / D₀) • U)
  have hU1_err : ‖U₁ - f‖ ≤ 3 * τ := by
    have heq : U₁ - f = (D₀⁻¹ - 1) • U + (U - f) := by
      dsimp only [U₁]; module
    rw [heq]
    have h1 : ‖(D₀⁻¹ - 1) • U‖ = |1 - D₀| := by
      rw [norm_smul, Real.norm_eq_abs, ← hD0_eq]
      have h2 : (D₀⁻¹ - 1) * D₀ = 1 - D₀ := by field_simp [hD0_pos.ne']
      calc |D₀⁻¹ - 1| * D₀ = |D₀⁻¹ - 1| * |D₀| := by rw [abs_of_pos hD0_pos]
        _ = |(D₀⁻¹ - 1) * D₀| := (abs_mul _ _).symm
        _ = |1 - D₀| := by rw [h2]
    have htri : ‖(D₀⁻¹ - 1) • U + (U - f)‖ ≤ ‖(D₀⁻¹ - 1) • U‖ + ‖U - f‖ := norm_add_le _ _
    rw [h1, abs_sub_comm] at htri
    linarith
  have hU2_err : ‖U₂ - b • g‖ ≤ 3 * τ := by
    have heq : U₂ - b • g = b • (Q - g) - (b * m₀ / D₀) • U := by
      dsimp only [U₂]; module
    rw [heq]
    have h1 : ‖b • (Q - g)‖ = b * ‖Q - g‖ := by rw [norm_smul, Real.norm_of_nonneg hb0.le]
    have h2 : ‖(b * m₀ / D₀) • U‖ = b * |m₀| := by
      rw [norm_smul, Real.norm_eq_abs, ← hD0_eq, abs_div, abs_mul, abs_of_pos hb0,
        abs_of_pos hD0_pos, div_mul_cancel₀ _ hD0_pos.ne']
    have htri := norm_sub_le (b • (Q - g)) ((b * m₀ / D₀) • U)
    rw [h1, h2] at htri
    nlinarith
  have hsum_err : ‖U₁ - f‖ + ‖U₂ - b • g‖ < δ_err := by linarith
  -- Verify `‖U₁ + v • U₂‖ ≤ √(1 + v²)` for ALL `v : ℝ`!
  have hlines_U : ∀ v : ℝ, ‖U₁ + v • U₂‖ ≤ Real.sqrt (1 + v ^ 2) := by
    intro v
    by_cases hvs : |v| ≤ s
    · -- Inner regime `|v| ≤ s`: use `AngularPrices.center` + `AngularPrices.disk`
      let d : ℝ := 1 - v * b * m₀
      have hvbm : |v * b * m₀| ≤ τ / 4 := by
        rw [abs_mul, abs_mul, abs_of_pos hb0]
        have hvb : |v| * b ≤ 1 / 4 := (mul_le_mul_of_nonneg_right hvs hb0.le).trans hsb_le
        calc |v| * b * |m₀| ≤ (1 / 4 : ℝ) * τ :=
              mul_le_mul hvb hm0_lt.le (abs_nonneg m₀) (by norm_num)
          _ = τ / 4 := by ring
      have hd_ge : 1 - τ / 4 ≤ d := by dsimp only [d]; linarith [(abs_le.mp hvbm).2]
      have hd_pos : 0 < d := by linarith
      let h : ℝ := v * b * D₀ / d
      have hdh : d * h = v * b * D₀ := mul_div_cancel₀ _ hd_pos.ne'
      have hh_half : |h| ≤ 1 / 2 := by
        dsimp only [h]
        rw [abs_div, abs_mul, abs_mul, abs_of_pos hb0, abs_of_pos hD0_pos, abs_of_pos hd_pos,
          div_le_iff₀ hd_pos]
        have hvb : |v| * b ≤ 1 / 4 := (mul_le_mul_of_nonneg_right hvs hb0.le).trans hsb_le
        have hd_ge34 : 3 / 4 ≤ d := by linarith only [hd_ge, hτ_quarter]
        nlinarith only [hvb, hD0_le, hd_ge34, hD0_pos, abs_nonneg v, hb0]
      have hhc : B * b ^ 2 * D₀ ≤ c * d := by
        have hBb2_nn : 0 ≤ B * b ^ 2 := by positivity
        have h1 : (B * b ^ 2 + c + 1) * τ ≤ (c - B * b ^ 2) / 4 := by
          have h' := mul_le_mul_of_nonneg_left hτ_c (by positivity : 0 ≤ B * b ^ 2 + c + 1)
          have hcancel : (B * b ^ 2 + c + 1) * ((c - B * b ^ 2) / (4 * (B * b ^ 2 + c + 1))) =
              (c - B * b ^ 2) / 4 := by field_simp [show B * b ^ 2 + c + 1 ≠ 0 by positivity]
          linarith only [h', hcancel]
        have hD0_up : D₀ ≤ 1 + τ := by linarith only [(abs_lt.mp hD0_1).2]
        nlinarith only [hBb2_nn, h1, hD0_up, hd_ge, hc_pos, hτ_pos]
      have hcen := center U Q D₀ m₀ B b v d h c hd_pos rfl hdh hD0_pos hhc (hcap h hh_half)
      have hdisk_v : (1 + c * v ^ 2 / 2) ^ 2 ≤ 1 + v ^ 2 := by
        refine disk c v ?_
        have hv2 : v ^ 2 ≤ s ^ 2 := by
          rw [← sq_abs v]; exact pow_le_pow_left₀ (abs_nonneg v) hvs 2
        nlinarith only [hv2, hdisk_s, sq_nonneg c]
      have hsqrt_v : 1 + c * v ^ 2 / 2 ≤ Real.sqrt (1 + v ^ 2) :=
        Real.le_sqrt_of_sq_le hdisk_v
      exact hcen.trans hsqrt_v
    · -- Exterior regime `|v| > s`: use `AngularPrices.exterior` + uniform row error `< gap`
      push Not at hvs
      have hsq_vs : s ^ 2 ≤ v ^ 2 := by
        rw [← sq_abs v]; exact pow_le_pow_left₀ hs_pos.le hvs.le 2
      have hext := exterior b s v hb2_lt1.le hsq_vs
      have hdiv_le : (1 + b ^ 2 * v ^ 2) / (1 + v ^ 2) ≤ (1 + b ^ 2 * s ^ 2) / (1 + s ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        exact hext
      have hsqrt_le : Real.sqrt (1 + b ^ 2 * v ^ 2) / Real.sqrt (1 + v ^ 2) ≤ ρ := by
        rw [← Real.sqrt_div (by positivity)]
        exact Real.sqrt_le_sqrt hdiv_le
      have hlim_v : ‖f + v • (b • g)‖ ≤ ρ * Real.sqrt (1 + v ^ 2) := by
        have h1 : ‖f + v • (b • g)‖ = ‖f + (v * b) • g‖ := by rw [smul_smul]
        rw [h1]
        have h2 : ‖f + (v * b) • g‖ ≤ Real.sqrt (1 + b ^ 2 * v ^ 2) := by
          have := hlines (v * b)
          simpa [mul_pow, mul_comm] using this
        have h3 := mul_le_mul_of_nonneg_right hsqrt_le (Real.sqrt_nonneg (1 + v ^ 2))
        have hpos_sq : 0 < Real.sqrt (1 + v ^ 2) := Real.sqrt_pos.mpr (by positivity)
        rw [div_mul_cancel₀ _ hpos_sq.ne'] at h3
        exact h2.trans h3
      have hdiff_v : ‖(U₁ + v • U₂) - (f + v • (b • g))‖ ≤
          (‖U₁ - f‖ + ‖U₂ - b • g‖) * Real.sqrt (1 + v ^ 2) := by
        have heq : (U₁ + v • U₂) - (f + v • (b • g)) = (U₁ - f) + v • (U₂ - b • g) := by module
        rw [heq]
        have h1 : (1 : ℝ) ≤ Real.sqrt (1 + v ^ 2) :=
          Real.le_sqrt_of_sq_le (by nlinarith only [sq_nonneg v])
        have h2 : |v| ≤ Real.sqrt (1 + v ^ 2) :=
          Real.le_sqrt_of_sq_le (by rw [sq_abs]; linarith)
        calc ‖(U₁ - f) + v • (U₂ - b • g)‖
            ≤ ‖U₁ - f‖ + ‖v • (U₂ - b • g)‖ := norm_add_le _ _
          _ = 1 * ‖U₁ - f‖ + |v| * ‖U₂ - b • g‖ := by rw [one_mul, norm_smul, Real.norm_eq_abs]
          _ ≤ Real.sqrt (1 + v ^ 2) * ‖U₁ - f‖ + Real.sqrt (1 + v ^ 2) * ‖U₂ - b • g‖ :=
              add_le_add (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
                (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
          _ = (‖U₁ - f‖ + ‖U₂ - b • g‖) * Real.sqrt (1 + v ^ 2) := by ring
      have htri : ‖U₁ + v • U₂‖ ≤ ‖f + v • (b • g)‖ + ‖(U₁ + v • U₂) - (f + v • (b • g))‖ := by
        have : U₁ + v • U₂ = (f + v • (b • g)) + ((U₁ + v • U₂) - (f + v • (b • g))) := by abel
        conv_lhs => rw [this]
        exact norm_add_le _ _
      have herr_le_gap : ‖U₁ - f‖ + ‖U₂ - b • g‖ ≤ gap := hsum_err.le.trans (min_le_right _ _)
      have hpos_sq : 0 ≤ Real.sqrt (1 + v ^ 2) := Real.sqrt_nonneg _
      have hcomb : ρ + (‖U₁ - f‖ + ‖U₂ - b • g‖) ≤ 1 := by
        dsimp only [gap] at herr_le_gap; linarith only [herr_le_gap]
      nlinarith only [htri, hlim_v, hdiff_v, hcomb, hpos_sq]
  have hU2_le1 : ‖U₂‖ ≤ 1 := by
    have htri : ‖U₂‖ ≤ ‖b • g‖ + ‖U₂ - b • g‖ := by
      have : U₂ = b • g + (U₂ - b • g) := by abel
      conv_lhs => rw [this]
      exact norm_add_le _ _
    have hbg : ‖b • g‖ ≤ b := by
      rw [norm_smul, Real.norm_of_nonneg hb0.le]; nlinarith only [hb0, hg1]
    have herr_gap : ‖U₂ - b • g‖ ≤ gap := by
      have h1 : ‖U₁ - f‖ + ‖U₂ - b • g‖ ≤ gap := hsum_err.le.trans (min_le_right _ _)
      linarith only [h1, norm_nonneg (U₁ - f)]
    dsimp only [gap] at herr_gap
    linarith only [htri, hbg, herr_gap, hρ_gt_b]
  -- Apply `pairOp_norm_le_one` and `pairOp_attainsNorm_of_unit`!
  have hop_le1 : ‖pairOp U₁ U₂‖ ≤ 1 := pairOp_norm_le_one U₁ U₂ hlines_U hU2_le1
  have hU1_y : U₁ y = 1 := by
    simp only [U₁, smul_apply, smul_eq_mul, hUy]
    exact inv_mul_cancel₀ hD0_pos.ne'
  have hU2_y : U₂ y = 0 := by
    simp only [U₂, smul_apply, sub_apply, smul_eq_mul, hQy, hUy]
    rw [div_mul_cancel₀ _ hD0_pos.ne', sub_self, mul_zero]
  have hatt : AttainsNorm (pairOp U₁ U₂) :=
    pairOp_attainsNorm_of_unit U₁ U₂ hop_le1 hy1 hU1_y hU2_y
  have hclose : ‖pairOp U₁ U₂ - pairOp f (b • g)‖ < ε := by
    rw [pairOp_sub]
    calc ‖pairOp (U₁ - f) (U₂ - b • g)‖ ≤ ‖U₁ - f‖ + ‖U₂ - b • g‖ := pairOp_norm_le_add _ _
      _ < δ_err := hsum_err
      _ ≤ ε := min_le_left _ _
  exact ⟨U₁, U₂, hatt, hclose⟩

/-! ### Part 3: Full Plane Density Theorems (the core construction) -/

/-- **Main Theorem (universal `ℓ_∞`-embedding form):**
For every index set `Γ` and every real normed space `X` linearly isometric via `j` to a subspace
of `c₀(Γ, ℝ)` (i.e., `j x` vanishes along `cofinite` for all `x : X`), every bounded linear
operator `T : X →L[ℝ] EuclideanSpace ℝ (Fin 2)` lies in the operator-norm closure of
`{S | AttainsNorm S}`. -/
theorem klmw313_plane_lp {Γ X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (j : X →ₗᵢ[ℝ] lp (fun _ : Γ => ℝ) ⊤)
    (hj : ∀ x : X, Tendsto (fun γ : Γ => j x γ) cofinite (𝓝 (0 : ℝ)))
    (T : X →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
    T ∈ closure {S : X →L[ℝ] EuclideanSpace ℝ (Fin 2) | AttainsNorm S} := by
  classical
  by_cases hT0 : T = 0
  · subst hT0
    refine subset_closure ⟨0, by simp, by simp⟩
  have hTn : 0 < ‖T‖ := norm_pos_iff.mpr hT0
  rw [Metric.mem_closure_iff]
  intro ε hε
  -- Normalize `T₁ = ‖T‖⁻¹ • T` and put it in orthogonal normal form `rot2D θ ∘L pairOp f g`
  let T₁ : X →L[ℝ] EuclideanSpace ℝ (Fin 2) := ‖T‖⁻¹ • T
  have hT₁_norm : ‖T₁‖ = 1 := by
    dsimp only [T₁]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hTn.le), inv_mul_cancel₀ hTn.ne']
  obtain ⟨θ, f, g, hf1, hg1, hlines, hT₁_eq⟩ := exists_normal_form T₁ hT₁_norm
  -- Choose `0 < b < 1` with `1 - b < ε / (2 * ‖T‖)`
  let δb : ℝ := min (1 / 2) (ε / (4 * ‖T‖))
  have hδb_pos : 0 < δb := lt_min (by norm_num) (by positivity)
  let b : ℝ := 1 - δb
  have hb0 : 0 < b := by dsimp only [b]; linarith [min_le_left (1 / 2 : ℝ) (ε / (4 * ‖T‖))]
  have hb1 : b < 1 := by dsimp only [b]; linarith
  -- Approximate `pairOp f (b • g)` by an attaining pair `pairOp U₁ U₂` within `ε / (2 * ‖T‖)`
  obtain ⟨U₁, U₂, hatt_U, hclose_U⟩ :=
    approx_pairOp_scaled j hj f g hf1 hg1 hlines hb0 hb1 (ε := ε / (2 * ‖T‖)) (by positivity)
  -- Undo rotation and scaling: `S := ‖T‖ • ((rot2D θ) ∘L pairOp U₁ U₂)`
  let Rrot : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (rot2D θ).toLinearIsometry.toContinuousLinearMap
  let S : X →L[ℝ] EuclideanSpace ℝ (Fin 2) := ‖T‖ • (Rrot.comp (pairOp U₁ U₂))
  have hRrot_norm : ∀ A : X →L[ℝ] EuclideanSpace ℝ (Fin 2), ‖Rrot.comp A‖ = ‖A‖ := by
    intro A
    apply le_antisymm
    · exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun x => by
        simpa [Rrot, (rot2D θ).norm_map] using A.le_opNorm x
    · exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => by
        have h := (Rrot.comp A).le_opNorm x
        simpa [Rrot, (rot2D θ).norm_map] using h
  have hS_att : AttainsNorm S := by
    obtain ⟨y, hy1, hy_eq⟩ := hatt_U
    refine ⟨y, hy1, ?_⟩
    dsimp only [S]
    rw [smul_apply, norm_smul, norm_smul, Real.norm_of_nonneg hTn.le,
      ContinuousLinearMap.comp_apply, hRrot_norm]
    change ‖T‖ * ‖rot2D θ (pairOp U₁ U₂ y)‖ = ‖T‖ * ‖pairOp U₁ U₂‖
    rw [(rot2D θ).norm_map, hy_eq]
  refine ⟨S, hS_att, ?_⟩
  rw [dist_eq_norm]
  have hT_decomp : T = ‖T‖ • (Rrot.comp (pairOp f g)) := by
    have h1 : T = ‖T‖ • T₁ := by
      dsimp only [T₁]; rw [smul_inv_smul₀ hTn.ne']
    conv_lhs => rw [h1, hT₁_eq]
  have hdiff_eq : T - S = ‖T‖ • (Rrot.comp (pairOp f g - pairOp U₁ U₂)) := by
    conv_lhs => rw [hT_decomp]
    dsimp only [S]
    ext x i; simp [sub_apply, smul_apply, ContinuousLinearMap.comp_apply]; ring
  rw [hdiff_eq, norm_smul, Real.norm_of_nonneg hTn.le, hRrot_norm]
  have htri : ‖pairOp f g - pairOp U₁ U₂‖ ≤
      ‖pairOp f g - pairOp f (b • g)‖ + ‖pairOp U₁ U₂ - pairOp f (b • g)‖ := by
    have : pairOp f g - pairOp U₁ U₂ =
        (pairOp f g - pairOp f (b • g)) - (pairOp U₁ U₂ - pairOp f (b • g)) := by abel
    conv_lhs => rw [this]
    exact norm_sub_le _ _
  have hfb : ‖pairOp f g - pairOp f (b • g)‖ ≤ δb := by
    rw [pairOp_sub, sub_self]
    have h1 : g - b • g = δb • g := by dsimp only [b]; module
    rw [h1]
    calc ‖pairOp 0 (δb • g)‖ ≤ ‖(0 : X →L[ℝ] ℝ)‖ + ‖δb • g‖ := pairOp_norm_le_add _ _
      _ = δb * ‖g‖ := by
            rw [ContinuousLinearMap.opNorm_zero, zero_add, norm_smul, Real.norm_of_nonneg hδb_pos.le]
      _ ≤ δb * 1 := mul_le_mul_of_nonneg_left hg1 hδb_pos.le
      _ = δb := mul_one _
  have hδb_lt : δb < ε / (2 * ‖T‖) := (min_le_right _ _).trans_lt (by
    have hpos4 : 0 < ε / (4 * ‖T‖) := by positivity
    have htwice : ε / (2 * ‖T‖) = 2 * (ε / (4 * ‖T‖)) := by ring
    linarith)
  have hsum_lt : ‖pairOp f g - pairOp U₁ U₂‖ < ε / ‖T‖ := by
    have : ε / (2 * ‖T‖) + ε / (2 * ‖T‖) = ε / ‖T‖ := by ring
    linarith
  have hmul := mul_lt_mul_of_pos_left hsum_lt hTn
  rwa [mul_div_cancel₀ _ hTn.ne'] at hmul

/-- **Single-level closed subspace form (diamond-free):**
For every index set `Γ` and every subspace `X : Submodule ℝ (lp (fun _ : Γ => ℝ) ⊤)` contained
in `c₀(Γ, ℝ)` (in particular every closed linear subspace of `c₀(Γ, ℝ)`), `NA(X, ℓ₂²)` is dense
in `L(X, ℓ₂²)`. -/
theorem klmw313_plane_submodule_lp {Γ : Type*} (X : Submodule ℝ (lp (fun _ : Γ => ℝ) ⊤))
    (hX : ∀ x : X, Tendsto (fun γ : Γ => x.1 γ) cofinite (𝓝 (0 : ℝ)))
    (T : X →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
    T ∈ closure {S : X →L[ℝ] EuclideanSpace ℝ (Fin 2) | AttainsNorm S} :=
  klmw313_plane_lp ⟨X.subtype, fun _ => rfl⟩ hX T

/-- **the core construction headline target (`ZeroAtInftyContinuousMap Γ ℝ` isometric form):**
For every discrete topological space `Γ` and every real Banach space `E` linearly isometric to a
subspace of `C₀(Γ, ℝ)`, `NA(E, ℓ₂²)` is operator-norm dense in `L(E, ℓ₂²)`. -/
def KLMW313PlaneZeroAtInfty : Prop :=
  ∀ (Γ E : Type) [TopologicalSpace Γ] [DiscreteTopology Γ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (_j : E →ₗᵢ[ℝ] ZeroAtInftyContinuousMap Γ ℝ)
    (T : E →L[ℝ] EuclideanSpace ℝ (Fin 2)),
    T ∈ closure {S : E →L[ℝ] EuclideanSpace ℝ (Fin 2) | AttainsNorm S}

/-- Proof of `KLMW313PlaneZeroAtInfty` directly via `klmw313_plane_lp`. -/
theorem klmw313_plane_zeroAtInfty : KLMW313PlaneZeroAtInfty := by
  intro Γ E _ _ _ _ _ j T
  let j_lp : E →ₗᵢ[ℝ] lp (fun _ : Γ => ℝ) ⊤ :=
    { toFun := fun x =>
        ⟨fun γ => j x γ, memℓp_infty ⟨‖j x‖, by
          rintro _ ⟨γ, rfl⟩
          exact BoundedContinuousFunction.norm_coe_le_norm (j x).toBCF γ⟩⟩
      map_add' := fun x y => by ext γ; change j (x + y) γ = j x γ + j y γ; rw [map_add]; rfl
      map_smul' := fun r x => by ext γ; change j (r • x) γ = r * j x γ; rw [map_smul]; rfl
      norm_map' := fun x => by
        rw [← j.norm_map x]
        apply le_antisymm
        · exact lp.norm_le_of_forall_le (norm_nonneg (j x)) fun γ =>
            BoundedContinuousFunction.norm_coe_le_norm (j x).toBCF γ
        · change ‖(j x).toBCF‖ ≤ _
          refine (BoundedContinuousFunction.norm_le (norm_nonneg _)).2 fun γ => ?_
          exact lp.norm_apply_le_norm ENNReal.top_ne_zero
            (⟨fun γ => j x γ, memℓp_infty ⟨‖j x‖, by
              rintro _ ⟨γ, rfl⟩
              exact BoundedContinuousFunction.norm_coe_le_norm (j x).toBCF γ⟩⟩ :
              lp (fun _ : Γ => ℝ) ⊤) γ }
  have hj_lp : ∀ x : E, Tendsto (fun γ : Γ => j_lp x γ) cofinite (𝓝 (0 : ℝ)) := by
    intro x
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hpre : (j x) ⁻¹' Metric.ball (0 : ℝ) ε ∈ cocompact Γ :=
      (j x).zero_at_infty' (Metric.ball_mem_nhds 0 hε)
    rw [Filter.mem_cocompact] at hpre
    obtain ⟨K, hKcpt, hKsub⟩ := hpre
    refine Filter.eventually_cofinite.2 (hKcpt.finite_of_discrete.subset fun γ hγ => ?_)
    by_contra hnot
    have hmem := hKsub hnot
    rw [Set.mem_preimage, Metric.mem_ball] at hmem
    exact hγ hmem
  exact klmw313_plane_lp j_lp hj_lp T

/-- **the core construction headline target (`C0Space` isometric form):**
For every index set `Γ` and every real Banach space `E` linearly isometric to a subspace of
`C0Space Γ`, `NA(E, ℓ₂²)` is operator-norm dense in `L(E, ℓ₂²)`. -/
def KLMW313PlaneC0 : Prop :=
  ∀ (Γ E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (_j : E →ₗᵢ[ℝ] C0Space Γ)
    (T : E →L[ℝ] EuclideanSpace ℝ (Fin 2)),
    T ∈ closure {S : E →L[ℝ] EuclideanSpace ℝ (Fin 2) | AttainsNorm S}

/-- Proof of `KLMW313PlaneC0` directly via `klmw313_plane_lp`. -/
theorem klmw313_plane_c0 : KLMW313PlaneC0 :=
  fun Γ _ _ _ _ j T =>
    klmw313_plane_lp
      ((⟨(c0Submodule Γ).subtype, fun _ => rfl⟩ :
        C0Space Γ →ₗᵢ[ℝ] lp (fun _ : Γ => ℝ) ⊤).comp j)
      (fun x => (j x).2) T

end FiniteRankC0Subspaces.KLMW313Plane
