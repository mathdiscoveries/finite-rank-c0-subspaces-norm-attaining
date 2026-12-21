/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FiniteRankC0Subspaces.Defs
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Order.Zorn
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Bishop–Phelps Theorem (pure-kernel Lean 4)

For every real Banach space `X`, every continuous linear functional `f : X →L[ℝ] ℝ` with `‖f‖ = 1`,
and every `ε > 0`, there exist `h : X →L[ℝ] ℝ` and `z : X` such that `‖h‖ = 1`, `‖z‖ ≤ 1`,
`h z = 1` (hence `AttainsNorm h`), and `‖h - f‖ < ε`.

Proved via Zorn's lemma on the Bishop–Phelps cone partial order `x ≤ y ↔ ‖y - x‖ ≤ k (f y - f x)`
on `closedBall 0 1` and geometric Hahn–Banach separation (`geometric_hahn_banach_open`).

-/

@[expose] public noncomputable section

open Filter Metric Set Topology

namespace FiniteRankC0Subspaces.BishopPhelps

section Helpers

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Wrapper type carrying the Bishop–Phelps cone order `x ≤ y ↔ ‖y - x‖ ≤ k * (f y - f x)`. -/
private structure BPPoint (f : X →L[ℝ] ℝ) (k : ℝ) where
  val : X

private def bpLE {f : X →L[ℝ] ℝ} {k : ℝ} (x y : BPPoint f k) : Prop :=
  ‖y.val - x.val‖ ≤ k * (f y.val - f x.val)

private theorem bpLE_refl {f : X →L[ℝ] ℝ} {k : ℝ} (x : BPPoint f k) : bpLE x x := by
  simp [bpLE]

private theorem bpLE_trans {f : X →L[ℝ] ℝ} {k : ℝ} {x y z : BPPoint f k}
    (hxy : bpLE x y) (hyz : bpLE y z) : bpLE x z := by
  unfold bpLE at *
  calc ‖z.val - x.val‖ = ‖(z.val - y.val) + (y.val - x.val)‖ := by abel_nf
    _ ≤ ‖z.val - y.val‖ + ‖y.val - x.val‖ := norm_add_le _ _
    _ ≤ k * (f z.val - f y.val) + k * (f y.val - f x.val) := add_le_add hyz hxy
    _ = k * (f z.val - f x.val) := by ring

private theorem bpLE_antisymm {f : X →L[ℝ] ℝ} {k : ℝ} {x y : BPPoint f k}
    (hxy : bpLE x y) (hyx : bpLE y x) : x = y := by
  unfold bpLE at hxy hyx
  have h0 : ‖y.val - x.val‖ + ‖x.val - y.val‖ ≤ 0 := by
    have : k * (f y.val - f x.val) + k * (f x.val - f y.val) = 0 := by ring
    linarith
  have h1 : ‖y.val - x.val‖ = 0 := by
    linarith [norm_nonneg (y.val - x.val), norm_nonneg (x.val - y.val)]
  have h2 : y.val = x.val := sub_eq_zero.mp (norm_eq_zero.mp h1)
  cases x; cases y; simp_all

@[instance_reducible]
private def bpPartialOrder (f : X →L[ℝ] ℝ) (k : ℝ) : PartialOrder (BPPoint f k) where
  le := bpLE
  le_refl := bpLE_refl
  le_trans := fun _ _ _ => bpLE_trans
  le_antisymm := fun _ _ => bpLE_antisymm

end Helpers

section Proof

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- **Bishop–Phelps Theorem (unit-sphere form):** in any real Banach space `X`, for any
`f : X →L[ℝ] ℝ` with `‖f‖ = 1` and any `ε > 0`, there exist `h : X →L[ℝ] ℝ` and `z : X`
with `‖h‖ = 1`, `‖z‖ ≤ 1`, `h z = 1`, and `‖h - f‖ < ε`. -/
theorem exists_unit_attainsNorm_near (f : X →L[ℝ] ℝ) (hf : ‖f‖ = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ (h : X →L[ℝ] ℝ) (z : X), ‖h‖ = 1 ∧ ‖z‖ ≤ 1 ∧ h z = 1 ∧ ‖h - f‖ < ε := by
  classical
  let k : ℝ := 12 / ε + 4
  have hk_gt3 : 3 < k := by
    have : 0 < 12 / ε := div_pos (by norm_num) hε
    linarith
  have hk_pos : 0 < k := by linarith
  let _ : PartialOrder (BPPoint f k) := bpPartialOrder f k
  let S : Set (BPPoint f k) := {p | ‖p.val‖ ≤ 1}
  have h0S : (⟨0⟩ : BPPoint f k) ∈ S := by simp [S]
  have hchain : ∀ c ⊆ S, IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ ub ∈ S, ∀ w ∈ c, w ≤ ub := by
    intro c hcS hch y₀ hy₀
    let img : Set ℝ := (fun p : BPPoint f k => f p.val) '' c
    have himg_ne : img.Nonempty := ⟨f y₀.val, y₀, hy₀, rfl⟩
    have himg_bdd : BddAbove img := by
      refine ⟨1, ?_⟩
      rintro _ ⟨p, hp, rfl⟩
      have hp1 : ‖p.val‖ ≤ 1 := hcS hp
      calc f p.val ≤ |f p.val| := le_abs_self _
        _ = ‖f p.val‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖f‖ * ‖p.val‖ := f.le_opNorm p.val
        _ ≤ 1 * 1 := by rw [hf]; exact mul_le_mul_of_nonneg_left hp1 zero_le_one
        _ = 1 := one_mul 1
    let M : ℝ := sSup img
    have hf_le_M : ∀ p ∈ c, f p.val ≤ M := fun p hp => le_csSup himg_bdd ⟨p, hp, rfl⟩
    have hex : ∀ n : ℕ, ∃ p ∈ c, M - 1 / ((n : ℝ) + 1) < f p.val := by
      intro n
      have hlt : M - 1 / ((n : ℝ) + 1) < M := by
        have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
      obtain ⟨r, ⟨p, hp, rfl⟩, hrl⟩ := exists_lt_of_lt_csSup himg_ne hlt
      exact ⟨p, hp, hrl⟩
    choose y hy_mem hy_gt using hex
    let step : ℕ → BPPoint f k → BPPoint f k := fun n prev =>
      if bpLE prev (y (n + 1)) then y (n + 1) else prev
    let seq : ℕ → BPPoint f k := Nat.rec (y 0) step
    have hseq_mem : ∀ n : ℕ, seq n ∈ c := by
      intro n
      induction n with
      | zero => exact hy_mem 0
      | succ n ih =>
        change step n (seq n) ∈ c
        dsimp only [step]
        split_ifs
        · exact hy_mem (n + 1)
        · exact ih
    have hseq_mono : ∀ n : ℕ, seq n ≤ seq (n + 1) := by
      intro n
      change bpLE (seq n) (step n (seq n))
      dsimp only [step]
      split_ifs with h
      · exact h
      · exact bpLE_refl _
    have hseq_le : ∀ {m n : ℕ}, m ≤ n → seq m ≤ seq n := by
      intro m n hmn
      induction hmn with
      | refl => exact le_rfl
      | step _ ih => exact ih.trans (hseq_mono _)
    have hseq_ge_y : ∀ n : ℕ, y n ≤ seq n := by
      intro n
      cases n with
      | zero => exact le_rfl
      | succ n =>
        change bpLE (y (n + 1)) (step n (seq n))
        dsimp only [step]
        split_ifs with h
        · exact bpLE_refl _
        · rcases hch.total (hseq_mem n) (hy_mem (n + 1)) with h1 | h2
          · exact absurd h1 h
          · exact h2
    have hle_f : ∀ {p q : BPPoint f k}, p ≤ q → f p.val ≤ f q.val := by
      intro p q hpq
      have h1 : 0 ≤ k * (f q.val - f p.val) := (norm_nonneg _).trans hpq
      have h2 : 0 ≤ f q.val - f p.val := nonneg_of_mul_nonneg_right h1 hk_pos
      linarith
    have hseq_gt : ∀ n : ℕ, M - 1 / ((n : ℝ) + 1) < f (seq n).val := fun n =>
      (hy_gt n).trans_le (hle_f (hseq_ge_y n))
    have hseq_f_le : ∀ n : ℕ, f (seq n).val ≤ M := fun n => hf_le_M _ (hseq_mem n)
    have hcauchy : CauchySeq (fun n => (seq n).val) := by
      rw [Metric.cauchySeq_iff]
      intro δ hδ
      obtain ⟨N, hN⟩ := exists_nat_gt (k / δ)
      refine ⟨N, fun m hm n hn => ?_⟩
      wlog hmn : m ≤ n generalizing m n
      · rw [dist_comm]
        exact this n hn m hm (le_of_not_ge hmn)
      rw [dist_eq_norm, norm_sub_rev]
      have hstep : ‖(seq n).val - (seq m).val‖ ≤ k * (f (seq n).val - f (seq m).val) :=
        hseq_le hmn
      have hdiff : f (seq n).val - f (seq m).val < 1 / ((m : ℝ) + 1) := by
        linarith [hseq_gt m, hseq_f_le n]
      have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hkm : k / ((m : ℝ) + 1) < δ := by
        rw [div_lt_iff₀ hm_pos]
        have h1 : k < (N : ℝ) * δ := (div_lt_iff₀ hδ).mp hN
        have h2 : (N : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
        nlinarith
      calc ‖(seq n).val - (seq m).val‖
          ≤ k * (f (seq n).val - f (seq m).val) := hstep
        _ < k * (1 / ((m : ℝ) + 1)) := mul_lt_mul_of_pos_left hdiff hk_pos
        _ = k / ((m : ℝ) + 1) := by ring
        _ < δ := hkm
    obtain ⟨z, hz_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
    have hz_ball : ‖z‖ ≤ 1 := by
      have hclosed : IsClosed (Metric.closedBall (0 : X) 1) := isClosed_closedBall
      have hmem : z ∈ Metric.closedBall (0 : X) 1 :=
        hclosed.mem_of_tendsto hz_lim (Eventually.of_forall fun n => by
          have hn1 : ‖(seq n).val‖ ≤ 1 := hcS (hseq_mem n)
          simpa [Metric.mem_closedBall, dist_zero_right] using hn1)
      simpa [Metric.mem_closedBall, dist_zero_right] using hmem
    have hfz : f z = M := by
      have hf_lim : Tendsto (fun n => f (seq n).val) atTop (𝓝 (f z)) :=
        f.continuous.continuousAt.tendsto.comp hz_lim
      have hM_lim : Tendsto (fun n : ℕ => M - 1 / ((n : ℝ) + 1)) atTop (𝓝 M) := by
        have h0 : Tendsto (fun n : ℕ => M - 1 / ((n : ℝ) + 1)) atTop (𝓝 (M - 0)) :=
          tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
        rwa [sub_zero] at h0
      exact le_antisymm
        (le_of_tendsto hf_lim (Eventually.of_forall hseq_f_le))
        (le_of_tendsto_of_tendsto hM_lim hf_lim (Eventually.of_forall fun n => (hseq_gt n).le))
    refine ⟨⟨z⟩, hz_ball, fun w hw => ?_⟩
    rcases eq_or_lt_of_le (hf_le_M w hw) with hweq | hwlt
    · have hnorm_lim : Tendsto (fun n => ‖w.val - (seq n).val‖) atTop (𝓝 0) := by
        refine squeeze_zero (g := fun n => k * (M - f (seq n).val))
          (fun _ => norm_nonneg _) (fun n => ?_) ?_
        · rcases hch.total hw (hseq_mem n) with h1 | h2
          · have : f w.val ≤ f (seq n).val := hle_f h1
            have hfeq : f (seq n).val = M := le_antisymm (hseq_f_le n) (by linarith)
            have h0 : ‖(seq n).val - w.val‖ ≤ 0 := by
              have hle : ‖(seq n).val - w.val‖ ≤ k * (f (seq n).val - f w.val) := h1
              rw [hfeq, hweq, sub_self, mul_zero] at hle
              exact hle
            rw [norm_sub_rev]
            exact h0.trans (mul_nonneg hk_pos.le (sub_nonneg.mpr (hseq_f_le n)))
          · have h2' : ‖w.val - (seq n).val‖ ≤ k * (f w.val - f (seq n).val) := h2
            rwa [hweq] at h2'
        · have h0 : Tendsto (fun n => k * (M - f (seq n).val)) atTop (𝓝 (k * (M - f z))) :=
            (tendsto_const_nhds.sub (f.continuous.continuousAt.tendsto.comp hz_lim)).const_mul k
          simpa [hfz] using h0
      have hw_lim : Tendsto (fun n => (seq n).val) atTop (𝓝 w.val) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        simpa [norm_sub_rev] using hnorm_lim
      have hwz : w.val = z := tendsto_nhds_unique hw_lim hz_lim
      change ‖z - w.val‖ ≤ k * (f z - f w.val)
      rw [hwz, sub_self, norm_zero, sub_self, mul_zero]
    · have hev : ∀ᶠ n in atTop, ‖(seq n).val - w.val‖ ≤ k * (f (seq n).val - f w.val) := by
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / (M - f w.val))
        refine eventually_atTop.2 ⟨N, fun n hn => ?_⟩
        have hgap : 0 < M - f w.val := sub_pos.mpr hwlt
        have hinv : 1 / ((n : ℝ) + 1) < M - f w.val := by
          rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
          have h1 : 1 < (N : ℝ) * (M - f w.val) := (div_lt_iff₀ hgap).mp hN
          have h2 : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
          nlinarith
        have hgt : f w.val < f (seq n).val := by linarith [hseq_gt n]
        rcases hch.total hw (hseq_mem n) with h1 | h2
        · exact h1
        · linarith [hle_f h2]
      have hlim_l : Tendsto (fun n => ‖(seq n).val - w.val‖) atTop (𝓝 ‖z - w.val‖) :=
        (hz_lim.sub tendsto_const_nhds).norm
      have hlim_r : Tendsto (fun n => k * (f (seq n).val - f w.val)) atTop
          (𝓝 (k * (f z - f w.val))) :=
        ((f.continuous.continuousAt.tendsto.comp hz_lim).sub tendsto_const_nhds).const_mul k
      change ‖z - w.val‖ ≤ k * (f z - f w.val)
      exact le_of_tendsto_of_tendsto hlim_l hlim_r hev
  obtain ⟨zP, _, hz_ball, hz_max⟩ := zorn_le_nonempty₀ S hchain ⟨0⟩ h0S
  let z : X := zP.val
  let U : Set X := {w : X | ‖w - z‖ < k * (f w - f z)}
  have hU_open : IsOpen U :=
    isOpen_lt (continuous_id.sub continuous_const).norm
      (continuous_const.mul (f.continuous.sub continuous_const))
  have hU_conv : Convex ℝ U := by
    intro w₁ hw₁ w₂ hw₂ a b ha hb hab
    have hw₁' : ‖w₁ - z‖ < k * (f w₁ - f z) := hw₁
    have hw₂' : ‖w₂ - z‖ < k * (f w₂ - f z) := hw₂
    change ‖a • w₁ + b • w₂ - z‖ < k * (f (a • w₁ + b • w₂) - f z)
    have hsplit : a • w₁ + b • w₂ - z = a • (w₁ - z) + b • (w₂ - z) := by
      rw [smul_sub, smul_sub]
      nth_rw 1 [← one_smul ℝ z, ← hab, add_smul]
      abel
    have hfsplit : f (a • w₁ + b • w₂) - f z = a * (f w₁ - f z) + b * (f w₂ - f z) := by
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      have : f z = (a + b) * f z := by rw [hab, one_mul]
      linarith
    rw [hsplit, hfsplit]
    have htri : ‖a • (w₁ - z) + b • (w₂ - z)‖ ≤ a * ‖w₁ - z‖ + b * ‖w₂ - z‖ := by
      calc ‖a • (w₁ - z) + b • (w₂ - z)‖
          ≤ ‖a • (w₁ - z)‖ + ‖b • (w₂ - z)‖ := norm_add_le _ _
        _ = a * ‖w₁ - z‖ + b * ‖w₂ - z‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    have hstrict : a * ‖w₁ - z‖ + b * ‖w₂ - z‖ <
        a * (k * (f w₁ - f z)) + b * (k * (f w₂ - f z)) := by
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        rw [hb1]; simpa using hw₂'
      · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hw₁' ha_pos)
          (mul_le_mul_of_nonneg_left hw₂'.le hb)
    linarith
  have hB_conv : Convex ℝ (Metric.closedBall (0 : X) 1) := convex_closedBall 0 1
  have hdisj : Disjoint U (Metric.closedBall (0 : X) 1) := by
    rw [Set.disjoint_left]
    intro w hwU hwB
    have hwU' : ‖w - z‖ < k * (f w - f z) := hwU
    have hw_norm : ‖w‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hwB
    have hle : zP ≤ ⟨w⟩ := hwU'.le
    have hge : ⟨w⟩ ≤ zP := hz_max hw_norm hle
    have heq : zP = ⟨w⟩ := le_antisymm hle hge
    have hwz : w = z := (congrArg BPPoint.val heq).symm
    rw [hwz, sub_self, norm_zero, sub_self, mul_zero] at hwU'
    exact lt_irrefl 0 hwU'
  obtain ⟨g₀, u₀, hg₀_lt, hg₀_ge⟩ := geometric_hahn_banach_open hU_conv hU_open hB_conv hdisj
  let g : X →L[ℝ] ℝ := -g₀
  let c : ℝ := -u₀
  have hg_ball : ∀ x : X, ‖x‖ ≤ 1 → g x ≤ c := fun x hx => by
    have := hg₀_ge x (by simpa [Metric.mem_closedBall, dist_zero_right] using hx)
    change -g₀ x ≤ -u₀; linarith
  have hg_U : ∀ w ∈ U, c < g w := fun w hw => by
    have := hg₀_lt w hw
    change -u₀ < -g₀ w; linarith
  -- Choose `w₀` with `f w₀ = 1` and `‖w₀‖ ≤ 2`.
  have hex_y : ∃ y : X, ‖y‖ ≤ 1 ∧ (1 / 2 : ℝ) < f y := by
    have hex_x : ∃ x : X, (1 / 2 : ℝ) * ‖x‖ < |f x| := by
      by_contra hall
      push Not at hall
      have hle : ‖f‖ ≤ 1 / 2 :=
        ContinuousLinearMap.opNorm_le_bound f (by norm_num) fun x => by
          rw [Real.norm_eq_abs]; exact hall x
      linarith
    obtain ⟨x, hx⟩ := hex_x
    have hx_ne : x ≠ 0 := by intro h0; subst h0; simp at hx
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
    let σ : ℝ := if 0 ≤ f x then 1 else -1
    let y : X := (σ * ‖x‖⁻¹) • x
    have hy_norm : ‖y‖ ≤ 1 := by
      have hσ : |σ| = 1 := by by_cases h : 0 ≤ f x <;> simp [σ, h]
      rw [norm_smul, Real.norm_eq_abs, abs_mul, hσ, one_mul,
        abs_of_pos (inv_pos.mpr hx_pos), inv_mul_cancel₀ hx_pos.ne']
    have hfy : (1 / 2 : ℝ) < f y := by
      have hσf : σ * f x = |f x| := by
        by_cases h : 0 ≤ f x
        · simp [σ, h, abs_of_nonneg h]
        · simp [σ, h, abs_of_neg (lt_of_not_ge h)]
      rw [map_smul, smul_eq_mul, mul_assoc, mul_comm ‖x‖⁻¹, ← mul_assoc, hσf,
        ← div_eq_mul_inv, lt_div_iff₀ hx_pos]
      linarith
    exact ⟨y, hy_norm, hfy⟩
  obtain ⟨y₀, hy₀_norm, hfy₀⟩ := hex_y
  set w₀ : X := (f y₀)⁻¹ • y₀
  have hfw₀ : f w₀ = 1 := by
    dsimp only [w₀]
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ (by linarith)]
  have hw₀_norm : ‖w₀‖ ≤ 2 := by
    dsimp only [w₀]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith)), inv_mul_eq_div,
      div_le_iff₀ (by linarith)]
    linarith
  have hw₀_U : ∀ t : ℝ, 0 < t → z + t • w₀ ∈ U := by
    intro t ht
    change ‖z + t • w₀ - z‖ < k * (f (z + t • w₀) - f z)
    rw [add_sub_cancel_left, map_add, map_smul, smul_eq_mul, hfw₀, mul_one, add_sub_cancel_left,
      norm_smul, Real.norm_of_nonneg ht.le]
    nlinarith
  have hgz : g z = c := by
    apply le_antisymm (hg_ball z hz_ball)
    by_contra hlt
    push Not at hlt
    have hgap : 0 < c - g z := sub_pos.mpr hlt
    let t : ℝ := (c - g z) / (|g w₀| + 1)
    have ht : 0 < t := div_pos hgap (by positivity)
    have h1 := hg_U (z + t • w₀) (hw₀_U t ht)
    rw [map_add, map_smul, smul_eq_mul] at h1
    have h2 : t * g w₀ ≤ t * (|g w₀| + 1) :=
      mul_le_mul_of_nonneg_left (by linarith [le_abs_self (g w₀)]) ht.le
    have h3 : t * (|g w₀| + 1) = c - g z := div_mul_cancel₀ _ (by positivity)
    linarith
  have hgw₀_pos : 0 < g w₀ := by
    have h1 := hg_U (z + (1 : ℝ) • w₀) (hw₀_U 1 zero_lt_one)
    rw [one_smul, map_add, hgz] at h1
    linarith
  have hc_pos : 0 < c := by
    have h0 : 0 ≤ c := by simpa using hg_ball 0 (by simp)
    rcases eq_or_lt_of_le h0 with hc0 | hpos
    · have hg0 : g = 0 := by
        ext x
        by_cases hx0 : x = 0
        · simp [hx0]
        have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
        have hp := hg_ball (‖x‖⁻¹ • x) (by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hxpos.le), inv_mul_cancel₀ hxpos.ne'])
        have hn := hg_ball (-(‖x‖⁻¹ • x)) (by
          rw [norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hxpos.le),
            inv_mul_cancel₀ hxpos.ne'])
        rw [map_smul, smul_eq_mul, ← hc0] at hp
        rw [map_neg, map_smul, smul_eq_mul, ← hc0] at hn
        have h1 : g x ≤ 0 := nonpos_of_mul_nonpos_right hp (inv_pos.mpr hxpos)
        have h2 : 0 ≤ g x := by
          have : 0 ≤ ‖x‖⁻¹ * g x := by linarith
          exact nonneg_of_mul_nonneg_right this (inv_pos.mpr hxpos)
        change g x = 0
        linarith
      rw [hg0] at hgw₀_pos
      simp at hgw₀_pos
    · exact hpos
  have hg_norm : ‖g‖ = c := by
    apply le_antisymm
    · refine ContinuousLinearMap.opNorm_le_bound g hc_pos.le fun x => ?_
      by_cases hx0 : x = 0
      · simp [hx0]
      have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      let u : X := ‖x‖⁻¹ • x
      have hu : ‖u‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hxpos.le), inv_mul_cancel₀ hxpos.ne']
      have hp := hg_ball u hu
      have hn := hg_ball (-u) (by rwa [norm_neg])
      rw [map_neg] at hn
      have habs : |g u| ≤ c := abs_le.mpr ⟨by linarith, hp⟩
      rw [Real.norm_eq_abs]
      have hscale : |g x| = ‖x‖ * |g u| := by
        have hx_eq : x = ‖x‖ • u := by simp [u, smul_smul, mul_inv_cancel₀ hxpos.ne']
        conv_lhs => rw [hx_eq, map_smul, smul_eq_mul, abs_mul, abs_of_pos hxpos]
      rw [hscale, mul_comm c ‖x‖]
      exact mul_le_mul_of_nonneg_left habs hxpos.le
    · calc c = g z := hgz.symm
        _ ≤ |g z| := le_abs_self _
        _ = ‖g z‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖g‖ * ‖z‖ := g.le_opNorm z
        _ ≤ ‖g‖ * 1 := mul_le_mul_of_nonneg_left hz_ball (norm_nonneg g)
        _ = ‖g‖ := mul_one _
  let h : X →L[ℝ] ℝ := c⁻¹ • g
  have hh_norm : ‖h‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc_pos.le), hg_norm, inv_mul_cancel₀ hc_pos.ne']
  have hh_z : h z = 1 := by
    rw [smul_apply, smul_eq_mul, hgz, inv_mul_cancel₀ hc_pos.ne']
  have hh_cone : ∀ v : X, ‖v‖ < k * f v → 0 < h v := by
    intro v hv
    have hvU : z + v ∈ U := by
      change ‖z + v - z‖ < k * (f (z + v) - f z)
      simpa [add_sub_cancel_left, map_add] using hv
    have h1 := hg_U (z + v) hvU
    rw [map_add, hgz] at h1
    change 0 < c⁻¹ * g v
    exact mul_pos (inv_pos.mpr hc_pos) (by linarith)
  have hh_w₀_pos : 0 < h w₀ := hh_cone w₀ (by rw [hfw₀, mul_one]; linarith)
  have hh_w₀_le : h w₀ ≤ 2 := by
    calc h w₀ ≤ |h w₀| := le_abs_self _
      _ = ‖h w₀‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖h‖ * ‖w₀‖ := h.le_opNorm w₀
      _ = ‖w₀‖ := by rw [hh_norm, one_mul]
      _ ≤ 2 := hw₀_norm
  have hh_ker : ∀ v : X, f v = 0 → |h v| ≤ (2 / (k - 3)) * ‖v‖ := by
    intro v hfv
    by_cases hv0 : v = 0
    · simp [hv0]
    have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    let s : ℝ := (k - 3) / ‖v‖
    have hs_pos : 0 < s := div_pos (by linarith) hvpos
    have hcone_pm : ∀ σ : ℝ, |σ| = 1 → 0 < h (w₀ + (σ * s) • v) := by
      intro σ hσ
      refine hh_cone _ ?_
      rw [map_add, hfw₀, map_smul, smul_eq_mul, hfv, mul_zero, add_zero, mul_one]
      have hnorm : ‖(σ * s) • v‖ = k - 3 := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, hσ, one_mul, abs_of_pos hs_pos]
        exact div_mul_cancel₀ _ hvpos.ne'
      calc ‖w₀ + (σ * s) • v‖ ≤ ‖w₀‖ + ‖(σ * s) • v‖ := norm_add_le _ _
        _ ≤ 2 + (k - 3) := by linarith
        _ < k := by linarith
    have hp : 0 < h w₀ + s * h v := by
      have h1 := hcone_pm 1 (by norm_num)
      have hsv : h (s • v) = s * h v := by rw [map_smul, smul_eq_mul]
      rw [one_mul, h.map_add, hsv] at h1
      exact h1
    have hn : 0 < h w₀ - s * h v := by
      have h1 := hcone_pm (-1) (by norm_num)
      have hnsv : h ((-s) • v) = -(s * h v) := by rw [map_smul, smul_eq_mul, neg_mul]
      rw [neg_one_mul, h.map_add, hnsv] at h1
      linarith
    have habs : s * |h v| ≤ 2 := by
      have h1 : |s * h v| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      rwa [abs_mul, abs_of_pos hs_pos] at h1
    have hmul : (k - 3) * |h v| ≤ 2 * ‖v‖ := by
      have := mul_le_mul_of_nonneg_right habs hvpos.le
      have hsimp : s * |h v| * ‖v‖ = (k - 3) * |h v| := by
        dsimp only [s]; field_simp [hvpos.ne']
      linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : (0 : ℝ) < k - 3)]
    linarith
  have hdiff_scaled : ‖h - (h w₀) • f‖ ≤ 6 / (k - 3) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
    let v : X := x - (f x) • w₀
    have hfv : f v = 0 := by simp [v, hfw₀]
    have hval : (h - (h w₀) • f) x = h v := by
      simp only [v, sub_apply, smul_apply, map_sub, map_smul, smul_eq_mul]
      ring
    have hv_norm : ‖v‖ ≤ 3 * ‖x‖ := by
      have hfx : |f x| ≤ ‖x‖ := by
        calc |f x| = ‖f x‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖f‖ * ‖x‖ := f.le_opNorm x
          _ = ‖x‖ := by rw [hf, one_mul]
      have hmul : |f x| * ‖w₀‖ ≤ ‖x‖ * 2 :=
        mul_le_mul hfx hw₀_norm (norm_nonneg w₀) (norm_nonneg x)
      calc ‖x - (f x) • w₀‖ ≤ ‖x‖ + ‖(f x) • w₀‖ := norm_sub_le _ _
        _ = ‖x‖ + |f x| * ‖w₀‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ 3 * ‖x‖ := by linarith
    rw [hval, Real.norm_eq_abs]
    calc |h v| ≤ (2 / (k - 3)) * ‖v‖ := hh_ker v hfv
      _ ≤ (2 / (k - 3)) * (3 * ‖x‖) := mul_le_mul_of_nonneg_left hv_norm (by positivity)
      _ = 6 / (k - 3) * ‖x‖ := by ring
  have hcoeff_close : |1 - h w₀| ≤ 6 / (k - 3) := by
    have h1 : |‖h‖ - ‖(h w₀) • f‖| ≤ ‖h - (h w₀) • f‖ := abs_norm_sub_norm_le h ((h w₀) • f)
    rw [hh_norm, norm_smul, Real.norm_of_nonneg hh_w₀_pos.le, hf, mul_one] at h1
    exact h1.trans hdiff_scaled
  have hhf : ‖h - f‖ < ε := by
    have hsplit : h - f = (h - (h w₀) • f) - (1 - h w₀) • f := by
      ext x
      simp only [sub_apply, smul_apply, smul_eq_mul]
      ring
    have hle : ‖h - f‖ ≤ 12 / (k - 3) := by
      calc ‖h - f‖ = ‖(h - (h w₀) • f) - (1 - h w₀) • f‖ := by rw [hsplit]
        _ ≤ ‖h - (h w₀) • f‖ + ‖(1 - h w₀) • f‖ := norm_sub_le _ _
        _ = ‖h - (h w₀) • f‖ + |1 - h w₀| * ‖f‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ 6 / (k - 3) + 6 / (k - 3) * 1 := by
            rw [hf]; exact add_le_add hdiff_scaled (by linarith)
        _ = 12 / (k - 3) := by ring
    have hlt : 12 / (k - 3) < ε := by
      rw [div_lt_iff₀ (by linarith : (0 : ℝ) < k - 3)]
      have : k - 3 = 12 / ε + 1 := by dsimp only [k]; ring
      rw [this, mul_add, mul_one, mul_div_cancel₀ _ hε.ne']
      linarith
    exact hle.trans_lt hlt
  exact ⟨h, z, hh_norm, hz_ball, hh_z, hhf⟩

/-- **Bishop–Phelps Theorem (density form):** in any real Banach space `X`, the set of
norm-attaining continuous linear functionals is norm-dense in `X*`. -/
theorem dense_attainsNorm_dual :
    Dense {h : X →L[ℝ] ℝ | AttainsNorm h} := by
  rw [Metric.dense_iff]
  intro f r hr
  by_cases hf0 : f = 0
  · refine ⟨0, by simp [hf0, hr], ⟨0, by simp, by simp⟩⟩
  have hf_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf0
  let f₁ : X →L[ℝ] ℝ := ‖f‖⁻¹ • f
  have hf₁ : ‖f₁‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hf_pos.le), inv_mul_cancel₀ hf_pos.ne']
  obtain ⟨h₁, z, hh₁, hz, hh₁z, hclose⟩ :=
    exists_unit_attainsNorm_near f₁ hf₁ (div_pos hr hf_pos)
  refine ⟨‖f‖ • h₁, ?_, ⟨z, hz, ?_⟩⟩
  · rw [Metric.mem_ball, dist_eq_norm]
    have hfac : ‖f‖ • h₁ - f = ‖f‖ • (h₁ - f₁) := by
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hf_pos.ne', one_smul]
    rw [hfac, norm_smul, Real.norm_of_nonneg hf_pos.le]
    exact (mul_lt_mul_of_pos_left hclose hf_pos).trans_eq (mul_div_cancel₀ r hf_pos.ne')
  · rw [smul_apply, smul_eq_mul, hh₁z, mul_one,
      norm_smul, Real.norm_of_nonneg hf_pos.le, hh₁, mul_one]

end Proof

end FiniteRankC0Subspaces.BishopPhelps
