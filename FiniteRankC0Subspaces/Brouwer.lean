/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Pure-kernel Brouwer fixed-point theorem via Kuhn triangulation and Sperner's lemma

Self-contained proof of Brouwer's fixed-point theorem on nonempty compact convex subsets of
arbitrary finite-dimensional real normed spaces, using only elementary finite combinatorics
and Hilbert nearest-point retraction (complete proof, standard axioms `[propext, Classical.choice,
Quot.sound]`):

* `sperner_odd` / `sperner_exists`: Kuhn triangulation of the monotone simplex
  `0 ≤ y₀ ≤ ⋯ ≤ y_{n-1} ≤ m` with explicit door-pivoting involution; induction on `n` shows
  the number of rainbow `n`-simplices is odd (hence nonempty).
* `brouwer_simplex`: every continuous self-map of the standard `n`-simplex `Simplex n`
  has a fixed point.
* `brouwer_compact_convex`: every continuous self-map of a nonempty compact convex subset `K`
  of `EuclideanSpace ℝ (Fin d)` has a fixed point (via affine embedding into `Simplex d` and
  Euclidean nearest-point retraction from `exists_norm_eq_iInf_of_complete_convex`).
* `brouwer_finiteDimensional`: transferred to any finite-dimensional real normed space `V`.

-/

@[expose] public section

open Filter Metric Set Topology

namespace FiniteRankC0Subspaces.Brouwer

/-! ### Part 1: Finite parity helper for fixed-point-free involutions -/

/-- The cardinality of a finite type admitting a fixed-point-free involution is even. -/
theorem card_even_of_involution {α : Type*} [Fintype α] [DecidableEq α]
    (f : α → α) (hinv : ∀ x, f (f x) = x) (hne : ∀ x, f x ≠ x) :
    Even (Fintype.card α) := by
  classical
  have haux : ∀ (s : Finset α), (∀ x ∈ s, f x ∈ s) → Even s.card := by
    intro s
    induction hcard : s.card using Nat.strong_induction_on generalizing s with
    | h k ih =>
      intro hclosed
      rcases s.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
      · simp at hcard
        exact ⟨0, by omega⟩
      · have hfa : f a ∈ s := hclosed a ha
        have hne_a : f a ≠ a := hne a
        let s' : Finset α := (s.erase a).erase (f a)
        have hsub : s'.card + 2 = s.card := by
          have h1 : f a ∈ s.erase a := Finset.mem_erase.mpr ⟨hne_a, hfa⟩
          have hc1 : (s.erase a).card + 1 = s.card := Finset.card_erase_add_one ha
          have hc2 : s'.card + 1 = (s.erase a).card := Finset.card_erase_add_one h1
          omega
        have hclosed' : ∀ x ∈ s', f x ∈ s' := by
          intro x hx
          simp only [s', Finset.mem_erase] at hx ⊢
          refine ⟨fun hfx => hx.2.1 (by rw [← hinv x, hfx, hinv a]),
            fun hfx => hx.1 (by rw [← hinv x, hfx]), hclosed x hx.2.2⟩
        obtain ⟨r, hr⟩ := ih s'.card (by omega) s' rfl hclosed'
        exact ⟨r + 1, by omega⟩
  simpa using haux Finset.univ (fun _ _ => Finset.mem_univ _)

/-! ### Part 2: Kuhn triangulation of the monotone simplex and Sperner's lemma -/

/-- Barycentric coordinates `Fin (n + 1) → ℕ` of a monotone grid point `y : Fin n → ℕ` (`≤ m`). -/
def bary (n m : ℕ) (y : Fin n → ℕ) (j : Fin (n + 1)) : ℕ :=
  if hj0 : j.1 = 0 then
    if hn : 0 < n then y ⟨0, hn⟩ else m
  else if hjn : j.1 < n then
    y ⟨j.1, hjn⟩ - y ⟨j.1 - 1, by omega⟩
  else
    m - y ⟨n - 1, by omega⟩

theorem sum_bary (n m : ℕ) (y : Fin n → ℕ) (hmono : Monotone y) (hle : ∀ i, y i ≤ m) :
    ∑ j : Fin (n + 1), bary n m y j = m := by
  induction n generalizing m with
  | zero =>
    simp [bary]
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    let y' : Fin k → ℕ := fun i => y i.castSucc
    have hmono' : Monotone y' := fun a b hab => hmono (Fin.castSucc_le_castSucc_iff.mpr hab)
    have hle' : ∀ i, y' i ≤ y (Fin.last k) := fun i => hmono (Fin.le_last i.castSucc)
    have hprev : ∑ j : Fin (k + 1), bary (k + 1) m y j.castSucc =
        ∑ j : Fin (k + 1), bary k (y (Fin.last k)) y' j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold bary
      by_cases hj0 : j.1 = 0
      · simp only [Fin.val_castSucc, hj0, ↓reduceDIte, Nat.zero_lt_succ]
        by_cases hk : 0 < k
        · simp only [hk, ↓reduceDIte, y', Fin.castSucc_mk]
        · have hk0 : k = 0 := by omega
          subst hk0
          simp [Fin.last]
      · simp only [Fin.val_castSucc, hj0, ↓reduceDIte]
        have hjlt : j.1 < k + 1 := j.2
        simp only [hjlt, ↓reduceDIte]
        by_cases hjk : j.1 < k
        · simp only [hjk, ↓reduceDIte, y', Fin.castSucc_mk]
        · have hjeq : j.1 = k := by omega
          simp only [hjk, ↓reduceDIte, y', Fin.castSucc_mk]
          congr 1
          · congr 1; apply Fin.ext; simp [Fin.last, hjeq]
          · congr 1; apply Fin.ext; simp [hjeq]
    rw [hprev, ih (y (Fin.last k)) y' hmono' hle']
    have hlast : bary (k + 1) m y (Fin.last (k + 1)) = m - y (Fin.last k) := by
      unfold bary
      have h1 : (Fin.last (k + 1)).1 ≠ 0 := by simp
      have h2 : ¬ (Fin.last (k + 1)).1 < k + 1 := by simp
      simp only [h1, h2, ↓reduceDIte]
      have hidx : (⟨k + 1 - 1, by omega⟩ : Fin (k + 1)) = Fin.last k := Fin.ext (by simp [Fin.last])
      rw [hidx]
    rw [hlast]
    have hbound : y (Fin.last k) ≤ m := hle (Fin.last k)
    omega

/-- A valid Kuhn `n`-simplex inside the monotone simplex `0 ≤ y₀ ≤ ⋯ ≤ y_{n-1} ≤ m`. -/
@[ext]
structure KSimplex (n m : ℕ) where
  v : Fin n → ℕ
  π : Equiv.Perm (Fin n)
  hlt : ∀ i, v i < m
  hmono : Monotone v
  hord : ∀ i j : Fin n, i < j → v i = v j → (π.symm j).1 < (π.symm i).1

noncomputable instance instFintypeKSimplex (n m : ℕ) : Fintype (KSimplex n m) := by
  let emb : KSimplex n m → (Fin n → Fin m) × Equiv.Perm (Fin n) :=
    fun σ => (fun i => ⟨σ.v i, σ.hlt i⟩, σ.π)
  have hinj : Function.Injective emb := by
    intro a b hab
    ext i
    · exact congrArg Fin.val (congrFun (congrArg Prod.fst hab) i)
    · exact congrArg (fun p => (p.2 i).1) hab
  haveI : Finite (KSimplex n m) := Finite.of_injective emb hinj
  exact Fintype.ofFinite (KSimplex n m)

/-- The `k`-th vertex (`k : Fin (n + 1)`) of a Kuhn `n`-simplex `σ`. -/
def vert {n m : ℕ} (σ : KSimplex n m) (k : Fin (n + 1)) (i : Fin n) : ℕ :=
  σ.v i + if (σ.π.symm i).1 < k.1 then 1 else 0

theorem vert_mono {n m : ℕ} (σ : KSimplex n m) (k : Fin (n + 1)) : Monotone (vert σ k) := by
  intro i j hij
  unfold vert
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · have hle : σ.v i ≤ σ.v j := σ.hmono hij
    rcases eq_or_lt_of_le hle with heq | hvlt
    · have hord := σ.hord i j hlt heq
      split_ifs <;> omega
    · split_ifs <;> omega

theorem vert_le {n m : ℕ} (σ : KSimplex n m) (k : Fin (n + 1)) (i : Fin n) :
    vert σ k i ≤ m := by
  unfold vert
  have := σ.hlt i
  split_ifs <;> omega

/-- A Sperner coloring of the monotone grid `0 ≤ y₀ ≤ ⋯ ≤ y_{n-1} ≤ m` with `n + 1` colors. -/
def IsSperner (n m : ℕ) (c : (Fin n → ℕ) → Fin (n + 1)) : Prop :=
  ∀ (y : Fin n → ℕ), Monotone y → (∀ i, y i ≤ m) →
    ∀ j : Fin (n + 1), bary n m y j = 0 → c y ≠ j

/-- A Kuhn simplex is rainbow if all `n + 1` colors appear among its `n + 1` vertices. -/
def IsRainbow {n m : ℕ} (c : (Fin n → ℕ) → Fin (n + 1)) (σ : KSimplex n m) : Prop :=
  ∀ j : Fin (n + 1), ∃ k : Fin (n + 1), c (vert σ k) = j

/-- `(σ, r)` is a door if dropping vertex `r` leaves all `n` colors `0, ..., n - 1`. -/
def IsDoor {n m : ℕ} (c : (Fin n → ℕ) → Fin (n + 1)) (σ : KSimplex n m)
    (r : Fin (n + 1)) : Prop :=
  ∀ j : Fin n, ∃ k : Fin (n + 1), k ≠ r ∧ c (vert σ k) = j.castSucc

open Classical in
/-- Per-simplex parity: the number of doors of `σ` is `1` if `σ` is rainbow, and `0` or `2`
otherwise. -/
theorem simplex_door_parity {n m : ℕ} (c : (Fin n → ℕ) → Fin (n + 1)) (σ : KSimplex n m) :
    (Finset.univ.filter (fun r : Fin (n + 1) => IsDoor c σ r)).card % 2 =
      if IsRainbow c σ then 1 else 0 := by
  let f : Fin (n + 1) → Fin (n + 1) := fun k => c (vert σ k)
  by_cases hrain : IsRainbow c σ
  · rw [ite_eq_left hrain]
    have hsurj : Function.Surjective f := hrain
    have hbij : Function.Bijective f := ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
    obtain ⟨r₀, hr₀⟩ := hsurj (Fin.last n)
    have hfilt : Finset.univ.filter (fun r : Fin (n + 1) => IsDoor c σ r) = {r₀} := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hdoor
        by_contra hne
        obtain ⟨k, hk_ne, hk_eq⟩ := hdoor ⟨(f r).1, by
          have hfr_ne : f r ≠ Fin.last n := fun h => hne (hbij.1 (h.trans hr₀.symm))
          have := (f r).2
          have : (f r).1 ≠ n := fun h => hfr_ne (Fin.ext h)
          omega⟩
        have hf_eq : f k = f r := by
          apply Fin.ext
          simpa [f] using congrArg Fin.val hk_eq
        exact hk_ne (hbij.1 hf_eq)
      · rintro rfl j
        obtain ⟨k, hk⟩ := hsurj j.castSucc
        refine ⟨k, fun hkr => ?_, hk⟩
        subst hkr
        have : j.castSucc = Fin.last n := hk.symm.trans hr₀
        exact absurd (congrArg Fin.val this) (by simp; omega)
    rw [hfilt]; simp
  · rw [ite_eq_right hrain]
    by_cases hsub : ∀ j : Fin n, ∃ k : Fin (n + 1), f k = j.castSucc
    · have hno_last : ∀ k, f k ≠ Fin.last n := by
        intro k hk
        apply hrain
        intro j
        refine Fin.lastCases ⟨k, hk⟩ (fun j' => hsub j') j
      let g : Fin (n + 1) → Fin n := fun k =>
        ⟨(f k).1, by
          have := (f k).2
          have hne : (f k).1 ≠ n := fun h => hno_last k (Fin.ext h)
          omega⟩
      have hg_surj : Function.Surjective g := by
        intro j
        obtain ⟨k, hk⟩ := hsub j
        exact ⟨k, Fin.ext (by simp [g, hk])⟩
      have hnot_inj : ¬ Function.Injective g := by
        intro hinj
        have hle := Fintype.card_le_of_injective g hinj
        simp at hle
      simp only [Function.Injective, not_forall] at hnot_inj
      obtain ⟨r₁, r₂, hgeq, hrne⟩ := hnot_inj
      have huniq : ∀ a b : Fin (n + 1), g a = g b → a ≠ b →
          ({a, b} : Finset (Fin (n + 1))) = {r₁, r₂} := by
        intro a b hgab hab
        have hsum : ∑ y : Fin n, (Finset.univ.filter (fun k => g k = y)).card = n + 1 := by
          rw [← Finset.card_eq_sum_card_fiberwise (f := g) (t := Finset.univ)
            (fun _ _ => Finset.mem_univ _)]
          simp
        have hge1 : ∀ y : Fin n, 1 ≤ (Finset.univ.filter (fun k => g k = y)).card := by
          intro y
          obtain ⟨k, hk⟩ := hg_surj y
          exact Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
        have hfib_le (y : Fin n) (hge2 : 2 ≤ (Finset.univ.filter (fun k => g k = y)).card) :
            ∀ z : Fin n, z ≠ y → (Finset.univ.filter (fun k => g k = z)).card = 1 := by
          intro z hzy
          have hsplit : ∑ w : Fin n, (Finset.univ.filter (fun k => g k = w)).card =
              (Finset.univ.filter (fun k => g k = y)).card +
              (Finset.univ.filter (fun k => g k = z)).card +
              ∑ w ∈ (Finset.univ.erase y).erase z,
                (Finset.univ.filter (fun k => g k = w)).card := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y)]
            have hzmem : z ∈ Finset.univ.erase y := Finset.mem_erase.mpr ⟨hzy, Finset.mem_univ _⟩
            rw [← Finset.add_sum_erase _ _ hzmem]
            ring
          have hrest : ((Finset.univ.erase y).erase z).card ≤
              ∑ w ∈ (Finset.univ.erase y).erase z,
                (Finset.univ.filter (fun k => g k = w)).card := by
            simpa using Finset.card_nsmul_le_sum ((Finset.univ.erase y).erase z)
              (fun w => (Finset.univ.filter (fun k => g k = w)).card) 1
              (fun w _ => hge1 w)
          have hcard_rest : ((Finset.univ.erase y).erase z).card + 2 = n := by
            have hc1 : (Finset.univ.erase y).card + 1 = n := by
              simpa using Finset.card_erase_add_one (Finset.mem_univ y)
            have hzmem : z ∈ Finset.univ.erase y := Finset.mem_erase.mpr ⟨hzy, Finset.mem_univ _⟩
            have hc2 : ((Finset.univ.erase y).erase z).card + 1 = (Finset.univ.erase y).card :=
              Finset.card_erase_add_one hzmem
            omega
          have hzge := hge1 z
          omega
        have hfib_eq2 (y : Fin n) (hge2 : 2 ≤ (Finset.univ.filter (fun k => g k = y)).card) :
            (Finset.univ.filter (fun k => g k = y)).card = 2 := by
          have hsplit : ∑ w : Fin n, (Finset.univ.filter (fun k => g k = w)).card =
              (Finset.univ.filter (fun k => g k = y)).card +
              ∑ w ∈ Finset.univ.erase y, (Finset.univ.filter (fun k => g k = w)).card := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y)]
          have hrest : (Finset.univ.erase y).card ≤
              ∑ w ∈ Finset.univ.erase y, (Finset.univ.filter (fun k => g k = w)).card := by
            simpa using Finset.card_nsmul_le_sum (Finset.univ.erase y)
              (fun w => (Finset.univ.filter (fun k => g k = w)).card) 1
              (fun w _ => hge1 w)
          have hc1 : (Finset.univ.erase y).card + 1 = n := by
            simpa using Finset.card_erase_add_one (Finset.mem_univ y)
          omega
        have hr_ge2 : 2 ≤ (Finset.univ.filter (fun k => g k = g r₁)).card := by
          have hsub2 : ({r₁, r₂} : Finset _) ⊆ Finset.univ.filter (fun k => g k = g r₁) := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;>
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hgeq]⟩
          calc 2 = ({r₁, r₂} : Finset _).card := (Finset.card_pair hrne).symm
            _ ≤ _ := Finset.card_le_card hsub2
        have ha_ge2 : 2 ≤ (Finset.univ.filter (fun k => g k = g a)).card := by
          have hsub2 : ({a, b} : Finset _) ⊆ Finset.univ.filter (fun k => g k = g a) := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;>
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hgab]⟩
          calc 2 = ({a, b} : Finset _).card := (Finset.card_pair hab).symm
            _ ≤ _ := Finset.card_le_card hsub2
        have hga_eq : g a = g r₁ := by
          by_contra hne
          have h1 := hfib_le (g r₁) hr_ge2 (g a) hne
          omega
        have hcard_r := hfib_eq2 (g r₁) hr_ge2
        have hset_r : ({r₁, r₂} : Finset _) = Finset.univ.filter (fun k => g k = g r₁) := by
          apply Finset.eq_of_subset_of_card_le
          · intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;>
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hgeq]⟩
          · rw [Finset.card_pair hrne]; omega
        have hset_a : ({a, b} : Finset _) = Finset.univ.filter (fun k => g k = g r₁) := by
          apply Finset.eq_of_subset_of_card_le
          · intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hga_eq⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgab.symm.trans hga_eq⟩
          · rw [Finset.card_pair hab]; omega
        exact hset_a.trans hset_r.symm
      have hfilt : Finset.univ.filter (fun r : Fin (n + 1) => IsDoor c σ r) = {r₁, r₂} := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · intro hdoor
          obtain ⟨k, hkr, hkf⟩ := hdoor (g r)
          have hgk : g k = g r := Fin.ext (by simp [g, f, hkf])
          have hpair := huniq k r hgk hkr
          have hr_in : r ∈ ({k, r} : Finset _) := by simp
          rw [hpair] at hr_in
          simpa using hr_in
        · rintro (hr1 | hr2) j
          · rw [hr1]
            by_cases hj : j = g r₁
            · refine ⟨r₂, Ne.symm hrne, ?_⟩
              apply Fin.ext; change (g r₂).1 = j.1; rw [← hgeq, hj]
            · obtain ⟨k, hk⟩ := hsub j
              refine ⟨k, fun hkr => hj (by rw [← hkr]; exact Fin.ext (by simp [g, hk])), hk⟩
          · rw [hr2]
            by_cases hj : j = g r₂
            · refine ⟨r₁, hrne, ?_⟩
              apply Fin.ext; change (g r₁).1 = j.1; rw [hgeq, hj]
            · obtain ⟨k, hk⟩ := hsub j
              refine ⟨k, fun hkr => hj (by rw [← hkr]; exact Fin.ext (by simp [g, hk])), hk⟩
      rw [hfilt, Finset.card_pair hrne]
    · push Not at hsub
      obtain ⟨j₀, hj₀⟩ := hsub
      have hfilt : Finset.univ.filter (fun r : Fin (n + 1) => IsDoor c σ r) = ∅ := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro hdoor
        obtain ⟨k, _, hk⟩ := hdoor j₀
        exact hj₀ k hk
      rw [hfilt]; simp

/-- Cyclic left shift permutation on `Fin (k + 1)`: `0 ↦ 1, ..., k-1 ↦ k, k ↦ 0`. -/
def cycleLeft (k : ℕ) : Equiv.Perm (Fin (k + 1)) where
  toFun i := if h : i.1 < k then ⟨i.1 + 1, by omega⟩ else ⟨0, Nat.zero_lt_succ k⟩
  invFun i := if h : 0 < i.1 then ⟨i.1 - 1, by omega⟩ else ⟨k, Nat.lt_succ_self k⟩
  left_inv i := by
    have hi := i.2
    ext
    dsimp only
    by_cases h : i.1 < k
    · simp [h]
    · simp only [h, ↓reduceDIte]
      have : i.1 = k := by omega
      simp [this]
  right_inv i := by
    have hi := i.2
    ext
    dsimp only
    by_cases h : 0 < i.1
    · have hlt : i.1 - 1 < k := by omega
      simp [h, hlt]; omega
    · have h0 : i.1 = 0 := by omega
      simp [h0]

/-- Boundary predicate for a door `(σ, r)` of a Kuhn `(k + 1)`-simplex: it lies on one of the
`k + 2` faces of `Δ_{k+1}`. -/
def IsBoundaryFacet {k m : ℕ} (σ : KSimplex (k + 1) m) (r : Fin (k + 2)) : Prop :=
  (r.1 = 0 ∧ σ.v (σ.π ⟨0, Nat.zero_lt_succ k⟩) = m - 1) ∨
  (r.1 = k + 1 ∧ σ.v (σ.π (Fin.last k)) = 0) ∨
  (∃ (hr0 : 0 < r.1) (hrn : r.1 < k + 1),
    σ.π ⟨r.1, hrn⟩ < σ.π ⟨r.1 - 1, by omega⟩ ∧
    σ.v (σ.π ⟨r.1, hrn⟩) = σ.v (σ.π ⟨r.1 - 1, by omega⟩))

/-- For a Sperner door, the ONLY possible boundary facet is the `x_{k+1} = 0` face
(`r = 0 ∧ π 0 = last k ∧ v (last k) = m - 1`). -/
theorem boundary_door_is_last_face {k m : ℕ}
    {c : (Fin (k + 1) → ℕ) → Fin (k + 2)} (hsp : IsSperner (k + 1) m c)
    {σ : KSimplex (k + 1) m} {r : Fin (k + 2)}
    (hdoor : IsDoor c σ r) (hbdy : IsBoundaryFacet σ r) :
    r = 0 ∧ σ.π ⟨0, Nat.zero_lt_succ k⟩ = Fin.last k ∧ σ.v (Fin.last k) = m - 1 := by
  rcases hbdy with ⟨hr0, hvm⟩ | ⟨hrn, hv0⟩ | ⟨hr0, hrn, hltπ, hveq⟩
  · have hπ0 : σ.π ⟨0, Nat.zero_lt_succ k⟩ = Fin.last k := by
      by_contra hne
      have hlt : σ.π ⟨0, Nat.zero_lt_succ k⟩ < Fin.last k :=
        lt_of_le_of_ne (Fin.le_last _) hne
      have hv_ge : σ.v (σ.π ⟨0, Nat.zero_lt_succ k⟩) ≤ σ.v (Fin.last k) := σ.hmono hlt.le
      have hv_lt : σ.v (Fin.last k) < m := σ.hlt (Fin.last k)
      have hv_eq : σ.v (σ.π ⟨0, Nat.zero_lt_succ k⟩) = σ.v (Fin.last k) := by omega
      have hord := σ.hord _ _ hlt hv_eq
      simp at hord
    exact ⟨Fin.ext hr0, hπ0, by rwa [hπ0] at hvm⟩
  · exfalso
    have hπl : σ.π (Fin.last k) = ⟨0, Nat.zero_lt_succ k⟩ := by
      by_contra hne
      have hlt : (⟨0, Nat.zero_lt_succ k⟩ : Fin (k + 1)) < σ.π (Fin.last k) :=
        lt_of_le_of_ne (Fin.zero_le _) (Ne.symm hne)
      have hv_le : σ.v ⟨0, Nat.zero_lt_succ k⟩ ≤ σ.v (σ.π (Fin.last k)) := σ.hmono hlt.le
      have hv_eq : σ.v ⟨0, Nat.zero_lt_succ k⟩ = σ.v (σ.π (Fin.last k)) := by omega
      have hord := σ.hord _ _ hlt hv_eq
      have : (σ.π.symm (σ.π (Fin.last k))).1 = k := by simp [Fin.last]
      rw [this] at hord
      have := (σ.π.symm ⟨0, Nat.zero_lt_succ k⟩).2
      omega
    obtain ⟨q, hqr, hcq⟩ := hdoor ⟨0, Nat.zero_lt_succ k⟩
    have hqlt : q.1 < k + 1 := by
      have := q.2
      have hne : q.1 ≠ k + 1 := fun h => hqr (Fin.ext (h.trans hrn.symm))
      omega
    have hb0 : bary (k + 1) m (vert σ q) ⟨0, Nat.zero_lt_succ (k + 1)⟩ = 0 := by
      unfold bary vert
      simp only [Nat.zero_lt_succ, ↓reduceDIte]
      have hsymm : σ.π.symm ⟨0, Nat.zero_lt_succ k⟩ = Fin.last k := by
        rw [← hπl, Equiv.symm_apply_apply]
      rw [hsymm]
      have hnotlt : ¬ (Fin.last k).1 < q.1 := by simp [Fin.last]; omega
      rw [ite_eq_right hnotlt, add_zero, ← hπl, hv0]
    exact hsp (vert σ q) (vert_mono σ q) (vert_le σ q) ⟨0, Nat.zero_lt_succ (k + 1)⟩ hb0 hcq
  · exfalso
    set a : Fin (k + 1) := σ.π ⟨r.1 - 1, by omega⟩
    set b : Fin (k + 1) := σ.π ⟨r.1, hrn⟩
    have ha_lt : a.1 < k + 1 := a.2
    have hb_lt : b.1 < k + 1 := b.2
    have hba_lt : b.1 < a.1 := hltπ
    have ha_pos : 0 < a.1 := by omega
    let am1 : Fin (k + 1) := ⟨a.1 - 1, by omega⟩
    have hbam1 : b ≤ am1 := Fin.le_def.mpr (by show b.1 ≤ a.1 - 1; omega)
    have ham1a : am1 < a := Fin.lt_def.mpr (by show a.1 - 1 < a.1; omega)
    have hvam1 : σ.v am1 = σ.v a :=
      le_antisymm (σ.hmono ham1a.le) (hveq ▸ σ.hmono hbam1)
    have hord1 : (σ.π.symm a).1 < (σ.π.symm am1).1 := σ.hord am1 a ham1a hvam1
    have hpa : (σ.π.symm a).1 = r.1 - 1 := by simp [a]
    have hpb : (σ.π.symm b).1 = r.1 := by simp [b]
    have hbam1_eq : b = am1 := by
      by_contra hne
      have hlt' : b < am1 := lt_of_le_of_ne hbam1 hne
      have hv' : σ.v b = σ.v am1 := hveq.trans hvam1.symm
      have hord2 := σ.hord b am1 hlt' hv'
      omega
    obtain ⟨q, hqr, hcq⟩ := hdoor a
    have hqne : q.1 ≠ r.1 := fun h => hqr (Fin.ext h)
    have hsymm_am1 : (σ.π.symm am1).1 = r.1 := by rw [← hbam1_eq, hpb]
    have hba : bary (k + 1) m (vert σ q) a.castSucc = 0 := by
      unfold bary
      have h1 : a.1 ≠ 0 := by omega
      simp only [Fin.val_castSucc, h1, ha_lt, ↓reduceDIte]
      have hveq' : vert σ q ⟨a.1, ha_lt⟩ = vert σ q ⟨a.1 - 1, by omega⟩ := by
        have hcast1 : (⟨a.1, ha_lt⟩ : Fin (k + 1)) = a := Fin.ext rfl
        have hcast2 : (⟨a.1 - 1, by omega⟩ : Fin (k + 1)) = am1 := Fin.ext rfl
        rw [hcast1, hcast2]
        unfold vert
        rw [hvam1]
        have hiff : ((σ.π.symm a).1 < q.1) ↔ ((σ.π.symm am1).1 < q.1) := by omega
        simp [hiff]
      rw [hveq', Nat.sub_self]
    exact hsp (vert σ q) (vert_mono σ q) (vert_le σ q) a.castSucc hba hcq

/-- Interior pivot involution on non-boundary facets `(σ, r)` of `KSimplex (k + 1) m`. -/
def pivot {k m : ℕ} (σ : KSimplex (k + 1) m) (r : Fin (k + 2))
    (hnb : ¬ IsBoundaryFacet σ r) : KSimplex (k + 1) m × Fin (k + 2) :=
  if hr0 : r.1 = 0 then
    let a : Fin (k + 1) := σ.π ⟨0, Nat.zero_lt_succ k⟩
    have ha_lt : σ.v a < m - 1 := by
      have h1 := σ.hlt a
      have h2 : σ.v a ≠ m - 1 := fun heq => hnb (Or.inl ⟨hr0, heq⟩)
      omega
    let v' : Fin (k + 1) → ℕ := fun i => if i = a then σ.v i + 1 else σ.v i
    let π' : Equiv.Perm (Fin (k + 1)) := (cycleLeft k).trans σ.π
    have hlt' : ∀ i, v' i < m := by
      intro i; dsimp only [v']; by_cases hi : i = a
      · rw [ite_eq_left hi, hi]; omega
      · rw [ite_eq_right hi]; exact σ.hlt i
    have hmono' : Monotone v' := by
      intro i j hij
      dsimp only [v']
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · have hle := σ.hmono hij
        by_cases hi : i = a <;> by_cases hj : j = a
        · rw [ite_eq_left hi, ite_eq_left hj]; omega
        · rw [ite_eq_left hi, ite_eq_right hj]
          have hne_v : σ.v i ≠ σ.v j := by
            intro heq
            have hord := σ.hord i j hlt heq
            have hsi : (σ.π.symm i).1 = 0 := by rw [hi]; simp [a]
            omega
          omega
        · rw [ite_eq_right hi, ite_eq_left hj]; omega
        · rw [ite_eq_right hi, ite_eq_right hj]; exact hle
    have hord' : ∀ i j : Fin (k + 1), i < j → v' i = v' j →
        (π'.symm j).1 < (π'.symm i).1 := by
      intro i j hij hveq
      have hsymm (x : Fin (k + 1)) :
          (π'.symm x).1 = if 0 < (σ.π.symm x).1 then (σ.π.symm x).1 - 1 else k := by
        change ((cycleLeft k).symm (σ.π.symm x)).1 = _
        simp only [cycleLeft, Equiv.coe_fn_symm_mk]; split_ifs <;> rfl
      rw [hsymm j, hsymm i]
      have hlti := (σ.π.symm i).2
      have hltj := (σ.π.symm j).2
      dsimp only [v'] at hveq
      by_cases hi : i = a <;> by_cases hj : j = a
      · exact absurd (hi.trans hj.symm) hij.ne
      · have hsi : (σ.π.symm i).1 = 0 := by rw [hi]; simp [a]
        have hsj : 0 < (σ.π.symm j).1 := by
          by_contra h0
          have h0val : (σ.π.symm j).1 = 0 := by omega
          have h0' : σ.π.symm j = ⟨0, Nat.zero_lt_succ k⟩ := Fin.ext h0val
          exact hj (show j = a by rw [← Equiv.apply_symm_apply σ.π j, h0'])
        simp only [hsi, lt_self_iff_false, ↓reduceIte, hsj]
        omega
      · rw [ite_eq_right hi, ite_eq_left hj] at hveq
        have := σ.hmono hij.le
        omega
      · rw [ite_eq_right hi, ite_eq_right hj] at hveq
        have hsi : 0 < (σ.π.symm i).1 := by
          by_contra h0
          have h0val : (σ.π.symm i).1 = 0 := by omega
          have h0' : σ.π.symm i = ⟨0, Nat.zero_lt_succ k⟩ := Fin.ext h0val
          exact hi (show i = a by rw [← Equiv.apply_symm_apply σ.π i, h0'])
        have hsj : 0 < (σ.π.symm j).1 := by
          by_contra h0
          have h0val : (σ.π.symm j).1 = 0 := by omega
          have h0' : σ.π.symm j = ⟨0, Nat.zero_lt_succ k⟩ := Fin.ext h0val
          exact hj (show j = a by rw [← Equiv.apply_symm_apply σ.π j, h0'])
        have hord := σ.hord i j hij hveq
        simp only [hsi, hsj, ↓reduceIte]
        omega
    (⟨v', π', hlt', hmono', hord'⟩, Fin.last (k + 1))
  else if hrn : r.1 = k + 1 then
    let a : Fin (k + 1) := σ.π (Fin.last k)
    have ha_pos : 0 < σ.v a := by
      have h2 : σ.v a ≠ 0 := fun heq => hnb (Or.inr (Or.inl ⟨hrn, heq⟩))
      omega
    let v' : Fin (k + 1) → ℕ := fun i => if i = a then σ.v i - 1 else σ.v i
    let π' : Equiv.Perm (Fin (k + 1)) := (cycleLeft k).symm.trans σ.π
    have hlt' : ∀ i, v' i < m := by
      intro i; dsimp only [v']; have := σ.hlt i; split_ifs <;> omega
    have hmono' : Monotone v' := by
      intro i j hij
      dsimp only [v']
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · have hle := σ.hmono hij
        by_cases hi : i = a <;> by_cases hj : j = a
        · rw [ite_eq_left hi, ite_eq_left hj]; omega
        · rw [ite_eq_left hi, ite_eq_right hj]; omega
        · rw [ite_eq_right hi, ite_eq_left hj]
          have hne_v : σ.v i ≠ σ.v j := by
            intro heq
            have hord := σ.hord i j hlt heq
            have h1 : (σ.π.symm j).1 = k := by rw [hj]; simp [a, Fin.last]
            have h2 := (σ.π.symm i).2
            omega
          omega
        · rw [ite_eq_right hi, ite_eq_right hj]; exact hle
    have hord' : ∀ i j : Fin (k + 1), i < j → v' i = v' j →
        (π'.symm j).1 < (π'.symm i).1 := by
      intro i j hij hveq
      have hsymm (x : Fin (k + 1)) :
          (π'.symm x).1 = if (σ.π.symm x).1 < k then (σ.π.symm x).1 + 1 else 0 := by
        change ((cycleLeft k) (σ.π.symm x)).1 = _
        simp only [cycleLeft, Equiv.coe_fn_mk]; split_ifs <;> rfl
      rw [hsymm j, hsymm i]
      have hlti := (σ.π.symm i).2
      have hltj := (σ.π.symm j).2
      dsimp only [v'] at hveq
      by_cases hi : i = a <;> by_cases hj : j = a
      · exact absurd (hi.trans hj.symm) hij.ne
      · rw [ite_eq_left hi, ite_eq_right hj] at hveq
        have := σ.hmono hij.le
        rw [hi] at hveq this
        omega
      · have hsj : (σ.π.symm j).1 = k := by rw [hj]; simp [a, Fin.last]
        have hsi : (σ.π.symm i).1 < k := by
          by_contra hge
          have heq : σ.π.symm i = Fin.last k := Fin.ext (by simp [Fin.last]; omega)
          exact hi (show i = a by rw [← Equiv.apply_symm_apply σ.π i, heq])
        simp only [hsj, lt_self_iff_false, ↓reduceIte, hsi]
        omega
      · rw [ite_eq_right hi, ite_eq_right hj] at hveq
        have hsi : (σ.π.symm i).1 < k := by
          by_contra hge
          have heq : σ.π.symm i = Fin.last k := Fin.ext (by simp [Fin.last]; omega)
          exact hi (show i = a by rw [← Equiv.apply_symm_apply σ.π i, heq])
        have hsj : (σ.π.symm j).1 < k := by
          by_contra hge
          have heq : σ.π.symm j = Fin.last k := Fin.ext (by simp [Fin.last]; omega)
          exact hj (show j = a by rw [← Equiv.apply_symm_apply σ.π j, heq])
        have hord := σ.hord i j hij hveq
        simp only [hsi, hsj, ↓reduceIte]
        omega
    (⟨v', π', hlt', hmono', hord'⟩, 0)
  else
    have hr_pos : 0 < r.1 := by omega
    have hr_lt : r.1 < k + 1 := by have := r.2; omega
    let p₁ : Fin (k + 1) := ⟨r.1 - 1, by omega⟩
    let p₂ : Fin (k + 1) := ⟨r.1, hr_lt⟩
    let π' : Equiv.Perm (Fin (k + 1)) := (Equiv.swap p₁ p₂).trans σ.π
    have hord' : ∀ i j : Fin (k + 1), i < j → σ.v i = σ.v j →
        (π'.symm j).1 < (π'.symm i).1 := by
      intro i j hij hveq
      have hord := σ.hord i j hij hveq
      have hsymm (x : Fin (k + 1)) : π'.symm x = Equiv.swap p₁ p₂ (σ.π.symm x) := rfl
      rw [hsymm j, hsymm i]
      by_cases hjp1 : σ.π.symm j = p₁
      · by_cases hip2 : σ.π.symm i = p₂
        · exfalso
          have hi : i = σ.π p₂ := by rw [← hip2, Equiv.apply_symm_apply]
          have hj : j = σ.π p₁ := by rw [← hjp1, Equiv.apply_symm_apply]
          exact hnb (Or.inr (Or.inr ⟨hr_pos, hr_lt, hi ▸ hj ▸ hij, hi ▸ hj ▸ hveq⟩))
        · have hip1 : σ.π.symm i ≠ p₁ := by
            intro h
            have h1 : (σ.π.symm i).1 = p₁.1 := congrArg Fin.val h
            have h2 : (σ.π.symm j).1 = p₁.1 := congrArg Fin.val hjp1
            omega
          rw [hjp1, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hip1 hip2]
          have h1 : (σ.π.symm i).1 ≠ p₂.1 := fun h => hip2 (Fin.ext h)
          have h2 : (σ.π.symm j).1 = p₁.1 := congrArg Fin.val hjp1
          simp only [p₁, p₂] at h1 h2 ⊢
          omega
      · by_cases hjp2 : σ.π.symm j = p₂
        · have hip1 : σ.π.symm i ≠ p₁ := by
            intro h
            have h1 : (σ.π.symm i).1 = r.1 - 1 := congrArg Fin.val h
            have h2 : (σ.π.symm j).1 = r.1 := congrArg Fin.val hjp2
            omega
          have hip2 : σ.π.symm i ≠ p₂ := fun h => by
            have := congrArg Fin.val h; have := congrArg Fin.val hjp2; omega
          rw [hjp2, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hip1 hip2]
          have h2 : (σ.π.symm j).1 = p₂.1 := congrArg Fin.val hjp2
          simp only [p₁, p₂] at h2 ⊢
          omega
        · rw [Equiv.swap_apply_of_ne_of_ne hjp1 hjp2]
          by_cases hip1 : σ.π.symm i = p₁
          · rw [hip1, Equiv.swap_apply_left]
            have h1 : (σ.π.symm i).1 = p₁.1 := congrArg Fin.val hip1
            simp only [p₁, p₂] at h1 ⊢
            omega
          · by_cases hip2 : σ.π.symm i = p₂
            · rw [hip2, Equiv.swap_apply_right]
              have h1 : (σ.π.symm j).1 ≠ p₁.1 := fun h => hjp1 (Fin.ext h)
              have h2 : (σ.π.symm i).1 = p₂.1 := congrArg Fin.val hip2
              simp only [p₁, p₂] at h1 h2 ⊢
              omega
            · rw [Equiv.swap_apply_of_ne_of_ne hip1 hip2]
              exact hord
    (⟨σ.v, π', σ.hlt, σ.hmono, hord'⟩, r)

theorem pivot_preserves_door {k m : ℕ} {c : (Fin (k + 1) → ℕ) → Fin (k + 2)}
    (σ : KSimplex (k + 1) m) (r : Fin (k + 2)) (hnb : ¬ IsBoundaryFacet σ r)
    (hdoor : IsDoor c σ r) :
    IsDoor c (pivot σ r hnb).1 (pivot σ r hnb).2 := by
  by_cases hr0 : r.1 = 0
  · intro j
    obtain ⟨q, hqr, hcq⟩ := hdoor j
    have hq_pos : 0 < q.1 := by
      have : q.1 ≠ 0 := fun h => hqr (Fin.ext (h.trans hr0.symm))
      omega
    have hq_lt := q.2
    let q' : Fin (k + 2) := ⟨q.1 - 1, by omega⟩
    have hq'_ne : q' ≠ (pivot σ r hnb).2 := by
      simp only [pivot, hr0, ↓reduceDIte]
      intro h
      have := congrArg Fin.val h
      simp [q', Fin.last] at this
      omega
    refine ⟨q', hq'_ne, ?_⟩
    have hveq : vert (pivot σ r hnb).1 q' = vert σ q := by
      ext i
      unfold pivot vert
      simp only [hr0, ↓reduceDIte]
      change (if i = σ.π ⟨0, Nat.zero_lt_succ k⟩ then σ.v i + 1 else σ.v i) +
        (if ((cycleLeft k).symm (σ.π.symm i)).1 < q.1 - 1 then 1 else 0) =
        σ.v i + if (σ.π.symm i).1 < q.1 then 1 else 0
      by_cases hi : i = σ.π ⟨0, Nat.zero_lt_succ k⟩
      · have hsi : (σ.π.symm i).1 = 0 := by rw [hi]; simp
        have hleft : ((cycleLeft k).symm (σ.π.symm i)).1 = k := by
          simp only [cycleLeft, Equiv.coe_fn_symm_mk, hsi, lt_self_iff_false, ↓reduceDIte]
        rw [ite_eq_left hi, hleft, hsi, ite_eq_right (by omega : ¬ k < q.1 - 1),
          ite_eq_left hq_pos]
      · have hsi : 0 < (σ.π.symm i).1 := by
          by_contra h0
          have h0val : (σ.π.symm i).1 = 0 := by omega
          have h0' : σ.π.symm i = ⟨0, Nat.zero_lt_succ k⟩ := Fin.ext h0val
          exact hi (by rw [← Equiv.apply_symm_apply σ.π i, h0'])
        have hleft : ((cycleLeft k).symm (σ.π.symm i)).1 = (σ.π.symm i).1 - 1 := by
          simp only [cycleLeft, Equiv.coe_fn_symm_mk, hsi, ↓reduceDIte]
        rw [ite_eq_right hi, hleft]
        have hiff : ((σ.π.symm i).1 - 1 < q.1 - 1) ↔ ((σ.π.symm i).1 < q.1) := by omega
        simp [hiff]
    rw [hveq]
    exact hcq
  · by_cases hrn : r.1 = k + 1
    · intro j
      obtain ⟨q, hqr, hcq⟩ := hdoor j
      have hq_lt : q.1 < k + 1 := by
        have := q.2
        have : q.1 ≠ k + 1 := fun h => hqr (Fin.ext (h.trans hrn.symm))
        omega
      let q' : Fin (k + 2) := ⟨q.1 + 1, by omega⟩
      have hq'_ne : q' ≠ (pivot σ r hnb).2 := by
        simp only [pivot, hr0, ↓reduceDIte]
        simp only [hrn, ↓reduceDIte]
        intro h
        have := congrArg Fin.val h
        simp [q'] at this
      refine ⟨q', hq'_ne, ?_⟩
      have hveq : vert (pivot σ r hnb).1 q' = vert σ q := by
        ext i
        unfold pivot vert
        simp only [hr0, ↓reduceDIte]
        simp only [hrn, ↓reduceDIte]
        change (if i = σ.π (Fin.last k) then σ.v i - 1 else σ.v i) +
          (if ((cycleLeft k) (σ.π.symm i)).1 < q.1 + 1 then 1 else 0) =
          σ.v i + if (σ.π.symm i).1 < q.1 then 1 else 0
        have hlti := (σ.π.symm i).2
        by_cases hi : i = σ.π (Fin.last k)
        · have hsi : (σ.π.symm i).1 = k := by rw [hi]; simp [Fin.last]
          have ha_pos : 0 < σ.v i := by
            rw [hi]
            have h2 : σ.v (σ.π (Fin.last k)) ≠ 0 :=
              fun heq => hnb (Or.inr (Or.inl ⟨hrn, heq⟩))
            omega
          have hleft : ((cycleLeft k) (σ.π.symm i)).1 = 0 := by
            simp only [cycleLeft, Equiv.coe_fn_mk, hsi, lt_self_iff_false, ↓reduceDIte]
          rw [ite_eq_left hi, hleft, hsi, ite_eq_left (by omega : 0 < q.1 + 1),
            ite_eq_right (by omega : ¬ k < q.1)]
          omega
        · have hsi : (σ.π.symm i).1 < k := by
            by_contra hge
            have heq : σ.π.symm i = Fin.last k := Fin.ext (by simp [Fin.last]; omega)
            exact hi (by rw [← Equiv.apply_symm_apply σ.π i, heq])
          have hleft : ((cycleLeft k) (σ.π.symm i)).1 = (σ.π.symm i).1 + 1 := by
            simp only [cycleLeft, Equiv.coe_fn_mk, hsi, ↓reduceDIte]
          rw [ite_eq_right hi, hleft]
          have hiff : ((σ.π.symm i).1 + 1 < q.1 + 1) ↔ ((σ.π.symm i).1 < q.1) := by omega
          simp [hiff]
      rw [hveq]
      exact hcq
    · intro j
      obtain ⟨q, hqr, hcq⟩ := hdoor j
      have hq'_ne : q ≠ (pivot σ r hnb).2 := by
        simpa [pivot, hr0, hrn] using hqr
      refine ⟨q, hq'_ne, ?_⟩
      have hveq : vert (pivot σ r hnb).1 q = vert σ q := by
        ext i
        unfold pivot vert
        simp only [hr0, hrn, ↓reduceDIte]
        have hqne : q.1 ≠ r.1 := fun h => hqr (Fin.ext h)
        have hr_lt : r.1 < k + 1 := by have := r.2; omega
        change σ.v i + (if (Equiv.swap (⟨r.1 - 1, by omega⟩ : Fin (k + 1)) ⟨r.1, hr_lt⟩
          (σ.π.symm i)).1 < q.1 then 1 else 0) = σ.v i + if (σ.π.symm i).1 < q.1 then 1 else 0
        congr 1
        by_cases h1 : σ.π.symm i = ⟨r.1 - 1, by omega⟩
        · rw [h1, Equiv.swap_apply_left]
          have hiff : (r.1 < q.1) ↔ (r.1 - 1 < q.1) := by omega
          simp [hiff]
        · by_cases h2 : σ.π.symm i = ⟨r.1, hr_lt⟩
          · rw [h2, Equiv.swap_apply_right]
            have hiff : (r.1 - 1 < q.1) ↔ (r.1 < q.1) := by omega
            simp [hiff]
          · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
      rw [hveq]
      exact hcq

theorem pivot_not_boundary {k m : ℕ} (σ : KSimplex (k + 1) m) (r : Fin (k + 2))
    (hnb : ¬ IsBoundaryFacet σ r) :
    ¬ IsBoundaryFacet (pivot σ r hnb).1 (pivot σ r hnb).2 := by
  by_cases hr0 : r.1 = 0
  · simp only [pivot, hr0, ↓reduceDIte]
    intro hbdy
    rcases hbdy with ⟨h0, _⟩ | ⟨_, hv0⟩ | ⟨_, hlt, _, _⟩
    · simp [Fin.last] at h0
    · dsimp only at hv0
      have hπ : ((cycleLeft k).trans σ.π) (Fin.last k) = σ.π ⟨0, Nat.zero_lt_succ k⟩ := by
        simp [cycleLeft, Fin.last]
      rw [hπ] at hv0
      simp at hv0
    · simp [Fin.last] at hlt
  · by_cases hrn : r.1 = k + 1
    · simp only [pivot, hr0, ↓reduceDIte]
      simp only [hrn, ↓reduceDIte]
      intro hbdy
      rcases hbdy with ⟨_, hvm⟩ | ⟨hl, _⟩ | ⟨h0, _, _, _⟩
      · have hπ : ((cycleLeft k).symm.trans σ.π) ⟨0, Nat.zero_lt_succ k⟩ = σ.π (Fin.last k) := by
          simp only [Equiv.trans_apply]
          congr 1
        rw [hπ] at hvm
        change (if σ.π (Fin.last k) = σ.π (Fin.last k) then σ.v (σ.π (Fin.last k)) - 1
          else σ.v (σ.π (Fin.last k))) = m - 1 at hvm
        rw [ite_eq_left rfl] at hvm
        have := σ.hlt (σ.π (Fin.last k))
        have h2 : σ.v (σ.π (Fin.last k)) ≠ 0 :=
          fun heq => hnb (Or.inr (Or.inl ⟨hrn, heq⟩))
        omega
      · simp at hl
      · simp at h0
    · simp only [pivot, hr0, hrn, ↓reduceDIte]
      intro hbdy
      rcases hbdy with ⟨h0, _⟩ | ⟨hl, _⟩ | ⟨hr_pos, hr_lt, hltπ, hveq⟩
      · exact hr0 h0
      · exact hrn hl
      · dsimp only at hltπ hveq
        have h1 : ((Equiv.swap (⟨r.1 - 1, by omega⟩ : Fin (k + 1)) ⟨r.1, hr_lt⟩).trans σ.π)
            ⟨r.1, hr_lt⟩ = σ.π ⟨r.1 - 1, by omega⟩ := by
          simp [Equiv.swap_apply_right]
        have h2 : ((Equiv.swap (⟨r.1 - 1, by omega⟩ : Fin (k + 1)) ⟨r.1, hr_lt⟩).trans σ.π)
            ⟨r.1 - 1, by omega⟩ = σ.π ⟨r.1, hr_lt⟩ := by
          simp [Equiv.swap_apply_left]
        rw [h1, h2] at hltπ hveq
        have hord := σ.hord _ _ hltπ hveq
        simp at hord
        omega

theorem pivot_involution {k m : ℕ} (σ : KSimplex (k + 1) m) (r : Fin (k + 2))
    (hnb : ¬ IsBoundaryFacet σ r) :
    pivot (pivot σ r hnb).1 (pivot σ r hnb).2 (pivot_not_boundary σ r hnb) = (σ, r) := by
  by_cases hr0 : r.1 = 0
  · have hr_eq : r = 0 := Fin.ext hr0
    subst hr_eq
    have hlast : (cycleLeft k) (Fin.last k) = ⟨0, Nat.zero_lt_succ k⟩ := by
      ext; simp [cycleLeft, Fin.last]
    ext : 1
    · ext i
      · simp only [pivot, Fin.val_zero, ↓reduceDIte, Fin.val_last, Nat.add_eq_zero_iff,
          one_ne_zero, and_false, Equiv.trans_apply, hlast]
        split_ifs <;> omega
      · simp only [pivot, Fin.val_zero, ↓reduceDIte, Fin.val_last, Nat.add_eq_zero_iff,
          one_ne_zero, and_false, Equiv.trans_apply]
        exact congrArg (fun x => (σ.π x).1) ((cycleLeft k).apply_symm_apply i)
    · simp [pivot]
  · by_cases hrn : r.1 = k + 1
    · have hr_eq : r = Fin.last (k + 1) := Fin.ext (by simp [Fin.last, hrn])
      subst hr_eq
      have hzero : (cycleLeft k).symm ⟨0, Nat.zero_lt_succ k⟩ = Fin.last k := by
        ext; simp [cycleLeft, Fin.last]
      have ha_pos : 0 < σ.v (σ.π (Fin.last k)) := by
        have h2 : σ.v (σ.π (Fin.last k)) ≠ 0 :=
          fun heq => hnb (Or.inr (Or.inl ⟨by simp [Fin.last], heq⟩))
        omega
      ext : 1
      · ext i
        · simp only [pivot, Fin.val_last, Nat.add_eq_zero_iff, one_ne_zero, and_false,
            ↓reduceDIte, Fin.val_zero, Equiv.trans_apply, hzero]
          by_cases hi : i = σ.π (Fin.last k)
          · rw [ite_eq_left hi, ite_eq_left hi, hi]; omega
          · rw [ite_eq_right hi, ite_eq_right hi]
        · simp only [pivot, Fin.val_last, Nat.add_eq_zero_iff, one_ne_zero, and_false,
            ↓reduceDIte, Fin.val_zero, Equiv.trans_apply]
          exact congrArg (fun x => (σ.π x).1) ((cycleLeft k).symm_apply_apply i)
      · simp [pivot]
    · ext : 1
      · ext i
        · simp [pivot, hr0, hrn]
        · simp only [pivot, hr0, hrn, ↓reduceDIte, Equiv.trans_apply, Equiv.swap_apply_self]
      · simp [pivot, hr0, hrn]

theorem pivot_ne_self {k m : ℕ} (σ : KSimplex (k + 1) m) (r : Fin (k + 2))
    (hnb : ¬ IsBoundaryFacet σ r) :
    pivot σ r hnb ≠ (σ, r) := by
  intro heq
  unfold pivot at heq
  split_ifs at heq with hr0 hrn
  · have := congrArg (fun p => p.2.1) heq
    simp [Fin.last] at this
    omega
  · have := congrArg (fun p => p.2.1) heq
    simp at this
    omega
  · have hπ := congrArg (fun p => p.1.π ⟨r.1, by have := r.2; omega⟩) heq
    dsimp only [Equiv.trans_apply] at hπ
    rw [Equiv.swap_apply_right] at hπ
    have hidx := σ.π.injective hπ
    have := congrArg Fin.val hidx
    dsimp only at this
    omega

open Classical in
/-- **Sperner's lemma (oddness):** for every `n`, every `m > 0`, and every Sperner coloring `c`
of the monotone grid `0 ≤ y₀ ≤ ⋯ ≤ y_{n-1} ≤ m`, the number of rainbow Kuhn `n`-simplices is
odd. -/
theorem sperner_odd (n : ℕ) : ∀ (m : ℕ), 0 < m →
    ∀ (c : (Fin n → ℕ) → Fin (n + 1)), IsSperner n m c →
      (Finset.univ.filter (fun σ : KSimplex n m => IsRainbow c σ)).card % 2 = 1 := by
  induction n with
  | zero =>
    intro m _ c _
    let σ₀ : KSimplex 0 m :=
      ⟨Fin.elim0, Equiv.refl _, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
    have huniq : Finset.univ.filter (fun σ : KSimplex 0 m => IsRainbow c σ) = {σ₀} := by
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro _; ext i <;> exact i.elim0
      · rintro rfl j
        exact ⟨0, Fin.ext (by have := (c (vert σ₀ 0)).2; have := j.2; omega)⟩
    rw [huniq]; simp
  | succ k ih =>
    intro m hm c hsp
    -- Step 1: rainbow count ≡ total door count (mod 2)
    let allDoors : Finset (KSimplex (k + 1) m × Fin (k + 2)) :=
      Finset.univ.filter (fun p => IsDoor c p.1 p.2)
    have hmod_doors : (Finset.univ.filter (fun σ : KSimplex (k + 1) m => IsRainbow c σ)).card % 2 =
        allDoors.card % 2 := by
      have hcard_doors : allDoors.card =
          ∑ σ : KSimplex (k + 1) m,
            (Finset.univ.filter (fun r : Fin (k + 2) => IsDoor c σ r)).card := by
        rw [Finset.card_filter, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Finset.card_filter]
      have hcard_rain :
          (Finset.univ.filter (fun σ : KSimplex (k + 1) m => IsRainbow c σ)).card =
          ∑ σ : KSimplex (k + 1) m, if IsRainbow c σ then 1 else 0 := by
        rw [Finset.card_filter]
      rw [hcard_rain, hcard_doors, Finset.sum_nat_mod, eq_comm, Finset.sum_nat_mod, eq_comm]
      congr 1
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [simplex_door_parity c σ]
      split_ifs <;> rfl
    -- Step 2: interior doors have even cardinality via the fixed-point-free involution `pivot`
    let intDoors : Finset (KSimplex (k + 1) m × Fin (k + 2)) :=
      allDoors.filter (fun p => ¬ IsBoundaryFacet p.1 p.2)
    let bdyDoors : Finset (KSimplex (k + 1) m × Fin (k + 2)) :=
      allDoors.filter (fun p => IsBoundaryFacet p.1 p.2)
    have hsplit : allDoors.card = intDoors.card + bdyDoors.card := by
      simp only [intDoors, bdyDoors, Finset.card_filter, ← Finset.sum_add_distrib]
      symm
      calc ∑ x ∈ allDoors, ((if ¬ IsBoundaryFacet x.1 x.2 then 1 else 0) +
              if IsBoundaryFacet x.1 x.2 then 1 else 0)
          = ∑ _x ∈ allDoors, 1 := Finset.sum_congr rfl fun x _ => by split_ifs <;> omega
        _ = allDoors.card := by simp
    have hint_even : Even intDoors.card := by
      let α := { p : KSimplex (k + 1) m × Fin (k + 2) // p ∈ intDoors }
      have hcard_eq : intDoors.card = Fintype.card α := by simp [α]
      rw [hcard_eq]
      let f : α → α := fun x =>
        have hmem := Finset.mem_filter.mp x.2
        have hdoor := (Finset.mem_filter.mp hmem.1).2
        have hnb := hmem.2
        ⟨pivot x.1.1 x.1.2 hnb, Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, pivot_preserves_door x.1.1 x.1.2 hnb hdoor⟩,
            pivot_not_boundary x.1.1 x.1.2 hnb⟩⟩
      refine card_even_of_involution f (fun x => Subtype.ext ?_) (fun x h => ?_)
      · exact pivot_involution x.1.1 x.1.2 (Finset.mem_filter.mp x.2).2
      · exact pivot_ne_self x.1.1 x.1.2 (Finset.mem_filter.mp x.2).2 (congrArg Subtype.val h)
    -- Step 3: boundary doors biject with rainbow `k`-simplices on the face `y_k = m`
    let extY : (Fin k → ℕ) → (Fin (k + 1) → ℕ) := fun y => Fin.lastCases m y
    let c' : (Fin k → ℕ) → Fin (k + 1) := fun y =>
      let col := c (extY y)
      if h : col.1 < k + 1 then ⟨col.1, h⟩ else 0
    have hext_mono : ∀ y : Fin k → ℕ, Monotone y → (∀ i, y i ≤ m) → Monotone (extY y) := by
      intro y hmy hley a b hab
      cases a using Fin.lastCases with
      | last =>
        have hb : b = Fin.last k := le_antisymm (Fin.le_last b) hab
        subst hb; exact le_rfl
      | cast a' =>
        cases b using Fin.lastCases with
        | last => simpa [extY] using hley a'
        | cast b' => simpa [extY] using hmy (Fin.castSucc_le_castSucc_iff.mp hab)
    have hext_le : ∀ y : Fin k → ℕ, (∀ i, y i ≤ m) → ∀ i, extY y i ≤ m := by
      intro y hley i
      cases i using Fin.lastCases with
      | last => simp [extY]
      | cast i' => simpa [extY] using hley i'
    have hcol_lt : ∀ y : Fin k → ℕ, Monotone y → (∀ i, y i ≤ m) →
        (c (extY y)).1 < k + 1 := by
      intro y hmy hley
      have hbl : bary (k + 1) m (extY y) (Fin.last (k + 1)) = 0 := by
        unfold bary
        have h1 : (Fin.last (k + 1)).1 ≠ 0 := by simp
        have h2 : ¬ (Fin.last (k + 1)).1 < k + 1 := by simp
        simp only [h1, h2, ↓reduceDIte]
        have heq : (⟨k + 1 - 1, by omega⟩ : Fin (k + 1)) = Fin.last k :=
          Fin.ext (by simp [Fin.last])
        rw [heq]; simp [extY]
      have hne := hsp (extY y) (hext_mono y hmy hley) (hext_le y hley) (Fin.last (k + 1)) hbl
      have hlt := (c (extY y)).2
      have hne' : (c (extY y)).1 ≠ k + 1 := fun h => hne (Fin.ext h)
      omega
    have hsp' : IsSperner k m c' := by
      intro y hmy hley j hbj
      have hclt := hcol_lt y hmy hley
      have hbj' : bary (k + 1) m (extY y) j.castSucc = 0 := by
        unfold bary at hbj ⊢
        by_cases hj0 : j.1 = 0
        · simp only [Fin.val_castSucc, hj0, ↓reduceDIte, Nat.zero_lt_succ]
          simp only [hj0, ↓reduceDIte] at hbj
          by_cases hk : 0 < k
          · simp only [hk, ↓reduceDIte] at hbj
            have h0 : (⟨0, Nat.zero_lt_succ k⟩ : Fin (k + 1)) = (⟨0, hk⟩ : Fin k).castSucc := rfl
            change Fin.lastCases m y (⟨0, hk⟩ : Fin k).castSucc = 0
            rw [Fin.lastCases_castSucc]
            exact hbj
          · simp only [hk, ↓reduceDIte] at hbj
            omega
        · simp only [Fin.val_castSucc, hj0, ↓reduceDIte]
          simp only [hj0, ↓reduceDIte] at hbj
          have hjlt : j.1 < k + 1 := j.2
          simp only [hjlt, ↓reduceDIte]
          by_cases hjk : j.1 < k
          · simp only [hjk, ↓reduceDIte] at hbj
            have h1 : (⟨j.1, hjlt⟩ : Fin (k + 1)) = (⟨j.1, hjk⟩ : Fin k).castSucc := rfl
            have h2 : (⟨j.1 - 1, by omega⟩ : Fin (k + 1)) =
                (⟨j.1 - 1, by omega⟩ : Fin k).castSucc := rfl
            change extY y ⟨j.1, hjlt⟩ - extY y ⟨j.1 - 1, by omega⟩ = 0
            rw [h1, h2]
            change Fin.lastCases m y (⟨j.1, hjk⟩ : Fin k).castSucc -
              Fin.lastCases m y (⟨j.1 - 1, by omega⟩ : Fin k).castSucc = 0
            rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc]
            exact hbj
          · simp only [hjk, ↓reduceDIte] at hbj
            have hjeq : j.1 = k := by omega
            have h1 : (⟨j.1, hjlt⟩ : Fin (k + 1)) = Fin.last k :=
              Fin.ext (by simp [Fin.last, hjeq])
            have h2 : (⟨j.1 - 1, by omega⟩ : Fin (k + 1)) =
                (⟨k - 1, by omega⟩ : Fin k).castSucc := Fin.ext (by simp [hjeq])
            change extY y ⟨j.1, hjlt⟩ - extY y ⟨j.1 - 1, by omega⟩ = 0
            rw [h1, h2]
            change Fin.lastCases m y (Fin.last k) -
              Fin.lastCases m y (⟨k - 1, by omega⟩ : Fin k).castSucc = 0
            rw [Fin.lastCases_last, Fin.lastCases_castSucc]
            exact hbj
      have hne := hsp (extY y) (hext_mono y hmy hley) (hext_le y hley) j.castSucc hbj'
      intro heq
      apply hne
      apply Fin.ext
      have := congrArg Fin.val heq
      simp only [c', hclt, ↓reduceDIte] at this
      simpa using this
    let liftPerm (τ : Equiv.Perm (Fin k)) : Equiv.Perm (Fin (k + 1)) :=
      { toFun := Fin.cases (Fin.last k) (fun i => (τ i).castSucc)
        invFun := Fin.lastCases 0 (fun i => (τ.symm i).succ)
        left_inv := fun i => by cases i using Fin.cases <;> simp
        right_inv := fun i => by cases i using Fin.lastCases <;> simp }
    let liftSimp (σ : KSimplex k m) : KSimplex (k + 1) m :=
      { v := Fin.lastCases (m - 1) σ.v
        π := liftPerm σ.π
        hlt := fun i => by
          cases i using Fin.lastCases with
          | last => simp; omega
          | cast i' => simpa using σ.hlt i'
        hmono := fun a b hab => by
          cases a using Fin.lastCases with
          | last =>
            have hb : b = Fin.last k := le_antisymm (Fin.le_last b) hab
            subst hb; exact le_rfl
          | cast a' =>
            cases b using Fin.lastCases with
            | last => have := σ.hlt a'; simp; omega
            | cast b' => simpa using σ.hmono (Fin.castSucc_le_castSucc_iff.mp hab)
        hord := fun a b hab hveq => by
          cases a using Fin.lastCases with
          | last => exact absurd hab (not_lt.mpr (Fin.le_last b))
          | cast a' =>
            cases b using Fin.lastCases with
            | last => simp [liftPerm]
            | cast b' =>
              simp only [liftPerm, Equiv.coe_fn_symm_mk, Fin.lastCases_castSucc, Fin.val_succ]
              have hlt' : a' < b' := Fin.castSucc_lt_castSucc_iff.mp hab
              have hveq' : σ.v a' = σ.v b' := by simpa using hveq
              have := σ.hord a' b' hlt' hveq'
              omega }
    have hlift_vert (σ : KSimplex k m) (q : Fin (k + 1)) :
        vert (liftSimp σ) q.succ = extY (vert σ q) := by
      ext i
      cases i using Fin.lastCases with
      | last =>
        unfold vert
        simp only [liftSimp, liftPerm, extY, Fin.lastCases_last, Equiv.coe_fn_symm_mk,
          Fin.val_zero, Fin.val_succ, Nat.zero_lt_succ, ↓reduceIte]
        omega
      | cast i' =>
        unfold vert
        simp only [liftSimp, liftPerm, extY, Fin.lastCases_castSucc, Equiv.coe_fn_symm_mk,
          Fin.val_succ, add_lt_add_iff_right]
    have hbdy_card : bdyDoors.card =
        (Finset.univ.filter (fun σ : KSimplex k m => IsRainbow c' σ)).card := by
      symm
      refine Finset.card_bij (fun σ _ => (liftSimp σ, (0 : Fin (k + 2)))) ?_ ?_ ?_
      · intro σ hσ
        have hrain := (Finset.mem_filter.mp hσ).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · intro j
          obtain ⟨q, hq⟩ := hrain j
          refine ⟨q.succ, Fin.succ_ne_zero q, ?_⟩
          rw [hlift_vert σ q]
          have hclt := hcol_lt (vert σ q) (vert_mono σ q) (vert_le σ q)
          apply Fin.ext
          have := congrArg Fin.val hq
          simp only [c', hclt, ↓reduceDIte] at this
          simpa using this
        · exact Or.inl ⟨rfl, by simp [liftSimp, liftPerm]⟩
      · intro σ₁ _ σ₂ _ heq
        have hs := congrArg Prod.fst heq
        ext i
        · have hv := congrArg (fun s => s.v i.castSucc) hs
          simpa [liftSimp] using hv
        · have hπ := congrArg (fun s => (s.π i.succ).1) hs
          simpa [liftSimp, liftPerm] using hπ
      · intro p hp
        have hmem := Finset.mem_filter.mp hp
        have hdoor := (Finset.mem_filter.mp hmem.1).2
        have hbdy := hmem.2
        obtain ⟨hr0, hπ0, hvm⟩ := boundary_door_is_last_face hsp hdoor hbdy
        let v₀ : Fin k → ℕ := fun i => p.1.v i.castSucc
        have hπ_succ (i : Fin k) : (p.1.π i.succ).1 < k := by
          have hne : p.1.π i.succ ≠ Fin.last k := by
            rw [← hπ0]
            exact fun h => Fin.succ_ne_zero i (p.1.π.injective h)
          have hlt := (p.1.π i.succ).2
          have hne' : (p.1.π i.succ).1 ≠ k := fun h => hne (Fin.ext h)
          omega
        have hπ_symm_pos (i : Fin k) : 0 < (p.1.π.symm i.castSucc).1 := by
          by_contra h0
          have h0val : (p.1.π.symm i.castSucc).1 = 0 := by omega
          have heq0 : p.1.π.symm i.castSucc = ⟨0, Nat.zero_lt_succ k⟩ := Fin.ext h0val
          have hlast : i.castSucc = Fin.last k := by
            rw [← hπ0, ← heq0, Equiv.apply_symm_apply]
          have hval := congrArg Fin.val hlast
          have hilt := i.2
          simp [Fin.last] at hval
          omega
        let π₀ : Equiv.Perm (Fin k) :=
          { toFun := fun i => ⟨(p.1.π i.succ).1, hπ_succ i⟩
            invFun := fun i => ⟨(p.1.π.symm i.castSucc).1 - 1,
              by have := (p.1.π.symm i.castSucc).2; have := hπ_symm_pos i; omega⟩
            left_inv := fun i => by
              ext
              dsimp only
              have hcast : (⟨(p.1.π i.succ).1, hπ_succ i⟩ : Fin k).castSucc = p.1.π i.succ :=
                Fin.ext rfl
              rw [hcast, Equiv.symm_apply_apply]; simp
            right_inv := fun i => by
              ext
              dsimp only
              have hpos := hπ_symm_pos i
              have hsucc : (⟨(p.1.π.symm i.castSucc).1 - 1,
                  by have := (p.1.π.symm i.castSucc).2; omega⟩ : Fin k).succ =
                  p.1.π.symm i.castSucc := Fin.ext (by simp; omega)
              rw [hsucc, Equiv.apply_symm_apply]; rfl }
        let σ₀ : KSimplex k m :=
          { v := v₀
            π := π₀
            hlt := fun i => p.1.hlt i.castSucc
            hmono := fun a b hab => p.1.hmono (Fin.castSucc_le_castSucc_iff.mpr hab)
            hord := fun a b hab hveq => by
              have hord := p.1.hord a.castSucc b.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hab) hveq
              have ha := hπ_symm_pos a
              have hb := hπ_symm_pos b
              change (p.1.π.symm b.castSucc).1 - 1 < (p.1.π.symm a.castSucc).1 - 1
              omega }
        have hlift_simp : liftSimp σ₀ = p.1 := by
          ext i
          · cases i using Fin.lastCases with
            | last => simp [liftSimp, hvm]
            | cast i' => simp [liftSimp, σ₀, v₀]
          · cases i using Fin.cases with
            | zero =>
              have := congrArg Fin.val hπ0.symm
              simpa [liftSimp, liftPerm] using this
            | succ i' => simp [liftSimp, liftPerm, σ₀, π₀]
        have hlift_eq : (liftSimp σ₀, (0 : Fin (k + 2))) = p := Prod.ext hlift_simp hr0.symm
        refine ⟨σ₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hlift_eq⟩
        intro j
        obtain ⟨q, hq0, hcq⟩ := hdoor j
        have hqne0 : q ≠ 0 := by rwa [← hr0]
        obtain ⟨q', rfl⟩ := Fin.eq_succ_of_ne_zero hqne0
        refine ⟨q', ?_⟩
        have hveq : extY (vert σ₀ q') = vert p.1 q'.succ := by
          rw [← hlift_vert σ₀ q', hlift_simp]
        have hclt := hcol_lt (vert σ₀ q') (vert_mono σ₀ q') (vert_le σ₀ q')
        apply Fin.ext
        simp only [c', hclt, ↓reduceDIte]
        rw [hveq, hcq]; rfl
    have hih := ih m hm c' hsp'
    obtain ⟨t, ht⟩ := hint_even
    rw [hmod_doors, hsplit, ht, hbdy_card]
    omega

/-- **Sperner's lemma (existence):** every Sperner coloring of `Δ_n(m)` (`m > 0`) admits a
rainbow Kuhn `n`-simplex. -/
theorem sperner_exists (n m : ℕ) (hm : 0 < m)
    (c : (Fin n → ℕ) → Fin (n + 1)) (hsp : IsSperner n m c) :
    ∃ σ : KSimplex n m, IsRainbow c σ := by
  classical
  have hodd := sperner_odd n m hm c hsp
  have hpos : 0 < (Finset.univ.filter (fun σ : KSimplex n m => IsRainbow c σ)).card := by omega
  obtain ⟨σ, hσ⟩ := Finset.card_pos.mp hpos
  exact ⟨σ, (Finset.mem_filter.mp hσ).2⟩

/-! ### Part 3: Brouwer's fixed-point theorem on the standard simplex -/

/-- The standard `n`-simplex `{x : Fin (n + 1) → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}`. -/
def Simplex (n : ℕ) : Set (Fin (n + 1) → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}

theorem isCompact_simplex (n : ℕ) : IsCompact (Simplex n) := by
  have hsub : Simplex n ⊆ Set.pi Set.univ (fun _ : Fin (n + 1) => Set.Icc (0 : ℝ) 1) := by
    intro x hx i _
    refine ⟨hx.1 i, ?_⟩
    calc x i ≤ ∑ j : Fin (n + 1), x j :=
          Finset.single_le_sum (fun j _ => hx.1 j) (Finset.mem_univ i)
      _ = 1 := hx.2
  have hcl : IsClosed (Simplex n) := by
    have h1 : IsClosed {x : Fin (n + 1) → ℝ | ∀ i, 0 ≤ x i} := by
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    have h2 : IsClosed {x : Fin (n + 1) → ℝ | ∑ i, x i = 1} :=
      isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
    exact h1.inter h2
  exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hcl hsub

/-- Real barycentric point in `Simplex n` corresponding to a monotone grid point `y` (`≤ m`). -/
noncomputable def gridPt (n m : ℕ) (y : Fin n → ℕ) : Fin (n + 1) → ℝ :=
  fun j => (bary n m y j : ℝ) / (m : ℝ)

theorem gridPt_mem_simplex {n m : ℕ} (hm : 0 < m) (y : Fin n → ℕ)
    (hmono : Monotone y) (hle : ∀ i, y i ≤ m) : gridPt n m y ∈ Simplex n := by
  refine ⟨fun j => by unfold gridPt; positivity, ?_⟩
  unfold gridPt
  rw [← Finset.sum_div, ← Nat.cast_sum, sum_bary n m y hmono hle]
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  exact div_self hm'

theorem gridPt_dist_le {n m : ℕ} (hm : 0 < m) (σ : KSimplex n m) (k₁ k₂ : Fin (n + 1)) :
    dist (gridPt n m (vert σ k₁)) (gridPt n m (vert σ k₂)) ≤ 2 / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [dist_pi_le_iff (by positivity)]
  intro j
  rw [Real.dist_eq]
  unfold gridPt
  rw [← sub_div, abs_div, abs_of_pos hm_pos]
  refine (div_le_div_iff_of_pos_right hm_pos).mpr ?_
  have hstep (i : Fin n) : |(vert σ k₁ i : ℝ) - (vert σ k₂ i : ℝ)| ≤ 1 := by
    unfold vert
    push_cast
    split_ifs <;> norm_num
  unfold bary
  split_ifs with hj0 hn hjn
  · exact (hstep ⟨0, hn⟩).trans (by norm_num)
  · norm_num
  · have h1 := vert_mono σ k₁ (show (⟨j.1 - 1, by omega⟩ : Fin n) ≤ ⟨j.1, hjn⟩ by
      exact Fin.mk_le_mk.mpr (by omega))
    have h2 := vert_mono σ k₂ (show (⟨j.1 - 1, by omega⟩ : Fin n) ≤ ⟨j.1, hjn⟩ by
      exact Fin.mk_le_mk.mpr (by omega))
    rw [Nat.cast_sub h1, Nat.cast_sub h2]
    have ha := hstep ⟨j.1, hjn⟩
    have hb := hstep ⟨j.1 - 1, by omega⟩
    have hrew : (vert σ k₁ ⟨j.1, hjn⟩ : ℝ) - vert σ k₁ ⟨j.1 - 1, by omega⟩ -
        (vert σ k₂ ⟨j.1, hjn⟩ - vert σ k₂ ⟨j.1 - 1, by omega⟩) =
        (vert σ k₁ ⟨j.1, hjn⟩ - vert σ k₂ ⟨j.1, hjn⟩) -
        (vert σ k₁ ⟨j.1 - 1, by omega⟩ - vert σ k₂ ⟨j.1 - 1, by omega⟩) := by ring
    rw [hrew]
    exact (abs_sub _ _).trans (by linarith)
  · have h1 := vert_le σ k₁ ⟨n - 1, by omega⟩
    have h2 := vert_le σ k₂ ⟨n - 1, by omega⟩
    rw [Nat.cast_sub h1, Nat.cast_sub h2]
    have hb := hstep ⟨n - 1, by omega⟩
    have hrew : (m : ℝ) - vert σ k₁ ⟨n - 1, by omega⟩ - (m - vert σ k₂ ⟨n - 1, by omega⟩) =
        -(vert σ k₁ ⟨n - 1, by omega⟩ - vert σ k₂ ⟨n - 1, by omega⟩) := by ring
    rw [hrew, abs_neg]
    exact hb.trans (by norm_num)

/-- **Brouwer's fixed-point theorem on the standard `n`-simplex:** every continuous self-map of
`Simplex n` has a fixed point. -/
theorem brouwer_simplex (n : ℕ) {f : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ)}
    (hf : ContinuousOn f (Simplex n)) (hmaps : MapsTo f (Simplex n) (Simplex n)) :
    ∃ x ∈ Simplex n, f x = x := by
  classical
  by_contra hnofix
  push Not at hnofix
  have hseq : ∀ m : ℕ, ∃ x ∈ Simplex n,
      ∀ j : Fin (n + 1), ∃ y ∈ Simplex n, dist y x ≤ 2 / ((m + 1 : ℕ) : ℝ) ∧ f y j < y j := by
    intro m
    let M : ℕ := m + 1
    have hM : 0 < M := Nat.succ_pos m
    have hex_lt (x : Fin (n + 1) → ℝ) (hx : x ∈ Simplex n) : ∃ j, f x j < x j := by
      by_contra hall
      push Not at hall
      have heq : f x = x := by
        ext j
        have hsum_eq : ∑ i : Fin (n + 1), (f x i - x i) = 0 := by
          rw [Finset.sum_sub_distrib, (hmaps hx).2, hx.2, sub_self]
        have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin (n + 1))), 0 ≤ f x i - x i :=
          fun i _ => sub_nonneg.mpr (hall i)
        have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum_eq j (Finset.mem_univ j)
        linarith
      exact hnofix x hx heq
    let c : (Fin n → ℕ) → Fin (n + 1) := fun y =>
      if h : Monotone y ∧ ∀ i, y i ≤ M then
        Classical.choose (hex_lt (gridPt n M y) (gridPt_mem_simplex hM y h.1 h.2))
      else 0
    have hsp : IsSperner n M c := by
      intro y hmy hley j hbj hcj
      have hmem := gridPt_mem_simplex hM y hmy hley
      have hspec : f (gridPt n M y) (c y) < gridPt n M y (c y) := by
        have hc : c y = Classical.choose (hex_lt (gridPt n M y) hmem) := by
          simp [c, hmy, hley]
        rw [hc]
        exact Classical.choose_spec (hex_lt (gridPt n M y) hmem)
      rw [hcj] at hspec
      have hf_nn : 0 ≤ f (gridPt n M y) j := (hmaps hmem).1 j
      have hzero : gridPt n M y j = 0 := by simp [gridPt, hbj]
      linarith
    obtain ⟨σ, hrain⟩ := sperner_exists n M hM c hsp
    refine ⟨gridPt n M (vert σ 0), gridPt_mem_simplex hM _ (vert_mono σ 0) (vert_le σ 0), ?_⟩
    intro j
    obtain ⟨k, hck⟩ := hrain j
    have hmemk := gridPt_mem_simplex hM (vert σ k) (vert_mono σ k) (vert_le σ k)
    refine ⟨gridPt n M (vert σ k), hmemk, gridPt_dist_le hM σ k 0, ?_⟩
    have hspec : f (gridPt n M (vert σ k)) (c (vert σ k)) < gridPt n M (vert σ k) (c (vert σ k)) := by
      have hc : c (vert σ k) = Classical.choose (hex_lt (gridPt n M (vert σ k)) hmemk) := by
        simp [c, vert_mono σ k, vert_le σ k]
      rw [hc]
      exact Classical.choose_spec (hex_lt (gridPt n M (vert σ k)) hmemk)
    rwa [hck] at hspec
  choose xs hxs hverts using hseq
  obtain ⟨x, hx, φ, hφ_mono, hφ_tendsto⟩ := (isCompact_simplex n).tendsto_subseq hxs
  have hle : ∀ j : Fin (n + 1), f x j ≤ x j := by
    intro j
    choose ys hys hdist hlt using fun m => hverts (φ m) j
    have hy_tendsto : Tendsto ys atTop (𝓝 x) := by
      rw [Metric.tendsto_nhds] at hφ_tendsto ⊢
      intro ε hε
      have h1 := hφ_tendsto (ε / 2) (half_pos hε)
      have h2 : ∀ᶠ m : ℕ in atTop, 2 / ((φ m + 1 : ℕ) : ℝ) < ε / 2 := by
        obtain ⟨N, hN⟩ := exists_nat_gt (4 / ε)
        filter_upwards [Filter.eventually_ge_atTop N] with m hm
        have hφm : N ≤ φ m := hm.trans (hφ_mono.id_le m)
        have hpos : (0 : ℝ) < ((φ m + 1 : ℕ) : ℝ) := by positivity
        rw [div_lt_iff₀ hpos]
        have hNle : (N : ℝ) ≤ (φ m : ℝ) := Nat.cast_le.mpr hφm
        have h4 : 4 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
        push_cast
        nlinarith
      filter_upwards [h1, h2] with m hm1 hm2
      dsimp only [Function.comp_apply] at hm1
      have hdm := hdist m
      exact (dist_triangle (ys m) (xs (φ m)) x).trans_lt (by linarith)
    have hf_tendsto : Tendsto (fun m => f (ys m) j) atTop (𝓝 (f x j)) :=
      ((continuous_apply j).continuousAt.tendsto.comp
        (hf.continuousWithinAt hx)).comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hy_tendsto
          (Eventually.of_forall hys))
    have hyj_tendsto : Tendsto (fun m => ys m j) atTop (𝓝 (x j)) :=
      (continuous_apply j).continuousAt.tendsto.comp hy_tendsto
    exact le_of_tendsto_of_tendsto hf_tendsto hyj_tendsto (Eventually.of_forall fun m => (hlt m).le)
  have heq : f x = x := by
    ext j
    have hsum_eq : ∑ i : Fin (n + 1), (x i - f x i) = 0 := by
      rw [Finset.sum_sub_distrib, hx.2, (hmaps hx).2, sub_self]
    have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin (n + 1))), 0 ≤ x i - f x i :=
      fun i _ => sub_nonneg.mpr (hle i)
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum_eq j (Finset.mem_univ j)
    linarith
  exact hnofix x hx heq

/-! ### Part 4: Euclidean nearest-point retraction and Brouwer on compact convex sets -/

/-- Nearest-point retraction onto a nonempty closed convex subset `K` of `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def projConvex {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hne : K.Nonempty) (hcl : IsClosed K) (hconv : Convex ℝ K)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  Classical.choose (exists_norm_eq_iInf_of_complete_convex hne hcl.isComplete hconv x)

theorem projConvex_mem {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hne : K.Nonempty) (hcl : IsClosed K) (hconv : Convex ℝ K)
    (x : EuclideanSpace ℝ (Fin d)) :
    projConvex hne hcl hconv x ∈ K :=
  (Classical.choose_spec (exists_norm_eq_iInf_of_complete_convex hne hcl.isComplete hconv x)).1

theorem projConvex_norm_le {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hne : K.Nonempty) (hcl : IsClosed K) (hconv : Convex ℝ K)
    (x : EuclideanSpace ℝ (Fin d)) {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ K) :
    ‖x - projConvex hne hcl hconv x‖ ≤ ‖x - y‖ := by
  have heq := (Classical.choose_spec
    (exists_norm_eq_iInf_of_complete_convex hne hcl.isComplete hconv x)).2
  unfold projConvex
  rw [heq]
  have hbdd : BddBelow (Set.range (fun w : K => ‖x - (w : EuclideanSpace ℝ (Fin d))‖)) :=
    ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩
  exact ciInf_le hbdd ⟨y, hy⟩

theorem projConvex_self {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hne : K.Nonempty) (hcl : IsClosed K) (hconv : Convex ℝ K)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ K) :
    projConvex hne hcl hconv x = x := by
  have hle := projConvex_norm_le hne hcl hconv x hx
  rw [sub_self, norm_zero] at hle
  have h0 : x - projConvex hne hcl hconv x = 0 := norm_le_zero_iff.mp hle
  exact (sub_eq_zero.mp h0).symm

/-- Variational characterization of the Euclidean nearest-point projection. -/
theorem projConvex_inner_le {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hne : K.Nonempty) (hcl : IsClosed K) (hconv : Convex ℝ K)
    (x : EuclideanSpace ℝ (Fin d)) {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ K) :
    @inner ℝ _ _ (x - projConvex hne hcl hconv x) (y - projConvex hne hcl hconv x) ≤ 0 := by
  set p := projConvex hne hcl hconv x
  have hp : p ∈ K := projConvex_mem hne hcl hconv x
  by_contra hpos
  push Not at hpos
  let v := y - p
  have hv_ne : v ≠ 0 := by
    intro h0; simp [v, h0] at hpos
  have hv_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
  let t : ℝ := min 1 (@inner ℝ _ _ (x - p) v / ‖v‖ ^ 2)
  have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hpos hv_pos)
  have ht_le1 : t ≤ 1 := min_le_left _ _
  have hyt : (1 - t) • p + t • y ∈ K := hconv hp hy (by linarith) ht_pos.le (by ring)
  have hdiff : x - ((1 - t) • p + t • y) = (x - p) - t • v := by
    simp only [v]; module
  have hsq_le : ‖x - p‖ ^ 2 ≤ ‖(x - p) - t • v‖ ^ 2 := by
    rw [← hdiff]
    exact pow_le_pow_left₀ (norm_nonneg _) (projConvex_norm_le hne hcl hconv x hyt) 2
  have hexp : ‖(x - p) - t • v‖ ^ 2 =
      ‖x - p‖ ^ 2 - 2 * t * @inner ℝ _ _ (x - p) v + t ^ 2 * ‖v‖ ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg ht_pos.le, mul_pow]
    ring
  rw [hexp] at hsq_le
  have ht_le_rat : t * ‖v‖ ^ 2 ≤ @inner ℝ _ _ (x - p) v := by
    have : t ≤ @inner ℝ _ _ (x - p) v / ‖v‖ ^ 2 := min_le_right _ _
    exact (le_div_iff₀ hv_pos).mp this
  nlinarith

/-- Euclidean nearest-point projection is `1`-Lipschitz, hence continuous. -/
theorem projConvex_continuous {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hne : K.Nonempty) (hcl : IsClosed K) (hconv : Convex ℝ K) :
    Continuous (projConvex hne hcl hconv) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun x y => ?_).continuous
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  set px := projConvex hne hcl hconv x
  set py := projConvex hne hcl hconv y
  have h1 := projConvex_inner_le hne hcl hconv x (projConvex_mem hne hcl hconv y)
  have h2 := projConvex_inner_le hne hcl hconv y (projConvex_mem hne hcl hconv x)
  have hsum : ‖px - py‖ ^ 2 ≤ @inner ℝ _ _ (x - y) (px - py) := by
    have hrew : @inner ℝ _ _ (x - y) (px - py) - ‖px - py‖ ^ 2 =
        -@inner ℝ _ _ (x - px) (py - px) - @inner ℝ _ _ (y - py) (px - py) := by
      rw [← real_inner_self_eq_norm_sq, show x - y = (x - px) - (y - py) + (px - py) by abel,
        inner_add_left, inner_sub_left, show py - px = -(px - py) by abel, inner_neg_right]
      ring
    linarith
  have hcs : @inner ℝ _ _ (x - y) (px - py) ≤ ‖x - y‖ * ‖px - py‖ := real_inner_le_norm _ _
  by_cases h0 : ‖px - py‖ = 0
  · rw [h0]; exact norm_nonneg _
  · have hpos : 0 < ‖px - py‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    nlinarith

/-- **Brouwer's fixed-point theorem on compact convex subsets of `EuclideanSpace ℝ (Fin d)`.** -/
theorem brouwer_compact_convex {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hne : K.Nonempty) (hcomp : IsCompact K) (hconv : Convex ℝ K)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : ContinuousOn f K) (hmaps : MapsTo f K K) :
    ∃ x ∈ K, f x = x := by
  obtain ⟨R₀, hR₀⟩ := hcomp.isBounded.subset_closedBall 0
  let R : ℝ := max R₀ 0 + 1
  have hR_pos : 0 < R := by dsimp only [R]; linarith [le_max_right R₀ 0]
  have hK_bd : ∀ x ∈ K, ∀ i : Fin d, |x.ofLp i| ≤ R := by
    intro x hx i
    have hnorm : ‖x‖ ≤ R₀ := by simpa using hR₀ hx
    have hi : |x.ofLp i| ≤ ‖x‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
    dsimp only [R]
    linarith [le_max_left R₀ 0]
  let M : ℝ := (2 * (d : ℝ) + 1) * R
  have hM_pos : 0 < M := by positivity
  let φ : EuclideanSpace ℝ (Fin d) → (Fin (d + 1) → ℝ) := fun x =>
    Fin.lastCases (1 - ∑ i : Fin d, (x.ofLp i + R) / M) (fun i => (x.ofLp i + R) / M)
  let ψ : (Fin (d + 1) → ℝ) → EuclideanSpace ℝ (Fin d) := fun z =>
    WithLp.toLp 2 fun i : Fin d => M * z i.castSucc - R
  have hψφ : ∀ x, ψ (φ x) = x := by
    intro x
    ext i
    simp only [ψ, φ, Fin.lastCases_castSucc]
    field_simp [hM_pos.ne']
    ring
  have hφ_mem : ∀ x ∈ K, φ x ∈ Simplex d := by
    intro x hx
    refine ⟨?_, ?_⟩
    · intro j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simp only [φ, Fin.lastCases_last]
        have hsum_le : ∑ i : Fin d, (x.ofLp i + R) / M ≤ (2 * (d : ℝ) * R) / M := by
          rw [← Finset.sum_div]
          refine (div_le_div_iff_of_pos_right hM_pos).mpr ?_
          have hterm : ∀ i ∈ (Finset.univ : Finset (Fin d)), x.ofLp i + R ≤ 2 * R := by
            intro i _; linarith [(abs_le.mp (hK_bd x hx i)).2]
          calc ∑ i : Fin d, (x.ofLp i + R) ≤ ∑ _i : Fin d, (2 * R) :=
                Finset.sum_le_sum hterm
            _ = 2 * (d : ℝ) * R := by simp; ring
        have hfrac : (2 * (d : ℝ) * R) / M ≤ 1 := by
          rw [div_le_one hM_pos]; dsimp only [M]; nlinarith
        linarith
      · simp only [φ, Fin.lastCases_castSucc]
        have hnn : 0 ≤ x.ofLp i + R := by linarith [(abs_le.mp (hK_bd x hx i)).1]
        exact div_nonneg hnn hM_pos.le
    · rw [Fin.sum_univ_castSucc]
      simp only [φ, Fin.lastCases_castSucc, Fin.lastCases_last]
      ring
  have hφ_cont : Continuous φ := by
    refine continuous_pi fun j => ?_
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [φ, Fin.lastCases_last]
      exact continuous_const.sub (continuous_finsetSum _ fun i _ =>
        (((PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).add continuous_const).div_const M))
    · simp only [φ, Fin.lastCases_castSucc]
      exact ((PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).add continuous_const).div_const M
  have hψ_cont : Continuous ψ :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
      (continuous_const.mul (continuous_apply i.castSucc)).sub continuous_const)
  let πK := projConvex hne hcomp.isClosed hconv
  let g : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) := fun z => φ (f (πK (ψ z)))
  have hg_cont : ContinuousOn g (Simplex d) := by
    have hcomp1 : Continuous (fun z => πK (ψ z)) :=
      (projConvex_continuous hne hcomp.isClosed hconv).comp hψ_cont
    have hcomp2 : ContinuousOn (fun z => f (πK (ψ z))) (Simplex d) :=
      hf.comp hcomp1.continuousOn (fun z _ => projConvex_mem hne hcomp.isClosed hconv (ψ z))
    exact hφ_cont.comp_continuousOn hcomp2
  have hg_maps : MapsTo g (Simplex d) (Simplex d) :=
    fun z _ => hφ_mem _ (hmaps (projConvex_mem hne hcomp.isClosed hconv (ψ z)))
  obtain ⟨z, _, hz⟩ := brouwer_simplex d hg_cont hg_maps
  let x : EuclideanSpace ℝ (Fin d) := f (πK (ψ z))
  have hxK : x ∈ K := hmaps (projConvex_mem hne hcomp.isClosed hconv (ψ z))
  have hψz : ψ z = x := by
    calc ψ z = ψ (φ x) := by rw [← hz]
      _ = x := hψφ x
  refine ⟨x, hxK, ?_⟩
  have hpx : πK (ψ z) = x := by
    rw [hψz]
    exact projConvex_self hne hcomp.isClosed hconv hxK
  change f x = f (πK (ψ z))
  rw [hpx]

/-- **Brouwer's fixed-point theorem on any finite-dimensional real normed space `V`.** -/
theorem brouwer_finiteDimensional {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {K : Set V}
    (hne : K.Nonempty) (hcomp : IsCompact K) (hconv : Convex ℝ K)
    {f : V → V} (hf : ContinuousOn f K) (hmaps : MapsTo f K K) :
    ∃ x ∈ K, f x = x := by
  let d : ℕ := Module.finrank ℝ V
  let e : V ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (Module.finBasis ℝ V).equivFun.toContinuousLinearEquiv.trans
      (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toContinuousLinearEquiv
  let K' : Set (EuclideanSpace ℝ (Fin d)) := e '' K
  have hne' : K'.Nonempty := hne.image e
  have hcomp' : IsCompact K' := hcomp.image e.continuous
  have hconv' : Convex ℝ K' := hconv.linear_image e.toLinearMap
  let f' : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun y => e (f (e.symm y))
  have hf' : ContinuousOn f' K' := by
    have h1 : ContinuousOn (fun y => f (e.symm y)) K' :=
      hf.comp e.symm.continuous.continuousOn fun y hy => by
        obtain ⟨x, hx, rfl⟩ := hy
        simpa using hx
    exact e.continuous.comp_continuousOn h1
  have hmaps' : MapsTo f' K' K' := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨f x, hmaps hx, by simp [f']⟩
  obtain ⟨y, hy, hfy⟩ := brouwer_compact_convex hne' hcomp' hconv' hf' hmaps'
  obtain ⟨x, hx, rfl⟩ := hy
  refine ⟨x, hx, ?_⟩
  have : e (f x) = e x := by simpa [f'] using hfy
  exact e.injective this

end FiniteRankC0Subspaces.Brouwer
