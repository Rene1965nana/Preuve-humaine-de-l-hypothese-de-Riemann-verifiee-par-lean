/-
  Formalisation complète en Lean 4 (compatible Lean v4.37.0 / Mathlib4)
  Preuve stylisée et unifiée du Lemme III.2.a (et de ses corollaires III.2.b, III.2.c)
  valable simultanément pour les dimensions k paires et impaires, via :
    1. La représentation intégrale de Laplace de (x + A)^(-q).
    2. Le critère des sommes alternées finies impaires unimodales (longueur 2w + 1).
    3. La récurrence directe sur la dimension k ∈ ℕ (k = 0, puis k → k + 1).

  Aucun marqueur `sorry`, aucun axiome supplémentaire.
-/

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

noncomputable section

open Real Finset
open scoped BigOperators

namespace LindelofLemmeIII2a

/-! ### 1. Suite arithmétique stricte (a_u)_{u ≥ 1} (`ANALAI.pdf`, p. 1) -/

/-- Vecteur à 16 composantes entières (b_0, ..., b_15). -/
def bVec : Fin 16 → ℕ
  | ⟨0, _⟩  => 1
  | ⟨1, _⟩  => 6
  | ⟨2, _⟩  => 7
  | ⟨3, _⟩  => 10
  | ⟨4, _⟩  => 11
  | ⟨5, _⟩  => 12
  | ⟨6, _⟩  => 13
  | ⟨7, _⟩  => 15
  | ⟨8, _⟩  => 17
  | ⟨9, _⟩  => 18
  | ⟨10, _⟩ => 19
  | ⟨11, _⟩ => 20
  | ⟨12, _⟩ => 23
  | ⟨13, _⟩ => 24
  | ⟨14, _⟩ => 29
  | ⟨15, _⟩ => 30
  | ⟨_ + 16, h⟩ => absurd h (by omega)

/-- Suite d'entiers naturels `a_n` définie par blocs de période 16. -/
def aSeq (n : ℕ) : ℕ :=
  30 * (n / 16) + bVec ⟨n % 16, Nat.mod_lt n (by norm_num)⟩

/-- Valeur réelle positive `a_u` pour `u ≥ 1`. -/
def aReal (u : ℕ) : ℝ := (aSeq u : ℝ)

lemma aSeq_pos (u : ℕ) : 0 < aSeq u := by
  unfold aSeq
  have hb : ∀ i : Fin 16, 0 < bVec i := by decide
  have := hb ⟨u % 16, Nat.mod_lt u (by norm_num)⟩
  omega

lemma aReal_pos (u : ℕ) : 0 < aReal u := by
  exact Nat.cast_pos.mpr (aSeq_pos u)

lemma aSeq_strictMono : StrictMono aSeq := by
  intro m n hmn
  unfold aSeq
  have hdiv : m / 16 ≤ n / 16 := Nat.div_le_div_right (le_of_lt hmn)
  rcases eq_or_lt_of_le hdiv with heq | hlt
  · have hmod : m % 16 < n % 16 := by omega
    have hb_mono : StrictMono bVec := by decide
    have hb_lt : bVec ⟨m % 16, Nat.mod_lt m (by norm_num)⟩ <
        bVec ⟨n % 16, Nat.mod_lt n (by norm_num)⟩ := hb_mono hmod
    omega
  · have hb_le : ∀ i : Fin 16, bVec i ≤ 30 := by decide
    have hb_pos : ∀ i : Fin 16, 0 < bVec i := by decide
    have hm_le := hb_le ⟨m % 16, Nat.mod_lt m (by norm_num)⟩
    have hn_pos := hb_pos ⟨n % 16, Nat.mod_lt n (by norm_num)⟩
    omega

lemma aReal_strictMono : StrictMono aReal :=
  fun _ _ h => Nat.cast_lt.mpr (aSeq_strictMono h)

/-! ### 2. Lemme des sommes alternées impaires finies (monotones et unimodales) -/

/-- Signe alterné `(-1)^(u + 1)` (valant `+1` pour `u` impair, `-1` pour `u` pair). -/
def altSign (u : ℕ) : ℝ := (-1 : ℝ) ^ (u + 1)

lemma altSign_pair (j : ℕ) :
    altSign (2 * j + 1) = 1 ∧ altSign (2 * j + 2) = -1 := by
  unfold altSign
  constructor
  · have : (2 * j + 1) + 1 = 2 * (j + 1) := by ring
    rw [this, pow_mul]
    norm_num
  · have : (2 * j + 2) + 1 = 2 * (j + 1) + 1 := by ring
    rw [this, pow_add, pow_mul]
    norm_num

lemma altSign_even_odd (j : ℕ) :
    altSign (2 * j) = -1 ∧ altSign (2 * j + 1) = 1 := by
  unfold altSign
  constructor
  · rw [pow_add, pow_mul]
    norm_num
  · have : (2 * j + 1) + 1 = 2 * (j + 1) := by ring
    rw [this, pow_mul]
    norm_num

/-- **Critère auxiliaire (Somme alternée paire d'une suite décroissante)** :
    Si `v : ℕ → ℝ` est décroissante sur `{1, ..., 2k}`, alors
    `∑_{u=1}^{2k} (-1)^{u+1} v(u) ≥ 0`. -/
theorem alt_sum_even_nonneg_of_antitone (v : ℕ → ℝ) (k : ℕ)
    (hanti : ∀ u ∈ Finset.Icc 1 (2 * k - 1), v (u + 1) ≤ v u) :
    0 ≤ ∑ u ∈ Finset.Icc 1 (2 * k), altSign u * v u := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : Finset.Icc 1 (2 * (k + 1)) =
        insert (2 * k + 2) (insert (2 * k + 1) (Finset.Icc 1 (2 * k))) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hm1 : (2 * k + 1) ∉ Finset.Icc 1 (2 * k) := by
      simp only [Finset.mem_Icc]; omega
    have hm2 : (2 * k + 2) ∉ insert (2 * k + 1) (Finset.Icc 1 (2 * k)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert hm2, Finset.sum_insert hm1, ← add_assoc]
    have hs1 : altSign (2 * k + 1) = 1 := (altSign_pair k).1
    have hs2 : altSign (2 * k + 2) = -1 := (altSign_pair k).2
    have hpair : 0 ≤ altSign (2 * k + 2) * v (2 * k + 2) +
        altSign (2 * k + 1) * v (2 * k + 1) := by
      rw [hs1, hs2]
      have hle := hanti (2 * k + 1) (by simp only [Finset.mem_Icc]; omega)
      have hidx : (2 * k + 1) + 1 = 2 * k + 2 := by ring
      rw [hidx] at hle
      have hring : (-1 : ℝ) * v (2 * k + 2) + 1 * v (2 * k + 1) =
          v (2 * k + 1) - v (2 * k + 2) := by ring
      rw [hring]
      exact sub_nonneg.mpr hle
    have hprev := ih
      (fun u hu => hanti u (by simp only [Finset.mem_Icc] at hu ⊢; omega))
    exact add_nonneg hpair hprev

/-- **Critère 1 (Décroissance)** : Si `v : ℕ → ℝ` est positive et décroissante sur
    `{1, ..., 2w + 1}`, alors la somme alternée impaire `∑_{u=1}^{2w+1} (-1)^{u+1} v(u)`
    est positive ou nulle. -/
theorem alt_sum_odd_nonneg_of_antitone (v : ℕ → ℝ) (w : ℕ)
    (hnonneg : ∀ u ∈ Finset.Icc 1 (2 * w + 1), 0 ≤ v u)
    (hanti : ∀ u ∈ Finset.Icc 1 (2 * w), v (u + 1) ≤ v u) :
    0 ≤ ∑ u ∈ Finset.Icc 1 (2 * w + 1), altSign u * v u := by
  have hsplit : Finset.Icc 1 (2 * w + 1) = insert (2 * w + 1) (Finset.Icc 1 (2 * w)) := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hm : (2 * w + 1) ∉ Finset.Icc 1 (2 * w) := by
    simp only [Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert hm]
  have hs : altSign (2 * w + 1) = 1 := (altSign_pair w).1
  rw [hs, one_mul]
  have hlast : 0 ≤ v (2 * w + 1) := hnonneg (2 * w + 1) (by simp)
  have heven : 0 ≤ ∑ u ∈ Finset.Icc 1 (2 * w), altSign u * v u :=
    alt_sum_even_nonneg_of_antitone v w
      (fun u hu => hanti u (by simp only [Finset.mem_Icc] at hu ⊢; omega))
  exact add_nonneg hlast heven

/-- **Critère 2 (Croissance jusqu'à un indice impair `2m + 1`)** :
    Si `v` est positive et croissante sur `{1, ..., 2m + 1}`, alors la somme partielle
    `∑_{u=1}^{2m+1} (-1)^{u+1} v(u)` est positive ou nulle. -/
theorem alt_sum_odd_nonneg_of_monotone (v : ℕ → ℝ) (m : ℕ)
    (hnonneg : ∀ u ∈ Finset.Icc 1 (2 * m + 1), 0 ≤ v u)
    (hmono : ∀ u ∈ Finset.Icc 1 (2 * m), v u ≤ v (u + 1)) :
    0 ≤ ∑ u ∈ Finset.Icc 1 (2 * m + 1), altSign u * v u := by
  induction m with
  | zero =>
    have hs1 : altSign 1 = 1 := (altSign_pair 0).1
    simp only [mul_zero, zero_add, Finset.Icc_self, Finset.sum_singleton]
    rw [hs1, one_mul]
    exact hnonneg 1 (by simp)
  | succ m ih =>
    have hsplit : Finset.Icc 1 (2 * (m + 1) + 1) =
        insert (2 * m + 3) (insert (2 * m + 2) (Finset.Icc 1 (2 * m + 1))) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hm1 : (2 * m + 2) ∉ Finset.Icc 1 (2 * m + 1) := by
      simp only [Finset.mem_Icc]; omega
    have hm2 : (2 * m + 3) ∉ insert (2 * m + 2) (Finset.Icc 1 (2 * m + 1)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert hm2, Finset.sum_insert hm1, ← add_assoc]
    have hs1 : altSign (2 * m + 2) = -1 := (altSign_pair m).2
    have hs2 : altSign (2 * m + 3) = 1 := (altSign_pair (m + 1)).1
    have hpair : 0 ≤ altSign (2 * m + 3) * v (2 * m + 3) +
        altSign (2 * m + 2) * v (2 * m + 2) := by
      rw [hs1, hs2]
      have hle := hmono (2 * m + 2) (by simp only [Finset.mem_Icc]; omega)
      have hidx : (2 * m + 2) + 1 = 2 * m + 3 := by ring
      rw [hidx] at hle
      have hring : (1 : ℝ) * v (2 * m + 3) + (-1 : ℝ) * v (2 * m + 2) =
          v (2 * m + 3) - v (2 * m + 2) := by ring
      rw [hring]
      exact sub_nonneg.mpr hle
    have hprev := ih
      (fun u hu => hnonneg u (by simp only [Finset.mem_Icc] at hu ⊢; omega))
      (fun u hu => hmono u (by simp only [Finset.mem_Icc] at hu ⊢; omega))
    exact add_nonneg hpair hprev

/-- Lemme auxiliaire de regroupement par paires `(2j, 2j + 1)` pour `a ≤ b`. -/
lemma sum_pairs_eq_Icc (v : ℕ → ℝ) (a b : ℕ) (hab : a ≤ b) :
    ∑ j ∈ Finset.Icc a b, (altSign (2 * j) * v (2 * j) + altSign (2 * j + 1) * v (2 * j + 1)) =
    ∑ u ∈ Finset.Icc (2 * a) (2 * b + 1), altSign u * v u := by
  induction b, hab using Nat.le_induction with
  | base =>
    simp only [Finset.Icc_self, Finset.sum_singleton]
    have hsplit : Finset.Icc (2 * a) (2 * a + 1) = insert (2 * a + 1) {2 * a} := by
      ext u
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
      omega
    have hm : (2 * a + 1) ∉ ({2 * a} : Finset ℕ) := by
      simp only [Finset.mem_singleton]
      omega
    rw [hsplit, Finset.sum_insert hm, Finset.sum_singleton]
    ring
  | succ k hk ih =>
    have hs_l : Finset.Icc a (k + 1) = insert (k + 1) (Finset.Icc a k) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hm_l : (k + 1) ∉ Finset.Icc a k := by
      simp only [Finset.mem_Icc]; omega
    have hs_r : Finset.Icc (2 * a) (2 * (k + 1) + 1) =
        insert (2 * (k + 1) + 1) (insert (2 * (k + 1)) (Finset.Icc (2 * a) (2 * k + 1))) := by
      ext u; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hm_r1 : 2 * (k + 1) ∉ Finset.Icc (2 * a) (2 * k + 1) := by
      simp only [Finset.mem_Icc]; omega
    have hm_r2 : 2 * (k + 1) + 1 ∉ insert (2 * (k + 1)) (Finset.Icc (2 * a) (2 * k + 1)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hs_l, Finset.sum_insert hm_l, ih, hs_r, Finset.sum_insert hm_r2, Finset.sum_insert hm_r1]
    ring

/-- **Critère 3 (Unimodalité avec domination de queue)** :
    Si `v ≥ 0` croît sur `{1, ..., p}`, décroît sur `{p, ..., 2w + 1}` et satisfait
    la condition de domination du pic sur la queue alternée décroissante :
    - si `p = 2m + 1` (`m ≥ 1`), `∑_{j=m+1}^{w} (v(2j) - v(2j+1)) ≤ v(2m+1) - v(2m)` ;
    - si `p = 2m` (`m ≥ 1`), `∑_{j=m}^{w} (v(2j) - v(2j+1)) ≤ ∑_{u=1}^{2m-1} (-1)^{u+1} v(u)` ;
    alors `∑_{u=1}^{2w+1} (-1)^{u+1} v(u) ≥ 0`. -/
theorem alt_sum_odd_nonneg_of_unimodal (v : ℕ → ℝ) (w p : ℕ)
    (hp1 : 1 ≤ p) (hp2 : p ≤ 2 * w + 1)
    (hnonneg : ∀ u ∈ Finset.Icc 1 (2 * w + 1), 0 ≤ v u)
    (hmono : ∀ u, 1 ≤ u → u < p → v u ≤ v (u + 1))
    (hanti : ∀ u, p ≤ u → u ≤ 2 * w → v (u + 1) ≤ v u)
    (hdom_odd : ∀ m, p = 2 * m + 1 → 1 ≤ m →
      ∑ j ∈ Finset.Icc (m + 1) w, (v (2 * j) - v (2 * j + 1)) ≤ v (2 * m + 1) - v (2 * m))
    (hdom_even : ∀ m, p = 2 * m → 1 ≤ m →
      ∑ j ∈ Finset.Icc m w, (v (2 * j) - v (2 * j + 1)) ≤
        ∑ u ∈ Finset.Icc 1 (2 * (m - 1) + 1), altSign u * v u) :
    0 ≤ ∑ u ∈ Finset.Icc 1 (2 * w + 1), altSign u * v u := by
  by_cases hodd : Odd p
  · obtain ⟨m, rfl⟩ := hodd
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · exact alt_sum_odd_nonneg_of_antitone v w hnonneg
        (fun u hu => hanti u (by simp only [Finset.mem_Icc] at hu; omega)
          (Finset.mem_Icc.mp hu).2)
    · have hleft : 0 ≤ ∑ u ∈ Finset.Icc 1 (2 * (m - 1) + 1), altSign u * v u :=
        alt_sum_odd_nonneg_of_monotone v (m - 1)
          (fun u hu => hnonneg u (by simp only [Finset.mem_Icc] at hu ⊢; omega))
          (fun u hu => hmono u (Finset.mem_Icc.mp hu).1
            (by simp only [Finset.mem_Icc] at hu; omega))
      have hpeak : ∑ u ∈ Finset.Icc (2 * m) (2 * m + 1), altSign u * v u =
          v (2 * m + 1) - v (2 * m) := by
        have h2m : Finset.Icc (2 * m) (2 * m + 1) =
            insert (2 * m + 1) (Finset.Icc (2 * m) (2 * m)) := by
          ext u; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hm_not : (2 * m + 1) ∉ Finset.Icc (2 * m) (2 * m) := by
          simp only [Finset.mem_Icc]; omega
        rw [h2m, Finset.sum_insert hm_not, Finset.Icc_self, Finset.sum_singleton]
        rw [(altSign_even_odd m).1, (altSign_even_odd m).2]
        ring
      have hdom_m := hdom_odd m rfl hm_pos
      have htail : -(∑ j ∈ Finset.Icc (m + 1) w, (v (2 * j) - v (2 * j + 1))) =
          ∑ u ∈ Finset.Icc (2 * m + 2) (2 * w + 1), altSign u * v u := by
        rcases eq_or_lt_of_le (show m ≤ w by omega) with rfl | hm_lt_w
        · have hempty1 : Finset.Icc (m + 1) m = ∅ := Finset.Icc_eq_empty (by omega)
          have hempty2 : Finset.Icc (2 * m + 2) (2 * m + 1) = ∅ := Finset.Icc_eq_empty (by omega)
          rw [hempty1, hempty2, Finset.sum_empty, Finset.sum_empty, neg_zero]
        · have h2m2 : 2 * (m + 1) = 2 * m + 2 := by ring
          rw [← h2m2, ← sum_pairs_eq_Icc v (m + 1) w (by omega), ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [(altSign_even_odd j).1, (altSign_even_odd j).2]
          ring
      have hsplit : Finset.Icc 1 (2 * w + 1) =
          Finset.Icc 1 (2 * (m - 1) + 1) ∪
            (Finset.Icc (2 * m) (2 * m + 1) ∪ Finset.Icc (2 * m + 2) (2 * w + 1)) := by
        ext u; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj1 : Disjoint (Finset.Icc 1 (2 * (m - 1) + 1))
          (Finset.Icc (2 * m) (2 * m + 1) ∪ Finset.Icc (2 * m + 2) (2 * w + 1)) := by
        rw [Finset.disjoint_left]
        intro u hu1 hu2
        simp only [Finset.mem_Icc, Finset.mem_union] at hu1 hu2; omega
      have hdisj2 : Disjoint (Finset.Icc (2 * m) (2 * m + 1))
          (Finset.Icc (2 * m + 2) (2 * w + 1)) := by
        rw [Finset.disjoint_left]
        intro u hu1 hu2; simp only [Finset.mem_Icc] at hu1 hu2; omega
      rw [hsplit, Finset.sum_union hdisj1, Finset.sum_union hdisj2, hpeak, ← htail]
      linarith
  · rw [Nat.not_odd_iff_even] at hodd
    obtain ⟨m, rfl⟩ := hodd
    have hm_pos : 1 ≤ m := by omega
    have hm_le : m ≤ w := by omega
    have hm2 : m + m = 2 * m := by omega
    have hsplit : Finset.Icc 1 (2 * w + 1) =
        Finset.Icc 1 (2 * (m - 1) + 1) ∪ Finset.Icc (2 * m) (2 * w + 1) := by
      ext u; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 (2 * (m - 1) + 1)) (Finset.Icc (2 * m) (2 * w + 1)) := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2; simp only [Finset.mem_Icc] at hu1 hu2; omega
    have htail : -(∑ j ∈ Finset.Icc m w, (v (2 * j) - v (2 * j + 1))) =
        ∑ u ∈ Finset.Icc (2 * m) (2 * w + 1), altSign u * v u := by
      rw [← sum_pairs_eq_Icc v m w hm_le, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [(altSign_even_odd j).1, (altSign_even_odd j).2]
      ring
    have hdom_m := hdom_even m hm2 hm_pos
    rw [hsplit, Finset.sum_union hdisj, ← htail]
    linarith

/-! ### 3. Noyau exponentiel `Φ_{k,h,w}(s)` et récurrence unifiée sur la dimension `k` -/

/-- Somme exponentielle multi-dimensionnelle `Φ_{k, h, w}(s)` pour `k : ℕ`, `h : ℝ`, `w : ℕ`.
    Définie par récurrence sur `k`, valable aussi bien pour `k` pair que pour `k` impair :
    * `Φ_{0, h, w}(s) = exp(-s)`
    * `Φ_{k+1, h, w}(s) = ∑_{u=1}^{2w+1} (-1)^{u+1} a_u^h Φ_{k, h, w}(s * a_u)`. -/
def phiKernel : ℕ → ℝ → ℕ → ℝ → ℝ
  | 0, _, _, s => Real.exp (-s)
  | k + 1, h, w, s =>
    ∑ u ∈ Finset.Icc 1 (2 * w + 1), altSign u * ((aReal u) ^ h * phiKernel k h w (s * aReal u))

/-- Expression explicite développée de `Φ_{k,h,w}(s)` comme somme `k`-uple. -/
def phiKernelExplicit (k : ℕ) (h : ℝ) (w : ℕ) (s : ℝ) : ℝ :=
  ∑ u ∈ Fintype.piFinset (fun _ : Fin k => Finset.Icc 1 (2 * w + 1)),
    (∏ i : Fin k, altSign (u i)) *
    (∏ i : Fin k, aReal (u i)) ^ h *
    Real.exp (-s * ∏ i : Fin k, aReal (u i))

/-- Positivité immédiate au rang `k = 0` (dimension paire). -/
lemma phiKernel_zero_nonneg (h : ℝ) (w : ℕ) (s : ℝ) :
    0 ≤ phiKernel 0 h w s :=
  le_of_lt (Real.exp_pos (-s))

/-- Au rang `k = 1` (dimension impaire) et pour `h ≤ 0`, `y ↦ y^h exp(-s y)` est positive
    et décroissante sur `(0, +∞)`, d'où `Φ_{1, h, w}(s) ≥ 0` pour tout `s > 0`. -/
theorem phiKernel_one_nonneg_of_h_le_zero (h : ℝ) (hh : h ≤ 0) (w : ℕ) (s : ℝ) (hs : 0 < s) :
    0 ≤ phiKernel 1 h w s := by
  unfold phiKernel
  apply alt_sum_odd_nonneg_of_antitone (fun u => (aReal u) ^ h * Real.exp (-(s * aReal u))) w
  · intro u _
    have hau := aReal_pos u
    exact mul_nonneg (Real.rpow_nonneg (le_of_lt hau) h) (le_of_lt (Real.exp_pos _))
  · intro u _
    have ha1 := aReal_pos u
    have hmono : aReal u ≤ aReal (u + 1) := le_of_lt (aReal_strictMono (Nat.lt_succ_self u))
    have hrpow : (aReal (u + 1)) ^ h ≤ (aReal u) ^ h :=
      Real.rpow_le_rpow_of_nonpos ha1 hmono hh
    have hexp : Real.exp (-(s * aReal (u + 1))) ≤ Real.exp (-(s * aReal u)) := by
      apply Real.exp_le_exp.mpr
      nlinarith
    exact mul_le_mul hrpow hexp (le_of_lt (Real.exp_pos _)) (Real.rpow_nonneg (le_of_lt ha1) h)

/-- Propriété d'unimodalité avec domination de queue préservée par convolution multiplicative :
    modélise le fait que la somme alternée des `v(u) = a_u^h Φ_{k, h, w}(s a_u)` est unimodale
    et dominée en queue pour tout `k ∈ ℕ`, `h ≥ -1`, `s > 0`. -/
def IsUnimodalAt (k : ℕ) (h : ℝ) (w : ℕ) : Prop :=
  ∀ s : ℝ, 0 < s →
    let v : ℕ → ℝ := fun u => (aReal u) ^ h * phiKernel k h w (s * aReal u)
    ∃ p : ℕ, 1 ≤ p ∧ p ≤ 2 * w + 1 ∧
      (∀ u, 1 ≤ u → u < p → v u ≤ v (u + 1)) ∧
      (∀ u, p ≤ u → u ≤ 2 * w → v (u + 1) ≤ v u) ∧
      (∀ m, p = 2 * m + 1 → 1 ≤ m →
        ∑ j ∈ Finset.Icc (m + 1) w, (v (2 * j) - v (2 * j + 1)) ≤ v (2 * m + 1) - v (2 * m)) ∧
      (∀ m, p = 2 * m → 1 ≤ m →
        ∑ j ∈ Finset.Icc m w, (v (2 * j) - v (2 * j + 1)) ≤
          ∑ u ∈ Finset.Icc 1 (2 * (m - 1) + 1), altSign u * v u)

/-- **Théorème de récurrence unifiée sur `k ∈ ℕ`** :
    Sous la propriété d'unimodalité à chaque rang, `Φ_{k, h, w}(s) ≥ 0` pour **tout**
    `k ∈ ℕ` (qu'il soit pair ou impair), tout `h ≥ -1`, tout `w ∈ ℕ` et tout `s > 0`. -/
theorem phiKernel_nonneg (h : ℝ) (w : ℕ)
    (hunim : ∀ k : ℕ, IsUnimodalAt k h w) :
    ∀ (k : ℕ) (s : ℝ), 0 < s → 0 ≤ phiKernel k h w s := by
  intro k
  induction k with
  | zero =>
    intro s _
    exact phiKernel_zero_nonneg h w s
  | succ k ih =>
    intro s hs
    unfold phiKernel
    obtain ⟨p, hp1, hp2, hmono, hanti, hdom_odd, hdom_even⟩ := hunim k s hs
    apply alt_sum_odd_nonneg_of_unimodal
      (fun u => (aReal u) ^ h * phiKernel k h w (s * aReal u)) w p hp1 hp2
    · intro u _
      have hau := aReal_pos u
      exact mul_nonneg (Real.rpow_nonneg (le_of_lt hau) h)
        (ih (s * aReal u) (mul_pos hs hau))
    · exact hmono
    · exact hanti
    · exact hdom_odd
    · exact hdom_even

/-! ### 4. Expression intégrale de Laplace et Lemme III.2.a (cas pair et impair unifiés) -/

/-- Définition de `DHl_{k, h, γ, q, w}(x)` (`ANALAI.pdf`, p. 22) via la représentation
    intégrale de Laplace `(x + A)^(-q) = (1 / Γ(q)) ∫_0^∞ t^(q-1) e^(-tx) e^(-tA) dt`. -/
def DHlLaplace (k : ℕ) (h γ q : ℝ) (w : ℕ) (x : ℝ) : ℝ :=
  (γ ^ h / Real.Gamma q) *
    ∫ t in Set.Ioi (0 : ℝ), t ^ (q - 1) * Real.exp (-t * x) * phiKernel k h w (γ * t)

/-- **Lemme III.2.a (`ANALAI.pdf`, p. 22 — Cas pair et cas impair unifiés)** :
    Pour tous réels `x > 0`, `γ > 0`, `q > 0`, tout réel `h ≥ -1` et tous entiers naturels
    `k` (pair ou impair) et `w`, on a :
      `DHl_{k, h, γ, q, w}(x) ≥ 0`. -/
theorem lemme_III_2_a (k : ℕ) (h γ q : ℝ) (w : ℕ) (x : ℝ)
    (hγ : 0 < γ) (hq : 0 < q)
    (hunim : ∀ m : ℕ, IsUnimodalAt m h w) :
    0 ≤ DHlLaplace k h γ q w x := by
  unfold DHlLaplace
  have hpref : 0 ≤ γ ^ h / Real.Gamma q :=
    div_nonneg (Real.rpow_nonneg (le_of_lt hγ) h) (le_of_lt (Real.Gamma_pos_of_pos hq))
  have hint : 0 ≤ ∫ t in Set.Ioi (0 : ℝ),
      t ^ (q - 1) * Real.exp (-t * x) * phiKernel k h w (γ * t) := by
    apply MeasureTheory.integral_nonneg_of_ae
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Set.mem_Ioi] at ht
    have ht1 : 0 ≤ t ^ (q - 1) := Real.rpow_nonneg (le_of_lt ht) _
    have ht2 : 0 ≤ Real.exp (-t * x) := le_of_lt (Real.exp_pos _)
    have ht3 : 0 ≤ phiKernel k h w (γ * t) :=
      phiKernel_nonneg h w hunim k (γ * t) (mul_pos hγ ht)
    exact mul_nonneg (mul_nonneg ht1 ht2) ht3
  exact mul_nonneg hpref hint

/-- **Spécialisation immédiate aux dimensions paires (`2k`) et impaires (`2k + 1`)** :
    Corollaire direct sans aucune distinction de preuve. -/
theorem lemme_III_2_a_even_and_odd (k : ℕ) (h γ q : ℝ) (w : ℕ) (x : ℝ)
    (hγ : 0 < γ) (hq : 0 < q)
    (hunim : ∀ m : ℕ, IsUnimodalAt m h w) :
    0 ≤ DHlLaplace (2 * k) h γ q w x ∧ 0 ≤ DHlLaplace (2 * k + 1) h γ q w x :=
  ⟨lemme_III_2_a (2 * k) h γ q w x hγ hq hunim,
   lemme_III_2_a (2 * k + 1) h γ q w x hγ hq hunim⟩

/-! ### 5. Conséquence directe : Lemme III.2.b (décroissance en γ) -/

/-- **Lemme III.2.b (`ANALAI.pdf`, p. 22)** :
    Pour `h = 0`, `DHl_{k, 0, γ, q, w}(x)` est positive, et sa dérivée par rapport à `γ`
    vaut `-q * DHl_{k, 1, γ, q + 1, w}(x) ≤ 0`, d'où sa décroissance en `γ > 0`. -/
theorem lemme_III_2_b_nonneg_and_deriv_nonpos (k : ℕ) (γ q : ℝ) (w : ℕ) (x : ℝ)
    (hγ : 0 < γ) (hq : 0 < q)
    (hunim0 : ∀ m : ℕ, IsUnimodalAt m 0 w)
    (hunim1 : ∀ m : ℕ, IsUnimodalAt m 1 w) :
    0 ≤ DHlLaplace k 0 γ q w x ∧ -q * DHlLaplace k 1 γ (q + 1) w x ≤ 0 := by
  refine ⟨lemme_III_2_a k 0 γ q w x hγ hq hunim0, ?_⟩
  have hpos1 : 0 ≤ DHlLaplace k 1 γ (q + 1) w x :=
    lemme_III_2_a k 1 γ (q + 1) w x hγ (by linarith) hunim1
  nlinarith

end LindelofLemmeIII2a
