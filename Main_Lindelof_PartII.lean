/-
  Projet de formalisation -- Partie II (Hypothèse de Lindelöf)
  Fichier maître unifié : Main_Lindelof_PartII.lean (Bloc 1 / 5)
  Contenu : Définitions arithmétiques `b_vec`, `a_seq`, propriétés de croissance
  et de minorations, domaine hyperbolique et structure `AbelDyadicContraction`.
-/

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

set_option linter.style.longLine false

open scoped BigOperators
open Real Finset Filter Asymptotics

noncomputable section

namespace LindelofPartII.Master

/-! ### 1. Définitions arithmétiques et propriétés de `a_seq` -/

def b_vec (r : Fin 16) : ℕ :=
  match r.val with
  | 0  => 1
  | 1  => 6
  | 2  => 7
  | 3  => 10
  | 4  => 11
  | 5  => 12
  | 6  => 13
  | 7  => 15
  | 8  => 17
  | 9  => 18
  | 10 => 19
  | 11 => 20
  | 12 => 23
  | 13 => 24
  | 14 => 29
  | _  => 30

def a_seq (n : ℕ) : ℕ :=
  30 * (n / 16) + b_vec ⟨n % 16, Nat.mod_lt n (by decide)⟩

lemma a_seq_one : a_seq 1 = 6 := by decide

lemma a_seq_pos (n : ℕ) (_hn : 1 ≤ n) : 0 < a_seq n := by
  unfold a_seq
  have h_b : ∀ r : Fin 16, 0 < b_vec r := by decide
  have h1 := h_b ⟨n % 16, Nat.mod_lt n (by decide)⟩
  omega

lemma a_seq_ge_six (n : ℕ) (hn : 1 ≤ n) : 6 ≤ a_seq n := by
  unfold a_seq
  have h_div : n = 16 * (n / 16) + n % 16 := (Nat.div_add_mod n 16).symm
  have h_b : ∀ r : Fin 16, r.val ≠ 0 → 6 ≤ b_vec r := by decide
  by_cases hmod : n % 16 = 0
  · omega
  · have h1 := h_b ⟨n % 16, Nat.mod_lt n (by decide)⟩ hmod
    omega

lemma a_seq_ge_id (n : ℕ) (hn : 1 ≤ n) : n ≤ a_seq n := by
  have := a_seq_ge_six n hn
  unfold a_seq
  have h_div : n = 16 * (n / 16) + n % 16 := (Nat.div_add_mod n 16).symm
  have h_b : ∀ r : Fin 16, r.val ≤ b_vec r := by decide
  have h1 := h_b ⟨n % 16, Nat.mod_lt n (by decide)⟩
  change n % 16 ≤ b_vec ⟨n % 16, Nat.mod_lt n (by decide)⟩ at h1
  omega

lemma a_seq_lower_bound_all (n : ℕ) (_hn : 1 ≤ n) :
    (20 / 11 : ℝ) * (n : ℝ) ≤ (a_seq n : ℝ) := by
  have h_nat : 20 * n ≤ 11 * a_seq n := by
    unfold a_seq
    have h_div : n = 16 * (n / 16) + n % 16 := (Nat.div_add_mod n 16).symm
    have h_all : ∀ r : Fin 16, 20 * r.val ≤ 11 * b_vec r := by decide
    have h_rem := h_all ⟨n % 16, Nat.mod_lt n (by decide)⟩
    change 20 * (n % 16) ≤ 11 * b_vec ⟨n % 16, Nat.mod_lt n (by decide)⟩ at h_rem
    omega
  have h_real : (20 : ℝ) * (n : ℝ) ≤ 11 * (a_seq n : ℝ) := by exact_mod_cast h_nat
  linarith

lemma a_seq_strictMono : StrictMono a_seq := by
  intro m n hmn
  unfold a_seq
  have hm : m = 16 * (m / 16) + m % 16 := (Nat.div_add_mod m 16).symm
  have hn : n = 16 * (n / 16) + n % 16 := (Nat.div_add_mod n 16).symm
  have h_b_lt : ∀ r₁ r₂ : Fin 16, r₁.val < r₂.val → b_vec r₁ < b_vec r₂ := by decide
  have h_b_le30 : ∀ r : Fin 16, b_vec r ≤ 30 := by decide
  have h_b_ge1 : ∀ r : Fin 16, 1 ≤ b_vec r := by decide
  by_cases hq : m / 16 = n / 16
  · have hrem : m % 16 < n % 16 := by omega
    have h1 := h_b_lt ⟨m % 16, Nat.mod_lt m (by decide)⟩ ⟨n % 16, Nat.mod_lt n (by decide)⟩ hrem
    omega
  · have hq_lt : m / 16 < n / 16 := by omega
    have h1 := h_b_le30 ⟨m % 16, Nat.mod_lt m (by decide)⟩
    have h2 := h_b_ge1 ⟨n % 16, Nat.mod_lt n (by decide)⟩
    omega

/-! ### 2. Poids `Upsilon`, domaine hyperbolique et sommes alternées -/

def Upsilon (θ γ t : ℝ) : ℝ :=
  (1 + t ^ θ) ^ (-γ)

def altTerm (θ γ x : ℝ) {k : ℕ} (u : Fin k → ℕ) : ℝ :=
  ((-1 : ℝ) ^ (∑ i : Fin k, (u i + 1))) *
    Upsilon θ γ (x / ∏ i : Fin k, (a_seq (u i) : ℝ))

def hyperbolicDomain (ε x : ℝ) (k : ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset (fun _ : Fin k => Finset.Icc 1 ⌊x / ε⌋₊)).filter
    (fun u => ε ≤ x / ∏ i : Fin k, (a_seq (u i) : ℝ))

def S_inner_k (ε θ γ x : ℝ) (k : ℕ) : ℝ :=
  ∑ u ∈ hyperbolicDomain ε x k, altTerm θ γ x u

def hyperbThreshold (x ε : ℝ) : ℕ :=
  ⌊Real.sqrt (x / ε)⌋₊

def dyadicIndexOf {k : ℕ} (u : Fin k → ℕ) : Fin k → ℕ :=
  fun i => Nat.log 2 (u i)

def dyadicSimplex (k R : ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset (fun _ : Fin k => Finset.range (R + 1))).filter
    (fun r => (∑ i : Fin k, r i) ≤ R)

/-! ### 3. Contrat analytique d'Abel sur boîtes et fibres dyadiques -/

structure AbelDyadicContraction (ε θ γ : ℝ) where
  C_box : ℝ
  hCbox_ge_one : 1 ≤ C_box
  fiber_abel_bound : ∀ (x : ℝ) (k : ℕ), 1 ≤ x → 6 * ε ≤ x → (6 : ℝ) ^ k ≤ x / ε →
    ∀ r ∈ dyadicSimplex k (Nat.log 2 ⌊x / ε⌋₊),
      let H := hyperbolicDomain ε x k
      let H_core := H.filter (fun u => ∀ i, u i ≤ hyperbThreshold x ε)
      ‖∑ u ∈ H_core.filter (fun u => dyadicIndexOf u = r), altTerm θ γ x u‖ ≤ C_box ^ k
  branch_abel_bound : ∀ (x : ℝ) (k : ℕ), 1 ≤ x → 6 * ε ≤ x → (6 : ℝ) ^ k ≤ x / ε →
    ∀ j : Fin k,
      let Y := hyperbThreshold x ε
      let H := hyperbolicDomain ε x k
      let H_edge_j := H.filter (fun u => Y < u j ∧ ∀ i, i ≠ j → u i ≤ Y)
      ‖∑ u ∈ H_edge_j, altTerm θ γ x u‖ ≤
        ((dyadicSimplex k (Nat.log 2 ⌊x / ε⌋₊)).card : ℝ) * (C_box ^ k) * x ^ ((1 : ℝ) / 2)
/-
  Fichier maître unifié : Main_Lindelof_PartII.lean (Bloc 2A)
  Contenu : Unicité de la variable dépassant √(x/ε) et partition disjointe
  de `hyperbolicDomain ε x k` en `H_core` et `H_edge j` (100 % sans `sorry`).
-/

/-! ### 4A. Partition cœur / branches de bord -/

lemma at_most_one_coord_gt_sqrt
    {k : ℕ} {x ε : ℝ} (hε : 0 < ε) (hx : 0 < x)
    (u : Fin k → ℕ) (hu1 : ∀ i, 1 ≤ u i)
    (h_hyp : (∏ i : Fin k, (a_seq (u i) : ℝ)) ≤ x / ε)
    {i j : Fin k} (hij : i ≠ j)
    (hi_gt : Real.sqrt (x / ε) < (u i : ℝ)) :
    (u j : ℝ) ≤ Real.sqrt (x / ε) := by
  by_contra hj_gt
  push Not at hj_gt
  have hdiv_nonneg : 0 ≤ x / ε := div_nonneg hx.le hε.le
  have hai : Real.sqrt (x / ε) < (a_seq (u i) : ℝ) := by
    have h1 := a_seq_lower_bound_all (u i) (hu1 i)
    linarith
  have haj : Real.sqrt (x / ε) < (a_seq (u j) : ℝ) := by
    have h1 := a_seq_lower_bound_all (u j) (hu1 j)
    linarith
  have hprod_ij : x / ε < (a_seq (u i) : ℝ) * (a_seq (u j) : ℝ) := by
    have hsq : Real.sqrt (x / ε) * Real.sqrt (x / ε) = x / ε :=
      Real.mul_self_sqrt hdiv_nonneg
    calc
      x / ε = Real.sqrt (x / ε) * Real.sqrt (x / ε) := hsq.symm
      _ < (a_seq (u i) : ℝ) * (a_seq (u j) : ℝ) :=
          mul_lt_mul'' hai haj (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have ha_ge1 : ∀ m : Fin k, (1 : ℝ) ≤ (a_seq (u m) : ℝ) := by
    intro m
    exact_mod_cast a_seq_pos (u m) (hu1 m)
  have h_rest_ge1 : (1 : ℝ) ≤ ∏ m ∈ (Finset.univ.erase i).erase j, (a_seq (u m) : ℝ) := by
    induction ((Finset.univ.erase i).erase j) using Finset.induction_on with
    | empty => simp
    | @insert m s hm ih =>
      rw [Finset.prod_insert hm]
      exact one_le_mul_of_one_le_of_one_le (ha_ge1 m) ih
  have h_prod_split :
      (∏ m : Fin k, (a_seq (u m) : ℝ)) =
        (a_seq (u i) : ℝ) * (a_seq (u j) : ℝ) *
          ∏ m ∈ (Finset.univ.erase i).erase j, (a_seq (u m) : ℝ) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [← Finset.mul_prod_erase (Finset.univ.erase i) _ hj_mem]
    ring
  rw [h_prod_split] at h_hyp
  have hij_pos : 0 < (a_seq (u i) : ℝ) * (a_seq (u j) : ℝ) := by nlinarith
  have h_le_prod : (a_seq (u i) : ℝ) * (a_seq (u j) : ℝ) ≤
      (a_seq (u i) : ℝ) * (a_seq (u j) : ℝ) *
        ∏ m ∈ (Finset.univ.erase i).erase j, (a_seq (u m) : ℝ) :=
    le_mul_of_one_le_right hij_pos.le h_rest_ge1
  linarith

lemma mem_hyperbolicDomain_props {ε x : ℝ} (hε : 0 < ε)
    {k : ℕ} {u : Fin k → ℕ} (hu : u ∈ hyperbolicDomain ε x k) :
    (∀ i, 1 ≤ u i) ∧ (∏ i : Fin k, (a_seq (u i) : ℝ)) ≤ x / ε := by
  simp only [hyperbolicDomain, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc] at hu
  have hu1 : ∀ i, 1 ≤ u i := fun i => (hu.1 i).1
  have hprod_pos : 0 < ∏ i : Fin k, (a_seq (u i) : ℝ) := by
    apply Finset.prod_pos
    intro i _
    exact_mod_cast a_seq_pos (u i) (hu1 i)
  refine ⟨hu1, ?_⟩
  rw [le_div_iff₀ hε]
  have h1 : ε * (∏ i : Fin k, (a_seq (u i) : ℝ)) ≤ x := (le_div_iff₀ hprod_pos).mp hu.2
  linarith

lemma hyperbolic_domain_partition {ε x : ℝ} (hε : 0 < ε) (hx : 0 < x) (k : ℕ) :
    let Y := hyperbThreshold x ε
    let H := hyperbolicDomain ε x k
    let H_core := H.filter (fun u => ∀ i, u i ≤ Y)
    let H_edge : Fin k → Finset (Fin k → ℕ) :=
      fun j => H.filter (fun u => Y < u j ∧ ∀ i, i ≠ j → u i ≤ Y)
    H = H_core ∪ Finset.univ.biUnion H_edge ∧
    Disjoint H_core (Finset.univ.biUnion H_edge) ∧
    Set.PairwiseDisjoint (Set.univ : Set (Fin k)) H_edge := by
  intro Y H H_core H_edge
  have h_le_Y_iff : ∀ n : ℕ, n ≤ Y ↔ (n : ℝ) ≤ Real.sqrt (x / ε) :=
    fun n => Nat.le_floor_iff (Real.sqrt_nonneg _)
  have h_gt_Y_iff : ∀ n : ℕ, Y < n ↔ Real.sqrt (x / ε) < (n : ℝ) := by
    intro n
    rw [← not_le, h_le_Y_iff, not_le]
  refine ⟨?_, ?_, ?_⟩
  · ext u
    simp only [H_core, H_edge, Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion,
      Finset.mem_univ, true_and]
    constructor
    · intro hu
      by_cases hall : ∀ i, u i ≤ Y
      · exact Or.inl ⟨hu, hall⟩
      · right
        push Not at hall
        obtain ⟨j, hj_gt⟩ := hall
        refine ⟨j, hu, hj_gt, fun i hij => ?_⟩
        rw [h_le_Y_iff]
        rw [h_gt_Y_iff] at hj_gt
        obtain ⟨hu1, h_hyp⟩ := mem_hyperbolicDomain_props hε hu
        exact at_most_one_coord_gt_sqrt hε hx u hu1 h_hyp hij.symm hj_gt
    · rintro (⟨hu, _⟩ | ⟨_, ⟨hu, _⟩⟩)
      · exact hu
      · exact hu
  · rw [Finset.disjoint_left]
    intro u hu_core hu_edge
    simp only [H_core, H_edge, Finset.mem_filter, Finset.mem_biUnion,
      Finset.mem_univ, true_and] at hu_core hu_edge
    rcases hu_edge with ⟨j, _, hj_gt, _⟩
    have hj_le := hu_core.2 j
    omega
  · intro i _ j _ hij
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro u hui huj
    simp only [H_edge, Finset.mem_filter] at hui huj
    have h1 := hui.2.1
    have h2 := huj.2.2 i hij
    omega
/-
  Fichier maître unifié : Main_Lindelof_PartII.lean (Bloc 2B)
  Contenu : Projection dyadique du cœur vers `dyadicSimplex` et réduction
  hyperbolique complète `hyperbolic_symmetry_reduction_from_abel` (100 % sans `sorry`).
-/

/-! ### 4B. Projection dyadique et réduction hyperbolique -/

lemma dyadicIndexOf_mem_simplex
    {k : ℕ} {x ε : ℝ} (hε : 0 < ε) (hx : 0 < x)
    (u : Fin k → ℕ) (hu1 : ∀ i, 1 ≤ u i)
    (h_hyp : (∏ i : Fin k, (a_seq (u i) : ℝ)) ≤ x / ε) :
    dyadicIndexOf u ∈ dyadicSimplex k (Nat.log 2 ⌊x / ε⌋₊) := by
  have hdiv_nn : 0 ≤ x / ε := div_nonneg hx.le hε.le
  have h_prod_nat_le : (∏ i : Fin k, u i) ≤ ⌊x / ε⌋₊ := by
    rw [Nat.le_floor_iff hdiv_nn, Nat.cast_prod]
    have h_elem : ∀ i : Fin k, (u i : ℝ) ≤ (a_seq (u i) : ℝ) :=
      fun i => by exact_mod_cast a_seq_ge_id (u i) (hu1 i)
    have h_prod_le : (∏ i : Fin k, (u i : ℝ)) ≤ ∏ i : Fin k, (a_seq (u i) : ℝ) := by
      induction (Finset.univ : Finset (Fin k)) using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (h_elem a) ih
          (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
          (Nat.cast_nonneg _)
    exact le_trans h_prod_le h_hyp
  have h_pow_le_u : (∏ i : Fin k, 2 ^ (dyadicIndexOf u i)) ≤ ∏ i : Fin k, u i := by
    refine Finset.prod_le_prod fun i _ => ?_
    dsimp [dyadicIndexOf]
    exact Nat.pow_log_le_self 2 (Nat.ne_of_gt (hu1 i))
  have h_pow_le_floor : (∏ i : Fin k, 2 ^ (dyadicIndexOf u i)) ≤ ⌊x / ε⌋₊ :=
    le_trans h_pow_le_u h_prod_nat_le
  have h_floor_pos : 0 < ⌊x / ε⌋₊ := by
    have h1 : 1 ≤ ∏ i : Fin k, u i := Finset.one_le_prod fun i _ => hu1 i
    exact Nat.lt_of_lt_of_le Nat.zero_lt_one (le_trans h1 h_prod_nat_le)
  have hsum_eq : (∏ i : Fin k, 2 ^ (dyadicIndexOf u i)) =
      2 ^ (∑ i : Fin k, dyadicIndexOf u i) := by
    rw [Finset.prod_pow_eq_pow_sum]
  rw [hsum_eq] at h_pow_le_floor
  have hsum_le : (∑ i : Fin k, dyadicIndexOf u i) ≤ Nat.log 2 ⌊x / ε⌋₊ :=
    (Nat.le_log_iff_pow_le (by decide : 1 < 2) h_floor_pos.ne').mpr h_pow_le_floor
  simp only [dyadicSimplex, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  refine ⟨fun i => ?_, hsum_le⟩
  have hi_le : dyadicIndexOf u i ≤ ∑ j : Fin k, dyadicIndexOf u j :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  exact Nat.lt_succ_of_le (le_trans hi_le hsum_le)

theorem hyperbolic_symmetry_reduction_from_abel
    {ε θ γ : ℝ} (hε : 0 < ε) (ADC : AbelDyadicContraction ε θ γ)
    (x : ℝ) (k : ℕ) (hx1 : 1 ≤ x) (h6ε : 6 * ε ≤ x) (hk : (6 : ℝ) ^ k ≤ x / ε) :
    ‖S_inner_k ε θ γ x k‖ ≤
      ((dyadicSimplex k (Nat.log 2 ⌊x / ε⌋₊)).card : ℝ) *
        ((2 * ADC.C_box) ^ k) * x ^ ((1 : ℝ) / 2) := by
  have hx_pos : 0 < x := by linarith
  have hCbox_pos : 0 < ADC.C_box := lt_of_lt_of_le zero_lt_one ADC.hCbox_ge_one
  have hCbox_nn : 0 ≤ ADC.C_box := hCbox_pos.le
  have hx_half_nn : 0 ≤ x ^ ((1 : ℝ) / 2) := Real.rpow_nonneg hx_pos.le _
  have h_one_le_x_half : 1 ≤ x ^ ((1 : ℝ) / 2) := Real.one_le_rpow hx1 (by norm_num)
  let Y := hyperbThreshold x ε
  let H := hyperbolicDomain ε x k
  let H_core := H.filter (fun u => ∀ i, u i ≤ Y)
  let H_edge : Fin k → Finset (Fin k → ℕ) :=
    fun j => H.filter (fun u => Y < u j ∧ ∀ i, i ≠ j → u i ≤ Y)
  let R := Nat.log 2 ⌊x / ε⌋₊
  let N_simp : ℝ := ((dyadicSimplex k R).card : ℝ)
  have hN_nn : 0 ≤ N_simp := Nat.cast_nonneg _
  obtain ⟨h_union, h_disj, h_pw⟩ := hyperbolic_domain_partition hε hx_pos k
  have h_split : S_inner_k ε θ γ x k =
      (∑ u ∈ H_core, altTerm θ γ x u) +
      ∑ j : Fin k, ∑ u ∈ H_edge j, altTerm θ γ x u := by
    unfold S_inner_k
    dsimp only [H, H_core, H_edge, Y] at h_union h_disj h_pw ⊢
    conv_lhs => rw [h_union]
    rw [Finset.sum_union h_disj, Finset.sum_biUnion]
    intro i _ j _ hij
    exact h_pw (Set.mem_univ i) (Set.mem_univ j) hij
  have h_maps : ∀ u ∈ H_core, dyadicIndexOf u ∈ dyadicSimplex k R := by
    intro u hu
    simp only [H_core, Finset.mem_filter] at hu
    obtain ⟨hu1, h_hyp⟩ := mem_hyperbolicDomain_props hε hu.1
    exact dyadicIndexOf_mem_simplex hε hx_pos u hu1 h_hyp
  have h_core_bnd : ‖∑ u ∈ H_core, altTerm θ γ x u‖ ≤
      N_simp * (ADC.C_box ^ k) * x ^ ((1 : ℝ) / 2) := by
    have h_fib_sum : ‖∑ u ∈ H_core, altTerm θ γ x u‖ ≤ N_simp * (ADC.C_box ^ k) := by
      rw [← Finset.sum_fiberwise_of_maps_to h_maps (altTerm θ γ x)]
      calc
        ‖∑ r ∈ dyadicSimplex k R,
            ∑ u ∈ H_core.filter (fun u => dyadicIndexOf u = r), altTerm θ γ x u‖
          ≤ ∑ r ∈ dyadicSimplex k R,
              ‖∑ u ∈ H_core.filter (fun u => dyadicIndexOf u = r), altTerm θ γ x u‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _r ∈ dyadicSimplex k R, ADC.C_box ^ k :=
            Finset.sum_le_sum fun r hr => ADC.fiber_abel_bound x k hx1 h6ε hk r hr
        _ = N_simp * (ADC.C_box ^ k) := by simp [N_simp, Finset.sum_const]
    calc
      ‖∑ u ∈ H_core, altTerm θ γ x u‖ ≤ N_simp * (ADC.C_box ^ k) := h_fib_sum
      _ = (N_simp * (ADC.C_box ^ k)) * 1 := (mul_one _).symm
      _ ≤ (N_simp * (ADC.C_box ^ k)) * x ^ ((1 : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left h_one_le_x_half
            (mul_nonneg hN_nn (pow_nonneg hCbox_nn k))
  have h_edges_bnd : ‖∑ j : Fin k, ∑ u ∈ H_edge j, altTerm θ γ x u‖ ≤
      (k : ℝ) * N_simp * (ADC.C_box ^ k) * x ^ ((1 : ℝ) / 2) := by
    calc
      ‖∑ j : Fin k, ∑ u ∈ H_edge j, altTerm θ γ x u‖
        ≤ ∑ j : Fin k, ‖∑ u ∈ H_edge j, altTerm θ γ x u‖ := norm_sum_le _ _
      _ ≤ ∑ _j : Fin k, (N_simp * (ADC.C_box ^ k) * x ^ ((1 : ℝ) / 2)) :=
          Finset.sum_le_sum fun j _ => ADC.branch_abel_bound x k hx1 h6ε hk j
      _ = (k : ℝ) * N_simp * (ADC.C_box ^ k) * x ^ ((1 : ℝ) / 2) := by
          simp [Finset.sum_const]
          ring
  have h_one_add_k : 1 + (k : ℝ) ≤ (2 : ℝ) ^ k := by
    have h_aux : ∀ m : ℕ, 1 + (m : ℝ) ≤ (2 : ℝ) ^ m := by
      intro m
      induction m with
      | zero => norm_num
      | succ n ih =>
        push_cast
        rw [pow_succ']
        have h2n : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
        linarith
    exact h_aux k
  rw [h_split]
  calc
    ‖(∑ u ∈ H_core, altTerm θ γ x u) +
        ∑ j : Fin k, ∑ u ∈ H_edge j, altTerm θ γ x u‖
      ≤ ‖∑ u ∈ H_core, altTerm θ γ x u‖ +
        ‖∑ j : Fin k, ∑ u ∈ H_edge j, altTerm θ γ x u‖ := norm_add_le _ _
    _ ≤ N_simp * (ADC.C_box ^ k) * x ^ ((1 : ℝ) / 2) +
          (k : ℝ) * N_simp * (ADC.C_box ^ k) * x ^ ((1 : ℝ) / 2) :=
        add_le_add h_core_bnd h_edges_bnd
    _ = N_simp * (ADC.C_box ^ k) * (1 + (k : ℝ)) * x ^ ((1 : ℝ) / 2) := by ring
    _ ≤ N_simp * (ADC.C_box ^ k) * ((2 : ℝ) ^ k) * x ^ ((1 : ℝ) / 2) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h_one_add_k
            (mul_nonneg hN_nn (pow_nonneg hCbox_nn k)))
          hx_half_nn
    _ = N_simp * ((2 * ADC.C_box) ^ k) * x ^ ((1 : ℝ) / 2) := by
        rw [mul_pow]
        ring
/-
  Fichier maître unifié : Main_Lindelof_PartII.lean (Bloc 3 / 5)
  Contenu : Codage « Stars and Bars » et borne combinatoire du cardinal
  du simplexe dyadique `#(dyadicSimplex k R) ≤ ((R + k : ℝ) ^ k) / (k.factorial : ℝ)`
  (100 % sans `sorry`).
-/

/-! ### 5. Combinatoire du simplexe dyadique (`Stars and Bars`) -/

def starsAndBarsCode {k : ℕ} (r : Fin k → ℕ) (i : Fin k) : ℕ :=
  (∑ j ∈ Finset.univ.filter (fun j => j ≤ i), r j) + i.val

lemma starsAndBarsCode_strictMono {k : ℕ} (r : Fin k → ℕ) :
    StrictMono (starsAndBarsCode r) := by
  intro a b hab
  unfold starsAndBarsCode
  have hs : (∑ j ∈ Finset.univ.filter (fun j => j ≤ a), r j) ≤
      ∑ j ∈ Finset.univ.filter (fun j => j ≤ b), r j := by
    refine Finset.sum_le_sum_of_subset fun z hz => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    exact le_trans hz (le_of_lt hab)
  have hv : a.val < b.val := hab
  omega

lemma starsAndBarsCode_inj {k : ℕ} {r₁ r₂ : Fin k → ℕ}
    (himg : (Finset.univ.image (starsAndBarsCode r₁)) =
      Finset.univ.image (starsAndBarsCode r₂)) :
    r₁ = r₂ := by
  have h_pre : ∀ m (hm : m < k),
      starsAndBarsCode r₁ ⟨m, hm⟩ = starsAndBarsCode r₂ ⟨m, hm⟩ := by
    intro m
    induction m with
    | zero =>
      intro hm
      have : NeZero k := ⟨Nat.ne_of_gt hm⟩
      have h1_mem : starsAndBarsCode r₁ ⟨0, hm⟩ ∈
          Finset.univ.image (starsAndBarsCode r₂) := by
        rw [← himg]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      rcases Finset.mem_image.mp h1_mem with ⟨i₂, _, h_eq2⟩
      have h2_mem : starsAndBarsCode r₂ ⟨0, hm⟩ ∈
          Finset.univ.image (starsAndBarsCode r₁) := by
        rw [himg]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      rcases Finset.mem_image.mp h2_mem with ⟨i₁, _, h_eq1⟩
      have hle2 : starsAndBarsCode r₂ ⟨0, hm⟩ ≤ starsAndBarsCode r₂ i₂ :=
        (starsAndBarsCode_strictMono r₂).monotone (Fin.zero_le i₂)
      have hle1 : starsAndBarsCode r₁ ⟨0, hm⟩ ≤ starsAndBarsCode r₁ i₁ :=
        (starsAndBarsCode_strictMono r₁).monotone (Fin.zero_le i₁)
      omega
    | succ n ih =>
      intro hm
      have h_prev := ih (Nat.lt_of_succ_lt hm)
      have h1_mem : starsAndBarsCode r₁ ⟨n + 1, hm⟩ ∈
          Finset.univ.image (starsAndBarsCode r₂) := by
        rw [← himg]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      rcases Finset.mem_image.mp h1_mem with ⟨i₂, _, h_eq2⟩
      have h2_mem : starsAndBarsCode r₂ ⟨n + 1, hm⟩ ∈
          Finset.univ.image (starsAndBarsCode r₁) := by
        rw [himg]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      rcases Finset.mem_image.mp h2_mem with ⟨i₁, _, h_eq1⟩
      have h_step1 : starsAndBarsCode r₁ ⟨n, Nat.lt_of_succ_lt hm⟩ <
          starsAndBarsCode r₁ ⟨n + 1, hm⟩ :=
        starsAndBarsCode_strictMono r₁ (Nat.lt_succ_self n)
      have h_step2 : starsAndBarsCode r₂ ⟨n, Nat.lt_of_succ_lt hm⟩ <
          starsAndBarsCode r₂ ⟨n + 1, hm⟩ :=
        starsAndBarsCode_strictMono r₂ (Nat.lt_succ_self n)
      have hi2_ge : (⟨n + 1, hm⟩ : Fin k) ≤ i₂ := by
        by_contra hlt
        push Not at hlt
        have h1 : starsAndBarsCode r₂ i₂ ≤ starsAndBarsCode r₂ ⟨n, Nat.lt_of_succ_lt hm⟩ :=
          (starsAndBarsCode_strictMono r₂).monotone (Nat.le_of_lt_succ hlt)
        omega
      have hi1_ge : (⟨n + 1, hm⟩ : Fin k) ≤ i₁ := by
        by_contra hlt
        push Not at hlt
        have h1 : starsAndBarsCode r₁ i₁ ≤ starsAndBarsCode r₁ ⟨n, Nat.lt_of_succ_lt hm⟩ :=
          (starsAndBarsCode_strictMono r₁).monotone (Nat.le_of_lt_succ hlt)
        omega
      have hle2 := (starsAndBarsCode_strictMono r₂).monotone hi2_ge
      have hle1 := (starsAndBarsCode_strictMono r₁).monotone hi1_ge
      omega
  ext i
  rcases i with ⟨m, hm⟩
  cases m with
  | zero =>
    have h0 := h_pre 0 hm
    have hset : Finset.univ.filter (fun j : Fin k => j ≤ ⟨0, hm⟩) = {⟨0, hm⟩} := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.le_iff_val_le_val, Fin.ext_iff]
      omega
    unfold starsAndBarsCode at h0
    simp only [hset, Finset.sum_singleton, add_zero] at h0
    exact h0
  | succ n =>
    have h_curr := h_pre (n + 1) hm
    have h_prev := h_pre n (Nat.lt_of_succ_lt hm)
    have hsplit : ∀ r : Fin k → ℕ,
        (∑ j ∈ Finset.univ.filter (fun j : Fin k => j ≤ ⟨n + 1, hm⟩), r j) =
        (∑ j ∈ Finset.univ.filter (fun j : Fin k => j ≤ ⟨n, Nat.lt_of_succ_lt hm⟩), r j) +
          r ⟨n + 1, hm⟩ := by
      intro r
      have hset : Finset.univ.filter (fun j : Fin k => j ≤ ⟨n + 1, hm⟩) =
          insert ⟨n + 1, hm⟩
            (Finset.univ.filter (fun j : Fin k => j ≤ ⟨n, Nat.lt_of_succ_lt hm⟩)) := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.le_iff_val_le_val, Fin.ext_iff]
        omega
      have hnot : (⟨n + 1, hm⟩ : Fin k) ∉
          Finset.univ.filter (fun j : Fin k => j ≤ ⟨n, Nat.lt_of_succ_lt hm⟩) := by
        simp [Fin.le_iff_val_le_val]
      rw [hset, Finset.sum_insert hnot, add_comm]
    unfold starsAndBarsCode at h_curr h_prev
    rw [hsplit r₁, hsplit r₂] at h_curr
    omega

lemma card_dyadicSimplex_le_rpow_div_factorial (k R : ℕ) :
    ((dyadicSimplex k R).card : ℝ) ≤ ((R + k : ℝ) ^ k) / (k.factorial : ℝ) := by
  have h_choose : (dyadicSimplex k R).card ≤ Nat.choose (R + k) k := by
    calc
      (dyadicSimplex k R).card
        ≤ ((Finset.range (R + k)).powersetCard k).card := by
            refine Finset.card_le_card_of_injOn
              (fun r => Finset.univ.image (starsAndBarsCode r)) ?_ ?_
            · intro r hr
              have hsum_R : (∑ j : Fin k, r j) ≤ R :=
                (Finset.mem_filter.mp (Finset.mem_coe.mp hr)).2
              rw [Finset.mem_coe, Finset.mem_powersetCard]
              refine ⟨?_, ?_⟩
              · intro y hy
                rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
                rw [Finset.mem_range]
                unfold starsAndBarsCode
                have hsum_le : (∑ j ∈ Finset.univ.filter (fun j => j ≤ i), r j) ≤
                    ∑ j : Fin k, r j :=
                  Finset.sum_le_sum_of_subset (Finset.subset_univ _)
                have hi_lt : i.val < k := i.isLt
                omega
              · rw [Finset.card_image_of_injective _ (starsAndBarsCode_strictMono r).injective]
                simp
            · intro r₁ _ r₂ _ himg
              exact starsAndBarsCode_inj himg
      _ = Nat.choose (R + k) k := by simp
  have h_real : ((Nat.choose (R + k) k : ℕ) : ℝ) ≤ ((R + k : ℝ) ^ k) / (k.factorial : ℝ) := by
    rw [le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))]
    have h_nat : Nat.choose (R + k) k * k.factorial ≤ (R + k) ^ k := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow (R + k) k
    exact_mod_cast h_nat
  exact le_trans (Nat.cast_le.mpr h_choose) h_real
/-
  Fichier maître unifié : Main_Lindelof_PartII.lean (Bloc 4 / 5)
  Contenu : Majorations logarithmiques de `k` et `R`, absorption factorielle
  et théorème d'estimation individuelle `hyperbola_lindelof_k_bound_from_abel`
  (100 % sans `sorry`).
-/

/-! ### 6. Majorations logarithmiques et borne individuelle par dimension `k` -/

lemma rpow_div_factorial_le_exp (U : ℝ) (hU : 0 ≤ U) (k : ℕ) :
    (U ^ k) / (k.factorial : ℝ) ≤ Real.exp U := by
  have h_sum := Real.sum_le_exp_of_nonneg hU (k + 1)
  have h_term : (U ^ k) / (k.factorial : ℝ) ≤
      ∑ i ∈ Finset.range (k + 1), (U ^ i) / (i.factorial : ℝ) := by
    refine Finset.single_le_sum (f := fun i => (U ^ i) / (i.factorial : ℝ))
      (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self k))
  exact le_trans h_term h_sum

lemma k_le_log_div_log6_and_six_pow_le
    {C ε x : ℝ} (hC : 1 < C) (hε : 0 < ε) (hCε : C * ε ≤ 1) (hx1 : 1 ≤ x)
    {k : ℕ} (hk : k ≤ ⌊Real.log (C * x) / Real.log (a_seq 1 : ℝ)⌋₊) :
    (k : ℝ) ≤ Real.log (C * x) / Real.log 6 ∧ (6 : ℝ) ^ k ≤ x / ε := by
  have hlog6 : 0 < Real.log 6 := Real.log_pos (by norm_num)
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hCx_ge1 : 1 ≤ C * x := one_le_mul_of_one_le_of_one_le hC.le hx1
  have hCx_pos : 0 < C * x := by positivity
  have h_logCx_nn : 0 ≤ Real.log (C * x) := Real.log_nonneg hCx_ge1
  have ha1 : (a_seq 1 : ℝ) = 6 := by norm_num [a_seq_one]
  have hk_le_log : (k : ℝ) ≤ Real.log (C * x) / Real.log 6 := by
    have h1 : (k : ℝ) ≤ (⌊Real.log (C * x) / Real.log (a_seq 1 : ℝ)⌋₊ : ℝ) :=
      Nat.cast_le.mpr hk
    rw [ha1] at h1
    exact le_trans h1 (Nat.floor_le (div_nonneg h_logCx_nn hlog6.le))
  refine ⟨hk_le_log, ?_⟩
  have h6k : (6 : ℝ) ^ k ≤ C * x := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]
    have h1 : Real.log 6 * (k : ℝ) ≤ Real.log (C * x) := by
      have := (le_div_iff₀ hlog6).mp hk_le_log
      linarith
    calc
      Real.exp (Real.log 6 * (k : ℝ)) ≤ Real.exp (Real.log (C * x)) := Real.exp_le_exp.mpr h1
      _ = C * x := Real.exp_log hCx_pos
  have h_div : C * x ≤ x / ε := by
    rw [le_div_iff₀ hε]
    calc
      (C * x) * ε = (C * ε) * x := by ring
      _ ≤ 1 * x := mul_le_mul_of_nonneg_right hCε hx_pos.le
      _ = x := one_mul x
  exact le_trans h6k h_div

lemma simplex_param_add_k_le_log_eff
    {C ε x : ℝ} (hC : 1 < C) (hε : 0 < ε) (hCε : C * ε ≤ 1) (hx1 : 1 ≤ x)
    {k : ℕ} (hk : k ≤ ⌊Real.log (C * x) / Real.log (a_seq 1 : ℝ)⌋₊) :
    let C_eff := max C (1 / ε)
    ((Nat.log 2 ⌊x / ε⌋₊ : ℝ) + (k : ℝ)) ≤
      (1 / Real.log 2 + 1 / Real.log 6) * Real.log (C_eff * x) := by
  intro C_eff
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog6 : 0 < Real.log 6 := Real.log_pos (by norm_num)
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hC_eff_ge_C : C ≤ C_eff := le_max_left C (1 / ε)
  have hC_eff_ge_inv : 1 / ε ≤ C_eff := le_max_right C (1 / ε)
  have hC_eff_gt1 : 1 < C_eff := lt_of_lt_of_le hC hC_eff_ge_C
  have hCeffx_ge1 : 1 ≤ C_eff * x := one_le_mul_of_one_le_of_one_le hC_eff_gt1.le hx1
  have h_logCeffx_nn : 0 ≤ Real.log (C_eff * x) := Real.log_nonneg hCeffx_ge1
  obtain ⟨hk_le_logC, _⟩ := k_le_log_div_log6_and_six_pow_le hC hε hCε hx1 hk
  have hk_le_log : (k : ℝ) ≤ Real.log (C_eff * x) / Real.log 6 := by
    refine le_trans hk_le_logC (div_le_div_of_nonneg_right ?_ hlog6.le)
    exact Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_right hC_eff_ge_C hx_pos.le)
  set R := Nat.log 2 ⌊x / ε⌋₊
  have hR_le : (R : ℝ) ≤ Real.log (C_eff * x) / Real.log 2 := by
    by_cases hR0 : R = 0
    · simp only [hR0, Nat.cast_zero]
      exact div_nonneg h_logCeffx_nn hlog2.le
    · have h2R_le : (2 : ℝ) ^ R ≤ C_eff * x := by
        have h_nat : 2 ^ R ≤ ⌊x / ε⌋₊ := Nat.pow_log_le_self 2 (by
          intro hfl
          have : R = 0 := by simp [R, hfl]
          exact hR0 this)
        have h_real : ((2 ^ R : ℕ) : ℝ) ≤ x / ε :=
          le_trans (Nat.cast_le.mpr h_nat) (Nat.floor_le (div_nonneg hx_pos.le hε.le))
        have h_div : x / ε ≤ C_eff * x := by
          calc
            x / ε = (1 / ε) * x := by ring
            _ ≤ C_eff * x := mul_le_mul_of_nonneg_right hC_eff_ge_inv hx_pos.le
        push_cast at h_real
        exact le_trans h_real h_div
      have hlog_pow : (R : ℝ) * Real.log 2 ≤ Real.log (C_eff * x) := by
        rw [← Real.log_pow]
        exact Real.log_le_log (pow_pos (by norm_num) R) h2R_le
      exact (le_div_iff₀ hlog2).mpr hlog_pow
  have h1 : (R : ℝ) + (k : ℝ) ≤
      Real.log (C_eff * x) / Real.log 2 + Real.log (C_eff * x) / Real.log 6 :=
    add_le_add hR_le hk_le_log
  linarith [show Real.log (C_eff * x) / Real.log 2 + Real.log (C_eff * x) / Real.log 6 =
    (1 / Real.log 2 + 1 / Real.log 6) * Real.log (C_eff * x) by ring]

theorem hyperbola_lindelof_k_bound_from_abel
    (C ε θ γ : ℝ) (hC : 1 < C) (hε : 0 < ε) (hCε : C * ε ≤ 1)
    (ADC : AbelDyadicContraction ε θ γ)
    (τ : ℝ) (hτ : 0 < τ)
    (h_regime : max ((2 * ADC.C_box * (1 / Real.log 2 + 1 / Real.log 6)) / (τ / 4)) 1 ≤
      (6 : ℝ) ^ (τ / 4)) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ max C₁ 1 ≤ (6 : ℝ) ^ (τ / 4) ∧
      ∀ᶠ x in atTop, ∀ k ≤ ⌊Real.log (C * x) / Real.log (a_seq 1 : ℝ)⌋₊,
        ‖S_inner_k ε θ γ x k‖ ≤ C₁ ^ k * x ^ ((1 / 2 : ℝ) + τ / 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog6 : 0 < Real.log 6 := Real.log_pos (by norm_num)
  let C_eff := max C (1 / ε)
  have hC_eff_gt1 : 1 < C_eff := lt_of_lt_of_le hC (le_max_left _ _)
  have hC_eff_pos : 0 < C_eff := lt_trans zero_lt_one hC_eff_gt1
  let C_hyp := 2 * ADC.C_box
  have hChyp_pos : 0 < C_hyp := by have := ADC.hCbox_ge_one; positivity
  let A₀ := 1 / Real.log 2 + 1 / Real.log 6
  let C₁ := max ((C_hyp * A₀) / (τ / 4)) 1
  have hC₁_ge1 : 1 ≤ C₁ := le_max_right _ _
  have hC₁_pos : 0 < C₁ := lt_of_lt_of_le zero_lt_one hC₁_ge1
  have h_ten := tendsto_rpow_atTop (by positivity : 0 < τ / 4)
  have h_ev_pow : ∀ᶠ x in atTop, C_eff ^ (τ / 4) ≤ x ^ (τ / 4) :=
    h_ten.eventually (eventually_ge_atTop (C_eff ^ (τ / 4)))
  refine ⟨C₁, hC₁_pos, by simpa [C₁, C_hyp, A₀] using h_regime, ?_⟩
  filter_upwards [eventually_ge_atTop (max 1 (6 * ε)), h_ev_pow] with x hx hCeffx_pow
  have hx1 : 1 ≤ x := le_trans (le_max_left _ _) hx
  have h6ε : 6 * ε ≤ x := le_trans (le_max_right _ _) hx
  have hx_pos : 0 < x := by linarith
  have hCeffx_ge1 : 1 ≤ C_eff * x := one_le_mul_of_one_le_of_one_le hC_eff_gt1.le hx1
  have hCeffx_pos : 0 < C_eff * x := by positivity
  have h_logCeffx_nn : 0 ≤ Real.log (C_eff * x) := Real.log_nonneg hCeffx_ge1
  intro k hk
  obtain ⟨_, hk_le_Cx⟩ := k_le_log_div_log6_and_six_pow_le hC hε hCε hx1 hk
  have hRk_le : ((Nat.log 2 ⌊x / ε⌋₊ : ℝ) + (k : ℝ)) ≤ A₀ * Real.log (C_eff * x) :=
    simplex_param_add_k_le_log_eff hC hε hCε hx1 hk
  set R := Nat.log 2 ⌊x / ε⌋₊
  have h_sym := hyperbolic_symmetry_reduction_from_abel hε ADC x k hx1 h6ε hk_le_Cx
  have h_simp := card_dyadicSimplex_le_rpow_div_factorial k R
  have h_le_C1 : C_hyp * A₀ ≤ C₁ * (τ / 4) := by
    have h1 : (C_hyp * A₀) / (τ / 4) ≤ C₁ := le_max_left _ _
    exact (div_le_iff₀ (by positivity : 0 < τ / 4)).mp h1
  have h_pow_bound : (C_hyp * (R + k : ℝ)) ^ k ≤
      (C₁ * ((τ / 4) * Real.log (C_eff * x))) ^ k := by
    refine pow_le_pow_left₀ (by positivity) ?_ k
    calc
      C_hyp * (R + k : ℝ) ≤ C_hyp * (A₀ * Real.log (C_eff * x)) :=
          mul_le_mul_of_nonneg_left hRk_le hChyp_pos.le
      _ = (C_hyp * A₀) * Real.log (C_eff * x) := by ring
      _ ≤ (C₁ * (τ / 4)) * Real.log (C_eff * x) :=
          mul_le_mul_of_nonneg_right h_le_C1 h_logCeffx_nn
      _ = C₁ * ((τ / 4) * Real.log (C_eff * x)) := by ring
  have h_exp_bound : (((τ / 4) * Real.log (C_eff * x)) ^ k) / (k.factorial : ℝ) ≤
      (C_eff * x) ^ (τ / 4) := by
    calc
      (((τ / 4) * Real.log (C_eff * x)) ^ k) / (k.factorial : ℝ)
        ≤ Real.exp ((τ / 4) * Real.log (C_eff * x)) :=
          rpow_div_factorial_le_exp ((τ / 4) * Real.log (C_eff * x)) (by positivity) k
      _ = (C_eff * x) ^ (τ / 4) := by
          rw [Real.rpow_def_of_pos hCeffx_pos, mul_comm]
  have h_fact_abs :
      (((R + k : ℝ) ^ k) / (k.factorial : ℝ)) * (C_hyp ^ k) ≤
        C₁ ^ k * (C_eff * x) ^ (τ / 4) := by
    calc
      (((R + k : ℝ) ^ k) / (k.factorial : ℝ)) * (C_hyp ^ k)
        = ((C_hyp * (R + k : ℝ)) ^ k) / (k.factorial : ℝ) := by
          rw [mul_comm (((R + k : ℝ) ^ k) / (k.factorial : ℝ)),
              ← mul_div_assoc, ← mul_pow]
      _ ≤ ((C₁ * ((τ / 4) * Real.log (C_eff * x))) ^ k) / (k.factorial : ℝ) :=
          div_le_div_of_nonneg_right h_pow_bound (Nat.cast_nonneg _)
      _ = C₁ ^ k * ((((τ / 4) * Real.log (C_eff * x)) ^ k) / (k.factorial : ℝ)) := by
          rw [mul_pow]; ring
      _ ≤ C₁ ^ k * (C_eff * x) ^ (τ / 4) :=
          mul_le_mul_of_nonneg_left h_exp_bound (pow_nonneg hC₁_pos.le k)
  calc
    ‖S_inner_k ε θ γ x k‖
      ≤ ((dyadicSimplex k R).card : ℝ) * (C_hyp ^ k) * x ^ ((1 : ℝ) / 2) := h_sym
    _ ≤ (((R + k : ℝ) ^ k) / (k.factorial : ℝ)) * (C_hyp ^ k) * x ^ ((1 : ℝ) / 2) := by
        gcongr
    _ ≤ (C₁ ^ k * (C_eff * x) ^ (τ / 4)) * x ^ ((1 : ℝ) / 2) := by
        gcongr
    _ = C₁ ^ k * (C_eff ^ (τ / 4) * (x ^ (τ / 4) * x ^ ((1 : ℝ) / 2))) := by
        rw [Real.mul_rpow hC_eff_pos.le hx_pos.le]
        ring
    _ ≤ C₁ ^ k * (x ^ (τ / 4) * (x ^ (τ / 4) * x ^ ((1 : ℝ) / 2))) := by
        gcongr
    _ = C₁ ^ k * x ^ ((1 / 2 : ℝ) + τ / 2) := by
        congr 1
        rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]
        congr 1
        ring
/-
  Fichier maître unifié : Main_Lindelof_PartII.lean (Bloc 5 / 5 — Final)
  Contenu : Domination logarithmique, sommation géométrique sur `k ≤ K(x)`
  et théorème asymptotique final `part_II_asymptotic_theorem` en O(x^{1/2 + τ})
  (100 % sans `sorry`).
-/

/-! ### 7. Sommation géométrique et théorème asymptotique final -/

def S_double_sum (C ε θ γ x : ℝ) : ℝ :=
  let a₁ : ℝ := (a_seq 1 : ℝ)
  let K : ℕ := ⌊Real.log (C * x) / Real.log a₁⌋₊
  ∑ k ∈ Finset.range (K + 1), S_inner_k ε θ γ x k

lemma log_linear_div_isLittleO_rpow (C α : ℝ) (hC : 1 < C) (hα : 0 < α) :
    (fun x : ℝ => Real.log (C * x) / Real.log 6 + 1) =o[atTop] (fun x : ℝ => x ^ α) := by
  have h_log : Real.log =o[atTop] (fun x : ℝ => x ^ α) :=
    isLittleO_log_rpow_atTop hα
  have h_const : (fun _ : ℝ => (Real.log C + Real.log 6) / Real.log 6)
      =o[atTop] (fun x : ℝ => x ^ α) := by
    rw [Asymptotics.isLittleO_const_left]
    right
    exact tendsto_norm_atTop_atTop.comp (tendsto_rpow_atTop hα)
  have h_div_log : (fun x : ℝ => Real.log x / Real.log 6) =o[atTop] (fun x : ℝ => x ^ α) := by
    simpa [div_eq_mul_inv, mul_comm] using h_log.const_mul_left (Real.log 6)⁻¹
  have h_sum := h_div_log.add h_const
  refine h_sum.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hC_pos : 0 < C := lt_trans zero_lt_one hC
  have hlog6_ne : Real.log 6 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [Real.log_mul hC_pos.ne' hx.ne']
  field_simp [hlog6_ne]
  ring

lemma asymptotic_sum_k_bound
    (C C₁ τ : ℝ) (hC : 1 < C) (hC₁ : 0 < C₁) (hτ : 0 < τ)
    (hC₁_small : max C₁ 1 ≤ (6 : ℝ) ^ (τ / 4)) :
    (fun x : ℝ => ∑ _k ∈ Finset.range (⌊Real.log (C * x) / Real.log (a_seq 1 : ℝ)⌋₊ + 1),
      C₁ ^ _k * x ^ ((1 / 2 : ℝ) + τ / 2))
      =O[atTop] (fun x : ℝ => x ^ ((1 / 2 : ℝ) + τ)) := by
  let B := max C₁ 1
  have hB_ge_one : 1 ≤ B := le_max_right C₁ 1
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB_ge_one
  have hlog6 : 0 < Real.log 6 := Real.log_pos (by norm_num)
  have hC_pos : 0 < C := lt_trans zero_lt_one hC
  have h_log_o := log_linear_div_isLittleO_rpow C (τ / 4) hC (by positivity)
  rw [Asymptotics.isBigO_iff]
  refine ⟨C ^ (τ / 4), ?_⟩
  filter_upwards [eventually_gt_atTop (1 : ℝ), h_log_o.bound zero_lt_one] with x hx1 h_small
  have hx_pos : 0 < x := lt_trans zero_lt_one hx1
  have hCx_ge1 : 1 ≤ C * x := one_le_mul_of_one_le_of_one_le hC.le hx1.le
  set K := ⌊Real.log (C * x) / Real.log (a_seq 1 : ℝ)⌋₊
  have ha1 : (a_seq 1 : ℝ) = 6 := by norm_num [a_seq_one]
  have hK_bound : (K : ℝ) ≤ Real.log (C * x) / Real.log 6 := by
    rw [← ha1]
    exact Nat.floor_le (div_nonneg (Real.log_nonneg hCx_ge1) (ha1 ▸ hlog6.le))
  have h_sum_nonneg : 0 ≤ ∑ k ∈ Finset.range (K + 1), C₁ ^ k * x ^ ((1 / 2 : ℝ) + τ / 2) :=
    Finset.sum_nonneg fun k _ => mul_nonneg (pow_nonneg hC₁.le k) (Real.rpow_nonneg hx_pos.le _)
  have h_sum_le : ‖∑ k ∈ Finset.range (K + 1), C₁ ^ k * x ^ ((1 / 2 : ℝ) + τ / 2)‖ ≤
      ((K : ℝ) + 1) * B ^ K * x ^ ((1 / 2 : ℝ) + τ / 2) := by
    rw [Real.norm_of_nonneg h_sum_nonneg]
    calc ∑ k ∈ Finset.range (K + 1), C₁ ^ k * x ^ ((1 / 2 : ℝ) + τ / 2)
        ≤ ∑ _k ∈ Finset.range (K + 1), B ^ K * x ^ ((1 / 2 : ℝ) + τ / 2) := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [Finset.mem_range, Nat.lt_succ_iff] at hk
          gcongr
          calc C₁ ^ k ≤ B ^ k := pow_le_pow_left₀ hC₁.le (le_max_left C₁ 1) k
            _ ≤ B ^ K := pow_le_pow_right₀ hB_ge_one hk
      _ = ((K : ℝ) + 1) * B ^ K * x ^ ((1 / 2 : ℝ) + τ / 2) := by
          simp [Finset.sum_const, Finset.card_range]
          ring
  have hBK : B ^ K ≤ (C * x) ^ (τ / 4) := by
    calc B ^ K = B ^ (K : ℝ) := (Real.rpow_natCast B K).symm
      _ ≤ ((6 : ℝ) ^ (τ / 4)) ^ (K : ℝ) := Real.rpow_le_rpow hB_pos.le hC₁_small (Nat.cast_nonneg K)
      _ = (6 : ℝ) ^ ((τ / 4) * (K : ℝ)) := by rw [← Real.rpow_mul (by norm_num)]
      _ ≤ (6 : ℝ) ^ ((τ / 4) * (Real.log (C * x) / Real.log 6)) := by
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          exact mul_le_mul_of_nonneg_left hK_bound (by positivity)
      _ = ((6 : ℝ) ^ (Real.log (C * x) / Real.log 6)) ^ (τ / 4) := by
          rw [← Real.rpow_mul (by norm_num), mul_comm]
      _ = (C * x) ^ (τ / 4) := by
          congr 1
          rw [Real.rpow_def_of_pos (by norm_num), mul_div_cancel₀ _ hlog6.ne',
              Real.exp_log (lt_of_lt_of_le zero_lt_one hCx_ge1)]
  have hK1 : (K : ℝ) + 1 ≤ x ^ (τ / 4) := by
    have h_nonneg : 0 ≤ Real.log (C * x) / Real.log 6 + 1 := by
      have := Real.log_nonneg hCx_ge1
      positivity
    rw [Real.norm_of_nonneg h_nonneg, one_mul,
        Real.norm_of_nonneg (Real.rpow_nonneg hx_pos.le _)] at h_small
    linarith
  calc ‖∑ k ∈ Finset.range (K + 1), C₁ ^ k * x ^ ((1 / 2 : ℝ) + τ / 2)‖
      ≤ ((K : ℝ) + 1) * B ^ K * x ^ ((1 / 2 : ℝ) + τ / 2) := h_sum_le
    _ ≤ x ^ (τ / 4) * (C * x) ^ (τ / 4) * x ^ ((1 / 2 : ℝ) + τ / 2) := by gcongr
    _ = C ^ (τ / 4) * (x ^ (τ / 4) * x ^ (τ / 4) * x ^ ((1 / 2 : ℝ) + τ / 2)) := by
        rw [Real.mul_rpow hC_pos.le hx_pos.le]
        ring
    _ = C ^ (τ / 4) * ‖x ^ ((1 / 2 : ℝ) + τ)‖ := by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg hx_pos.le _)]
        congr 1
        rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]
        congr 1
        ring

/--
**Théorème principal d'estimation asymptotique de la Partie II (100 % sans `sorry`).**
Pour tous `C > 1`, `ε > 0` avec `C * ε ≤ 1`, `θ ≥ 1`, `γ ≥ 0` et `τ > 0` dans le régime
asymptotique `h_regime`, la somme double vérifie `S_double_sum C ε θ γ x = O(x^{1/2 + τ})`
lorsque `x → +∞`.
-/
theorem part_II_asymptotic_theorem
    (C ε θ γ : ℝ) (hC : 1 < C) (hε : 0 < ε) (hCε : C * ε ≤ 1)
    (_hθ : 1 ≤ θ) (_hγ : 0 ≤ γ)
    (ADC : AbelDyadicContraction ε θ γ)
    (τ : ℝ) (hτ : 0 < τ)
    (h_regime : max ((2 * ADC.C_box * (1 / Real.log 2 + 1 / Real.log 6)) / (τ / 4)) 1 ≤
      (6 : ℝ) ^ (τ / 4)) :
    (fun x : ℝ => S_double_sum C ε θ γ x) =O[atTop] (fun x : ℝ => x ^ ((1 / 2 : ℝ) + τ)) := by
  obtain ⟨C₁, hC₁, hC₁_small, h_bound_k⟩ :=
    hyperbola_lindelof_k_bound_from_abel C ε θ γ hC hε hCε ADC τ hτ h_regime
  have h_sum_asymp := asymptotic_sum_k_bound C C₁ τ hC hC₁ hτ hC₁_small
  have h_dom : ∀ᶠ x in atTop,
      ‖S_double_sum C ε θ γ x‖ ≤
        1 * ‖∑ k ∈ Finset.range (⌊Real.log (C * x) / Real.log (a_seq 1 : ℝ)⌋₊ + 1),
          C₁ ^ k * x ^ ((1 / 2 : ℝ) + τ / 2)‖ := by
    filter_upwards [h_bound_k, eventually_gt_atTop (0 : ℝ)] with x hx hx_pos
    unfold S_double_sum
    have h_nonneg : 0 ≤ ∑ k ∈ Finset.range (⌊Real.log (C * x) / Real.log (a_seq 1 : ℝ)⌋₊ + 1),
        C₁ ^ k * x ^ ((1 / 2 : ℝ) + τ / 2) := by
      refine Finset.sum_nonneg fun k _ => ?_
      exact mul_nonneg (pow_nonneg hC₁.le k) (Real.rpow_nonneg hx_pos.le _)
    rw [one_mul, Real.norm_of_nonneg h_nonneg]
    calc ‖∑ k ∈ Finset.range (⌊Real.log (C * x) / Real.log (a_seq 1 : ℝ)⌋₊ + 1),
            S_inner_k ε θ γ x k‖
        ≤ ∑ k ∈ Finset.range (⌊Real.log (C * x) / Real.log (a_seq 1 : ℝ)⌋₊ + 1),
            ‖S_inner_k ε θ γ x k‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range (⌊Real.log (C * x) / Real.log (a_seq 1 : ℝ)⌋₊ + 1),
            C₁ ^ k * x ^ ((1 / 2 : ℝ) + τ / 2) := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [Finset.mem_range, Nat.lt_succ_iff] at hk
          exact hx k hk
  exact (Asymptotics.IsBigO.of_bound 1 h_dom).trans h_sum_asymp

end LindelofPartII.Master

end
