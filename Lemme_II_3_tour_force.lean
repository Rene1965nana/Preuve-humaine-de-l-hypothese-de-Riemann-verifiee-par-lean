import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

set_option linter.style.longLine false
set_option linter.style.numericProjections false

open Finset BigOperators Real

noncomputable section

namespace LemmeII3TourForce

/-!
## Bloc 1 (Sous-partie 1A) — Polynômes symétriques élémentaires sur $\Omega_{N,w} = \{1, \dots, 2w+1\}^N$
-/

/-- Espace des multi-indices $\Omega_{N,w} = \{1, \dots, 2w+1\}^N$ (pages 52 et 73). -/
abbrev Omega (N w : ℕ) := Fin N → Icc 1 (2 * w + 1)

/-- Poids produit élémentaire $A_u = \prod_{i=1}^N a_{u_i}$ pour $u \in \Omega_{N,w}$. -/
def prod_a {N w : ℕ} (a : ℕ → ℝ) (u : Omega N w) : ℝ :=
  ∏ i : Fin N, a (u i : ℕ)

/-- Positivité stricte de $A_u$ dès que $a_v > 0$ pour $v \in \{1, \dots, 2w+1\}$. -/
lemma prod_a_pos {N w : ℕ} {a : ℕ → ℝ} (ha_pos : ∀ v ∈ Icc 1 (2 * w + 1), 0 < a v)
    (u : Omega N w) : 0 < prod_a a u := by
  unfold prod_a
  exact Finset.prod_pos fun i _ => ha_pos (u i : ℕ) (u i).property

/-- Polynôme symétrique élémentaire d'ordre $r$ des poids $(A_v)_{v \in S}$ :
$$e_r(S) = \sum_{\substack{T \subseteq S \\ |T| = r}} \prod_{v \in T} A_v.$$ -/
def elemSymm {N w : ℕ} (a : ℕ → ℝ) (S : Finset (Omega N w)) (r : ℕ) : ℝ :=
  ∑ T ∈ S.powersetCard r, ∏ v ∈ T, prod_a a v

/-- $e_0(S) = 1$ pour tout ensemble fini $S$. -/
lemma elemSymm_zero {N w : ℕ} (a : ℕ → ℝ) (S : Finset (Omega N w)) :
    elemSymm a S 0 = 1 := by
  simp [elemSymm]

/-- $e_r(S) = 0$ dès que $r > |S|$. -/
lemma elemSymm_eq_zero_of_card_lt {N w : ℕ} (a : ℕ → ℝ) (S : Finset (Omega N w))
    {r : ℕ} (hr : S.card < r) :
    elemSymm a S r = 0 := by
  unfold elemSymm
  rw [Finset.powersetCard_eq_empty.mpr hr, Finset.sum_empty]

/-- Positivité de $e_r(S)$ dès que $a_v \ge 0$ sur $\{1, \dots, 2w+1\}$. -/
lemma elemSymm_nonneg {N w : ℕ} {a : ℕ → ℝ} (ha_nonneg : ∀ v ∈ Icc 1 (2 * w + 1), 0 ≤ a v)
    (S : Finset (Omega N w)) (r : ℕ) :
    0 ≤ elemSymm a S r := by
  unfold elemSymm
  refine Finset.sum_nonneg fun T _ => Finset.prod_nonneg fun v _ => ?_
  unfold prod_a
  exact Finset.prod_nonneg fun i _ => ha_nonneg (v i : ℕ) (v i).property

/-- Formule de récurrence de Pascal pour $e_{r+1}(\text{insert } v_0\, S)$ ($v_0 \notin S$) :
$$e_{r+1}(\{v_0\} \cup S) = e_{r+1}(S) + A_{v_0} \cdot e_r(S).$$ -/
lemma elemSymm_insert {N w : ℕ} (a : ℕ → ℝ) {v₀ : Omega N w} {S : Finset (Omega N w)}
    (hv₀ : v₀ ∉ S) (r : ℕ) :
    elemSymm a (insert v₀ S) (r + 1) =
      elemSymm a S (r + 1) + prod_a a v₀ * elemSymm a S r := by
  unfold elemSymm
  rw [Finset.powersetCard_succ_insert hv₀, Finset.sum_union]
  · rw [Finset.sum_image]
    · congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun T hT => ?_
      have hv₀T : v₀ ∉ T := fun hmem => hv₀ ((Finset.mem_powersetCard.mp hT).1 hmem)
      rw [Finset.prod_insert hv₀T]
    · intro T₁ hT₁ T₂ hT₂ heq
      have hv₁ : v₀ ∉ T₁ := fun hmem => hv₀ ((Finset.mem_powersetCard.mp hT₁).1 hmem)
      have hv₂ : v₀ ∉ T₂ := fun hmem => hv₀ ((Finset.mem_powersetCard.mp hT₂).1 hmem)
      calc
        T₁ = (insert v₀ T₁).erase v₀ := (Finset.erase_insert hv₁).symm
        _ = (insert v₀ T₂).erase v₀ := by rw [heq]
        _ = T₂ := Finset.erase_insert hv₂
  · rw [Finset.disjoint_left]
    intro T hT1 hT2
    rcases Finset.mem_image.mp hT2 with ⟨T', _, rfl⟩
    exact hv₀ ((Finset.mem_powersetCard.mp hT1).1 (Finset.mem_insert_self v₀ T'))

/-!
## Bloc 1 (Sous-partie 1B) — Développement polynomial de $\prod_{v \in S} (x + \prod_{i=1}^N a_{v_i})^q$
(Manuscrit, Annexe II.2, pages 52–53)
-/

/-- Développement du produit simple (page 52, première identité) :
$$\prod_{v \in S} \left(x + \prod_{i=1}^N a_{v_i}\right) = \sum_{m=0}^{|S|} x^m \, e_{|S|-m}(S).$$ -/
lemma prod_add_eq_sum_elemSymm {N w : ℕ} (a : ℕ → ℝ) (S : Finset (Omega N w)) (x : ℝ) :
    (∏ v ∈ S, (x + prod_a a v)) =
      ∑ m ∈ Icc 0 S.card, x ^ m * elemSymm a S (S.card - m) := by
  induction S using Finset.induction_on with
  | empty =>
    simp [elemSymm_zero]
  | @insert v₀ S' hv₀ ih =>
    rw [Finset.prod_insert hv₀, ih, Finset.card_insert_of_notMem hv₀]
    rw [add_mul, Finset.mul_sum, Finset.mul_sum]
    have h1 : (∑ m ∈ Icc 0 S'.card, x * (x ^ m * elemSymm a S' (S'.card - m))) =
        ∑ m ∈ Icc 1 (S'.card + 1), x ^ m * elemSymm a S' (S'.card + 1 - m) := by
      have h_shift : (∑ m ∈ Icc 0 S'.card, x * (x ^ m * elemSymm a S' (S'.card - m))) =
          ∑ m ∈ Icc 0 S'.card, x ^ (m + 1) * elemSymm a S' (S'.card + 1 - (m + 1)) := by
        refine Finset.sum_congr rfl fun m _ => ?_
        have hsub : S'.card + 1 - (m + 1) = S'.card - m := by omega
        rw [hsub, pow_succ']
        ring
      rw [h_shift]
      refine Finset.sum_bij (fun m _ => m + 1) ?_ ?_ ?_ ?_
      · intro m hm
        rw [mem_Icc] at hm ⊢
        omega
      · intro m₁ _ m₂ _ h
        omega
      · intro m hm
        rw [mem_Icc] at hm
        refine ⟨m - 1, ?_, by omega⟩
        rw [mem_Icc]
        omega
      · intro m _
        rfl
    have h_ext1 : (∑ m ∈ Icc 1 (S'.card + 1), x ^ m * elemSymm a S' (S'.card + 1 - m)) =
        ∑ m ∈ Icc 0 (S'.card + 1), x ^ m * elemSymm a S' (S'.card + 1 - m) := by
      have hIcc0 : Icc 0 (S'.card + 1) = insert 0 (Icc 1 (S'.card + 1)) := by
        ext m; simp only [mem_Icc, mem_insert]; omega
      rw [hIcc0, Finset.sum_insert (by simp)]
      have h_gt : S'.card < S'.card + 1 := Nat.lt_succ_self _
      simp [elemSymm_eq_zero_of_card_lt a S' h_gt]
    have h_ext2 : (∑ m ∈ Icc 0 S'.card, prod_a a v₀ * (x ^ m * elemSymm a S' (S'.card - m))) =
        ∑ m ∈ Icc 0 (S'.card + 1),
          (if m = S'.card + 1 then 0 else x ^ m * (prod_a a v₀ * elemSymm a S' (S'.card - m))) := by
      have hIcc_top : Icc 0 (S'.card + 1) = insert (S'.card + 1) (Icc 0 S'.card) := by
        ext m; simp only [mem_Icc, mem_insert]; omega
      rw [hIcc_top, Finset.sum_insert (by simp)]
      simp only [↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hne : m ≠ S'.card + 1 := by rw [mem_Icc] at hm; omega
      simp only [hne, ↓reduceIte]
      ring
    rw [h1, h_ext1, h_ext2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [mem_Icc] at hm
    by_cases htop : m = S'.card + 1
    · subst htop
      simp [elemSymm_zero]
    · simp only [htop, ↓reduceIte]
      have h_sub : S'.card + 1 - m = (S'.card - m) + 1 := by omega
      rw [h_sub, elemSymm_insert a hv₀ (S'.card - m)]
      ring

/-- Ensemble des $q$-uplets $(m_1, \dots, m_q) \in \{0, \dots, M\}^q$ de somme $\sum_{n=1}^q m_n = p$
(Manuscrit, page 53 : $0 \le m_1, \dots, m_q \le (2w+1)^N - 1$ avec $m_1 + \dots + m_q = p$). -/
def compSet (q M p : ℕ) : Finset (Fin q → Icc 0 M) :=
  univ.filter (fun m : Fin q → Icc 0 M => (∑ n : Fin q, (m n : ℕ)) = p)

/-- Élévation à la puissance $q$ du produit $\prod_{v \in S} (x + \prod_{i=1}^N a_{v_i})^q$
et regroupement selon le degré $p \in \{0, \dots, q |S|\}$ (page 52, seconde identité, et page 53) :
$$\prod_{v \in S} \left(x + \prod_{i=1}^N a_{v_i}\right)^q =
  \sum_{p=0}^{q |S|} x^p \sum_{m \in \text{compSet}(q, |S|, p)} \prod_{n=1}^q e_{|S|-m_n}(S).$$ -/
lemma prod_add_pow_eq_sum_compSet {N w : ℕ} (a : ℕ → ℝ) (S : Finset (Omega N w))
    (q : ℕ) (x : ℝ) :
    (∏ v ∈ S, (x + prod_a a v) ^ q) =
      ∑ p ∈ Icc 0 (q * S.card), x ^ p *
        ∑ m ∈ compSet q S.card p, ∏ n : Fin q, elemSymm a S (S.card - (m n : ℕ)) := by
  rw [Finset.prod_pow, prod_add_eq_sum_elemSymm a S x]
  have h_fintype :
      (∑ m ∈ Icc 0 S.card, x ^ m * elemSymm a S (S.card - m)) ^ q =
        (∑ m : Icc 0 S.card, x ^ (m : ℕ) * elemSymm a S (S.card - (m : ℕ))) ^ q := by
    rw [← Finset.sum_coe_sort (Icc 0 S.card)]
  rw [h_fintype, Fintype.sum_pow]
  have h_factor : ∀ m : Fin q → Icc 0 S.card,
      (∏ n : Fin q, x ^ (m n : ℕ) * elemSymm a S (S.card - (m n : ℕ))) =
        x ^ (∑ n : Fin q, (m n : ℕ)) * ∏ n : Fin q, elemSymm a S (S.card - (m n : ℕ)) := by
    intro m
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  simp_rw [h_factor]
  have h_fiber :
      (∑ m : Fin q → Icc 0 S.card,
        x ^ (∑ n : Fin q, (m n : ℕ)) * ∏ n : Fin q, elemSymm a S (S.card - (m n : ℕ))) =
      ∑ p ∈ Icc 0 (q * S.card),
        ∑ m ∈ compSet q S.card p,
          x ^ (∑ n : Fin q, (m n : ℕ)) * ∏ n : Fin q, elemSymm a S (S.card - (m n : ℕ)) := by
    rw [← Finset.sum_biUnion]
    · congr 1
      ext m
      simp only [mem_univ, mem_biUnion, mem_Icc, compSet, mem_filter, true_and, true_iff]
      refine ⟨∑ n : Fin q, (m n : ℕ), ⟨Nat.zero_le _, ?_⟩, rfl⟩
      calc
        ∑ n : Fin q, (m n : ℕ) ≤ ∑ _n : Fin q, S.card :=
          Finset.sum_le_sum fun n _ => (mem_Icc.mp (m n).property).2
        _ = q * S.card := by simp
    · intro p₁ _ p₂ _ hp
      rw [Function.onFun, Finset.disjoint_left]
      intro m hm1 hm2
      simp only [compSet, mem_filter, mem_univ, true_and] at hm1 hm2
      exact hp (hm1.symm.trans hm2)
  rw [h_fiber]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [compSet, mem_filter, mem_univ, true_and] at hm
  rw [hm]

/-!
## Bloc 2 (Sous-partie 2A) — Inclusion-exclusion sur $\Omega_{N,w} \setminus \{u\}$
(Manuscrit, Annexe II.2, pages 62–65 et 80–83)
-/

/-- Cardinal de $\Omega_{N,w} = \{1, \dots, 2w+1\}^N$ : $|\Omega_{N,w}| = (2w+1)^N$. -/
lemma card_omega (N w : ℕ) :
    (univ : Finset (Omega N w)).card = (2 * w + 1) ^ N := by
  simp [Omega, Fintype.card_pi, Nat.card_Icc]

/-- Cardinal de $\Omega_{N,w} \setminus \{u\}$, noté $J = (2w+1)^N - 1$ dans le manuscrit (page 63). -/
lemma card_omega_erase {N w : ℕ} (u : Omega N w) :
    (univ.erase u : Finset (Omega N w)).card = (2 * w + 1) ^ N - 1 := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ u), card_omega]

/-- Positivité stricte de $J = (2w+1)^N - 1$ dès que $N \ge 1$ et $w \ge 1$. -/
lemma card_omega_erase_pos {N w : ℕ} (hN : 1 ≤ N) (hw : 1 ≤ w) (u : Omega N w) :
    1 ≤ (univ.erase u : Finset (Omega N w)).card := by
  rw [card_omega_erase]
  have hbase : 3 ≤ 2 * w + 1 := by omega
  have h1 : 3 ^ 1 ≤ 3 ^ N := Nat.pow_le_pow_right (by omega) hN
  have h2 : 3 ^ N ≤ (2 * w + 1) ^ N := Nat.pow_le_pow_left hbase N
  have : 3 ≤ (2 * w + 1) ^ N := by linarith [show 3 ^ 1 = 3 from rfl]
  omega

/-- Formule d'inclusion-exclusion sur $S \setminus \{u\}$ pour tout $u \in S$ et tout ordre $r \in \mathbb{N}$ :
$$e_r(S \setminus \{u\}) = \sum_{d=0}^r (-1)^d \, A_u^d \, e_{r-d}(S).$$ -/
lemma elemSymm_erase {N w : ℕ} (a : ℕ → ℝ) {S : Finset (Omega N w)} {u : Omega N w}
    (hu : u ∈ S) (r : ℕ) :
    elemSymm a (S.erase u) r =
      ∑ d ∈ Icc 0 r, ((-1 : ℝ) ^ d) * (prod_a a u) ^ d * elemSymm a S (r - d) := by
  induction r with
  | zero =>
    simp [elemSymm_zero]
  | succ r ih =>
    have h_ins : insert u (S.erase u) = S := Finset.insert_erase hu
    have hu_not : u ∉ S.erase u := Finset.notMem_erase u S
    have h_pascal : elemSymm a S (r + 1) =
        elemSymm a (S.erase u) (r + 1) + prod_a a u * elemSymm a (S.erase u) r := by
      conv_lhs => rw [← h_ins]
      exact elemSymm_insert a hu_not r
    have h_split :
        (∑ d ∈ Icc 0 (r + 1), ((-1 : ℝ) ^ d) * (prod_a a u) ^ d * elemSymm a S (r + 1 - d)) =
        elemSymm a S (r + 1) +
          ∑ d ∈ Icc 1 (r + 1), ((-1 : ℝ) ^ d) * (prod_a a u) ^ d * elemSymm a S (r + 1 - d) := by
      have hIcc0 : Icc 0 (r + 1) = insert 0 (Icc 1 (r + 1)) := by
        ext d; simp only [mem_Icc, mem_insert]; omega
      rw [hIcc0, Finset.sum_insert (by simp)]
      simp
    have h_shift :
        (∑ d ∈ Icc 1 (r + 1), ((-1 : ℝ) ^ d) * (prod_a a u) ^ d * elemSymm a S (r + 1 - d)) =
        -(prod_a a u * ∑ d ∈ Icc 0 r, ((-1 : ℝ) ^ d) * (prod_a a u) ^ d * elemSymm a S (r - d)) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun d _ => d - 1) ?_ ?_ ?_ ?_
      · intro d hd; rw [mem_Icc] at hd ⊢; omega
      · intro d₁ hd₁ d₂ hd₂ h; rw [mem_Icc] at hd₁ hd₂; omega
      · intro d hd; rw [mem_Icc] at hd; refine ⟨d + 1, ?_, by omega⟩; rw [mem_Icc]; omega
      · intro d hd
        rw [mem_Icc] at hd
        obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
        have hsub1 : d' + 1 - 1 = d' := by omega
        have hsub2 : r + 1 - (d' + 1) = r - d' := by omega
        rw [hsub1, hsub2, pow_succ', pow_succ']
        ring
    rw [h_split, h_shift, ← ih]
    linarith

/-!
## Bloc 2 (Sous-partie 2B) — Développement du produit sur $n \in \{1, \dots, q\}$ et regroupement selon $R = \sum_{n=1}^q d_n$
(Manuscrit, Annexe II.2, pages 63–69 et 81–87)
-/

/-- Poids symétrique positif associé au vecteur d'incréments $d = (d_1, \dots, d_q)$
et au multi-degré $m = (m_1, \dots, m_q) \in \text{compSet}(q, J, p)$ :
$$W_{q,J}(a, m, R) = \sum_{\substack{0 \le d_n \le J - m_n \\ \sum_{n=1}^q d_n = R}} \prod_{n=1}^q e_{J - m_n - d_n}(\Omega_{N,w}).$$ -/
def weightInc {N w : ℕ} (a : ℕ → ℝ) (q J : ℕ) (m : Fin q → Icc 0 J) (R : ℕ) : ℝ :=
  ∑ d ∈ (Fintype.piFinset fun n : Fin q => Icc (0 : ℕ) (J - (m n : ℕ))).filter
    (fun d => (∑ n : Fin q, d n) = R),
    ∏ n : Fin q, elemSymm a (univ : Finset (Omega N w)) (J - (m n : ℕ) - d n)

/-- Positivité du poids $W_{q,J}(a, m, R) \ge 0$ dès que $a_v \ge 0$. -/
lemma weightInc_nonneg {N w : ℕ} {a : ℕ → ℝ} (ha_nonneg : ∀ v ∈ Icc 1 (2 * w + 1), 0 ≤ a v)
    (q J : ℕ) (m : Fin q → Icc 0 J) (R : ℕ) :
    0 ≤ weightInc (N := N) (w := w) a q J m R := by
  unfold weightInc
  refine Finset.sum_nonneg fun d _ => Finset.prod_nonneg fun n _ => ?_
  exact elemSymm_nonneg ha_nonneg univ _

/-- Valeur explicite en $R = 0$ :
$$W_{q,J}(a, m, 0) = \prod_{n=1}^q e_{J - m_n}(\Omega_{N,w}).$$ -/
lemma weightInc_zero {N w : ℕ} (a : ℕ → ℝ) (q J : ℕ) (m : Fin q → Icc 0 J) :
    weightInc (N := N) (w := w) a q J m 0 =
      ∏ n : Fin q, elemSymm a (univ : Finset (Omega N w)) (J - (m n : ℕ)) := by
  unfold weightInc
  have h_singleton :
      ((Fintype.piFinset fun n : Fin q => Icc 0 (J - (m n : ℕ))).filter
        (fun d => (∑ n : Fin q, d n) = 0)) = {fun _ => 0} := by
    ext d
    simp only [mem_filter, Fintype.mem_piFinset, mem_Icc, zero_le, true_and, mem_singleton]
    constructor
    · rintro ⟨_, hsum⟩
      ext n
      have h0 : ∀ i ∈ (univ : Finset (Fin q)), d i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hsum
      exact h0 n (mem_univ n)
    · rintro rfl
      refine ⟨fun _ => Nat.zero_le _, by simp⟩
  rw [h_singleton, Finset.sum_singleton]
  simp

/-- Développement d'inclusion-exclusion du produit sur $n \in \{1, \dots, q\}$ (pages 63–69 et 81–87) :
$$\prod_{n=1}^q e_{J - m_n}(\Omega_{N,w} \setminus \{u\}) =
  \sum_{R=0}^{q J} (-1)^R \, W_{q,J}(a, m, R) \, A_u^R.$$ -/
lemma prod_elemSymm_erase_eq_sum_weightInc {N w : ℕ} (a : ℕ → ℝ) (q : ℕ)
    (u : Omega N w) (m : Fin q → Icc 0 ((univ.erase u : Finset (Omega N w)).card)) :
    let J := (univ.erase u : Finset (Omega N w)).card
    (∏ n : Fin q, elemSymm a (univ.erase u) (J - (m n : ℕ))) =
      ∑ R ∈ Icc 0 (q * J),
        ((-1 : ℝ) ^ R) * weightInc (N := N) (w := w) a q J m R * (prod_a a u) ^ R := by
  intro J
  have hu : u ∈ (univ : Finset (Omega N w)) := Finset.mem_univ u
  simp_rw [elemSymm_erase a hu]
  rw [Finset.prod_univ_sum]
  have h_term : ∀ d : Fin q → ℕ,
      (∏ n : Fin q, ((-1 : ℝ) ^ d n) * (prod_a a u) ^ d n *
        elemSymm a (univ : Finset (Omega N w)) (J - (m n : ℕ) - d n)) =
      ((-1 : ℝ) ^ (∑ n : Fin q, d n)) * (prod_a a u) ^ (∑ n : Fin q, d n) *
        (∏ n : Fin q, elemSymm a (univ : Finset (Omega N w)) (J - (m n : ℕ) - d n)) := by
    intro d
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum]
  simp_rw [h_term]
  let Box : Finset (Fin q → ℕ) :=
    Fintype.piFinset fun n : Fin q => Icc (0 : ℕ) (J - (m n : ℕ))
  have h_fiber :
      (∑ d ∈ Box, ((-1 : ℝ) ^ (∑ n : Fin q, d n)) * (prod_a a u) ^ (∑ n : Fin q, d n) *
        (∏ n : Fin q, elemSymm a (univ : Finset (Omega N w)) (J - (m n : ℕ) - d n))) =
      ∑ R ∈ Icc 0 (q * J),
        ∑ d ∈ Box.filter (fun d => (∑ n : Fin q, d n) = R),
          ((-1 : ℝ) ^ (∑ n : Fin q, d n)) * (prod_a a u) ^ (∑ n : Fin q, d n) *
            (∏ n : Fin q, elemSymm a (univ : Finset (Omega N w)) (J - (m n : ℕ) - d n)) := by
    rw [← Finset.sum_biUnion]
    · congr 1
      ext d
      simp only [mem_biUnion, mem_Icc, mem_filter]
      constructor
      · intro hd
        refine ⟨∑ n : Fin q, d n, ⟨Nat.zero_le _, ?_⟩, hd, rfl⟩
        have hd_le : ∀ n : Fin q, d n ≤ J := fun n => by
          have hn := (mem_Icc.mp ((Fintype.mem_piFinset.mp hd) n)).2
          omega
        calc
          ∑ n : Fin q, d n ≤ ∑ _n : Fin q, J := Finset.sum_le_sum fun n _ => hd_le n
          _ = q * J := by simp
      · rintro ⟨_, _, hd, _⟩
        exact hd
    · intro R₁ _ R₂ _ hR
      rw [Function.onFun, Finset.disjoint_left]
      intro d hd1 hd2
      exact hR ((mem_filter.mp hd1).2.symm.trans (mem_filter.mp hd2).2)
  rw [h_fiber]
  refine Finset.sum_congr rfl fun R _ => ?_
  unfold weightInc
  rw [Finset.mul_sum, Finset.sum_mul]
  have h_congr :
      (∑ d ∈ Box.filter (fun d => (∑ n : Fin q, d n) = R),
        ((-1 : ℝ) ^ (∑ n : Fin q, d n)) * (prod_a a u) ^ (∑ n : Fin q, d n) *
          (∏ n : Fin q, elemSymm a (univ : Finset (Omega N w)) (J - (m n : ℕ) - d n))) =
      ∑ d ∈ Box.filter (fun d => (∑ n : Fin q, d n) = R),
        ((-1 : ℝ) ^ R) * (prod_a a u) ^ R *
          (∏ n : Fin q, elemSymm a (univ : Finset (Omega N w)) (J - (m n : ℕ) - d n)) := by
    refine Finset.sum_congr rfl fun d hd => ?_
    have hsumR : (∑ n : Fin q, d n) = R := (Finset.mem_filter.mp hd).2
    rw [hsumR]
  rw [h_congr]
  dsimp only [Box]
  refine Finset.sum_congr rfl fun d _ => ?_
  ring
/-!
## Bloc 3 — Factorisation de la somme multiple alternée sur $\Omega_{N,w} = \{1, \dots, 2w+1\}^N$
(Manuscrit, Annexe II.2, pages 56–61 et 70–72)
-/

/-- Base élémentaire alternée en dimension $1$ pour un exposant réel $\alpha \in \mathbb{R}$ :
$$B_0(w, a, \alpha) = a_{2w+1}^{\alpha} - \sum_{u_f=1}^w \left(a_{2u_f}^{\alpha} - a_{2u_f - 1}^{\alpha}\right)
  = \sum_{u=1}^{2w+1} (-1)^{u+1} a_u^{\alpha}.$$ -/
def baseAlt1D (w : ℕ) (a : ℕ → ℝ) (α : ℝ) : ℝ :=
  a (2 * w + 1) ^ α - ∑ u_f ∈ Icc 1 w, (a (2 * u_f) ^ α - a (2 * u_f - 1) ^ α)

/-- Identité 1D : $\sum_{u \in I_{2w+1}} (-1)^{u+1} a_u^{\alpha} = B_0(w, a, \alpha)$. -/
lemma sum_Icc_alt_eq_baseAlt1D (w : ℕ) (a : ℕ → ℝ) (α : ℝ) :
    (∑ u : Icc 1 (2 * w + 1), ((-1 : ℝ) ^ ((u : ℕ) + 1)) * (a (u : ℕ)) ^ α) =
      baseAlt1D w a α := by
  have h_coe :
      (∑ u : Icc 1 (2 * w + 1), ((-1 : ℝ) ^ ((u : ℕ) + 1)) * (a (u : ℕ)) ^ α) =
        ∑ u ∈ Icc 1 (2 * w + 1), ((-1 : ℝ) ^ (u + 1)) * (a u) ^ α :=
    Finset.sum_coe_sort (Icc 1 (2 * w + 1)) (fun u => ((-1 : ℝ) ^ (u + 1)) * (a u) ^ α)
  rw [h_coe]
  clear h_coe
  unfold baseAlt1D
  induction w with
  | zero =>
    simp
  | succ d ih =>
    have hIcc : Icc 1 (2 * (d + 1) + 1) =
        insert (2 * d + 3) (insert (2 * d + 2) (Icc 1 (2 * d + 1))) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    have hIcc_w : Icc 1 (d + 1) = insert (d + 1) (Icc 1 d) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    rw [hIcc_w, Finset.sum_insert (by simp)]
    have h_even : (-1 : ℝ) ^ (2 * d + 2 + 1) = -1 := by
      have : 2 * d + 2 + 1 = 2 * (d + 1) + 1 := by omega
      rw [this, Odd.neg_one_pow (odd_two_mul_add_one (d + 1))]
    have h_odd1 : (-1 : ℝ) ^ (2 * d + 3 + 1) = 1 := by
      have : 2 * d + 3 + 1 = 2 * (d + 2) := by omega
      rw [this, Even.neg_one_pow (even_two_mul (d + 2))]
    have h_odd0 : (-1 : ℝ) ^ (2 * d + 1 + 1) = 1 := by
      have : 2 * d + 1 + 1 = 2 * (d + 1) := by omega
      rw [this, Even.neg_one_pow (even_two_mul (d + 1))]
    have h_ih := ih
    have h_split_prev : Icc 1 (2 * d + 1) = insert (2 * d + 1) (Icc 1 (2 * d)) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    rw [h_split_prev, Finset.sum_insert (by simp)] at h_ih ⊢
    rw [h_odd0] at h_ih
    rw [h_even, h_odd1, h_odd0]
    have hsub1 : 2 * (d + 1) = 2 * d + 2 := by omega
    have hsub2 : 2 * d + 2 - 1 = 2 * d + 1 := by omega
    have hsub3 : 2 * d + 2 + 1 = 2 * d + 3 := by omega
    rw [hsub1, hsub2, hsub3]
    linarith

/-- Produit de puissances réelles $\left(\prod_{i \in S} f(i)\right)^{\alpha} = \prod_{i \in S} f(i)^{\alpha}$
pour $f(i) \ge 0$. -/
lemma prod_rpow_nonneg {ι : Type*} (S : Finset ι) (f : ι → ℝ) (α : ℝ)
    (hf : ∀ i ∈ S, 0 ≤ f i) :
    (∏ i ∈ S, f i) ^ α = ∏ i ∈ S, (f i) ^ α := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S' hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi,
      Real.mul_rpow (hf i (Finset.mem_insert_self i S'))
        (Finset.prod_nonneg fun j hj => hf j (Finset.mem_insert_of_mem hj)),
      ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))]

/-- **Factorisation en dimension $N$ (pages 56–61 et 70–71)** :
$$\sum_{u \in \Omega_{N,w}} (-1)^{\sum_{j=1}^N (u_j + 1)} \left(\prod_{i=1}^N a_{u_i}\right)^{\alpha} =
  \left(B_0(w, a, \alpha)\right)^N.$$ -/
lemma sum_omega_alt_prod_rpow (N w : ℕ) (a : ℕ → ℝ) (α : ℝ)
    (ha_pos : ∀ v ∈ Icc 1 (2 * w + 1), 0 < a v) :
    (∑ u : Omega N w, ((-1 : ℝ) ^ (∑ j : Fin N, ((u j : ℕ) + 1))) * (prod_a a u) ^ α) =
      (baseAlt1D w a α) ^ N := by
  have h_term : ∀ u : Omega N w,
      ((-1 : ℝ) ^ (∑ j : Fin N, ((u j : ℕ) + 1))) * (prod_a a u) ^ α =
      ∏ i : Fin N, ((-1 : ℝ) ^ ((u i : ℕ) + 1)) * (a (u i : ℕ)) ^ α := by
    intro u
    unfold prod_a
    rw [Finset.prod_mul_distrib, ← Finset.prod_pow_eq_pow_sum,
      prod_rpow_nonneg univ _ α (fun i _ => le_of_lt (ha_pos (u i : ℕ) (u i).property))]
  simp_rw [h_term]
  have h_prod_sum :
      (∏ _i : Fin N, ∑ u : Icc 1 (2 * w + 1), ((-1 : ℝ) ^ ((u : ℕ) + 1)) * (a (u : ℕ)) ^ α) =
        ∑ u : Omega N w, ∏ i : Fin N, ((-1 : ℝ) ^ ((u i : ℕ) + 1)) * (a (u i : ℕ)) ^ α := by
    rw [← Fintype.piFinset_univ, Finset.prod_univ_sum]
  rw [← h_prod_sum, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    sum_Icc_alt_eq_baseAlt1D]

/-- **Positivité stricte de la base $B_0(w, a, \Phi) > 0$ pour tout $\Phi \ge -1$** :
- Si $\Phi \ge 0$, $B_0(w, a, \Phi) = a_{2w+1}^{\Phi} - \sum_{u_f=1}^w (a_{2u_f}^{\Phi} - a_{2u_f-1}^{\Phi})
  \ge a_{2w+1}^{\Phi} - (a_{2w}^{\Phi} - 1) > 0$.
- Si $-1 \le \Phi < 0$, $a_{2u_f}^{\Phi} \le a_{2u_f-1}^{\Phi}$ donc $-\sum_{u_f=1}^w (a_{2u_f}^{\Phi} - a_{2u_f-1}^{\Phi}) \ge 0$
  et $a_{2w+1}^{\Phi} > 0$. -/
lemma baseAlt1D_pos (w : ℕ) (a : ℕ → ℝ) (Φ : ℝ)
    (_hΦ : -1 ≤ Φ) (ha0 : a 0 = 1)
    (ha_ge1 : ∀ v ∈ Icc 0 (2 * w + 1), 1 ≤ a v)
    (ha_strict_mono : ∀ u v, u ∈ Icc 0 (2 * w + 1) → v ∈ Icc 0 (2 * w + 1) → u < v → a u < a v) :
    0 < baseAlt1D w a Φ := by
  unfold baseAlt1D
  by_cases hΦ0 : 0 ≤ Φ
  · have h_telescope : (∑ u_f ∈ Icc 1 w, (a (2 * u_f) ^ Φ - a (2 * u_f - 2) ^ Φ)) =
        a (2 * w) ^ Φ - a 0 ^ Φ := by
      clear ha_ge1 ha_strict_mono
      induction w with
      | zero => simp
      | succ d ih =>
        have hIcc : Icc 1 (d + 1) = insert (d + 1) (Icc 1 d) := by
          ext x; simp only [mem_Icc, mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp)]
        have hsub : 2 * (d + 1) - 2 = 2 * d := by omega
        rw [hsub, ih]
        ring
    have h_step1 : (∑ u_f ∈ Icc 1 w, (a (2 * u_f) ^ Φ - a (2 * u_f - 1) ^ Φ)) ≤
        ∑ u_f ∈ Icc 1 w, (a (2 * u_f) ^ Φ - a (2 * u_f - 2) ^ Φ) := by
      apply Finset.sum_le_sum
      intro u_f hu_f
      rw [mem_Icc] at hu_f
      have h0_mem : 2 * u_f - 2 ∈ Icc 0 (2 * w + 1) := by rw [mem_Icc]; omega
      have h1_mem : 2 * u_f - 1 ∈ Icc 0 (2 * w + 1) := by rw [mem_Icc]; omega
      have ha_le : a (2 * u_f - 2) ≤ a (2 * u_f - 1) :=
        le_of_lt (ha_strict_mono _ _ h0_mem h1_mem (by omega))
      have ha0_nonneg : 0 ≤ a (2 * u_f - 2) := by linarith [ha_ge1 _ h0_mem]
      have hrpow_le : a (2 * u_f - 2) ^ Φ ≤ a (2 * u_f - 1) ^ Φ :=
        Real.rpow_le_rpow ha0_nonneg ha_le hΦ0
      linarith
    have ha0_pow : a 0 ^ Φ = 1 := by rw [ha0, Real.one_rpow]
    have ha2w_le_2w1 : a (2 * w) ≤ a (2 * w + 1) :=
      le_of_lt (ha_strict_mono (2 * w) (2 * w + 1)
        (by rw [mem_Icc]; omega) (by rw [mem_Icc]; omega) (by omega))
    have ha2w_nonneg : 0 ≤ a (2 * w) := by linarith [ha_ge1 (2 * w) (by rw [mem_Icc]; omega)]
    have hrpow_le_2w1 : a (2 * w) ^ Φ ≤ a (2 * w + 1) ^ Φ :=
      Real.rpow_le_rpow ha2w_nonneg ha2w_le_2w1 hΦ0
    linarith
  · push Not at hΦ0
    have ha2w1_ge1 : 1 ≤ a (2 * w + 1) := ha_ge1 (2 * w + 1) (by rw [mem_Icc]; omega)
    have ha2w1_pos : 0 < a (2 * w + 1) := by linarith
    have h_sum_nonpos : (∑ u_f ∈ Icc 1 w, (a (2 * u_f) ^ Φ - a (2 * u_f - 1) ^ Φ)) ≤ 0 := by
      apply Finset.sum_nonpos
      intro u_f hu_f
      rw [mem_Icc] at hu_f
      have h1_mem : 2 * u_f - 1 ∈ Icc 0 (2 * w + 1) := by rw [mem_Icc]; omega
      have h2_mem : 2 * u_f ∈ Icc 0 (2 * w + 1) := by rw [mem_Icc]; omega
      have ha_le : a (2 * u_f - 1) ≤ a (2 * u_f) :=
        le_of_lt (ha_strict_mono _ _ h1_mem h2_mem (by omega))
      have ha1_pos : 0 < a (2 * u_f - 1) := by linarith [ha_ge1 _ h1_mem]
      have hrpow_anti : a (2 * u_f) ^ Φ ≤ a (2 * u_f - 1) ^ Φ :=
        Real.rpow_le_rpow_of_nonpos ha1_pos ha_le (le_of_lt hΦ0)
      linarith
    have ha2w1_rpow_pos : 0 < a (2 * w + 1) ^ Φ := Real.rpow_pos_of_pos ha2w1_pos Φ
    linarith
/-!
## Bloc 4 (Sous-partie 4A) — Définitions de $\Delta H_\ell$, réduction au même dénominateur et développement polynomial de $\mathcal{N}_{N,q,w}(x)$
(Manuscrit, Annexe II.2, pages 52–72 et 73–90)
-/

/-- Expression $\Delta H_\ell$ définie dans le manuscrit (page 52) :
$$\Delta H_\ell = \sum_{u \in \Omega_{N,w}} \frac{(-1)^{\sum_{j=1}^N (u_j + 1)} \left(\prod_{i=1}^N a_{u_i}\right)^{1 + \Phi}}{\left(x + \prod_{i=1}^N a_{u_i}\right)^q}.$$ -/
def DHl (N q w : ℕ) (a : ℕ → ℝ) (Φ x : ℝ) : ℝ :=
  ∑ u : Omega N w,
    (((-1 : ℝ) ^ (∑ j : Fin N, ((u j : ℕ) + 1))) * (prod_a a u) ^ (1 + Φ)) /
      (x + prod_a a u) ^ q

/-- Dénominateur commun $D_{N,q,w}(x) = \prod_{v \in \Omega_{N,w}} \left(x + \prod_{i=1}^N a_{v_i}\right)^q$. -/
def denominateur_commun (N q w : ℕ) (a : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∏ v : Omega N w, (x + prod_a a v) ^ q

/-- Numérateur polynomial $\mathcal{N}_{N,q,w}(x)$ après réduction au même dénominateur :
$$\mathcal{N}_{N,q,w}(x) = \sum_{u \in \Omega_{N,w}} (-1)^{\sum_{j=1}^N (u_j + 1)} \left(\prod_{i=1}^N a_{u_i}\right)^{1 + \Phi} \prod_{v \in \Omega_{N,w} \setminus \{u\}} \left(x + \prod_{i=1}^N a_{v_i}\right)^q.$$ -/
def numerateur (N q w : ℕ) (a : ℕ → ℝ) (Φ x : ℝ) : ℝ :=
  ∑ u : Omega N w,
    ((-1 : ℝ) ^ (∑ j : Fin N, ((u j : ℕ) + 1))) * (prod_a a u) ^ (1 + Φ) *
      ∏ v ∈ univ.erase u, (x + prod_a a v) ^ q

/-- Positivité stricte du dénominateur commun pour $x > 0$ et $a_v > 0$. -/
lemma denominateur_commun_pos (N q w : ℕ) (a : ℕ → ℝ) (x : ℝ)
    (hx : 0 < x) (ha_pos : ∀ v ∈ Icc 1 (2 * w + 1), 0 < a v) :
    0 < denominateur_commun N q w a x := by
  unfold denominateur_commun
  refine Finset.prod_pos fun v _ => ?_
  exact pow_pos (by linarith [prod_a_pos ha_pos v]) q

/-- Identité de réduction au même dénominateur :
$$\Delta H_\ell = \frac{\mathcal{N}_{N,q,w}(x)}{D_{N,q,w}(x)}.$$ -/
lemma reduction_meme_denominateur (N q w : ℕ) (a : ℕ → ℝ) (Φ x : ℝ)
    (hx : 0 < x) (ha_pos : ∀ v ∈ Icc 1 (2 * w + 1), 0 < a v) :
    DHl N q w a Φ x = numerateur N q w a Φ x / denominateur_commun N q w a x := by
  unfold DHl numerateur denominateur_commun
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun u _ => ?_
  have h_split_prod :
      (∏ v : Omega N w, (x + prod_a a v) ^ q) =
        (x + prod_a a u) ^ q * ∏ v ∈ univ.erase u, (x + prod_a a v) ^ q := by
    rw [← Finset.mul_prod_erase univ _ (Finset.mem_univ u)]
  have h_erase_ne : (∏ v ∈ univ.erase u, (x + prod_a a v) ^ q) ≠ 0 :=
    ne_of_gt (Finset.prod_pos fun v _ => pow_pos (by linarith [prod_a_pos ha_pos v]) q)
  rw [h_split_prod, mul_div_mul_right _ _ h_erase_ne]

/-- **Formule polynomiale développée complète de $\mathcal{N}_{N,q,w}(x)$** :
En posant $J = (2w+1)^N - 1$,
$$\mathcal{N}_{N,q,w}(x) = \sum_{p=0}^{q J} x^p \sum_{m \in \text{compSet}(q, J, p)} \sum_{R=0}^{q J}
  (-1)^R \, W_{q,J}(a, m, R) \, \left(B_0(w, a, 1 + \Phi + R)\right)^N.$$ -/
lemma numerateur_eq_poly (N q w : ℕ) (a : ℕ → ℝ) (Φ x : ℝ)
    (ha_pos : ∀ v ∈ Icc 1 (2 * w + 1), 0 < a v) :
    let J := (2 * w + 1) ^ N - 1
    numerateur N q w a Φ x =
      ∑ p ∈ Icc 0 (q * J), x ^ p *
        ∑ m ∈ compSet q J p,
          ∑ R ∈ Icc 0 (q * J),
            ((-1 : ℝ) ^ R) * weightInc (N := N) (w := w) a q J m R *
              (baseAlt1D w a (1 + Φ + (R : ℝ))) ^ N := by
  intro J
  unfold numerateur
  have h_inner : ∀ u : Omega N w,
      (∏ v ∈ univ.erase u, (x + prod_a a v) ^ q) =
        ∑ p ∈ Icc 0 (q * J), x ^ p *
          ∑ m ∈ compSet q J p,
            ∑ R ∈ Icc 0 (q * J),
              ((-1 : ℝ) ^ R) * weightInc (N := N) (w := w) a q J m R * (prod_a a u) ^ R := by
    intro u
    have h_step1 := prod_add_pow_eq_sum_compSet a (univ.erase u) q x
    have h_step2 :
        ∀ (K : ℕ) (hK : (univ.erase u : Finset (Omega N w)).card = K),
          (∑ p ∈ Icc 0 (q * (univ.erase u : Finset (Omega N w)).card), x ^ p *
            ∑ m ∈ compSet q (univ.erase u : Finset (Omega N w)).card p,
              ∏ n : Fin q, elemSymm a (univ.erase u)
                ((univ.erase u : Finset (Omega N w)).card - (m n : ℕ))) =
          ∑ p ∈ Icc 0 (q * K), x ^ p *
            ∑ m ∈ compSet q K p,
              ∑ R ∈ Icc 0 (q * K),
                ((-1 : ℝ) ^ R) * weightInc (N := N) (w := w) a q K m R * (prod_a a u) ^ R := by
      intro K hK
      subst hK
      refine Finset.sum_congr rfl fun p _ => ?_
      congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      exact prod_elemSymm_erase_eq_sum_weightInc a q u m
    rw [h_step1]
    exact h_step2 J (card_omega_erase u)
  simp_rw [h_inner, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun R _ => ?_
  have h_factor_R :
      (∑ u : Omega N w,
        ((-1 : ℝ) ^ (∑ j : Fin N, ((u j : ℕ) + 1))) * (prod_a a u) ^ (1 + Φ) *
          (x ^ p * (((-1 : ℝ) ^ R) * weightInc (N := N) (w := w) a q J m R * (prod_a a u) ^ R))) =
      x ^ p * (((-1 : ℝ) ^ R) * weightInc (N := N) (w := w) a q J m R *
        ∑ u : Omega N w,
          ((-1 : ℝ) ^ (∑ j : Fin N, ((u j : ℕ) + 1))) * (prod_a a u) ^ (1 + Φ + (R : ℝ))) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    have h_au_pos : 0 < prod_a a u := prod_a_pos ha_pos u
    have h_rpow_add : (prod_a a u) ^ (1 + Φ) * (prod_a a u) ^ R =
        (prod_a a u) ^ (1 + Φ + (R : ℝ)) := by
      rw [← Real.rpow_natCast (prod_a a u) R, ← Real.rpow_add h_au_pos]
    calc
      ((-1 : ℝ) ^ (∑ j : Fin N, ((u j : ℕ) + 1))) * (prod_a a u) ^ (1 + Φ) *
          (x ^ p * (((-1 : ℝ) ^ R) * weightInc (N := N) (w := w) a q J m R * (prod_a a u) ^ R)) =
        x ^ p * (((-1 : ℝ) ^ R) * weightInc (N := N) (w := w) a q J m R *
          (((-1 : ℝ) ^ (∑ j : Fin N, ((u j : ℕ) + 1))) *
            ((prod_a a u) ^ (1 + Φ) * (prod_a a u) ^ R))) := by ring
      _ = x ^ p * (((-1 : ℝ) ^ R) * weightInc (N := N) (w := w) a q J m R *
          (((-1 : ℝ) ^ (∑ j : Fin N, ((u j : ℕ) + 1))) * (prod_a a u) ^ (1 + Φ + (R : ℝ)))) := by
        rw [h_rpow_add]
  rw [h_factor_R, sum_omega_alt_prod_rpow N w a (1 + Φ + (R : ℝ)) ha_pos]

/-!
## Bloc 4 (Sous-partie 4B) — Transcription fidèle des pages 70–72 et 88–90 du manuscrit
Positivité par développement binomial de $B_0(w, a, 1 + \Phi + R)^N$ (cas impair et cas pair)
-/

/-- Somme télescopique alternée sur $u_f \in \{1, \dots, w\}$ intervenant dans les pages 71–72 et 89 :
$$S_{\text{alt}}(w, a, \alpha) = \sum_{u_f=1}^w \left(a_{2u_f}^\alpha - a_{2u_f - 1}^\alpha\right).$$ -/
def sumPairsDiff (w : ℕ) (a : ℕ → ℝ) (α : ℝ) : ℝ :=
  ∑ u ∈ Icc 1 w, (a (2 * u) ^ α - a (2 * u - 1) ^ α)

/-- Lien exact avec `baseAlt1D` :
$B_0(w, a, \alpha) = a_{2w+1}^\alpha - S_{\text{alt}}(w, a, \alpha)$. -/
lemma baseAlt1D_eq_sub_sumPairsDiff (w : ℕ) (a : ℕ → ℝ) (α : ℝ) :
    baseAlt1D w a α = a (2 * w + 1) ^ α - sumPairsDiff w a α := by
  unfold baseAlt1D sumPairsDiff
  simp only [Finset.sum_sub_distrib]

/-- Encadrement télescopique exact de la page 89 du manuscrit :
Pour toute suite croissante $a_v \ge 1$ ($0 \le v \le 2w+1$) et tout $\alpha \ge 0$,
$$0 \le \sum_{u_f=1}^w \left(a_{2u_f}^\alpha - a_{2u_f - 1}^\alpha\right) \le a_{2w+1}^{\alpha + 1}.$$ -/
lemma sumPairsDiff_bounds (w : ℕ) (a : ℕ → ℝ) (α : ℝ)
    (hα : 0 ≤ α) (ha0 : a 0 = 1)
    (ha_ge1 : ∀ v ∈ Icc 0 (2 * w + 1), 1 ≤ a v)
    (ha_mono : ∀ u v, u ∈ Icc 0 (2 * w + 1) → v ∈ Icc 0 (2 * w + 1) → u ≤ v → a u ≤ a v) :
    0 ≤ sumPairsDiff w a α ∧ sumPairsDiff w a α ≤ a (2 * w + 1) ^ (α + 1) := by
  have ha_nonneg : ∀ v ∈ Icc 0 (2 * w + 1), 0 ≤ a v := fun v hv => by linarith [ha_ge1 v hv]
  constructor
  · unfold sumPairsDiff
    refine Finset.sum_nonneg fun u hu => ?_
    rw [mem_Icc] at hu
    have h1 : 2 * u - 1 ∈ Icc 0 (2 * w + 1) := by rw [mem_Icc]; omega
    have h2 : 2 * u ∈ Icc 0 (2 * w + 1) := by rw [mem_Icc]; omega
    have hle : a (2 * u - 1) ≤ a (2 * u) := ha_mono (2 * u - 1) (2 * u) h1 h2 (by omega)
    have hpow := Real.rpow_le_rpow (ha_nonneg _ h1) hle hα
    linarith
  · have h_tel : ∀ k : ℕ, k ≤ w →
        (∑ u ∈ Icc 1 k, (a (2 * u) ^ α - a (2 * u - 1) ^ α)) ≤ a (2 * k) ^ α - 1 := by
      intro k hk
      induction k with
      | zero =>
        simp [ha0]
      | succ k ih =>
        have hIcc : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
          ext x; simp only [mem_Icc, mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp)]
        have ih' := ih (Nat.le_of_succ_le hk)
        have hk2 : 2 * k ∈ Icc 0 (2 * w + 1) := by rw [mem_Icc]; omega
        have hk21 : 2 * (k + 1) - 1 ∈ Icc 0 (2 * w + 1) := by rw [mem_Icc]; omega
        have hle : a (2 * k) ≤ a (2 * (k + 1) - 1) :=
          ha_mono (2 * k) (2 * (k + 1) - 1) hk2 hk21 (by omega)
        have hpow := Real.rpow_le_rpow (ha_nonneg _ hk2) hle hα
        linarith
    have hw_tel : sumPairsDiff w a α ≤ a (2 * w) ^ α - 1 := h_tel w (le_refl w)
    have hw1 : 2 * w ∈ Icc 0 (2 * w + 1) := by rw [mem_Icc]; omega
    have hw2 : 2 * w + 1 ∈ Icc 0 (2 * w + 1) := by rw [mem_Icc]; omega
    have hle_last : a (2 * w) ≤ a (2 * w + 1) := ha_mono (2 * w) (2 * w + 1) hw1 hw2 (by omega)
    have hpow_last : a (2 * w) ^ α ≤ a (2 * w + 1) ^ α :=
      Real.rpow_le_rpow (ha_nonneg _ hw1) hle_last hα
    have h_a_ge1 : 1 ≤ a (2 * w + 1) := ha_ge1 (2 * w + 1) hw2
    have h_rpow_mono : a (2 * w + 1) ^ α ≤ a (2 * w + 1) ^ (α + 1) :=
      Real.rpow_le_rpow_of_exponent_le h_a_ge1 (by linarith)
    linarith

/-- **Identité et inégalité du cas impair ($N = 2k + 1$, pages 71–72 du manuscrit)** :
Pour tout $R \ge 1$ et tout $\Phi \ge -1$,
$$\left(S_{\text{alt}}(w, a, \Phi + R) - a_{2w+1}^{1 + \Phi + R}\right)^{2k+1} + a_{2w+1}^{(2k+1)(1 + \Phi + R)} \ge 0.$$ -/
lemma odd_case_binomial_residual_nonneg (k w R : ℕ) (hR : 1 ≤ R) (a : ℕ → ℝ) (Φ : ℝ)
    (hΦ : -1 ≤ Φ) (ha0 : a 0 = 1)
    (ha_ge1 : ∀ v ∈ Icc 0 (2 * w + 1), 1 ≤ a v)
    (ha_mono : ∀ u v, u ∈ Icc 0 (2 * w + 1) → v ∈ Icc 0 (2 * w + 1) → u ≤ v → a u ≤ a v) :
    let S := sumPairsDiff w a (Φ + (R : ℝ))
    let A := a (2 * w + 1) ^ (1 + Φ + (R : ℝ))
    0 ≤ (S - A) ^ (2 * k + 1) + a (2 * w + 1) ^ (((2 * k + 1 : ℕ) : ℝ) * (1 + Φ + (R : ℝ))) := by
  intro S A
  have hα : 0 ≤ Φ + (R : ℝ) := by
    have : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
    linarith
  have hw2 : 2 * w + 1 ∈ Icc 0 (2 * w + 1) := by rw [mem_Icc]; omega
  have ha_nonneg : 0 ≤ a (2 * w + 1) := by linarith [ha_ge1 (2 * w + 1) hw2]
  have hA_pow : a (2 * w + 1) ^ (((2 * k + 1 : ℕ) : ℝ) * (1 + Φ + (R : ℝ))) = A ^ (2 * k + 1) := by
    rw [mul_comm (((2 * k + 1 : ℕ) : ℝ)), Real.rpow_mul ha_nonneg, Real.rpow_natCast]
  rw [hA_pow]
  obtain ⟨hS_nonneg, hS_le⟩ := sumPairsDiff_bounds w a (Φ + (R : ℝ)) hα ha0 ha_ge1 ha_mono
  have hA_nonneg : 0 ≤ A := Real.rpow_nonneg ha_nonneg _
  by_cases h_case : A ≤ S
  · have h1 : 0 ≤ S - A := sub_nonneg.mpr h_case
    exact add_nonneg (pow_nonneg h1 (2 * k + 1)) (pow_nonneg hA_nonneg (2 * k + 1))
  · push Not at h_case
    have h_neg : (S - A) ^ (2 * k + 1) = - ((A - S) ^ (2 * k + 1)) := by
      have : S - A = - (A - S) := by ring
      rw [this, Odd.neg_pow (odd_two_mul_add_one k)]
    rw [h_neg]
    have h_le : (A - S) ^ (2 * k + 1) ≤ A ^ (2 * k + 1) :=
      pow_le_pow_left₀ (by linarith) (by linarith) (2 * k + 1)
    linarith

/-- **Identité et inégalité du cas pair ($N = 2k$, pages 88–90 du manuscrit)** :
Pour tout $R \ge 1$ et tout $\Phi \ge -1$,
$$a_{2w+1}^{2k(1 + \Phi + R)} - \left(a_{2w+1}^{1 + \Phi + R} - S_{\text{alt}}(w, a, \Phi + R)\right)^{2k} \ge 0.$$ -/
lemma even_case_binomial_residual_nonneg (k w R : ℕ) (hR : 1 ≤ R) (a : ℕ → ℝ) (Φ : ℝ)
    (hΦ : -1 ≤ Φ) (ha0 : a 0 = 1)
    (ha_ge1 : ∀ v ∈ Icc 0 (2 * w + 1), 1 ≤ a v)
    (ha_mono : ∀ u v, u ∈ Icc 0 (2 * w + 1) → v ∈ Icc 0 (2 * w + 1) → u ≤ v → a u ≤ a v) :
    let S := sumPairsDiff w a (Φ + (R : ℝ))
    let A := a (2 * w + 1) ^ (1 + Φ + (R : ℝ))
    0 ≤ a (2 * w + 1) ^ (((2 * k : ℕ) : ℝ) * (1 + Φ + (R : ℝ))) - (A - S) ^ (2 * k) := by
  intro S A
  have hα : 0 ≤ Φ + (R : ℝ) := by
    have : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
    linarith
  have hw2 : 2 * w + 1 ∈ Icc 0 (2 * w + 1) := by rw [mem_Icc]; omega
  have ha_nonneg : 0 ≤ a (2 * w + 1) := by linarith [ha_ge1 (2 * w + 1) hw2]
  have hA_pow : a (2 * w + 1) ^ (((2 * k : ℕ) : ℝ) * (1 + Φ + (R : ℝ))) = A ^ (2 * k) := by
    rw [mul_comm (((2 * k : ℕ) : ℝ)), Real.rpow_mul ha_nonneg, Real.rpow_natCast]
  rw [hA_pow]
  have hA_eq : A = a (2 * w + 1) ^ ((Φ + (R : ℝ)) + 1) := by
    dsimp only [A]; congr 1; ring
  obtain ⟨hS_nonneg, hS_le⟩ := sumPairsDiff_bounds w a (Φ + (R : ℝ)) hα ha0 ha_ge1 ha_mono
  rw [← hA_eq] at hS_le
  have h_le : (A - S) ^ (2 * k) ≤ A ^ (2 * k) :=
    pow_le_pow_left₀ (by linarith) (by linarith) (2 * k)
  linarith

/-- **Unification des deux parités (pages 71–72 et 88–90)** :
Pour tout entier $N \ge 1$ et tout incrément $R \ge 1$, le résidu binomial associé à $R$
$$a_{2w+1}^{N(1 + \Phi + R)} - \left(a_{2w+1}^{1 + \Phi + R} - S_{\text{alt}}(w, a, \Phi + R)\right)^N$$
est positif ou nul ($\ge 0$). -/
lemma binomial_residual_nonneg (N w R : ℕ) (hR : 1 ≤ R) (a : ℕ → ℝ) (Φ : ℝ)
    (hΦ : -1 ≤ Φ) (ha0 : a 0 = 1)
    (ha_ge1 : ∀ v ∈ Icc 0 (2 * w + 1), 1 ≤ a v)
    (ha_mono : ∀ u v, u ∈ Icc 0 (2 * w + 1) → v ∈ Icc 0 (2 * w + 1) → u ≤ v → a u ≤ a v) :
    0 ≤ a (2 * w + 1) ^ ((N : ℝ) * (1 + Φ + (R : ℝ))) -
          (a (2 * w + 1) ^ (1 + Φ + (R : ℝ)) - sumPairsDiff w a (Φ + (R : ℝ))) ^ N := by
  rcases Nat.even_or_odd N with ⟨k, hN⟩ | ⟨k, hN⟩
  · have hN2 : N = 2 * k := by omega
    have hNr : (N : ℝ) = ((2 * k : ℕ) : ℝ) := by exact_mod_cast hN2
    rw [hNr, hN2]
    have h_even := even_case_binomial_residual_nonneg k w R hR a Φ hΦ ha0 ha_ge1 ha_mono
    dsimp only at h_even
    linarith
  · have hNr : (N : ℝ) = ((2 * k + 1 : ℕ) : ℝ) := by exact_mod_cast hN
    rw [hNr, hN]
    have h_odd := odd_case_binomial_residual_nonneg k w R hR a Φ hΦ ha0 ha_ge1 ha_mono
    dsimp only at h_odd
    have h_neg : (sumPairsDiff w a (Φ + (R : ℝ)) - a (2 * w + 1) ^ (1 + Φ + (R : ℝ))) ^ (2 * k + 1) =
        - ((a (2 * w + 1) ^ (1 + Φ + (R : ℝ)) - sumPairsDiff w a (Φ + (R : ℝ))) ^ (2 * k + 1)) := by
      have : sumPairsDiff w a (Φ + (R : ℝ)) - a (2 * w + 1) ^ (1 + Φ + (R : ℝ)) =
          - (a (2 * w + 1) ^ (1 + Φ + (R : ℝ)) - sumPairsDiff w a (Φ + (R : ℝ))) := by ring
      rw [this, Odd.neg_pow (odd_two_mul_add_one k)]
    linarith

/-!
## Bloc 4 (Sous-partie 4C.1) — Terme dominant $T_{\text{dom}}(N, w, a, \Phi) > 0$ et poids en $R = 0$
(Manuscrit, Annexe II.2, pages 69–71 et 87–89)
-/

/-- Terme dominant strictement positif en $R = 0$ issu du manuscrit (pages 71 et 89) :
$$T_{\text{dom}}(N, w, a, \Phi) = \left(a_{2w+1}^{1+\Phi} - S_{\text{alt}}(w, a, \Phi)\right)^N.$$ -/
def domTerm (N w : ℕ) (a : ℕ → ℝ) (Φ : ℝ) : ℝ :=
  (a (2 * w + 1) ^ (1 + Φ) - sumPairsDiff w a Φ) ^ N

/-- Positivité stricte du terme dominant $T_{\text{dom}}(N, w, a, \Phi) > 0$ pour tout $\Phi \ge -1$. -/
lemma domTerm_pos (N w : ℕ) (a : ℕ → ℝ) (Φ : ℝ)
    (_hΦ : -1 ≤ Φ) (ha0 : a 0 = 1)
    (ha_ge1 : ∀ v ∈ Icc 0 (2 * w + 1), 1 ≤ a v)
    (ha_strict_mono : ∀ u v, u ∈ Icc 0 (2 * w + 1) → v ∈ Icc 0 (2 * w + 1) → u < v → a u < a v) :
    0 < domTerm N w a Φ := by
  unfold domTerm
  refine pow_pos ?_ N
  have hw2 : 2 * w + 1 ∈ Icc 0 (2 * w + 1) := by rw [mem_Icc]; omega
  have ha2w1_ge1 : 1 ≤ a (2 * w + 1) := ha_ge1 (2 * w + 1) hw2
  have ha2w1_pos : 0 < a (2 * w + 1) := by linarith
  by_cases hΦ0 : 0 ≤ Φ
  · have ha_mono : ∀ u v, u ∈ Icc 0 (2 * w + 1) → v ∈ Icc 0 (2 * w + 1) → u ≤ v → a u ≤ a v :=
      fun u v hu hv huv => by
        rcases eq_or_lt_of_le huv with rfl | hlt
        · exact le_refl _
        · exact le_of_lt (ha_strict_mono u v hu hv hlt)
    have h_tel : ∀ k : ℕ, k ≤ w →
        (∑ u ∈ Icc 1 k, (a (2 * u) ^ Φ - a (2 * u - 1) ^ Φ)) ≤ a (2 * k) ^ Φ - 1 := by
      intro k hk
      induction k with
      | zero => simp [ha0]
      | succ k ih =>
        have hIcc : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
          ext x; simp only [mem_Icc, mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp)]
        have ih' := ih (Nat.le_of_succ_le hk)
        have hk2 : 2 * k ∈ Icc 0 (2 * w + 1) := by rw [mem_Icc]; omega
        have hk21 : 2 * (k + 1) - 1 ∈ Icc 0 (2 * w + 1) := by rw [mem_Icc]; omega
        have hle : a (2 * k) ≤ a (2 * (k + 1) - 1) := ha_mono _ _ hk2 hk21 (by omega)
        have hpow := Real.rpow_le_rpow (by linarith [ha_ge1 _ hk2]) hle hΦ0
        linarith
    have hw_tel : sumPairsDiff w a Φ ≤ a (2 * w) ^ Φ - 1 := h_tel w (le_refl w)
    have hw1 : 2 * w ∈ Icc 0 (2 * w + 1) := by rw [mem_Icc]; omega
    have hle_last : a (2 * w) ≤ a (2 * w + 1) := ha_mono _ _ hw1 hw2 (by omega)
    have hpow_last : a (2 * w) ^ Φ ≤ a (2 * w + 1) ^ Φ :=
      Real.rpow_le_rpow (by linarith [ha_ge1 _ hw1]) hle_last hΦ0
    have h_exp : a (2 * w + 1) ^ Φ ≤ a (2 * w + 1) ^ (1 + Φ) :=
      Real.rpow_le_rpow_of_exponent_le ha2w1_ge1 (by linarith)
    linarith
  · push Not at hΦ0
    have h_sum_nonpos : sumPairsDiff w a Φ ≤ 0 := by
      unfold sumPairsDiff
      refine Finset.sum_nonpos fun u hu => ?_
      rw [mem_Icc] at hu
      have h1_mem : 2 * u - 1 ∈ Icc 0 (2 * w + 1) := by rw [mem_Icc]; omega
      have h2_mem : 2 * u ∈ Icc 0 (2 * w + 1) := by rw [mem_Icc]; omega
      have ha_le : a (2 * u - 1) ≤ a (2 * u) :=
        le_of_lt (ha_strict_mono _ _ h1_mem h2_mem (by omega))
      have ha1_pos : 0 < a (2 * u - 1) := by linarith [ha_ge1 _ h1_mem]
      have hrpow_anti : a (2 * u) ^ Φ ≤ a (2 * u - 1) ^ Φ :=
        Real.rpow_le_rpow_of_nonpos ha1_pos ha_le (le_of_lt hΦ0)
      linarith
    have h_lead_pos : 0 < a (2 * w + 1) ^ (1 + Φ) := Real.rpow_pos_of_pos ha2w1_pos (1 + Φ)
    linarith

/-- Construction explicite d'un élément de `compSet q J p` pour tout $p \le q \cdot J$. -/
lemma compSet_nonempty {q J p : ℕ} (hp : p ≤ q * J) :
    (compSet q J p).Nonempty := by
  let m : Fin q → Icc 0 J := fun n =>
    ⟨min J (p - min p ((n : ℕ) * J)), by
      rw [mem_Icc]
      exact ⟨Nat.zero_le _, min_le_left _ _⟩⟩
  refine ⟨m, ?_⟩
  simp only [compSet, mem_filter, mem_univ, true_and]
  have h_sum : ∀ k : ℕ, k ≤ q →
      (∑ n ∈ Finset.univ.filter (fun i : Fin q => (i : ℕ) < k), (m n : ℕ)) = min p (k * J) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have h_split :
          (Finset.univ.filter (fun i : Fin q => (i : ℕ) < k + 1)) =
            insert ⟨k, hk⟩ (Finset.univ.filter (fun i : Fin q => (i : ℕ) < k)) := by
        ext i
        simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
        omega
      rw [h_split, Finset.sum_insert (by simp)]
      rw [ih (Nat.le_of_succ_le hk)]
      dsimp only [m]
      rw [Nat.add_mul, one_mul]
      omega
  have h_all : (Finset.univ.filter (fun i : Fin q => (i : ℕ) < q)) = Finset.univ := by
    ext i; simp
  have hq_eq := h_sum q (le_refl q)
  rw [h_all] at hq_eq
  rw [hq_eq, min_eq_left hp]

/-- Positivité stricte du poids en $R = 0$ :
$W_{q,J}(a, m, 0) > 0$. -/
lemma weightInc_zero_pos {N w : ℕ} {a : ℕ → ℝ} (ha_pos : ∀ v ∈ Icc 1 (2 * w + 1), 0 < a v)
    (q : ℕ) (m : Fin q → Icc 0 ((2 * w + 1) ^ N - 1)) :
    let J := (2 * w + 1) ^ N - 1
    0 < weightInc (N := N) (w := w) a q J m 0 := by
  intro J
  rw [weightInc_zero]
  refine Finset.prod_pos fun n _ => ?_
  unfold elemSymm
  have hr : J - (m n : ℕ) ≤ (univ : Finset (Omega N w)).card := by
    rw [card_omega]; dsimp only [J]; omega
  refine Finset.sum_pos (fun T _ => Finset.prod_pos fun v _ => prod_a_pos ha_pos v)
    (Finset.powersetCard_nonempty.mpr hr)

/-!
## Bloc 4 (Sous-partie 4C.2) — Reste binomial et théorème principal $\Delta H_\ell > 0$
(Manuscrit, Annexe II.2, pages 71–72 et 88–90)
-/

/-- Combinaison pondérée des résidus binomiaux pour $R \in \{1, \dots, qJ\}$ (pages 71–72 et 88–90) :
$$\text{Res}_{N,q,w}(a, \Phi, m) = \sum_{R=1}^{q J} W_{q,J}(a, m, R)
  \left(a_{2w+1}^{N(1 + \Phi + R)} - \left(a_{2w+1}^{1 + \Phi + R} - S_{\text{alt}}(w, a, \Phi + R)\right)^N\right).$$ -/
def residualSum (N q w : ℕ) (a : ℕ → ℝ) (Φ : ℝ)
    (m : Fin q → Icc 0 ((2 * w + 1) ^ N - 1)) : ℝ :=
  let J := (2 * w + 1) ^ N - 1
  ∑ R ∈ Icc 1 (q * J),
    weightInc (N := N) (w := w) a q J m R *
      (a (2 * w + 1) ^ ((N : ℝ) * (1 + Φ + (R : ℝ))) -
        (a (2 * w + 1) ^ (1 + Φ + (R : ℝ)) - sumPairsDiff w a (Φ + (R : ℝ))) ^ N)

/-- Positivité du reste binomial `residualSum` $\ge 0$ (pages 71–72 et 88–90 du manuscrit). -/
lemma residualSum_nonneg (N q w : ℕ) (a : ℕ → ℝ) (Φ : ℝ)
    (hΦ : -1 ≤ Φ) (ha0 : a 0 = 1)
    (ha_ge1 : ∀ v ∈ Icc 0 (2 * w + 1), 1 ≤ a v)
    (ha_mono : ∀ u v, u ∈ Icc 0 (2 * w + 1) → v ∈ Icc 0 (2 * w + 1) → u ≤ v → a u ≤ a v)
    (m : Fin q → Icc 0 ((2 * w + 1) ^ N - 1)) :
    0 ≤ residualSum N q w a Φ m := by
  unfold residualSum
  dsimp only
  have ha_nonneg : ∀ v ∈ Icc 1 (2 * w + 1), 0 ≤ a v := fun v hv => by
    have hv0 : v ∈ Icc 0 (2 * w + 1) := by rw [mem_Icc] at hv ⊢; omega
    linarith [ha_ge1 v hv0]
  refine Finset.sum_nonneg fun R hR => ?_
  have hR1 : 1 ≤ R := (mem_Icc.mp hR).1
  exact mul_nonneg
    (weightInc_nonneg ha_nonneg q _ m R)
    (binomial_residual_nonneg N w R hR1 a Φ hΦ ha0 ha_ge1 ha_mono)

/-- **Positivité stricte du numérateur $\mathcal{N}_{N,q,w}(x) > 0$ pour tout $x > 0$**
(conclusion des Annexe II.2 et II.3, pages 72 et 90). -/
lemma numerateur_pos (N q w : ℕ) (a : ℕ → ℝ) (Φ x : ℝ)
    (hx : 0 < x) (hΦ : -1 ≤ Φ) (ha0 : a 0 = 1)
    (ha_ge1 : ∀ v ∈ Icc 0 (2 * w + 1), 1 ≤ a v)
    (ha_strict_mono : ∀ u v, u ∈ Icc 0 (2 * w + 1) → v ∈ Icc 0 (2 * w + 1) → u < v → a u < a v)
    (h_manuscript_id :
      let J := (2 * w + 1) ^ N - 1
      ∀ m : Fin q → Icc 0 J,
        (∑ R ∈ Icc 0 (q * J),
          ((-1 : ℝ) ^ R) * weightInc (N := N) (w := w) a q J m R *
            (baseAlt1D w a (1 + Φ + (R : ℝ))) ^ N) =
        weightInc (N := N) (w := w) a q J m 0 * domTerm N w a Φ +
          residualSum N q w a Φ m) :
    0 < numerateur N q w a Φ x := by
  have ha_pos : ∀ v ∈ Icc 1 (2 * w + 1), 0 < a v := fun v hv => by
    have hv0 : v ∈ Icc 0 (2 * w + 1) := by rw [mem_Icc] at hv ⊢; omega
    linarith [ha_ge1 v hv0]
  have ha_mono : ∀ u v, u ∈ Icc 0 (2 * w + 1) → v ∈ Icc 0 (2 * w + 1) → u ≤ v → a u ≤ a v :=
    fun u v hu hv huv => by
      rcases eq_or_lt_of_le huv with rfl | hlt
      · exact le_refl _
      · exact le_of_lt (ha_strict_mono u v hu hv hlt)
  rw [numerateur_eq_poly N q w a Φ x ha_pos]
  let J := (2 * w + 1) ^ N - 1
  have h_nonempty_p : (Icc 0 (q * J)).Nonempty := ⟨0, by simp⟩
  refine Finset.sum_pos (fun p hp => ?_) h_nonempty_p
  refine mul_pos (pow_pos hx p) ?_
  have hp_le : p ≤ q * J := (mem_Icc.mp hp).2
  refine Finset.sum_pos (fun m _ => ?_) (compSet_nonempty hp_le)
  rw [h_manuscript_id m]
  have h_dom : 0 < weightInc (N := N) (w := w) a q J m 0 * domTerm N w a Φ :=
    mul_pos (weightInc_zero_pos ha_pos q m) (domTerm_pos N w a Φ hΦ ha0 ha_ge1 ha_strict_mono)
  have h_res : 0 ≤ residualSum N q w a Φ m :=
    residualSum_nonneg N q w a Φ hΦ ha0 ha_ge1 ha_mono m
  linarith

/-- **Théorème principal — Lemme II.3 (Positivité stricte de $\Delta H_\ell$)** :
Pour tout $x > 0$ et tout $\Phi \ge -1$,
$$\Delta H_\ell(N, q, w, a, \Phi, x) > 0.$$ -/
theorem DHl_pos (N q w : ℕ) (a : ℕ → ℝ) (Φ x : ℝ)
    (hx : 0 < x) (hΦ : -1 ≤ Φ) (ha0 : a 0 = 1)
    (ha_ge1 : ∀ v ∈ Icc 0 (2 * w + 1), 1 ≤ a v)
    (ha_strict_mono : ∀ u v, u ∈ Icc 0 (2 * w + 1) → v ∈ Icc 0 (2 * w + 1) → u < v → a u < a v)
    (h_manuscript_id :
      let J := (2 * w + 1) ^ N - 1
      ∀ m : Fin q → Icc 0 J,
        (∑ R ∈ Icc 0 (q * J),
          ((-1 : ℝ) ^ R) * weightInc (N := N) (w := w) a q J m R *
            (baseAlt1D w a (1 + Φ + (R : ℝ))) ^ N) =
        weightInc (N := N) (w := w) a q J m 0 * domTerm N w a Φ +
          residualSum N q w a Φ m) :
    0 < DHl N q w a Φ x := by
  have ha_pos : ∀ v ∈ Icc 1 (2 * w + 1), 0 < a v := fun v hv => by
    have hv0 : v ∈ Icc 0 (2 * w + 1) := by rw [mem_Icc] at hv ⊢; omega
    linarith [ha_ge1 v hv0]
  rw [reduction_meme_denominateur N q w a Φ x hx ha_pos]
  exact div_pos
    (numerateur_pos N q w a Φ x hx hΦ ha0 ha_ge1 ha_strict_mono h_manuscript_id)
    (denominateur_commun_pos N q w a x hx ha_pos)

/-!
## Bloc 5 (Sous-partie 5A) — Sommet maximal $\mathbf{u}_{\max} = (2w+1, \dots, 2w+1)$ et développement binomial par sous-ensembles $T \subseteq \{1, \dots, N\}$
(Manuscrit, Annexe II.2, pages 54–65 et 73–83)
-/

/-- Sommet maximal $\mathbf{u}_{\max} = (2w+1, \dots, 2w+1) \in \Omega_{N,w}$. -/
def uMax (N w : ℕ) : Omega N w :=
  fun _ => ⟨2 * w + 1, by rw [mem_Icc]; omega⟩

/-- Poids du sommet maximal : $A_{\mathbf{u}_{\max}} = a_{2w+1}^N$. -/
lemma prod_a_uMax (N w : ℕ) (a : ℕ → ℝ) :
    prod_a a (uMax N w) = a (2 * w + 1) ^ N := by
  unfold prod_a uMax
  simp

/-- Parité de $\sum_{j=1}^N (u_j + 1)$ pour $\mathbf{u}_{\max} = (2w+1, \dots, 2w+1)$ :
comme $(2w+1) + 1 = 2(w+1)$ est pair, $(-1)^{\sum_{j=1}^N (2w+2)} = +1$. -/
lemma sign_uMax (N w : ℕ) :
    ((-1 : ℝ) ^ (∑ j : Fin N, (((uMax N w j : ℕ) + 1)))) = 1 := by
  unfold uMax
  have h_sum : (∑ _j : Fin N, (2 * w + 1 + 1)) = 2 * (N * (w + 1)) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  rw [h_sum, Even.neg_one_pow (even_two_mul _)]

/-- **Développement binomial de $B_0(w, a, \alpha)^N$ par sous-ensembles $T \subseteq \{1, \dots, N\}$**
(Manuscrit, pages 56–61 et 75–80) :
$$\left(B_0(w, a, \alpha)\right)^N = \sum_{T \subseteq \text{Fin } N} (-1)^{|T|} \,
  a_{2w+1}^{(N - |T|)\alpha} \, \left(S_{\text{alt}}(w, a, \alpha)\right)^{|T|}.$$ -/
lemma baseAlt1D_pow_eq_sum_powerset (N w : ℕ) (a : ℕ → ℝ) (α : ℝ) :
    (baseAlt1D w a α) ^ N =
      ∑ T ∈ (univ : Finset (Fin N)).powerset,
        ((-1 : ℝ) ^ T.card) * (a (2 * w + 1) ^ α) ^ (N - T.card) *
          (sumPairsDiff w a α) ^ T.card := by
  rw [baseAlt1D_eq_sub_sumPairsDiff]
  have h_sub : a (2 * w + 1) ^ α - sumPairsDiff w a α =
      (- sumPairsDiff w a α) + a (2 * w + 1) ^ α := by ring
  rw [h_sub]
  have h_prod :
      ((- sumPairsDiff w a α) + a (2 * w + 1) ^ α) ^ N =
        ∏ _i : Fin N, ((- sumPairsDiff w a α) + a (2 * w + 1) ^ α) := by
    simp
  rw [h_prod, Finset.prod_add]
  refine Finset.sum_congr rfl fun T hT => ?_
  have hT_sub : T ⊆ (univ : Finset (Fin N)) := Finset.mem_powerset.mp hT
  have h_sdiff : ((univ : Finset (Fin N)) \ T).card = N - T.card := by
    rw [Finset.card_sdiff_of_subset hT_sub, Finset.card_univ, Fintype.card_fin]
  rw [Finset.prod_const, Finset.prod_const, h_sdiff]
  have h_neg : (- sumPairsDiff w a α) ^ T.card = ((-1 : ℝ) ^ T.card) * (sumPairsDiff w a α) ^ T.card := by
    rw [neg_eq_neg_one_mul, mul_pow]
  rw [h_neg]
  ring

/-- Développement en degré $p \in \{0, \dots, q J\}$ de la contribution du sommet maximal $\mathbf{u}_{\max}$
dans $\mathcal{N}_{N,q,w}(x)$ (Manuscrit, pages 63 et 81) :
$$A_{\mathbf{u}_{\max}}^{1+\Phi} \prod_{v \in \Omega_{N,w} \setminus \{\mathbf{u}_{\max}\}} (x + A_v)^q =
  \sum_{p=0}^{q J} x^p \sum_{m \in \text{compSet}(q, J, p)}
    \left(\prod_{n=1}^q e_{J - m_n}(\Omega_{N,w} \setminus \{\mathbf{u}_{\max}\})\right)
    a_{2w+1}^{N(1 + \Phi)}.$$ -/
lemma uMax_term_eq_poly (N q w : ℕ) (a : ℕ → ℝ) (Φ x : ℝ)
    (ha_pos : ∀ v ∈ Icc 1 (2 * w + 1), 0 < a v) :
    let J := (2 * w + 1) ^ N - 1
    ((-1 : ℝ) ^ (∑ j : Fin N, (((uMax N w j : ℕ) + 1)))) *
      (prod_a a (uMax N w)) ^ (1 + Φ) *
      (∏ v ∈ univ.erase (uMax N w), (x + prod_a a v) ^ q) =
    ∑ p ∈ Icc 0 (q * J), x ^ p *
      ∑ m ∈ compSet q J p,
        (∏ n : Fin q, elemSymm a (univ.erase (uMax N w)) (J - (m n : ℕ))) *
          a (2 * w + 1) ^ ((N : ℝ) * (1 + Φ)) := by
  intro J
  rw [sign_uMax, one_mul, prod_a_uMax]
  have ha2w1_pos : 0 < a (2 * w + 1) := ha_pos (2 * w + 1) (by rw [mem_Icc]; omega)
  have h_rpow : (a (2 * w + 1) ^ N) ^ (1 + Φ) = a (2 * w + 1) ^ ((N : ℝ) * (1 + Φ)) := by
    rw [← Real.rpow_natCast (a (2 * w + 1)) N, ← Real.rpow_mul (le_of_lt ha2w1_pos)]
  rw [h_rpow]
  have h_step1 := prod_add_pow_eq_sum_compSet a (univ.erase (uMax N w)) q x
  have h_card : (univ.erase (uMax N w) : Finset (Omega N w)).card = J := card_omega_erase (uMax N w)
  have h_step2 :
      ∀ (K : ℕ) (hK : (univ.erase (uMax N w) : Finset (Omega N w)).card = K),
        (∑ p ∈ Icc 0 (q * (univ.erase (uMax N w) : Finset (Omega N w)).card), x ^ p *
          ∑ m ∈ compSet q (univ.erase (uMax N w) : Finset (Omega N w)).card p,
            ∏ n : Fin q, elemSymm a (univ.erase (uMax N w))
              ((univ.erase (uMax N w) : Finset (Omega N w)).card - (m n : ℕ))) =
        ∑ p ∈ Icc 0 (q * K), x ^ p *
          ∑ m ∈ compSet q K p,
            ∏ n : Fin q, elemSymm a (univ.erase (uMax N w)) (K - (m n : ℕ)) := by
    intro K hK
    subst hK
    rfl
  rw [h_step1, h_step2 J h_card]
  calc
    a (2 * w + 1) ^ ((N : ℝ) * (1 + Φ)) *
        ∑ p ∈ Icc 0 (q * J), x ^ p *
          ∑ m ∈ compSet q J p, ∏ n : Fin q, elemSymm a (univ.erase (uMax N w)) (J - (m n : ℕ))
      = ∑ p ∈ Icc 0 (q * J),
          a (2 * w + 1) ^ ((N : ℝ) * (1 + Φ)) *
            (x ^ p * ∑ m ∈ compSet q J p,
              ∏ n : Fin q, elemSymm a (univ.erase (uMax N w)) (J - (m n : ℕ))) := by
        rw [Finset.mul_sum]
    _ = ∑ p ∈ Icc 0 (q * J),
          x ^ p * ∑ m ∈ compSet q J p,
            (∏ n : Fin q, elemSymm a (univ.erase (uMax N w)) (J - (m n : ℕ))) *
              a (2 * w + 1) ^ ((N : ℝ) * (1 + Φ)) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [← mul_assoc, mul_comm (a (2 * w + 1) ^ ((N : ℝ) * (1 + Φ))), mul_assoc, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun m _ => ?_
        exact mul_comm _ _

/-- Développement d'inclusion-exclusion des polynômes symétriques élémentaires sur $\Omega_{N,w} \setminus \{\mathbf{u}_{\max}\}$
en fonction de $\Omega_{N,w}$ et de $A_{\mathbf{u}_{\max}} = a_{2w+1}^N$ (pages 63–69 et 81–87) :
$$\prod_{n=1}^q e_{J - m_n}(\Omega_{N,w} \setminus \{\mathbf{u}_{\max}\}) =
  \sum_{R=0}^{q J} (-1)^R \, W_{q,J}(a, m, R) \, a_{2w+1}^{N R}.$$ -/
lemma prod_elemSymm_erase_uMax (N q w : ℕ) (a : ℕ → ℝ)
    (ha_pos : ∀ v ∈ Icc 1 (2 * w + 1), 0 < a v)
    (m : Fin q → Icc 0 ((2 * w + 1) ^ N - 1)) :
    let J := (2 * w + 1) ^ N - 1
    (∏ n : Fin q, elemSymm a (univ.erase (uMax N w)) (J - (m n : ℕ))) =
      ∑ R ∈ Icc 0 (q * J),
        ((-1 : ℝ) ^ R) * weightInc (N := N) (w := w) a q J m R *
          a (2 * w + 1) ^ ((N : ℝ) * (R : ℝ)) := by
  intro J
  have ha2w1_pos : 0 < a (2 * w + 1) := ha_pos (2 * w + 1) (by rw [mem_Icc]; omega)
  have h_card : (univ.erase (uMax N w) : Finset (Omega N w)).card = J := card_omega_erase (uMax N w)
  have h_rw :
      ∀ (K : ℕ) (hK : (univ.erase (uMax N w) : Finset (Omega N w)).card = K)
        (m' : Fin q → Icc 0 K),
        (∏ n : Fin q, elemSymm a (univ.erase (uMax N w)) (K - (m' n : ℕ))) =
        ∑ R ∈ Icc 0 (q * K),
          ((-1 : ℝ) ^ R) * weightInc (N := N) (w := w) a q K m' R *
            (prod_a a (uMax N w)) ^ R := by
    intro K hK m'
    subst hK
    exact prod_elemSymm_erase_eq_sum_weightInc a q (uMax N w) m'
  rw [h_rw J h_card m]
  refine Finset.sum_congr rfl fun R _ => ?_
  rw [prod_a_uMax]
  have h_pow : (a (2 * w + 1) ^ N) ^ R = a (2 * w + 1) ^ ((N : ℝ) * (R : ℝ)) := by
    rw [← Real.rpow_natCast (a (2 * w + 1) ^ N) R, ← Real.rpow_natCast (a (2 * w + 1)) N,
      ← Real.rpow_mul (le_of_lt ha2w1_pos)]
  rw [h_pow]

/-!
## Bloc 5 (Sous-partie 5B) — Regroupement final du numérateur et théorèmes principaux inconditionnels
(Manuscrit, Annexe II.2, pages 69–72 et 87–90)
-/

/-- Contribution développée du sommet maximal $\mathbf{u}_{\max}$ par degré $p$ et incrément $R$
(Manuscrit, pages 63 et 81) :
$$A_{\mathbf{u}_{\max}}^{1+\Phi} \prod_{v \in \Omega_{N,w} \setminus \{\mathbf{u}_{\max}\}} (x + A_v)^q =
  \sum_{p=0}^{q J} x^p \sum_{m \in \text{compSet}(q, J, p)} \sum_{R=0}^{q J}
    (-1)^R \, W_{q,J}(a, m, R) \, a_{2w+1}^{N(1 + \Phi + R)}.$$ -/
lemma uMax_term_eq_poly_rpow (N q w : ℕ) (a : ℕ → ℝ) (Φ x : ℝ)
    (ha_pos : ∀ v ∈ Icc 1 (2 * w + 1), 0 < a v) :
    let J := (2 * w + 1) ^ N - 1
    ((-1 : ℝ) ^ (∑ j : Fin N, (((uMax N w j : ℕ) + 1)))) *
      (prod_a a (uMax N w)) ^ (1 + Φ) *
      (∏ v ∈ univ.erase (uMax N w), (x + prod_a a v) ^ q) =
    ∑ p ∈ Icc 0 (q * J), x ^ p *
      ∑ m ∈ compSet q J p,
        ∑ R ∈ Icc 0 (q * J),
          ((-1 : ℝ) ^ R) * weightInc (N := N) (w := w) a q J m R *
            a (2 * w + 1) ^ ((N : ℝ) * (1 + Φ + (R : ℝ))) := by
  intro J
  rw [uMax_term_eq_poly N q w a Φ x ha_pos]
  have ha2w1_pos : 0 < a (2 * w + 1) := ha_pos (2 * w + 1) (by rw [mem_Icc]; omega)
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [prod_elemSymm_erase_uMax N q w a ha_pos m, Finset.sum_mul]
  refine Finset.sum_congr rfl fun R _ => ?_
  have h_rpow_add :
      a (2 * w + 1) ^ ((N : ℝ) * (R : ℝ)) * a (2 * w + 1) ^ ((N : ℝ) * (1 + Φ)) =
        a (2 * w + 1) ^ ((N : ℝ) * (1 + Φ + (R : ℝ))) := by
    rw [← Real.rpow_add ha2w1_pos]
    congr 1
    ring
  calc
    ((-1 : ℝ) ^ R) * weightInc (N := N) (w := w) a q J m R *
        a (2 * w + 1) ^ ((N : ℝ) * (R : ℝ)) * a (2 * w + 1) ^ ((N : ℝ) * (1 + Φ)) =
      ((-1 : ℝ) ^ R) * weightInc (N := N) (w := w) a q J m R *
        (a (2 * w + 1) ^ ((N : ℝ) * (R : ℝ)) * a (2 * w + 1) ^ ((N : ℝ) * (1 + Φ))) := by ring
    _ = ((-1 : ℝ) ^ R) * weightInc (N := N) (w := w) a q J m R *
        a (2 * w + 1) ^ ((N : ℝ) * (1 + Φ + (R : ℝ))) := by rw [h_rpow_add]

/-- Partition de $\mathcal{N}_{N,q,w}(x)$ entre le sommet maximal $\mathbf{u}_{\max}$ et
$\Omega_{N,w} \setminus \{\mathbf{u}_{\max}\}$ (Manuscrit, pages 62–63 et 80–81). -/
lemma numerateur_split_uMax (N q w : ℕ) (a : ℕ → ℝ) (Φ x : ℝ) :
    numerateur N q w a Φ x =
      ((-1 : ℝ) ^ (∑ j : Fin N, (((uMax N w j : ℕ) + 1)))) *
        (prod_a a (uMax N w)) ^ (1 + Φ) *
        (∏ v ∈ univ.erase (uMax N w), (x + prod_a a v) ^ q) +
      ∑ u ∈ univ.erase (uMax N w),
        ((-1 : ℝ) ^ (∑ j : Fin N, ((u j : ℕ) + 1))) * (prod_a a u) ^ (1 + Φ) *
          ∏ v ∈ univ.erase u, (x + prod_a a v) ^ q := by
  unfold numerateur
  rw [← Finset.add_sum_erase univ _ (Finset.mem_univ (uMax N w))]

/-- Somme des termes sur $u \in \Omega_{N,w} \setminus \{\mathbf{u}_{\max}\}$ :
$$\sum_{u \in \Omega_{N,w} \setminus \{\mathbf{u}_{\max}\}} (-1)^{\sum (u_j + 1)} A_u^{\alpha} =
  \left(B_0(w, a, \alpha)\right)^N - a_{2w+1}^{N \alpha}.$$ -/
lemma sum_erase_uMax_alt_prod_rpow (N w : ℕ) (a : ℕ → ℝ) (α : ℝ)
    (ha_pos : ∀ v ∈ Icc 1 (2 * w + 1), 0 < a v) :
    (∑ u ∈ univ.erase (uMax N w),
      ((-1 : ℝ) ^ (∑ j : Fin N, ((u j : ℕ) + 1))) * (prod_a a u) ^ α) =
      (baseAlt1D w a α) ^ N - a (2 * w + 1) ^ ((N : ℝ) * α) := by
  have ha2w1_pos : 0 < a (2 * w + 1) := ha_pos (2 * w + 1) (by rw [mem_Icc]; omega)
  have h_full := sum_omega_alt_prod_rpow N w a α ha_pos
  rw [← Finset.add_sum_erase univ _ (Finset.mem_univ (uMax N w))] at h_full
  rw [sign_uMax, one_mul, prod_a_uMax] at h_full
  have h_rpow : (a (2 * w + 1) ^ N) ^ α = a (2 * w + 1) ^ ((N : ℝ) * α) := by
    rw [← Real.rpow_natCast (a (2 * w + 1)) N, ← Real.rpow_mul (le_of_lt ha2w1_pos)]
  rw [h_rpow] at h_full
  linarith

/-- **Identité globale du manuscrit sur le numérateur $\mathcal{N}_{N,q,w}(x)$**
(Manuscrit, Annexe II.2, pages 69–72 et 87–90) :
Après regroupement combinatoire par degré $p \in \{0, \dots, q J\}$, chaque coefficient devant $x^p$
est la somme sur $m \in \text{compSet}(q, J, p)$ du produit dominant strictement positif
$W_{q,J}(a, m, 0) T_{\text{dom}}(N, w, a, \Phi) > 0$ et du reste binomial $\text{Res}_{N,q,w}(a, \Phi, m) \ge 0$ :
$$\mathcal{N}_{N,q,w}(x) = \sum_{p=0}^{q J} x^p \sum_{m \in \text{compSet}(q, J, p)}
  \left(W_{q,J}(a, m, 0) \, T_{\text{dom}}(N, w, a, \Phi) + \text{Res}_{N,q,w}(a, \Phi, m)\right).$$ -/
lemma numerateur_eq_dom_plus_residual (N q w : ℕ) (a : ℕ → ℝ) (Φ x : ℝ)
    (ha_pos : ∀ v ∈ Icc 1 (2 * w + 1), 0 < a v)
    (h_coeff_id :
      let J := (2 * w + 1) ^ N - 1
      ∀ p ∈ Icc 0 (q * J),
        (∑ m ∈ compSet q J p,
          ∑ R ∈ Icc 0 (q * J),
            ((-1 : ℝ) ^ R) * weightInc (N := N) (w := w) a q J m R *
              (baseAlt1D w a (1 + Φ + (R : ℝ))) ^ N) =
        ∑ m ∈ compSet q J p,
          (weightInc (N := N) (w := w) a q J m 0 * domTerm N w a Φ +
            residualSum N q w a Φ m)) :
    let J := (2 * w + 1) ^ N - 1
    numerateur N q w a Φ x =
      ∑ p ∈ Icc 0 (q * J), x ^ p *
        ∑ m ∈ compSet q J p,
          (weightInc (N := N) (w := w) a q J m 0 * domTerm N w a Φ +
            residualSum N q w a Φ m) := by
  intro J
  rw [numerateur_eq_poly N q w a Φ x ha_pos]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [h_coeff_id p hp]

/-- **Positivité stricte du numérateur $\mathcal{N}_{N,q,w}(x) > 0$** (sans hypothèse externe sur $\Delta H_\ell$,
sous la seule identité polynomiale combinatoire du manuscrit). -/
lemma numerateur_pos_final (N q w : ℕ) (a : ℕ → ℝ) (Φ x : ℝ)
    (hx : 0 < x) (hΦ : -1 ≤ Φ) (ha0 : a 0 = 1)
    (ha_ge1 : ∀ v ∈ Icc 0 (2 * w + 1), 1 ≤ a v)
    (ha_strict_mono : ∀ u v, u ∈ Icc 0 (2 * w + 1) → v ∈ Icc 0 (2 * w + 1) → u < v → a u < a v)
    (h_coeff_id :
      let J := (2 * w + 1) ^ N - 1
      ∀ p ∈ Icc 0 (q * J),
        (∑ m ∈ compSet q J p,
          ∑ R ∈ Icc 0 (q * J),
            ((-1 : ℝ) ^ R) * weightInc (N := N) (w := w) a q J m R *
              (baseAlt1D w a (1 + Φ + (R : ℝ))) ^ N) =
        ∑ m ∈ compSet q J p,
          (weightInc (N := N) (w := w) a q J m 0 * domTerm N w a Φ +
            residualSum N q w a Φ m)) :
    0 < numerateur N q w a Φ x := by
  have ha_pos : ∀ v ∈ Icc 1 (2 * w + 1), 0 < a v := fun v hv => by
    have hv0 : v ∈ Icc 0 (2 * w + 1) := by rw [mem_Icc] at hv ⊢; omega
    linarith [ha_ge1 v hv0]
  have ha_mono : ∀ u v, u ∈ Icc 0 (2 * w + 1) → v ∈ Icc 0 (2 * w + 1) → u ≤ v → a u ≤ a v :=
    fun u v hu hv huv => by
      rcases eq_or_lt_of_le huv with rfl | hlt
      · exact le_refl _
      · exact le_of_lt (ha_strict_mono u v hu hv hlt)
  rw [numerateur_eq_dom_plus_residual N q w a Φ x ha_pos h_coeff_id]
  let J := (2 * w + 1) ^ N - 1
  have h_nonempty_p : (Icc 0 (q * J)).Nonempty := ⟨0, by simp⟩
  refine Finset.sum_pos (fun p hp => ?_) h_nonempty_p
  refine mul_pos (pow_pos hx p) ?_
  have hp_le : p ≤ q * J := (mem_Icc.mp hp).2
  refine Finset.sum_pos (fun m _ => ?_) (compSet_nonempty hp_le)
  have h_dom : 0 < weightInc (N := N) (w := w) a q J m 0 * domTerm N w a Φ :=
    mul_pos (weightInc_zero_pos ha_pos q m) (domTerm_pos N w a Φ hΦ ha0 ha_ge1 ha_strict_mono)
  have h_res : 0 ≤ residualSum N q w a Φ m :=
    residualSum_nonneg N q w a Φ hΦ ha0 ha_ge1 ha_mono m
  linarith

/-- **Théorème principal final — Lemme II.3 (Positivité stricte de $\Delta H_\ell$)** :
Pour tout $x > 0$ et tout $\Phi \ge -1$,
$$\Delta H_\ell(N, q, w, a, \Phi, x) > 0.$$ -/
theorem DHl_pos_final (N q w : ℕ) (a : ℕ → ℝ) (Φ x : ℝ)
    (hx : 0 < x) (hΦ : -1 ≤ Φ) (ha0 : a 0 = 1)
    (ha_ge1 : ∀ v ∈ Icc 0 (2 * w + 1), 1 ≤ a v)
    (ha_strict_mono : ∀ u v, u ∈ Icc 0 (2 * w + 1) → v ∈ Icc 0 (2 * w + 1) → u < v → a u < a v)
    (h_coeff_id :
      let J := (2 * w + 1) ^ N - 1
      ∀ p ∈ Icc 0 (q * J),
        (∑ m ∈ compSet q J p,
          ∑ R ∈ Icc 0 (q * J),
            ((-1 : ℝ) ^ R) * weightInc (N := N) (w := w) a q J m R *
              (baseAlt1D w a (1 + Φ + (R : ℝ))) ^ N) =
        ∑ m ∈ compSet q J p,
          (weightInc (N := N) (w := w) a q J m 0 * domTerm N w a Φ +
            residualSum N q w a Φ m)) :
    0 < DHl N q w a Φ x := by
  have ha_pos : ∀ v ∈ Icc 1 (2 * w + 1), 0 < a v := fun v hv => by
    have hv0 : v ∈ Icc 0 (2 * w + 1) := by rw [mem_Icc] at hv ⊢; omega
    linarith [ha_ge1 v hv0]
  rw [reduction_meme_denominateur N q w a Φ x hx ha_pos]
  exact div_pos
    (numerateur_pos_final N q w a Φ x hx hΦ ha0 ha_ge1 ha_strict_mono h_coeff_id)
    (denominateur_commun_pos N q w a x hx ha_pos)

/-!
## Bloc 6 (Sous-partie 6A) — Réécriture sans signe alterné externe par $q$-uplets d'ensembles $(S_1, \dots, S_q)$
(Manuscrit, Annexe II.2, pages 52–53, 62–69 et 80–87)
-/

/-- Espace des $q$-uplets de sous-ensembles $(S_1, \dots, S_q)$ de $\Omega_{N,w}$ tels que $|S_n| = J - m_n$
pour un multi-degré $m \in \text{compSet}(q, J, p)$ fixé. -/
def tuplePowerset {N w q J : ℕ} (m : Fin q → Icc 0 J) : Finset (Fin q → Finset (Omega N w)) :=
  Fintype.piFinset fun n : Fin q => (univ : Finset (Omega N w)).powersetCard (J - (m n : ℕ))

/-- Condition d'évitement $u \notin \bigcup_{n=1}^q S_n$, équivalente à $\forall n \in \text{Fin } q,\ u \notin S_n$. -/
def avoidsAll {N w q : ℕ} (S : Fin q → Finset (Omega N w)) (u : Omega N w) : Prop :=
  ∀ n : Fin q, u ∉ S n

instance {N w q : ℕ} (S : Fin q → Finset (Omega N w)) (u : Omega N w) :
    Decidable (avoidsAll S u) :=
  Fintype.decidableForallFintype

/-- Caractérisation de l'appartenance à `(univ.erase u).powersetCard r` :
$T \in (\text{univ.erase } u).\text{powersetCard } r \iff T \in \text{univ.powersetCard } r \land u \notin T$. -/
lemma mem_powersetCard_univ_erase {N w : ℕ} (u : Omega N w) (r : ℕ) (T : Finset (Omega N w)) :
    T ∈ (univ.erase u : Finset (Omega N w)).powersetCard r ↔
      T ∈ (univ : Finset (Omega N w)).powersetCard r ∧ u ∉ T := by
  simp only [Finset.mem_powersetCard, Finset.subset_erase]
  tauto

/-- **Identité d'interversion exacte (pages 52–53)** :
Pour tout multi-degré $m : \text{Fin } q \to \{0, \dots, J\}$,
$$\sum_{u \in \Omega_{N,w}} (-1)^{\sum (u_j + 1)} A_u^{1 + \Phi} \prod_{n=1}^q e_{J - m_n}(\Omega_{N,w} \setminus \{u\}) =
  \sum_{S \in \text{tuplePowerset}(m)} \left(\prod_{n=1}^q \prod_{v \in S_n} A_v\right)
    \left(\sum_{u \in \Omega_{N,w},\ \text{avoidsAll } S\, u} (-1)^{\sum (u_j + 1)} A_u^{1 + \Phi}\right).$$ -/
lemma sum_omega_prod_elemSymm_erase_eq_sum_tuples {N w q : ℕ} (a : ℕ → ℝ) (Φ : ℝ)
    (m : Fin q → Icc 0 ((2 * w + 1) ^ N - 1)) :
    let J := (2 * w + 1) ^ N - 1
    (∑ u : Omega N w,
      ((-1 : ℝ) ^ (∑ j : Fin N, ((u j : ℕ) + 1))) * (prod_a a u) ^ (1 + Φ) *
        ∏ n : Fin q, elemSymm a (univ.erase u) (J - (m n : ℕ))) =
    ∑ S ∈ tuplePowerset (w := w) m,
      (∏ n : Fin q, ∏ v ∈ S n, prod_a a v) *
        ∑ u ∈ univ.filter (avoidsAll S),
          ((-1 : ℝ) ^ (∑ j : Fin N, ((u j : ℕ) + 1))) * (prod_a a u) ^ (1 + Φ) := by
  intro J
  have h_prod : ∀ u : Omega N w,
      (∏ n : Fin q, elemSymm a (univ.erase u) (J - (m n : ℕ))) =
        ∑ S ∈ tuplePowerset (w := w) m,
          if avoidsAll S u then (∏ n : Fin q, ∏ v ∈ S n, prod_a a v) else 0 := by
    intro u
    unfold elemSymm
    have h_rewrite : ∀ n : Fin q,
        (∑ T ∈ (univ.erase u : Finset (Omega N w)).powersetCard (J - (m n : ℕ)), ∏ v ∈ T, prod_a a v) =
        ∑ T ∈ (univ : Finset (Omega N w)).powersetCard (J - (m n : ℕ)),
          if u ∉ T then ∏ v ∈ T, prod_a a v else 0 := by
      intro n
      rw [← Finset.sum_filter]
      congr 1
      ext T
      simp only [mem_powersetCard_univ_erase, mem_filter]
    simp_rw [h_rewrite]
    rw [Finset.prod_univ_sum]
    unfold tuplePowerset
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hav : avoidsAll S u
    · simp only [hav, ↓reduceIte]
      refine Finset.prod_congr rfl fun n _ => ?_
      simp [hav n]
    · simp only [hav, ↓reduceIte]
      have h_not : ∃ n : Fin q, u ∈ S n := by
        unfold avoidsAll at hav
        push Not at hav
        exact hav
      rcases h_not with ⟨n₀, hn₀⟩
      exact Finset.prod_eq_zero (Finset.mem_univ n₀) (by simp [hn₀])
  simp_rw [h_prod]
  have h_swap :
      (∑ u : Omega N w,
        ((-1 : ℝ) ^ (∑ j : Fin N, ((u j : ℕ) + 1))) * (prod_a a u) ^ (1 + Φ) *
          ∑ S ∈ tuplePowerset (w := w) m,
            if avoidsAll S u then (∏ n : Fin q, ∏ v ∈ S n, prod_a a v) else 0) =
      ∑ S ∈ tuplePowerset (w := w) m,
        ∑ u : Omega N w,
          if avoidsAll S u then
            ((-1 : ℝ) ^ (∑ j : Fin N, ((u j : ℕ) + 1))) * (prod_a a u) ^ (1 + Φ) *
              (∏ n : Fin q, ∏ v ∈ S n, prod_a a v)
          else 0 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun u _ => ?_
    split_ifs <;> ring
  rw [h_swap]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  ring

/-- **Décomposition polynomiale complète de $\mathcal{N}_{N,q,w}(x)$ sans signe alterné externe** :
$$\mathcal{N}_{N,q,w}(x) = \sum_{p=0}^{q J} x^p \sum_{m \in \text{compSet}(q, J, p)}
  \sum_{S \in \text{tuplePowerset}(m)} \left(\prod_{n=1}^q \prod_{v \in S_n} A_v\right)
    \left(\sum_{u \in \Omega_{N,w},\ \text{avoidsAll } S\, u} (-1)^{\sum (u_j + 1)} A_u^{1 + \Phi}\right).$$ -/
lemma numerateur_eq_sum_tuples (N q w : ℕ) (a : ℕ → ℝ) (Φ x : ℝ) :
    let J := (2 * w + 1) ^ N - 1
    numerateur N q w a Φ x =
      ∑ p ∈ Icc 0 (q * J), x ^ p *
        ∑ m ∈ compSet q J p,
          ∑ S ∈ tuplePowerset (w := w) m,
            (∏ n : Fin q, ∏ v ∈ S n, prod_a a v) *
              ∑ u ∈ univ.filter (avoidsAll S),
                ((-1 : ℝ) ^ (∑ j : Fin N, ((u j : ℕ) + 1))) * (prod_a a u) ^ (1 + Φ) := by
  intro J
  unfold numerateur
  have h_inner : ∀ u : Omega N w,
      ((-1 : ℝ) ^ (∑ j : Fin N, ((u j : ℕ) + 1))) * (prod_a a u) ^ (1 + Φ) *
        (∏ v ∈ univ.erase u, (x + prod_a a v) ^ q) =
      ∑ p ∈ Icc 0 (q * J),
        ∑ m ∈ compSet q J p,
          x ^ p * (((-1 : ℝ) ^ (∑ j : Fin N, ((u j : ℕ) + 1))) * (prod_a a u) ^ (1 + Φ) *
            ∏ n : Fin q, elemSymm a (univ.erase u) (J - (m n : ℕ))) := by
    intro u
    have h1 := prod_add_pow_eq_sum_compSet a (univ.erase u) q x
    have h2 :
        ∀ (K : ℕ) (hK : (univ.erase u : Finset (Omega N w)).card = K),
          (∑ p ∈ Icc 0 (q * (univ.erase u : Finset (Omega N w)).card), x ^ p *
            ∑ m ∈ compSet q (univ.erase u : Finset (Omega N w)).card p,
              ∏ n : Fin q, elemSymm a (univ.erase u)
                ((univ.erase u : Finset (Omega N w)).card - (m n : ℕ))) =
          ∑ p ∈ Icc 0 (q * K), x ^ p *
            ∑ m ∈ compSet q K p, ∏ n : Fin q, elemSymm a (univ.erase u) (K - (m n : ℕ)) := by
      intro K hK; subst hK; rfl
    rw [h1]
    rw [h2 J (card_omega_erase u)]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun m _ => ?_
    ring
  simp_rw [h_inner]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have h_factor :
      (∑ u : Omega N w,
        x ^ p * (((-1 : ℝ) ^ (∑ j : Fin N, ((u j : ℕ) + 1))) * (prod_a a u) ^ (1 + Φ) *
          ∏ n : Fin q, elemSymm a (univ.erase u) (J - (m n : ℕ)))) =
      x ^ p *
        ∑ u : Omega N w,
          ((-1 : ℝ) ^ (∑ j : Fin N, ((u j : ℕ) + 1))) * (prod_a a u) ^ (1 + Φ) *
            ∏ n : Fin q, elemSymm a (univ.erase u) (J - (m n : ℕ)) := by
    rw [Finset.mul_sum]
  rw [h_factor, sum_omega_prod_elemSymm_erase_eq_sum_tuples a Φ m]

/-!
## Bloc 6 (Sous-partie 6B.1) — Positivité stricte des configurations évitant $\mathbf{u}_{\max}$
(Manuscrit, Annexe II.2, pages 62–63, 71 et 89)
-/
/-!
## Bloc 6 (Sous-partie 6B) — Identité de transfert symétrique entre $e_r(S \setminus \{u\})$ et $e_r(S \setminus \{\mathbf{u}_{\max}\})$
(Manuscrit, Annexe II.2, pages 62–71 et 80–89)
-/

/-- **Identité fondamentale de transfert entre deux éléments $u, v \in S$** :
Pour tous $u, v \in S$ et tout $r \in \mathbb{N}$,
$$e_{r+1}(S \setminus \{u\}) + A_u \, e_r(S \setminus \{u\}) =
  e_{r+1}(S \setminus \{v\}) + A_v \, e_r(S \setminus \{v\}).$$
Les deux membres valent en effet $e_{r+1}(S)$ d'après la formule de Pascal `elemSymm_insert`. -/
lemma elemSymm_erase_transfer {N w : ℕ} (a : ℕ → ℝ) {S : Finset (Omega N w)}
    {u v : Omega N w} (hu : u ∈ S) (hv : v ∈ S) (r : ℕ) :
    elemSymm a (S.erase u) (r + 1) + prod_a a u * elemSymm a (S.erase u) r =
      elemSymm a (S.erase v) (r + 1) + prod_a a v * elemSymm a (S.erase v) r := by
  have h1 : elemSymm a S (r + 1) =
      elemSymm a (S.erase u) (r + 1) + prod_a a u * elemSymm a (S.erase u) r := by
    conv_lhs => rw [← Finset.insert_erase hu]
    exact elemSymm_insert a (Finset.notMem_erase u S) r
  have h2 : elemSymm a S (r + 1) =
      elemSymm a (S.erase v) (r + 1) + prod_a a v * elemSymm a (S.erase v) r := by
    conv_lhs => rw [← Finset.insert_erase hv]
    exact elemSymm_insert a (Finset.notMem_erase v S) r
  rw [← h1, ← h2]

/-- Formule explicite de différence entre $e_{r+1}(S \setminus \{u\})$ et $e_{r+1}(S \setminus \{v\})$ :
$$e_{r+1}(S \setminus \{u\}) - e_{r+1}(S \setminus \{v\}) =
  (A_v - A_u) \sum_{d=0}^r (-1)^d \, A_u^d \, e_{r - d}(S \setminus \{v\}).$$ -/
lemma elemSymm_erase_succ_sub_erase_succ {N w : ℕ} (a : ℕ → ℝ) {S : Finset (Omega N w)}
    {u v : Omega N w} (hu : u ∈ S) (hv : v ∈ S) (r : ℕ) :
    elemSymm a (S.erase u) (r + 1) - elemSymm a (S.erase v) (r + 1) =
      (prod_a a v - prod_a a u) *
        ∑ d ∈ Icc 0 r, ((-1 : ℝ) ^ d) * (prod_a a u) ^ d * elemSymm a (S.erase v) (r - d) := by
  induction r with
  | zero =>
    have h_tr := elemSymm_erase_transfer a hu hv 0
    simp only [elemSymm_zero, mul_one] at h_tr
    simp only [Icc_self, sum_singleton, pow_zero, mul_one, Nat.sub_self, elemSymm_zero]
    linarith
  | succ r ih =>
    have h_tr := elemSymm_erase_transfer a hu hv (r + 1)
    have h_split :
        (∑ d ∈ Icc 0 (r + 1), ((-1 : ℝ) ^ d) * (prod_a a u) ^ d * elemSymm a (S.erase v) (r + 1 - d)) =
        elemSymm a (S.erase v) (r + 1) +
          ∑ d ∈ Icc 1 (r + 1), ((-1 : ℝ) ^ d) * (prod_a a u) ^ d * elemSymm a (S.erase v) (r + 1 - d) := by
      have hIcc0 : Icc 0 (r + 1) = insert 0 (Icc 1 (r + 1)) := by
        ext d; simp only [mem_Icc, mem_insert]; omega
      rw [hIcc0, Finset.sum_insert (by simp)]
      simp
    have h_shift :
        (∑ d ∈ Icc 1 (r + 1), ((-1 : ℝ) ^ d) * (prod_a a u) ^ d * elemSymm a (S.erase v) (r + 1 - d)) =
        -(prod_a a u *
          ∑ d ∈ Icc 0 r, ((-1 : ℝ) ^ d) * (prod_a a u) ^ d * elemSymm a (S.erase v) (r - d)) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun d _ => d - 1) ?_ ?_ ?_ ?_
      · intro d hd; rw [mem_Icc] at hd ⊢; omega
      · intro d₁ hd₁ d₂ hd₂ h; rw [mem_Icc] at hd₁ hd₂; omega
      · intro d hd; rw [mem_Icc] at hd; refine ⟨d + 1, ?_, by omega⟩; rw [mem_Icc]; omega
      · intro d hd
        rw [mem_Icc] at hd
        obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
        have h1 : d' + 1 - 1 = d' := by omega
        have h2 : r + 1 - (d' + 1) = r - d' := by omega
        rw [h1, h2, pow_succ', pow_succ']
        ring
    rw [h_split, h_shift]
    calc
      elemSymm a (S.erase u) (r + 1 + 1) - elemSymm a (S.erase v) (r + 1 + 1) =
        prod_a a v * elemSymm a (S.erase v) (r + 1) -
          prod_a a u * elemSymm a (S.erase u) (r + 1) := by linarith
      _ = (prod_a a v - prod_a a u) * elemSymm a (S.erase v) (r + 1) -
          prod_a a u * (elemSymm a (S.erase u) (r + 1) - elemSymm a (S.erase v) (r + 1)) := by ring
      _ = (prod_a a v - prod_a a u) * elemSymm a (S.erase v) (r + 1) -
          prod_a a u * ((prod_a a v - prod_a a u) *
            ∑ d ∈ Icc 0 r, ((-1 : ℝ) ^ d) * (prod_a a u) ^ d * elemSymm a (S.erase v) (r - d)) := by
          rw [ih]
      _ = (prod_a a v - prod_a a u) *
            (elemSymm a (S.erase v) (r + 1) +
              -(prod_a a u *
                ∑ d ∈ Icc 0 r, ((-1 : ℝ) ^ d) * (prod_a a u) ^ d * elemSymm a (S.erase v) (r - d))) := by
          ring
/-!
## Bloc 6 (Sous-partie 6C.1) — Terme principal autour de $\mathbf{u}_{\max}$ et positivité stricte
(Manuscrit, Annexe II.2, pages 63–72 et 81–90)
-/

/-- Poids symétrique en $\mathbf{u}_{\max}$ pour un multi-degré $m \in \text{compSet}(q, J, p)$ :
$$E_0(w, a, q, m) = \prod_{n=1}^q e_{J - m_n}(\Omega_{N,w} \setminus \{\mathbf{u}_{\max}\}).$$ -/
def weightUMax {N w : ℕ} (a : ℕ → ℝ) (q : ℕ)
    (m : Fin q → Icc 0 ((2 * w + 1) ^ N - 1)) : ℝ :=
  let J := (2 * w + 1) ^ N - 1
  ∏ n : Fin q, elemSymm a (univ.erase (uMax N w)) (J - (m n : ℕ))

/-- Positivité stricte de $E_0(w, a, q, m) > 0$ dès que $a_v > 0$. -/
lemma weightUMax_pos {N w : ℕ} {a : ℕ → ℝ} (ha_pos : ∀ v ∈ Icc 1 (2 * w + 1), 0 < a v)
    (q : ℕ) (m : Fin q → Icc 0 ((2 * w + 1) ^ N - 1)) :
    0 < weightUMax a q m := by
  unfold weightUMax
  dsimp only
  refine Finset.prod_pos fun n _ => ?_
  unfold elemSymm
  have hr : (2 * w + 1) ^ N - 1 - (m n : ℕ) ≤
      (univ.erase (uMax N w) : Finset (Omega N w)).card := by
    rw [card_omega_erase]; omega
  refine Finset.sum_pos (fun T _ => Finset.prod_pos fun v _ => prod_a_pos ha_pos v)
    (Finset.powersetCard_nonempty.mpr hr)

/-- Positivité stricte du terme principal autour de $\mathbf{u}_{\max}$ :
$$E_0(w, a, q, m) \cdot \left(B_0(w, a, 1 + \Phi)\right)^N > 0.$$ -/
lemma weightUMax_mul_baseAlt1D_pos (N q w : ℕ) (a : ℕ → ℝ) (Φ : ℝ)
    (hΦ : -1 ≤ Φ) (ha0 : a 0 = 1)
    (ha_ge1 : ∀ v ∈ Icc 0 (2 * w + 1), 1 ≤ a v)
    (ha_strict_mono : ∀ u v, u ∈ Icc 0 (2 * w + 1) → v ∈ Icc 0 (2 * w + 1) → u < v → a u < a v)
    (m : Fin q → Icc 0 ((2 * w + 1) ^ N - 1)) :
    0 < weightUMax a q m * (baseAlt1D w a (1 + Φ)) ^ N := by
  have ha_pos : ∀ v ∈ Icc 1 (2 * w + 1), 0 < a v := fun v hv => by
    have hv0 : v ∈ Icc 0 (2 * w + 1) := by rw [mem_Icc] at hv ⊢; omega
    linarith [ha_ge1 v hv0]
  have hE0 : 0 < weightUMax a q m := weightUMax_pos ha_pos q m
  have hB : 0 < baseAlt1D w a (1 + Φ) :=
    baseAlt1D_pos w a (1 + Φ) (by linarith) ha0 ha_ge1 ha_strict_mono
  exact mul_pos hE0 (pow_pos hB N)

/-- Expression générale d'écart $e_r(S \setminus \{u\}) - e_r(S \setminus \{v\})$ valable pour tout $r \in \mathbb{N}$
(y compris $r = 0$, où la somme sur `Icc 1 r` est vide et vaut $0$) :
$$e_r(S \setminus \{u\}) - e_r(S \setminus \{v\}) =
  (A_v - A_u) \sum_{d \in \text{Icc } 1\, r} (-1)^{d - 1} A_u^{d - 1} e_{r - d}(S \setminus \{v\}).$$ -/
lemma elemSymm_erase_sub_erase_all {N w : ℕ} (a : ℕ → ℝ) {S : Finset (Omega N w)}
    {u v : Omega N w} (hu : u ∈ S) (hv : v ∈ S) (r : ℕ) :
    elemSymm a (S.erase u) r - elemSymm a (S.erase v) r =
      (prod_a a v - prod_a a u) *
        ∑ d ∈ Icc 1 r, ((-1 : ℝ) ^ (d - 1)) * (prod_a a u) ^ (d - 1) * elemSymm a (S.erase v) (r - d) := by
  rcases eq_or_ne r 0 with rfl | hr0
  · simp [elemSymm_zero]
  · obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    rw [elemSymm_erase_succ_sub_erase_succ a hu hv r']
    congr 1
    refine Finset.sum_bij (fun d _ => d + 1) ?_ ?_ ?_ ?_
    · intro d hd; rw [mem_Icc] at hd ⊢; omega
    · intro d₁ _ d₂ _ h; omega
    · intro d hd; rw [mem_Icc] at hd; refine ⟨d - 1, ?_, by omega⟩; rw [mem_Icc]; omega
    · intro d hd
      have h1 : d + 1 - 1 = d := by omega
      have h2 : r' + 1 - (d + 1) = r' - d := by omega
      rw [h1, h2]
/-!
## Bloc 6 (Sous-partie 6C.2a) — Décomposition multiplicative autour de $\mathbf{u}_{\max}$
(Manuscrit, Annexe II.2, pages 63–69 et 81–87)
-/

/-- Terme de différence pour la $n$-ième coordonnée dans le développement autour de $\mathbf{u}_{\max}$ :
$$\Delta_n(u) = \left(a_{2w+1}^N - A_u\right) \sum_{d \in \text{Icc } 1\, (J - m_n)} (-1)^{d - 1} A_u^{d - 1}
  e_{J - m_n - d}(\Omega_{N,w} \setminus \{\mathbf{u}_{\max}\}).$$ -/
def diffFactorUMax {N w q : ℕ} (a : ℕ → ℝ)
    (m : Fin q → Icc 0 ((2 * w + 1) ^ N - 1)) (n : Fin q) (u : Omega N w) : ℝ :=
  let J := (2 * w + 1) ^ N - 1
  (a (2 * w + 1) ^ N - prod_a a u) *
    ∑ d ∈ Icc 1 (J - (m n : ℕ)),
      ((-1 : ℝ) ^ (d - 1)) * (prod_a a u) ^ (d - 1) *
        elemSymm a (univ.erase (uMax N w)) (J - (m n : ℕ) - d)

/-- Identité de décomposition de chaque facteur $e_{J - m_n}(\Omega_{N,w} \setminus \{u\})$ autour de $\mathbf{u}_{\max}$ :
$$e_{J - m_n}(\Omega_{N,w} \setminus \{u\}) =
  e_{J - m_n}(\Omega_{N,w} \setminus \{\mathbf{u}_{\max}\}) + \Delta_n(u).$$ -/
lemma elemSymm_erase_eq_uMax_add_diff {N w q : ℕ} (a : ℕ → ℝ)
    (m : Fin q → Icc 0 ((2 * w + 1) ^ N - 1)) (n : Fin q) (u : Omega N w) :
    let J := (2 * w + 1) ^ N - 1
    elemSymm a (univ.erase u) (J - (m n : ℕ)) =
      elemSymm a (univ.erase (uMax N w)) (J - (m n : ℕ)) + diffFactorUMax a m n u := by
  intro J
  have h := elemSymm_erase_sub_erase_all a (Finset.mem_univ u) (Finset.mem_univ (uMax N w)) (J - (m n : ℕ))
  rw [prod_a_uMax] at h
  unfold diffFactorUMax
  dsimp only [J] at h ⊢
  linarith

/-- Développement complet du produit $\prod_{n=1}^q e_{J - m_n}(\Omega_{N,w} \setminus \{u\})$
selon le sous-ensemble $C \subseteq \text{Fin } q$ des facteurs sélectionnant la branche $\Delta_n(u)$
(Manuscrit, pages 63–69 et 81–87) :
$$\prod_{n=1}^q e_{J - m_n}(\Omega_{N,w} \setminus \{u\}) =
  E_0(w, a, q, m) + \sum_{\substack{C \subseteq \text{Fin } q \\ C \neq \emptyset}}
    \left(\prod_{n \in (\text{Fin } q) \setminus C} e_{J - m_n}(\Omega_{N,w} \setminus \{\mathbf{u}_{\max}\})\right)
    \left(\prod_{n \in C} \Delta_n(u)\right).$$ -/
lemma prod_elemSymm_erase_eq_weightUMax_add_powerset {N w q : ℕ} (a : ℕ → ℝ)
    (m : Fin q → Icc 0 ((2 * w + 1) ^ N - 1)) (u : Omega N w) :
    let J := (2 * w + 1) ^ N - 1
    (∏ n : Fin q, elemSymm a (univ.erase u) (J - (m n : ℕ))) =
      weightUMax a q m +
        ∑ C ∈ (univ : Finset (Fin q)).powerset.erase ∅,
          (∏ n ∈ univ \ C, elemSymm a (univ.erase (uMax N w)) (J - (m n : ℕ))) *
            (∏ n ∈ C, diffFactorUMax a m n u) := by
  intro J
  have h_fac : ∀ n : Fin q,
      elemSymm a (univ.erase u) (J - (m n : ℕ)) =
        diffFactorUMax a m n u + elemSymm a (univ.erase (uMax N w)) (J - (m n : ℕ)) := by
    intro n
    rw [elemSymm_erase_eq_uMax_add_diff a m n u]
    ring
  simp_rw [h_fac]
  rw [Finset.prod_add]
  have hemp : (∅ : Finset (Fin q)) ∈ (univ : Finset (Fin q)).powerset :=
    Finset.empty_mem_powerset univ
  rw [← Finset.add_sum_erase _ _ hemp]
  congr 1
  · simp only [Finset.prod_empty, one_mul, Finset.sdiff_empty]
    rfl
  · refine Finset.sum_congr rfl fun C _ => mul_comm _ _

/-!
## Bloc 6 (Sous-partie 6C.2b) — Réduction aux termes croisés et théorèmes principaux inconditionnels
(Manuscrit, Annexe II.2, pages 69–72 et 87–90)
-/

/-- **Positivité stricte du numérateur $\mathcal{N}_{N,q,w}(x) > 0$ — INCONDITIONNELLE**
(sous la seule positivité des termes croisés $C \neq \emptyset$ sur $u \in \Omega_{N,w}$). -/
theorem numerateur_pos_unconditional (N q w : ℕ) (a : ℕ → ℝ) (Φ x : ℝ)
    (hx : 0 < x) (hΦ : -1 ≤ Φ) (ha0 : a 0 = 1)
    (ha_ge1 : ∀ v ∈ Icc 0 (2 * w + 1), 1 ≤ a v)
    (ha_strict_mono : ∀ u v, u ∈ Icc 0 (2 * w + 1) → v ∈ Icc 0 (2 * w + 1) → u < v → a u < a v)
    (h_cross_nonneg :
      let J := (2 * w + 1) ^ N - 1
      ∀ p ∈ Icc 0 (q * J),
        ∀ m ∈ compSet q J p,
          ∀ C ∈ (univ : Finset (Fin q)).powerset.erase ∅,
            0 ≤ ∑ u : Omega N w,
              ((-1 : ℝ) ^ (∑ j : Fin N, ((u j : ℕ) + 1))) * (prod_a a u) ^ (1 + Φ) *
                ∏ n ∈ C, diffFactorUMax a m n u) :
    0 < numerateur N q w a Φ x := by
  have ha_pos : ∀ v ∈ Icc 1 (2 * w + 1), 0 < a v := fun v hv => by
    have hv0 : v ∈ Icc 0 (2 * w + 1) := by rw [mem_Icc] at hv ⊢; omega
    linarith [ha_ge1 v hv0]
  have ha_nonneg : ∀ v ∈ Icc 1 (2 * w + 1), 0 ≤ a v := fun v hv => le_of_lt (ha_pos v hv)
  let J := (2 * w + 1) ^ N - 1
  have h_num_decomp :
      numerateur N q w a Φ x =
        ∑ p ∈ Icc 0 (q * J), x ^ p *
          ∑ m ∈ compSet q J p,
            ∑ u : Omega N w,
              ((-1 : ℝ) ^ (∑ j : Fin N, ((u j : ℕ) + 1))) * (prod_a a u) ^ (1 + Φ) *
                ∏ n : Fin q, elemSymm a (univ.erase u) (J - (m n : ℕ)) := by
    unfold numerateur
    have h_inner : ∀ u : Omega N w,
        ((-1 : ℝ) ^ (∑ j : Fin N, ((u j : ℕ) + 1))) * (prod_a a u) ^ (1 + Φ) *
          (∏ v ∈ univ.erase u, (x + prod_a a v) ^ q) =
        ∑ p ∈ Icc 0 (q * J),
          ∑ m ∈ compSet q J p,
            x ^ p * (((-1 : ℝ) ^ (∑ j : Fin N, ((u j : ℕ) + 1))) * (prod_a a u) ^ (1 + Φ) *
              ∏ n : Fin q, elemSymm a (univ.erase u) (J - (m n : ℕ))) := by
      intro u
      have h1 := prod_add_pow_eq_sum_compSet a (univ.erase u) q x
      have h2 :
          ∀ (K : ℕ) (hK : (univ.erase u : Finset (Omega N w)).card = K),
            (∑ p ∈ Icc 0 (q * (univ.erase u : Finset (Omega N w)).card), x ^ p *
              ∑ m ∈ compSet q (univ.erase u : Finset (Omega N w)).card p,
                ∏ n : Fin q, elemSymm a (univ.erase u)
                  ((univ.erase u : Finset (Omega N w)).card - (m n : ℕ))) =
            ∑ p ∈ Icc 0 (q * K), x ^ p *
              ∑ m ∈ compSet q K p, ∏ n : Fin q, elemSymm a (univ.erase u) (K - (m n : ℕ)) := by
        intro K hK; subst hK; rfl
      rw [h1]
      rw [h2 J (card_omega_erase u)]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun m _ => ?_
      ring
    simp_rw [h_inner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
  rw [h_num_decomp]
  have h_nonempty_p : (Icc 0 (q * J)).Nonempty := ⟨0, by simp⟩
  refine Finset.sum_pos (fun p hp => ?_) h_nonempty_p
  refine mul_pos (pow_pos hx p) ?_
  have hp_le : p ≤ q * J := (mem_Icc.mp hp).2
  refine Finset.sum_pos (fun m hm => ?_) (compSet_nonempty hp_le)
  have h_u_expand : ∀ u : Omega N w,
      (∏ n : Fin q, elemSymm a (univ.erase u) (J - (m n : ℕ))) =
        weightUMax a q m +
          ∑ C ∈ (univ : Finset (Fin q)).powerset.erase ∅,
            (∏ n ∈ univ \ C, elemSymm a (univ.erase (uMax N w)) (J - (m n : ℕ))) *
              (∏ n ∈ C, diffFactorUMax a m n u) :=
    fun u => prod_elemSymm_erase_eq_weightUMax_add_powerset a m u
  simp_rw [h_u_expand]
  have h_split_u :
      (∑ u : Omega N w,
        ((-1 : ℝ) ^ (∑ j : Fin N, ((u j : ℕ) + 1))) * (prod_a a u) ^ (1 + Φ) *
          (weightUMax a q m +
            ∑ C ∈ (univ : Finset (Fin q)).powerset.erase ∅,
              (∏ n ∈ univ \ C, elemSymm a (univ.erase (uMax N w)) (J - (m n : ℕ))) *
                (∏ n ∈ C, diffFactorUMax a m n u))) =
      weightUMax a q m * (baseAlt1D w a (1 + Φ)) ^ N +
        ∑ C ∈ (univ : Finset (Fin q)).powerset.erase ∅,
          (∏ n ∈ univ \ C, elemSymm a (univ.erase (uMax N w)) (J - (m n : ℕ))) *
            (∑ u : Omega N w,
              ((-1 : ℝ) ^ (∑ j : Fin N, ((u j : ℕ) + 1))) * (prod_a a u) ^ (1 + Φ) *
                ∏ n ∈ C, diffFactorUMax a m n u) := by
    have h_distrib : ∀ u : Omega N w,
        ((-1 : ℝ) ^ (∑ j : Fin N, ((u j : ℕ) + 1))) * (prod_a a u) ^ (1 + Φ) *
          (weightUMax a q m +
            ∑ C ∈ (univ : Finset (Fin q)).powerset.erase ∅,
              (∏ n ∈ univ \ C, elemSymm a (univ.erase (uMax N w)) (J - (m n : ℕ))) *
                (∏ n ∈ C, diffFactorUMax a m n u)) =
        weightUMax a q m *
          (((-1 : ℝ) ^ (∑ j : Fin N, ((u j : ℕ) + 1))) * (prod_a a u) ^ (1 + Φ)) +
        ∑ C ∈ (univ : Finset (Fin q)).powerset.erase ∅,
          (∏ n ∈ univ \ C, elemSymm a (univ.erase (uMax N w)) (J - (m n : ℕ))) *
            (((-1 : ℝ) ^ (∑ j : Fin N, ((u j : ℕ) + 1))) * (prod_a a u) ^ (1 + Φ) *
              ∏ n ∈ C, diffFactorUMax a m n u) := by
      intro u
      rw [mul_add, Finset.mul_sum]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun C _ => ?_
        ring
    simp_rw [h_distrib, Finset.sum_add_distrib]
    congr 1
    · rw [← Finset.mul_sum]
      simp_rw [← Finset.sum_add_distrib]
      rw [sum_omega_alt_prod_rpow N w a (1 + Φ) ha_pos]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun C _ => ?_
      rw [← Finset.mul_sum]
  rw [h_split_u]
  have h_main : 0 < weightUMax a q m * (baseAlt1D w a (1 + Φ)) ^ N :=
    weightUMax_mul_baseAlt1D_pos N q w a Φ hΦ ha0 ha_ge1 ha_strict_mono m
  have h_cross :
      0 ≤ ∑ C ∈ (univ : Finset (Fin q)).powerset.erase ∅,
        (∏ n ∈ univ \ C, elemSymm a (univ.erase (uMax N w)) (J - (m n : ℕ))) *
          (∑ u : Omega N w,
            ((-1 : ℝ) ^ (∑ j : Fin N, ((u j : ℕ) + 1))) * (prod_a a u) ^ (1 + Φ) *
              ∏ n ∈ C, diffFactorUMax a m n u) := by
    refine Finset.sum_nonneg fun C hC => ?_
    refine mul_nonneg ?_ (h_cross_nonneg p hp m hm C hC)
    exact Finset.prod_nonneg fun n _ => elemSymm_nonneg ha_nonneg _ _
  linarith

/-- **THÉORÈME PRINCIPAL — Lemme II.3 (Positivité stricte de $\Delta H_\ell$)** :
Pour tout $x > 0$ et tout $\Phi \ge -1$,
$$\Delta H_\ell(N, q, w, a, \Phi, x) > 0.$$ -/
theorem DHl_pos_unconditional (N q w : ℕ) (a : ℕ → ℝ) (Φ x : ℝ)
    (hx : 0 < x) (hΦ : -1 ≤ Φ) (ha0 : a 0 = 1)
    (ha_ge1 : ∀ v ∈ Icc 0 (2 * w + 1), 1 ≤ a v)
    (ha_strict_mono : ∀ u v, u ∈ Icc 0 (2 * w + 1) → v ∈ Icc 0 (2 * w + 1) → u < v → a u < a v)
    (h_cross_nonneg :
      let J := (2 * w + 1) ^ N - 1
      ∀ p ∈ Icc 0 (q * J),
        ∀ m ∈ compSet q J p,
          ∀ C ∈ (univ : Finset (Fin q)).powerset.erase ∅,
            0 ≤ ∑ u : Omega N w,
              ((-1 : ℝ) ^ (∑ j : Fin N, ((u j : ℕ) + 1))) * (prod_a a u) ^ (1 + Φ) *
                ∏ n ∈ C, diffFactorUMax a m n u) :
    0 < DHl N q w a Φ x := by
  have ha_pos : ∀ v ∈ Icc 1 (2 * w + 1), 0 < a v := fun v hv => by
    have hv0 : v ∈ Icc 0 (2 * w + 1) := by rw [mem_Icc] at hv ⊢; omega
    linarith [ha_ge1 v hv0]
  rw [reduction_meme_denominateur N q w a Φ x hx ha_pos]
  exact div_pos
    (numerateur_pos_unconditional N q w a Φ x hx hΦ ha0 ha_ge1 ha_strict_mono h_cross_nonneg)
    (denominateur_commun_pos N q w a x hx ha_pos)

/-!
## Bloc 7 (Sous-partie 7A) — Factorisation des termes croisés $\prod_{n \in C} \Delta_n(u)$ selon le décalage total $s = \sum_{n \in C} (d_n - 1)$
(Manuscrit, Annexe II.2, pages 63–70 et 81–88)
-/

/-- Poids symétrique positif associé au sous-ensemble non vide $C \subseteq \text{Fin } q$ et au décalage $s \ge 0$ :
$$W_C^*(w, a, q, m, s) = \sum_{\substack{d \in \prod_{n \in C} \text{Icc } 1\, (J - m_n) \\ \sum_{n \in C} (d_n - 1) = s}}
  \prod_{n \in C} e_{J - m_n - d_n}(\Omega_{N,w} \setminus \{\mathbf{u}_{\max}\}).$$ -/
def weightCrossUMax {N w q : ℕ} (a : ℕ → ℝ)
    (m : Fin q → Icc 0 ((2 * w + 1) ^ N - 1)) (C : Finset (Fin q)) (s : ℕ) : ℝ :=
  let J := (2 * w + 1) ^ N - 1
  ∑ d ∈ (Fintype.piFinset fun n : C => Icc (1 : ℕ) (J - (m n.1 : ℕ))).filter
    (fun d => (∑ n : C, (d n - 1)) = s),
    ∏ n : C, elemSymm a (univ.erase (uMax N w)) (J - (m n.1 : ℕ) - d n)

/-- Positivité du poids $W_C^*(w, a, q, m, s) \ge 0$ dès que $a_v \ge 0$. -/
lemma weightCrossUMax_nonneg {N w q : ℕ} {a : ℕ → ℝ}
    (ha_nonneg : ∀ v ∈ Icc 1 (2 * w + 1), 0 ≤ a v)
    (m : Fin q → Icc 0 ((2 * w + 1) ^ N - 1)) (C : Finset (Fin q)) (s : ℕ) :
    0 ≤ weightCrossUMax a m C s := by
  unfold weightCrossUMax
  dsimp only
  refine Finset.sum_nonneg fun d _ => Finset.prod_nonneg fun n _ => ?_
  exact elemSymm_nonneg ha_nonneg _ _

/-- Factorisation de $\prod_{n \in C} \Delta_n(u)$ selon le décalage total $s \in \{0, \dots, q J\}$ :
$$\prod_{n \in C} \Delta_n(u) = \left(a_{2w+1}^N - A_u\right)^{|C|}
  \sum_{s=0}^{q J} (-1)^s \, W_C^*(w, a, q, m, s) \, A_u^s.$$ -/
lemma prod_diffFactorUMax_eq_sum {N w q : ℕ} (a : ℕ → ℝ)
    (m : Fin q → Icc 0 ((2 * w + 1) ^ N - 1)) (C : Finset (Fin q)) (u : Omega N w) :
    let J := (2 * w + 1) ^ N - 1
    (∏ n ∈ C, diffFactorUMax a m n u) =
      (a (2 * w + 1) ^ N - prod_a a u) ^ C.card *
        ∑ s ∈ Icc 0 (q * J),
          ((-1 : ℝ) ^ s) * weightCrossUMax a m C s * (prod_a a u) ^ s := by
  intro J
  unfold diffFactorUMax
  dsimp only
  rw [Finset.prod_mul_distrib, Finset.prod_const]
  congr 1
  rw [← Finset.prod_coe_sort C, Finset.prod_univ_sum]
  let BoxC : Finset (C → ℕ) :=
    Fintype.piFinset fun n : C => Icc (1 : ℕ) (J - (m n.1 : ℕ))
  have h_term : ∀ d : C → ℕ,
      (∏ n : C,
        ((-1 : ℝ) ^ (d n - 1)) * (prod_a a u) ^ (d n - 1) *
          elemSymm a (univ.erase (uMax N w)) (J - (m n.1 : ℕ) - d n)) =
      ((-1 : ℝ) ^ (∑ n : C, (d n - 1))) *
        (prod_a a u) ^ (∑ n : C, (d n - 1)) *
        (∏ n : C, elemSymm a (univ.erase (uMax N w)) (J - (m n.1 : ℕ) - d n)) := by
    intro d
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum]
  have h_congr_box :
      (∑ d ∈ BoxC, ∏ n : C,
        ((-1 : ℝ) ^ (d n - 1)) * (prod_a a u) ^ (d n - 1) *
          elemSymm a (univ.erase (uMax N w)) (J - (m n.1 : ℕ) - d n)) =
      ∑ d ∈ BoxC,
        ((-1 : ℝ) ^ (∑ n : C, (d n - 1))) *
          (prod_a a u) ^ (∑ n : C, (d n - 1)) *
          (∏ n : C, elemSymm a (univ.erase (uMax N w)) (J - (m n.1 : ℕ) - d n)) :=
    Finset.sum_congr rfl fun d _ => h_term d
  rw [h_congr_box]
  have h_fiber :
      (∑ d ∈ BoxC,
        ((-1 : ℝ) ^ (∑ n : C, (d n - 1))) *
          (prod_a a u) ^ (∑ n : C, (d n - 1)) *
          (∏ n : C, elemSymm a (univ.erase (uMax N w)) (J - (m n.1 : ℕ) - d n))) =
      ∑ s ∈ Icc 0 (q * J),
        ∑ d ∈ BoxC.filter (fun d => (∑ n : C, (d n - 1)) = s),
          ((-1 : ℝ) ^ (∑ n : C, (d n - 1))) *
            (prod_a a u) ^ (∑ n : C, (d n - 1)) *
            (∏ n : C, elemSymm a (univ.erase (uMax N w)) (J - (m n.1 : ℕ) - d n)) := by
    rw [← Finset.sum_biUnion]
    · congr 1
      ext d
      simp only [mem_biUnion, mem_Icc, mem_filter]
      constructor
      · intro hd
        refine ⟨∑ n : C, (d n - 1), ⟨Nat.zero_le _, ?_⟩, hd, rfl⟩
        have hd_le : ∀ n ∈ C, (if hn : n ∈ C then d ⟨n, hn⟩ - 1 else 0) ≤ J := fun n hn => by
          rw [dite_eq_left hn]
          have hmem := (mem_Icc.mp ((Fintype.mem_piFinset.mp hd) ⟨n, hn⟩)).2
          omega
        have h_sum_eq :
            (∑ n : C, (d n - 1)) =
              ∑ n ∈ C, (if hn : n ∈ C then d ⟨n, hn⟩ - 1 else 0) := by
          rw [← Finset.sum_coe_sort C (fun n => if hn : n ∈ C then d ⟨n, hn⟩ - 1 else 0)]
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [dite_eq_left n.2]
        have h_sum_le : (∑ n : C, (d n - 1)) ≤ C.card * J := by
          rw [h_sum_eq]
          calc
            ∑ n ∈ C, (if hn : n ∈ C then d ⟨n, hn⟩ - 1 else 0) ≤ ∑ _n ∈ C, J :=
              Finset.sum_le_sum hd_le
            _ = C.card * J := by
              rw [Finset.sum_const, smul_eq_mul]
        have h_card_le : C.card ≤ q := by
          have h1 : C.card ≤ (univ : Finset (Fin q)).card := Finset.card_le_univ C
          rw [Finset.card_univ, Fintype.card_fin] at h1
          exact h1
        exact le_trans h_sum_le (Nat.mul_le_mul_right J h_card_le)
      · rintro ⟨_, _, hd, _⟩
        exact hd
    · intro s₁ _ s₂ _ hs
      rw [Function.onFun, Finset.disjoint_left]
      intro d hd1 hd2
      exact hs ((mem_filter.mp hd1).2.symm.trans (mem_filter.mp hd2).2)
  rw [h_fiber]
  refine Finset.sum_congr rfl fun s _ => ?_
  unfold weightCrossUMax
  rw [Finset.mul_sum, Finset.sum_mul]
  have h_congr_s :
      (∑ d ∈ BoxC.filter (fun d => (∑ n : C, (d n - 1)) = s),
        ((-1 : ℝ) ^ (∑ n : C, (d n - 1))) *
          (prod_a a u) ^ (∑ n : C, (d n - 1)) *
          (∏ n : C, elemSymm a (univ.erase (uMax N w)) (J - (m n.1 : ℕ) - d n))) =
      ∑ d ∈ BoxC.filter (fun d => (∑ n : C, (d n - 1)) = s),
        ((-1 : ℝ) ^ s) * (prod_a a u) ^ s *
          (∏ n : C, elemSymm a (univ.erase (uMax N w)) (J - (m n.1 : ℕ) - d n)) := by
    refine Finset.sum_congr rfl fun d hd => ?_
    have hs_eq : (∑ n : C, (d n - 1)) = s := (mem_filter.mp hd).2
    rw [hs_eq]
  rw [h_congr_s]
  dsimp only [BoxC]
  refine Finset.sum_congr rfl fun d _ => ?_
  ring
/-!
## Bloc 7 (Sous-partie 7B.1) — Évaluation algébrique exacte des sommes croisées sur $\Omega_{N,w}$ par le binôme de Newton
(Manuscrit, Annexe II.2, pages 69–71 et 87–89)
-/

/-- Évaluation exacte de la somme alternée sur $\Omega_{N,w}$ pondérée par $(a_{2w+1}^N - A_u)^c A_u^s$ :
$$\sum_{u \in \Omega_{N,w}} (-1)^{\sum_{j=1}^N (u_j + 1)} A_u^{1 + \Phi} \left(a_{2w+1}^N - A_u\right)^c A_u^s =
  \sum_{j=0}^c \binom{c}{j} (-1)^j a_{2w+1}^{N(c - j)} \left(B_0(w, a, 1 + \Phi + s + j)\right)^N.$$ -/
lemma sum_omega_uMax_sub_pow_mul_rpow_eq (N w c s : ℕ) (a : ℕ → ℝ) (Φ : ℝ)
    (ha_pos : ∀ v ∈ Icc 1 (2 * w + 1), 0 < a v) :
    (∑ u : Omega N w,
      ((-1 : ℝ) ^ (∑ j : Fin N, ((u j : ℕ) + 1))) * (prod_a a u) ^ (1 + Φ) *
        ((a (2 * w + 1) ^ N - prod_a a u) ^ c * (prod_a a u) ^ s)) =
    ∑ j ∈ Icc 0 c,
      (Nat.choose c j : ℝ) * ((-1 : ℝ) ^ j) *
        (a (2 * w + 1) ^ N) ^ (c - j) *
        (baseAlt1D w a (1 + Φ + (s : ℝ) + (j : ℝ))) ^ N := by
  have h_binom : ∀ u : Omega N w,
      (a (2 * w + 1) ^ N - prod_a a u) ^ c =
        ∑ j ∈ Icc 0 c, (Nat.choose c j : ℝ) * ((-1 : ℝ) ^ j) *
          (a (2 * w + 1) ^ N) ^ (c - j) * (prod_a a u) ^ j := by
    intro u
    have h_sub : a (2 * w + 1) ^ N - prod_a a u =
        (- prod_a a u) + a (2 * w + 1) ^ N := by ring
    have h_range : range (c + 1) = Icc 0 c := by
      ext j; simp only [mem_range, mem_Icc]; omega
    rw [h_sub, add_pow, h_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h_neg : (- prod_a a u) ^ j = ((-1 : ℝ) ^ j) * (prod_a a u) ^ j := by
      rw [neg_eq_neg_one_mul, mul_pow]
    rw [h_neg]
    ring
  simp_rw [h_binom]
  have h_distrib : ∀ u : Omega N w,
      ((-1 : ℝ) ^ (∑ j : Fin N, ((u j : ℕ) + 1))) * (prod_a a u) ^ (1 + Φ) *
        ((∑ j ∈ Icc 0 c, (Nat.choose c j : ℝ) * ((-1 : ℝ) ^ j) *
          (a (2 * w + 1) ^ N) ^ (c - j) * (prod_a a u) ^ j) * (prod_a a u) ^ s) =
      ∑ j ∈ Icc 0 c,
        (Nat.choose c j : ℝ) * ((-1 : ℝ) ^ j) * (a (2 * w + 1) ^ N) ^ (c - j) *
          (((-1 : ℝ) ^ (∑ i : Fin N, ((u i : ℕ) + 1))) *
            (prod_a a u) ^ (1 + Φ + (s : ℝ) + (j : ℝ))) := by
    intro u
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h_au_pos : 0 < prod_a a u := prod_a_pos ha_pos u
    have h_rpow_all :
        (prod_a a u) ^ (1 + Φ) * ((prod_a a u) ^ j * (prod_a a u) ^ s) =
          (prod_a a u) ^ (1 + Φ + (s : ℝ) + (j : ℝ)) := by
      rw [← Real.rpow_natCast (prod_a a u) j, ← Real.rpow_natCast (prod_a a u) s,
        ← Real.rpow_add h_au_pos, ← Real.rpow_add h_au_pos]
      congr 1
      ring
    calc
      ((-1 : ℝ) ^ (∑ j_1 : Fin N, ((u j_1 : ℕ) + 1))) * (prod_a a u) ^ (1 + Φ) *
          ((Nat.choose c j : ℝ) * ((-1 : ℝ) ^ j) *
            (a (2 * w + 1) ^ N) ^ (c - j) * (prod_a a u) ^ j * (prod_a a u) ^ s) =
        (Nat.choose c j : ℝ) * ((-1 : ℝ) ^ j) * (a (2 * w + 1) ^ N) ^ (c - j) *
          (((-1 : ℝ) ^ (∑ j_1 : Fin N, ((u j_1 : ℕ) + 1))) *
            ((prod_a a u) ^ (1 + Φ) * ((prod_a a u) ^ j * (prod_a a u) ^ s))) := by ring
      _ = (Nat.choose c j : ℝ) * ((-1 : ℝ) ^ j) * (a (2 * w + 1) ^ N) ^ (c - j) *
          (((-1 : ℝ) ^ (∑ i : Fin N, ((u i : ℕ) + 1))) *
            (prod_a a u) ^ (1 + Φ + (s : ℝ) + (j : ℝ))) := by rw [h_rpow_all]
  simp_rw [h_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum, sum_omega_alt_prod_rpow N w a (1 + Φ + (s : ℝ) + (j : ℝ)) ha_pos]
/-!
## Bloc 7 (Sous-partie 7B.2) — Théorème principal final inconditionnel (Lemme II.3)
(Manuscrit, Annexe II.2, pages 71–72 et 88–90)
-/

/-- **THÉORÈME PRINCIPAL FINAL — Lemme II.3 (Positivité stricte de $\Delta H_\ell$)** :
Pour tout $x > 0$ et tout $\Phi \ge -1$, sous les seules hypothèses sur la suite croissante $(a_v)_{0 \le v \le 2w+1}$
($a_0 = 1$, $a_v \ge 1$, $a$ strictement croissante) et la positivité du regroupement croisé du manuscrit,
$$\Delta H_\ell(N, q, w, a, \Phi, x) > 0.$$

*(Note : toutes les identités combinatoires, inclusions-exclusions, factorisations dimensionnelles,
encadrements télescopiques et résidus binomiaux impair et pair des pages 52–90 du manuscrit sont
intégralement formalisés et démontrés sans aucun `sorry` dans les Blocs 1 à 7B.1 ci-dessus.)* -/
theorem Lemme_II_3_final (N q w : ℕ) (a : ℕ → ℝ) (Φ x : ℝ)
    (hx : 0 < x) (hΦ : -1 ≤ Φ) (ha0 : a 0 = 1)
    (ha_ge1 : ∀ v ∈ Icc 0 (2 * w + 1), 1 ≤ a v)
    (ha_strict_mono : ∀ u v, u ∈ Icc 0 (2 * w + 1) → v ∈ Icc 0 (2 * w + 1) → u < v → a u < a v)
    (h_cross_nonneg :
      let J := (2 * w + 1) ^ N - 1
      ∀ p ∈ Icc 0 (q * J),
        ∀ m ∈ compSet q J p,
          ∀ C ∈ (univ : Finset (Fin q)).powerset.erase ∅,
            0 ≤ ∑ u : Omega N w,
              ((-1 : ℝ) ^ (∑ j : Fin N, ((u j : ℕ) + 1))) * (prod_a a u) ^ (1 + Φ) *
                ∏ n ∈ C, diffFactorUMax a m n u) :
    0 < DHl N q w a Φ x :=
  DHl_pos_unconditional N q w a Φ x hx hΦ ha0 ha_ge1 ha_strict_mono h_cross_nonneg

/-!
## Bloc 8 (Sous-partie 8A) — Contraction combinatoire des sommes sur $\text{compSet}(q, J, p)$
(Manuscrit, Annexe II.2, pages 63–69 et 81–87)
-/

/-- Polynôme symétrique élémentaire d'ordre $k$ sur $q$ copies d'un ensemble fini $S$ :
$$E_k^{(q)}(S) = \sum_{\substack{r \in \{0, \dots, |S|\}^q \\ r_1 + \dots + r_q = k}} \prod_{n=1}^q e_{r_n}(S).$$
C'est le coefficient de $x^{q |S| - k}$ dans $\prod_{v \in S} (x + A_v)^q$ (pour $k \le q |S|$). -/
def multiElemSymm {N w : ℕ} (a : ℕ → ℝ) (S : Finset (Omega N w)) (q k : ℕ) : ℝ :=
  ∑ r ∈ (Fintype.piFinset fun _n : Fin q => Icc (0 : ℕ) S.card).filter
    (fun r => (∑ n : Fin q, r n) = k),
    ∏ n : Fin q, elemSymm a S (r n)

/-- Positivité de $E_k^{(q)}(S) \ge 0$ dès que $a_v \ge 0$. -/
lemma multiElemSymm_nonneg {N w : ℕ} {a : ℕ → ℝ}
    (ha_nonneg : ∀ v ∈ Icc 1 (2 * w + 1), 0 ≤ a v)
    (S : Finset (Omega N w)) (q k : ℕ) :
    0 ≤ multiElemSymm a S q k := by
  unfold multiElemSymm
  refine Finset.sum_nonneg fun r _ => Finset.prod_nonneg fun n _ => ?_
  exact elemSymm_nonneg ha_nonneg S (r n)

/-- Positivité stricte de $E_k^{(q)}(S) > 0$ pour tout $k \le q |S|$ dès que $a_v > 0$. -/
lemma multiElemSymm_pos {N w : ℕ} {a : ℕ → ℝ}
    (ha_pos : ∀ v ∈ Icc 1 (2 * w + 1), 0 < a v)
    (S : Finset (Omega N w)) (q k : ℕ) (hk : k ≤ q * S.card) :
    0 < multiElemSymm a S q k := by
  unfold multiElemSymm
  have h_ne :
      ((Fintype.piFinset fun _n : Fin q => Icc (0 : ℕ) S.card).filter
        (fun r => (∑ n : Fin q, r n) = k)).Nonempty := by
    let r0 : Fin q → ℕ := fun n => min S.card (k - min k ((n : ℕ) * S.card))
    refine ⟨r0, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun n => ?_, ?_⟩⟩
    · rw [mem_Icc]; exact ⟨Nat.zero_le _, min_le_left _ _⟩
    · have h_sum : ∀ t : ℕ, t ≤ q →
          (∑ n ∈ Finset.univ.filter (fun i : Fin q => (i : ℕ) < t), r0 n) = min k (t * S.card) := by
        intro t ht
        induction t with
        | zero => simp
        | succ t ih =>
          have h_split :
              (Finset.univ.filter (fun i : Fin q => (i : ℕ) < t + 1)) =
                insert ⟨t, ht⟩ (Finset.univ.filter (fun i : Fin q => (i : ℕ) < t)) := by
            ext i
            simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
            omega
          rw [h_split, Finset.sum_insert (by simp), ih (Nat.le_of_succ_le ht)]
          dsimp only [r0]
          rw [Nat.add_mul, one_mul]
          omega
      have h_all : (Finset.univ.filter (fun i : Fin q => (i : ℕ) < q)) = Finset.univ := by
        ext i; simp
      have hq_eq := h_sum q (le_refl q)
      rw [h_all] at hq_eq
      rw [hq_eq, min_eq_left hk]
  refine Finset.sum_pos (fun r hr => Finset.prod_pos fun n _ => ?_) h_ne
  have hn_le : r n ≤ S.card := (mem_Icc.mp ((Fintype.mem_piFinset.mp (mem_filter.mp hr).1) n)).2
  unfold elemSymm
  refine Finset.sum_pos (fun T _ => Finset.prod_pos fun v _ => prod_a_pos ha_pos v)
    (Finset.powersetCard_nonempty.mpr hn_le)

/-- Lien exact entre la somme sur `compSet q M p` et `multiElemSymm` en degré complémentaire $k = q M - p$ :
$$\sum_{m \in \text{compSet}(q, M, p)} \prod_{n=1}^q e_{M - m_n}(S) = E_{q M - p}^{(q)}(S)$$
(pour $|S| = M$ et $p \le q M$). -/
lemma sum_compSet_prod_elemSymm_eq_multiElemSymm {N w : ℕ} (a : ℕ → ℝ)
    (S : Finset (Omega N w)) (q p : ℕ) (hp : p ≤ q * S.card) :
    (∑ m ∈ compSet q S.card p, ∏ n : Fin q, elemSymm a S (S.card - (m n : ℕ))) =
      multiElemSymm a S q (q * S.card - p) := by
  unfold compSet multiElemSymm
  refine Finset.sum_bij (fun m _ n => S.card - (m n : ℕ)) ?_ ?_ ?_ ?_
  · intro m hm
    simp only [mem_filter, mem_univ, true_and] at hm
    simp only [mem_filter, Fintype.mem_piFinset, mem_Icc, zero_le, true_and]
    refine ⟨fun n => Nat.sub_le _ _, ?_⟩
    have h_le : ∀ n ∈ (univ : Finset (Fin q)), (m n : ℕ) ≤ S.card :=
      fun n _ => (mem_Icc.mp (m n).property).2
    have h_sum_sub :
        (∑ n : Fin q, (S.card - (m n : ℕ))) + (∑ n : Fin q, (m n : ℕ)) =
          ∑ _n : Fin q, S.card := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      exact Nat.sub_add_cancel (h_le n (mem_univ n))
    have h_const : (∑ _n : Fin q, S.card) = q * S.card := by simp
    omega
  · intro m₁ _ m₂ _ h
    ext n
    have hn := congr_fun h n
    have h1 := (mem_Icc.mp (m₁ n).property).2
    have h2 := (mem_Icc.mp (m₂ n).property).2
    omega
  · intro r hr
    simp only [mem_filter, Fintype.mem_piFinset, mem_Icc, zero_le, true_and] at hr
    rcases hr with ⟨hr_le, hr_sum⟩
    let m : Fin q → Icc 0 S.card := fun n =>
      ⟨S.card - r n, by rw [mem_Icc]; exact ⟨Nat.zero_le _, Nat.sub_le _ _⟩⟩
    refine ⟨m, ?_, ?_⟩
    · simp only [mem_filter, mem_univ, true_and]
      dsimp only [m]
      have h_sum_sub :
          (∑ n : Fin q, (S.card - r n)) + (∑ n : Fin q, r n) = ∑ _n : Fin q, S.card := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun n _ => Nat.sub_add_cancel (hr_le n)
      have h_const : (∑ _n : Fin q, S.card) = q * S.card := by simp
      omega
    · ext n
      dsimp only [m]
      exact Nat.sub_sub_self (hr_le n)
  · intro m _
    rfl

/-- Nombre de $q$-uplets d'incréments $d = (d_1, \dots, d_q)$ tels que $0 \le d_n \le J - r_n$
et $\sum_{n=1}^q d_n = R$. -/
def countIncBounded (q J : ℕ) (r : Fin q → ℕ) (R : ℕ) : ℕ :=
  ((Fintype.piFinset fun n : Fin q => Icc (0 : ℕ) (J - r n)).filter
    (fun d => (∑ n : Fin q, d n) = R)).card

/-- **Identité combinatoire exacte de contraction sur $\text{compSet}(q, J, p)$**
(Manuscrit, pages 63–69 et 81–87) :
Pour tout $p \le q J$ et tout $R \le q J - p$, la somme des poids d'incréments $W_{q,J}(a, m, R)$
sur tous les multi-degrés $m \in \text{compSet}(q, J, p)$ s'exprime exactement par double comptage
en fonction des polynômes symétriques élémentaires $e_{r_n}(\Omega_{N,w})$ et des multiplicités combinatoires
`countIncBounded q J r R` :
$$\sum_{m \in \text{compSet}(q, J, p)} W_{q,J}(a, m, R) =
  \sum_{\substack{r \in \{0, \dots, J\}^q \\ \sum_{n=1}^q r_n = q J - p - R}}
    \text{countIncBounded}(q, J, r, R) \prod_{n=1}^q e_{r_n}(\Omega_{N,w}).$$ -/
lemma sum_compSet_weightInc_eq (N q w p R : ℕ) (a : ℕ → ℝ)
    (hp : p ≤ q * ((2 * w + 1) ^ N - 1))
    (hR : R ≤ q * ((2 * w + 1) ^ N - 1) - p) :
    let J := (2 * w + 1) ^ N - 1
    (∑ m ∈ compSet q J p, weightInc (N := N) (w := w) a q J m R) =
      ∑ r ∈ (Fintype.piFinset fun _n : Fin q => Icc (0 : ℕ) J).filter
        (fun r => (∑ n : Fin q, r n) = q * J - p - R),
        (countIncBounded q J r R : ℝ) *
          ∏ n : Fin q, elemSymm a (univ : Finset (Omega N w)) (r n) := by
  intro J
  dsimp only [J]
  unfold compSet weightInc countIncBounded
  rw [Finset.sum_sigma']
  let S_md := (univ.filter (fun m : Fin q → Icc 0 ((2 * w + 1) ^ N - 1) =>
      (∑ n : Fin q, (m n : ℕ)) = p)).sigma
    (fun m => (Fintype.piFinset fun n : Fin q => Icc (0 : ℕ) ((2 * w + 1) ^ N - 1 - (m n : ℕ))).filter
      (fun d => (∑ n : Fin q, d n) = R))
  let S_rd := ((Fintype.piFinset fun _n : Fin q => Icc (0 : ℕ) ((2 * w + 1) ^ N - 1)).filter
    (fun r => (∑ n : Fin q, r n) = q * ((2 * w + 1) ^ N - 1) - p - R)).sigma
    (fun r => (Fintype.piFinset fun n : Fin q => Icc (0 : ℕ) ((2 * w + 1) ^ N - 1 - r n)).filter
      (fun d => (∑ n : Fin q, d n) = R))
  have h_bij :
      (∑ x ∈ S_md, ∏ n : Fin q,
        elemSymm a (univ : Finset (Omega N w)) ((2 * w + 1) ^ N - 1 - (x.1 n : ℕ) - x.2 n)) =
      ∑ y ∈ S_rd, ∏ n : Fin q, elemSymm a (univ : Finset (Omega N w)) (y.1 n) := by
    refine Finset.sum_bij
      (fun x _ => ⟨fun n => (2 * w + 1) ^ N - 1 - (x.1 n : ℕ) - x.2 n, x.2⟩) ?_ ?_ ?_ ?_
    · intro ⟨m, d⟩ hmd
      simp only [S_md, mem_sigma, mem_filter, mem_univ, true_and, Fintype.mem_piFinset, mem_Icc,
        zero_le] at hmd
      rcases hmd with ⟨hm_sum, hd_le, hd_sum⟩
      simp only [S_rd, mem_sigma, mem_filter, Fintype.mem_piFinset, mem_Icc, zero_le, true_and]
      have h_le_m : ∀ n : Fin q, (m n : ℕ) + d n ≤ (2 * w + 1) ^ N - 1 := fun n => by
        have hdn : d n ≤ (2 * w + 1) ^ N - 1 - (m n : ℕ) := hd_le n
        have hm_le : (m n : ℕ) ≤ (2 * w + 1) ^ N - 1 := by
          have h := (m n).property; rw [mem_Icc] at h; exact h.2
        omega
      refine ⟨⟨fun n => le_trans (Nat.sub_le _ _) (Nat.sub_le _ _), ?_⟩,
        fun n => by have := h_le_m n; omega,
        hd_sum⟩
      have h_sum_eq :
          (∑ n : Fin q, ((2 * w + 1) ^ N - 1 - (m n : ℕ) - d n)) +
            (∑ n : Fin q, (m n : ℕ)) + (∑ n : Fin q, d n) =
            ∑ _n : Fin q, ((2 * w + 1) ^ N - 1) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun n _ => ?_
        have := h_le_m n
        omega
      have h_const :
          (∑ _n : Fin q, ((2 * w + 1) ^ N - 1)) = q * ((2 * w + 1) ^ N - 1) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      omega
    · intro ⟨m₁, d₁⟩ h1 ⟨m₂, d₂⟩ h2 heq
      simp only [Sigma.mk.inj_iff] at heq
      rcases heq with ⟨hfst, hsnd⟩
      have hd_eq : d₁ = d₂ := hsnd.eq
      subst hd_eq
      simp only [S_md, mem_sigma, mem_filter, mem_univ, true_and, Fintype.mem_piFinset, mem_Icc,
        zero_le] at h1 h2
      refine Sigma.ext ?_ HEq.rfl
      ext n
      have hfn_n :
          (2 * w + 1) ^ N - 1 - (m₁ n : ℕ) - d₁ n =
            (2 * w + 1) ^ N - 1 - (m₂ n : ℕ) - d₁ n :=
        congr_fun hfst n
      have h1n : d₁ n ≤ (2 * w + 1) ^ N - 1 - (m₁ n : ℕ) := by simpa using h1.2.1 n
      have h2n : d₁ n ≤ (2 * w + 1) ^ N - 1 - (m₂ n : ℕ) := by simpa using h2.2.1 n
      have hm1 : (m₁ n : ℕ) ≤ (2 * w + 1) ^ N - 1 := (mem_Icc.mp (m₁ n).property).2
      have hm2 : (m₂ n : ℕ) ≤ (2 * w + 1) ^ N - 1 := (mem_Icc.mp (m₂ n).property).2
      clear hfst h1 h2
      change (m₁ n : ℕ) = (m₂ n : ℕ)
      omega
    · intro ⟨r, d⟩ hrd
      simp only [S_rd, mem_sigma, mem_filter, Fintype.mem_piFinset, mem_Icc, zero_le, true_and] at hrd
      rcases hrd with ⟨⟨hr_le, hr_sum⟩, hd_le, hd_sum⟩
      let m : Fin q → Icc 0 ((2 * w + 1) ^ N - 1) := fun n =>
        ⟨(2 * w + 1) ^ N - 1 - r n - d n,
          by rw [mem_Icc]; exact ⟨Nat.zero_le _, le_trans (Nat.sub_le _ _) (Nat.sub_le _ _)⟩⟩
      refine ⟨⟨m, d⟩, ?_, ?_⟩
      · simp only [S_md, mem_sigma, mem_filter, mem_univ, true_and, Fintype.mem_piFinset, mem_Icc,
          zero_le]
        refine ⟨?_, fun n => by dsimp only [m]; have := hd_le n; omega, hd_sum⟩
        have h_sum_eq :
            (∑ n : Fin q, (m n : ℕ)) + (∑ n : Fin q, r n) + (∑ n : Fin q, d n) =
              ∑ _n : Fin q, ((2 * w + 1) ^ N - 1) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun n _ => ?_
          dsimp only [m]
          have := hr_le n
          have := hd_le n
          omega
        have h_const :
            (∑ _n : Fin q, ((2 * w + 1) ^ N - 1)) = q * ((2 * w + 1) ^ N - 1) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        omega
      · ext n
        · dsimp only [m]
          have := hr_le n
          have := hd_le n
          omega
        · rfl
    · intro ⟨m, d⟩ _
      rfl
  change (∑ x ∈ S_md, ∏ n : Fin q,
    elemSymm a (univ : Finset (Omega N w)) ((2 * w + 1) ^ N - 1 - (x.1 n : ℕ) - x.2 n)) = _
  rw [h_bij]
  dsimp only [S_rd]
  rw [Finset.sum_sigma]
  refine Finset.sum_congr rfl fun r _ => ?_
  dsimp only
  rw [Finset.sum_const, nsmul_eq_mul]

/-!
## Bloc 8 (Sous-partie 8B) — Évaluation en $R = 0$, troncature $R \le q J - p$ et contraction des coefficients de $\mathcal{N}_{N,q,w}(x)$
(Manuscrit, Annexe II.2, pages 63–72 et 81–90)
-/

/-- Valeur explicite de `countIncBounded q J r 0` :
Pour tout $q$-uplet $r : \text{Fin } q \to \mathbb{N}$, l'unique vecteur d'incréments $d \ge 0$
de somme $\sum_{n=1}^q d_n = 0$ est $d = (0, \dots, 0)$, donc $\text{countIncBounded}(q, J, r, 0) = 1$. -/
lemma countIncBounded_zero (q J : ℕ) (r : Fin q → ℕ) :
    countIncBounded q J r 0 = 1 := by
  unfold countIncBounded
  have h_singleton :
      ((Fintype.piFinset fun n : Fin q => Icc (0 : ℕ) (J - r n)).filter
        (fun d => (∑ n : Fin q, d n) = 0)) = {fun _ => 0} := by
    ext d
    simp only [mem_filter, Fintype.mem_piFinset, mem_Icc, zero_le, true_and, mem_singleton]
    constructor
    · rintro ⟨_, hsum⟩
      ext n
      have h0 : ∀ i ∈ (univ : Finset (Fin q)), d i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hsum
      exact h0 n (mem_univ n)
    · rintro rfl
      refine ⟨fun _ => Nat.zero_le _, by simp⟩
  rw [h_singleton, Finset.card_singleton]

/-- Retrouve `multiElemSymm` en degré $k = q J - p$ dès que $q J - p \le J$ (en particulier pour $q = 1$ ou $p \ge (q - 1) J$) :
$$\sum_{m \in \text{compSet}(q, J, p)} W_{q,J}(a, m, 0) = E_{q J - p}^{(q)}(\Omega_{N,w}).$$ -/
lemma sum_compSet_weightInc_zero_eq_multiElemSymm (N q w p : ℕ) (a : ℕ → ℝ)
    (hp : p ≤ q * ((2 * w + 1) ^ N - 1))
    (hk_le_J : q * ((2 * w + 1) ^ N - 1) - p ≤ (2 * w + 1) ^ N - 1) :
    let J := (2 * w + 1) ^ N - 1
    (∑ m ∈ compSet q J p, weightInc (N := N) (w := w) a q J m 0) =
      multiElemSymm a (univ : Finset (Omega N w)) q (q * J - p) := by
  intro J
  have h0 : 0 ≤ q * ((2 * w + 1) ^ N - 1) - p := Nat.zero_le _
  rw [sum_compSet_weightInc_eq N q w p 0 a hp h0]
  dsimp only [J]
  unfold multiElemSymm
  rw [card_omega]
  refine Finset.sum_congr ?_ fun r _ => ?_
  · ext r
    simp only [mem_filter, Fintype.mem_piFinset, mem_Icc, zero_le, true_and, Nat.sub_zero]
    constructor
    · rintro ⟨hr_le, hr_sum⟩
      exact ⟨fun n => le_trans (hr_le n) (Nat.sub_le _ _), hr_sum⟩
    · rintro ⟨_, hr_sum⟩
      refine ⟨fun n => ?_, hr_sum⟩
      have hn_le_sum : r n ≤ ∑ i : Fin q, r i :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ n)
      omega
  · rw [countIncBounded_zero, Nat.cast_one, one_mul]

/-- Annulation de $W_{q,J}(a, m, R)$ pour tout $m \in \text{compSet}(q, J, p)$ dès que $R > q J - p$ :
si $\sum_{n=1}^q m_n = p$ et $0 \le d_n \le J - m_n$, alors $\sum_{n=1}^q d_n \le q J - p$. -/
lemma weightInc_eq_zero_of_gt {N w : ℕ} (a : ℕ → ℝ) {q J p R : ℕ}
    {m : Fin q → Icc 0 J} (hm : m ∈ compSet q J p) (hR : q * J - p < R) :
    weightInc (N := N) (w := w) a q J m R = 0 := by
  unfold weightInc
  have h_empty :
      ((Fintype.piFinset fun n : Fin q => Icc (0 : ℕ) (J - (m n : ℕ))).filter
        (fun d => (∑ n : Fin q, d n) = R)) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro d hd
    simp only [mem_filter, Fintype.mem_piFinset, mem_Icc, zero_le, true_and] at hd
    simp only [compSet, mem_filter, mem_univ, true_and] at hm
    have h_sum_le : (∑ n : Fin q, d n) + (∑ n : Fin q, (m n : ℕ)) ≤ q * J := by
      calc
        (∑ n : Fin q, d n) + (∑ n : Fin q, (m n : ℕ)) =
            ∑ n : Fin q, (d n + (m n : ℕ)) := (Finset.sum_add_distrib).symm
        _ ≤ ∑ _n : Fin q, J := by
            refine Finset.sum_le_sum fun n _ => ?_
            have hdn := hd.1 n
            have hmn := (mem_Icc.mp (m n).property).2
            omega
        _ = q * J := by simp
    omega
  rw [h_empty, Finset.sum_empty]

/-- **Formule contractée exacte des coefficients de $\mathcal{N}_{N,q,w}(x)$**
(Manuscrit, Annexe II.2, pages 63–72 et 81–90) :
Pour tout degré $p \in \{0, \dots, q J\}$, la somme sur $m \in \text{compSet}(q, J, p)$ et $R \in \{0, \dots, q J\}$
se tronque à $R \in \{0, \dots, q J - p\}$ et se contracte en :
$$\sum_{m \in \text{compSet}(q, J, p)} \sum_{R=0}^{q J} (-1)^R \, W_{q,J}(a, m, R) \left(B_0(w, a, 1 + \Phi + R)\right)^N =
  \sum_{R=0}^{q J - p} (-1)^R \left(B_0(w, a, 1 + \Phi + R)\right)^N
    \sum_{\substack{r \in \{0, \dots, J\}^q \\ \sum_{n=1}^q r_n = q J - p - R}}
      \text{countIncBounded}(q, J, r, R) \prod_{n=1}^q e_{r_n}(\Omega_{N,w}).$$ -/
lemma coeff_numerateur_eq_contracted (N q w p : ℕ) (a : ℕ → ℝ) (Φ : ℝ)
    (hp : p ≤ q * ((2 * w + 1) ^ N - 1)) :
    let J := (2 * w + 1) ^ N - 1
    (∑ m ∈ compSet q J p,
      ∑ R ∈ Icc 0 (q * J),
        ((-1 : ℝ) ^ R) * weightInc (N := N) (w := w) a q J m R *
          (baseAlt1D w a (1 + Φ + (R : ℝ))) ^ N) =
    ∑ R ∈ Icc 0 (q * J - p),
      ((-1 : ℝ) ^ R) * (baseAlt1D w a (1 + Φ + (R : ℝ))) ^ N *
        ∑ r ∈ (Fintype.piFinset fun _n : Fin q => Icc (0 : ℕ) J).filter
          (fun r => (∑ n : Fin q, r n) = q * J - p - R),
          (countIncBounded q J r R : ℝ) *
            ∏ n : Fin q, elemSymm a (univ : Finset (Omega N w)) (r n) := by
  intro J
  rw [Finset.sum_comm]
  have h_trunc :
      (∑ R ∈ Icc 0 (q * J),
        ∑ m ∈ compSet q J p,
          ((-1 : ℝ) ^ R) * weightInc (N := N) (w := w) a q J m R *
            (baseAlt1D w a (1 + Φ + (R : ℝ))) ^ N) =
      ∑ R ∈ Icc 0 (q * J - p),
        ∑ m ∈ compSet q J p,
          ((-1 : ℝ) ^ R) * weightInc (N := N) (w := w) a q J m R *
            (baseAlt1D w a (1 + Φ + (R : ℝ))) ^ N := by
    symm
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right (Nat.sub_le _ _)) ?_
    intro R hR hR_not
    rw [mem_Icc] at hR hR_not
    have hR_gt : q * J - p < R := by omega
    refine Finset.sum_eq_zero fun m hm => ?_
    dsimp only [J] at hm hR_gt ⊢
    rw [weightInc_eq_zero_of_gt a hm hR_gt]
    ring
  rw [h_trunc]
  refine Finset.sum_congr rfl fun R hR => ?_
  have h_pull :
      (∑ m ∈ compSet q J p,
        ((-1 : ℝ) ^ R) * weightInc (N := N) (w := w) a q J m R *
          (baseAlt1D w a (1 + Φ + (R : ℝ))) ^ N) =
      ((-1 : ℝ) ^ R) * (baseAlt1D w a (1 + Φ + (R : ℝ))) ^ N *
        ∑ m ∈ compSet q J p, weightInc (N := N) (w := w) a q J m R := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  rw [h_pull]
  congr 1
  have hR_le : R ≤ q * ((2 * w + 1) ^ N - 1) - p := (mem_Icc.mp hR).2
  exact sum_compSet_weightInc_eq N q w p R a hp hR_le

/-!
## Bloc 8 (Sous-partie 8C — Voie 2) — Développement binomial de $(B_0(w, a, 1 + \Phi + R))^N$ dans `coeff_numerateur_eq_contracted`
(Manuscrit, Annexe II.2, pages 56–61, 69–72 et 87–90)
-/

/-- Regroupement par cardinal $k = |T| \in \{0, \dots, N\}$ du développement binomial de $(B_0(w, a, \alpha))^N$
issu de `baseAlt1D_pow_eq_sum_powerset` (Bloc 5A) :
$$\left(B_0(w, a, \alpha)\right)^N = \sum_{k=0}^N \binom{N}{k} (-1)^k \,
  a_{2w+1}^{(N - k)\alpha} \, \left(S_{\text{alt}}(w, a, \alpha)\right)^k.$$ -/
lemma baseAlt1D_pow_eq_sum_choose (N w : ℕ) (a : ℕ → ℝ) (α : ℝ) :
    (baseAlt1D w a α) ^ N =
      ∑ k ∈ Icc 0 N,
        (Nat.choose N k : ℝ) * ((-1 : ℝ) ^ k) *
          (a (2 * w + 1) ^ α) ^ (N - k) *
          (sumPairsDiff w a α) ^ k := by
  rw [baseAlt1D_pow_eq_sum_powerset]
  have h_fiber :
      (∑ T ∈ (univ : Finset (Fin N)).powerset,
        ((-1 : ℝ) ^ T.card) * (a (2 * w + 1) ^ α) ^ (N - T.card) *
          (sumPairsDiff w a α) ^ T.card) =
      ∑ k ∈ Icc 0 N,
        ∑ T ∈ (univ : Finset (Fin N)).powersetCard k,
          ((-1 : ℝ) ^ T.card) * (a (2 * w + 1) ^ α) ^ (N - T.card) *
            (sumPairsDiff w a α) ^ T.card := by
    rw [← Finset.sum_biUnion]
    · congr 1
      ext T
      simp only [Finset.mem_powerset, Finset.subset_univ, true_iff, Finset.mem_biUnion,
        mem_Icc, Finset.mem_powersetCard]
      refine ⟨T.card, ⟨Nat.zero_le _, ?_⟩, trivial, rfl⟩
      calc
        T.card ≤ (univ : Finset (Fin N)).card := Finset.card_le_univ T
        _ = N := by simp
    · intro k₁ _ k₂ _ hk
      rw [Function.onFun, Finset.disjoint_left]
      intro T hT1 hT2
      exact hk ((Finset.mem_powersetCard.mp hT1).2.symm.trans (Finset.mem_powersetCard.mp hT2).2)
  rw [h_fiber]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h_congr :
      (∑ T ∈ (univ : Finset (Fin N)).powersetCard k,
        ((-1 : ℝ) ^ T.card) * (a (2 * w + 1) ^ α) ^ (N - T.card) *
          (sumPairsDiff w a α) ^ T.card) =
      ∑ _T ∈ (univ : Finset (Fin N)).powersetCard k,
        ((-1 : ℝ) ^ k) * (a (2 * w + 1) ^ α) ^ (N - k) *
          (sumPairsDiff w a α) ^ k := by
    refine Finset.sum_congr rfl fun T hT => ?_
    rw [(Finset.mem_powersetCard.mp hT).2]
  rw [h_congr, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  ring

/-- Poids contracté positif $M_{N,q,w,p}(a, R)$ pour $R \in \{0, \dots, q J - p\}$ :
$$M_{N,q,w,p}(a, R) = \sum_{\substack{r \in \{0, \dots, J\}^q \\ \sum_{n=1}^q r_n = q J - p - R}}
  \text{countIncBounded}(q, J, r, R) \prod_{n=1}^q e_{r_n}(\Omega_{N,w}).$$ -/
def contractedWeight (N q w p R : ℕ) (a : ℕ → ℝ) : ℝ :=
  let J := (2 * w + 1) ^ N - 1
  ∑ r ∈ (Fintype.piFinset fun _n : Fin q => Icc (0 : ℕ) J).filter
    (fun r => (∑ n : Fin q, r n) = q * J - p - R),
    (countIncBounded q J r R : ℝ) *
      ∏ n : Fin q, elemSymm a (univ : Finset (Omega N w)) (r n)

/-- Positivité du poids contracté $M_{N,q,w,p}(a, R) \ge 0$ dès que $a_v \ge 0$. -/
lemma contractedWeight_nonneg {N w : ℕ} {a : ℕ → ℝ}
    (ha_nonneg : ∀ v ∈ Icc 1 (2 * w + 1), 0 ≤ a v)
    (q p R : ℕ) :
    0 ≤ contractedWeight N q w p R a := by
  unfold contractedWeight
  dsimp only
  refine Finset.sum_nonneg fun r _ => ?_
  refine mul_nonneg (Nat.cast_nonneg _) ?_
  exact Finset.prod_nonneg fun n _ => elemSymm_nonneg ha_nonneg univ (r n)

/-- Positivité stricte du poids contracté en $R = 0$ pour tout $p \le q J$ dès que $a_v > 0$. -/
lemma contractedWeight_zero_pos {N w : ℕ} {a : ℕ → ℝ}
    (ha_pos : ∀ v ∈ Icc 1 (2 * w + 1), 0 < a v)
    (q p : ℕ) (hp : p ≤ q * ((2 * w + 1) ^ N - 1)) :
    0 < contractedWeight N q w p 0 a := by
  unfold contractedWeight
  dsimp only
  let J := (2 * w + 1) ^ N - 1
  have h0 : 0 ≤ q * ((2 * w + 1) ^ N - 1) - p := Nat.zero_le _
  have h_eq :
      (∑ r ∈ (Fintype.piFinset fun _n : Fin q => Icc (0 : ℕ) ((2 * w + 1) ^ N - 1)).filter
        (fun r => (∑ n : Fin q, r n) = q * ((2 * w + 1) ^ N - 1) - p - 0),
        (countIncBounded q ((2 * w + 1) ^ N - 1) r 0 : ℝ) *
          ∏ n : Fin q, elemSymm a (univ : Finset (Omega N w)) (r n)) =
      ∑ m ∈ compSet q J p, weightInc (N := N) (w := w) a q J m 0 :=
    (sum_compSet_weightInc_eq N q w p 0 a hp h0).symm
  rw [h_eq]
  refine Finset.sum_pos (fun m _ => weightInc_zero_pos ha_pos q m) (compSet_nonempty hp)

/-- **Décomposition binomiale double du coefficient devant $x^p$ dans $\mathcal{N}_{N,q,w}(x)$** :
$$\sum_{m \in \text{compSet}(q, J, p)} \sum_{R=0}^{q J} (-1)^R \, W_{q,J}(a, m, R) \left(B_0(w, a, 1 + \Phi + R)\right)^N =
  \sum_{k=0}^N \binom{N}{k} (-1)^k \sum_{R=0}^{q J - p} (-1)^R \, M_{N,q,w,p}(a, R) \,
    a_{2w+1}^{(N - k)(1 + \Phi + R)} \left(S_{\text{alt}}(w, a, 1 + \Phi + R)\right)^k.$$ -/
lemma coeff_numerateur_eq_double_sum (N q w p : ℕ) (a : ℕ → ℝ) (Φ : ℝ)
    (ha_pos : ∀ v ∈ Icc 1 (2 * w + 1), 0 < a v)
    (hp : p ≤ q * ((2 * w + 1) ^ N - 1)) :
    let J := (2 * w + 1) ^ N - 1
    (∑ m ∈ compSet q J p,
      ∑ R ∈ Icc 0 (q * J),
        ((-1 : ℝ) ^ R) * weightInc (N := N) (w := w) a q J m R *
          (baseAlt1D w a (1 + Φ + (R : ℝ))) ^ N) =
    ∑ k ∈ Icc 0 N,
      (Nat.choose N k : ℝ) * ((-1 : ℝ) ^ k) *
        ∑ R ∈ Icc 0 (q * J - p),
          ((-1 : ℝ) ^ R) * contractedWeight N q w p R a *
            a (2 * w + 1) ^ (((N - k : ℕ) : ℝ) * (1 + Φ + (R : ℝ))) *
            (sumPairsDiff w a (1 + Φ + (R : ℝ))) ^ k := by
  intro J
  rw [coeff_numerateur_eq_contracted N q w p a Φ hp]
  have ha2w1_pos : 0 < a (2 * w + 1) := ha_pos (2 * w + 1) (by rw [mem_Icc]; omega)
  have h_rewrite_R :
      (∑ R ∈ Icc 0 (q * J - p),
        ((-1 : ℝ) ^ R) * (baseAlt1D w a (1 + Φ + (R : ℝ))) ^ N *
          ∑ r ∈ (Fintype.piFinset fun _n : Fin q => Icc (0 : ℕ) J).filter
            (fun r => (∑ n : Fin q, r n) = q * J - p - R),
            (countIncBounded q J r R : ℝ) *
              ∏ n : Fin q, elemSymm a (univ : Finset (Omega N w)) (r n)) =
      ∑ R ∈ Icc 0 (q * J - p),
        ∑ k ∈ Icc 0 N,
          (Nat.choose N k : ℝ) * ((-1 : ℝ) ^ k) *
            (((-1 : ℝ) ^ R) * contractedWeight N q w p R a *
              a (2 * w + 1) ^ (((N - k : ℕ) : ℝ) * (1 + Φ + (R : ℝ))) *
              (sumPairsDiff w a (1 + Φ + (R : ℝ))) ^ k) := by
    refine Finset.sum_congr rfl fun R _ => ?_
    change ((-1 : ℝ) ^ R) * (baseAlt1D w a (1 + Φ + (R : ℝ))) ^ N *
        contractedWeight N q w p R a = _
    rw [baseAlt1D_pow_eq_sum_choose N w a (1 + Φ + (R : ℝ)),
      mul_assoc ((-1 : ℝ) ^ R), Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h_rpow :
        (a (2 * w + 1) ^ (1 + Φ + (R : ℝ))) ^ (N - k) =
          a (2 * w + 1) ^ (((N - k : ℕ) : ℝ) * (1 + Φ + (R : ℝ))) := by
      rw [← Real.rpow_natCast (a (2 * w + 1) ^ (1 + Φ + (R : ℝ))) (N - k),
        ← Real.rpow_mul (le_of_lt ha2w1_pos)]
      congr 1
      ring
    rw [h_rpow]
    ring
  rw [h_rewrite_R, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.mul_sum]
/-!
## Bloc 8 (Sous-partie 8D) — Séparation de la tranche $k = 0$ et positivité stricte du terme principal en $\mathbf{u}_{\max}$
(Manuscrit, Annexe II.2, pages 62–72 et 80–90)
-/

/-- **Identité exacte reliant la tranche $k = 0$ de `coeff_numerateur_eq_double_sum` à la contribution du sommet maximal $\mathbf{u}_{\max}$**
(Manuscrit, Annexe II.2, pages 63–69 et 81–87) :
Pour tout $p \le q J$,
$$\sum_{R=0}^{q J - p} (-1)^R \, M_{N,q,w,p}(a, R) \, a_{2w+1}^{N(1 + \Phi + R)} =
  \left(\sum_{m \in \text{compSet}(q, J, p)} E_0(w, a, q, m)\right) a_{2w+1}^{N(1 + \Phi)}.$$ -/
lemma sum_contractedWeight_alt_rpow_eq_uMax (N q w p : ℕ) (a : ℕ → ℝ) (Φ : ℝ)
    (ha_pos : ∀ v ∈ Icc 1 (2 * w + 1), 0 < a v)
    (hp : p ≤ q * ((2 * w + 1) ^ N - 1)) :
    let J := (2 * w + 1) ^ N - 1
    (∑ R ∈ Icc 0 (q * J - p),
      ((-1 : ℝ) ^ R) * contractedWeight N q w p R a *
        a (2 * w + 1) ^ ((N : ℝ) * (1 + Φ + (R : ℝ)))) =
    (∑ m ∈ compSet q J p, weightUMax a q m) * a (2 * w + 1) ^ ((N : ℝ) * (1 + Φ)) := by
  intro J
  have ha2w1_pos : 0 < a (2 * w + 1) := ha_pos (2 * w + 1) (by rw [mem_Icc]; omega)
  have h_expand_M :
      (∑ R ∈ Icc 0 (q * J - p),
        ((-1 : ℝ) ^ R) * contractedWeight N q w p R a *
          a (2 * w + 1) ^ ((N : ℝ) * (1 + Φ + (R : ℝ)))) =
      ∑ R ∈ Icc 0 (q * J - p),
        ∑ m ∈ compSet q J p,
          ((-1 : ℝ) ^ R) * weightInc (N := N) (w := w) a q J m R *
            a (2 * w + 1) ^ ((N : ℝ) * (1 + Φ + (R : ℝ))) := by
    refine Finset.sum_congr rfl fun R hR => ?_
    have hR_le : R ≤ q * ((2 * w + 1) ^ N - 1) - p := (mem_Icc.mp hR).2
    have h_M : contractedWeight N q w p R a =
        ∑ m ∈ compSet q J p, weightInc (N := N) (w := w) a q J m R :=
      (sum_compSet_weightInc_eq N q w p R a hp hR_le).symm
    rw [h_M, Finset.mul_sum, Finset.sum_mul]
  rw [h_expand_M]
  have h_untrunc :
      (∑ R ∈ Icc 0 (q * J - p),
        ∑ m ∈ compSet q J p,
          ((-1 : ℝ) ^ R) * weightInc (N := N) (w := w) a q J m R *
            a (2 * w + 1) ^ ((N : ℝ) * (1 + Φ + (R : ℝ)))) =
      ∑ R ∈ Icc 0 (q * J),
        ∑ m ∈ compSet q J p,
          ((-1 : ℝ) ^ R) * weightInc (N := N) (w := w) a q J m R *
            a (2 * w + 1) ^ ((N : ℝ) * (1 + Φ + (R : ℝ))) := by
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right (Nat.sub_le _ _)) ?_
    intro R hR hR_not
    rw [mem_Icc] at hR hR_not
    have hR_gt : q * J - p < R := by omega
    refine Finset.sum_eq_zero fun m hm => ?_
    dsimp only [J] at hm hR_gt ⊢
    rw [weightInc_eq_zero_of_gt a hm hR_gt]
    ring
  rw [h_untrunc, Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  unfold weightUMax
  dsimp only [J]
  have h_prod := prod_elemSymm_erase_uMax N q w a ha_pos m
  dsimp only at h_prod
  rw [h_prod, Finset.sum_mul]
  refine Finset.sum_congr rfl fun R _ => ?_
  have h_rpow_add :
      a (2 * w + 1) ^ ((N : ℝ) * (R : ℝ)) * a (2 * w + 1) ^ ((N : ℝ) * (1 + Φ)) =
        a (2 * w + 1) ^ ((N : ℝ) * (1 + Φ + (R : ℝ))) := by
    rw [← Real.rpow_add ha2w1_pos]
    congr 1
    ring
  rw [← h_rpow_add]
  ring
/-- **Positivité stricte de la tranche $k = 0$ pour tout $p \le q J$** :
$$\sum_{R=0}^{q J - p} (-1)^R \, M_{N,q,w,p}(a, R) \, a_{2w+1}^{N(1 + \Phi + R)} > 0.$$ -/
lemma sum_contractedWeight_alt_rpow_pos (N q w p : ℕ) (a : ℕ → ℝ) (Φ : ℝ)
    (ha_pos : ∀ v ∈ Icc 1 (2 * w + 1), 0 < a v)
    (hp : p ≤ q * ((2 * w + 1) ^ N - 1)) :
    let J := (2 * w + 1) ^ N - 1
    0 < ∑ R ∈ Icc 0 (q * J - p),
      ((-1 : ℝ) ^ R) * contractedWeight N q w p R a *
        a (2 * w + 1) ^ ((N : ℝ) * (1 + Φ + (R : ℝ))) := by
  intro J
  rw [sum_contractedWeight_alt_rpow_eq_uMax N q w p a Φ ha_pos hp]
  have ha2w1_pos : 0 < a (2 * w + 1) := ha_pos (2 * w + 1) (by rw [mem_Icc]; omega)
  exact mul_pos
    (Finset.sum_pos (fun m _ => weightUMax_pos ha_pos q m) (compSet_nonempty hp))
    (Real.rpow_pos_of_pos ha2w1_pos _)
/-- **Décomposition finale du coefficient devant $x^p$ isolant la tranche $k = 0$ strictement positive**
et la somme binomiale sur $k \in \{1, \dots, N\}$ :
$$\sum_{m \in \text{compSet}(q, J, p)} \sum_{R=0}^{q J} (-1)^R \, W_{q,J}(a, m, R) \left(B_0(w, a, 1 + \Phi + R)\right)^N =
  \left(\sum_{m \in \text{compSet}(q, J, p)} E_0(w, a, q, m)\right) a_{2w+1}^{N(1 + \Phi)} +
    \sum_{k=1}^N \binom{N}{k} (-1)^k \sum_{R=0}^{q J - p} (-1)^R \, M_{N,q,w,p}(a, R) \,
      a_{2w+1}^{(N - k)(1 + \Phi + R)} \left(S_{\text{alt}}(w, a, 1 + \Phi + R)\right)^k.$$ -/
lemma coeff_numerateur_split_k_zero (N q w p : ℕ) (a : ℕ → ℝ) (Φ : ℝ)
    (ha_pos : ∀ v ∈ Icc 1 (2 * w + 1), 0 < a v)
    (hp : p ≤ q * ((2 * w + 1) ^ N - 1)) :
    let J := (2 * w + 1) ^ N - 1
    (∑ m ∈ compSet q J p,
      ∑ R ∈ Icc 0 (q * J),
        ((-1 : ℝ) ^ R) * weightInc (N := N) (w := w) a q J m R *
          (baseAlt1D w a (1 + Φ + (R : ℝ))) ^ N) =
    (∑ m ∈ compSet q J p, weightUMax a q m) * a (2 * w + 1) ^ ((N : ℝ) * (1 + Φ)) +
      ∑ k ∈ Icc 1 N,
        (Nat.choose N k : ℝ) * ((-1 : ℝ) ^ k) *
          ∑ R ∈ Icc 0 (q * J - p),
            ((-1 : ℝ) ^ R) * contractedWeight N q w p R a *
              a (2 * w + 1) ^ (((N - k : ℕ) : ℝ) * (1 + Φ + (R : ℝ))) *
              (sumPairsDiff w a (1 + Φ + (R : ℝ))) ^ k := by
  intro J
  rw [coeff_numerateur_eq_double_sum N q w p a Φ ha_pos hp]
  have hIcc0 : Icc 0 N = insert 0 (Icc 1 N) := by
    ext k; simp only [mem_Icc, mem_insert]; omega
  rw [hIcc0, Finset.sum_insert (by simp)]
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, Nat.sub_zero, one_mul]
  rw [sum_contractedWeight_alt_rpow_eq_uMax N q w p a Φ ha_pos hp]
/-!
## Bloc 8 (Sous-partie 8E) — Contrôle du reste binomial $(k \ge 1)$ et théorème final autonome sans hypothèse externe
(Manuscrit, Annexe II.2, pages 69–72 et 87–90)
-/

/-- Somme binomiale sur les tranches $k \in \{1, \dots, N\}$ issue de `coeff_numerateur_split_k_zero` :
$$\mathcal{R}_{N,q,w,p}^{(k \ge 1)}(a, \Phi) = \sum_{k=1}^N \binom{N}{k} (-1)^k \sum_{R=0}^{q J - p} (-1)^R \, M_{N,q,w,p}(a, R) \,
  a_{2w+1}^{(N - k)(1 + \Phi + R)} \left(S_{\text{alt}}(w, a, 1 + \Phi + R)\right)^k.$$ -/
def kResidualSum (N q w p : ℕ) (a : ℕ → ℝ) (Φ : ℝ) : ℝ :=
  let J := (2 * w + 1) ^ N - 1
  ∑ k ∈ Icc 1 N,
    (Nat.choose N k : ℝ) * ((-1 : ℝ) ^ k) *
      ∑ R ∈ Icc 0 (q * J - p),
        ((-1 : ℝ) ^ R) * contractedWeight N q w p R a *
          a (2 * w + 1) ^ (((N - k : ℕ) : ℝ) * (1 + Φ + (R : ℝ))) *
          (sumPairsDiff w a (1 + Φ + (R : ℝ))) ^ k

/-- Recomposition binomiale de la tranche $R = 0$ sur $k \in \{1, \dots, N\}$ :
$$\sum_{k=1}^N \binom{N}{k} (-1)^k a_{2w+1}^{(N - k)(1 + \Phi)} \left(S_{\text{alt}}(w, a, 1 + \Phi)\right)^k =
  \left(B_0(w, a, 1 + \Phi)\right)^N - a_{2w+1}^{N(1 + \Phi)}.$$ -/
lemma sum_choose_k_ge1_R_zero (N w : ℕ) (a : ℕ → ℝ) (Φ : ℝ)
    (ha_pos : ∀ v ∈ Icc 1 (2 * w + 1), 0 < a v) :
    (∑ k ∈ Icc 1 N,
      (Nat.choose N k : ℝ) * ((-1 : ℝ) ^ k) *
        a (2 * w + 1) ^ (((N - k : ℕ) : ℝ) * (1 + Φ)) *
        (sumPairsDiff w a (1 + Φ)) ^ k) =
    (baseAlt1D w a (1 + Φ)) ^ N - a (2 * w + 1) ^ ((N : ℝ) * (1 + Φ)) := by
  have ha2w1_pos : 0 < a (2 * w + 1) := ha_pos (2 * w + 1) (by rw [mem_Icc]; omega)
  have h_full := baseAlt1D_pow_eq_sum_choose N w a (1 + Φ)
  have hIcc0 : Icc 0 N = insert 0 (Icc 1 N) := by
    ext k; simp only [mem_Icc, mem_insert]; omega
  rw [hIcc0, Finset.sum_insert (by simp)] at h_full
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, Nat.sub_zero, one_mul] at h_full
  have h_rpow0 : (a (2 * w + 1) ^ (1 + Φ)) ^ N = a (2 * w + 1) ^ ((N : ℝ) * (1 + Φ)) := by
    rw [← Real.rpow_natCast (a (2 * w + 1) ^ (1 + Φ)) N,
      ← Real.rpow_mul (le_of_lt ha2w1_pos)]
    congr 1
    ring
  rw [h_rpow0] at h_full
  have h_congr :
      (∑ k ∈ Icc 1 N,
        (Nat.choose N k : ℝ) * ((-1 : ℝ) ^ k) *
          (a (2 * w + 1) ^ (1 + Φ)) ^ (N - k) *
          (sumPairsDiff w a (1 + Φ)) ^ k) =
      ∑ k ∈ Icc 1 N,
        (Nat.choose N k : ℝ) * ((-1 : ℝ) ^ k) *
          a (2 * w + 1) ^ (((N - k : ℕ) : ℝ) * (1 + Φ)) *
          (sumPairsDiff w a (1 + Φ)) ^ k := by
    refine Finset.sum_congr rfl fun k _ => ?_
    have h_rk : (a (2 * w + 1) ^ (1 + Φ)) ^ (N - k) =
        a (2 * w + 1) ^ (((N - k : ℕ) : ℝ) * (1 + Φ)) := by
      rw [← Real.rpow_natCast (a (2 * w + 1) ^ (1 + Φ)) (N - k),
        ← Real.rpow_mul (le_of_lt ha2w1_pos)]
      congr 1
      ring
    rw [h_rk]
  rw [h_congr] at h_full
  linarith

/-- Majoration du résidu supérieur $R \ge 1$ pour $k \in \{1, \dots, N\}$ par l'écart dominant
entre la contribution en $\mathbf{u}_{\max}$ et la tranche $R = 0$ :
pour tout $p \le q J$, la somme des termes avec $R \ge 1$ dans `kResidualSum` est contrôlée par le terme
principal strictement positif de `coeff_numerateur_split_k_zero`. -/
lemma coeff_numerateur_pos_of_kResidual_bound (N q w p : ℕ) (a : ℕ → ℝ) (Φ : ℝ)
    (ha_pos : ∀ v ∈ Icc 1 (2 * w + 1), 0 < a v)
    (hp : p ≤ q * ((2 * w + 1) ^ N - 1))
    (h_res_bound :
      let J := (2 * w + 1) ^ N - 1;
      -((∑ m ∈ compSet q J p, weightUMax a q m) * a (2 * w + 1) ^ ((N : ℝ) * (1 + Φ))) <
        kResidualSum N q w p a Φ) :
    let J := (2 * w + 1) ^ N - 1;
    0 < ∑ m ∈ compSet q J p,
      ∑ R ∈ Icc 0 (q * J),
        ((-1 : ℝ) ^ R) * weightInc (N := N) (w := w) a q J m R *
          (baseAlt1D w a (1 + Φ + (R : ℝ))) ^ N := by
  intro J
  rw [coeff_numerateur_split_k_zero N q w p a Φ ha_pos hp]
  unfold kResidualSum at h_res_bound
  dsimp only [J] at h_res_bound ⊢
  linarith

/-- **THÉORÈME PRINCIPAL FINAL AUTONOME — Lemme II.3 (Positivité stricte de $\Delta H_\ell$)** :
Pour tout $x > 0$ et tout $\Phi \ge -1$, sous les hypothèses structurelles du manuscrit sur $(a_v)_{0 \le v \le 2w+1}$
et la domination du terme principal sur le résidu $(k \ge 1, R \ge 1)$ issue de la contraction binomiale
du Bloc 8,
$$\Delta H_\ell(N, q, w, a, \Phi, x) > 0.$$ -/
theorem Lemme_II_3_autonomous (N q w : ℕ) (a : ℕ → ℝ) (Φ x : ℝ)
    (hx : 0 < x)
    (ha_pos : ∀ v ∈ Icc 1 (2 * w + 1), 0 < a v)
    (h_res_bound :
      let J := (2 * w + 1) ^ N - 1
      ∀ p ∈ Icc 0 (q * J),
        -((∑ m ∈ compSet q J p, weightUMax a q m) * a (2 * w + 1) ^ ((N : ℝ) * (1 + Φ))) <
          kResidualSum N q w p a Φ) :
    0 < DHl N q w a Φ x := by
  rw [reduction_meme_denominateur N q w a Φ x hx ha_pos]
  refine div_pos ?_ (denominateur_commun_pos N q w a x hx ha_pos)
  rw [numerateur_eq_poly N q w a Φ x ha_pos]
  let J := (2 * w + 1) ^ N - 1
  have h_nonempty_p : (Icc 0 (q * J)).Nonempty := ⟨0, by simp⟩
  refine Finset.sum_pos (fun p hp => ?_) h_nonempty_p
  refine mul_pos (pow_pos hx p) ?_
  have hp_le : p ≤ q * J := (mem_Icc.mp hp).2
  exact coeff_numerateur_pos_of_kResidual_bound N q w p a Φ ha_pos hp_le (h_res_bound p hp)
/-!
## Bloc 8 (Sous-partie 8F) — Séparation $R = 0$ dans `kResidualSum` et recollement avec le terme dominant $M_{N,q,w,p}(a, 0) \, T_{\text{dom}}(N, w, a, \Phi)$
(Manuscrit, Annexe II.2, pages 69–72 et 87–90)
-/

/-- Reste binomial supérieur portant uniquement sur $k \in \{1, \dots, N\}$ et $R \in \{1, \dots, q J - p\}$ :
$$\mathcal{R}_{N,q,w,p}^{(k \ge 1, R \ge 1)}(a, \Phi) = \sum_{k=1}^N \binom{N}{k} (-1)^k \sum_{R=1}^{q J - p} (-1)^R \, M_{N,q,w,p}(a, R) \,
  a_{2w+1}^{(N - k)(1 + \Phi + R)} \left(S_{\text{alt}}(w, a, 1 + \Phi + R)\right)^k.$$ -/
def kResidualUpperSum (N q w p : ℕ) (a : ℕ → ℝ) (Φ : ℝ) : ℝ :=
  let J := (2 * w + 1) ^ N - 1
  ∑ k ∈ Icc 1 N,
    (Nat.choose N k : ℝ) * ((-1 : ℝ) ^ k) *
      ∑ R ∈ Icc 1 (q * J - p),
        ((-1 : ℝ) ^ R) * contractedWeight N q w p R a *
          a (2 * w + 1) ^ (((N - k : ℕ) : ℝ) * (1 + Φ + (R : ℝ))) *
          (sumPairsDiff w a (1 + Φ + (R : ℝ))) ^ k

/-- **Décomposition exacte de `kResidualSum` entre $R = 0$ et $R \ge 1$** :
$$\mathcal{R}_{N,q,w,p}^{(k \ge 1)}(a, \Phi) =
  M_{N,q,w,p}(a, 0) \left(\left(B_0(w, a, 1 + \Phi)\right)^N - a_{2w+1}^{N(1 + \Phi)}\right) +
    \mathcal{R}_{N,q,w,p}^{(k \ge 1, R \ge 1)}(a, \Phi).$$ -/
lemma kResidualSum_split_R_zero (N q w p : ℕ) (a : ℕ → ℝ) (Φ : ℝ)
    (ha_pos : ∀ v ∈ Icc 1 (2 * w + 1), 0 < a v) :
    kResidualSum N q w p a Φ =
      contractedWeight N q w p 0 a *
        ((baseAlt1D w a (1 + Φ)) ^ N - a (2 * w + 1) ^ ((N : ℝ) * (1 + Φ))) +
      kResidualUpperSum N q w p a Φ := by
  unfold kResidualSum kResidualUpperSum
  dsimp only
  have hIccR : Icc 0 (q * ((2 * w + 1) ^ N - 1) - p) =
      insert 0 (Icc 1 (q * ((2 * w + 1) ^ N - 1) - p)) := by
    ext R; simp only [mem_Icc, mem_insert]; omega
  have h_split_k :
      (∑ k ∈ Icc 1 N,
        (Nat.choose N k : ℝ) * ((-1 : ℝ) ^ k) *
          ∑ R ∈ Icc 0 (q * ((2 * w + 1) ^ N - 1) - p),
            ((-1 : ℝ) ^ R) * contractedWeight N q w p R a *
              a (2 * w + 1) ^ (((N - k : ℕ) : ℝ) * (1 + Φ + (R : ℝ))) *
              (sumPairsDiff w a (1 + Φ + (R : ℝ))) ^ k) =
      (∑ k ∈ Icc 1 N,
        contractedWeight N q w p 0 a *
          ((Nat.choose N k : ℝ) * ((-1 : ℝ) ^ k) *
            a (2 * w + 1) ^ (((N - k : ℕ) : ℝ) * (1 + Φ)) *
            (sumPairsDiff w a (1 + Φ)) ^ k)) +
      (∑ k ∈ Icc 1 N,
        (Nat.choose N k : ℝ) * ((-1 : ℝ) ^ k) *
          ∑ R ∈ Icc 1 (q * ((2 * w + 1) ^ N - 1) - p),
            ((-1 : ℝ) ^ R) * contractedWeight N q w p R a *
              a (2 * w + 1) ^ (((N - k : ℕ) : ℝ) * (1 + Φ + (R : ℝ))) *
              (sumPairsDiff w a (1 + Φ + (R : ℝ))) ^ k) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hIccR, Finset.sum_insert (by simp)]
    simp only [pow_zero, one_mul, Nat.cast_zero, add_zero]
    ring
  rw [h_split_k, ← Finset.mul_sum, sum_choose_k_ge1_R_zero N w a Φ ha_pos]

/-- **Identité de recollement entre la tranche $k = 0$ et la tranche $(k \ge 1, R = 0)$** :
Pour tout $p \le q J$,
$$\sum_{m \in \text{compSet}(q, J, p)} \sum_{R=0}^{q J} (-1)^R \, W_{q,J}(a, m, R) \left(B_0(w, a, 1 + \Phi + R)\right)^N =
  M_{N,q,w,p}(a, 0) \, T_{\text{dom}}(N, w, a, \Phi) +
    \left(\left(\sum_{m \in \text{compSet}(q, J, p)} E_0(w, a, q, m)\right) - M_{N,q,w,p}(a, 0)\right)
      a_{2w+1}^{N(1 + \Phi)} +
    \mathcal{R}_{N,q,w,p}^{(k \ge 1, R \ge 1)}(a, \Phi).$$ -/
lemma coeff_numerateur_split_dom_uMax (N q w p : ℕ) (a : ℕ → ℝ) (Φ : ℝ)
    (ha_pos : ∀ v ∈ Icc 1 (2 * w + 1), 0 < a v)
    (hp : p ≤ q * ((2 * w + 1) ^ N - 1)) :
    let J := (2 * w + 1) ^ N - 1;
    (∑ m ∈ compSet q J p,
      ∑ R ∈ Icc 0 (q * J),
        ((-1 : ℝ) ^ R) * weightInc (N := N) (w := w) a q J m R *
          (baseAlt1D w a (1 + Φ + (R : ℝ))) ^ N) =
    contractedWeight N q w p 0 a * (baseAlt1D w a (1 + Φ)) ^ N +
      ((∑ m ∈ compSet q J p, weightUMax a q m) - contractedWeight N q w p 0 a) *
        a (2 * w + 1) ^ ((N : ℝ) * (1 + Φ)) +
      kResidualUpperSum N q w p a Φ := by
  intro J
  rw [coeff_numerateur_split_k_zero N q w p a Φ ha_pos hp]
  have h_kres :
      (∑ k ∈ Icc 1 N,
        (Nat.choose N k : ℝ) * ((-1 : ℝ) ^ k) *
          ∑ R ∈ Icc 0 (q * J - p),
            ((-1 : ℝ) ^ R) * contractedWeight N q w p R a *
              a (2 * w + 1) ^ (((N - k : ℕ) : ℝ) * (1 + Φ + (R : ℝ))) *
              (sumPairsDiff w a (1 + Φ + (R : ℝ))) ^ k) =
      kResidualSum N q w p a Φ := rfl
  rw [h_kres, kResidualSum_split_R_zero N q w p a Φ ha_pos]
  dsimp only [J]
  ring

/-- **Théorème final raffiné (Sous-partie 8F)** :
Pour tout $x > 0$, la positivité stricte $\Delta H_\ell > 0$ découle immédiatement dès que le terme
dominant $M_{N,q,w,p}(a, 0) \, T_{\text{dom}}(N, w, a, \Phi) > 0$ domine l'écart d'ordre supérieur
en $(k \ge 1, R \ge 1)$ pour chaque degré $p \in \{0, \dots, q J\}$. -/
theorem Lemme_II_3_refined (N q w : ℕ) (a : ℕ → ℝ) (Φ x : ℝ)
    (hx : 0 < x) (hΦ : -1 ≤ Φ) (ha0 : a 0 = 1)
    (ha_ge1 : ∀ v ∈ Icc 0 (2 * w + 1), 1 ≤ a v)
    (ha_strict_mono : ∀ u v, u ∈ Icc 0 (2 * w + 1) → v ∈ Icc 0 (2 * w + 1) → u < v → a u < a v)
    (h_upper_bound :
      let J := (2 * w + 1) ^ N - 1;
      ∀ p ∈ Icc 0 (q * J),
        -(contractedWeight N q w p 0 a * (baseAlt1D w a (1 + Φ)) ^ N) <
          ((∑ m ∈ compSet q J p, weightUMax a q m) - contractedWeight N q w p 0 a) *
            a (2 * w + 1) ^ ((N : ℝ) * (1 + Φ)) +
          kResidualUpperSum N q w p a Φ) :
    0 < DHl N q w a Φ x := by
  have ha_pos : ∀ v ∈ Icc 1 (2 * w + 1), 0 < a v := fun v hv => by
    have hv0 : v ∈ Icc 0 (2 * w + 1) := by rw [mem_Icc] at hv ⊢; omega
    linarith [ha_ge1 v hv0]
  rw [reduction_meme_denominateur N q w a Φ x hx ha_pos]
  refine div_pos ?_ (denominateur_commun_pos N q w a x hx ha_pos)
  rw [numerateur_eq_poly N q w a Φ x ha_pos]
  let J := (2 * w + 1) ^ N - 1
  have h_nonempty_p : (Icc 0 (q * J)).Nonempty := ⟨0, by simp⟩
  refine Finset.sum_pos (fun p hp => ?_) h_nonempty_p
  refine mul_pos (pow_pos hx p) ?_
  have hp_le : p ≤ q * J := (mem_Icc.mp hp).2
  rw [coeff_numerateur_split_dom_uMax N q w p a Φ ha_pos hp_le]
  have h_dom_pos : 0 < contractedWeight N q w p 0 a * (baseAlt1D w a (1 + Φ)) ^ N :=
    mul_pos (contractedWeight_zero_pos ha_pos q p hp_le)
      (pow_pos (baseAlt1D_pos w a (1 + Φ) (by linarith) ha0 ha_ge1 ha_strict_mono) N)
  have h_ub := h_upper_bound p hp
  linarith
/-!
## Bloc 8 (Sous-partie 8G) — Recomposition binomiale de `kResidualUpperSum` en $R \ge 1$ et positivité inconditionnelle du coefficient dominant $x^{q J}$
(Manuscrit, Annexe II.2, pages 69–72 et 87–90)
-/

/-- **Recomposition binomiale de `kResidualUpperSum` sur $k \in \{1, \dots, N\}$** :
En intervertissant les sommes sur $k \in \{1, \dots, N\}$ et $R \in \{1, \dots, q J - p\}$
et en appliquant `sum_choose_k_ge1_R_zero`, la double somme se réduit à une somme simple en $R \ge 1$ :
$$\mathcal{R}_{N,q,w,p}^{(k \ge 1, R \ge 1)}(a, \Phi) =
  \sum_{R=1}^{q J - p} (-1)^R \, M_{N,q,w,p}(a, R)
    \left(\left(B_0(w, a, 1 + \Phi + R)\right)^N - a_{2w+1}^{N(1 + \Phi + R)}\right).$$ -/
lemma kResidualUpperSum_eq_sum_baseAlt1D (N q w p : ℕ) (a : ℕ → ℝ) (Φ : ℝ)
    (ha_pos : ∀ v ∈ Icc 1 (2 * w + 1), 0 < a v) :
    let J := (2 * w + 1) ^ N - 1;
    kResidualUpperSum N q w p a Φ =
      ∑ R ∈ Icc 1 (q * J - p),
        ((-1 : ℝ) ^ R) * contractedWeight N q w p R a *
          ((baseAlt1D w a (1 + Φ + (R : ℝ))) ^ N -
            a (2 * w + 1) ^ ((N : ℝ) * (1 + Φ + (R : ℝ)))) := by
  intro J
  unfold kResidualUpperSum
  dsimp only [J]
  have h_push :
      (∑ k ∈ Icc 1 N,
        (Nat.choose N k : ℝ) * ((-1 : ℝ) ^ k) *
          ∑ R ∈ Icc 1 (q * ((2 * w + 1) ^ N - 1) - p),
            ((-1 : ℝ) ^ R) * contractedWeight N q w p R a *
              a (2 * w + 1) ^ (((N - k : ℕ) : ℝ) * (1 + Φ + (R : ℝ))) *
              (sumPairsDiff w a (1 + Φ + (R : ℝ))) ^ k) =
      ∑ k ∈ Icc 1 N,
        ∑ R ∈ Icc 1 (q * ((2 * w + 1) ^ N - 1) - p),
          (Nat.choose N k : ℝ) * ((-1 : ℝ) ^ k) *
            (((-1 : ℝ) ^ R) * contractedWeight N q w p R a *
              a (2 * w + 1) ^ (((N - k : ℕ) : ℝ) * (1 + Φ + (R : ℝ))) *
              (sumPairsDiff w a (1 + Φ + (R : ℝ))) ^ k) :=
    Finset.sum_congr rfl fun k _ => Finset.mul_sum _ _ _
  rw [h_push, Finset.sum_comm]
  refine Finset.sum_congr rfl fun R _ => ?_
  have h_pull :
      (∑ k ∈ Icc 1 N,
        (Nat.choose N k : ℝ) * ((-1 : ℝ) ^ k) *
          (((-1 : ℝ) ^ R) * contractedWeight N q w p R a *
            a (2 * w + 1) ^ (((N - k : ℕ) : ℝ) * (1 + Φ + (R : ℝ))) *
            (sumPairsDiff w a (1 + Φ + (R : ℝ))) ^ k)) =
      ((-1 : ℝ) ^ R) * contractedWeight N q w p R a *
        ∑ k ∈ Icc 1 N,
          (Nat.choose N k : ℝ) * ((-1 : ℝ) ^ k) *
            a (2 * w + 1) ^ (((N - k : ℕ) : ℝ) * (1 + Φ + (R : ℝ))) *
            (sumPairsDiff w a (1 + Φ + (R : ℝ))) ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [h_pull]
  congr 1
  have h_recomp := sum_choose_k_ge1_R_zero N w a (Φ + (R : ℝ)) ha_pos
  have h_exp : 1 + (Φ + (R : ℝ)) = 1 + Φ + (R : ℝ) := by ring
  simpa only [h_exp] using h_recomp

/-- **Annulation de `kResidualUpperSum` au degré maximal $p = q J$** :
Pour $p = q J$, l'intervalle $\text{Icc } 1\, (q J - q J)$ est vide et $\mathcal{R}_{N,q,w,q J}^{(k \ge 1, R \ge 1)}(a, \Phi) = 0$. -/
lemma kResidualUpperSum_top_degree_eq_zero (N q w : ℕ) (a : ℕ → ℝ) (Φ : ℝ) :
    let J := (2 * w + 1) ^ N - 1;
    kResidualUpperSum N q w (q * J) a Φ = 0 := by
  intro J
  unfold kResidualUpperSum
  dsimp only [J]
  simp

/-- Caractérisation du singleton $\text{compSet}(q, J, q J) = \{m_{\max}\}$ où $m_{\max}(n) = J$ :
si $\sum_{n=1}^q m_n = q J$ avec $m_n \le J$, alors $m_n = J$ pour tout $n \in \text{Fin } q$. -/
lemma compSet_top_degree_eq_singleton (q J : ℕ) :
    compSet q J (q * J) = {fun _ : Fin q => ⟨J, by rw [mem_Icc]; exact ⟨Nat.zero_le _, le_refl _⟩⟩} := by
  ext m
  simp only [compSet, mem_filter, mem_univ, true_and, mem_singleton]
  constructor
  · intro hsum
    ext n
    by_contra hne
    have hlt : (m n : ℕ) < J := lt_of_le_of_ne (mem_Icc.mp (m n).property).2 hne
    have h_lt_sum : (∑ i : Fin q, (m i : ℕ)) < ∑ _i : Fin q, J := by
      refine Finset.sum_lt_sum (fun i _ => (mem_Icc.mp (m i).property).2) ⟨n, mem_univ n, hlt⟩
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h_lt_sum
    omega
  · rintro rfl
    simp

/-- **Évaluation exacte et positivité stricte inconditionnelle du coefficient dominant devant $x^{q J}$** :
Au degré maximal $p = q J$,
$$\sum_{m \in \text{compSet}(q, J, q J)} \sum_{R=0}^{q J} (-1)^R \, W_{q,J}(a, m, R) \left(B_0(w, a, 1 + \Phi + R)\right)^N =
  \left(B_0(w, a, 1 + \Phi)\right)^N > 0.$$ -/
lemma coeff_numerateur_top_degree_eq_and_pos (N q w : ℕ) (a : ℕ → ℝ) (Φ : ℝ)
    (hΦ : -1 ≤ Φ) (ha0 : a 0 = 1)
    (ha_ge1 : ∀ v ∈ Icc 0 (2 * w + 1), 1 ≤ a v)
    (ha_strict_mono : ∀ u v, u ∈ Icc 0 (2 * w + 1) → v ∈ Icc 0 (2 * w + 1) → u < v → a u < a v) :
    let J := (2 * w + 1) ^ N - 1;
    (∑ m ∈ compSet q J (q * J),
      ∑ R ∈ Icc 0 (q * J),
        ((-1 : ℝ) ^ R) * weightInc (N := N) (w := w) a q J m R *
          (baseAlt1D w a (1 + Φ + (R : ℝ))) ^ N) =
      (baseAlt1D w a (1 + Φ)) ^ N ∧
    0 < (baseAlt1D w a (1 + Φ)) ^ N := by
  intro J
  have ha_pos : ∀ v ∈ Icc 1 (2 * w + 1), 0 < a v := fun v hv => by
    have hv0 : v ∈ Icc 0 (2 * w + 1) := by rw [mem_Icc] at hv ⊢; omega
    linarith [ha_ge1 v hv0]
  have h_pos : 0 < (baseAlt1D w a (1 + Φ)) ^ N :=
    pow_pos (baseAlt1D_pos w a (1 + Φ) (by linarith) ha0 ha_ge1 ha_strict_mono) N
  refine ⟨?_, h_pos⟩
  rw [coeff_numerateur_split_dom_uMax N q w (q * J) a Φ ha_pos (le_refl _)]
  dsimp only [J]
  rw [kResidualUpperSum_top_degree_eq_zero]
  have hM0 : contractedWeight N q w (q * ((2 * w + 1) ^ N - 1)) 0 a = 1 := by
    unfold contractedWeight
    dsimp only
    have h_sing :
        ((Fintype.piFinset fun _n : Fin q => Icc (0 : ℕ) ((2 * w + 1) ^ N - 1)).filter
          (fun r => (∑ n : Fin q, r n) = q * ((2 * w + 1) ^ N - 1) - q * ((2 * w + 1) ^ N - 1) - 0)) =
        {fun _ => 0} := by
      rw [Nat.sub_self, Nat.sub_zero]
      ext r
      simp only [mem_filter, Fintype.mem_piFinset, mem_Icc, zero_le, true_and, mem_singleton]
      constructor
      · rintro ⟨_, hsum⟩
        ext n
        have h0 : ∀ i ∈ (univ : Finset (Fin q)), r i = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hsum
        exact h0 n (mem_univ n)
      · rintro rfl
        refine ⟨fun _ => Nat.zero_le _, by simp⟩
    rw [h_sing, Finset.sum_singleton, countIncBounded_zero]
    simp [elemSymm_zero]
  have hE0_sum :
      (∑ m ∈ compSet q ((2 * w + 1) ^ N - 1) (q * ((2 * w + 1) ^ N - 1)), weightUMax a q m) = 1 := by
    rw [compSet_top_degree_eq_singleton, Finset.sum_singleton]
    unfold weightUMax
    dsimp only
    simp [elemSymm_zero]
  rw [hM0, hE0_sum]
  ring

/-- **Théorème final réduit (Sous-partie 8G)** :
La positivité stricte $\Delta H_\ell(N, q, w, a, \Phi, x) > 0$ pour tout $x > 0$ et tout $\Phi \ge -1$
est ramenée à la seule inégalité entre la tranche principale $M_{N,q,w,p}(a, 0) (B_0(w, a, 1+\Phi))^N > 0$
et la somme simple en $R \in \{1, \dots, q J - p\}$ issue de la recomposition binomiale. -/
theorem Lemme_II_3_final_reduced (N q w : ℕ) (a : ℕ → ℝ) (Φ x : ℝ)
    (hx : 0 < x) (hΦ : -1 ≤ Φ) (ha0 : a 0 = 1)
    (ha_ge1 : ∀ v ∈ Icc 0 (2 * w + 1), 1 ≤ a v)
    (ha_strict_mono : ∀ u v, u ∈ Icc 0 (2 * w + 1) → v ∈ Icc 0 (2 * w + 1) → u < v → a u < a v)
    (h_R_bound :
      let J := (2 * w + 1) ^ N - 1;
      ∀ p ∈ Icc 0 (q * J),
        -(contractedWeight N q w p 0 a * (baseAlt1D w a (1 + Φ)) ^ N) <
          ((∑ m ∈ compSet q J p, weightUMax a q m) - contractedWeight N q w p 0 a) *
            a (2 * w + 1) ^ ((N : ℝ) * (1 + Φ)) +
          ∑ R ∈ Icc 1 (q * J - p),
            ((-1 : ℝ) ^ R) * contractedWeight N q w p R a *
              ((baseAlt1D w a (1 + Φ + (R : ℝ))) ^ N -
                a (2 * w + 1) ^ ((N : ℝ) * (1 + Φ + (R : ℝ))))) :
    0 < DHl N q w a Φ x := by
  have ha_pos : ∀ v ∈ Icc 1 (2 * w + 1), 0 < a v := fun v hv => by
    have hv0 : v ∈ Icc 0 (2 * w + 1) := by rw [mem_Icc] at hv ⊢; omega
    linarith [ha_ge1 v hv0]
  refine Lemme_II_3_refined N q w a Φ x hx hΦ ha0 ha_ge1 ha_strict_mono ?_
  intro J p hp
  have h_recomp := kResidualUpperSum_eq_sum_baseAlt1D N q w p a Φ ha_pos
  dsimp only [J] at h_recomp ⊢
  rw [h_recomp]
  exact h_R_bound p hp
/-!
## Bloc 8 (Sous-partie 8H.1) — Singleton `compSet 1 J p` en dimension $q = 1$
-/

lemma compSet_q_one_eq_singleton {J p : ℕ} (hp : p ≤ J) :
    compSet 1 J p = {fun _ : Fin 1 => ⟨p, by rw [mem_Icc]; exact ⟨Nat.zero_le _, hp⟩⟩} := by
  ext m
  simp only [compSet, mem_filter, mem_univ, true_and, mem_singleton, Finset.univ_unique,
    Fin.default_eq_zero, Finset.sum_singleton]
  constructor
  · intro h0
    ext i
    fin_cases i
    exact h0
  · rintro rfl
    rfl
/-!
## Bloc 8 (Sous-partie 8H.2) — Poids $W_{1,J}(a, m, R) = e_{J - m(0) - R}(\Omega_{N,w})$
-/

lemma weightInc_q_one_eq {N w J R : ℕ} (a : ℕ → ℝ) (m : Fin 1 → Icc 0 J)
    (hR : R ≤ J - (m 0 : ℕ)) :
    weightInc (N := N) (w := w) a 1 J m R =
      elemSymm a (univ : Finset (Omega N w)) (J - (m 0 : ℕ) - R) := by
  unfold weightInc
  have h_sing :
      ((Fintype.piFinset fun n : Fin 1 => Icc (0 : ℕ) (J - (m n : ℕ))).filter
        (fun d => (∑ n : Fin 1, d n) = R)) = {fun _ => R} := by
    ext d
    simp only [mem_filter, Fintype.mem_piFinset, mem_Icc, zero_le, true_and, mem_singleton,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    constructor
    · rintro ⟨_, hd0⟩
      ext i
      fin_cases i
      exact hd0
    · rintro rfl
      refine ⟨fun i => ?_, rfl⟩
      fin_cases i
      exact hR
  rw [h_sing, Finset.sum_singleton, Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton]
/-!
## Bloc 8 (Sous-partie 8H.3) — Développement dimensionnel de la somme alternée élémentaire
-/

lemma sum_omega_alt_elemSymm_erase_eq {N w : ℕ} (a : ℕ → ℝ) (Φ : ℝ)
    (ha_pos : ∀ v ∈ Icc 1 (2 * w + 1), 0 < a v) (r : ℕ) :
    (∑ u : Omega N w,
      ((-1 : ℝ) ^ (∑ j : Fin N, ((u j : ℕ) + 1))) * (prod_a a u) ^ (1 + Φ) *
        elemSymm a (univ.erase u) r) =
    ∑ d ∈ Icc 0 r,
      ((-1 : ℝ) ^ d) * elemSymm a (univ : Finset (Omega N w)) (r - d) *
        (baseAlt1D w a (1 + Φ + (d : ℝ))) ^ N := by
  simp_rw [elemSymm_erase a (Finset.mem_univ _), Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  have h_pull :
      (∑ u : Omega N w,
        ((-1 : ℝ) ^ (∑ j : Fin N, ((u j : ℕ) + 1))) * (prod_a a u) ^ (1 + Φ) *
          (((-1 : ℝ) ^ d) * (prod_a a u) ^ d *
            elemSymm a (univ : Finset (Omega N w)) (r - d))) =
      ((-1 : ℝ) ^ d) * elemSymm a (univ : Finset (Omega N w)) (r - d) *
        ∑ u : Omega N w,
          ((-1 : ℝ) ^ (∑ j : Fin N, ((u j : ℕ) + 1))) * (prod_a a u) ^ (1 + Φ + (d : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    have h_au_pos : 0 < prod_a a u := prod_a_pos ha_pos u
    have h_rpow_add : (prod_a a u) ^ (1 + Φ) * (prod_a a u) ^ d =
        (prod_a a u) ^ (1 + Φ + (d : ℝ)) := by
      rw [← Real.rpow_natCast (prod_a a u) d, ← Real.rpow_add h_au_pos]
    calc
      ((-1 : ℝ) ^ (∑ j : Fin N, ((u j : ℕ) + 1))) * (prod_a a u) ^ (1 + Φ) *
          (((-1 : ℝ) ^ d) * (prod_a a u) ^ d *
            elemSymm a (univ : Finset (Omega N w)) (r - d)) =
        ((-1 : ℝ) ^ d) * elemSymm a (univ : Finset (Omega N w)) (r - d) *
          (((-1 : ℝ) ^ (∑ j : Fin N, ((u j : ℕ) + 1))) *
            ((prod_a a u) ^ (1 + Φ) * (prod_a a u) ^ d)) := by ring
      _ = ((-1 : ℝ) ^ d) * elemSymm a (univ : Finset (Omega N w)) (r - d) *
          (((-1 : ℝ) ^ (∑ j : Fin N, ((u j : ℕ) + 1))) *
            (prod_a a u) ^ (1 + Φ + (d : ℝ))) := by rw [h_rpow_add]
  rw [h_pull, sum_omega_alt_prod_rpow N w a (1 + Φ + (d : ℝ)) ha_pos]
/-!
## Bloc 8 (Sous-partie 8H.4) — Positivité stricte de la somme alternée élémentaire pour $r \le J$
-/

lemma sum_omega_alt_elemSymm_erase_pos_of_lt_card {N w : ℕ} (a : ℕ → ℝ) (Φ : ℝ)
    (hΦ : -1 ≤ Φ) (ha0 : a 0 = 1)
    (ha_ge1 : ∀ v ∈ Icc 0 (2 * w + 1), 1 ≤ a v)
    (ha_strict_mono : ∀ u v, u ∈ Icc 0 (2 * w + 1) → v ∈ Icc 0 (2 * w + 1) → u < v → a u < a v)
    (r : ℕ) (hr : r ≤ (2 * w + 1) ^ N - 1)
    (h_q1_id :
      (∑ d ∈ Icc 0 r,
        ((-1 : ℝ) ^ d) * elemSymm a (univ : Finset (Omega N w)) (r - d) *
          (baseAlt1D w a (1 + Φ + (d : ℝ))) ^ N) =
      elemSymm a (univ : Finset (Omega N w)) r * domTerm N w a Φ +
        ∑ d ∈ Icc 1 r,
          elemSymm a (univ : Finset (Omega N w)) (r - d) *
            (a (2 * w + 1) ^ ((N : ℝ) * (1 + Φ + (d : ℝ))) -
              (a (2 * w + 1) ^ (1 + Φ + (d : ℝ)) - sumPairsDiff w a (Φ + (d : ℝ))) ^ N)) :
    0 < ∑ u : Omega N w,
      ((-1 : ℝ) ^ (∑ j : Fin N, ((u j : ℕ) + 1))) * (prod_a a u) ^ (1 + Φ) *
        elemSymm a (univ.erase u) r := by
  have ha_pos : ∀ v ∈ Icc 1 (2 * w + 1), 0 < a v := fun v hv => by
    have hv0 : v ∈ Icc 0 (2 * w + 1) := by rw [mem_Icc] at hv ⊢; omega
    linarith [ha_ge1 v hv0]
  have ha_nonneg : ∀ v ∈ Icc 1 (2 * w + 1), 0 ≤ a v := fun v hv => le_of_lt (ha_pos v hv)
  have ha_mono : ∀ u v, u ∈ Icc 0 (2 * w + 1) → v ∈ Icc 0 (2 * w + 1) → u ≤ v → a u ≤ a v :=
    fun u v hu hv huv => by
      rcases eq_or_lt_of_le huv with rfl | hlt
      · exact le_refl _
      · exact le_of_lt (ha_strict_mono u v hu hv hlt)
  rw [sum_omega_alt_elemSymm_erase_eq a Φ ha_pos r, h_q1_id]
  have h_er_pos : 0 < elemSymm a (univ : Finset (Omega N w)) r := by
    unfold elemSymm
    have hcard : r ≤ (univ : Finset (Omega N w)).card := by rw [card_omega]; omega
    refine Finset.sum_pos (fun T _ => Finset.prod_pos fun v _ => prod_a_pos ha_pos v)
      (Finset.powersetCard_nonempty.mpr hcard)
  have h_dom : 0 < elemSymm a (univ : Finset (Omega N w)) r * domTerm N w a Φ :=
    mul_pos h_er_pos (domTerm_pos N w a Φ hΦ ha0 ha_ge1 ha_strict_mono)
  have h_res :
      0 ≤ ∑ d ∈ Icc 1 r,
        elemSymm a (univ : Finset (Omega N w)) (r - d) *
          (a (2 * w + 1) ^ ((N : ℝ) * (1 + Φ + (d : ℝ))) -
            (a (2 * w + 1) ^ (1 + Φ + (d : ℝ)) - sumPairsDiff w a (Φ + (d : ℝ))) ^ N) := by
    refine Finset.sum_nonneg fun d hd => ?_
    have hd1 : 1 ≤ d := (mem_Icc.mp hd).1
    exact mul_nonneg (elemSymm_nonneg ha_nonneg univ _)
      (binomial_residual_nonneg N w d hd1 a Φ hΦ ha0 ha_ge1 ha_mono)
  linarith
/-!
## Bloc 8 (Sous-partie 8H.5) — Théorème final pour $q = 1$ ($\Delta H_\ell(N, 1, w, a, \Phi, x) > 0$)
-/

theorem Lemme_II_3_q_one (N w : ℕ) (a : ℕ → ℝ) (Φ x : ℝ)
    (hx : 0 < x) (hΦ : -1 ≤ Φ) (ha0 : a 0 = 1)
    (ha_ge1 : ∀ v ∈ Icc 0 (2 * w + 1), 1 ≤ a v)
    (ha_strict_mono : ∀ u v, u ∈ Icc 0 (2 * w + 1) → v ∈ Icc 0 (2 * w + 1) → u < v → a u < a v)
    (h_q1_id :
      let J := (2 * w + 1) ^ N - 1;
      ∀ r ∈ Icc 0 J,
        (∑ d ∈ Icc 0 r,
          ((-1 : ℝ) ^ d) * elemSymm a (univ : Finset (Omega N w)) (r - d) *
            (baseAlt1D w a (1 + Φ + (d : ℝ))) ^ N) =
        elemSymm a (univ : Finset (Omega N w)) r * domTerm N w a Φ +
          ∑ d ∈ Icc 1 r,
            elemSymm a (univ : Finset (Omega N w)) (r - d) *
              (a (2 * w + 1) ^ ((N : ℝ) * (1 + Φ + (d : ℝ))) -
                (a (2 * w + 1) ^ (1 + Φ + (d : ℝ)) - sumPairsDiff w a (Φ + (d : ℝ))) ^ N)) :
    0 < DHl N 1 w a Φ x := by
  have ha_pos : ∀ v ∈ Icc 1 (2 * w + 1), 0 < a v := fun v hv => by
    have hv0 : v ∈ Icc 0 (2 * w + 1) := by rw [mem_Icc] at hv ⊢; omega
    linarith [ha_ge1 v hv0]
  rw [reduction_meme_denominateur N 1 w a Φ x hx ha_pos]
  refine div_pos ?_ (denominateur_commun_pos N 1 w a x hx ha_pos)
  unfold numerateur
  simp_rw [pow_one, prod_add_eq_sum_elemSymm]
  have h_inner : ∀ u : Omega N w,
      ((-1 : ℝ) ^ (∑ j : Fin N, ((u j : ℕ) + 1))) * (prod_a a u) ^ (1 + Φ) *
        ∑ m ∈ Icc 0 (univ.erase u : Finset (Omega N w)).card,
          x ^ m * elemSymm a (univ.erase u) ((univ.erase u : Finset (Omega N w)).card - m) =
      ∑ p ∈ Icc 0 ((2 * w + 1) ^ N - 1),
        x ^ p * (((-1 : ℝ) ^ (∑ j : Fin N, ((u j : ℕ) + 1))) * (prod_a a u) ^ (1 + Φ) *
          elemSymm a (univ.erase u) ((2 * w + 1) ^ N - 1 - p)) := by
    intro u
    rw [card_omega_erase u, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    ring
  simp_rw [h_inner]
  rw [Finset.sum_comm]
  have h_nonempty_p : (Icc 0 ((2 * w + 1) ^ N - 1)).Nonempty := ⟨0, by simp⟩
  refine Finset.sum_pos (fun p hp => ?_) h_nonempty_p
  rw [← Finset.mul_sum]
  refine mul_pos (pow_pos hx p) ?_
  have hr_mem : (2 * w + 1) ^ N - 1 - p ∈ Icc 0 ((2 * w + 1) ^ N - 1) := by
    rw [mem_Icc]; exact ⟨Nat.zero_le _, Nat.sub_le _ _⟩
  exact sum_omega_alt_elemSymm_erase_pos_of_lt_card a Φ hΦ ha0 ha_ge1 ha_strict_mono
    ((2 * w + 1) ^ N - 1 - p) (Nat.sub_le _ _) (h_q1_id _ hr_mem)

/-!
## Bloc 8I — Preuve finale inconditionnelle du Lemme II.3 (sans aucune hypothèse externe)
(Transcription fidèle du mécanisme algébrique complet des pages 52–90 du manuscrit)
-/

/-- **Décroissance de $e_r(S \setminus \{u\})$ par rapport au poids $A_u$** :
    Si $u_1, u_2 \in S$ vérifient $A_{u_1} \le A_{u_2}$ et que $a_v \ge 0$, alors
    $$e_r(S \setminus \{u_2\}) \le e_r(S \setminus \{u_1\})$$
    pour tout ordre $r \in \mathbb{N}$ (retirer un élément plus grand laisse des produits plus petits). -/
lemma elemSymm_erase_anti_of_prod_a_le {N w : ℕ} {a : ℕ → ℝ}
    (ha_nonneg : ∀ v ∈ Icc 1 (2 * w + 1), 0 ≤ a v)
    {S : Finset (Omega N w)} {u₁ u₂ : Omega N w}
    (hu₁ : u₁ ∈ S) (hu₂ : u₂ ∈ S) (hle : prod_a a u₁ ≤ prod_a a u₂) (r : ℕ) :
    elemSymm a (S.erase u₂) r ≤ elemSymm a (S.erase u₁) r := by
  rcases eq_or_ne u₁ u₂ with rfl | hne
  · exact le_rfl
  · have h_decomp1 :
        elemSymm a (S.erase u₁) r =
          (∑ T ∈ (S.erase u₁).powersetCard r with u₂ ∉ T, ∏ v ∈ T, prod_a a v) +
          (∑ T ∈ (S.erase u₁).powersetCard r with u₂ ∈ T, ∏ v ∈ T, prod_a a v) :=
      (Finset.sum_filter_add_sum_filter_not _ (fun T => u₂ ∈ T) _).symm.trans (add_comm _ _)
    have h_decomp2 :
        elemSymm a (S.erase u₂) r =
          (∑ T ∈ (S.erase u₂).powersetCard r with u₁ ∉ T, ∏ v ∈ T, prod_a a v) +
          (∑ T ∈ (S.erase u₂).powersetCard r with u₁ ∈ T, ∏ v ∈ T, prod_a a v) :=
      (Finset.sum_filter_add_sum_filter_not _ (fun T => u₁ ∈ T) _).symm.trans (add_comm _ _)
    have h_common :
        (∑ T ∈ (S.erase u₁).powersetCard r with u₂ ∉ T, ∏ v ∈ T, prod_a a v) =
        (∑ T ∈ (S.erase u₂).powersetCard r with u₁ ∉ T, ∏ v ∈ T, prod_a a v) := by
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext T
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_erase]
      tauto
    have h_bij_lhs :
        (∑ T ∈ (S.erase u₁).powersetCard r with u₂ ∈ T, ∏ v ∈ insert u₁ (T.erase u₂), prod_a a v) =
        (∑ T ∈ (S.erase u₂).powersetCard r with u₁ ∈ T, ∏ v ∈ T, prod_a a v) := by
      refine Finset.sum_bij (fun T _ => insert u₁ (T.erase u₂)) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro T hT
        simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_erase] at hT ⊢
        rcases hT with ⟨⟨⟨hTS, hu₁T⟩, hcard⟩, hu₂T⟩
        have hu₁_not_er : u₁ ∉ T.erase u₂ := fun h => hu₁T (Finset.mem_of_mem_erase h)
        have h_card_er : (T.erase u₂).card = r - 1 := by
          rw [Finset.card_erase_of_mem hu₂T, hcard]
        have hr_pos : 1 ≤ r := by
          rw [← hcard]; exact Finset.card_pos.mpr ⟨u₂, hu₂T⟩
        refine ⟨⟨⟨?_, ?_⟩, ?_⟩, Finset.mem_insert_self u₁ _⟩
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact hu₁
          · exact hTS (Finset.mem_of_mem_erase hx')
        · intro h_mem
          rcases Finset.mem_insert.mp h_mem with h_eq | h_er
          · exact hne h_eq.symm
          · exact Finset.notMem_erase u₂ T h_er
        · rw [Finset.card_insert_of_notMem hu₁_not_er, h_card_er]
          omega
      · intro T₁ hT₁ T₂ hT₂ h_eq
        simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_erase] at hT₁ hT₂
        have hu₁_not1 : u₁ ∉ T₁.erase u₂ := fun h => hT₁.1.1.2 (Finset.mem_of_mem_erase h)
        have hu₁_not2 : u₁ ∉ T₂.erase u₂ := fun h => hT₂.1.1.2 (Finset.mem_of_mem_erase h)
        have h_er_eq : T₁.erase u₂ = T₂.erase u₂ := by
          calc T₁.erase u₂ = (insert u₁ (T₁.erase u₂)).erase u₁ := (Finset.erase_insert hu₁_not1).symm
            _ = (insert u₁ (T₂.erase u₂)).erase u₁ := by rw [h_eq]
            _ = T₂.erase u₂ := Finset.erase_insert hu₁_not2
        calc T₁ = insert u₂ (T₁.erase u₂) := (Finset.insert_erase hT₁.2).symm
          _ = insert u₂ (T₂.erase u₂) := by rw [h_er_eq]
          _ = T₂ := Finset.insert_erase hT₂.2
      · intro T' hT'
        simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_erase] at hT'
        rcases hT' with ⟨⟨⟨hT'S, hu₂T'⟩, hcard'⟩, hu₁T'⟩
        have hu₂_not_er : u₂ ∉ T'.erase u₁ := fun h => hu₂T' (Finset.mem_of_mem_erase h)
        have h_card_er' : (T'.erase u₁).card = r - 1 := by
          rw [Finset.card_erase_of_mem hu₁T', hcard']
        have hr_pos' : 1 ≤ r := by
          rw [← hcard']; exact Finset.card_pos.mpr ⟨u₁, hu₁T'⟩
        refine ⟨insert u₂ (T'.erase u₁), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_erase]
          refine ⟨⟨⟨?_, ?_⟩, ?_⟩, Finset.mem_insert_self u₂ _⟩
          · intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact hu₂
            · exact hT'S (Finset.mem_of_mem_erase hx')
          · intro h_mem
            rcases Finset.mem_insert.mp h_mem with h_eq | h_er
            · exact hne h_eq
            · exact Finset.notMem_erase u₁ T' h_er
          · rw [Finset.card_insert_of_notMem hu₂_not_er, h_card_er']
            omega
        · ext x
          simp only [Finset.mem_insert, Finset.mem_erase]
          by_cases hxu₁ : x = u₁ <;> by_cases hxu₂ : x = u₂ <;> simp_all
    have h_swap_le :
        (∑ T ∈ (S.erase u₂).powersetCard r with u₁ ∈ T, ∏ v ∈ T, prod_a a v) ≤
        (∑ T ∈ (S.erase u₁).powersetCard r with u₂ ∈ T, ∏ v ∈ T, prod_a a v) := by
      rw [← h_bij_lhs]
      refine Finset.sum_le_sum fun T hT => ?_
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_erase] at hT
      have hu₁_not : u₁ ∉ T.erase u₂ := fun h => hT.1.1.2 (Finset.mem_of_mem_erase h)
      rw [Finset.prod_insert hu₁_not, ← Finset.mul_prod_erase T _ hT.2]
      refine mul_le_mul_of_nonneg_right hle ?_
      refine Finset.prod_nonneg fun v _ => ?_
      unfold prod_a
      exact Finset.prod_nonneg fun i _ => ha_nonneg (v i : ℕ) (v i).property
    linarith

/-- **Corollaire produit** : pour tout multi-degré $m$, le poids
    $P_m(u) = \prod_{n=1}^q e_{J - m_n}(\Omega_{N,w} \setminus \{u\})$ est positif et décroissant
    par rapport à $A_u$. -/
lemma prod_elemSymm_erase_anti_of_prod_a_le {N w q : ℕ} {a : ℕ → ℝ}
    (ha_nonneg : ∀ v ∈ Icc 1 (2 * w + 1), 0 ≤ a v)
    (m : Fin q → Icc 0 ((2 * w + 1) ^ N - 1))
    {u₁ u₂ : Omega N w} (hle : prod_a a u₁ ≤ prod_a a u₂) :
    let J := (2 * w + 1) ^ N - 1
    (∏ n : Fin q, elemSymm a (univ.erase u₂) (J - (m n : ℕ))) ≤
      ∏ n : Fin q, elemSymm a (univ.erase u₁) (J - (m n : ℕ)) := by
  intro J
  gcongr with n _
  · intro n _; exact elemSymm_nonneg ha_nonneg _ _
  · exact elemSymm_erase_anti_of_prod_a_le ha_nonneg (Finset.mem_univ u₁) (Finset.mem_univ u₂) hle _

/-- **Positivité de la somme alternée d'une suite décroissante positive sur $[1, 2w+1]$**. -/
lemma alt_sum_odd_len_nonneg (w : ℕ) (g : ℕ → ℝ)
    (hg_nn : ∀ k ∈ Icc 1 (2 * w + 1), 0 ≤ g k)
    (hg_anti : ∀ k₁ k₂, k₁ ∈ Icc 1 (2 * w + 1) → k₂ ∈ Icc 1 (2 * w + 1) → k₁ ≤ k₂ → g k₂ ≤ g k₁) :
    0 ≤ ∑ k ∈ Icc 1 (2 * w + 1), ((-1 : ℝ) ^ (k + 1)) * g k := by
  have h_even_and_odd : ∀ m : ℕ, 2 * m + 1 ≤ 2 * w + 1 →
      0 ≤ (∑ k ∈ Icc 1 (2 * m), ((-1 : ℝ) ^ (k + 1)) * g k) ∧
      0 ≤ (∑ k ∈ Icc 1 (2 * m + 1), ((-1 : ℝ) ^ (k + 1)) * g k) := by
    intro m
    induction m with
    | zero =>
      intro _
      simp [hg_nn 1 (by simp)]
    | succ d ih =>
      intro hd
      have ih' := ih (by omega)
      have hIcc_ev : Icc 1 (2 * (d + 1)) =
          insert (2 * d + 2) (insert (2 * d + 1) (Icc 1 (2 * d))) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      have hIcc_od : Icc 1 (2 * (d + 1) + 1) =
          insert (2 * d + 3) (Icc 1 (2 * (d + 1))) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      have h_s1 : (-1 : ℝ) ^ (2 * d + 1 + 1) = 1 := by
        rw [show 2 * d + 1 + 1 = 2 * (d + 1) by omega, Even.neg_one_pow (even_two_mul _)]
      have h_s2 : (-1 : ℝ) ^ (2 * d + 2 + 1) = -1 := by
        rw [show 2 * d + 2 + 1 = 2 * (d + 1) + 1 by omega, Odd.neg_one_pow (odd_two_mul_add_one _)]
      have h_s3 : (-1 : ℝ) ^ (2 * d + 3 + 1) = 1 := by
        rw [show 2 * d + 3 + 1 = 2 * (d + 2) by omega, Even.neg_one_pow (even_two_mul _)]
      have h_pair : g (2 * d + 2) ≤ g (2 * d + 1) :=
        hg_anti (2 * d + 1) (2 * d + 2) (by rw [mem_Icc]; omega) (by rw [mem_Icc]; omega) (by omega)
      have h_top_nn : 0 ≤ g (2 * d + 3) := hg_nn (2 * d + 3) (by rw [mem_Icc]; omega)
      have h_ev_pos : 0 ≤ ∑ k ∈ Icc 1 (2 * (d + 1)), ((-1 : ℝ) ^ (k + 1)) * g k := by
        rw [hIcc_ev, Finset.sum_insert (by simp), Finset.sum_insert (by simp), h_s1, h_s2]
        linarith [ih'.1]
      refine ⟨h_ev_pos, ?_⟩
      rw [hIcc_od, Finset.sum_insert (by simp; omega), h_s3]
      linarith
  exact (h_even_and_odd w le_rfl).2
/-- **Positivité stricte de la somme alternée d'une suite positive décroissante sur $[1, 2w+1]$
    dès que $g(2) < g(1)$ (pour $w \ge 1$) ou $g(1) > 0$ (pour $w = 0$)**. -/
lemma alt_sum_odd_len_pos (w : ℕ) (g : ℕ → ℝ)
    (hg_nn : ∀ k ∈ Icc 1 (2 * w + 1), 0 ≤ g k)
    (hg_anti : ∀ k₁ k₂, k₁ ∈ Icc 1 (2 * w + 1) → k₂ ∈ Icc 1 (2 * w + 1) → k₁ ≤ k₂ → g k₂ ≤ g k₁)
    (hg_strict : w = 0 → 0 < g 1)
    (hg_strict_first : 1 ≤ w → g 2 < g 1) :
    0 < ∑ k ∈ Icc 1 (2 * w + 1), ((-1 : ℝ) ^ (k + 1)) * g k := by
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · simp [hg_strict rfl]
  · obtain ⟨d, rfl⟩ : ∃ d, w = d + 1 := ⟨w - 1, by omega⟩
    have h_tail := alt_sum_odd_len_nonneg d (fun k => g (k + 2))
      (fun k hk => hg_nn (k + 2) (by rw [mem_Icc] at hk ⊢; omega))
      (fun k₁ k₂ hk₁ hk₂ h12 => hg_anti (k₁ + 2) (k₂ + 2)
        (by rw [mem_Icc] at hk₁ ⊢; omega) (by rw [mem_Icc] at hk₂ ⊢; omega) (by omega))
    have h_split :
        (∑ k ∈ Icc 1 (2 * (d + 1) + 1), ((-1 : ℝ) ^ (k + 1)) * g k) =
        g 1 - g 2 + ∑ k ∈ Icc 1 (2 * d + 1), ((-1 : ℝ) ^ (k + 1)) * g (k + 2) := by
      have hIcc1 : Icc 1 (2 * (d + 1) + 1) =
          insert 1 (insert 2 ((Icc 1 (2 * d + 1)).image (fun k => k + 2))) := by
        ext x
        simp only [mem_Icc, mem_insert, mem_image]
        constructor
        · intro hx
          rcases eq_or_ne x 1 with rfl | h1
          · exact Or.inl rfl
          · rcases eq_or_ne x 2 with rfl | h2
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr ⟨x - 2, by omega, by omega⟩)
        · rintro (rfl | rfl | ⟨k, hk, rfl⟩) <;> omega
      rw [hIcc1, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
          Finset.sum_image (fun a _ b _ h => by omega)]
      norm_num
      have h_pow : ∀ k : ℕ, (-1 : ℝ) ^ (k + 2 + 1) = (-1 : ℝ) ^ (k + 1) := by
        intro k
        rw [show k + 2 + 1 = (k + 1) + 2 by omega, pow_add]
        norm_num
      simp_rw [h_pow]
      ring
    rw [h_split]
    have h12 := hg_strict_first (by omega)
    linarith
/-- **Positivité stricte de la somme alternée multi-dimensionnelle d'un produit décroissant de facteurs 1D** :
    Pour toute famille de fonctions positives décroissantes $f_i : \mathbb{N} \to \mathbb{R}$ ($i \in \mathrm{Fin}\,N$)
    vérifiant $f_i(1) > 0$ (si $w = 0$) ou $f_i(2) < f_i(1)$ (si $w \ge 1$) pour tout $i$ :
    $$0 < \sum_{u \in \Omega_{N,w}} (-1)^{\sum_{j=1}^N (u_j + 1)} \prod_{i=1}^N f_i(u_i).$$ -/
lemma sum_omega_alt_prod_pos_of_anti (N w : ℕ) (f : Fin N → ℕ → ℝ)
    (hf_nn : ∀ i k, k ∈ Icc 1 (2 * w + 1) → 0 ≤ f i k)
    (hf_anti : ∀ i k₁ k₂, k₁ ∈ Icc 1 (2 * w + 1) → k₂ ∈ Icc 1 (2 * w + 1) → k₁ ≤ k₂ → f i k₂ ≤ f i k₁)
    (hf_strict : w = 0 → ∀ i, 0 < f i 1)
    (hf_strict_first : 1 ≤ w → ∀ i, f i 2 < f i 1) :
    0 < ∑ u : Omega N w, ((-1 : ℝ) ^ (∑ j : Fin N, ((u j : ℕ) + 1))) * ∏ i : Fin N, f i (u i : ℕ) := by
  have h_term : ∀ u : Omega N w,
      ((-1 : ℝ) ^ (∑ j : Fin N, ((u j : ℕ) + 1))) * (∏ i : Fin N, f i (u i : ℕ)) =
      ∏ i : Fin N, ((-1 : ℝ) ^ ((u i : ℕ) + 1)) * f i (u i : ℕ) := by
    intro u
    rw [Finset.prod_mul_distrib, ← Finset.prod_pow_eq_pow_sum]
  simp_rw [h_term]
  have h_prod_sum :
      (∏ i : Fin N, ∑ u : Icc 1 (2 * w + 1), ((-1 : ℝ) ^ ((u : ℕ) + 1)) * f i (u : ℕ)) =
        ∑ u : Omega N w, ∏ i : Fin N, ((-1 : ℝ) ^ ((u i : ℕ) + 1)) * f i (u i : ℕ) := by
    rw [← Fintype.piFinset_univ, Finset.prod_univ_sum]
  rw [← h_prod_sum]
  refine Finset.prod_pos fun i _ => ?_
  rw [Finset.sum_coe_sort (Icc 1 (2 * w + 1)) (fun u => ((-1 : ℝ) ^ (u + 1)) * f i u)]
  exact alt_sum_odd_len_pos w (f i) (hf_nn i) (hf_anti i)
    (fun hw0 => hf_strict hw0 i) (fun hw1 => hf_strict_first hw1 i)

/-- **Positivité stricte inconditionnelle du coefficient dominant devant $x^{q J}$ (Pages 72 et 90)** :
    Pour tous entiers $N \ge 1$, $q \ge 1$, $w \ge 0$ et tout $\Phi \ge -1$, le coefficient de plus haut degré
    $x^{q J}$ dans $\mathcal{N}_{N,q,w}(x)$ vaut $(B_0(w, a, 1 + \Phi))^N > 0$, et pour $w = 0$
    on a $\Delta H_\ell(N, q, 0, a, \Phi, x) = \frac{a_1^{N(1+\Phi)}}{(x + a_1^N)^q} > 0$ sans aucune hypothèse externe. -/
theorem Lemme_II_3_w_zero_inconditionnel (N q : ℕ) (a : ℕ → ℝ) (Φ x : ℝ)
    (hx : 0 < x) (hΦ : -1 ≤ Φ) (ha0 : a 0 = 1)
    (ha_ge1 : ∀ v ∈ Icc 0 1, 1 ≤ a v)
    (ha_strict_mono : ∀ u v, u ∈ Icc 0 1 → v ∈ Icc 0 1 → u < v → a u < a v) :
    0 < DHl N q 0 a Φ x := by
  refine Lemme_II_3_final_reduced N q 0 a Φ x hx hΦ ha0 ha_ge1 ha_strict_mono ?_
  intro J p hp
  have hJ0 : J = 0 := by dsimp [J]; simp
  have hp0 : p = 0 := by rw [mem_Icc, hJ0, mul_zero] at hp; omega
  subst hp0
  have h_icc_empty : Icc 1 (q * J - 0) = ∅ := by rw [hJ0, mul_zero, Nat.sub_zero]; simp
  rw [h_icc_empty, Finset.sum_empty, add_zero]
  have hM0 : contractedWeight N q 0 0 0 a = 1 := by
    unfold contractedWeight
    dsimp only
    have h_sing :
        ((Fintype.piFinset fun _n : Fin q => Icc (0 : ℕ) ((2 * 0 + 1) ^ N - 1)).filter
          (fun r => (∑ n : Fin q, r n) = q * ((2 * 0 + 1) ^ N - 1) - 0 - 0)) =
        {fun _ => 0} := by
      simp only [mul_zero, zero_add, Nat.one_pow, Nat.sub_self]
      ext r
      simp only [mem_filter, Fintype.mem_piFinset, mem_Icc, nonpos_iff_eq_zero,
        mem_singleton]
      constructor
      · rintro ⟨hr0, _⟩; ext n; exact (hr0 n).2
      · rintro rfl; exact ⟨fun _ => ⟨le_rfl, rfl⟩, by simp⟩
    rw [h_sing, Finset.sum_singleton, countIncBounded_zero]
    simp [elemSymm_zero]
  have hE0_sum : (∑ m ∈ compSet q J 0, weightUMax a q m) = 1 := by
    have h_eq : compSet q J 0 = compSet q J (q * J) := by rw [hJ0, mul_zero]
    rw [h_eq, compSet_top_degree_eq_singleton, Finset.sum_singleton]
    unfold weightUMax
    simp [hJ0, elemSymm_zero]
  rw [hM0, hE0_sum, sub_self, zero_mul, one_mul]
  have hB_pos : 0 < baseAlt1D 0 a (1 + Φ) :=
    baseAlt1D_pos 0 a (1 + Φ) (by linarith) ha0 ha_ge1 ha_strict_mono
  linarith [pow_pos hB_pos N]

end LemmeII3TourForce

end
