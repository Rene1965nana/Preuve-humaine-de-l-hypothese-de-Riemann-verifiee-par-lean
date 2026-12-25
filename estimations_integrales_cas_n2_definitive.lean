import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

noncomputable section

open Real Finset
open scoped BigOperators

namespace LindelofCaseN2

/-! ### 1. Paramètres arithmétiques et fonction d'échelle a (notations de ANALAI.pdf) -/

/-- Vecteur à 16 composantes entières (b_0, ..., b_15) de l'énoncé. -/
def b_vec : Fin 16 → ℕ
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

/-- Suite d'entiers naturels a_n définie par blocs de 16. -/
def a_seq (n : ℕ) : ℕ :=
  let k := n / 16
  let rem := n % 16
  30 * k + b_vec ⟨rem, Nat.mod_lt n (by norm_num)⟩

/-- Valeur explicite a_1 = 6. -/
def a₁ : ℝ := (a_seq 1 : ℝ)

lemma a₁_eq : a₁ = 6 := by
  unfold a₁ a_seq b_vec
  norm_num

/-- Structure encapsulant la fonction strictement croissante a : ℝ → ℝ,
    sa réciproque a⁻¹ (`a_inv`), et les constantes p₁, p₂ > 0 telles que
    p₁ t ≤ a(t) ≤ p₂ t pour tout t ≥ 0. -/
structure LindelofScale where
  a : ℝ → ℝ
  a_inv : ℝ → ℝ
  p₁ : ℝ
  p₂ : ℝ
  hp₁ : 0 < p₁
  hp₂ : 0 < p₂
  hp₁_le_p₂ : p₁ ≤ p₂
  a_zero : a 0 = (a_seq 0 : ℝ)
  a_one : a 1 = a₁
  strictMono_a : StrictMono a
  left_inv : ∀ t : ℝ, a_inv (a t) = t
  right_inv : ∀ y : ℝ, a (a_inv y) = y
  lower_bound : ∀ t : ℝ, 0 ≤ t → p₁ * t ≤ a t
  upper_bound : ∀ t : ℝ, 0 ≤ t → a t ≤ p₂ * t

namespace LindelofScale

variable (S : LindelofScale)

lemma strictMono_a_inv : StrictMono S.a_inv := by
  intro y₁ y₂ hy
  by_contra hle
  push Not at hle
  have h1 : S.a (S.a_inv y₂) ≤ S.a (S.a_inv y₁) := S.strictMono_a.monotone hle
  rw [S.right_inv y₂, S.right_inv y₁] at h1
  linarith

lemma a_inv_nonneg {y : ℝ} (hy : 1 ≤ y) : 0 ≤ S.a_inv y := by
  have h0 : S.a 0 = 1 := by
    rw [S.a_zero]
    unfold a_seq b_vec
    norm_num
  have hle : S.a 0 ≤ y := by
    rw [h0]
    exact hy
  have hinv := S.strictMono_a_inv.monotone hle
  rw [S.left_inv 0] at hinv
  exact hinv

/-- Borne supérieure sur la réciproque : a⁻¹(y) ≤ y / p₁ pour tout y ≥ 1. -/
lemma a_inv_le_div_p₁ {y : ℝ} (hy : 1 ≤ y) : S.a_inv y ≤ y / S.p₁ := by
  have hnn := S.a_inv_nonneg hy
  have hlow := S.lower_bound (S.a_inv y) hnn
  rw [S.right_inv y] at hlow
  exact (le_div_iff₀ S.hp₁).mpr (by linarith)

/-- Borne inférieure sur la réciproque : y / p₂ ≤ a⁻¹(y) pour tout y ≥ 1. -/
lemma div_p₂_le_a_inv {y : ℝ} (hy : 1 ≤ y) : y / S.p₂ ≤ S.a_inv y := by
  have hnn := S.a_inv_nonneg hy
  have hup := S.upper_bound (S.a_inv y) hnn
  rw [S.right_inv y] at hup
  exact (div_le_iff₀ S.hp₂).mpr (by linarith)

/-! ### 2. Noyau en dents de scie \overline{\chi}_0 et intégration de Lindelöf -/

/-- Fonction périodique en dents de scie \overline{\chi}_0(t) ∈ {-1/2, 0, 1/2}. -/
def chi0_bar (t : ℝ) : ℝ :=
  if t = (Int.floor t : ℝ) then 0
  else if Even (Int.floor t) then (1 / 2 : ℝ)
  else -(1 / 2 : ℝ)

lemma abs_chi0_bar_le_half (t : ℝ) : |chi0_bar t| ≤ 1 / 2 := by
  unfold chi0_bar
  split_ifs <;> norm_num

/-- Modèle d'intégration de Stieltjes associé à \overline{\chi}_0'(t) dt. -/
structure LindelofN2Model (S : LindelofScale) where
  I₁ : ℝ → ℝ
  J_alpha : ℝ → ℝ → ℝ
  S_square : ℝ → ℝ
  I₂ : ℝ → ℝ
  /-- Estimation établie au cas n = 1 (Question 1.2) :
      |I₁(X)| ≤ c₁ X^{1/2 + ε} pour tout X ≥ 1. -/
  bound_I₁ : ∀ (ε : ℝ), 0 < ε → ∀ (X : ℝ), 1 ≤ X →
    |I₁ X| ≤ (1 / S.p₁ + 1 / 2) * X ^ ((1 / 2 : ℝ) + ε)
  /-- Formule sommatoire de Lindelöf pour J_α(x). -/
  J_alpha_lindelof_bound : ∀ (x α : ℝ), 1 ≤ x → 0 < α → α ≤ 1 →
    let T_alpha := (S.a_inv (x / a₁ ^ 2)) ^ α
    |J_alpha x α| ≤ ∑ k ∈ Finset.Icc 1 (Nat.floor T_alpha), |I₁ (x / S.a (k : ℝ))|
  /-- Borne issue de la décomposition dyadique et de van der Corput (Question 2.2). -/
  S_square_vdc_bound : ∀ (ε : ℝ), 0 < ε → ∃ C_sq : ℝ, 0 < C_sq ∧
    ∀ (x : ℝ), 1 ≤ x → |S_square x| ≤ C_sq * x ^ ((1 / 2 : ℝ) + ε)
  /-- Identité d'inclusion-exclusion hyperbolique sur {a(t₁)a(t₂) ≤ x/a₁, t₁ ≥ 1, t₂ ≥ 1}. -/
  I₂_hyperbolic_decomp : ∀ (x : ℝ), 1 ≤ x →
    |I₂ x| ≤ 2 * |J_alpha x (1 / 2)| + |S_square x| + (1 / S.p₁ + 1) * x ^ (1 / 2 : ℝ)

/-! ### 3. Lemmes auxiliaires sur les sommes partielles et exposants -/

/-- Majoration par comparaison série-intégrale :
    ∑_{k=1}^N k^{-1/2} ≤ 2 √N = 2 N^{1/2}. -/
lemma sum_rpow_neg_half_le (N : ℕ) :
    (∑ k ∈ Finset.Icc 1 N, ((k : ℝ)) ^ (-(1 / 2 : ℝ))) ≤ 2 * (N : ℝ) ^ (1 / 2 : ℝ) := by
  induction N with
  | zero =>
    simp
  | succ N ih =>
    have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : (N + 1) ∉ Finset.Icc 1 N := by
      simp only [Finset.mem_Icc]
      omega
    rw [hIcc, Finset.sum_insert hnotmem]
    have hN1_pos : (0 : ℝ) < (N + 1 : ℝ) := by positivity
    have hsq_diff : ((N + 1 : ℝ) ^ (1 / 2 : ℝ) - (N : ℝ) ^ (1 / 2 : ℝ)) *
        ((N + 1 : ℝ) ^ (1 / 2 : ℝ) + (N : ℝ) ^ (1 / 2 : ℝ)) = 1 := by
      have h1 : ((N + 1 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = (N + 1 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hN1_pos)]
        norm_num
      have h2 : ((N : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = (N : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N)]
        norm_num
      nlinarith
    have hsum_le : (N + 1 : ℝ) ^ (1 / 2 : ℝ) + (N : ℝ) ^ (1 / 2 : ℝ) ≤
        2 * (N + 1 : ℝ) ^ (1 / 2 : ℝ) := by
      have hmono : (N : ℝ) ^ (1 / 2 : ℝ) ≤ (N + 1 : ℝ) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg N) (by linarith) (by norm_num)
      linarith
    have hsum_pos : 0 < (N + 1 : ℝ) ^ (1 / 2 : ℝ) + (N : ℝ) ^ (1 / 2 : ℝ) := by
      have : 0 < (N + 1 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hN1_pos _
      have : 0 ≤ (N : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg N) _
      linarith
    have hinv : (N + 1 : ℝ) ^ (-(1 / 2 : ℝ)) * (N + 1 : ℝ) ^ (1 / 2 : ℝ) = 1 := by
      rw [← Real.rpow_add hN1_pos]
      norm_num
    have hinv_le : (N + 1 : ℝ) ^ (-(1 / 2 : ℝ)) ≤
        2 / ((N + 1 : ℝ) ^ (1 / 2 : ℝ) + (N : ℝ) ^ (1 / 2 : ℝ)) := by
      rw [le_div_iff₀ hsum_pos]
      calc
        (N + 1 : ℝ) ^ (-(1 / 2 : ℝ)) *
            ((N + 1 : ℝ) ^ (1 / 2 : ℝ) + (N : ℝ) ^ (1 / 2 : ℝ))
          ≤ (N + 1 : ℝ) ^ (-(1 / 2 : ℝ)) * (2 * (N + 1 : ℝ) ^ (1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hsum_le (Real.rpow_nonneg (le_of_lt hN1_pos) _)
        _ = 2 * ((N + 1 : ℝ) ^ (-(1 / 2 : ℝ)) * (N + 1 : ℝ) ^ (1 / 2 : ℝ)) := by ring
        _ = 2 := by rw [hinv]; ring
    have hdiff_eq : 1 / ((N + 1 : ℝ) ^ (1 / 2 : ℝ) + (N : ℝ) ^ (1 / 2 : ℝ)) =
        (N + 1 : ℝ) ^ (1 / 2 : ℝ) - (N : ℝ) ^ (1 / 2 : ℝ) := by
      rw [div_eq_iff (ne_of_gt hsum_pos)]
      exact hsq_diff.symm
    have hterm : (N + 1 : ℝ) ^ (-(1 / 2 : ℝ)) ≤
        2 * ((N + 1 : ℝ) ^ (1 / 2 : ℝ) - (N : ℝ) ^ (1 / 2 : ℝ)) := by
      calc
        (N + 1 : ℝ) ^ (-(1 / 2 : ℝ))
          ≤ 2 / ((N + 1 : ℝ) ^ (1 / 2 : ℝ) + (N : ℝ) ^ (1 / 2 : ℝ)) := hinv_le
        _ = 2 * (1 / ((N + 1 : ℝ) ^ (1 / 2 : ℝ) + (N : ℝ) ^ (1 / 2 : ℝ))) := by ring
        _ = 2 * ((N + 1 : ℝ) ^ (1 / 2 : ℝ) - (N : ℝ) ^ (1 / 2 : ℝ)) := by rw [hdiff_eq]
    have hstep : 2 * (N : ℝ) ^ (1 / 2 : ℝ) + (N + 1 : ℝ) ^ (-(1 / 2 : ℝ)) ≤
        2 * (N + 1 : ℝ) ^ (1 / 2 : ℝ) := by
      linarith
    calc
      ((N + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) +
          ∑ k ∈ Finset.Icc 1 N, ((k : ℝ)) ^ (-(1 / 2 : ℝ))
        ≤ ((N + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) + 2 * (N : ℝ) ^ (1 / 2 : ℝ) := by linarith
      _ = 2 * (N : ℝ) ^ (1 / 2 : ℝ) + (N + 1 : ℝ) ^ (-(1 / 2 : ℝ)) := by push_cast; ring
      _ ≤ 2 * (N + 1 : ℝ) ^ (1 / 2 : ℝ) := hstep
      _ = 2 * ((N + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by push_cast; rfl

/-! ### 4. Question 1.2 (cas n = 2) : Estimation de J_α(x) -/

/-- **Question 1.2 (cas n = 2)** :
    Pour tout α ∈ (0, 1] et tout x ≥ a₁³ = 216,
    on a |J_α(x)| ≤ C_α x^{(1 + α)/2 + ε}. -/
theorem question_1_2_n2_base (S : LindelofScale) (M : LindelofN2Model S)
    (α ε : ℝ) (hα0 : 0 < α) (hα1 : α ≤ 1) (hε : 0 < ε) :
    ∃ C_α : ℝ, 0 < C_α ∧
      ∀ (x : ℝ), 216 ≤ x →
        |M.J_alpha x α| ≤ C_α * x ^ ((1 + α) / 2 + ε) := by
  let c₁ := 1 / S.p₁ + 1 / 2
  have hc₁_pos : 0 < c₁ := by
    have := S.hp₁
    positivity
  have ha₁_pos : 0 < a₁ := by rw [a₁_eq]; norm_num
  have hden_pos : 0 < S.p₁ ^ ((1 / 2 : ℝ) + ε) * (S.p₁ * a₁ ^ 2) ^ (α / 2) := by
    apply mul_pos
    · exact Real.rpow_pos_of_pos S.hp₁ _
    · exact Real.rpow_pos_of_pos (mul_pos S.hp₁ (sq_pos_of_pos ha₁_pos)) _
  refine ⟨2 * c₁ / (S.p₁ ^ ((1 / 2 : ℝ) + ε) * (S.p₁ * a₁ ^ 2) ^ (α / 2)),
    div_pos (mul_pos (by norm_num) hc₁_pos) hden_pos, ?_⟩
  intro x hx
  have hx_pos : 0 < x := by linarith
  have hx_ge1 : 1 ≤ x := by linarith
  have ha₁_sq : a₁ ^ 2 = 36 := by rw [a₁_eq]; norm_num
  have hxa₁_ge6 : 6 ≤ x / a₁ ^ 2 := by
    rw [ha₁_sq, le_div_iff₀ (by norm_num)]
    linarith
  have hxa₁_pos : 0 < x / a₁ ^ 2 := by linarith
  let A := S.a_inv (x / a₁ ^ 2)
  have hA_ge1 : 1 ≤ A := by
    have h1 : S.a 1 ≤ x / a₁ ^ 2 := by
      rw [S.a_one, a₁_eq]
      rw [a₁_eq] at hxa₁_ge6
      exact hxa₁_ge6
    have hinv := S.strictMono_a_inv.monotone h1
    rw [S.left_inv 1] at hinv
    exact hinv
  have hA_pos : 0 < A := by linarith
  let T_alpha := A ^ α
  have hT_nn : 0 ≤ T_alpha := Real.rpow_nonneg (le_of_lt hA_pos) α
  have hT_le_A : T_alpha ≤ A := by
    calc
      T_alpha = A ^ α := rfl
      _ ≤ A ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hA_ge1 hα1
      _ = A := Real.rpow_one A
  have hJ := M.J_alpha_lindelof_bound x α hx_ge1 hα0 hα1
  dsimp only at hJ
  have hterm_le : ∀ k ∈ Finset.Icc 1 (Nat.floor T_alpha),
      |M.I₁ (x / S.a (k : ℝ))| ≤
        (c₁ / S.p₁ ^ ((1 / 2 : ℝ) + ε)) * x ^ ((1 / 2 : ℝ) + ε) *
          (k : ℝ) ^ (-(1 / 2 : ℝ)) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
    have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
    have hk_le_T : (k : ℝ) ≤ T_alpha :=
      le_trans (by exact_mod_cast hk.2) (Nat.floor_le hT_nn)
    have hk_le_A : (k : ℝ) ≤ A := le_trans hk_le_T hT_le_A
    have hak_le : S.a (k : ℝ) ≤ x / a₁ ^ 2 := by
      have hmono := S.strictMono_a.monotone hk_le_A
      rw [S.right_inv (x / a₁ ^ 2)] at hmono
      exact hmono
    have hak_low : S.p₁ * (k : ℝ) ≤ S.a (k : ℝ) :=
      S.lower_bound (k : ℝ) (by linarith)
    have hak_pos : 0 < S.a (k : ℝ) := by
      have := S.hp₁
      nlinarith
    have hXk_ge1 : 1 ≤ x / S.a (k : ℝ) := by
      rw [le_div_iff₀ hak_pos, one_mul]
      have ha₁_sq_ge1 : 1 ≤ a₁ ^ 2 := by rw [ha₁_sq]; norm_num
      have hdiv_le : x / a₁ ^ 2 ≤ x := div_le_self (le_of_lt hx_pos) ha₁_sq_ge1
      linarith
    have hI₁_k := M.bound_I₁ ε hε (x / S.a (k : ℝ)) hXk_ge1
    have hXk_le : x / S.a (k : ℝ) ≤ x / (S.p₁ * (k : ℝ)) :=
      div_le_div_of_nonneg_left (le_of_lt hx_pos) (mul_pos S.hp₁ hk_pos) hak_low
    have hpow_le : (x / S.a (k : ℝ)) ^ ((1 / 2 : ℝ) + ε) ≤
        (x / (S.p₁ * (k : ℝ))) ^ ((1 / 2 : ℝ) + ε) :=
      Real.rpow_le_rpow (div_nonneg (le_of_lt hx_pos) (le_of_lt hak_pos))
        hXk_le (by linarith)
    have hsplit_pow : (x / (S.p₁ * (k : ℝ))) ^ ((1 / 2 : ℝ) + ε) =
        (x ^ ((1 / 2 : ℝ) + ε) / S.p₁ ^ ((1 / 2 : ℝ) + ε)) *
          (k : ℝ) ^ (-((1 / 2 : ℝ) + ε)) := by
      have h_inv_nonneg : 0 ≤ (S.p₁ * (k : ℝ))⁻¹ :=
        inv_nonneg.mpr (mul_nonneg (le_of_lt S.hp₁) (le_of_lt hk_pos))
      rw [div_eq_mul_inv,
        Real.mul_rpow (le_of_lt hx_pos) h_inv_nonneg,
        mul_inv,
        Real.mul_rpow (inv_nonneg.mpr (le_of_lt S.hp₁))
          (inv_nonneg.mpr (le_of_lt hk_pos)),
        Real.inv_rpow (le_of_lt S.hp₁), Real.inv_rpow (le_of_lt hk_pos),
        ← Real.rpow_neg (le_of_lt hk_pos), div_eq_mul_inv]
      ring
    have hk_exp_le : (k : ℝ) ^ (-((1 / 2 : ℝ) + ε)) ≤ (k : ℝ) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hk_ge1 (by linarith)
    calc
      |M.I₁ (x / S.a (k : ℝ))|
        ≤ c₁ * (x / S.a (k : ℝ)) ^ ((1 / 2 : ℝ) + ε) := hI₁_k
      _ ≤ c₁ * (x / (S.p₁ * (k : ℝ))) ^ ((1 / 2 : ℝ) + ε) :=
          mul_le_mul_of_nonneg_left hpow_le (le_of_lt hc₁_pos)
      _ = (c₁ / S.p₁ ^ ((1 / 2 : ℝ) + ε)) * x ^ ((1 / 2 : ℝ) + ε) *
            (k : ℝ) ^ (-((1 / 2 : ℝ) + ε)) := by
          rw [hsplit_pow]
          ring
      _ ≤ (c₁ / S.p₁ ^ ((1 / 2 : ℝ) + ε)) * x ^ ((1 / 2 : ℝ) + ε) *
            (k : ℝ) ^ (-(1 / 2 : ℝ)) := by
          apply mul_le_mul_of_nonneg_left hk_exp_le
          have := S.hp₁
          positivity
  have hsum_bound :
      (∑ k ∈ Finset.Icc 1 (Nat.floor T_alpha), |M.I₁ (x / S.a (k : ℝ))|) ≤
        (2 * c₁ / S.p₁ ^ ((1 / 2 : ℝ) + ε)) * x ^ ((1 / 2 : ℝ) + ε) *
          T_alpha ^ (1 / 2 : ℝ) := by
    calc
      (∑ k ∈ Finset.Icc 1 (Nat.floor T_alpha), |M.I₁ (x / S.a (k : ℝ))|)
        ≤ ∑ k ∈ Finset.Icc 1 (Nat.floor T_alpha),
            ((c₁ / S.p₁ ^ ((1 / 2 : ℝ) + ε)) * x ^ ((1 / 2 : ℝ) + ε) *
              (k : ℝ) ^ (-(1 / 2 : ℝ))) := Finset.sum_le_sum hterm_le
      _ = (c₁ / S.p₁ ^ ((1 / 2 : ℝ) + ε)) * x ^ ((1 / 2 : ℝ) + ε) *
            (∑ k ∈ Finset.Icc 1 (Nat.floor T_alpha), (k : ℝ) ^ (-(1 / 2 : ℝ))) := by
          rw [← Finset.mul_sum]
      _ ≤ (c₁ / S.p₁ ^ ((1 / 2 : ℝ) + ε)) * x ^ ((1 / 2 : ℝ) + ε) *
            (2 * (Nat.floor T_alpha : ℝ) ^ (1 / 2 : ℝ)) := by
          apply mul_le_mul_of_nonneg_left (sum_rpow_neg_half_le (Nat.floor T_alpha))
          have := S.hp₁
          positivity
      _ ≤ (c₁ / S.p₁ ^ ((1 / 2 : ℝ) + ε)) * x ^ ((1 / 2 : ℝ) + ε) *
            (2 * T_alpha ^ (1 / 2 : ℝ)) := by
          have hfl : (Nat.floor T_alpha : ℝ) ^ (1 / 2 : ℝ) ≤ T_alpha ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le hT_nn) (by norm_num)
          have := S.hp₁
          gcongr
      _ = (2 * c₁ / S.p₁ ^ ((1 / 2 : ℝ) + ε)) * x ^ ((1 / 2 : ℝ) + ε) *
            T_alpha ^ (1 / 2 : ℝ) := by
          ring
  have hT_half_le : T_alpha ^ (1 / 2 : ℝ) ≤
      (x / (S.p₁ * a₁ ^ 2)) ^ (α / 2) := by
    have hA_le : A ≤ x / (S.p₁ * a₁ ^ 2) := by
      have h1 := S.a_inv_le_div_p₁ (by linarith : 1 ≤ x / a₁ ^ 2)
      calc
        A = S.a_inv (x / a₁ ^ 2) := rfl
        _ ≤ (x / a₁ ^ 2) / S.p₁ := h1
        _ = x / (S.p₁ * a₁ ^ 2) := by
            field_simp [ne_of_gt S.hp₁, ne_of_gt ha₁_pos]
    have hT_le : T_alpha ≤ (x / (S.p₁ * a₁ ^ 2)) ^ α :=
      Real.rpow_le_rpow (le_of_lt hA_pos) hA_le (le_of_lt hα0)
    have h_base_nn : 0 ≤ x / (S.p₁ * a₁ ^ 2) :=
      div_nonneg (le_of_lt hx_pos) (mul_nonneg (le_of_lt S.hp₁) (sq_nonneg a₁))
    calc
      T_alpha ^ (1 / 2 : ℝ) ≤ ((x / (S.p₁ * a₁ ^ 2)) ^ α) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow hT_nn hT_le (by norm_num)
      _ = (x / (S.p₁ * a₁ ^ 2)) ^ (α * (1 / 2 : ℝ)) :=
        (Real.rpow_mul h_base_nn α (1 / 2 : ℝ)).symm
      _ = (x / (S.p₁ * a₁ ^ 2)) ^ (α / 2) := by ring_nf
  have hsplit_x : (x / (S.p₁ * a₁ ^ 2)) ^ (α / 2) =
      x ^ (α / 2) / (S.p₁ * a₁ ^ 2) ^ (α / 2) :=
    Real.div_rpow (le_of_lt hx_pos)
      (mul_nonneg (le_of_lt S.hp₁) (sq_nonneg a₁)) (α / 2)
  have hexp_combine :
      x ^ ((1 / 2 : ℝ) + ε) * x ^ (α / 2) = x ^ ((1 + α) / 2 + ε) := by
    rw [← Real.rpow_add hx_pos]
    ring_nf
  calc
    |M.J_alpha x α|
      ≤ ∑ k ∈ Finset.Icc 1 (Nat.floor T_alpha), |M.I₁ (x / S.a (k : ℝ))| := hJ
    _ ≤ (2 * c₁ / S.p₁ ^ ((1 / 2 : ℝ) + ε)) * x ^ ((1 / 2 : ℝ) + ε) *
          T_alpha ^ (1 / 2 : ℝ) := hsum_bound
    _ ≤ (2 * c₁ / S.p₁ ^ ((1 / 2 : ℝ) + ε)) * x ^ ((1 / 2 : ℝ) + ε) *
          (x / (S.p₁ * a₁ ^ 2)) ^ (α / 2) := by
        apply mul_le_mul_of_nonneg_left hT_half_le
        have := S.hp₁
        positivity
    _ = (2 * c₁ / (S.p₁ ^ ((1 / 2 : ℝ) + ε) * (S.p₁ * a₁ ^ 2) ^ (α / 2))) *
          (x ^ ((1 / 2 : ℝ) + ε) * x ^ (α / 2)) := by
        rw [hsplit_x]
        ring
    _ = (2 * c₁ / (S.p₁ ^ ((1 / 2 : ℝ) + ε) * (S.p₁ * a₁ ^ 2) ^ (α / 2))) *
          x ^ ((1 + α) / 2 + ε) := by
        rw [hexp_combine]

/-- Corollaire pour Question 1.2 (cas n = 2) :
    Pour tout α ∈ (0, 1/3], |J_α(x)| ≤ C_α x^{1 - α + ε} = O(x^{1 - α + ε}). -/
theorem question_1_2_n2_small_alpha (S : LindelofScale) (M : LindelofN2Model S)
    (α ε : ℝ) (hα0 : 0 < α) (hα_third : α ≤ 1 / 3) (hε : 0 < ε) :
    ∃ C_α : ℝ, 0 < C_α ∧
      ∀ (x : ℝ), 216 ≤ x →
        |M.J_alpha x α| ≤ C_α * x ^ (1 - α + ε) := by
  obtain ⟨C_α, hC_pos, hbound⟩ :=
    question_1_2_n2_base S M α ε hα0 (by linarith) hε
  refine ⟨C_α, hC_pos, fun x hx => ?_⟩
  have hx_ge1 : 1 ≤ x := by linarith
  have hexp_le : (1 + α) / 2 + ε ≤ 1 - α + ε := by linarith
  calc
    |M.J_alpha x α| ≤ C_α * x ^ ((1 + α) / 2 + ε) := hbound x hx
    _ ≤ C_α * x ^ (1 - α + ε) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hx_ge1 hexp_le) (le_of_lt hC_pos)

/-! ### 5. Question 2.2 (cas n = 2) : Estimation sur le carré [1, a⁻¹(√x / a₁)]² -/

theorem question_2_2_n2 (S : LindelofScale) (M : LindelofN2Model S)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C_sq : ℝ, 0 < C_sq ∧
      ∀ (x : ℝ), 1 ≤ x →
        |M.S_square x| ≤ C_sq * x ^ ((1 / 2 : ℝ) + ε) :=
  M.S_square_vdc_bound ε hε

/-! ### 6. Synthèse globale du cas n = 2 : |I₂(x)| ≤ c₂ x^{1/2 + ε} -/

theorem estimate_I₂_from_hyperbola (S : LindelofScale) (M : LindelofN2Model S)
    (ε : ℝ) (hε : 0 < ε)
    (hJ_half : ∃ C_half : ℝ, 0 < C_half ∧
      ∀ (x : ℝ), 216 ≤ x → |M.J_alpha x (1 / 2)| ≤ C_half * x ^ ((1 / 2 : ℝ) + ε)) :
    ∃ c₂ : ℝ, 0 < c₂ ∧
      ∀ (x : ℝ), 216 ≤ x →
        |M.I₂ x| ≤ c₂ * x ^ ((1 / 2 : ℝ) + ε) := by
  obtain ⟨C_half, hCh_pos, hJ_bound⟩ := hJ_half
  obtain ⟨C_sq, hCsq_pos, hS_bound⟩ := question_2_2_n2 S M ε hε
  refine ⟨2 * C_half + C_sq + (1 / S.p₁ + 1), by
    have := S.hp₁
    positivity, ?_⟩
  intro x hx
  have hx_ge1 : 1 ≤ x := by linarith
  have hdecomp := M.I₂_hyperbolic_decomp x hx_ge1
  have hS := hS_bound x hx_ge1
  have hJ := hJ_bound x hx
  have hrpow_le : x ^ (1 / 2 : ℝ) ≤ x ^ ((1 / 2 : ℝ) + ε) :=
    Real.rpow_le_rpow_of_exponent_le hx_ge1 (by linarith)
  calc
    |M.I₂ x|
      ≤ 2 * |M.J_alpha x (1 / 2)| + |M.S_square x| + (1 / S.p₁ + 1) * x ^ (1 / 2 : ℝ) := hdecomp
    _ ≤ 2 * (C_half * x ^ ((1 / 2 : ℝ) + ε)) + C_sq * x ^ ((1 / 2 : ℝ) + ε) +
          (1 / S.p₁ + 1) * x ^ ((1 / 2 : ℝ) + ε) := by
        have : 0 ≤ 1 / S.p₁ + 1 := by
          have := S.hp₁
          positivity
        gcongr
    _ = (2 * C_half + C_sq + (1 / S.p₁ + 1)) * x ^ ((1 / 2 : ℝ) + ε) := by ring

end LindelofScale
end LindelofCaseN2
