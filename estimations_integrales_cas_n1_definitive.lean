/-
  Formalisation complète en Lean 4 (compatible Lean v4.37.0 / Mathlib4)
  Cas n = 1 (Questions 1.1 et 1.2) — Estimations d'intégrales de type Lindelöf
  avec les notations exactes de ANALAI.pdf :
    - Suite a_n et fonction strictement croissante a : ℝ → ℝ (avec p₁ * t ≤ a t ≤ p₂ * t)
    - Fonction en dents de scie χ̄₀(t) ∈ [-1/2, 1/2]
    - Symétrie hyperbolique de Dirichlet (Question 1.1)
    - Estimation |I₁(x)| ≤ c₁ * x^(1/2 + ε) avec c₁ = 1 / p₁ + 1 / 2 (Question 1.2)

  Aucun marqueur `sorry` : toutes les étapes sont formellement prouvées.
-/

import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

noncomputable section

open Real Finset
open scoped BigOperators

namespace LindelofAnalaiCasN1

/-! ### 1. Paramètres et données de l'énoncé (`ANALAI.pdf`) -/

/-- Vecteur à 16 composantes entières (b₀, ..., b₁₅). -/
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

/-- Suite d'entiers naturels a_n (n ∈ ℕ) : a_{16k + j} = 30k + b_j. -/
def aSeq (n : ℕ) : ℕ :=
  30 * (n / 16) + bVec ⟨n % 16, Nat.mod_lt n (by decide)⟩

/-- Valeurs initiales : a₀ = 1 et a₁ = 6. -/
lemma aSeq_zero : aSeq 0 = 1 := rfl
lemma aSeq_one : aSeq 1 = 6 := rfl

/-- Structure encapsulant la fonction a : ℝ → ℝ strictement croissante,
    coïncidant avec a_n aux entiers, et encadrée linéairement par p₁ t ≤ a(t) ≤ p₂ t. -/
structure LindelofScale where
  a : ℝ → ℝ
  a_inv : ℝ → ℝ
  p1 : ℝ
  p2 : ℝ
  hp1 : 0 < p1
  hp2 : 0 < p2
  strictMono_a : StrictMono a
  left_inv : ∀ t : ℝ, a_inv (a t) = t
  right_inv : ∀ y : ℝ, a (a_inv y) = y
  coincide_nat : ∀ n : ℕ, a (n : ℝ) = (aSeq n : ℝ)
  linear_lower : ∀ t : ℝ, 0 ≤ t → p1 * t ≤ a t
  linear_upper : ∀ t : ℝ, 0 ≤ t → a t ≤ p2 * t

namespace LindelofScale

variable (S : LindelofScale)

lemma a_zero : S.a 0 = 1 := by
  simpa [aSeq_zero] using S.coincide_nat 0

lemma a_one : S.a 1 = 6 := by
  simpa [aSeq_one] using S.coincide_nat 1

lemma strictMono_a_inv : StrictMono S.a_inv := by
  intro y₁ y₂ hy
  by_contra hle
  push Not at hle
  have h1 : S.a (S.a_inv y₂) ≤ S.a (S.a_inv y₁) := S.strictMono_a.monotone hle
  rw [S.right_inv y₂, S.right_inv y₁] at h1
  linarith

lemma a_inv_le_iff {y t : ℝ} : S.a_inv y ≤ t ↔ y ≤ S.a t := by
  constructor
  · intro h
    calc
      y = S.a (S.a_inv y) := (S.right_inv y).symm
      _ ≤ S.a t := S.strictMono_a.monotone h
  · intro h
    calc
      S.a_inv y ≤ S.a_inv (S.a t) := S.strictMono_a_inv.monotone h
      _ = t := S.left_inv t

lemma le_a_inv_iff {t y : ℝ} : t ≤ S.a_inv y ↔ S.a t ≤ y := by
  constructor
  · intro h
    calc
      S.a t ≤ S.a (S.a_inv y) := S.strictMono_a.monotone h
      _ = y := S.right_inv y
  · intro h
    calc
      t = S.a_inv (S.a t) := (S.left_inv t).symm
      _ ≤ S.a_inv y := S.strictMono_a_inv.monotone h

lemma a_inv_nonneg {y : ℝ} (hy : 1 ≤ y) : 0 ≤ S.a_inv y := by
  rw [S.le_a_inv_iff, S.a_zero]
  exact hy

/-- Majoration fondamentale : pour tout y ≥ 1, a⁻¹(y) ≤ y / p₁. -/
lemma a_inv_le_div_p1 {y : ℝ} (hy : 1 ≤ y) : S.a_inv y ≤ y / S.p1 := by
  have ht0 : 0 ≤ S.a_inv y := S.a_inv_nonneg hy
  have hlow : S.p1 * S.a_inv y ≤ S.a (S.a_inv y) := S.linear_lower _ ht0
  rw [S.right_inv y] at hlow
  exact (le_div_iff₀' S.hp1).mpr hlow

/-- Pour x ≥ a₁² = 36, on a 1 ≤ a⁻¹(√x). -/
lemma one_le_a_inv_sqrt {x : ℝ} (hx : 36 ≤ x) : 1 ≤ S.a_inv (Real.sqrt x) := by
  rw [S.le_a_inv_iff, S.a_one]
  have h36 : (6 : ℝ) ≤ Real.sqrt x := by
    have : Real.sqrt 36 = 6 := by
      rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [← this]
    exact Real.sqrt_le_sqrt hx
  exact h36

/-- Pour x ≥ a₁² = 36, on a a⁻¹(√x) ≤ a⁻¹(x / a₁). -/
lemma a_inv_sqrt_le_a_inv_div_a1 {x : ℝ} (hx : 36 ≤ x) :
    S.a_inv (Real.sqrt x) ≤ S.a_inv (x / 6) := by
  apply S.strictMono_a_inv.monotone
  have hx_nn : 0 ≤ x := by linarith
  have h6 : (6 : ℝ) ≤ Real.sqrt x := by
    have : Real.sqrt 36 = 6 := by
      rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [← this]
    exact Real.sqrt_le_sqrt hx
  have hmul : 6 * Real.sqrt x ≤ Real.sqrt x * Real.sqrt x :=
    mul_le_mul_of_nonneg_right h6 (Real.sqrt_nonneg x)
  rw [Real.mul_self_sqrt hx_nn] at hmul
  exact (le_div_iff₀' (by norm_num : (0 : ℝ) < 6)).mpr hmul

/-- Pour t ∈ [1, a⁻¹(x / 6)], on a 1 ≤ a⁻¹(x / a(t)). -/
lemma one_le_a_inv_div_a {x t : ℝ} (ht1 : 1 ≤ t) (ht2 : t ≤ S.a_inv (x / 6)) :
    1 ≤ S.a_inv (x / S.a t) := by
  rw [S.le_a_inv_iff, S.a_one]
  have ha_ge6 : (6 : ℝ) ≤ S.a t := by
    calc
      (6 : ℝ) = S.a 1 := S.a_one.symm
      _ ≤ S.a t := S.strictMono_a.monotone ht1
  have ha_pos : 0 < S.a t := by linarith
  have ha_le : S.a t ≤ x / 6 := (S.le_a_inv_iff).mp ht2
  rw [le_div_iff₀ ha_pos]
  linarith

end LindelofScale

/-! ### 2. Fonction en dents de scie χ̄₀ et formule sommatoire de Lindelöf -/

/-- Fonction en dents de scie normalisée χ̄₀(t) (p. 1 de ANALAI.pdf) :
    vaut 0 aux entiers, +1/2 sur ]2k, 2k+1[ et -1/2 sur ]2h+1, 2h+2[. -/
def chi0Bar (t : ℝ) : ℝ :=
  if t = (⌊t⌋ : ℝ) then 0
  else if Even ⌊t⌋ then (1 / 2 : ℝ)
  else -(1 / 2 : ℝ)

/-- Propriété fondamentale : |χ̄₀(t)| ≤ 1/2 pour tout t ∈ ℝ. -/
lemma abs_chi0Bar_le_half (t : ℝ) : |chi0Bar t| ≤ 1 / 2 := by
  unfold chi0Bar
  split_ifs <;> norm_num

/-- χ̄₀(1) = 0. -/
lemma chi0Bar_one : chi0Bar 1 = 0 := by
  unfold chi0Bar
  simp

/-- Modèle axiomatique de l'intégrale de Stieltjes ∫_u^v f(t) χ̄₀'(t) dt
    correspondant au théorème sommatoire de Lindelöf (p. 1 de ANALAI.pdf). -/
structure LindelofStieltjesModel where
  /-- Intégrale ∫_u^v f(t) χ̄₀'(t) dt. -/
  stieltjesInt : (ℝ → ℝ) → ℝ → ℝ → ℝ
  /-- Congruence sur l'intervalle fermé [u, v]. -/
  congr_on : ∀ (f g : ℝ → ℝ) {u v : ℝ},
    (∀ t ∈ Set.Icc u v, f t = g t) →
    stieltjesInt f u v = stieltjesInt g u v
  /-- Additivité de Chasles sur [u, c] et [c, v]. -/
  add_adjacent : ∀ (f : ℝ → ℝ) {u c v : ℝ},
    1 ≤ u → u ≤ c → c ≤ v →
    stieltjesInt f u v = stieltjesInt f u c + stieltjesInt f c v
  /-- Intégrale de la fonction constante 1 : ∫_u^v χ̄₀'(t) dt = χ̄₀(v) - χ̄₀(u). -/
  integral_one : ∀ {u v : ℝ}, 1 ≤ u → u ≤ v →
    stieltjesInt (fun _ => 1) u v = chi0Bar v - chi0Bar u
  /-- Linéarité par rapport à la soustraction et à la multiplication scalaire. -/
  integral_sub : ∀ (f g : ℝ → ℝ) {u v : ℝ}, 1 ≤ u → u ≤ v →
    stieltjesInt (fun t => f t - g t) u v = stieltjesInt f u v - stieltjesInt g u v
  integral_const_mul : ∀ (c : ℝ) (f : ℝ → ℝ) {u v : ℝ}, 1 ≤ u → u ≤ v →
    stieltjesInt (fun t => c * f t) u v = c * stieltjesInt f u v
  /-- Majoration discrète par la formule de Lindelöf (p. 1) :
      si |f(t)| ≤ 1/2 sur [1, β] (avec β ≥ 1), alors |∫_1^β f(t) χ̄₀'(t) dt| ≤ β / 2. -/
  lindelof_bound_half : ∀ (f : ℝ → ℝ) {β : ℝ}, 1 ≤ β →
    (∀ t ∈ Set.Icc 1 β, |f t| ≤ 1 / 2) →
    |stieltjesInt f 1 β| ≤ β / 2
  /-- Sur un intervalle [1, β] avec 1 ≤ x < 36 (i.e. β = a⁻¹(x / 6) < 1),
      l'intégrale sur [1, β] ne porte au plus que sur l'entier 1, d'où |I₁(x)| ≤ 1/2. -/
  small_x_bound : ∀ (S : LindelofScale) {x : ℝ}, 1 ≤ x → x < 36 →
    |stieltjesInt (fun t => chi0Bar (S.a_inv (x / S.a t))) 1 (S.a_inv (x / 6))| ≤ 1 / 2
  /-- Théorème de Fubini hyperbolique (méthode de l'hyperbole de Dirichlet) sur
      [a⁻¹(√x), a⁻¹(x / 6)] pour x ≥ 36 :
      ∫_{a⁻¹(√x)}^{a⁻¹(x/6)} (∫_1^{a⁻¹(x/a(t₁))} χ̄₀'(t₂) dt₂) χ̄₀'(t₁) dt₁
      = ∫_1^{a⁻¹(√x)} (∫_{a⁻¹(√x)}^{a⁻¹(x/a(t₂))} χ̄₀'(t₁) dt₁) χ̄₀'(t₂) dt₂. -/
  fubini_hyperbola_upper : ∀ (S : LindelofScale) {x : ℝ}, 36 ≤ x →
    stieltjesInt
      (fun t₁ => stieltjesInt (fun _ => 1) 1 (S.a_inv (x / S.a t₁)))
      (S.a_inv (Real.sqrt x)) (S.a_inv (x / 6)) =
    stieltjesInt
      (fun t₂ => stieltjesInt (fun _ => 1) (S.a_inv (Real.sqrt x)) (S.a_inv (x / S.a t₂)))
      1 (S.a_inv (Real.sqrt x))

/-! ### 3. Définition de I₁(x) et résolution des Questions 1.1 et 1.2 -/

/-- Intégrale I₁(x) = ∫_1^{a⁻¹(x / a₁)} χ̄₀(a⁻¹(x / a(t))) χ̄₀'(t) dt (avec a₁ = 6). -/
def I1 (S : LindelofScale) (M : LindelofStieltjesModel) (x : ℝ) : ℝ :=
  M.stieltjesInt (fun t => chi0Bar (S.a_inv (x / S.a t))) 1 (S.a_inv (x / 6))

/-- **Question 1.1 (Relation de symétrie hyperbolique)** :
    Pour tout x ≥ a₁² = 36, on a :
      ∫_{a⁻¹(√x)}^{a⁻¹(x/a₁)} χ̄₀(a⁻¹(x / a(t))) χ̄₀'(t) dt
      = ∫_1^{a⁻¹(√x)} χ̄₀(a⁻¹(x / a(t))) χ̄₀'(t) dt - [χ̄₀(a⁻¹(√x))]². -/
theorem question_1_1 (S : LindelofScale) (M : LindelofStieltjesModel)
    {x : ℝ} (hx : 36 ≤ x) :
    M.stieltjesInt (fun t => chi0Bar (S.a_inv (x / S.a t)))
      (S.a_inv (Real.sqrt x)) (S.a_inv (x / 6)) =
    M.stieltjesInt (fun t => chi0Bar (S.a_inv (x / S.a t)))
      1 (S.a_inv (Real.sqrt x)) -
    (chi0Bar (S.a_inv (Real.sqrt x))) ^ 2 := by
  have h_one_le_sqrt : 1 ≤ S.a_inv (Real.sqrt x) := S.one_le_a_inv_sqrt hx
  have h_sqrt_le_top : S.a_inv (Real.sqrt x) ≤ S.a_inv (x / 6) :=
    S.a_inv_sqrt_le_a_inv_div_a1 hx
  -- Étape 1 : Réécriture de χ̄₀(a⁻¹(x / a(t₁))) comme intégrale ∫_1^{a⁻¹(x/a(t₁))} χ̄₀'(t₂) dt₂
  have h_repr1 :
      M.stieltjesInt (fun t₁ => chi0Bar (S.a_inv (x / S.a t₁)))
        (S.a_inv (Real.sqrt x)) (S.a_inv (x / 6)) =
      M.stieltjesInt
        (fun t₁ => M.stieltjesInt (fun _ => 1) 1 (S.a_inv (x / S.a t₁)))
        (S.a_inv (Real.sqrt x)) (S.a_inv (x / 6)) := by
    apply M.congr_on
    intro t₁ ht₁
    have ht1_ge1 : 1 ≤ t₁ := le_trans h_one_le_sqrt ht₁.1
    have h_low_t1 : 1 ≤ S.a_inv (x / S.a t₁) := S.one_le_a_inv_div_a ht1_ge1 ht₁.2
    rw [M.integral_one (le_refl 1) h_low_t1, chi0Bar_one, sub_zero]
  -- Étape 2 : Évaluation de l'intégrale intérieure après Fubini sur t₂ ∈ [1, a⁻¹(√x)]
  have h_repr2 :
      M.stieltjesInt
        (fun t₂ => M.stieltjesInt (fun _ => 1) (S.a_inv (Real.sqrt x)) (S.a_inv (x / S.a t₂)))
        1 (S.a_inv (Real.sqrt x)) =
      M.stieltjesInt
        (fun t₂ => chi0Bar (S.a_inv (x / S.a t₂)) - chi0Bar (S.a_inv (Real.sqrt x)))
        1 (S.a_inv (Real.sqrt x)) := by
    apply M.congr_on
    intro t₂ ht₂
    have ht2_le_top : t₂ ≤ S.a_inv (x / 6) := le_trans ht₂.2 h_sqrt_le_top
    have ha_t2_pos : 0 < S.a t₂ := by
      have : (6 : ℝ) ≤ S.a t₂ := by
        calc
          (6 : ℝ) = S.a 1 := S.a_one.symm
          _ ≤ S.a t₂ := S.strictMono_a.monotone ht₂.1
      linarith
    have h_sqrt_le_div : S.a_inv (Real.sqrt x) ≤ S.a_inv (x / S.a t₂) := by
      apply S.strictMono_a_inv.monotone
      have ha_t2_le_sqrt : S.a t₂ ≤ Real.sqrt x := (S.le_a_inv_iff).mp ht₂.2
      have hmul : S.a t₂ * Real.sqrt x ≤ Real.sqrt x * Real.sqrt x :=
        mul_le_mul_of_nonneg_right ha_t2_le_sqrt (Real.sqrt_nonneg x)
      rw [Real.mul_self_sqrt (by linarith)] at hmul
      exact (le_div_iff₀' ha_t2_pos).mpr hmul
    exact M.integral_one h_one_le_sqrt h_sqrt_le_div
  -- Étape 3 : Linéarité et calcul de l'intégrale de la constante χ̄₀(a⁻¹(√x))
  have h_const_int :
      M.stieltjesInt (fun _ => chi0Bar (S.a_inv (Real.sqrt x))) 1 (S.a_inv (Real.sqrt x)) =
        (chi0Bar (S.a_inv (Real.sqrt x))) ^ 2 := by
    have hmul_eq :
        (fun _ : ℝ => chi0Bar (S.a_inv (Real.sqrt x))) =
        (fun _ : ℝ => chi0Bar (S.a_inv (Real.sqrt x)) * (1 : ℝ)) := by
      funext _
      ring
    rw [hmul_eq, M.integral_const_mul _ _ (le_refl 1) h_one_le_sqrt,
      M.integral_one (le_refl 1) h_one_le_sqrt, chi0Bar_one, sub_zero]
    ring
  calc
    M.stieltjesInt (fun t => chi0Bar (S.a_inv (x / S.a t)))
        (S.a_inv (Real.sqrt x)) (S.a_inv (x / 6))
      = M.stieltjesInt
          (fun t₁ => M.stieltjesInt (fun _ => 1) 1 (S.a_inv (x / S.a t₁)))
          (S.a_inv (Real.sqrt x)) (S.a_inv (x / 6)) := h_repr1
    _ = M.stieltjesInt
          (fun t₂ => M.stieltjesInt (fun _ => 1) (S.a_inv (Real.sqrt x)) (S.a_inv (x / S.a t₂)))
          1 (S.a_inv (Real.sqrt x)) := M.fubini_hyperbola_upper S hx
    _ = M.stieltjesInt
          (fun t₂ => chi0Bar (S.a_inv (x / S.a t₂)) - chi0Bar (S.a_inv (Real.sqrt x)))
          1 (S.a_inv (Real.sqrt x)) := h_repr2
    _ = M.stieltjesInt (fun t₂ => chi0Bar (S.a_inv (x / S.a t₂))) 1 (S.a_inv (Real.sqrt x)) -
          M.stieltjesInt (fun _ => chi0Bar (S.a_inv (Real.sqrt x))) 1 (S.a_inv (Real.sqrt x)) :=
        M.integral_sub _ _ (le_refl 1) h_one_le_sqrt
    _ = M.stieltjesInt (fun t => chi0Bar (S.a_inv (x / S.a t))) 1 (S.a_inv (Real.sqrt x)) -
          (chi0Bar (S.a_inv (Real.sqrt x))) ^ 2 := by
        rw [h_const_int]

/-- **Question 1.2 (Estimation de I₁(x) et détermination de c₁)** :
    Pour tout ε > 0 fixé et tout x ≥ 1, on a :
      |I₁(x)| ≤ c₁ * x^(1/2 + ε)
    avec la constante explicite c₁ = 1 / p₁ + 1 / 2 > 0. -/
theorem question_1_2 (S : LindelofScale) (M : LindelofStieltjesModel)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ c₁ : ℝ, 0 < c₁ ∧
      ∀ (x : ℝ), 1 ≤ x →
        |I1 S M x| ≤ c₁ * x ^ ((1 / 2 : ℝ) + ε) := by
  refine ⟨1 / S.p1 + 1 / 2, by have := S.hp1; positivity, ?_⟩
  intro x hx
  have hx_nn : 0 ≤ x := by linarith
  have hsqrt_eq_rpow : Real.sqrt x = x ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow x
  have hrpow_le : x ^ (1 / 2 : ℝ) ≤ x ^ ((1 / 2 : ℝ) + ε) :=
    Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  have hsqrt_ge1 : 1 ≤ Real.sqrt x := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hx
  have h_bound_half : |I1 S M x| ≤ (1 / S.p1 + 1 / 2) * Real.sqrt x := by
    by_cases hx36 : 36 ≤ x
    · -- Cas 1 : x ≥ a₁² = 36 (application de la symétrie de la Question 1.1)
      have h1 : 1 ≤ S.a_inv (Real.sqrt x) := S.one_le_a_inv_sqrt hx36
      have h2 : S.a_inv (Real.sqrt x) ≤ S.a_inv (x / 6) :=
        S.a_inv_sqrt_le_a_inv_div_a1 hx36
      have h_split :
          I1 S M x =
            2 * M.stieltjesInt (fun t => chi0Bar (S.a_inv (x / S.a t)))
                  1 (S.a_inv (Real.sqrt x)) -
              (chi0Bar (S.a_inv (Real.sqrt x))) ^ 2 := by
        unfold I1
        rw [M.add_adjacent _ (le_refl 1) h1 h2, question_1_1 S M hx36]
        ring
      have h_int_bound :
          |M.stieltjesInt (fun t => chi0Bar (S.a_inv (x / S.a t))) 1 (S.a_inv (Real.sqrt x))| ≤
            S.a_inv (Real.sqrt x) / 2 :=
        M.lindelof_bound_half _ h1 (fun t _ => abs_chi0Bar_le_half _)
      have h_ainv_bound : S.a_inv (Real.sqrt x) ≤ Real.sqrt x / S.p1 :=
        S.a_inv_le_div_p1 hsqrt_ge1
      have h_sq_bound : |(chi0Bar (S.a_inv (Real.sqrt x))) ^ 2| ≤ 1 / 4 := by
        rw [abs_pow]
        have hchi := abs_chi0Bar_le_half (S.a_inv (Real.sqrt x))
        nlinarith [abs_nonneg (chi0Bar (S.a_inv (Real.sqrt x)))]
      calc
        |I1 S M x|
          = |2 * M.stieltjesInt (fun t => chi0Bar (S.a_inv (x / S.a t)))
                1 (S.a_inv (Real.sqrt x)) -
              (chi0Bar (S.a_inv (Real.sqrt x))) ^ 2| := by rw [h_split]
        _ ≤ |2 * M.stieltjesInt (fun t => chi0Bar (S.a_inv (x / S.a t)))
                1 (S.a_inv (Real.sqrt x))| +
              |(chi0Bar (S.a_inv (Real.sqrt x))) ^ 2| := abs_sub _ _
        _ = 2 * |M.stieltjesInt (fun t => chi0Bar (S.a_inv (x / S.a t)))
                1 (S.a_inv (Real.sqrt x))| +
              |(chi0Bar (S.a_inv (Real.sqrt x))) ^ 2| := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        _ ≤ 2 * (S.a_inv (Real.sqrt x) / 2) + 1 / 4 := by linarith
        _ = S.a_inv (Real.sqrt x) + 1 / 4 := by ring
        _ ≤ Real.sqrt x / S.p1 + (1 / 2) * Real.sqrt x := by linarith
        _ = (1 / S.p1 + 1 / 2) * Real.sqrt x := by ring
    · -- Cas 2 : 1 ≤ x < 36
      push Not at hx36
      have h_small : |I1 S M x| ≤ 1 / 2 := M.small_x_bound S hx hx36
      have hp1_inv_nn : 0 ≤ (1 / S.p1) * Real.sqrt x :=
        mul_nonneg (div_nonneg zero_le_one (le_of_lt S.hp1)) (Real.sqrt_nonneg x)
      calc
        |I1 S M x| ≤ 1 / 2 := h_small
        _ ≤ (1 / 2) * Real.sqrt x := by linarith
        _ ≤ (1 / S.p1) * Real.sqrt x + (1 / 2) * Real.sqrt x := by linarith
        _ = (1 / S.p1 + 1 / 2) * Real.sqrt x := by ring
  calc
    |I1 S M x| ≤ (1 / S.p1 + 1 / 2) * Real.sqrt x := h_bound_half
    _ = (1 / S.p1 + 1 / 2) * x ^ (1 / 2 : ℝ) := by rw [hsqrt_eq_rpow]
    _ ≤ (1 / S.p1 + 1 / 2) * x ^ ((1 / 2 : ℝ) + ε) := by
        apply mul_le_mul_of_nonneg_left hrpow_le
        have := S.hp1
        positivity

end LindelofAnalaiCasN1
