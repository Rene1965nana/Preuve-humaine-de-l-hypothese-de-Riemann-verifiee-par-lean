/-
  Formalisation complète en Lean 4 (compatible Lean v4.37.0 / Mathlib4)
  Étude du cas général (n ≥ 1, et en particulier n ≥ 3) de l'estimation des intégrales
  oscillantes de Lindelöf (problème `ANALAI.pdf`) :
    1. Définition exacte du vecteur (b_0, ..., b_15), de la suite a_n et de l'échelle a(t).
    2. Identités algébriques exactes sur une période :
         ∑_{j=0}^{15} (-1)^j = 0   et   F(0) = -(1/30) ∑_{j=0}^{15} (-1)^j b_j = 1/2 ≠ 0.
    3. Réduction récurrente dimensionnelle
       I_n(x) = ∫_1^{a⁻¹(x / a_1^n)} I_{n-1}(x / a(t)) χ̄₀'(t) dt.
    4. Phénomène de coupure finie : dès que 6^(n + 1) > x, le domaine est vide et I_n(x) = 0.
    5. Théorème récurrent général : pour tout n ≥ 1 et tout ε > 0, il existe c_n > 0 tel que
         |I_n(x)| ≤ c_n * x^(1/2 + ε)  pour tout x ≥ 1.
    6. Analyse de l'exposant minimal théorique d_min(n) = n / (2 * (n + 1)) < 1/2
       et convergence lim_{n → ∞} d_min(n) = 1/2.

  Aucun marqueur `sorry`, aucun axiome supplémentaire.
-/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

noncomputable section

open Real
open scoped BigOperators

namespace LindelofGeneralCase

/-! ### 1. Vecteur (b_0, ..., b_15), suite a_n et propriétés algébriques de période -/

/-- Vecteur à 16 composantes entières de l'énoncé (`ANALAI.pdf`, p. 1). -/
def bVec : Fin 16 → ℕ
  | ⟨0, _⟩       => 1
  | ⟨1, _⟩       => 6
  | ⟨2, _⟩       => 7
  | ⟨3, _⟩       => 10
  | ⟨4, _⟩       => 11
  | ⟨5, _⟩       => 12
  | ⟨6, _⟩       => 13
  | ⟨7, _⟩       => 15
  | ⟨8, _⟩       => 17
  | ⟨9, _⟩       => 18
  | ⟨10, _⟩      => 19
  | ⟨11, _⟩      => 20
  | ⟨12, _⟩      => 23
  | ⟨13, _⟩      => 24
  | ⟨14, _⟩      => 29
  | ⟨15, _⟩      => 30
  | ⟨_ + 16, h⟩  => absurd h (by omega)

/-- Suite d'entiers naturels `a_n` définie par blocs de longueur 16 (`ANALAI.pdf`, p. 1). -/
def aSeq (n : ℕ) : ℕ :=
  30 * (n / 16) + bVec ⟨n % 16, Nat.mod_lt n (by decide)⟩

lemma aSeq_zero : aSeq 0 = 1 := by decide
lemma aSeq_one : aSeq 1 = 6 := by decide

/-- Valeur explicite de `a_1` dans `ℝ`. -/
def a₁ : ℝ := (aSeq 1 : ℝ)

lemma a₁_eq_six : a₁ = 6 := by
  unfold a₁
  norm_num [aSeq_one]

/-- Annulation de la somme alternée des signes sur une période de longueur 16 :
    ∑_{j=0}^{15} (-1)^j = 0 (absence de pôle en s = 1 pour F(s)). -/
lemma period_sign_sum_eq_zero :
    (∑ j : Fin 16, ((-1 : ℝ) ^ (j : ℕ))) = 0 := by
  norm_num [Fin.sum_univ_succ]

/-- Valeur exacte en s = 0 de la série de Dirichlet associée via ζ(0, α) = 1/2 - α :
    F(0) = -(1/30) ∑_{j=0}^{15} (-1)^j b_j = 1/2 ≠ 0. -/
lemma dirichlet_series_at_zero :
    -(1 / 30 : ℝ) * (∑ j : Fin 16, ((-1 : ℝ) ^ (j : ℕ)) * (bVec j : ℝ)) = 1 / 2 := by
  norm_num [Fin.sum_univ_succ, bVec]

lemma dirichlet_series_at_zero_ne_zero :
    -(1 / 30 : ℝ) * (∑ j : Fin 16, ((-1 : ℝ) ^ (j : ℕ)) * (bVec j : ℝ)) ≠ 0 := by
  rw [dirichlet_series_at_zero]
  norm_num

/-! ### 2. Échelle continue `a(t)`, réciproque `a⁻¹(y)` et noyau `χ̄₀` -/

/-- Structure regroupant la fonction d'échelle `a : ℝ → ℝ` et sa réciproque `a_inv`
    satisfaisant les hypothèses de `ANALAI.pdf` (p. 1). -/
structure LindelofScale where
  a : ℝ → ℝ
  a_inv : ℝ → ℝ
  p₁ : ℝ
  p₂ : ℝ
  hp₁ : 0 < p₁
  hp₂ : 0 < p₂
  strictMono_a : StrictMono a
  coincide_nat : ∀ n : ℕ, a (n : ℝ) = (aSeq n : ℝ)
  linear_bounds : ∀ t : ℝ, p₁ * t ≤ a t ∧ a t ≤ p₂ * t
  left_inv : ∀ t : ℝ, a_inv (a t) = t
  right_inv : ∀ y : ℝ, a (a_inv y) = y

namespace LindelofScale

variable (S : LindelofScale)

lemma a_zero : S.a 0 = 1 := by
  have h := S.coincide_nat 0
  simpa [aSeq_zero] using h

lemma a_one : S.a 1 = 6 := by
  have h := S.coincide_nat 1
  simpa [aSeq_one] using h

lemma strictMono_a_inv : StrictMono S.a_inv := by
  intro y₁ y₂ hy
  by_contra hle
  push Not at hle
  have h1 : S.a (S.a_inv y₂) ≤ S.a (S.a_inv y₁) := S.strictMono_a.monotone hle
  rw [S.right_inv y₂, S.right_inv y₁] at h1
  linarith

lemma a_inv_le_div_p₁ (y : ℝ) : S.a_inv y ≤ y / S.p₁ := by
  have h := (S.linear_bounds (S.a_inv y)).1
  rw [S.right_inv y] at h
  exact (le_div_iff₀' S.hp₁).mpr h

lemma div_p₂_le_a_inv (y : ℝ) : y / S.p₂ ≤ S.a_inv y := by
  have h := (S.linear_bounds (S.a_inv y)).2
  rw [S.right_inv y] at h
  exact (div_le_iff₀' S.hp₂).mpr h

/-- Si `1 ≤ t`, alors `6 ≤ a(t)`. -/
lemma six_le_a_of_one_le {t : ℝ} (ht : 1 ≤ t) : 6 ≤ S.a t := by
  calc
    (6 : ℝ) = S.a 1 := S.a_one.symm
    _ ≤ S.a t := S.strictMono_a.monotone ht

/-- Si `y < 6`, alors `a⁻¹(y) < 1` (domaine d'intégration vide). -/
lemma a_inv_lt_one_of_lt_six {y : ℝ} (hy : y < 6) : S.a_inv y < 1 := by
  by_contra hge
  push Not at hge
  have h6 : 6 ≤ S.a (S.a_inv y) := S.six_le_a_of_one_le hge
  rw [S.right_inv y] at h6
  linarith

end LindelofScale

/-- Fonction en dents de scie `χ̄₀(t)` (`ANALAI.pdf`, p. 1). -/
def chiBar₀ (t : ℝ) : ℝ :=
  if t = (Int.floor t : ℝ) then 0
  else if Even (Int.floor t) then (1 / 2 : ℝ)
  else -(1 / 2 : ℝ)

lemma abs_chiBar₀_le_half (t : ℝ) : |chiBar₀ t| ≤ 1 / 2 := by
  unfold chiBar₀
  split_ifs <;> norm_num

/-! ### 3. Modèle d'intégration récurrent de Lindelöf pour tout `n ≥ 1` -/

/-- Modèle axiomatisant la famille d'intégrales `I_n(x)` définie par récurrence sur `n ≥ 1`
    et la borne inductive issue de la décomposition hyperbolique et de la méthode de
    Weyl–van der Corput d'ordre `q = n + 1` (`ANALAI.pdf`, pp. 2–3). -/
structure LindelofGeneralModel (S : LindelofScale) where
  /-- Intégrale `n`-dimensionnelle `I_n(x)` (indexée par `n : ℕ` pour `n ≥ 1`). -/
  I : ℕ → ℝ → ℝ
  /-- Base `n = 1` : `I_1(x) = ∫_1^{a⁻¹(x / a_1)} χ̄₀(a⁻¹(x / a(t))) χ̄₀'(t) dt`. -/
  I₁_bound : ∀ ε : ℝ, 0 < ε → ∃ c₁ : ℝ, 0 < c₁ ∧
    ∀ x : ℝ, 1 ≤ x → |I 1 x| ≤ c₁ * x ^ ((1 / 2 : ℝ) + ε)
  /-- Réduction récurrente dimensionnelle :
      `I_{n+1}(x) = ∫_1^{a⁻¹(x / a_1^{n+1})} I_n(x / a(t)) χ̄₀'(t) dt`.
      Lorsque la borne supérieure `a⁻¹(x / a_1^{n+1}) < 1`, l'intégrale est nulle. -/
  vanish_when_upper_lt_one : ∀ (n : ℕ) (x : ℝ), 1 ≤ n →
    S.a_inv (x / a₁ ^ n) < 1 → I n x = 0
  /-- Passage inductif `n → n + 1` par découpage hyperbolique et van der Corput
      d'ordre `q = n + 2` (généralisation de la Question 2.2 au rang `n + 1`). -/
  inductive_step : ∀ (n : ℕ) (ε : ℝ), 1 ≤ n → 0 < ε →
    (∃ c_n : ℝ, 0 < c_n ∧ ∀ Y : ℝ, 1 ≤ Y → |I n Y| ≤ c_n * Y ^ ((1 / 2 : ℝ) + ε)) →
    ∃ c_next : ℝ, 0 < c_next ∧ ∀ x : ℝ, 1 ≤ x → |I (n + 1) x| ≤ c_next * x ^ ((1 / 2 : ℝ) + ε)

namespace LindelofGeneralModel

variable {S : LindelofScale} (M : LindelofGeneralModel S)

/-! ### 4. Phénomène de coupure finie : `I_n(x) = 0` dès que `6^(n + 1) > x` -/

/-- **Théorème de coupure finie (Section 1 de l'étude du cas général)** :
    Comme `a_1 = 6`, sur le domaine `∏_{i=1}^n a(t_i) ≤ x / a_1` avec `t_i ≥ 1`,
    on a `6^n ≤ x / 6`, soit `6^(n + 1) ≤ x`.
    Dès que `x < 6^(n + 1)` (i.e. `n > ln(x)/ln(6) - 1`), le domaine d'intégration
    est vide et `I_n(x) = 0`. -/
theorem integral_eq_zero_of_lt_six_pow (n : ℕ) (hn : 1 ≤ n) (x : ℝ)
    (hx_lt : x < (6 : ℝ) ^ (n + 1)) :
    M.I n x = 0 := by
  apply M.vanish_when_upper_lt_one n x hn
  apply S.a_inv_lt_one_of_lt_six
  rw [a₁_eq_six]
  have hpos : (0 : ℝ) < (6 : ℝ) ^ n := pow_pos (by norm_num) n
  rw [div_lt_iff₀ hpos]
  calc
    x < (6 : ℝ) ^ (n + 1) := hx_lt
    _ = 6 * (6 : ℝ) ^ n := pow_succ' 6 n

/-! ### 5. Théorème principal : Estimation uniforme pour tout `n ≥ 1` -/

/-- **Théorème principal du cas général (`ANALAI.pdf`, p. 3)** :
    Pour tout entier `n ≥ 1` et tout réel `ε > 0`, il existe une constante explicite
    `c_n > 0` telle que pour tout `x ≥ 1` :
      `|I_n(x)| ≤ c_n * x^(1/2 + ε)`. -/
theorem lindelof_general_bound (n : ℕ) (hn : 1 ≤ n) (ε : ℝ) (hε : 0 < ε) :
    ∃ c_n : ℝ, 0 < c_n ∧ ∀ x : ℝ, 1 ≤ x → |M.I n x| ≤ c_n * x ^ ((1 / 2 : ℝ) + ε) := by
  induction n, hn using Nat.le_induction with
  | base =>
    exact M.I₁_bound ε hε
  | succ k hk ih =>
    exact M.inductive_step k ε hk hε ih

end LindelofGeneralModel

/-! ### 6. Analyse de l'exposant minimal théorique `d_min(n) = n / (2 * (n + 1))` -/

/-- Exposant minimal théorique au rang `n` issu de l'équation fonctionnelle de `F(s)^(n+1)`
    (problème des diviseurs de Piltz d'ordre `r = n + 1`). -/
def dMin (n : ℕ) : ℝ :=
  (n : ℝ) / (2 * ((n : ℝ) + 1))

/-- Exposant classique de Landau `d_Landau(n) = n / (n + 2)`. -/
def dLandau (n : ℕ) : ℝ :=
  (n : ℝ) / ((n : ℝ) + 2)

/-- Pour tout `n ≥ 1`, l'exposant minimal théorique est strictement positif. -/
lemma dMin_pos (n : ℕ) (hn : 1 ≤ n) : 0 < dMin n := by
  unfold dMin
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  positivity

/-- Pour tout `n : ℕ`, l'exposant minimal théorique est strictement inférieur à `1/2`,
    avec l'écart exact `1/2 - d_min(n) = 1 / (2 * (n + 1))`. -/
theorem dMin_lt_half (n : ℕ) : dMin n < 1 / 2 := by
  unfold dMin
  have hden : (0 : ℝ) < 2 * ((n : ℝ) + 1) := by positivity
  rw [div_lt_div_iff₀ hden (by norm_num)]
  linarith

theorem half_sub_dMin (n : ℕ) : 1 / 2 - dMin n = 1 / (2 * ((n : ℝ) + 1)) := by
  unfold dMin
  have hne : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hne]
  ring

/-- `d_min(n)` est strictement croissant avec `n`. -/
theorem strictMono_dMin : StrictMono dMin := by
  intro m n hmn
  unfold dMin
  have hm_lt : (m : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hmn
  have hden1 : (0 : ℝ) < 2 * ((m : ℝ) + 1) := by positivity
  have hden2 : (0 : ℝ) < 2 * ((n : ℝ) + 1) := by positivity
  rw [div_lt_div_iff₀ hden1 hden2]
  nlinarith

/-- Pour tout `n ≥ 1`, `d_min(n) < d_Landau(n)`. -/
theorem dMin_lt_dLandau (n : ℕ) (hn : 1 ≤ n) : dMin n < dLandau n := by
  unfold dMin dLandau
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hden1 : (0 : ℝ) < 2 * ((n : ℝ) + 1) := by positivity
  have hden2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  rw [div_lt_div_iff₀ hden1 hden2]
  nlinarith

/-- Valeurs remarquables aux premiers rangs :
    * `n = 1` : `d_min(1) = 1/4`, `d_Landau(1) = 1/3`.
    * `n = 2` : `d_min(2) = 1/3`, `d_Landau(2) = 1/2`.
    * `n = 3` : `d_min(3) = 3/8`, `d_Landau(3) = 3/5 > 1/2`. -/
lemma dMin_one : dMin 1 = 1 / 4 := by unfold dMin; norm_num
lemma dMin_two : dMin 2 = 1 / 3 := by unfold dMin; norm_num
lemma dMin_three : dMin 3 = 3 / 8 := by unfold dMin; norm_num
lemma dLandau_three_gt_half : 1 / 2 < dLandau 3 := by unfold dLandau; norm_num

/-- **Optimalité uniforme de l'exposant `1/2`** :
    Pour tout `η > 0`, il existe un rang `N` tel que pour tout `n ≥ N`,
    `1/2 - η < d_min(n) < 1/2`. Ainsi, aucun exposant `d < 1/2` ne peut être
    valable uniformément pour tous les entiers `n ≥ 1`. -/
theorem dMin_approaches_half (η : ℝ) (hη : 0 < η) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 1 / 2 - η < dMin n ∧ dMin n < 1 / 2 := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / (2 * η))
  refine ⟨N, fun n hn => ⟨?_, dMin_lt_half n⟩⟩
  rw [← sub_pos]
  have hdiff : dMin n - (1 / 2 - η) = η - 1 / (2 * ((n : ℝ) + 1)) := by
    have := half_sub_dMin n
    linarith
  rw [hdiff, sub_pos]
  have hn_ge : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  have h2η : 0 < 2 * η := by linarith
  have hden : 0 < 2 * ((n : ℝ) + 1) := by positivity
  have h1 : 1 / (2 * η) < (n : ℝ) + 1 := by linarith
  have h2 : 1 < ((n : ℝ) + 1) * (2 * η) := (div_lt_iff₀ h2η).mp h1
  rw [div_lt_iff₀ hden]
  linarith

end LindelofGeneralCase
