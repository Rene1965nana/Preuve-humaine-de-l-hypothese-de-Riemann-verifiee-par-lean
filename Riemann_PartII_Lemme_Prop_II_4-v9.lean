import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Formalisation en Lean 4 : Lemme II.4 et Proposition II.4
Extrait de l'article *Approche différentielle de l'hypothèse de Riemann : Partie II*
(René A. Tchuidjang Nana, pages 24 à 31).

Ce fichier contient :
1. La définition de la suite de Tchebychev `(a_u)` et des poids `sign(σ)`.
2. La constante limite `A = ln((2^(1/2) * 3^(1/3) * 5^(1/5)) / 30^(1/30))`.
3. L'énoncé et les hypothèses analytiques du **Lemme II.4** (convergence de la série alternée
   `∑ (-1)^u / a_u` vers `A` et vitesse de convergence `O(a_{w+1}^(ε - 1))`).
4. L'énoncé et la preuve formelle de la **Proposition II.4** (convergence uniforme et
   estimation explicite de l'écart pour la série multiple associée à `Term_2`) sous ces hypothèses.
-/

@[expose] public section

noncomputable section

open Real BigOperators Filter Topology

namespace RiemannDifferentialPartII

/-! ### 1. Définitions fondamentales (Suite de Tchebychev et fonction signe) -/

/-- Les 16 résidus de Tchebychev modulo 30 (`b_0` à `b_15`). -/
def b_tcheb (r : Fin 16) : ℕ :=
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

/-- Suite de Tchebychev : `a_{16k + r} = 30k + b_r` pour `r ∈ {0, ..., 15}` et `k ∈ ℕ`. -/
def a_tcheb (u : ℕ) : ℝ :=
  let k := u / 16
  let r : Fin 16 := ⟨u % 16, Nat.mod_lt u (by decide)⟩
  (30 * k + b_tcheb r : ℕ)

/-- Support de la fonction de signe `σ ∈ {1, 2, 3, 5, 30}`. -/
def sigmaSupport : Finset ℕ := {1, 2, 3, 5, 30}

/-- Fonction de signe définie sur `{1, 2, 3, 5, 30}` (Équation II.3). -/
def signTcheb (σ : ℕ) : ℝ :=
  if σ = 1 ∨ σ = 30 then 1
  else if σ = 2 ∨ σ = 3 ∨ σ = 5 then -1
  else 0

/-- Somme partielle de la série alternée `∑_{u=0}^w (-1)^u / a_u`. -/
def altChebSum (w : ℕ) : ℝ :=
  ∑ u ∈ Finset.range (w + 1), ((-1 : ℝ) ^ u) / a_tcheb u

/-- Somme partielle par blocs complets de 16 termes : `S_K = ∑_{u=0}^{16K+15} (-1)^u / a_u`. -/
def blockChebSum (K : ℕ) : ℝ :=
  altChebSum (16 * K + 15)

/-- Constante limite `A` définie dans le Lemme II.4 (Équation II.24). -/
def constA : ℝ :=
  Real.log ((2 ^ ((1 : ℝ) / 2) * 3 ^ ((1 : ℝ) / 3) * 5 ^ ((1 : ℝ) / 5)) / (30 ^ ((1 : ℝ) / 30)))

/-! ### 2. Propriétés élémentaires de la suite `(a_u)` et des poids `signTcheb` -/

lemma b_tcheb_pos (r : Fin 16) : 0 < b_tcheb r := by
  fin_cases r <;> decide

lemma b_tcheb_le_30 (r : Fin 16) : b_tcheb r ≤ 30 := by
  fin_cases r <;> decide

lemma b_tcheb_strictMono : StrictMono b_tcheb := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [b_tcheb]

lemma a_tcheb_zero : a_tcheb 0 = 1 := by
  simp [a_tcheb, b_tcheb]

lemma a_tcheb_one : a_tcheb 1 = 6 := by
  simp [a_tcheb, b_tcheb]

lemma a_tcheb_pos (u : ℕ) : 0 < a_tcheb u := by
  unfold a_tcheb
  dsimp only
  have h : 0 < b_tcheb ⟨u % 16, Nat.mod_lt u (by decide)⟩ := b_tcheb_pos _
  exact Nat.cast_pos.mpr (by omega)

lemma a_tcheb_strictMono : StrictMono a_tcheb := by
  intro u v huv
  unfold a_tcheb
  dsimp only
  apply Nat.cast_lt.mpr
  set ru : Fin 16 := ⟨u % 16, Nat.mod_lt u (by decide)⟩
  set rv : Fin 16 := ⟨v % 16, Nat.mod_lt v (by decide)⟩
  have hru_pos : 0 < b_tcheb ru := b_tcheb_pos ru
  have hru_le : b_tcheb ru ≤ 30 := b_tcheb_le_30 ru
  have hrv_pos : 0 < b_tcheb rv := b_tcheb_pos rv
  have hrv_le : b_tcheb rv ≤ 30 := b_tcheb_le_30 rv
  by_cases hk : u / 16 = v / 16
  · have hmod : u % 16 < v % 16 := by omega
    have hb : b_tcheb ru < b_tcheb rv := b_tcheb_strictMono hmod
    omega
  · have hk_lt : u / 16 < v / 16 := by omega
    omega

lemma a_tcheb_le_of_le {u v : ℕ} (huv : u ≤ v) : a_tcheb u ≤ a_tcheb v :=
  a_tcheb_strictMono.monotone huv

lemma sum_sign_div_sigma_eq_zero :
    ∑ σ ∈ sigmaSupport, signTcheb σ / (σ : ℝ) = 0 := by
  simp only [sigmaSupport, signTcheb]
  norm_num

lemma sum_sign_log_eq_constA :
    ∑ σ ∈ sigmaSupport, signTcheb σ * ((1 / (σ : ℝ)) * Real.log (1 / (σ : ℝ))) = constA := by
  simp only [sigmaSupport, signTcheb, constA]
  norm_num [one_div, Real.log_inv]
  have h1 : (2 : ℝ) ^ ((1 : ℝ) / 2) * 3 ^ ((1 : ℝ) / 3) * 5 ^ ((1 : ℝ) / 5) > 0 := by
    positivity
  have h2 : (30 : ℝ) ^ ((1 : ℝ) / 30) > 0 := by
    positivity
  rw [Real.log_div (ne_of_gt h1) (ne_of_gt h2)]
  rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_rpow (by norm_num), Real.log_rpow (by norm_num),
      Real.log_rpow (by norm_num), Real.log_rpow (by norm_num)]
  ring

/-! ### 3. Propriétés de la somme alternée partielle et de `q_w` -/

/-- Queue alternée `q_w = ∑_{u=1}^w (-1)^{u+1} / a_u`, vérifiant `altChebSum w = 1 - q_w`. -/
def qCheb (w : ℕ) : ℝ :=
  ∑ u ∈ Finset.Icc 1 w, ((-1 : ℝ) ^ (u + 1)) / a_tcheb u

lemma altChebSum_eq_one_sub_qCheb (w : ℕ) :
    altChebSum w = 1 - qCheb w := by
  unfold altChebSum qCheb
  rw [Finset.sum_range_succ']
  simp only [pow_zero, a_tcheb_zero, div_one]
  have hsum :
      ∑ k ∈ Finset.range w, ((-1 : ℝ) ^ (k + 1)) / a_tcheb (k + 1) =
        - ∑ u ∈ Finset.Icc 1 w, ((-1 : ℝ) ^ (u + 1)) / a_tcheb u := by
    rw [← Finset.sum_neg_distrib]
    symm
    refine Finset.sum_bij (fun u _ => u - 1) ?_ ?_ ?_ ?_
    · intro u hu
      rw [Finset.mem_Icc] at hu
      rw [Finset.mem_range]
      omega
    · intro u₁ hu₁ u₂ hu₂ h
      rw [Finset.mem_Icc] at hu₁ hu₂
      omega
    · intro k hk
      rw [Finset.mem_range] at hk
      refine ⟨k + 1, ?_, by omega⟩
      rw [Finset.mem_Icc]
      omega
    · intro u hu
      rw [Finset.mem_Icc] at hu
      have hu1 : u - 1 + 1 = u := by omega
      rw [hu1]
      ring
  rw [hsum]
  ring

lemma qCheb_zero : qCheb 0 = 0 := by
  simp [qCheb]

lemma qCheb_succ (w : ℕ) :
    qCheb (w + 1) = qCheb w + ((-1 : ℝ) ^ (w + 2)) / a_tcheb (w + 1) := by
  unfold qCheb
  rw [Finset.sum_Icc_succ_top (by omega)]

lemma qCheb_bounds (w : ℕ) : 0 ≤ qCheb w ∧ qCheb w ≤ 1 / 6 := by
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    rcases w with _ | _ | w
    · simp [qCheb_zero]
    · simp [qCheb, a_tcheb_one]
    · have ihw := ih w (by omega)
      have h1 : qCheb (w + 2) = qCheb w + ((-1 : ℝ) ^ (w + 2)) / a_tcheb (w + 1) +
          ((-1 : ℝ) ^ (w + 3)) / a_tcheb (w + 2) := by
        rw [qCheb_succ (w + 1), qCheb_succ w]
      have ha1_pos : 0 < a_tcheb (w + 1) := a_tcheb_pos (w + 1)
      have ha2_pos : 0 < a_tcheb (w + 2) := a_tcheb_pos (w + 2)
      have ha_lt : a_tcheb (w + 1) < a_tcheb (w + 2) := a_tcheb_strictMono (by omega)
      have hinv_lt : 1 / a_tcheb (w + 2) < 1 / a_tcheb (w + 1) :=
        one_div_lt_one_div_of_lt ha1_pos ha_lt
      have hinv1_pos : 0 < 1 / a_tcheb (w + 1) := one_div_pos.mpr ha1_pos
      have hinv2_pos : 0 < 1 / a_tcheb (w + 2) := one_div_pos.mpr ha2_pos
      rcases Nat.even_or_odd w with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have hp1 : (-1 : ℝ) ^ (k + k + 2) = 1 := by
          rw [show k + k + 2 = 2 * (k + 1) by ring, pow_mul]
          norm_num
        have hp2 : (-1 : ℝ) ^ (k + k + 3) = -1 := by
          rw [show k + k + 3 = 2 * (k + 1) + 1 by ring, pow_add, pow_mul]
          norm_num
        rw [h1, hp1, hp2]
        constructor
        · have hneg1 : (-1 : ℝ) / a_tcheb (k + k + 2) =
              -(1 / a_tcheb (k + k + 2)) := by ring
          linarith [ihw.1, hinv_lt, hneg1]
        · have ihw1 := ih (k + k + 1) (by omega)
          have hstep : qCheb (k + k + 1) =
              qCheb (k + k) + 1 / a_tcheb (k + k + 1) := by
            rw [qCheb_succ (k + k), hp1]
          have hneg1 : (-1 : ℝ) / a_tcheb (k + k + 2) =
              -(1 / a_tcheb (k + k + 2)) := by ring
          linarith [ihw1.2, hinv2_pos, hstep, hneg1]
      · have hp1 : (-1 : ℝ) ^ (2 * k + 1 + 2) = -1 := by
          rw [show 2 * k + 1 + 2 = 2 * (k + 1) + 1 by ring, pow_add, pow_mul]
          norm_num
        have hp2 : (-1 : ℝ) ^ (2 * k + 1 + 3) = 1 := by
          rw [show 2 * k + 1 + 3 = 2 * (k + 2) by ring, pow_mul]
          norm_num
        rw [h1, hp1, hp2]
        constructor
        · have ihw1 := ih (2 * k + 1 + 1) (by omega)
          have hstep : qCheb (2 * k + 1 + 1) =
              qCheb (2 * k + 1) + (-1 : ℝ) / a_tcheb (2 * k + 1 + 1) := by
            rw [qCheb_succ (2 * k + 1), hp1]
          linarith [ihw1.1, hinv2_pos, hstep]
        · have hneg1 : (-1 : ℝ) / a_tcheb (2 * k + 1 + 1) =
              -(1 / a_tcheb (2 * k + 1 + 1)) := by ring
          linarith [ihw.2, hinv_lt, hneg1]

lemma altChebSum_ge_five_sixths (w : ℕ) : (5 : ℝ) / 6 ≤ altChebSum w := by
  rw [altChebSum_eq_one_sub_qCheb]
  linarith [(qCheb_bounds w).2]

lemma altChebSum_le_one (w : ℕ) : altChebSum w ≤ 1 := by
  rw [altChebSum_eq_one_sub_qCheb]
  linarith [(qCheb_bounds w).1]

lemma altChebSum_pos (w : ℕ) : 0 < altChebSum w := by
  linarith [altChebSum_ge_five_sixths w]

lemma constA_pos : 0 < constA := by
  unfold constA
  apply Real.log_pos
  rw [one_lt_div (by positivity)]
  have h30 : (30 : ℝ) ^ ((1 : ℝ) / 30) < 2 ^ ((1 : ℝ) / 2) := by
    rw [← Real.rpow_lt_rpow_iff (by positivity) (by positivity) (by norm_num : (0 : ℝ) < 30)]
    rw [← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]
    norm_num
  have h3 : (1 : ℝ) ≤ 3 ^ ((1 : ℝ) / 3) := Real.one_le_rpow (by norm_num) (by norm_num)
  have h5 : (1 : ℝ) ≤ 5 ^ ((1 : ℝ) / 5) := Real.one_le_rpow (by norm_num) (by norm_num)
  have h2_pos : 0 < (2 : ℝ) ^ ((1 : ℝ) / 2) := by positivity
  have h3_pos : 0 < (3 : ℝ) ^ ((1 : ℝ) / 3) := by positivity
  calc (30 : ℝ) ^ ((1 : ℝ) / 30)
      < (2 : ℝ) ^ ((1 : ℝ) / 2) := h30
    _ = (2 : ℝ) ^ ((1 : ℝ) / 2) * 1 := by ring
    _ ≤ (2 : ℝ) ^ ((1 : ℝ) / 2) * (3 : ℝ) ^ ((1 : ℝ) / 3) :=
        mul_le_mul_of_nonneg_left h3 (le_of_lt h2_pos)
    _ = (2 : ℝ) ^ ((1 : ℝ) / 2) * (3 : ℝ) ^ ((1 : ℝ) / 3) * 1 := by ring
    _ ≤ (2 : ℝ) ^ ((1 : ℝ) / 2) * (3 : ℝ) ^ ((1 : ℝ) / 3) * (5 : ℝ) ^ ((1 : ℝ) / 5) :=
        mul_le_mul_of_nonneg_left h5 (mul_nonneg (le_of_lt h2_pos) (le_of_lt h3_pos))

/-! ### 4. Lemme II.4 (Structure d'hypothèses analytiques, Pages 24 à 30) -/

/--
**Énoncé analytique du Lemme II.4 (Pages 24 à 30) :**
Regroupe les deux conclusions du Lemme II.4 de l'article :
1. `tendsto_constA` : convergence de `∑_{u=0}^w (-1)^u / a_u` vers `A`.
2. `rate_of_convergence` : pour tout `ε > 0`, `((A / S_w) - 1) * a_{w+1}^{1 - ε} → 0`.
-/
structure LemmeII4Hypothesis : Prop where
  tendsto_constA : Tendsto altChebSum atTop (𝓝 constA)
  rate_of_convergence : ∀ (ε : ℝ), 0 < ε →
    Tendsto (fun w : ℕ => (constA / altChebSum w - 1) * (a_tcheb (w + 1)) ^ (1 - ε))
      atTop (𝓝 0)

/-! ### 5. Proposition II.4 (Pages 24, 30 et 31) -/

/-- Définition de `Term_2(σ, x, a) = (x / (σ * a)) * ln(1 / (σ * a))` (Page 18). -/
def term2 (σ : ℕ) (x a : ℝ) : ℝ :=
  (x / ((σ : ℝ) * a)) * Real.log (1 / ((σ : ℝ) * a))

/--
Somme multiple correspondant à `Term_2` (uniformisée pour `k ∈ {1, ..., n}`) :
`x * (∑_{k=1}^n (∑_{u=1}^w (-1)^{u+1} / a_u)^{k-1}) * constA`.
-/
def multiSumTerm2 (n w : ℕ) (x : ℝ) : ℝ :=
  let q_w := qCheb w
  x * (∑ k ∈ Finset.Icc 1 n, q_w ^ (k - 1)) * constA

lemma multiSumTerm2_eq_geom (n w : ℕ) (x : ℝ) :
    multiSumTerm2 n w x =
      x * ((1 - (qCheb w) ^ n) / altChebSum w) * constA := by
  unfold multiSumTerm2
  dsimp only
  have hsum : ∑ k ∈ Finset.Icc 1 n, (qCheb w) ^ (k - 1) =
      ∑ k ∈ Finset.range n, (qCheb w) ^ k := by
    refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_Icc] at hk
      rw [Finset.mem_range]
      omega
    · intro k₁ hk₁ k₂ hk₂ h
      rw [Finset.mem_Icc] at hk₁ hk₂
      omega
    · intro m hm
      rw [Finset.mem_range] at hm
      refine ⟨m + 1, ?_, by omega⟩
      rw [Finset.mem_Icc]
      omega
    · intro k _
      rfl
  rw [hsum]
  have hne : qCheb w ≠ 1 := by
    linarith [(qCheb_bounds w).2]
  rw [geom_sum_eq hne]
  have hsub : qCheb w - 1 = -altChebSum w := by
    rw [altChebSum_eq_one_sub_qCheb]
    ring
  rw [hsub]
  have hpos : altChebSum w ≠ 0 := ne_of_gt (altChebSum_pos w)
  congr 1
  field_simp [hpos]
  ring

lemma multiSumTerm2_sub_x (n w : ℕ) (x : ℝ) :
    multiSumTerm2 n w x - x =
      (constA / altChebSum w - 1) * x -
        (((qCheb w) ^ n) / altChebSum w) * constA * x := by
  rw [multiSumTerm2_eq_geom]
  have hpos : altChebSum w ≠ 0 := ne_of_gt (altChebSum_pos w)
  field_simp [hpos]
  ring

/--
**Proposition II.4 (1ère partie — Convergence uniforme vers `x`) :**
Sous le Lemme II.4, pour tout `x : ℝ`, la double suite `multiSumTerm2 n w x` converge vers `x`
lorsque `(n, w) → (∞, ∞)`.
-/
theorem proposition_II_4_tendsto (hL : LemmeII4Hypothesis) (x : ℝ) :
    Tendsto (fun p : ℕ × ℕ => multiSumTerm2 p.1 p.2 x) (atTop ×ˢ atTop) (𝓝 x) := by
  have h_eq : (fun p : ℕ × ℕ => multiSumTerm2 p.1 p.2 x) =
      (fun p : ℕ × ℕ =>
        x * ((1 - (qCheb p.2) ^ p.1) / altChebSum p.2) * constA) := by
    ext p
    exact multiSumTerm2_eq_geom p.1 p.2 x
  rw [h_eq]
  have hq_tendsto : Tendsto (fun p : ℕ × ℕ => (qCheb p.2) ^ p.1) (atTop ×ˢ atTop) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (g := fun p : ℕ × ℕ => ((1 : ℝ) / 6) ^ p.1)
      (fun _ => norm_nonneg _) ?_ ?_
    · intro p
      rw [Real.norm_eq_abs, abs_pow, abs_of_nonneg (qCheb_bounds p.2).1]
      exact pow_le_pow_left₀ (qCheb_bounds p.2).1 (qCheb_bounds p.2).2 p.1
    · have hpow : Tendsto (fun n : ℕ => ((1 : ℝ) / 6) ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      exact hpow.comp tendsto_fst
  have hnum : Tendsto (fun p : ℕ × ℕ => 1 - (qCheb p.2) ^ p.1) (atTop ×ˢ atTop) (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hq_tendsto
  have hden : Tendsto (fun p : ℕ × ℕ => altChebSum p.2) (atTop ×ˢ atTop) (𝓝 constA) :=
    hL.tendsto_constA.comp tendsto_snd
  have hquot : Tendsto (fun p : ℕ × ℕ => (1 - (qCheb p.2) ^ p.1) / altChebSum p.2)
      (atTop ×ˢ atTop) (𝓝 (1 / constA)) :=
    hnum.div hden (ne_of_gt constA_pos)
  have hprod : Tendsto (fun p : ℕ × ℕ =>
      x * ((1 - (qCheb p.2) ^ p.1) / altChebSum p.2) * constA)
      (atTop ×ˢ atTop) (𝓝 (x * (1 / constA) * constA)) :=
    (tendsto_const_nhds.mul hquot).mul tendsto_const_nhds
  have hlim : x * (1 / constA) * constA = x := by
    have hA : constA ≠ 0 := ne_of_gt constA_pos
    field_simp [hA]
  rwa [hlim] at hprod

/--
**Proposition II.4 (2ème partie — Estimation quantitative de l'écart à `x`) :**
Sous le Lemme II.4, pour tout réel `ε ∈ ]0, 1[`, il existe une constante `c_ε > 0` telle que,
pour tous réels `x > 0`, `C > 0` et tous entiers `w, n` vérifiant `a_w > C * x` et
`n ≥ ⌊ln(C * x) / ln(a_1)⌋`, on ait :
`|multiSumTerm2 n w x - x| ≤ c_ε * C^(ε - 1) * x^ε + (36 / 5) * (A / C)`.
-/
theorem proposition_II_4_bound (hL : LemmeII4Hypothesis)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ c_ε : ℝ, 0 < c_ε ∧ ∀ (x C : ℝ) (w n : ℕ),
      0 < x → 0 < C →
      C * x < a_tcheb w →
      (Int.floor (Real.log (C * x) / Real.log (a_tcheb 1)) : ℝ) ≤ (n : ℝ) →
      |multiSumTerm2 n w x - x| ≤
        c_ε * C ^ (ε - 1) * x ^ ε + (36 / 5) * (constA / C) := by
  let f : ℕ → ℝ := fun w => |(constA / altChebSum w - 1) * (a_tcheb (w + 1)) ^ (1 - ε)|
  have hf_tendsto : Tendsto f atTop (𝓝 0) :=
    (hL.rate_of_convergence ε hε0).abs
  have hf_bdd : BddAbove (Set.range f) := hf_tendsto.bddAbove_range
  rcases hf_bdd with ⟨M, hM⟩
  refine ⟨max M 1, by positivity, ?_⟩
  intro x C w n hx hC hCx_lt hn_ge
  have hfw : f w ≤ max M 1 := le_trans (hM ⟨w, rfl⟩) (le_max_left M 1)
  have hdecomp := multiSumTerm2_sub_x n w x
  have htri : |multiSumTerm2 n w x - x| ≤
      |(constA / altChebSum w - 1) * x| +
        |(((qCheb w) ^ n) / altChebSum w) * constA * x| := by
    rw [hdecomp]
    exact abs_sub _ _
  -- Majoration du premier terme
  have haw1_pos : 0 < a_tcheb (w + 1) := a_tcheb_pos (w + 1)
  have haw_lt_aw1 : a_tcheb w < a_tcheb (w + 1) := a_tcheb_strictMono (by omega)
  have hCx_lt_aw1 : C * x < a_tcheb (w + 1) := lt_trans hCx_lt haw_lt_aw1
  have hrpow_pos : 0 < (a_tcheb (w + 1)) ^ (1 - ε) := Real.rpow_pos_of_pos haw1_pos (1 - ε)
  have habs_coeff : |constA / altChebSum w - 1| ≤
      (max M 1) * (a_tcheb (w + 1)) ^ (ε - 1) := by
    have h1 : |constA / altChebSum w - 1| * (a_tcheb (w + 1)) ^ (1 - ε) ≤ max M 1 := by
      simpa [f, abs_mul, abs_of_pos hrpow_pos] using hfw
    have h2 : |constA / altChebSum w - 1| ≤
        (max M 1) / (a_tcheb (w + 1)) ^ (1 - ε) :=
      (le_div_iff₀ hrpow_pos).mpr h1
    have h3 : ((a_tcheb (w + 1)) ^ (1 - ε))⁻¹ = (a_tcheb (w + 1)) ^ (ε - 1) := by
      rw [← Real.rpow_neg (le_of_lt haw1_pos)]
      ring_nf
    simpa [div_eq_mul_inv, h3] using h2
  have hrpow_mono : (a_tcheb (w + 1)) ^ (ε - 1) ≤ (C * x) ^ (ε - 1) :=
    Real.rpow_le_rpow_of_nonpos (mul_pos hC hx) (le_of_lt hCx_lt_aw1) (by linarith)
  have hterm1 : |(constA / altChebSum w - 1) * x| ≤
      (max M 1) * C ^ (ε - 1) * x ^ ε := by
    rw [abs_mul, abs_of_pos hx]
    calc |constA / altChebSum w - 1| * x
        ≤ ((max M 1) * (a_tcheb (w + 1)) ^ (ε - 1)) * x :=
          mul_le_mul_of_nonneg_right habs_coeff (le_of_lt hx)
      _ ≤ ((max M 1) * (C * x) ^ (ε - 1)) * x :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hrpow_mono (by positivity)) (le_of_lt hx)
      _ = (max M 1) * (C ^ (ε - 1) * x ^ (ε - 1)) * x := by
          rw [Real.mul_rpow (le_of_lt hC) (le_of_lt hx)]
      _ = (max M 1) * C ^ (ε - 1) * (x ^ (ε - 1) * x ^ (1 : ℝ)) := by
          rw [Real.rpow_one]
          ring
      _ = (max M 1) * C ^ (ε - 1) * x ^ ε := by
          rw [← Real.rpow_add hx]
          ring_nf
  -- Majoration du second terme
  have hq_nonneg : 0 ≤ qCheb w := (qCheb_bounds w).1
  have hq_le : qCheb w ≤ 1 / 6 := (qCheb_bounds w).2
  have hS_ge : (5 : ℝ) / 6 ≤ altChebSum w := altChebSum_ge_five_sixths w
  have hS_pos : 0 < altChebSum w := altChebSum_pos w
  have hqn_le_six : (qCheb w) ^ n ≤ 6 / (C * x) := by
    have hlog6_pos : 0 < Real.log 6 := Real.log_pos (by norm_num)
    have hn_ge' : (Int.floor (Real.log (C * x) / Real.log 6) : ℝ) ≤ (n : ℝ) := by
      simpa [a_tcheb_one] using hn_ge
    have hfloor_gt : Real.log (C * x) / Real.log 6 - 1 < (n : ℝ) := by
      have h1 : Real.log (C * x) / Real.log 6 - 1 <
          (Int.floor (Real.log (C * x) / Real.log 6) : ℝ) :=
        Int.sub_one_lt_floor _
      linarith
    have hlog_bound : Real.log (C * x) ≤ ((n : ℝ) + 1) * Real.log 6 := by
      have h2 : Real.log (C * x) / Real.log 6 ≤ (n : ℝ) + 1 := by linarith
      exact (div_le_iff₀ hlog6_pos).mp h2
    have hCx_le_pow : C * x ≤ (6 : ℝ) ^ ((n : ℝ) + 1) := by
      rw [← Real.exp_log (mul_pos hC hx)]
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 6)]
      exact Real.exp_le_exp.mpr (by linarith)
    have hpow_eq : (6 : ℝ) ^ ((n : ℝ) + 1) = (6 : ℝ) ^ n * 6 := by
      rw [Real.rpow_add (by norm_num), Real.rpow_natCast, Real.rpow_one]
    have hCx_le_6n : C * x ≤ (6 : ℝ) ^ n * 6 := by linarith
    have h6n_pos : 0 < (6 : ℝ) ^ n := by positivity
    calc (qCheb w) ^ n
        ≤ ((1 : ℝ) / 6) ^ n := pow_le_pow_left₀ hq_nonneg hq_le n
      _ = 1 / (6 : ℝ) ^ n := by simp [one_div]
      _ ≤ 6 / (C * x) := by
          rw [div_le_div_iff₀ h6n_pos (mul_pos hC hx)]
          linarith
  have hterm2 : |(((qCheb w) ^ n) / altChebSum w) * constA * x| ≤
      (36 / 5) * (constA / C) := by
    have hnonneg : 0 ≤ (((qCheb w) ^ n) / altChebSum w) * constA * x := by
      have h1 : 0 ≤ (qCheb w) ^ n := pow_nonneg hq_nonneg n
      have h2 : 0 ≤ (qCheb w) ^ n / altChebSum w := div_nonneg h1 (le_of_lt hS_pos)
      exact mul_nonneg (mul_nonneg h2 (le_of_lt constA_pos)) (le_of_lt hx)
    rw [abs_of_nonneg hnonneg]
    have hdiv_le : ((qCheb w) ^ n) / altChebSum w ≤ (6 / (C * x)) / (5 / 6) :=
      div_le_div₀ (by positivity) hqn_le_six (by norm_num) hS_ge
    calc (((qCheb w) ^ n) / altChebSum w) * constA * x
        ≤ ((6 / (C * x)) / (5 / 6)) * constA * x :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hdiv_le (le_of_lt constA_pos)) (le_of_lt hx)
      _ = (36 / 5) * (constA / C) := by
          have hx_ne : x ≠ 0 := ne_of_gt hx
          have hC_ne : C ≠ 0 := ne_of_gt hC
          field_simp [hx_ne, hC_ne]
          ring
  linarith

end RiemannDifferentialPartII

end
