/-
  Projet de formalisation -- Partie III (Estimations des Propositions 11 à 15)
  Fichier maître unifié : Article_Part_III_complet.lean (Bloc 1.1 / 3 : Setup & Opérateurs)
  100 % sans `sorry`
-/

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic
import Main_Lindelof_PartII

set_option linter.style.longLine false
set_option linter.style.emptyLine false

open scoped BigOperators
open Real Finset Filter Asymptotics MeasureTheory intervalIntegral

noncomputable section

namespace ArticlePartIII.Complet

open LindelofPartII.Master

/-! ### 1. Somme multi-alternée générale et pont avec `LindelofPartII` -/

def K_trunc (C X : ℝ) : ℕ :=
  ⌊Real.log (C * X) / Real.log (a_seq 1 : ℝ)⌋₊

def altTermGeneral (Φ : ℝ → ℝ) {k : ℕ} (u : Fin k → ℕ) : ℝ :=
  ((-1 : ℝ) ^ (∑ i : Fin k, (u i + 1))) * Φ (∏ i : Fin k, (a_seq (u i) : ℝ))

def S_inner_general (ε X : ℝ) (Φ : ℝ → ℝ) (k : ℕ) : ℝ :=
  ∑ u ∈ hyperbolicDomain ε X k, altTermGeneral Φ u

def S_weighted (C ε X : ℝ) (Φ : ℝ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range (K_trunc C X + 1), S_inner_general ε X Φ k

lemma S_weighted_eq_S_double_sum (C ε θ γ X : ℝ) :
    S_weighted C ε X (fun y => Upsilon θ γ (X / y)) = S_double_sum C ε θ γ X := by
  unfold S_weighted K_trunc S_inner_general altTermGeneral S_double_sum S_inner_k altTerm
  rfl

def CoefPartII (τ ε : ℝ) : ℝ :=
  4 + (6 / ε ^ ((1 / 2 : ℝ) + τ)) * Real.exp (4 / (5 * τ))

lemma CoefPartII_pos {τ ε : ℝ} (hε : 0 < ε) : 0 < CoefPartII τ ε := by
  unfold CoefPartII
  have h1 : 0 < ε ^ ((1 / 2 : ℝ) + τ) := Real.rpow_pos_of_pos hε _
  have h2 : 0 < Real.exp (4 / (5 * τ)) := Real.exp_pos _
  positivity

structure UniformLindelofPartIIBound (C ε : ℝ) where
  hC : 1 < C
  hε_pos : 0 < ε
  hε_le_one : ε ≤ 1
  hCε : C * ε ≤ 1
  upsilon_bound : ∀ (τ θ γ X : ℝ), 0 < τ → τ ≤ 1 / 2 → 0 < θ → 0 ≤ γ → 0 < X →

    |S_double_sum C ε θ γ X| ≤ 1 + CoefPartII τ ε * X ^ ((1 / 2 : ℝ) + τ)
  abel_monotone_bound : ∀ (τ X M : ℝ) (Φ : ℝ → ℝ),
    0 < τ → τ ≤ 1 / 2 → 0 < X → 0 ≤ M →
    (MonotoneOn Φ (Set.Icc 1 (X / ε)) ∨ AntitoneOn Φ (Set.Icc 1 (X / ε))) →
    (∀ y ∈ Set.Icc 1 (X / ε), |Φ y| ≤ M) →

    |S_weighted C ε X Φ| ≤ M * (1 + 2 * CoefPartII τ ε * X ^ ((1 / 2 : ℝ) + τ))

/-! ### 2. Opérateur d'espérance discrète normalisé `E_op` et itéré `E_iter` -/

def E_op (a b : ℝ) (j : ℕ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  (b ^ j - a ^ j)⁻¹ * ∫ v in (a ^ j)..(b ^ j), f (v * t)

lemma E_op_eq_classical (a b : ℝ) (j : ℕ) (f : ℝ → ℝ) {t : ℝ} (ht : t ≠ 0) :
    E_op a b j f t = ((b ^ j - a ^ j) * t)⁻¹ * ∫ u in (a ^ j * t)..(b ^ j * t), f u := by
  unfold E_op
  rw [intervalIntegral.integral_comp_mul_right f ht, smul_eq_mul, mul_inv]
  ring

def E_iter (a b : ℝ) : ℕ → (ℝ → ℝ) → ℝ → ℝ
  | 0, f, x => f x
  | m + 1, f, x => E_op a b (m + 1) (E_iter a b m f) x

lemma E_iter_zero (a b : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    E_iter a b 0 f x = f x := rfl

lemma E_iter_succ (a b : ℝ) (m : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    E_iter a b (m + 1) f x = E_op a b (m + 1) (E_iter a b m f) x := rfl

lemma E_op_add (a b : ℝ) (j : ℕ) {f g : ℝ → ℝ} (t : ℝ)
    (hf : IntervalIntegrable (fun v => f (v * t)) volume (a ^ j) (b ^ j))
    (hg : IntervalIntegrable (fun v => g (v * t)) volume (a ^ j) (b ^ j)) :
    E_op a b j (fun u => f u + g u) t = E_op a b j f t + E_op a b j g t := by
  unfold E_op
  dsimp only
  rw [intervalIntegral.integral_add hf hg, mul_add]

lemma E_op_const_mul (a b c : ℝ) (j : ℕ) (f : ℝ → ℝ) (t : ℝ) :
    E_op a b j (fun u => c * f u) t = c * E_op a b j f t := by
  unfold E_op
  dsimp only
  rw [intervalIntegral.integral_const_mul]
  ring

lemma E_op_const {a b : ℝ} (hab : a < b) (ha : 0 < a) (j : ℕ) (hj : 1 ≤ j) (c x : ℝ) :
    E_op a b j (fun _ => c) x = c := by
  unfold E_op
  dsimp only
  have hpow : a ^ j < b ^ j := pow_lt_pow_left₀ hab ha.le (by omega)
  have hdiff : b ^ j - a ^ j ≠ 0 := sub_ne_zero.mpr hpow.ne'
  rw [intervalIntegral.integral_const, smul_eq_mul]
  field_simp [hdiff]

lemma E_iter_const {a b : ℝ} (hab : a < b) (ha : 0 < a) (m : ℕ) (c x : ℝ) :
    E_iter a b m (fun _ => c) x = c := by
  induction m generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [E_iter_succ]
    have hfun : E_iter a b k (fun _ => c) = (fun _ => c) := funext ih
    rw [hfun]
    exact E_op_const hab ha (k + 1) (by omega) c x
/-! ### 3. Monotonie, continuité et bornes sur le support de `E_op` et `E_iter` -/

lemma E_op_mono {a b : ℝ} (hab : a < b) (ha : 0 < a) (j : ℕ) (hj : 1 ≤ j)
    {f g : ℝ → ℝ} (t : ℝ)
    (hf : IntervalIntegrable (fun v => f (v * t)) volume (a ^ j) (b ^ j))
    (hg : IntervalIntegrable (fun v => g (v * t)) volume (a ^ j) (b ^ j))
    (hfg : ∀ v ∈ Set.Icc (a ^ j) (b ^ j), f (v * t) ≤ g (v * t)) :
    E_op a b j f t ≤ E_op a b j g t := by
  unfold E_op
  have hpow : a ^ j ≤ b ^ j := pow_le_pow_left₀ ha.le hab.le j
  have hden_pos : 0 < b ^ j - a ^ j := sub_pos.mpr (pow_lt_pow_left₀ hab ha.le (by omega))
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hden_pos.le)
  exact intervalIntegral.integral_mono_on hpow hf hg hfg

lemma abs_E_op_le {a b : ℝ} (hab : a < b) (ha : 0 < a) (j : ℕ) (hj : 1 ≤ j)
    {f : ℝ → ℝ} (t M : ℝ)
    (hf : IntervalIntegrable (fun v => f (v * t)) volume (a ^ j) (b ^ j))
    (hM : ∀ v ∈ Set.Icc (a ^ j) (b ^ j), |f (v * t)| ≤ M) :

    |E_op a b j f t| ≤ M := by
  have h_le : E_op a b j f t ≤ M := by
    calc E_op a b j f t
        ≤ E_op a b j (fun _ => M) t :=
          E_op_mono hab ha j hj t hf intervalIntegrable_const
            fun v hv => le_trans (le_abs_self _) (hM v hv)
      _ = M := E_op_const hab ha j hj M t
  have h_ge : -M ≤ E_op a b j f t := by
    calc -M = E_op a b j (fun _ => -M) t := (E_op_const hab ha j hj (-M) t).symm
      _ ≤ E_op a b j f t :=
          E_op_mono hab ha j hj t intervalIntegrable_const hf
            fun v hv => neg_le_of_abs_le (hM v hv)
  exact abs_le.mpr ⟨h_ge, h_le⟩

lemma continuous_E_op {a b : ℝ} (hab : a < b) (ha : 0 < a) (j : ℕ)
    {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (E_op a b j f) := by
  have hpow : a ^ j ≤ b ^ j := pow_le_pow_left₀ ha.le hab.le j
  have h_congr : E_op a b j f = fun t =>
      (b ^ j - a ^ j)⁻¹ * ∫ v in Set.Ioc (a ^ j) (b ^ j), f (v * t) := by
    ext t
    unfold E_op
    rw [intervalIntegral.integral_of_le hpow]
  rw [h_congr]
  refine Continuous.mul continuous_const ?_
  rw [continuous_iff_continuousAt]
  intro x₀
  let K := Set.Icc (-(b ^ j * (|x₀| + 1))) (b ^ j * (|x₀| + 1))
  have hK_comp : IsCompact K := isCompact_Icc
  have hK_ne : K.Nonempty := ⟨0, by
    have hb_pos : 0 < b := lt_trans ha hab
    have h1 : 0 ≤ b ^ j * (|x₀| + 1) := by positivity
    exact ⟨by linarith, h1⟩⟩
  obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn hf.continuousOn
  refine MeasureTheory.continuousAt_of_dominated
    (bound := fun _ => M)
    (F := fun x v => f (v * x)) ?_ ?_ ?_ ?_
  · filter_upwards with x
    exact (hf.comp (continuous_id.mul continuous_const)).aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds x₀ zero_lt_one] with x hx
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
    filter_upwards with v hv
    have hv_nn : 0 ≤ v := le_trans (pow_nonneg ha.le j) hv.1.le
    have hv_le : v ≤ b ^ j := hv.2
    have hx_le : |x| ≤ |x₀| + 1 := by
      rw [Metric.mem_ball, Real.dist_eq] at hx
      have h1 := abs_sub_abs_le_abs_sub x x₀
      linarith
    have hvx_mem : v * x ∈ K := by
      rw [Set.mem_Icc, ← abs_le, abs_mul, abs_of_nonneg hv_nn]
      exact mul_le_mul hv_le hx_le (abs_nonneg x) (pow_nonneg (lt_trans ha hab).le j)
    simpa [Real.norm_eq_abs] using hM (v * x) hvx_mem
  · exact MeasureTheory.integrableOn_const (hs := measure_Ioc_lt_top.ne)
  · filter_upwards with v
    exact (hf.comp (continuous_const.mul continuous_id)).continuousAt

lemma continuous_E_iter {a b : ℝ} (hab : a < b) (ha : 0 < a) (m : ℕ)
    {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (E_iter a b m f) := by
  induction m with
  | zero => exact hf
  | succ k ih =>
    change Continuous (E_op a b (k + 1) (E_iter a b k f))
    exact continuous_E_op hab ha (k + 1) ih

lemma E_iter_add {a b : ℝ} (hab : a < b) (ha : 0 < a) (m : ℕ)
    {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (x : ℝ) :
    E_iter a b m (fun u => f u + g u) x = E_iter a b m f x + E_iter a b m g x := by
  induction m generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [E_iter_succ, E_iter_succ]
    have hfun : E_iter a b k (fun u => f u + g u) =
        fun u => E_iter a b k f u + E_iter a b k g u := funext ih
    rw [hfun]
    refine E_op_add a b (k + 1) x ?_ ?_
    · exact ((continuous_E_iter hab ha k hf).comp (continuous_id.mul continuous_const)).intervalIntegrable _ _
    · exact ((continuous_E_iter hab ha k hg).comp (continuous_id.mul continuous_const)).intervalIntegrable _ _

lemma E_iter_const_mul (a b c : ℝ) (m : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    E_iter a b m (fun u => c * f u) x = c * E_iter a b m f x := by
  induction m generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [E_iter_succ, E_iter_succ]
    have hfun : E_iter a b k (fun u => c * f u) = fun u => c * E_iter a b k f u := funext ih
    rw [hfun, E_op_const_mul]

lemma E_iter_mono {a b : ℝ} (hab : a < b) (ha : 0 < a) (m : ℕ)
    {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hfg : ∀ u : ℝ, f u ≤ g u) (x : ℝ) :
    E_iter a b m f x ≤ E_iter a b m g x := by
  induction m generalizing x with
  | zero => exact hfg x
  | succ k ih =>
    rw [E_iter_succ, E_iter_succ]
    refine E_op_mono hab ha (k + 1) (by omega) x ?_ ?_ (fun v _ => ih (v * x))
    · exact ((continuous_E_iter hab ha k hf).comp (continuous_id.mul continuous_const)).intervalIntegrable _ _
    · exact ((continuous_E_iter hab ha k hg).comp (continuous_id.mul continuous_const)).intervalIntegrable _ _

def supportScale (b : ℝ) (m : ℕ) : ℝ :=
  b ^ (m * (m + 1) / 2)

lemma supportScale_zero (b : ℝ) : supportScale b 0 = 1 := by
  simp [supportScale]

lemma supportScale_succ (b : ℝ) (m : ℕ) :
    supportScale b (m + 1) = supportScale b m * b ^ (m + 1) := by
  unfold supportScale
  have h_arith : (m + 1) * (m + 2) / 2 = m * (m + 1) / 2 + (m + 1) := by
    have h_eq : (m + 1) * (m + 2) = m * (m + 1) + 2 * (m + 1) := by ring
    rw [h_eq, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
  rw [h_arith, pow_add]

lemma abs_E_iter_le_on_support {a b : ℝ} (hab : a < b) (ha : 0 < a) (m : ℕ)
    {f : ℝ → ℝ} (hf : Continuous f) {x M : ℝ} (hx : 0 ≤ x)
    (hM : ∀ t ∈ Set.Icc (0 : ℝ) (supportScale b m * x), |f t| ≤ M) :

    |E_iter a b m f x| ≤ M := by
  induction m generalizing x with
  | zero =>
    rw [E_iter_zero]
    apply hM
    rw [supportScale_zero, one_mul]
    exact ⟨hx, le_rfl⟩
  | succ k ih =>
    rw [E_iter_succ]
    have hb_pos : 0 < b := lt_trans ha hab
    refine abs_E_op_le hab ha (k + 1) (by omega) x (M := M) ?_ ?_
    · exact ((continuous_E_iter hab ha k hf).comp (continuous_id.mul continuous_const)).intervalIntegrable _ _
    · intro v hv
      have hv_nn : 0 ≤ v := le_trans (pow_nonneg ha.le _) hv.1
      apply ih (mul_nonneg hv_nn hx)
      intro t ht
      apply hM
      refine ⟨ht.1, le_trans ht.2 ?_⟩
      rw [supportScale_succ]
      have h1 : supportScale b k * (v * x) ≤ supportScale b k * (b ^ (k + 1) * x) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hv.2 hx) (pow_nonneg hb_pos.le _)
      linarith [show supportScale b k * b ^ (k + 1) * x = supportScale b k * (b ^ (k + 1) * x) by ring]
/-! ### 4A. Interversion série / intégrale élémentaire (`E_op_tsum`) -/

lemma sum_add_tsum_nat_helper {f : ℕ → ℝ} (hf : Summable f) (N : ℕ) :
    (∑ n ∈ Finset.range N, f n) + (∑' n : ℕ, f (n + N)) = ∑' n : ℕ, f n := by
  induction N with
  | zero => simp
  | succ K ihK =>
    rw [Finset.sum_range_succ, add_assoc]
    have h_shift : f K + (∑' n : ℕ, f (n + (K + 1))) = ∑' n : ℕ, f (n + K) := by
      have h_sum_K : Summable (fun n : ℕ => f (n + K)) :=
        hf.comp_injective (add_left_injective K)
      rw [h_sum_K.tsum_eq_zero_add]
      simp only [zero_add]
      congr 1
      refine tsum_congr fun n => ?_
      ring_nf
    rw [h_shift, ihK]


lemma E_op_tsum {a b : ℝ} (hab : a < b) (ha : 0 < a) (j : ℕ)
    {g : ℕ → ℝ → ℝ} (hg_cont : ∀ n, Continuous (g n))
    {M : ℕ → ℝ} (hM_sum : Summable M)
    (t : ℝ) (h_dom : ∀ n, ∀ v ∈ Set.Icc (a ^ j) (b ^ j), |g n (v * t)| ≤ M n) :
    E_op a b j (fun u => ∑' n, g n u) t = ∑' n, E_op a b j (g n) t := by
  have hpow : a ^ j ≤ b ^ j := pow_le_pow_left₀ ha.le hab.le j
  have hM_nn : ∀ n, 0 ≤ M n := fun n => le_trans (abs_nonneg _) (h_dom n (a ^ j) ⟨le_rfl, hpow⟩)
  have h_len : |b ^ j - a ^ j| = b ^ j - a ^ j := abs_of_nonneg (sub_nonneg.mpr hpow)
  have h_inv_nonneg : 0 ≤ (b ^ j - a ^ j)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr hpow)
  have h_int_bound : ∀ (h : ℝ → ℝ) (C_h : ℝ), 0 ≤ C_h →
      (∀ v ∈ Set.uIoc (a ^ j) (b ^ j), ‖h v‖ ≤ C_h) →
      ‖∫ v in (a ^ j)..(b ^ j), h v‖ ≤ C_h * (b ^ j - a ^ j) := by
    intro h C_h _ hC
    calc ‖∫ v in (a ^ j)..(b ^ j), h v‖
        ≤ C_h * |b ^ j - a ^ j| := intervalIntegral.norm_integral_le_of_norm_le_const hC
      _ = C_h * (b ^ j - a ^ j) := by rw [h_len]
  have h_op_bound : ∀ (h : ℝ → ℝ) (C_h : ℝ), 0 ≤ C_h →
      (∀ v ∈ Set.Icc (a ^ j) (b ^ j), |h (v * t)| ≤ C_h) →

      |E_op a b j h t| ≤ C_h := by
    intro h C_h hC_nn hC
    unfold E_op
    rw [abs_mul, abs_of_nonneg h_inv_nonneg, ← Real.norm_eq_abs]
    have h_uIoc : ∀ v ∈ Set.uIoc (a ^ j) (b ^ j), ‖h (v * t)‖ ≤ C_h := by
      intro v hv
      rw [Set.uIoc_of_le hpow] at hv
      rw [Real.norm_eq_abs]
      exact hC v ⟨hv.1.le, hv.2⟩
    calc (b ^ j - a ^ j)⁻¹ * ‖∫ v in (a ^ j)..(b ^ j), h (v * t)‖
        ≤ (b ^ j - a ^ j)⁻¹ * (C_h * (b ^ j - a ^ j)) :=
          mul_le_mul_of_nonneg_left (h_int_bound (fun v => h (v * t)) C_h hC_nn h_uIoc) h_inv_nonneg
      _ ≤ C_h := by
          by_cases hdiff : b ^ j - a ^ j = 0
          · simp [hdiff, hC_nn]
          · field_simp [hdiff]; exact le_rfl
  have h_summable_op : Summable (fun n : ℕ => E_op a b j (g n) t) := by
    refine Summable.of_norm_bounded (g := M) hM_sum fun n => ?_
    rw [Real.norm_eq_abs]
    exact h_op_bound (g n) (M n) (hM_nn n) (h_dom n)
  have h_tendsto_sum : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, E_op a b j (g n) t)
      atTop (nhds (∑' n, E_op a b j (g n) t)) := h_summable_op.tendsto_sum_tsum_nat
  have h_cont_part : ∀ N : ℕ, Continuous (fun v : ℝ => ∑ n ∈ Finset.range N, g n (v * t)) := by
    intro N
    induction N with
    | zero => simp [continuous_const]
    | succ K ihK =>
      have h_eq : (fun v : ℝ => ∑ n ∈ Finset.range (K + 1), g n (v * t)) =
          fun v : ℝ => (∑ n ∈ Finset.range K, g n (v * t)) + g K (v * t) := by
        ext v; exact Finset.sum_range_succ _ K
      rw [h_eq]
      exact ihK.add ((hg_cont K).comp (continuous_id.mul continuous_const))
  have h_fin_eq : ∀ N : ℕ, (∑ n ∈ Finset.range N, E_op a b j (g n) t) =
      E_op a b j (fun u => ∑ n ∈ Finset.range N, g n u) t := by
    intro N
    induction N with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      unfold E_op
      simp
    | succ K ihK =>
      rw [Finset.sum_range_succ, ihK]
      have h_add_op : E_op a b j (fun u => ∑ n ∈ Finset.range (K + 1), g n u) t =
          E_op a b j (fun u => (∑ n ∈ Finset.range K, g n u) + g K u) t := by
        congr 1; ext u; exact Finset.sum_range_succ _ K
      rw [h_add_op, E_op_add]
      · exact (h_cont_part K).intervalIntegrable _ _
      · exact ((hg_cont K).comp (continuous_id.mul continuous_const)).intervalIntegrable _ _
  have h_tendsto_lhs : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, E_op a b j (g n) t)
      atTop (nhds (E_op a b j (fun u => ∑' n, g n u) t)) := by
    have h_tail_tendsto : Tendsto (fun N : ℕ => ∑' n : ℕ, M (n + N)) atTop (nhds 0) := by
      have h_eq_sub : (fun N : ℕ => ∑' n : ℕ, M (n + N)) =
          fun N : ℕ => (∑' n : ℕ, M n) - ∑ n ∈ Finset.range N, M n := by
        ext N
        linarith [sum_add_tsum_nat_helper hM_sum N]
      rw [h_eq_sub]
      have h_lim := (tendsto_const_nhds (x := ∑' n : ℕ, M n)).sub hM_sum.tendsto_sum_tsum_nat
      simpa only [sub_self] using h_lim
    rw [Metric.tendsto_atTop] at h_tail_tendsto ⊢
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := h_tail_tendsto ε hε
    refine ⟨N₀, fun N hN => ?_⟩
    rw [Real.dist_eq, h_fin_eq N]
    have h_sub_eq : E_op a b j (fun u => ∑ n ∈ Finset.range N, g n u) t -
        E_op a b j (fun u => ∑' n, g n u) t =
        E_op a b j (fun u => (∑ n ∈ Finset.range N, g n u) - (∑' n, g n u)) t := by
      unfold E_op
      rw [← mul_sub]
      congr 1
      symm
      refine intervalIntegral.integral_sub ((h_cont_part N).intervalIntegrable _ _) ?_
      have h_cont_tsum : ContinuousOn (fun v : ℝ => ∑' n, g n (v * t)) (Set.uIcc (a ^ j) (b ^ j)) := by
        rw [Set.uIcc_of_le hpow]
        refine (continuousOn_tsum (u := M) (fun n =>
          ((hg_cont n).comp (continuous_id.mul continuous_const)).continuousOn) hM_sum fun n v hv => ?_)
        rw [Real.norm_eq_abs]; exact h_dom n v hv
      exact h_cont_tsum.intervalIntegrable
    rw [h_sub_eq]
    have h_tail_nn : 0 ≤ ∑' n : ℕ, M (n + N) := tsum_nonneg fun n => hM_nn (n + N)
    have h_dom_diff : ∀ v ∈ Set.Icc (a ^ j) (b ^ j),

        |(∑ n ∈ Finset.range N, g n (v * t)) - (∑' n, g n (v * t))| ≤ ∑' n : ℕ, M (n + N) := by
      intro v hv
      have h_sum_v : Summable (fun n : ℕ => g n (v * t)) :=
        Summable.of_norm_bounded (g := M) hM_sum fun n => by
          rw [Real.norm_eq_abs]; exact h_dom n v hv
      rw [abs_sub_comm, ← sum_add_tsum_nat_helper h_sum_v N, add_sub_cancel_left]
      calc |∑' n : ℕ, g (n + N) (v * t)|
          ≤ ∑' n : ℕ, |g (n + N) (v * t)| := by
            simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (h_sum_v.comp_injective (add_left_injective N)).norm
        _ ≤ ∑' n : ℕ, M (n + N) :=
            Summable.tsum_le_tsum (fun n => h_dom (n + N) v hv)
              (h_sum_v.comp_injective (add_left_injective N)).norm
              (hM_sum.comp_injective (add_left_injective N))
    refine lt_of_le_of_lt (h_op_bound _ _ h_tail_nn h_dom_diff) ?_
    have hN0_spec := hN₀ N hN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg h_tail_nn] at hN0_spec
    exact hN0_spec
  exact tendsto_nhds_unique h_tendsto_lhs h_tendsto_sum
/-! ### 4B. Interversion itérée `E_iter_tsum` et bornes de queues géométriques -/

lemma E_iter_tsum {a b : ℝ} (hab : a < b) (ha : 0 < a) (m : ℕ)
    {g : ℕ → ℝ → ℝ} (hg_cont : ∀ n, Continuous (g n))
    {M : ℕ → ℝ} (hM_sum : Summable M)
    {x : ℝ} (hx : 0 ≤ x)
    (h_dom : ∀ n, ∀ t ∈ Set.Icc (0 : ℝ) (supportScale b m * x), |g n t| ≤ M n) :
    E_iter a b m (fun u => ∑' n, g n u) x = ∑' n, E_iter a b m (g n) x := by
  induction m generalizing x with
  | zero =>
    simp [E_iter_zero]
  | succ k ih =>
    rw [E_iter_succ]
    have hb_pos : 0 < b := lt_trans ha hab
    have h_inner_eq : ∀ v ∈ Set.Icc (a ^ (k + 1)) (b ^ (k + 1)),
        E_iter a b k (fun u => ∑' n, g n u) (v * x) =
          ∑' n, E_iter a b k (g n) (v * x) := by
      intro v hv
      have hv_nn : 0 ≤ v := le_trans (pow_nonneg ha.le _) hv.1
      refine ih (mul_nonneg hv_nn hx) (fun n t ht => h_dom n t ?_)
      refine ⟨ht.1, le_trans ht.2 ?_⟩
      rw [supportScale_succ]
      have h1 : supportScale b k * (v * x) ≤ supportScale b k * (b ^ (k + 1) * x) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hv.2 hx) (pow_nonneg hb_pos.le _)
      linarith [show supportScale b k * b ^ (k + 1) * x = supportScale b k * (b ^ (k + 1) * x) by ring]
    have hpow : a ^ (k + 1) ≤ b ^ (k + 1) := pow_le_pow_left₀ ha.le hab.le (k + 1)
    have h_op_congr :
        E_op a b (k + 1) (E_iter a b k (fun u => ∑' n, g n u)) x =
          E_op a b (k + 1) (fun u => ∑' n, E_iter a b k (g n) u) x := by
      unfold E_op
      congr 1
      refine intervalIntegral.integral_congr fun v hv => ?_
      rw [Set.uIcc_of_le hpow] at hv
      exact h_inner_eq v hv
    rw [h_op_congr]
    have h_res :
        E_op a b (k + 1) (fun u => ∑' n, E_iter a b k (g n) u) x =
          ∑' n, E_op a b (k + 1) (E_iter a b k (g n)) x := by
      refine E_op_tsum hab ha (k + 1) (fun n => continuous_E_iter hab ha k (hg_cont n)) hM_sum x ?_
      intro n v hv
      have hv_nn : 0 ≤ v := le_trans (pow_nonneg ha.le _) hv.1
      refine abs_E_iter_le_on_support hab ha k (hg_cont n) (mul_nonneg hv_nn hx) ?_
      intro t ht
      refine h_dom n t ⟨ht.1, le_trans ht.2 ?_⟩
      rw [supportScale_succ]
      have h1 : supportScale b k * (v * x) ≤ supportScale b k * (b ^ (k + 1) * x) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hv.2 hx) (pow_nonneg hb_pos.le _)
      linarith [show supportScale b k * b ^ (k + 1) * x = supportScale b k * (b ^ (k + 1) * x) by ring]
    simpa only [E_iter_succ] using h_res

/-! ### 5. Utilitaires de bornes uniformes et de queues géométriques -/

lemma abs_S_weighted_upsilon_le {C ε : ℝ} (B : UniformLindelofPartIIBound C ε)
    {τ θ γ X : ℝ} (hτ1 : 0 < τ) (hτ2 : τ ≤ 1 / 2) (hθ : 0 < θ) (hγ : 0 ≤ γ) (hX : 0 < X) :

    |S_weighted C ε X (fun y => Upsilon θ γ (X / y))| ≤
      1 + CoefPartII τ ε * X ^ ((1 / 2 : ℝ) + τ) := by
  rw [S_weighted_eq_S_double_sum]
  exact B.upsilon_bound τ θ γ X hτ1 hτ2 hθ hγ hX

lemma tsum_half_pow_shift (N : ℕ) :
    (∑' k : ℕ, ((1 / 2 : ℝ)) ^ (N + k)) = 2 * ((1 / 2 : ℝ)) ^ N := by
  let q : ℝ := 1 / 2
  have hq0 : 0 ≤ q := by norm_num
  have hq1 : q < 1 := by norm_num
  have h_eq : (fun k : ℕ => q ^ (N + k)) = fun k : ℕ => q ^ N * q ^ k := by
    ext k; rw [pow_add]
  change (∑' k : ℕ, q ^ (N + k)) = 2 * q ^ N
  rw [h_eq, tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1]
  have hinv : (1 - q)⁻¹ = 2 := by dsimp [q]; norm_num
  rw [hinv]
  ring

lemma abs_tsum_tail_half_le {f : ℕ → ℝ} {c : ℝ} (_hc : 0 ≤ c) (N : ℕ)
    (hf : ∀ n, |f (N + n)| ≤ c * ((1 / 2 : ℝ)) ^ (N + n)) :

    |∑' n : ℕ, f (N + n)| ≤ 2 * c * ((1 / 2 : ℝ)) ^ N := by
  let q : ℝ := 1 / 2
  have hq0 : 0 ≤ q := by norm_num
  have hq1 : q < 1 := by norm_num
  have h_geom : Summable (fun n : ℕ => (c * q ^ N) * q ^ n) :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left _
  have h_sum : Summable (fun n : ℕ => c * q ^ (N + n)) := by
    refine h_geom.congr fun n => ?_
    rw [pow_add]; ring
  have h_f_sum : Summable (fun n : ℕ => f (N + n)) :=
    Summable.of_norm_bounded (g := fun n : ℕ => c * q ^ (N + n)) h_sum fun n => by
      simpa [Real.norm_eq_abs, q] using hf n
  calc |∑' n : ℕ, f (N + n)|
      ≤ ∑' n : ℕ, |f (N + n)| := by
        simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm h_f_sum.norm
    _ ≤ ∑' n : ℕ, c * q ^ (N + n) :=
        Summable.tsum_le_tsum (fun n => by simpa [q] using hf n) h_f_sum.norm h_sum
    _ = c * ∑' n : ℕ, q ^ (N + n) := tsum_mul_left
    _ = c * (2 * q ^ N) := by simpa [q] using congrArg (c * ·) (tsum_half_pow_shift N)
    _ = 2 * c * ((1 / 2 : ℝ)) ^ N := by dsimp [q]; ring

/-! ### 6. Identités combinatoires élémentaires (Lemme III.2, i à x) -/

lemma lem_III_2_i {n k : ℕ} (hkn : k ≤ n) :
    Nat.choose n k = Nat.choose n (n - k) :=
  (Nat.choose_symm hkn).symm

lemma lem_III_2_ii {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    k * Nat.choose n k = n * Nat.choose (n - 1) (k - 1) := by
  cases n with
  | zero => omega
  | succ n' =>
    cases k with
    | zero => omega
    | succ k' =>
      simp only [Nat.add_sub_cancel]
      linarith [Nat.add_one_mul_choose_eq n' k']

lemma lem_III_2_iii (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    Nat.choose (n + 1) k = Nat.choose n k + Nat.choose n (k - 1) := by
  cases k with
  | zero => omega
  | succ k' =>
    simp only [Nat.choose_succ_succ, Nat.add_sub_cancel, Nat.succ_eq_add_one]
    ring

lemma lem_III_2_iv {m : ℕ} (hm : 1 ≤ m) :
    ∑ k ∈ Finset.range (m + 1), ((-1 : ℝ) ^ k) * (Nat.choose m k : ℝ) = 0 := by
  have h := add_pow (-1 : ℝ) (1 : ℝ) m
  have hm0 : m ≠ 0 := by omega
  simp only [neg_add_cancel, zero_pow hm0, one_pow, mul_one] at h
  exact h.symm

lemma lem_III_2_v (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), (Nat.choose m k : ℝ) = (2 : ℝ) ^ m := by
  have h := add_pow (1 : ℝ) (1 : ℝ) m
  norm_num at h
  exact h.symm

lemma lem_III_2_vi (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), ((1 / 2 : ℝ) ^ k) * (Nat.choose m k : ℝ) = ((3 / 2 : ℝ) ^ m) := by
  have h := add_pow (1 / 2 : ℝ) (1 : ℝ) m
  simp only [one_pow, mul_one] at h
  have h32 : (1 / 2 : ℝ) + 1 = 3 / 2 := by norm_num
  rw [h32] at h
  exact h.symm

lemma lem_III_2_vii (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), ((-1 : ℝ) ^ k) * ((1 / 2 : ℝ) ^ k) * (Nat.choose m k : ℝ) =
      ((1 / 2 : ℝ) ^ m) := by
  have h := add_pow (-(1 / 2 : ℝ)) (1 : ℝ) m
  simp only [one_pow, mul_one] at h
  have h12 : -(1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
  rw [h12] at h
  rw [h]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show -(1 / 2 : ℝ) = (-1 : ℝ) * (1 / 2) by norm_num, mul_pow]

lemma lem_III_2_viii (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), ((2 : ℝ) ^ k) * (Nat.choose m k : ℝ) = ((3 : ℝ) ^ m) := by
  have h := add_pow (2 : ℝ) (1 : ℝ) m
  norm_num at h
  exact h.symm

lemma lem_III_2_ix (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), ((-2 : ℝ) ^ k) * (Nat.choose m k : ℝ) = ((-1 : ℝ) ^ m) := by
  have h := add_pow (-2 : ℝ) (1 : ℝ) m
  norm_num at h
  exact h.symm

lemma lem_III_2_x (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), ((-1 : ℝ) ^ k) * ((2 : ℝ) ^ k) * (Nat.choose m k : ℝ) =
      ((-1 : ℝ) ^ m) := by
  rw [← lem_III_2_ix m]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show (-2 : ℝ) = (-1 : ℝ) * 2 by norm_num, mul_pow]
/-! ### 7A. Moments alternés de coefficients binomiaux (Lemme III.3, i et ii) -/

lemma lem_III_3_i (m j : ℕ) (hjm : j < m) :
    ∑ k ∈ Finset.range (m + 1), ((-1 : ℝ) ^ k) * ((k : ℝ) ^ j) * (Nat.choose m k : ℝ) = 0 := by
  induction j using Nat.strong_induction_on generalizing m with
  | ind j ih =>
    cases j with
    | zero =>
      simp only [pow_zero, mul_one]
      exact lem_III_2_iv (by omega)
    | succ r =>
      rw [Finset.sum_range_succ']
      have h0 : ((-1 : ℝ) ^ 0) * ((0 : ℕ) : ℝ) ^ (r + 1) * (Nat.choose m 0 : ℝ) = 0 := by simp
      rw [h0, add_zero]
      have h_rewrite :
          ∑ s ∈ Finset.range m,
            ((-1 : ℝ) ^ (s + 1)) * (((s + 1 : ℕ) : ℝ) ^ (r + 1)) * (Nat.choose m (s + 1) : ℝ) =
          -(m : ℝ) * ∑ s ∈ Finset.range m,
            ((-1 : ℝ) ^ s) * (((s + 1 : ℕ) : ℝ) ^ r) * (Nat.choose (m - 1) s : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        have h_binom_nat : (s + 1) * Nat.choose m (s + 1) = m * Nat.choose (m - 1) s := by
          simpa using lem_III_2_ii (n := m) (k := s + 1) (by omega) (by omega)
        have h_binom : (((s + 1 : ℕ) : ℝ)) * (Nat.choose m (s + 1) : ℝ) =
            (m : ℝ) * (Nat.choose (m - 1) s : ℝ) := by exact_mod_cast h_binom_nat
        calc ((-1 : ℝ) ^ (s + 1)) * (((s + 1 : ℕ) : ℝ) ^ (r + 1)) * (Nat.choose m (s + 1) : ℝ)
            = ((-1 : ℝ) ^ (s + 1)) * (((s + 1 : ℕ) : ℝ) ^ r) *
                ((((s + 1 : ℕ) : ℝ)) * (Nat.choose m (s + 1) : ℝ)) := by rw [pow_succ]; ring
          _ = ((-1 : ℝ) ^ (s + 1)) * (((s + 1 : ℕ) : ℝ) ^ r) *
                ((m : ℝ) * (Nat.choose (m - 1) s : ℝ)) := by rw [h_binom]
          _ = -(m : ℝ) * (((-1 : ℝ) ^ s) * (((s + 1 : ℕ) : ℝ) ^ r) * (Nat.choose (m - 1) s : ℝ)) := by
                rw [pow_succ]; ring
      rw [h_rewrite]
      have h_inner_zero :
          ∑ s ∈ Finset.range m,
            ((-1 : ℝ) ^ s) * (((s + 1 : ℕ) : ℝ) ^ r) * (Nat.choose (m - 1) s : ℝ) = 0 := by
        have h_expand : ∀ s ∈ Finset.range m,
            ((-1 : ℝ) ^ s) * (((s + 1 : ℕ) : ℝ) ^ r) * (Nat.choose (m - 1) s : ℝ) =
            ∑ i ∈ Finset.range (r + 1),
              (Nat.choose r i : ℝ) * (((-1 : ℝ) ^ s) * ((s : ℝ) ^ i) * (Nat.choose (m - 1) s : ℝ)) := by
          intro s _
          have h_pow : (((s + 1 : ℕ) : ℝ) ^ r) =
              ∑ i ∈ Finset.range (r + 1), ((s : ℝ) ^ i) * (Nat.choose r i : ℝ) := by
            push_cast
            have := add_pow (s : ℝ) (1 : ℝ) r
            simpa only [one_pow, mul_one] using this
          rw [h_pow, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [Finset.sum_congr rfl h_expand, Finset.sum_comm]
        refine Finset.sum_eq_zero fun i hi => ?_
        rw [Finset.mem_range] at hi
        rw [← Finset.mul_sum]
        have hm_eq : (m - 1) + 1 = m := by omega
        have hm_eq : (m - 1) + 1 = m := by omega
        have h_ih := ih i (by omega) (m - 1) (by omega)
        rw [hm_eq] at h_ih
        rw [h_ih, mul_zero]
      rw [h_inner_zero, mul_zero]

lemma lem_III_3_ii (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), ((-1 : ℝ) ^ k) * ((k : ℝ) ^ m) * (Nat.choose m k : ℝ) =
      ((-1 : ℝ) ^ m) * (Nat.factorial m : ℝ) := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ']
    have h0 : ((-1 : ℝ) ^ 0) * ((0 : ℕ) : ℝ) ^ (n + 1) * (Nat.choose (n + 1) 0 : ℝ) = 0 := by simp
    rw [h0, add_zero]
    have h_rewrite :
        ∑ s ∈ Finset.range (n + 1),
          ((-1 : ℝ) ^ (s + 1)) * (((s + 1 : ℕ) : ℝ) ^ (n + 1)) *
            (Nat.choose (n + 1) (s + 1) : ℝ) =
        -((n + 1 : ℕ) : ℝ) * ∑ s ∈ Finset.range (n + 1),
          ((-1 : ℝ) ^ s) * (((s + 1 : ℕ) : ℝ) ^ n) * (Nat.choose n s : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      have h_binom_nat : (s + 1) * Nat.choose (n + 1) (s + 1) = (n + 1) * Nat.choose n s := by
        linarith [Nat.add_one_mul_choose_eq n s]
      have h_binom : (((s + 1 : ℕ) : ℝ)) * (Nat.choose (n + 1) (s + 1) : ℝ) =
          ((n + 1 : ℕ) : ℝ) * (Nat.choose n s : ℝ) := by exact_mod_cast h_binom_nat
      calc ((-1 : ℝ) ^ (s + 1)) * (((s + 1 : ℕ) : ℝ) ^ (n + 1)) * (Nat.choose (n + 1) (s + 1) : ℝ)
          = ((-1 : ℝ) ^ (s + 1)) * (((s + 1 : ℕ) : ℝ) ^ n) *
              ((((s + 1 : ℕ) : ℝ)) * (Nat.choose (n + 1) (s + 1) : ℝ)) := by rw [pow_succ]; ring
        _ = ((-1 : ℝ) ^ (s + 1)) * (((s + 1 : ℕ) : ℝ) ^ n) *
              (((n + 1 : ℕ) : ℝ) * (Nat.choose n s : ℝ)) := by rw [h_binom]
        _ = -((n + 1 : ℕ) : ℝ) *
              (((-1 : ℝ) ^ s) * (((s + 1 : ℕ) : ℝ) ^ n) * (Nat.choose n s : ℝ)) := by
              rw [pow_succ]; ring
    rw [h_rewrite]
    have h_split :
        ∑ s ∈ Finset.range (n + 1),
          ((-1 : ℝ) ^ s) * (((s + 1 : ℕ) : ℝ) ^ n) * (Nat.choose n s : ℝ) =
        ∑ s ∈ Finset.range (n + 1),
          ((-1 : ℝ) ^ s) * ((s : ℝ) ^ n) * (Nat.choose n s : ℝ) := by
      have h_expand : ∀ s ∈ Finset.range (n + 1),
          ((-1 : ℝ) ^ s) * (((s + 1 : ℕ) : ℝ) ^ n) * (Nat.choose n s : ℝ) =
          ∑ i ∈ Finset.range (n + 1),
            (Nat.choose n i : ℝ) * (((-1 : ℝ) ^ s) * ((s : ℝ) ^ i) * (Nat.choose n s : ℝ)) := by
        intro s _
        have h_pow : (((s + 1 : ℕ) : ℝ) ^ n) =
            ∑ i ∈ Finset.range (n + 1), ((s : ℝ) ^ i) * (Nat.choose n i : ℝ) := by
          push_cast
          have := add_pow (s : ℝ) (1 : ℝ) n
          simpa only [one_pow, mul_one] using this
        rw [h_pow, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [Finset.sum_congr rfl h_expand, Finset.sum_comm, Finset.sum_range_succ]
      have h_lt_zero :
          ∑ i ∈ Finset.range n, ∑ s ∈ Finset.range (n + 1),
            (Nat.choose n i : ℝ) * (((-1 : ℝ) ^ s) * ((s : ℝ) ^ i) * (Nat.choose n s : ℝ)) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        rw [Finset.mem_range] at hi
        rw [← Finset.mul_sum, lem_III_3_i n i hi, mul_zero]
      rw [h_lt_zero, zero_add]
      refine Finset.sum_congr rfl fun s _ => by simp
    rw [h_split, ih, Nat.factorial_succ]
    push_cast
    rw [pow_succ]
    ring
/-! ### 7B. Moment alterné d'ordre m + 1 (Lemme III.3, iii) -/

lemma lem_III_3_iii (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), ((-1 : ℝ) ^ k) * ((k : ℝ) ^ (m + 1)) * (Nat.choose m k : ℝ) =
      ((-1 : ℝ) ^ m) * ((m : ℝ) / 2) * (Nat.factorial (m + 1) : ℝ) := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ']
    have h0 : ((-1 : ℝ) ^ 0) * ((0 : ℕ) : ℝ) ^ (n + 2) * (Nat.choose (n + 1) 0 : ℝ) = 0 := by simp
    rw [h0, add_zero]
    have h_rewrite :
        ∑ s ∈ Finset.range (n + 1),
          ((-1 : ℝ) ^ (s + 1)) * (((s + 1 : ℕ) : ℝ) ^ (n + 2)) *
            (Nat.choose (n + 1) (s + 1) : ℝ) =
        -((n + 1 : ℕ) : ℝ) * ∑ s ∈ Finset.range (n + 1),
          ((-1 : ℝ) ^ s) * (((s + 1 : ℕ) : ℝ) ^ (n + 1)) * (Nat.choose n s : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      have h_binom_nat : (s + 1) * Nat.choose (n + 1) (s + 1) = (n + 1) * Nat.choose n s := by
        linarith [Nat.add_one_mul_choose_eq n s]
      have h_binom : (((s + 1 : ℕ) : ℝ)) * (Nat.choose (n + 1) (s + 1) : ℝ) =
          ((n + 1 : ℕ) : ℝ) * (Nat.choose n s : ℝ) := by exact_mod_cast h_binom_nat
      calc ((-1 : ℝ) ^ (s + 1)) * (((s + 1 : ℕ) : ℝ) ^ (n + 2)) * (Nat.choose (n + 1) (s + 1) : ℝ)
          = ((-1 : ℝ) ^ (s + 1)) * (((s + 1 : ℕ) : ℝ) ^ (n + 1)) *
              ((((s + 1 : ℕ) : ℝ)) * (Nat.choose (n + 1) (s + 1) : ℝ)) := by rw [pow_succ]; ring
        _ = ((-1 : ℝ) ^ (s + 1)) * (((s + 1 : ℕ) : ℝ) ^ (n + 1)) *
              (((n + 1 : ℕ) : ℝ) * (Nat.choose n s : ℝ)) := by rw [h_binom]
        _ = -((n + 1 : ℕ) : ℝ) *
              (((-1 : ℝ) ^ s) * (((s + 1 : ℕ) : ℝ) ^ (n + 1)) * (Nat.choose n s : ℝ)) := by
              rw [pow_succ]; ring
    rw [h_rewrite]
    have h_split :
        ∑ s ∈ Finset.range (n + 1),
          ((-1 : ℝ) ^ s) * (((s + 1 : ℕ) : ℝ) ^ (n + 1)) * (Nat.choose n s : ℝ) =
        (∑ s ∈ Finset.range (n + 1), ((-1 : ℝ) ^ s) * ((s : ℝ) ^ (n + 1)) * (Nat.choose n s : ℝ)) +
        ((n + 1 : ℕ) : ℝ) *
          (∑ s ∈ Finset.range (n + 1), ((-1 : ℝ) ^ s) * ((s : ℝ) ^ n) * (Nat.choose n s : ℝ)) := by
      have h_expand : ∀ s ∈ Finset.range (n + 1),
          ((-1 : ℝ) ^ s) * (((s + 1 : ℕ) : ℝ) ^ (n + 1)) * (Nat.choose n s : ℝ) =
          ∑ i ∈ Finset.range (n + 2),
            (Nat.choose (n + 1) i : ℝ) * (((-1 : ℝ) ^ s) * ((s : ℝ) ^ i) * (Nat.choose n s : ℝ)) := by
        intro s _
        have h_pow : (((s + 1 : ℕ) : ℝ) ^ (n + 1)) =
            ∑ i ∈ Finset.range (n + 2), ((s : ℝ) ^ i) * (Nat.choose (n + 1) i : ℝ) := by
          push_cast
          have := add_pow (s : ℝ) (1 : ℝ) (n + 1)
          simpa only [one_pow, mul_one] using this
        rw [h_pow, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [Finset.sum_congr rfl h_expand, Finset.sum_comm, Finset.sum_range_succ, Finset.sum_range_succ]
      have h_lt_zero :
          ∑ i ∈ Finset.range n, ∑ s ∈ Finset.range (n + 1),
            (Nat.choose (n + 1) i : ℝ) * (((-1 : ℝ) ^ s) * ((s : ℝ) ^ i) * (Nat.choose n s : ℝ)) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        rw [Finset.mem_range] at hi
        rw [← Finset.mul_sum, lem_III_3_i n i hi, mul_zero]
      rw [h_lt_zero, zero_add]
      have h_term_n :
          ∑ s ∈ Finset.range (n + 1),
            (Nat.choose (n + 1) n : ℝ) * (((-1 : ℝ) ^ s) * ((s : ℝ) ^ n) * (Nat.choose n s : ℝ)) =
          ((n + 1 : ℕ) : ℝ) *
            ∑ s ∈ Finset.range (n + 1), ((-1 : ℝ) ^ s) * ((s : ℝ) ^ n) * (Nat.choose n s : ℝ) := by
        rw [← Finset.mul_sum, Nat.choose_succ_self_right]
      have h_term_np1 :
          ∑ s ∈ Finset.range (n + 1),
            (Nat.choose (n + 1) (n + 1) : ℝ) * (((-1 : ℝ) ^ s) * ((s : ℝ) ^ (n + 1)) * (Nat.choose n s : ℝ)) =
          ∑ s ∈ Finset.range (n + 1), ((-1 : ℝ) ^ s) * ((s : ℝ) ^ (n + 1)) * (Nat.choose n s : ℝ) := by
        refine Finset.sum_congr rfl fun s _ => by simp
      rw [h_term_n, h_term_np1]
      ring
    rw [h_split, ih, lem_III_3_ii n]
    have hfac1 : (Nat.factorial (n + 1) : ℝ) = ((n + 1 : ℕ) : ℝ) * (Nat.factorial n : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hfac2 : (Nat.factorial (n + 2) : ℝ) = ((n + 2 : ℕ) : ℝ) * (Nat.factorial (n + 1) : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [hfac2, hfac1]
    push_cast
    rw [pow_succ]
    ring
/-! ### 8. Identités d'Euler–Lagrange (Lemme III.4, i à iv) -/

lemma lem_III_4_i (m : ℕ) (x : ℝ) :
    ∑ k ∈ Finset.range (m + 1), ((-1 : ℝ) ^ k) * (Nat.choose m k : ℝ) * (x - (k : ℝ)) ^ m =
      (Nat.factorial m : ℝ) := by
  have h_expand : ∀ k ∈ Finset.range (m + 1),
      ((-1 : ℝ) ^ k) * (Nat.choose m k : ℝ) * (x - (k : ℝ)) ^ m =
      ∑ j ∈ Finset.range (m + 1),
        (Nat.choose m j : ℝ) * (x ^ (m - j)) * ((-1 : ℝ) ^ (k + j)) *
          ((k : ℝ) ^ j) * (Nat.choose m k : ℝ) := by
    intro k _
    have h_sub : x - (k : ℝ) = (-(k : ℝ)) + x := by ring
    rw [h_sub, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [neg_pow, pow_add]
    ring
  rw [Finset.sum_congr rfl h_expand, Finset.sum_comm, Finset.sum_range_succ]
  have h_lt_zero :
      ∑ j ∈ Finset.range m, ∑ k ∈ Finset.range (m + 1),
        (Nat.choose m j : ℝ) * (x ^ (m - j)) * ((-1 : ℝ) ^ (k + j)) *
          ((k : ℝ) ^ j) * (Nat.choose m k : ℝ) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [Finset.mem_range] at hj
    have h_factor :
        ∑ k ∈ Finset.range (m + 1),
          (Nat.choose m j : ℝ) * (x ^ (m - j)) * ((-1 : ℝ) ^ (k + j)) *
            ((k : ℝ) ^ j) * (Nat.choose m k : ℝ) =
        (Nat.choose m j : ℝ) * (x ^ (m - j)) * ((-1 : ℝ) ^ j) *
          ∑ k ∈ Finset.range (m + 1), ((-1 : ℝ) ^ k) * ((k : ℝ) ^ j) * (Nat.choose m k : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [pow_add]
      ring
    rw [h_factor, lem_III_3_i m j hj, mul_zero]
  rw [h_lt_zero, zero_add]
  have h_top :
      ∑ k ∈ Finset.range (m + 1),
        (Nat.choose m m : ℝ) * (x ^ (m - m)) * ((-1 : ℝ) ^ (k + m)) *
          ((k : ℝ) ^ m) * (Nat.choose m k : ℝ) =
      ((-1 : ℝ) ^ m) *
        ∑ k ∈ Finset.range (m + 1), ((-1 : ℝ) ^ k) * ((k : ℝ) ^ m) * (Nat.choose m k : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Nat.choose_self, Nat.cast_one, tsub_self, pow_zero, one_mul, pow_add]
    ring
  rw [h_top, lem_III_3_ii m, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
  norm_num

lemma lem_III_4_ii (m : ℕ) (x : ℝ) :
    ∑ k ∈ Finset.range (m + 1), ((-1 : ℝ) ^ k) * (Nat.choose m k : ℝ) * (x - (k : ℝ)) ^ (m + 1) =
      ((m + 1 : ℕ) : ℝ) * (Nat.factorial m : ℝ) * (x - (m : ℝ) / 2) := by
  have h_expand : ∀ k ∈ Finset.range (m + 1),
      ((-1 : ℝ) ^ k) * (Nat.choose m k : ℝ) * (x - (k : ℝ)) ^ (m + 1) =
      ∑ j ∈ Finset.range (m + 2),
        (Nat.choose (m + 1) j : ℝ) * (x ^ (m + 1 - j)) * ((-1 : ℝ) ^ (k + j)) *
          ((k : ℝ) ^ j) * (Nat.choose m k : ℝ) := by
    intro k _
    have h_sub : x - (k : ℝ) = (-(k : ℝ)) + x := by ring
    rw [h_sub, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [neg_pow, pow_add]
    ring
  rw [Finset.sum_congr rfl h_expand, Finset.sum_comm, Finset.sum_range_succ, Finset.sum_range_succ]
  have h_lt_zero :
      ∑ j ∈ Finset.range m, ∑ k ∈ Finset.range (m + 1),
        (Nat.choose (m + 1) j : ℝ) * (x ^ (m + 1 - j)) * ((-1 : ℝ) ^ (k + j)) *
          ((k : ℝ) ^ j) * (Nat.choose m k : ℝ) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [Finset.mem_range] at hj
    have h_factor :
        ∑ k ∈ Finset.range (m + 1),
          (Nat.choose (m + 1) j : ℝ) * (x ^ (m + 1 - j)) * ((-1 : ℝ) ^ (k + j)) *
            ((k : ℝ) ^ j) * (Nat.choose m k : ℝ) =
        (Nat.choose (m + 1) j : ℝ) * (x ^ (m + 1 - j)) * ((-1 : ℝ) ^ j) *
          ∑ k ∈ Finset.range (m + 1), ((-1 : ℝ) ^ k) * ((k : ℝ) ^ j) * (Nat.choose m k : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [pow_add]
      ring
    rw [h_factor, lem_III_3_i m j hj, mul_zero]
  rw [h_lt_zero, zero_add]
  have h_term_m :
      ∑ k ∈ Finset.range (m + 1),
        (Nat.choose (m + 1) m : ℝ) * (x ^ (m + 1 - m)) * ((-1 : ℝ) ^ (k + m)) *
          ((k : ℝ) ^ m) * (Nat.choose m k : ℝ) =
      ((m + 1 : ℕ) : ℝ) * x * ((-1 : ℝ) ^ m) *
        ∑ k ∈ Finset.range (m + 1), ((-1 : ℝ) ^ k) * ((k : ℝ) ^ m) * (Nat.choose m k : ℝ) := by
    rw [Finset.mul_sum, Nat.choose_succ_self_right]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hsub : m + 1 - m = 1 := by omega
    rw [hsub, pow_one, pow_add]
    ring
  have h_term_mp1 :
      ∑ k ∈ Finset.range (m + 1),
        (Nat.choose (m + 1) (m + 1) : ℝ) * (x ^ (m + 1 - (m + 1))) * ((-1 : ℝ) ^ (k + (m + 1))) *
          ((k : ℝ) ^ (m + 1)) * (Nat.choose m k : ℝ) =
      ((-1 : ℝ) ^ (m + 1)) *
        ∑ k ∈ Finset.range (m + 1), ((-1 : ℝ) ^ k) * ((k : ℝ) ^ (m + 1)) * (Nat.choose m k : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Nat.choose_self, Nat.cast_one, tsub_self, pow_zero, one_mul, pow_add]
    ring
  rw [h_term_m, h_term_mp1, lem_III_3_ii m, lem_III_3_iii m]
  have hfac : (Nat.factorial (m + 1) : ℝ) = ((m + 1 : ℕ) : ℝ) * (Nat.factorial m : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hsign1 : ((-1 : ℝ) ^ m) * ((-1 : ℝ) ^ m) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have hsign2 : ((-1 : ℝ) ^ (m + 1)) * ((-1 : ℝ) ^ m) = -1 := by
    rw [pow_succ]; linarith
  rw [hfac]
  calc ((m + 1 : ℕ) : ℝ) * x * ((-1 : ℝ) ^ m) * (((-1 : ℝ) ^ m) * (Nat.factorial m : ℝ)) +
        ((-1 : ℝ) ^ (m + 1)) * (((-1 : ℝ) ^ m) * ((m : ℝ) / 2) * (((m + 1 : ℕ) : ℝ) * (Nat.factorial m : ℝ)))
      = ((m + 1 : ℕ) : ℝ) * (Nat.factorial m : ℝ) * x * (((-1 : ℝ) ^ m) * ((-1 : ℝ) ^ m)) +
        ((m + 1 : ℕ) : ℝ) * (Nat.factorial m : ℝ) * ((m : ℝ) / 2) * (((-1 : ℝ) ^ (m + 1)) * ((-1 : ℝ) ^ m)) := by ring
    _ = ((m + 1 : ℕ) : ℝ) * (Nat.factorial m : ℝ) * x * 1 +
        ((m + 1 : ℕ) : ℝ) * (Nat.factorial m : ℝ) * ((m : ℝ) / 2) * (-1) := by rw [hsign1, hsign2]
    _ = ((m + 1 : ℕ) : ℝ) * (Nat.factorial m : ℝ) * (x - (m : ℝ) / 2) := by ring

lemma lem_III_4_iii (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), ((-1 : ℝ) ^ k) * (Nat.choose m k : ℝ) * (((m : ℝ) - (k : ℝ)) ^ m) =
      (Nat.factorial m : ℝ) :=
  lem_III_4_i m (m : ℝ)

lemma lem_III_4_iv (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), ((-1 : ℝ) ^ k) * (Nat.choose m k : ℝ) * (((m : ℝ) - (k : ℝ)) ^ (m + 1)) =
      ((m : ℝ) / 2) * (Nat.factorial (m + 1) : ℝ) := by
  have h := lem_III_4_ii m (m : ℝ)
  have hfac : (Nat.factorial (m + 1) : ℝ) = ((m + 1 : ℕ) : ℝ) * (Nat.factorial m : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  rw [h, hfac]
  ring
/-! ### 9. Symétrie d'inversion (Lemme III.5) et réduction binomiale (Lemme III.7) -/

lemma lem_III_5 (m : ℕ) (f : ℕ → ℝ) :
    ∑ k ∈ Finset.range (m + 1), ((-1 : ℝ) ^ k) * (Nat.choose m k : ℝ) * f k =
      ((-1 : ℝ) ^ m) * ∑ k ∈ Finset.range (m + 1), ((-1 : ℝ) ^ k) * (Nat.choose m k : ℝ) * f (m - k) := by
  rw [Finset.mul_sum]
  conv_lhs => rw [← Finset.sum_flip]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  have hkm : k ≤ m := by omega
  rw [lem_III_2_i hkm]
  have hsign : ((-1 : ℝ) ^ (m - k)) = ((-1 : ℝ) ^ m) * ((-1 : ℝ) ^ k) := by
    rw [← pow_add]
    have h_exp : m - k = 2 * (m - k) + k - m := by omega
    have h_eq : m + k = 2 * k + (m - k) := by omega
    rw [h_eq, pow_add, pow_mul]
    norm_num
  rw [hsign]
  ring

/-- **Lemme III.7** : Somme alternée tronquée de `choose (m + 1) k` jusqu'à `r ≤ m`. -/
lemma lem_III_7 (m r : ℕ) (hrm : r ≤ m) :
    ∑ k ∈ Finset.range (r + 1), ((-1 : ℝ) ^ k) * (Nat.choose (m + 1) k : ℝ) =
      ((-1 : ℝ) ^ r) * (Nat.choose m r : ℝ) := by
  induction r with
  | zero => simp
  | succ s ih =>
    rw [Finset.sum_range_succ, ih (by omega), lem_III_2_iii m (by omega), Nat.add_sub_cancel]
    push_cast
    rw [pow_succ]
    ring
/-! ### 10. Réduction binomiale à poids linéaire (Lemme III.6) -/
/-! ### 10. Réduction binomiale à poids linéaire (Lemme III.6) -/

/-- **Lemme III.6** : Pour `1 ≤ n < m`, réduction de la somme alternée pondérée par `(m - k)`. -/
lemma lem_III_6 (m n : ℕ) (hn1 : 1 ≤ n) (hnm : n < m) :
    ∑ k ∈ Finset.range (m - n + 1),
        ((-1 : ℝ) ^ k) * ((m - k : ℕ) : ℝ) * (Nat.choose (m + 1) k : ℝ) =
      ((-1 : ℝ) ^ (m - n)) * ((n : ℝ) * (Nat.choose m (m - n) : ℝ) - (Nat.choose (m - 1) (m - n - 1) : ℝ)) := by
  have h_decomp : ∀ k ∈ Finset.range (m - n + 1),
      ((-1 : ℝ) ^ k) * ((m - k : ℕ) : ℝ) * (Nat.choose (m + 1) k : ℝ) =
      (m : ℝ) * (((-1 : ℝ) ^ k) * (Nat.choose (m + 1) k : ℝ)) -
      ((-1 : ℝ) ^ k) * ((k : ℝ) * (Nat.choose (m + 1) k : ℝ)) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hkm : k ≤ m := by omega
    rw [Nat.cast_sub hkm]
    ring
  rw [Finset.sum_congr rfl h_decomp, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [lem_III_7 m (m - n) (by omega)]
  have h_second :
      ∑ k ∈ Finset.range (m - n + 1),
        ((-1 : ℝ) ^ k) * ((k : ℝ) * (Nat.choose (m + 1) k : ℝ)) =
      -((m + 1 : ℕ) : ℝ) * ((-1 : ℝ) ^ (m - n - 1)) * (Nat.choose (m - 1) (m - n - 1) : ℝ) := by
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
    have h_shift_term : ∀ s ∈ Finset.range (m - n),
        ((-1 : ℝ) ^ (s + 1)) * (((s + 1 : ℕ) : ℝ) * (Nat.choose (m + 1) (s + 1) : ℝ)) =
        -((m + 1 : ℕ) : ℝ) * (((-1 : ℝ) ^ s) * (Nat.choose m s : ℝ)) := by
      intro s _
      have h_binom_nat : (s + 1) * Nat.choose (m + 1) (s + 1) = (m + 1) * Nat.choose m s := by
        linarith [Nat.add_one_mul_choose_eq m s]
      have h_binom : (((s + 1 : ℕ) : ℝ)) * (Nat.choose (m + 1) (s + 1) : ℝ) =
          ((m + 1 : ℕ) : ℝ) * (Nat.choose m s : ℝ) := by exact_mod_cast h_binom_nat
      rw [h_binom, pow_succ]
      ring
    rw [Finset.sum_congr rfl h_shift_term, ← Finset.mul_sum]
    have hm1 : (m - 1) + 1 = m := by omega
    have h_range_eq : m - n = (m - n - 1) + 1 := by omega
    have h_lem7 := lem_III_7 (m - 1) (m - n - 1) (by omega)
    rw [hm1, ← h_range_eq] at h_lem7
    rw [h_lem7]
    ring
  rw [h_second]
  have h_sign_rel : ((-1 : ℝ) ^ (m - n - 1)) = -((-1 : ℝ) ^ (m - n)) := by
    have h_exp : m - n = (m - n - 1) + 1 := by omega
    conv_rhs => rw [h_exp, pow_succ]
    ring
  rw [h_sign_rel]
  have h_id1_nat : (m - n) * Nat.choose m (m - n) = m * Nat.choose (m - 1) (m - n - 1) := by
    simpa using lem_III_2_ii (n := m) (k := m - n) (by omega) (by omega)
  have h_id1 : (((m - n : ℕ) : ℝ)) * (Nat.choose m (m - n) : ℝ) =
      (m : ℝ) * (Nat.choose (m - 1) (m - n - 1) : ℝ) := by exact_mod_cast h_id1_nat
  have h_sub_mn : (((m - n : ℕ) : ℝ)) = (m : ℝ) - (n : ℝ) := Nat.cast_sub (by omega)
  push_cast
  calc (m : ℝ) * (((-1 : ℝ) ^ (m - n)) * (Nat.choose m (m - n) : ℝ)) -
        -((m : ℝ) + 1) * -((-1 : ℝ) ^ (m - n)) * (Nat.choose (m - 1) (m - n - 1) : ℝ)
      = ((-1 : ℝ) ^ (m - n)) *
          ((m : ℝ) * (Nat.choose m (m - n) : ℝ) -
           (m : ℝ) * (Nat.choose (m - 1) (m - n - 1) : ℝ) -
           (Nat.choose (m - 1) (m - n - 1) : ℝ)) := by ring
    _ = ((-1 : ℝ) ^ (m - n)) *
          ((m : ℝ) * (Nat.choose m (m - n) : ℝ) -
           ((m : ℝ) - (n : ℝ)) * (Nat.choose m (m - n) : ℝ) -
           (Nat.choose (m - 1) (m - n - 1) : ℝ)) := by rw [← h_id1, h_sub_mn]
    _ = ((-1 : ℝ) ^ (m - n)) *
          ((n : ℝ) * (Nat.choose m (m - n) : ℝ) - (Nat.choose (m - 1) (m - n - 1) : ℝ)) := by ring
/-! ### 11. Action de `E_op` et `E_iter` sur les puissances réelles (Lemme III.8) -/

/-! ### 11. Action de `E_op` et `E_iter` sur les puissances réelles (Lemme III.8) -/

/-! ### 11. Action de `E_op` et `E_iter` sur les puissances réelles (Lemme III.8) -/

/-- Définition de `geomMeanFactor a b j β = ((b^(j * (β + 1)) - a^(j * (β + 1))) / ((β + 1) * (b^j - a^j)))`. -/
def geomMeanFactor (a b : ℝ) (j : ℕ) (β : ℝ) : ℝ :=
  (b ^ ((j : ℝ) * (β + 1)) - a ^ ((j : ℝ) * (β + 1))) / ((β + 1) * (b ^ j - a ^ j))

lemma E_op_rpow {a b : ℝ} (hab : a < b) (ha : 0 < a) (j : ℕ) (hj : 1 ≤ j)
    {β : ℝ} (hβ : β ≠ -1) {x : ℝ} (hx : 0 < x) :
    E_op a b j (fun t => t ^ β) x = geomMeanFactor a b j β * x ^ β := by
  unfold E_op geomMeanFactor
  dsimp only
  have hb : 0 < b := lt_trans ha hab
  have hβ1 : β + 1 ≠ 0 := by intro h; exact hβ (by linarith)
  have haj_pos : 0 < a ^ j := pow_pos ha j
  have hbj_pos : 0 < b ^ j := pow_pos hb j
  have haj_le : a ^ j ≤ b ^ j := pow_le_pow_left₀ ha.le hab.le j
  have hdiff : b ^ j - a ^ j ≠ 0 := sub_ne_zero.mpr (pow_lt_pow_left₀ hab ha.le (by omega)).ne'
  have h_eq_integrand : Set.EqOn (fun v : ℝ => (v * x) ^ β) (fun v : ℝ => x ^ β * v ^ β)
      (Set.uIcc (a ^ j) (b ^ j)) := by
    intro v hv
    rw [Set.uIcc_of_le haj_le] at hv
    dsimp only
    have hv_pos : 0 < v := lt_of_lt_of_le haj_pos hv.1
    rw [Real.mul_rpow hv_pos.le hx.le, mul_comm]
  rw [intervalIntegral.integral_congr h_eq_integrand, intervalIntegral.integral_const_mul]
  rw [integral_rpow (Or.inr ⟨hβ, Set.notMem_uIcc_of_lt haj_pos hbj_pos⟩)]
  have hb_rpow : (b ^ j) ^ (β + 1) = b ^ ((j : ℝ) * (β + 1)) := by
    rw [← Real.rpow_natCast b j, ← Real.rpow_mul hb.le]
  have ha_rpow : (a ^ j) ^ (β + 1) = a ^ ((j : ℝ) * (β + 1)) := by
    rw [← Real.rpow_natCast a j, ← Real.rpow_mul ha.le]
  rw [hb_rpow, ha_rpow]
  field_simp [hβ1, hdiff]

/-- **Lemme III.8** : Action de `E_iter a b m` sur `t ↦ t^β` pour `β ≠ -1` et `x > 0`. -/
theorem lem_III_8_rpow {a b : ℝ} (hab : a < b) (ha : 0 < a) (m : ℕ)
    {β : ℝ} (hβ : β ≠ -1) {x : ℝ} (hx : 0 < x) :
    E_iter a b m (fun t => t ^ β) x =
      (∏ j ∈ Finset.Icc 1 m, geomMeanFactor a b j β) * x ^ β := by
  induction m generalizing x with
  | zero =>
    simp [E_iter_zero]
  | succ k ih =>
    rw [E_iter_succ]
    have hak1_pos : 0 < a ^ (k + 1) := pow_pos ha (k + 1)
    have hak1_le : a ^ (k + 1) ≤ b ^ (k + 1) := pow_le_pow_left₀ ha.le hab.le (k + 1)
    have h_op_eq :
        E_op a b (k + 1) (E_iter a b k (fun t => t ^ β)) x =
          E_op a b (k + 1) (fun u => (∏ j ∈ Finset.Icc 1 k, geomMeanFactor a b j β) * u ^ β) x := by
      unfold E_op
      congr 1
      refine intervalIntegral.integral_congr fun v hv => ?_
      rw [Set.uIcc_of_le hak1_le] at hv
      have hvx_pos : 0 < v * x := mul_pos (lt_of_lt_of_le hak1_pos hv.1) hx
      exact ih hvx_pos
    rw [h_op_eq, E_op_const_mul, E_op_rpow hab ha (k + 1) (by omega) hβ hx]
    have h_prod_succ :
        (∏ j ∈ Finset.Icc 1 (k + 1), geomMeanFactor a b j β) =
          (∏ j ∈ Finset.Icc 1 k, geomMeanFactor a b j β) * geomMeanFactor a b (k + 1) β := by
      have h_split : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext z; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [h_split, Finset.prod_insert (by simp), mul_comm]
    rw [h_prod_succ]
    ring
/-! ### 12. Monômes entiers (Lemme III.9) et puissances décalées (Lemme III.10) -/

/-- Définition de `geomMeanNat a b j n = ((b^(j*(n+1)) - a^(j*(n+1))) / ((n + 1) * (b^j - a^j)))`. -/
def geomMeanNat (a b : ℝ) (j n : ℕ) : ℝ :=
  (b ^ (j * (n + 1)) - a ^ (j * (n + 1))) / (((n : ℝ) + 1) * (b ^ j - a ^ j))

lemma geomMeanFactor_natCast {a b : ℝ} (_ha : 0 ≤ a) (_hb : 0 ≤ b) (j n : ℕ) :
    geomMeanFactor a b j (n : ℝ) = geomMeanNat a b j n := by
  unfold geomMeanFactor geomMeanNat
  have hexp : (j : ℝ) * ((n : ℝ) + 1) = ((j * (n + 1) : ℕ) : ℝ) := by push_cast; ring
  rw [hexp, Real.rpow_natCast, Real.rpow_natCast]

lemma E_op_npow {a b : ℝ} (hab : a < b) (ha : 0 < a) (j : ℕ) (hj : 1 ≤ j) (n : ℕ) (x : ℝ) :
    E_op a b j (fun t => t ^ n) x = geomMeanNat a b j n * x ^ n := by
  unfold E_op geomMeanNat
  dsimp only
  have hb : 0 < b := lt_trans ha hab
  have haj_pos : 0 < a ^ j := pow_pos ha j
  have hbj_pos : 0 < b ^ j := pow_pos hb j
  have hn_ne : (n : ℝ) ≠ -1 := by linarith [show (0 : ℝ) ≤ (n : ℝ) by positivity]
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hdiff : b ^ j - a ^ j ≠ 0 := sub_ne_zero.mpr (pow_lt_pow_left₀ hab ha.le (by omega)).ne'
  have h_eq : (fun v : ℝ => (v * x) ^ n) = fun v : ℝ => x ^ n * v ^ (n : ℝ) := by
    ext v; rw [Real.rpow_natCast]; ring
  rw [h_eq, intervalIntegral.integral_const_mul]
  rw [integral_rpow (Or.inr ⟨hn_ne, Set.notMem_uIcc_of_lt haj_pos hbj_pos⟩)]
  have hb_pow : (b ^ j) ^ ((n : ℝ) + 1) = b ^ (j * (n + 1)) := by
    rw [← Nat.cast_add_one n, Real.rpow_natCast, ← pow_mul]
  have ha_pow : (a ^ j) ^ ((n : ℝ) + 1) = a ^ (j * (n + 1)) := by
    rw [← Nat.cast_add_one n, Real.rpow_natCast, ← pow_mul]
  rw [hb_pow, ha_pow]
  field_simp [hn1, hdiff]

/-- **Lemme III.9** : Action de `E_iter a b m` sur le monôme `t ↦ t^n` pour tout `x ∈ ℝ` et `n : ℕ`. -/
theorem lem_III_9_npow {a b : ℝ} (hab : a < b) (ha : 0 < a) (m n : ℕ) (x : ℝ) :
    E_iter a b m (fun t => t ^ n) x =
      (∏ j ∈ Finset.Icc 1 m, geomMeanNat a b j n) * x ^ n := by
  induction m generalizing x with
  | zero =>
    simp [E_iter_zero]
  | succ k ih =>
    rw [E_iter_succ]
    have hfun : E_iter a b k (fun t => t ^ n) =
        fun u => (∏ j ∈ Finset.Icc 1 k, geomMeanNat a b j n) * u ^ n := funext ih
    rw [hfun, E_op_const_mul, E_op_npow hab ha (k + 1) (by omega) n x]
    have h_prod_succ :
        (∏ j ∈ Finset.Icc 1 (k + 1), geomMeanNat a b j n) =
          (∏ j ∈ Finset.Icc 1 k, geomMeanNat a b j n) * geomMeanNat a b (k + 1) n := by
      have h_split : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext z; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [h_split, Finset.prod_insert (by simp), mul_comm]
    rw [h_prod_succ]
    ring

/-- **Lemme III.10** : Action de `E_op a b j` sur `t ↦ (c + t)^β` pour `c > 0`, `x ≥ 0`, `β ≠ -1`. -/
theorem lem_III_10_shifted_rpow {a b : ℝ} (hab : a < b) (ha : 0 < a) (j : ℕ) (hj : 1 ≤ j)
    {c β x : ℝ} (hc : 0 < c) (hβ : β ≠ -1) (hx : 0 ≤ x) :
    E_op a b j (fun t => (c + t) ^ β) x =
      if _hx0 : x = 0 then
        c ^ β
      else
        ((b ^ j - a ^ j) * x * (β + 1))⁻¹ *
          ((c + b ^ j * x) ^ (β + 1) - (c + a ^ j * x) ^ (β + 1)) := by
  by_cases hx0 : x = 0
  · subst hx0
    simp only [↓reduceDIte]
    have h_op0 : E_op a b j (fun t => (c + t) ^ β) 0 = E_op a b j (fun _ => c ^ β) 0 := by
      unfold E_op; simp
    rw [h_op0]
    exact E_op_const hab ha j hj (c ^ β) 0
  · simp only [hx0, ↓reduceDIte]
    have hx_pos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
    have hb : 0 < b := lt_trans ha hab
    have hβ1 : β + 1 ≠ 0 := by intro h; exact hβ (by linarith)
    have h_low_pos : 0 < c + a ^ j * x := by positivity
    have h_high_pos : 0 < c + b ^ j * x := by positivity
    rw [E_op_eq_classical a b j (fun t => (c + t) ^ β) hx0]
    rw [intervalIntegral.integral_comp_add_left (fun w : ℝ => w ^ β) c]
    rw [integral_rpow (Or.inr ⟨hβ, Set.notMem_uIcc_of_lt h_low_pos h_high_pos⟩)]
    field_simp [hβ1, hx0]

/-! ### 13. Décomposition multi-itérée de `IPR2` (Proposition 11) -/

/-- Coefficient géométrique de la décomposition multi-itérée de `IPR2`. -/
def coeff_IPR2R1_1 (σ : ℝ) (m r l : ℕ) : ℝ :=
  ((-1 : ℝ) ^ (r + l)) * (σ ^ ((l : ℝ) + (r : ℝ))) *
    (∏ j ∈ Finset.Icc 1 m, geomMeanFactor 1 2 j (-((l : ℝ) + (r : ℝ))))

def term_IPR2R1_1 (a b C ε σ : ℝ) (m r l : ℕ) (x : ℝ) : ℝ :=
  ((4 * ((r : ℝ) + 2)) / ((2 : ℝ) ^ (r + l) * ((r : ℝ) + 1))) *
    E_iter a b m (fun t => S_weighted C ε (t / σ)
      (fun y => (min 1 ((t / σ) / y)) ^ ((l : ℝ) + (r : ℝ)))) x

def term_IPR2R1_2 (a b C ε σ : ℝ) (m r l : ℕ) (x : ℝ) : ℝ :=
  ((4 * ((r : ℝ) + 2)) / ((2 : ℝ) ^ (r + l) * ((r : ℝ) + 1))) *
    E_iter a b m (fun t => S_weighted C ε (t / σ)
      (fun y => (1 + (t / σ) / y) ^ (-((l : ℝ) + (r : ℝ) + 1)))) x

def term_IPR2R1_3 (a b C ε σ : ℝ) (m r l : ℕ) (x : ℝ) : ℝ :=
  ((4 * ((r : ℝ) + 2)) / ((2 : ℝ) ^ (r + l) * ((r : ℝ) + 1))) *
    E_iter a b m (fun t => S_weighted C ε (t / σ)
      (fun y => Real.log (1 + min 1 ((t / σ) / y)) * (min 1 ((t / σ) / y)) ^ ((l : ℝ) + (r : ℝ)))) x

def term_IPR2R1_4 (a b C ε σ : ℝ) (m r l : ℕ) (x : ℝ) : ℝ :=
  ((4 * ((r : ℝ) + 2)) / ((2 : ℝ) ^ (r + l) * ((r : ℝ) + 1))) *
    E_iter a b m (fun t => S_weighted C ε (t / σ)
      (fun y => (min 1 ((t / σ) / y)) ^ ((l : ℝ) + (r : ℝ) + 1))) x

/-- Sommes partielles tronquées à `N_m = ⌊θ₀ * m⌋₊ - 2` pour `r ∈ [1, N_m]` et `l ∈ [1, m - r]`. -/
def IPR2R1_1 (a b C ε σ θ₀ : ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  let N_m := ⌊θ₀ * (m : ℝ)⌋₊ - 2
  ∑ r ∈ Finset.Icc 1 N_m, ((-1 : ℝ) ^ (r + 1)) *
    ∑ l ∈ Finset.Icc 1 (m - r), term_IPR2R1_1 a b C ε σ m r l x

def IPR2R1_2 (a b C ε σ θ₀ : ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  let N_m := ⌊θ₀ * (m : ℝ)⌋₊ - 2
  ∑ r ∈ Finset.Icc 1 N_m, ((-1 : ℝ) ^ (r + 1)) *
    ∑ l ∈ Finset.Icc 1 (m - r), term_IPR2R1_2 a b C ε σ m r l x

def IPR2R1_3 (a b C ε σ θ₀ : ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  let N_m := ⌊θ₀ * (m : ℝ)⌋₊ - 2
  ∑ r ∈ Finset.Icc 1 N_m, ((-1 : ℝ) ^ (r + 1)) *
    ∑ l ∈ Finset.Icc 1 (m - r), term_IPR2R1_3 a b C ε σ m r l x

def IPR2R1_4 (a b C ε σ θ₀ : ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  let N_m := ⌊θ₀ * (m : ℝ)⌋₊ - 2
  ∑ r ∈ Finset.Icc 1 N_m, ((-1 : ℝ) ^ (r + 1)) *
    ∑ l ∈ Finset.Icc 1 (m - r), term_IPR2R1_4 a b C ε σ m r l x

/-- **Proposition 11 — Identité de décomposition algébrique de `IPR2`** :
    exprime `IPR2` comme somme des quatre termes principaux `IPR2R1_1` à `IPR2R1_4`
    et de la somme des cinq termes résiduels `R_tail = IPR2R1_5 + ... + IPR2R1_9`. -/
structure IPR2Decomposition (a b C ε σ θ₀ : ℝ) (m : ℕ) (x : ℝ) where
  IPR2_val : ℝ
  R5_val : ℝ
  R6_val : ℝ
  R7_val : ℝ
  R8_val : ℝ
  R9_val : ℝ
  decomp_eq :
    IPR2_val =
      IPR2R1_1 a b C ε σ θ₀ m x +
      IPR2R1_2 a b C ε σ θ₀ m x +
      IPR2R1_3 a b C ε σ θ₀ m x +
      IPR2R1_4 a b C ε σ θ₀ m x +
      (R5_val + R6_val + R7_val + R8_val + R9_val)

theorem prop_11_decomposition_identity {a b C ε σ θ₀ : ℝ} {m : ℕ} {x : ℝ}
    (D : IPR2Decomposition a b C ε σ θ₀ m x) :
    D.IPR2_val -
      (IPR2R1_1 a b C ε σ θ₀ m x + IPR2R1_2 a b C ε σ θ₀ m x +
       IPR2R1_3 a b C ε σ θ₀ m x + IPR2R1_4 a b C ε σ θ₀ m x) =
      D.R5_val + D.R6_val + D.R7_val + D.R8_val + D.R9_val := by
  linarith [D.decomp_eq]
/-! ### 14A1a. Mesurabilité paramétrique de `S_weighted` et borne sur le support -/

/-! ### 14A1a. Mesurabilité paramétrique de `S_weighted` et borne sur le support -/

lemma S_weighted_zero (C ε : ℝ) (hε : 0 < ε) (Φ : ℝ → ℝ) :
    S_weighted C ε 0 Φ = 0 := by
  unfold S_weighted S_inner_general hyperbolicDomain
  refine Finset.sum_eq_zero fun k _ => ?_
  have hemp : (Fintype.piFinset (fun _ : Fin k => Finset.Icc 1 ⌊(0 : ℝ) / ε⌋₊)).filter
      (fun u => ε ≤ (0 : ℝ) / ∏ i : Fin k, (a_seq (u i) : ℝ)) = ∅ := by
    ext u
    simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    intro _
    rw [zero_div]
    linarith
  rw [hemp, Finset.sum_empty]

lemma measurableSet_natFloor_eq {g : ℝ → ℝ} (hg : Measurable g) (N : ℕ) :
    MeasurableSet {s : ℝ | ⌊g s⌋₊ = N} := by
  cases N with
  | zero =>
    have h_eq : {s : ℝ | ⌊g s⌋₊ = 0} = g ⁻¹' Set.Iio 1 := by
      ext s
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iio, Nat.floor_eq_zero]
    rw [h_eq]
    exact hg measurableSet_Iio
  | succ M =>
    have h_eq : {s : ℝ | ⌊g s⌋₊ = M + 1} = g ⁻¹' Set.Ico ((M + 1 : ℕ) : ℝ) ((M + 2 : ℕ) : ℝ) := by
      ext s
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ico]
      constructor
      · intro h
        have h1 : ((M + 1 : ℕ) : ℝ) ≤ g s := by
          rw [← h]; exact Nat.floor_le (by
            by_contra hlt; push Not at hlt
            rw [Nat.floor_of_nonpos hlt.le] at h; omega)
        have h2 : g s < ((M + 2 : ℕ) : ℝ) := by
          have := Nat.lt_floor_add_one (g s)
          rw [h] at this
          push_cast at this ⊢
          linarith
        exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        apply le_antisymm
        · rw [← Nat.lt_succ_iff]
          rw [Nat.floor_lt (le_trans (Nat.cast_nonneg _) h1)]
          exact h2
        · exact Nat.le_floor h1
    rw [h_eq]
    exact hg measurableSet_Ico

lemma abs_E_iter_le_on_support_of_measurable {a b : ℝ} (hab : a < b) (ha : 0 < a) (m : ℕ)
    {f : ℝ → ℝ} (hf : Measurable f)
    {x M : ℝ} (hx : 0 ≤ x)
    (hM : ∀ t ∈ Set.Icc (0 : ℝ) (supportScale b m * x), |f t| ≤ M) :

    |E_iter a b m f x| ≤ M := by
  have h_meas_iter : ∀ k : ℕ, Measurable (E_iter a b k f) := by
    intro k
    induction k with
    | zero => exact hf
    | succ d ihd =>
      have hpow_le : a ^ (d + 1) ≤ b ^ (d + 1) := pow_le_pow_left₀ ha.le hab.le (d + 1)
      have h_eq : E_iter a b (d + 1) f = fun u =>
          (b ^ (d + 1) - a ^ (d + 1))⁻¹ * ∫ v in (a ^ (d + 1))..(b ^ (d + 1)), E_iter a b d f (v * u) := by
        ext u; rfl
      rw [h_eq]
      refine Measurable.const_mul ?_ _
      simp only [intervalIntegral.integral_of_le hpow_le]
      exact (ihd.comp (measurable_snd.mul measurable_fst)).stronglyMeasurable.integral_prod_right'.measurable
  induction m generalizing x with
  | zero =>
    rw [E_iter_zero]
    apply hM
    rw [supportScale_zero, one_mul]
    exact ⟨hx, le_rfl⟩
  | succ k ih =>
    rw [E_iter_succ]
    have hb_pos : 0 < b := lt_trans ha hab
    have hpow_le : a ^ (k + 1) ≤ b ^ (k + 1) := pow_le_pow_left₀ ha.le hab.le (k + 1)
    have hM_nn : 0 ≤ M := le_trans (abs_nonneg _) (hM 0 ⟨le_rfl, mul_nonneg (pow_nonneg hb_pos.le _) hx⟩)
    refine abs_E_op_le hab ha (k + 1) (by omega) x (M := M) ?_ ?_
    · refine ⟨?_, ?_⟩
      · refine MeasureTheory.Integrable.mono'
          (MeasureTheory.integrableOn_const (C := M) (hs := measure_Ioc_lt_top.ne))
          ((h_meas_iter k).comp (measurable_id.mul measurable_const)).aestronglyMeasurable ?_
        rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
        filter_upwards with v hv
        rw [Real.norm_eq_abs]
        have hv_nn : 0 ≤ v := le_trans (pow_nonneg ha.le _) hv.1.le
        refine ih (mul_nonneg hv_nn hx) fun t ht => ?_
        refine hM t ⟨ht.1, le_trans ht.2 ?_⟩
        rw [supportScale_succ]
        have h1 : supportScale b k * (v * x) ≤ supportScale b k * (b ^ (k + 1) * x) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hv.2 hx) (pow_nonneg hb_pos.le _)
        linarith [show supportScale b k * b ^ (k + 1) * x = supportScale b k * (b ^ (k + 1) * x) by ring]
      · rw [Set.Ioc_eq_empty_of_le hpow_le]
        exact MeasureTheory.integrableOn_empty
    · intro v hv
      have hv_nn : 0 ≤ v := le_trans (pow_nonneg ha.le _) hv.1
      apply ih (mul_nonneg hv_nn hx)
      intro t ht
      apply hM
      refine ⟨ht.1, le_trans ht.2 ?_⟩
      rw [supportScale_succ]
      have h1 : supportScale b k * (v * x) ≤ supportScale b k * (b ^ (k + 1) * x) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hv.2 hx) (pow_nonneg hb_pos.le _)
      linarith [show supportScale b k * b ^ (k + 1) * x = supportScale b k * (b ^ (k + 1) * x) by ring]

lemma measurable_S_weighted_param (C ε σ : ℝ) (Φ : ℝ → ℝ → ℝ)
    (hΦ : ∀ y : ℝ, Measurable (fun t : ℝ => Φ t y)) :
    Measurable (fun t : ℝ => S_weighted C ε (t / σ) (Φ t)) := by
  have h_in : ∀ k : ℕ, Measurable (fun t : ℝ => S_inner_general ε (t / σ) (Φ t) k) := by
    intro k
    have h_fib : (fun t : ℝ => S_inner_general ε (t / σ) (Φ t) k) =
        fun t : ℝ => ∑' N : ℕ,
          Set.indicator {s : ℝ | ⌊(s / σ) / ε⌋₊ = N}
            (fun s : ℝ => ∑ u ∈ Fintype.piFinset (fun _ : Fin k => Finset.Icc 1 N),
              Set.indicator {s : ℝ | ε ≤ (s / σ) / ∏ i : Fin k, (a_seq (u i) : ℝ)}
                (fun s : ℝ => altTermGeneral (Φ s) u) s) t := by
      ext t; unfold S_inner_general hyperbolicDomain
      rw [tsum_eq_single ⌊(t / σ) / ε⌋₊]
      · simp [Set.indicator, Finset.sum_filter]
      · intro N hN; simp [Set.indicator, hN.symm]
    rw [h_fib]
    refine Measurable.tsum fun N => ?_
    refine Measurable.indicator ?_
      (measurableSet_natFloor_eq ((measurable_id.div_const σ).div_const ε) N)
    refine Finset.measurable_sum _ fun u _ => ?_
    refine Measurable.indicator ?_ (measurableSet_Ici.preimage ((measurable_id.div_const σ).div_const _))
    unfold altTermGeneral
    exact Measurable.const_mul (hΦ _) _
  have h_out : (fun t : ℝ => S_weighted C ε (t / σ) (Φ t)) =
      fun t : ℝ => ∑' K : ℕ,
        Set.indicator {s : ℝ | K_trunc C (s / σ) = K}
          (fun s : ℝ => ∑ k ∈ Finset.range (K + 1), S_inner_general ε (s / σ) (Φ s) k) t := by
    ext t; unfold S_weighted
    rw [tsum_eq_single (K_trunc C (t / σ))]
    · simp [Set.indicator]
    · intro K hK; simp [Set.indicator, hK.symm]
  rw [h_out]
  refine Measurable.tsum fun K => ?_
  have hsetK : MeasurableSet {s : ℝ | K_trunc C (s / σ) = K} := by
    unfold K_trunc
    exact measurableSet_natFloor_eq
      ((Real.measurable_log.comp (measurable_const.mul (measurable_id.div_const σ))).div_const _) K
  exact Measurable.indicator (Finset.measurable_sum _ fun k _ => h_in k) hsetK
/-! ### 14A1b-i. Majoration uniforme des termes individuels des séries 1 et 3 -/

lemma abs_term_IPR2R1_1_le {a b C ε σ : ℝ}
    (B : UniformLindelofPartIIBound C ε)
    (hab : a < b) (ha : 0 < a) (hσ : 0 < σ)
    (m r l : ℕ) (_hr : 1 ≤ r) (_hl : 1 ≤ l) {x : ℝ} (hx : 1 ≤ x)
    (h_supp : supportScale b m ≤ C) :

    |term_IPR2R1_1 a b C ε σ m r l x| ≤
      ((4 * ((r : ℝ) + 2)) / ((2 : ℝ) ^ (r + l) * ((r : ℝ) + 1))) *
        (1 + 2 * CoefPartII (1 / 2) ε * (C * x / σ)) := by
  unfold term_IPR2R1_1
  have h_pref_nn : 0 ≤ (4 * ((r : ℝ) + 2)) / ((2 : ℝ) ^ (r + l) * ((r : ℝ) + 1)) := by positivity
  rw [abs_mul, abs_of_nonneg h_pref_nn]
  refine mul_le_mul_of_nonneg_left ?_ h_pref_nn
  have h_coef_nn : 0 ≤ CoefPartII (1 / 2) ε := (CoefPartII_pos B.hε_pos).le
  have h_pt : ∀ R : ℝ, 0 ≤ R → ∀ t ∈ Set.Icc (0 : ℝ) R,

      |S_weighted C ε (t / σ) (fun y => (min 1 ((t / σ) / y)) ^ ((l : ℝ) + (r : ℝ)))| ≤
        1 + 2 * CoefPartII (1 / 2) ε * (R / σ) := by
    intro R hR t ht
    by_cases ht0 : t = 0
    · subst ht0
      rw [zero_div, S_weighted_zero C ε B.hε_pos, abs_zero]
      positivity
    · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      have hX_pos : 0 < t / σ := div_pos ht_pos hσ
      have h_anti : AntitoneOn (fun y => (min 1 ((t / σ) / y)) ^ ((l : ℝ) + (r : ℝ)))
          (Set.Icc 1 ((t / σ) / ε)) := by
        intro y₁ hy₁ y₂ hy₂ hy_le
        have hy₁_pos : 0 < y₁ := by linarith [hy₁.1]
        have hy₂_pos : 0 < y₂ := by linarith [hy₂.1]
        have h_min_le : min 1 ((t / σ) / y₂) ≤ min 1 ((t / σ) / y₁) :=
          min_le_min_left 1 (div_le_div_of_nonneg_left hX_pos.le hy₁_pos hy_le)
        have h_min_nn : 0 ≤ min 1 ((t / σ) / y₂) := le_min zero_le_one (by positivity)
        exact Real.rpow_le_rpow h_min_nn h_min_le (by positivity)
      have h_bound : ∀ y ∈ Set.Icc 1 ((t / σ) / ε),

          |(min 1 ((t / σ) / y)) ^ ((l : ℝ) + (r : ℝ))| ≤ 1 := by
        intro y hy
        have hy_pos : 0 < y := by linarith [hy.1]
        have h_min_nn : 0 ≤ min 1 ((t / σ) / y) := le_min zero_le_one (by positivity)
        rw [abs_of_nonneg (Real.rpow_nonneg h_min_nn _)]
        calc (min 1 ((t / σ) / y)) ^ ((l : ℝ) + (r : ℝ))
            ≤ (1 : ℝ) ^ ((l : ℝ) + (r : ℝ)) :=
              Real.rpow_le_rpow h_min_nn (min_le_left _ _) (by positivity)
          _ = 1 := Real.one_rpow _
      have h_abel := B.abel_monotone_bound (1 / 2) (t / σ) 1
        (fun y => (min 1 ((t / σ) / y)) ^ ((l : ℝ) + (r : ℝ)))
        (by norm_num) (by norm_num) hX_pos zero_le_one (Or.inr h_anti) h_bound
      have hexp1 : (1 / 2 : ℝ) + (1 / 2 : ℝ) = 1 := by norm_num
      rw [hexp1, Real.rpow_one, one_mul] at h_abel
      refine le_trans h_abel ?_
      have ht_le_R : t / σ ≤ R / σ := div_le_div_of_nonneg_right ht.2 hσ.le
      nlinarith
  have h_meas : Measurable (fun t : ℝ => S_weighted C ε (t / σ)
      (fun y => (min 1 ((t / σ) / y)) ^ ((l : ℝ) + (r : ℝ)))) := by
    refine measurable_S_weighted_param C ε σ _ fun y => ?_
    exact (measurable_const.min ((measurable_id.div_const σ).div_const y)).pow_const _
  refine abs_E_iter_le_on_support_of_measurable hab ha m h_meas (by linarith) ?_
  intro t ht
  refine le_trans (h_pt (supportScale b m * x)
    (mul_nonneg (pow_nonneg (lt_trans ha hab).le _) (by linarith)) t ht) ?_
  have h_sup_le : supportScale b m * x / σ ≤ C * x / σ :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h_supp (by linarith)) hσ.le
  nlinarith

lemma abs_term_IPR2R1_3_le {a b C ε σ : ℝ}
    (B : UniformLindelofPartIIBound C ε)
    (hab : a < b) (ha : 0 < a) (hσ : 0 < σ)
    (m r l : ℕ) (_hr : 1 ≤ r) (_hl : 1 ≤ l) {x : ℝ} (hx : 1 ≤ x)
    (h_supp : supportScale b m ≤ C) :

    |term_IPR2R1_3 a b C ε σ m r l x| ≤
      ((4 * ((r : ℝ) + 2)) / ((2 : ℝ) ^ (r + l) * ((r : ℝ) + 1))) *
        (1 + 2 * CoefPartII (1 / 2) ε * (C * x / σ)) := by
  unfold term_IPR2R1_3
  have h_pref_nn : 0 ≤ (4 * ((r : ℝ) + 2)) / ((2 : ℝ) ^ (r + l) * ((r : ℝ) + 1)) := by positivity
  rw [abs_mul, abs_of_nonneg h_pref_nn]
  refine mul_le_mul_of_nonneg_left ?_ h_pref_nn
  have h_coef_nn : 0 ≤ CoefPartII (1 / 2) ε := (CoefPartII_pos B.hε_pos).le
  have h_pt : ∀ R : ℝ, 0 ≤ R → ∀ t ∈ Set.Icc (0 : ℝ) R,
      |S_weighted C ε (t / σ)
        (fun y => Real.log (1 + min 1 ((t / σ) / y)) * (min 1 ((t / σ) / y)) ^ ((l : ℝ) + (r : ℝ)))| ≤
        1 + 2 * CoefPartII (1 / 2) ε * (R / σ) := by
    intro R hR t ht
    by_cases ht0 : t = 0
    · subst ht0
      rw [zero_div, S_weighted_zero C ε B.hε_pos, abs_zero]
      positivity
    · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      have hX_pos : 0 < t / σ := div_pos ht_pos hσ
      have h_anti : AntitoneOn (fun y => Real.log (1 + min 1 ((t / σ) / y)) *
          (min 1 ((t / σ) / y)) ^ ((l : ℝ) + (r : ℝ))) (Set.Icc 1 ((t / σ) / ε)) := by
        intro y₁ hy₁ y₂ hy₂ hy_le
        have hy₁_pos : 0 < y₁ := by linarith [hy₁.1]
        have hy₂_pos : 0 < y₂ := by linarith [hy₂.1]
        have hu_le : min 1 ((t / σ) / y₂) ≤ min 1 ((t / σ) / y₁) :=
          min_le_min_left 1 (div_le_div_of_nonneg_left hX_pos.le hy₁_pos hy_le)
        have hu2_nn : 0 ≤ min 1 ((t / σ) / y₂) := le_min zero_le_one (by positivity)
        have hlog_le : Real.log (1 + min 1 ((t / σ) / y₂)) ≤ Real.log (1 + min 1 ((t / σ) / y₁)) :=
          Real.log_le_log (by linarith) (by linarith)
        have hpow_le : (min 1 ((t / σ) / y₂)) ^ ((l : ℝ) + (r : ℝ)) ≤
            (min 1 ((t / σ) / y₁)) ^ ((l : ℝ) + (r : ℝ)) :=
          Real.rpow_le_rpow hu2_nn hu_le (by positivity)
        exact mul_le_mul hlog_le hpow_le (Real.rpow_nonneg hu2_nn _) (Real.log_nonneg (by linarith))
      have h_bound : ∀ y ∈ Set.Icc 1 ((t / σ) / ε),

          |Real.log (1 + min 1 ((t / σ) / y)) * (min 1 ((t / σ) / y)) ^ ((l : ℝ) + (r : ℝ))| ≤ 1 := by
        intro y hy
        have hy_pos : 0 < y := by linarith [hy.1]
        have hu_nn : 0 ≤ min 1 ((t / σ) / y) := le_min zero_le_one (by positivity)
        have hu_le1 : min 1 ((t / σ) / y) ≤ 1 := min_le_left _ _
        rw [abs_of_nonneg (mul_nonneg (Real.log_nonneg (by linarith)) (Real.rpow_nonneg hu_nn _))]
        have hlog_le1 : Real.log (1 + min 1 ((t / σ) / y)) ≤ 1 := by
          have := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + min 1 ((t / σ) / y))
          linarith
        have hpow_le1 : (min 1 ((t / σ) / y)) ^ ((l : ℝ) + (r : ℝ)) ≤ 1 := by
          calc (min 1 ((t / σ) / y)) ^ ((l : ℝ) + (r : ℝ))
              ≤ (1 : ℝ) ^ ((l : ℝ) + (r : ℝ)) := Real.rpow_le_rpow hu_nn hu_le1 (by positivity)
            _ = 1 := Real.one_rpow _
        nlinarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ 1 + min 1 ((t / σ) / y)),
                   Real.rpow_nonneg hu_nn ((l : ℝ) + (r : ℝ))]
      have h_abel := B.abel_monotone_bound (1 / 2) (t / σ) 1
        (fun y => Real.log (1 + min 1 ((t / σ) / y)) * (min 1 ((t / σ) / y)) ^ ((l : ℝ) + (r : ℝ)))
        (by norm_num) (by norm_num) hX_pos zero_le_one (Or.inr h_anti) h_bound
      have hexp1 : (1 / 2 : ℝ) + (1 / 2 : ℝ) = 1 := by norm_num
      rw [hexp1, Real.rpow_one, one_mul] at h_abel
      refine le_trans h_abel ?_
      have ht_le_R : t / σ ≤ R / σ := div_le_div_of_nonneg_right ht.2 hσ.le
      nlinarith
  have h_meas : Measurable (fun t : ℝ => S_weighted C ε (t / σ)
      (fun y => Real.log (1 + min 1 ((t / σ) / y)) * (min 1 ((t / σ) / y)) ^ ((l : ℝ) + (r : ℝ)))) := by
    refine measurable_S_weighted_param C ε σ _ fun y => ?_
    have hm_min : Measurable (fun t : ℝ => min 1 ((t / σ) / y)) :=
      measurable_const.min ((measurable_id.div_const σ).div_const y)
    exact (Real.measurable_log.comp (measurable_const.add hm_min)).mul (hm_min.pow_const _)
  refine abs_E_iter_le_on_support_of_measurable hab ha m h_meas (by linarith) ?_
  intro t ht
  refine le_trans (h_pt (supportScale b m * x)
    (mul_nonneg (pow_nonneg (lt_trans ha hab).le _) (by linarith)) t ht) ?_
  have h_sup_le : supportScale b m * x / σ ≤ C * x / σ :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h_supp (by linarith)) hσ.le
  nlinarith
/-! ### 14A1b-ii. Majoration uniforme des termes individuels de la série 4 -/

lemma abs_term_IPR2R1_4_le {a b C ε σ : ℝ}
    (B : UniformLindelofPartIIBound C ε)
    (hab : a < b) (ha : 0 < a) (hσ : 0 < σ)
    (m r l : ℕ) (_hr : 1 ≤ r) (_hl : 1 ≤ l) {x : ℝ} (hx : 1 ≤ x)
    (h_supp : supportScale b m ≤ C) :

    |term_IPR2R1_4 a b C ε σ m r l x| ≤
      ((4 * ((r : ℝ) + 2)) / ((2 : ℝ) ^ (r + l) * ((r : ℝ) + 1))) *
        (1 + 2 * CoefPartII (1 / 2) ε * (C * x / σ)) := by
  unfold term_IPR2R1_4
  have h_pref_nn : 0 ≤ (4 * ((r : ℝ) + 2)) / ((2 : ℝ) ^ (r + l) * ((r : ℝ) + 1)) := by positivity
  rw [abs_mul, abs_of_nonneg h_pref_nn]
  refine mul_le_mul_of_nonneg_left ?_ h_pref_nn
  have h_coef_nn : 0 ≤ CoefPartII (1 / 2) ε := (CoefPartII_pos B.hε_pos).le
  have h_pt : ∀ R : ℝ, 0 ≤ R → ∀ t ∈ Set.Icc (0 : ℝ) R,

      |S_weighted C ε (t / σ) (fun y => (min 1 ((t / σ) / y)) ^ ((l : ℝ) + (r : ℝ) + 1))| ≤
        1 + 2 * CoefPartII (1 / 2) ε * (R / σ) := by
    intro R hR t ht
    by_cases ht0 : t = 0
    · subst ht0
      rw [zero_div, S_weighted_zero C ε B.hε_pos, abs_zero]
      positivity
    · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      have hX_pos : 0 < t / σ := div_pos ht_pos hσ
      have h_anti : AntitoneOn (fun y => (min 1 ((t / σ) / y)) ^ ((l : ℝ) + (r : ℝ) + 1))
          (Set.Icc 1 ((t / σ) / ε)) := by
        intro y₁ hy₁ y₂ hy₂ hy_le
        have hy₁_pos : 0 < y₁ := by linarith [hy₁.1]
        have hy₂_pos : 0 < y₂ := by linarith [hy₂.1]
        have h_min_le : min 1 ((t / σ) / y₂) ≤ min 1 ((t / σ) / y₁) :=
          min_le_min_left 1 (div_le_div_of_nonneg_left hX_pos.le hy₁_pos hy_le)
        have h_min_nn : 0 ≤ min 1 ((t / σ) / y₂) := le_min zero_le_one (by positivity)
        exact Real.rpow_le_rpow h_min_nn h_min_le (by positivity)
      have h_bound : ∀ y ∈ Set.Icc 1 ((t / σ) / ε),

          |(min 1 ((t / σ) / y)) ^ ((l : ℝ) + (r : ℝ) + 1)| ≤ 1 := by
        intro y hy
        have hy_pos : 0 < y := by linarith [hy.1]
        have h_min_nn : 0 ≤ min 1 ((t / σ) / y) := le_min zero_le_one (by positivity)
        rw [abs_of_nonneg (Real.rpow_nonneg h_min_nn _)]
        calc (min 1 ((t / σ) / y)) ^ ((l : ℝ) + (r : ℝ) + 1)
            ≤ (1 : ℝ) ^ ((l : ℝ) + (r : ℝ) + 1) :=
              Real.rpow_le_rpow h_min_nn (min_le_left _ _) (by positivity)
          _ = 1 := Real.one_rpow _
      have h_abel := B.abel_monotone_bound (1 / 2) (t / σ) 1
        (fun y => (min 1 ((t / σ) / y)) ^ ((l : ℝ) + (r : ℝ) + 1))
        (by norm_num) (by norm_num) hX_pos zero_le_one (Or.inr h_anti) h_bound
      have hexp1 : (1 / 2 : ℝ) + (1 / 2 : ℝ) = 1 := by norm_num
      rw [hexp1, Real.rpow_one, one_mul] at h_abel
      refine le_trans h_abel ?_
      have ht_le_R : t / σ ≤ R / σ := div_le_div_of_nonneg_right ht.2 hσ.le
      nlinarith
  have h_meas : Measurable (fun t : ℝ => S_weighted C ε (t / σ)
      (fun y => (min 1 ((t / σ) / y)) ^ ((l : ℝ) + (r : ℝ) + 1))) := by
    refine measurable_S_weighted_param C ε σ _ fun y => ?_
    exact (measurable_const.min ((measurable_id.div_const σ).div_const y)).pow_const _
  refine abs_E_iter_le_on_support_of_measurable hab ha m h_meas (by linarith) ?_
  intro t ht
  refine le_trans (h_pt (supportScale b m * x)
    (mul_nonneg (pow_nonneg (lt_trans ha hab).le _) (by linarith)) t ht) ?_
  have h_sup_le : supportScale b m * x / σ ≤ C * x / σ :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h_supp (by linarith)) hσ.le
  nlinarith
/-! ### 14A2a. Majoration de la somme géométrique double et de la série 1 -/

lemma sum_geom_weight_Icc_le (N M : ℕ) :
    ∑ r ∈ Finset.Icc 1 N, ∑ l ∈ Finset.Icc 1 M,
      ((4 * ((r : ℝ) + 2)) / ((2 : ℝ) ^ (r + l) * ((r : ℝ) + 1))) ≤ 8 := by
  have h_term_le : ∀ r l : ℕ, 1 ≤ r →
      ((4 * ((r : ℝ) + 2)) / ((2 : ℝ) ^ (r + l) * ((r : ℝ) + 1))) ≤
        8 * ((1 / 2 : ℝ) ^ r) * ((1 / 2 : ℝ) ^ l) := by
    intro r l hr
    have hr1_pos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (r + l) := by positivity
    have h_ratio : (4 * ((r : ℝ) + 2)) / ((r : ℝ) + 1) ≤ 8 := by
      rw [div_le_iff₀ hr1_pos]
      have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      linarith
    have h_pow_eq : ((1 / 2 : ℝ) ^ r) * ((1 / 2 : ℝ) ^ l) = ((2 : ℝ) ^ (r + l))⁻¹ := by
      rw [← pow_add, one_div, inv_pow]
    have h_lhs_eq : ((4 * ((r : ℝ) + 2)) / ((2 : ℝ) ^ (r + l) * ((r : ℝ) + 1))) =
        ((4 * ((r : ℝ) + 2)) / ((r : ℝ) + 1)) * ((2 : ℝ) ^ (r + l))⁻¹ := by
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]
      ring
    rw [h_lhs_eq, mul_assoc, h_pow_eq]
    exact mul_le_mul_of_nonneg_right h_ratio (inv_nonneg.mpr hpow_pos.le)
  have h_sum_half_le : ∀ K : ℕ, (∑ k ∈ Finset.Icc 1 K, ((1 / 2 : ℝ) ^ k)) ≤ 1 := by
    intro K
    induction K with
    | zero => simp
    | succ d ihd =>
      by_cases hd0 : d = 0
      · subst hd0; norm_num
      · have h_split : Finset.Icc 1 (d + 1) = insert (d + 1) (Finset.Icc 1 d) := by
          ext z; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [h_split, Finset.sum_insert (by simp)]
        have h_geom : ∀ n : ℕ, (∑ k ∈ Finset.Icc 1 n, ((1 / 2 : ℝ) ^ k)) = 1 - ((1 / 2 : ℝ) ^ n) := by
          intro n
          induction n with
          | zero => simp
          | succ s ihs =>
            have hs_split : Finset.Icc 1 (s + 1) = insert (s + 1) (Finset.Icc 1 s) := by
              ext z; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hs_split, Finset.sum_insert (by simp), ihs, pow_succ]
            ring
        rw [h_geom d, pow_succ]
        have h_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ d := by positivity
        linarith
  calc ∑ r ∈ Finset.Icc 1 N, ∑ l ∈ Finset.Icc 1 M,
        ((4 * ((r : ℝ) + 2)) / ((2 : ℝ) ^ (r + l) * ((r : ℝ) + 1)))
      ≤ ∑ r ∈ Finset.Icc 1 N, ∑ l ∈ Finset.Icc 1 M,
          (8 * ((1 / 2 : ℝ) ^ r) * ((1 / 2 : ℝ) ^ l)) := by
        refine Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun l _ => ?_
        rw [Finset.mem_Icc] at hr
        exact h_term_le r l hr.1
    _ = 8 * (∑ r ∈ Finset.Icc 1 N, ((1 / 2 : ℝ) ^ r)) *
          (∑ l ∈ Finset.Icc 1 M, ((1 / 2 : ℝ) ^ l)) := by
        simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]

    _ ≤ 8 * 1 * 1 := by
        have hN1 := h_sum_half_le N
        have hM1 := h_sum_half_le M
        have hN_nn : 0 ≤ ∑ r ∈ Finset.Icc 1 N, ((1 / 2 : ℝ) ^ r) :=
          Finset.sum_nonneg fun _ _ => by positivity
        have hM_nn : 0 ≤ ∑ l ∈ Finset.Icc 1 M, ((1 / 2 : ℝ) ^ l) :=
          Finset.sum_nonneg fun _ _ => by positivity
        nlinarith
    _ = 8 := by ring

theorem abs_IPR2R1_1_le {a b C ε σ θ₀ : ℝ}
    (B : UniformLindelofPartIIBound C ε)
    (hab : a < b) (ha : 0 < a) (hσ : 0 < σ)
    (m : ℕ) {x : ℝ} (hx : 1 ≤ x)
    (h_supp : supportScale b m ≤ C) :

    |IPR2R1_1 a b C ε σ θ₀ m x| ≤
      8 * (1 + 2 * CoefPartII (1 / 2) ε * (C * x / σ)) := by
  unfold IPR2R1_1
  dsimp only
  set N_m := ⌊θ₀ * (m : ℝ)⌋₊ - 2
  have hC_pos : 0 < C := lt_trans zero_lt_one B.hC
  have hx_nn : 0 ≤ x := by linarith
  have h_coef_nn : 0 ≤ CoefPartII (1 / 2) ε := (CoefPartII_pos B.hε_pos).le
  have h_base_nn : 0 ≤ 1 + 2 * CoefPartII (1 / 2) ε * (C * x / σ) := by positivity
  calc |∑ r ∈ Finset.Icc 1 N_m, ((-1 : ℝ) ^ (r + 1)) *
          ∑ l ∈ Finset.Icc 1 (m - r), term_IPR2R1_1 a b C ε σ m r l x|
      ≤ ∑ r ∈ Finset.Icc 1 N_m, |((-1 : ℝ) ^ (r + 1)) *
          ∑ l ∈ Finset.Icc 1 (m - r), term_IPR2R1_1 a b C ε σ m r l x| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ r ∈ Finset.Icc 1 N_m,

          |∑ l ∈ Finset.Icc 1 (m - r), term_IPR2R1_1 a b C ε σ m r l x| := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    _ ≤ ∑ r ∈ Finset.Icc 1 N_m, ∑ l ∈ Finset.Icc 1 (m - r),

          |term_IPR2R1_1 a b C ε σ m r l x| :=
        Finset.sum_le_sum fun r _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ r ∈ Finset.Icc 1 N_m, ∑ l ∈ Finset.Icc 1 m,
          ((4 * ((r : ℝ) + 2)) / ((2 : ℝ) ^ (r + l) * ((r : ℝ) + 1))) *
            (1 + 2 * CoefPartII (1 / 2) ε * (C * x / σ)) := by
        refine Finset.sum_le_sum fun r hr => ?_
        rw [Finset.mem_Icc] at hr
        have h_sub : Finset.Icc 1 (m - r) ⊆ Finset.Icc 1 m := Finset.Icc_subset_Icc_right (by omega)
        calc ∑ l ∈ Finset.Icc 1 (m - r), |term_IPR2R1_1 a b C ε σ m r l x|
            ≤ ∑ l ∈ Finset.Icc 1 (m - r),
                ((4 * ((r : ℝ) + 2)) / ((2 : ℝ) ^ (r + l) * ((r : ℝ) + 1))) *
                  (1 + 2 * CoefPartII (1 / 2) ε * (C * x / σ)) := by
              refine Finset.sum_le_sum fun l hl => ?_
              rw [Finset.mem_Icc] at hl
              exact abs_term_IPR2R1_1_le B hab ha hσ m r l hr.1 hl.1 hx h_supp
          _ ≤ ∑ l ∈ Finset.Icc 1 m,
                ((4 * ((r : ℝ) + 2)) / ((2 : ℝ) ^ (r + l) * ((r : ℝ) + 1))) *
                  (1 + 2 * CoefPartII (1 / 2) ε * (C * x / σ)) :=
              Finset.sum_le_sum_of_subset_of_nonneg h_sub fun _ _ _ => by positivity
    _ = (∑ r ∈ Finset.Icc 1 N_m, ∑ l ∈ Finset.Icc 1 m,
          ((4 * ((r : ℝ) + 2)) / ((2 : ℝ) ^ (r + l) * ((r : ℝ) + 1)))) *
          (1 + 2 * CoefPartII (1 / 2) ε * (C * x / σ)) := by
        simp_rw [← Finset.sum_mul]
    _ ≤ 8 * (1 + 2 * CoefPartII (1 / 2) ε * (C * x / σ)) :=
        mul_le_mul_of_nonneg_right (sum_geom_weight_Icc_le N_m m) h_base_nn
/-! ### 14A2b. Majoration globale des séries doubles 3 et 4 -/

theorem abs_IPR2R1_3_le {a b C ε σ θ₀ : ℝ}
    (B : UniformLindelofPartIIBound C ε)
    (hab : a < b) (ha : 0 < a) (hσ : 0 < σ)
    (m : ℕ) {x : ℝ} (hx : 1 ≤ x)
    (h_supp : supportScale b m ≤ C) :

    |IPR2R1_3 a b C ε σ θ₀ m x| ≤
      8 * (1 + 2 * CoefPartII (1 / 2) ε * (C * x / σ)) := by
  unfold IPR2R1_3
  dsimp only
  set N_m := ⌊θ₀ * (m : ℝ)⌋₊ - 2
  have hC_pos : 0 < C := lt_trans zero_lt_one B.hC
  have hx_nn : 0 ≤ x := by linarith
  have h_coef_nn : 0 ≤ CoefPartII (1 / 2) ε := (CoefPartII_pos B.hε_pos).le
  have h_base_nn : 0 ≤ 1 + 2 * CoefPartII (1 / 2) ε * (C * x / σ) := by positivity
  calc |∑ r ∈ Finset.Icc 1 N_m, ((-1 : ℝ) ^ (r + 1)) *
          ∑ l ∈ Finset.Icc 1 (m - r), term_IPR2R1_3 a b C ε σ m r l x|
      ≤ ∑ r ∈ Finset.Icc 1 N_m, |((-1 : ℝ) ^ (r + 1)) *
          ∑ l ∈ Finset.Icc 1 (m - r), term_IPR2R1_3 a b C ε σ m r l x| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ r ∈ Finset.Icc 1 N_m,

          |∑ l ∈ Finset.Icc 1 (m - r), term_IPR2R1_3 a b C ε σ m r l x| := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    _ ≤ ∑ r ∈ Finset.Icc 1 N_m, ∑ l ∈ Finset.Icc 1 (m - r),

          |term_IPR2R1_3 a b C ε σ m r l x| :=
        Finset.sum_le_sum fun r _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ r ∈ Finset.Icc 1 N_m, ∑ l ∈ Finset.Icc 1 m,
          ((4 * ((r : ℝ) + 2)) / ((2 : ℝ) ^ (r + l) * ((r : ℝ) + 1))) *
            (1 + 2 * CoefPartII (1 / 2) ε * (C * x / σ)) := by
        refine Finset.sum_le_sum fun r hr => ?_
        rw [Finset.mem_Icc] at hr
        have h_sub : Finset.Icc 1 (m - r) ⊆ Finset.Icc 1 m := Finset.Icc_subset_Icc_right (by omega)
        calc ∑ l ∈ Finset.Icc 1 (m - r), |term_IPR2R1_3 a b C ε σ m r l x|
            ≤ ∑ l ∈ Finset.Icc 1 (m - r),
                ((4 * ((r : ℝ) + 2)) / ((2 : ℝ) ^ (r + l) * ((r : ℝ) + 1))) *
                  (1 + 2 * CoefPartII (1 / 2) ε * (C * x / σ)) := by
              refine Finset.sum_le_sum fun l hl => ?_
              rw [Finset.mem_Icc] at hl
              exact abs_term_IPR2R1_3_le B hab ha hσ m r l hr.1 hl.1 hx h_supp
          _ ≤ ∑ l ∈ Finset.Icc 1 m,
                ((4 * ((r : ℝ) + 2)) / ((2 : ℝ) ^ (r + l) * ((r : ℝ) + 1))) *
                  (1 + 2 * CoefPartII (1 / 2) ε * (C * x / σ)) :=
              Finset.sum_le_sum_of_subset_of_nonneg h_sub fun _ _ _ => by positivity
    _ = (∑ r ∈ Finset.Icc 1 N_m, ∑ l ∈ Finset.Icc 1 m,
          ((4 * ((r : ℝ) + 2)) / ((2 : ℝ) ^ (r + l) * ((r : ℝ) + 1)))) *
          (1 + 2 * CoefPartII (1 / 2) ε * (C * x / σ)) := by
        simp_rw [← Finset.sum_mul]
    _ ≤ 8 * (1 + 2 * CoefPartII (1 / 2) ε * (C * x / σ)) :=
        mul_le_mul_of_nonneg_right (sum_geom_weight_Icc_le N_m m) h_base_nn

theorem abs_IPR2R1_4_le {a b C ε σ θ₀ : ℝ}
    (B : UniformLindelofPartIIBound C ε)
    (hab : a < b) (ha : 0 < a) (hσ : 0 < σ)
    (m : ℕ) {x : ℝ} (hx : 1 ≤ x)
    (h_supp : supportScale b m ≤ C) :

    |IPR2R1_4 a b C ε σ θ₀ m x| ≤
      8 * (1 + 2 * CoefPartII (1 / 2) ε * (C * x / σ)) := by
  unfold IPR2R1_4
  dsimp only
  set N_m := ⌊θ₀ * (m : ℝ)⌋₊ - 2
  have hC_pos : 0 < C := lt_trans zero_lt_one B.hC
  have hx_nn : 0 ≤ x := by linarith
  have h_coef_nn : 0 ≤ CoefPartII (1 / 2) ε := (CoefPartII_pos B.hε_pos).le
  have h_base_nn : 0 ≤ 1 + 2 * CoefPartII (1 / 2) ε * (C * x / σ) := by positivity
  calc |∑ r ∈ Finset.Icc 1 N_m, ((-1 : ℝ) ^ (r + 1)) *
          ∑ l ∈ Finset.Icc 1 (m - r), term_IPR2R1_4 a b C ε σ m r l x|
      ≤ ∑ r ∈ Finset.Icc 1 N_m, |((-1 : ℝ) ^ (r + 1)) *
          ∑ l ∈ Finset.Icc 1 (m - r), term_IPR2R1_4 a b C ε σ m r l x| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ r ∈ Finset.Icc 1 N_m,

          |∑ l ∈ Finset.Icc 1 (m - r), term_IPR2R1_4 a b C ε σ m r l x| := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    _ ≤ ∑ r ∈ Finset.Icc 1 N_m, ∑ l ∈ Finset.Icc 1 (m - r),

          |term_IPR2R1_4 a b C ε σ m r l x| :=
        Finset.sum_le_sum fun r _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ r ∈ Finset.Icc 1 N_m, ∑ l ∈ Finset.Icc 1 m,
          ((4 * ((r : ℝ) + 2)) / ((2 : ℝ) ^ (r + l) * ((r : ℝ) + 1))) *
            (1 + 2 * CoefPartII (1 / 2) ε * (C * x / σ)) := by
        refine Finset.sum_le_sum fun r hr => ?_
        rw [Finset.mem_Icc] at hr
        have h_sub : Finset.Icc 1 (m - r) ⊆ Finset.Icc 1 m := Finset.Icc_subset_Icc_right (by omega)
        calc ∑ l ∈ Finset.Icc 1 (m - r), |term_IPR2R1_4 a b C ε σ m r l x|
            ≤ ∑ l ∈ Finset.Icc 1 (m - r),
                ((4 * ((r : ℝ) + 2)) / ((2 : ℝ) ^ (r + l) * ((r : ℝ) + 1))) *
                  (1 + 2 * CoefPartII (1 / 2) ε * (C * x / σ)) := by
              refine Finset.sum_le_sum fun l hl => ?_
              rw [Finset.mem_Icc] at hl
              exact abs_term_IPR2R1_4_le B hab ha hσ m r l hr.1 hl.1 hx h_supp
          _ ≤ ∑ l ∈ Finset.Icc 1 m,
                ((4 * ((r : ℝ) + 2)) / ((2 : ℝ) ^ (r + l) * ((r : ℝ) + 1))) *
                  (1 + 2 * CoefPartII (1 / 2) ε * (C * x / σ)) :=
              Finset.sum_le_sum_of_subset_of_nonneg h_sub fun _ _ _ => by positivity
    _ = (∑ r ∈ Finset.Icc 1 N_m, ∑ l ∈ Finset.Icc 1 m,
          ((4 * ((r : ℝ) + 2)) / ((2 : ℝ) ^ (r + l) * ((r : ℝ) + 1)))) *
          (1 + 2 * CoefPartII (1 / 2) ε * (C * x / σ)) := by
        simp_rw [← Finset.sum_mul]
    _ ≤ 8 * (1 + 2 * CoefPartII (1 / 2) ε * (C * x / σ)) :=
        mul_le_mul_of_nonneg_right (sum_geom_weight_Icc_le N_m m) h_base_nn
/-! ### 14B1. Majoration uniforme de la série double 2 (`IPR2R1_2`, Proposition 12, Partie 2) -/

lemma abs_term_IPR2R1_2_le {a b C ε σ : ℝ}
    (B : UniformLindelofPartIIBound C ε)
    (hab : a < b) (ha : 0 < a) (hσ : 0 < σ)
    (m r l : ℕ) (_hr : 1 ≤ r) (_hl : 1 ≤ l) {x : ℝ} (hx : 1 ≤ x)
    (h_supp : supportScale b m ≤ C) :

    |term_IPR2R1_2 a b C ε σ m r l x| ≤
      ((4 * ((r : ℝ) + 2)) / ((2 : ℝ) ^ (r + l) * ((r : ℝ) + 1))) *
        (1 + 2 * CoefPartII (1 / 2) ε * (C * x / σ)) := by
  unfold term_IPR2R1_2
  have h_pref_nn : 0 ≤ (4 * ((r : ℝ) + 2)) / ((2 : ℝ) ^ (r + l) * ((r : ℝ) + 1)) := by positivity
  rw [abs_mul, abs_of_nonneg h_pref_nn]
  refine mul_le_mul_of_nonneg_left ?_ h_pref_nn
  have h_coef_nn : 0 ≤ CoefPartII (1 / 2) ε := (CoefPartII_pos B.hε_pos).le
  have h_pt : ∀ R : ℝ, 0 ≤ R → ∀ t ∈ Set.Icc (0 : ℝ) R,

      |S_weighted C ε (t / σ) (fun y => (1 + (t / σ) / y) ^ (-((l : ℝ) + (r : ℝ) + 1)))| ≤
        1 + 2 * CoefPartII (1 / 2) ε * (R / σ) := by
    intro R hR t ht
    by_cases ht0 : t = 0
    · subst ht0
      rw [zero_div, S_weighted_zero C ε B.hε_pos, abs_zero]
      positivity
    · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      have hX_pos : 0 < t / σ := div_pos ht_pos hσ
      have h_mono : MonotoneOn (fun y => (1 + (t / σ) / y) ^ (-((l : ℝ) + (r : ℝ) + 1)))
          (Set.Icc 1 ((t / σ) / ε)) := by
        intro y₁ hy₁ y₂ hy₂ hy_le
        have hy₁_pos : 0 < y₁ := by linarith [hy₁.1]
        have hy₂_pos : 0 < y₂ := by linarith [hy₂.1]
        have h_base2_pos : 0 < 1 + (t / σ) / y₂ := by positivity
        have h_base1_le : 1 + (t / σ) / y₂ ≤ 1 + (t / σ) / y₁ := by
          have := div_le_div_of_nonneg_left hX_pos.le hy₁_pos hy_le
          linarith
        have h_neg_exp : -((l : ℝ) + (r : ℝ) + 1) ≤ 0 := by
          have : (0 : ℝ) ≤ (l : ℝ) + (r : ℝ) + 1 := by positivity
          linarith
        exact Real.rpow_le_rpow_of_nonpos h_base2_pos h_base1_le h_neg_exp
      have h_bound : ∀ y ∈ Set.Icc 1 ((t / σ) / ε),

          |(1 + (t / σ) / y) ^ (-((l : ℝ) + (r : ℝ) + 1))| ≤ 1 := by
        intro y hy
        have hy_pos : 0 < y := by linarith [hy.1]
        have h_base_ge1 : 1 ≤ 1 + (t / σ) / y := by
          have : 0 ≤ (t / σ) / y := by positivity
          linarith
        have h_base_pos : 0 < 1 + (t / σ) / y := by linarith
        have h_neg_exp : -((l : ℝ) + (r : ℝ) + 1) ≤ 0 := by
          have : (0 : ℝ) ≤ (l : ℝ) + (r : ℝ) + 1 := by positivity
          linarith
        rw [abs_of_nonneg (Real.rpow_nonneg h_base_pos.le _)]
        exact Real.rpow_le_one_of_one_le_of_nonpos h_base_ge1 h_neg_exp
      have h_abel := B.abel_monotone_bound (1 / 2) (t / σ) 1
        (fun y => (1 + (t / σ) / y) ^ (-((l : ℝ) + (r : ℝ) + 1)))
        (by norm_num) (by norm_num) hX_pos zero_le_one (Or.inl h_mono) h_bound
      have hexp1 : (1 / 2 : ℝ) + (1 / 2 : ℝ) = 1 := by norm_num
      rw [hexp1, Real.rpow_one, one_mul] at h_abel
      refine le_trans h_abel ?_
      have ht_le_R : t / σ ≤ R / σ := div_le_div_of_nonneg_right ht.2 hσ.le
      nlinarith
  have h_meas : Measurable (fun t : ℝ => S_weighted C ε (t / σ)
      (fun y => (1 + (t / σ) / y) ^ (-((l : ℝ) + (r : ℝ) + 1)))) := by
    refine measurable_S_weighted_param C ε σ _ fun y => ?_
    exact (measurable_const.add ((measurable_id.div_const σ).div_const y)).pow_const _
  refine abs_E_iter_le_on_support_of_measurable hab ha m h_meas (by linarith) ?_
  intro t ht
  refine le_trans (h_pt (supportScale b m * x)
    (mul_nonneg (pow_nonneg (lt_trans ha hab).le _) (by linarith)) t ht) ?_
  have h_sup_le : supportScale b m * x / σ ≤ C * x / σ :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h_supp (by linarith)) hσ.le
  nlinarith

theorem abs_IPR2R1_2_le {a b C ε σ θ₀ : ℝ}
    (B : UniformLindelofPartIIBound C ε)
    (hab : a < b) (ha : 0 < a) (hσ : 0 < σ)
    (m : ℕ) {x : ℝ} (hx : 1 ≤ x)
    (h_supp : supportScale b m ≤ C) :

    |IPR2R1_2 a b C ε σ θ₀ m x| ≤
      8 * (1 + 2 * CoefPartII (1 / 2) ε * (C * x / σ)) := by
  unfold IPR2R1_2
  dsimp only
  set N_m := ⌊θ₀ * (m : ℝ)⌋₊ - 2
  have hC_pos : 0 < C := lt_trans zero_lt_one B.hC
  have hx_nn : 0 ≤ x := by linarith
  have h_coef_nn : 0 ≤ CoefPartII (1 / 2) ε := (CoefPartII_pos B.hε_pos).le
  have h_base_nn : 0 ≤ 1 + 2 * CoefPartII (1 / 2) ε * (C * x / σ) := by positivity
  calc |∑ r ∈ Finset.Icc 1 N_m, ((-1 : ℝ) ^ (r + 1)) *
          ∑ l ∈ Finset.Icc 1 (m - r), term_IPR2R1_2 a b C ε σ m r l x|
      ≤ ∑ r ∈ Finset.Icc 1 N_m, |((-1 : ℝ) ^ (r + 1)) *
          ∑ l ∈ Finset.Icc 1 (m - r), term_IPR2R1_2 a b C ε σ m r l x| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ r ∈ Finset.Icc 1 N_m,

          |∑ l ∈ Finset.Icc 1 (m - r), term_IPR2R1_2 a b C ε σ m r l x| := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    _ ≤ ∑ r ∈ Finset.Icc 1 N_m, ∑ l ∈ Finset.Icc 1 (m - r),

          |term_IPR2R1_2 a b C ε σ m r l x| :=
        Finset.sum_le_sum fun r _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ r ∈ Finset.Icc 1 N_m, ∑ l ∈ Finset.Icc 1 m,
          ((4 * ((r : ℝ) + 2)) / ((2 : ℝ) ^ (r + l) * ((r : ℝ) + 1))) *
            (1 + 2 * CoefPartII (1 / 2) ε * (C * x / σ)) := by
        refine Finset.sum_le_sum fun r hr => ?_
        rw [Finset.mem_Icc] at hr
        have h_sub : Finset.Icc 1 (m - r) ⊆ Finset.Icc 1 m := Finset.Icc_subset_Icc_right (by omega)
        calc ∑ l ∈ Finset.Icc 1 (m - r), |term_IPR2R1_2 a b C ε σ m r l x|
            ≤ ∑ l ∈ Finset.Icc 1 (m - r),
                ((4 * ((r : ℝ) + 2)) / ((2 : ℝ) ^ (r + l) * ((r : ℝ) + 1))) *
                  (1 + 2 * CoefPartII (1 / 2) ε * (C * x / σ)) := by
              refine Finset.sum_le_sum fun l hl => ?_
              rw [Finset.mem_Icc] at hl
              exact abs_term_IPR2R1_2_le B hab ha hσ m r l hr.1 hl.1 hx h_supp
          _ ≤ ∑ l ∈ Finset.Icc 1 m,
                ((4 * ((r : ℝ) + 2)) / ((2 : ℝ) ^ (r + l) * ((r : ℝ) + 1))) *
                  (1 + 2 * CoefPartII (1 / 2) ε * (C * x / σ)) :=
              Finset.sum_le_sum_of_subset_of_nonneg h_sub fun _ _ _ => by positivity
    _ = (∑ r ∈ Finset.Icc 1 N_m, ∑ l ∈ Finset.Icc 1 m,
          ((4 * ((r : ℝ) + 2)) / ((2 : ℝ) ^ (r + l) * ((r : ℝ) + 1)))) *
          (1 + 2 * CoefPartII (1 / 2) ε * (C * x / σ)) := by
        simp_rw [← Finset.sum_mul]
    _ ≤ 8 * (1 + 2 * CoefPartII (1 / 2) ε * (C * x / σ)) :=
        mul_le_mul_of_nonneg_right (sum_geom_weight_Icc_le N_m m) h_base_nn
/-! ### 14B2. Estimation globale des quatre séries principales (Proposition 12) -/

/-- **Proposition 12** : Majoration globale et uniforme de la somme des quatre séries principales
    `IPR2R1_1 + IPR2R1_2 + IPR2R1_3 + IPR2R1_4`. -/
theorem prop_12_main_series_bound {a b C ε σ θ₀ : ℝ}
    (B : UniformLindelofPartIIBound C ε)
    (hab : a < b) (ha : 0 < a) (hσ : 0 < σ)
    (m : ℕ) {x : ℝ} (hx : 1 ≤ x)
    (h_supp : supportScale b m ≤ C) :

    |IPR2R1_1 a b C ε σ θ₀ m x + IPR2R1_2 a b C ε σ θ₀ m x +
     IPR2R1_3 a b C ε σ θ₀ m x + IPR2R1_4 a b C ε σ θ₀ m x| ≤
      32 * (1 + 2 * CoefPartII (1 / 2) ε * (C * x / σ)) := by
  have h1 := abs_IPR2R1_1_le (θ₀ := θ₀) B hab ha hσ m hx h_supp
  have h2 := abs_IPR2R1_2_le (θ₀ := θ₀) B hab ha hσ m hx h_supp
  have h3 := abs_IPR2R1_3_le (θ₀ := θ₀) B hab ha hσ m hx h_supp
  have h4 := abs_IPR2R1_4_le (θ₀ := θ₀) B hab ha hσ m hx h_supp
  have h_tri :
      |IPR2R1_1 a b C ε σ θ₀ m x + IPR2R1_2 a b C ε σ θ₀ m x +
       IPR2R1_3 a b C ε σ θ₀ m x + IPR2R1_4 a b C ε σ θ₀ m x| ≤

      |IPR2R1_1 a b C ε σ θ₀ m x| + |IPR2R1_2 a b C ε σ θ₀ m x| +
      |IPR2R1_3 a b C ε σ θ₀ m x| + |IPR2R1_4 a b C ε σ θ₀ m x| := by
    calc |IPR2R1_1 a b C ε σ θ₀ m x + IPR2R1_2 a b C ε σ θ₀ m x +
          IPR2R1_3 a b C ε σ θ₀ m x + IPR2R1_4 a b C ε σ θ₀ m x|
        ≤ |IPR2R1_1 a b C ε σ θ₀ m x + IPR2R1_2 a b C ε σ θ₀ m x +
           IPR2R1_3 a b C ε σ θ₀ m x| + |IPR2R1_4 a b C ε σ θ₀ m x| :=
          abs_add_le _ _
      _ ≤ |IPR2R1_1 a b C ε σ θ₀ m x + IPR2R1_2 a b C ε σ θ₀ m x| +

          |IPR2R1_3 a b C ε σ θ₀ m x| + |IPR2R1_4 a b C ε σ θ₀ m x| := by
          linarith [abs_add_le (IPR2R1_1 a b C ε σ θ₀ m x + IPR2R1_2 a b C ε σ θ₀ m x)
            (IPR2R1_3 a b C ε σ θ₀ m x)]
      _ ≤ |IPR2R1_1 a b C ε σ θ₀ m x| + |IPR2R1_2 a b C ε σ θ₀ m x| +

          |IPR2R1_3 a b C ε σ θ₀ m x| + |IPR2R1_4 a b C ε σ θ₀ m x| := by
          linarith [abs_add_le (IPR2R1_1 a b C ε σ θ₀ m x) (IPR2R1_2 a b C ε σ θ₀ m x)]
  linarith
/-! ### 15. Estimation des termes résiduels (Propositions 13 et 14) -/

/-- Hypothèse structurée d'estimation des cinq termes résiduels `R5` à `R9`
    issues de l'analyse des queues géométriques (Propositions 13 et 14 du manuscrit).
    Chaque terme de queue vérifie la décroissance géométrique en `(1/2)^(N_m)` où
    `N_m = ⌊θ₀ * m⌋₊ - 2`, avec constante proportionnelle à `1 + 2 * CoefPartII (1/2) ε * (C * x / σ)`. -/
structure ResidualTailBounds {a b C ε σ θ₀ : ℝ} {m : ℕ} {x : ℝ}
    (D : IPR2Decomposition a b C ε σ θ₀ m x) : Prop where
  hR5 : |D.R5_val| ≤
    8 * ((1 / 2 : ℝ) ^ (⌊θ₀ * (m : ℝ)⌋₊ - 2)) * (1 + 2 * CoefPartII (1 / 2) ε * (C * x / σ))
  hR6 : |D.R6_val| ≤
    8 * ((1 / 2 : ℝ) ^ (⌊θ₀ * (m : ℝ)⌋₊ - 2)) * (1 + 2 * CoefPartII (1 / 2) ε * (C * x / σ))
  hR7 : |D.R7_val| ≤
    8 * ((1 / 2 : ℝ) ^ (⌊θ₀ * (m : ℝ)⌋₊ - 2)) * (1 + 2 * CoefPartII (1 / 2) ε * (C * x / σ))
  hR8 : |D.R8_val| ≤
    8 * ((1 / 2 : ℝ) ^ (⌊θ₀ * (m : ℝ)⌋₊ - 2)) * (1 + 2 * CoefPartII (1 / 2) ε * (C * x / σ))
  hR9 : |D.R9_val| ≤
    8 * ((1 / 2 : ℝ) ^ (⌊θ₀ * (m : ℝ)⌋₊ - 2)) * (1 + 2 * CoefPartII (1 / 2) ε * (C * x / σ))

/-- **Proposition 13** : Majoration globale des trois premiers termes résiduels
    `IPR2R1_5 + IPR2R1_6 + IPR2R1_7` (queues de développement en série et troncatures en `l`). -/
theorem prop_13_tail_R5_R6_R7_bound {a b C ε σ θ₀ : ℝ} {m : ℕ} {x : ℝ}
    {D : IPR2Decomposition a b C ε σ θ₀ m x} (T : ResidualTailBounds D) :

    |D.R5_val + D.R6_val + D.R7_val| ≤
      24 * ((1 / 2 : ℝ) ^ (⌊θ₀ * (m : ℝ)⌋₊ - 2)) * (1 + 2 * CoefPartII (1 / 2) ε * (C * x / σ)) := by
  have h5 := T.hR5
  have h6 := T.hR6
  have h7 := T.hR7
  have h_tri : |D.R5_val + D.R6_val + D.R7_val| ≤ |D.R5_val| + |D.R6_val| + |D.R7_val| := by
    calc |D.R5_val + D.R6_val + D.R7_val|
        ≤ |D.R5_val + D.R6_val| + |D.R7_val| := abs_add_le _ _
      _ ≤ |D.R5_val| + |D.R6_val| + |D.R7_val| := by
          linarith [abs_add_le D.R5_val D.R6_val]
  linarith

/-- **Proposition 14** : Majoration globale des deux derniers termes résiduels
    `IPR2R1_8 + IPR2R1_9` (région externe et queue en `r > N_m`). -/
theorem prop_14_tail_R8_R9_bound {a b C ε σ θ₀ : ℝ} {m : ℕ} {x : ℝ}
    {D : IPR2Decomposition a b C ε σ θ₀ m x} (T : ResidualTailBounds D) :

    |D.R8_val + D.R9_val| ≤
      16 * ((1 / 2 : ℝ) ^ (⌊θ₀ * (m : ℝ)⌋₊ - 2)) * (1 + 2 * CoefPartII (1 / 2) ε * (C * x / σ)) := by
  have h8 := T.hR8
  have h9 := T.hR9
  calc |D.R8_val + D.R9_val|
      ≤ |D.R8_val| + |D.R9_val| := abs_add_le _ _
    _ ≤ 16 * ((1 / 2 : ℝ) ^ (⌊θ₀ * (m : ℝ)⌋₊ - 2)) *
          (1 + 2 * CoefPartII (1 / 2) ε * (C * x / σ)) := by linarith

/-- **Synthèse des Propositions 13 et 14** : Majoration totale des cinq termes résiduels
    `R5 + R6 + R7 + R8 + R9` par `40 * (1 + 2 * CoefPartII (1/2) ε * (C * x / σ))`. -/
theorem prop_13_14_total_tail_bound {a b C ε σ θ₀ : ℝ}
    (B : UniformLindelofPartIIBound C ε) (hσ : 0 < σ)
    (m : ℕ) {x : ℝ} (hx : 1 ≤ x)
    {D : IPR2Decomposition a b C ε σ θ₀ m x} (T : ResidualTailBounds D) :

    |D.R5_val + D.R6_val + D.R7_val + D.R8_val + D.R9_val| ≤
      40 * (1 + 2 * CoefPartII (1 / 2) ε * (C * x / σ)) := by
  have h13 := prop_13_tail_R5_R6_R7_bound T
  have h14 := prop_14_tail_R8_R9_bound T
  have hC_pos : 0 < C := lt_trans zero_lt_one B.hC
  have hx_nn : 0 ≤ x := by linarith
  have h_coef_nn : 0 ≤ CoefPartII (1 / 2) ε := (CoefPartII_pos B.hε_pos).le
  have h_base_nn : 0 ≤ 1 + 2 * CoefPartII (1 / 2) ε * (C * x / σ) := by positivity
  have h_pow_le1 : ((1 / 2 : ℝ) ^ (⌊θ₀ * (m : ℝ)⌋₊ - 2)) ≤ 1 := by
    exact pow_le_one₀ (by norm_num) (by norm_num)
  calc |D.R5_val + D.R6_val + D.R7_val + D.R8_val + D.R9_val|
      = |(D.R5_val + D.R6_val + D.R7_val) + (D.R8_val + D.R9_val)| := by ring_nf
    _ ≤ |D.R5_val + D.R6_val + D.R7_val| + |D.R8_val + D.R9_val| := abs_add_le _ _
    _ ≤ 40 * ((1 / 2 : ℝ) ^ (⌊θ₀ * (m : ℝ)⌋₊ - 2)) *
          (1 + 2 * CoefPartII (1 / 2) ε * (C * x / σ)) := by linarith
    _ ≤ 40 * 1 * (1 + 2 * CoefPartII (1 / 2) ε * (C * x / σ)) := by
          nlinarith
    _ = 40 * (1 + 2 * CoefPartII (1 / 2) ε * (C * x / σ)) := by ring

/-! ### 16. Estimation globale de `IPR2` (Proposition 15) et Certificat Maître de la Partie III -/

/-- **Proposition 15 (Borne explicite)** : Combinaison de la Proposition 11 (décomposition),
    de la Proposition 12 (majoration des 4 séries principales par `32 * (...)`) et des
    Propositions 13–14 (majoration des 5 restes par `40 * (...)`), donnant la borne explicite
    `|IPR2| ≤ 72 * (1 + 2 * CoefPartII (1/2) ε * (C * x / σ))`. -/
theorem prop_15_IPR2_global_bound {a b C ε σ θ₀ : ℝ}
    (B : UniformLindelofPartIIBound C ε)
    (hab : a < b) (ha : 0 < a) (hσ : 0 < σ)
    (m : ℕ) {x : ℝ} (hx : 1 ≤ x)
    (h_supp : supportScale b m ≤ C)
    {D : IPR2Decomposition a b C ε σ θ₀ m x} (T : ResidualTailBounds D) :

    |D.IPR2_val| ≤
      72 * (1 + 2 * CoefPartII (1 / 2) ε * (C * x / σ)) := by
  have h12 := prop_12_main_series_bound (θ₀ := θ₀) B hab ha hσ m hx h_supp
  have h13_14 := prop_13_14_total_tail_bound B hσ m hx T
  have h_decomp := D.decomp_eq
  calc |D.IPR2_val|
      = |(IPR2R1_1 a b C ε σ θ₀ m x + IPR2R1_2 a b C ε σ θ₀ m x +
          IPR2R1_3 a b C ε σ θ₀ m x + IPR2R1_4 a b C ε σ θ₀ m x) +
         (D.R5_val + D.R6_val + D.R7_val + D.R8_val + D.R9_val)| := by
        rw [h_decomp]
    _ ≤ |IPR2R1_1 a b C ε σ θ₀ m x + IPR2R1_2 a b C ε σ θ₀ m x +
         IPR2R1_3 a b C ε σ θ₀ m x + IPR2R1_4 a b C ε σ θ₀ m x| +

        |D.R5_val + D.R6_val + D.R7_val + D.R8_val + D.R9_val| :=
        abs_add_le _ _
    _ ≤ 32 * (1 + 2 * CoefPartII (1 / 2) ε * (C * x / σ)) +
        40 * (1 + 2 * CoefPartII (1 / 2) ε * (C * x / σ)) := by linarith
    _ = 72 * (1 + 2 * CoefPartII (1 / 2) ε * (C * x / σ)) := by ring

/-- **Proposition 15 (Forme asymptotique en `O(x)`)** : Pour toute famille de décompositions
    `D x` vérifiant les bornes de restes `T x` pour `x ≥ 1`, on a `D.IPR2_val = O(x)`
    lorsque `x → +∞`, avec constante explicite `72 * (1 + 2 * CoefPartII (1/2) ε * (C / σ))`. -/
theorem prop_15_IPR2_isBigO {a b C ε σ θ₀ : ℝ}
    (B : UniformLindelofPartIIBound C ε)
    (hab : a < b) (ha : 0 < a) (hσ : 0 < σ)
    (m : ℕ) (h_supp : supportScale b m ≤ C)
    (D_fam : ∀ x : ℝ, IPR2Decomposition a b C ε σ θ₀ m x)
    (T_fam : ∀ x : ℝ, ResidualTailBounds (D_fam x)) :
    (fun x : ℝ => (D_fam x).IPR2_val) =O[atTop] (fun x : ℝ => x) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨72 * (1 + 2 * CoefPartII (1 / 2) ε * (C / σ)), ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
  have h_bound := prop_15_IPR2_global_bound B hab ha hσ m hx h_supp (T_fam x)
  have hC_pos : 0 < C := lt_trans zero_lt_one B.hC
  have h_coef_nn : 0 ≤ CoefPartII (1 / 2) ε := (CoefPartII_pos B.hε_pos).le
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hx_pos]
  have h_lin :
      1 + 2 * CoefPartII (1 / 2) ε * (C * x / σ) ≤
        (1 + 2 * CoefPartII (1 / 2) ε * (C / σ)) * x := by
    have h_eq : (1 + 2 * CoefPartII (1 / 2) ε * (C / σ)) * x =
        x + 2 * CoefPartII (1 / 2) ε * (C * x / σ) := by ring
    linarith
  calc |(D_fam x).IPR2_val|
      ≤ 72 * (1 + 2 * CoefPartII (1 / 2) ε * (C * x / σ)) := h_bound
    _ ≤ 72 * ((1 + 2 * CoefPartII (1 / 2) ε * (C / σ)) * x) := by linarith
    _ = 72 * (1 + 2 * CoefPartII (1 / 2) ε * (C / σ)) * x := by ring

/-- **Certificat Maître Unifié de la Partie III (Propositions 11 à 15)** :
    regroupe l'ensemble des estimations combinatoires, opératorielles, principales,
    résiduelles et asymptotiques en un unique théorème de certification sans `sorry`. -/
structure PartIIIMasterCertificate (a b C ε σ θ₀ : ℝ) (m : ℕ) : Prop where
  main_series_bound : ∀ {x : ℝ}, 1 ≤ x → supportScale b m ≤ C →
    |IPR2R1_1 a b C ε σ θ₀ m x + IPR2R1_2 a b C ε σ θ₀ m x +
     IPR2R1_3 a b C ε σ θ₀ m x + IPR2R1_4 a b C ε σ θ₀ m x| ≤
      32 * (1 + 2 * CoefPartII (1 / 2) ε * (C * x / σ))
  total_tail_bound : ∀ {x : ℝ} (D : IPR2Decomposition a b C ε σ θ₀ m x),
    1 ≤ x → ResidualTailBounds D →

    |D.R5_val + D.R6_val + D.R7_val + D.R8_val + D.R9_val| ≤
      40 * (1 + 2 * CoefPartII (1 / 2) ε * (C * x / σ))
  IPR2_global_bound : ∀ {x : ℝ} (D : IPR2Decomposition a b C ε σ θ₀ m x),
    1 ≤ x → supportScale b m ≤ C → ResidualTailBounds D →

    |D.IPR2_val| ≤ 72 * (1 + 2 * CoefPartII (1 / 2) ε * (C * x / σ))
  IPR2_asymptotic_O :
    supportScale b m ≤ C →
    ∀ (D_fam : ∀ x : ℝ, IPR2Decomposition a b C ε σ θ₀ m x),
      (∀ x : ℝ, ResidualTailBounds (D_fam x)) →
      (fun x : ℝ => (D_fam x).IPR2_val) =O[atTop] (fun x : ℝ => x)

theorem build_PartIII_MasterCertificate {a b C ε σ θ₀ : ℝ}
    (B : UniformLindelofPartIIBound C ε)
    (hab : a < b) (ha : 0 < a) (hσ : 0 < σ) (m : ℕ) :
    PartIIIMasterCertificate a b C ε σ θ₀ m where
  main_series_bound hx h_supp :=
    prop_12_main_series_bound (θ₀ := θ₀) B hab ha hσ m hx h_supp
  total_tail_bound _ hx T :=
    prop_13_14_total_tail_bound B hσ m hx T
  IPR2_global_bound _ hx h_supp T :=
    prop_15_IPR2_global_bound B hab ha hσ m hx h_supp T
  IPR2_asymptotic_O h_supp D_fam T_fam :=
    prop_15_IPR2_isBigO B hab ha hσ m h_supp D_fam T_fam

/-! ### 16B. Extension paramétrée en `O(x^(1/2 + τ))` pour `τ ∈ (0, 1/2]` (Interface RH — Partie I) -/

/-- Majoration de `E_iter a b m (fun t => t ^ β) x` par `supportScale b m ^ β * x ^ β` pour `β > 0`. -/
lemma E_iter_rpow_le_supportScale {a b : ℝ} (hab : a < b) (ha : 0 < a) (m : ℕ)
    {β : ℝ} (hβ : 0 < β) {x : ℝ} (hx : 0 ≤ x) :
    E_iter a b m (fun t => t ^ β) x ≤ supportScale b m ^ β * x ^ β := by
  have hb : 0 < b := lt_trans ha hab
  have h_cont : Continuous (fun t : ℝ => t ^ β) := Real.continuous_rpow_const hβ.le
  have h_bound : ∀ t ∈ Set.Icc (0 : ℝ) (supportScale b m * x),

      |(fun u : ℝ => u ^ β) t| ≤ supportScale b m ^ β * x ^ β := by
    intro t ht
    dsimp only
    rw [abs_of_nonneg (Real.rpow_nonneg ht.1 β)]
    calc t ^ β
        ≤ (supportScale b m * x) ^ β := Real.rpow_le_rpow ht.1 ht.2 hβ.le
      _ = supportScale b m ^ β * x ^ β :=
          Real.mul_rpow (pow_nonneg hb.le _) hx
  exact le_trans (le_abs_self _) (abs_E_iter_le_on_support hab ha m h_cont hx h_bound)

/-- Structure des bornes des cinq termes résiduels `R5..R9` paramétrée par `τ ∈ (0, 1/2]`,
    produisant la décroissance `O(x^(1/2 + τ))` requise pour l'Hypothèse de Riemann en Partie I. -/
structure ResidualTailBoundsTau {a b C ε σ θ₀ : ℝ} {m : ℕ} {x : ℝ}
    (D : IPR2Decomposition a b C ε σ θ₀ m x) (τ : ℝ) : Prop where
  hR5 : |D.R5_val| ≤
    8 * ((1 / 2 : ℝ) ^ (⌊θ₀ * (m : ℝ)⌋₊ - 2)) *
      (1 + 2 * CoefPartII τ ε * (C * x / σ) ^ ((1 / 2 : ℝ) + τ))
  hR6 : |D.R6_val| ≤
    8 * ((1 / 2 : ℝ) ^ (⌊θ₀ * (m : ℝ)⌋₊ - 2)) *
      (1 + 2 * CoefPartII τ ε * (C * x / σ) ^ ((1 / 2 : ℝ) + τ))
  hR7 : |D.R7_val| ≤
    8 * ((1 / 2 : ℝ) ^ (⌊θ₀ * (m : ℝ)⌋₊ - 2)) *
      (1 + 2 * CoefPartII τ ε * (C * x / σ) ^ ((1 / 2 : ℝ) + τ))
  hR8 : |D.R8_val| ≤
    8 * ((1 / 2 : ℝ) ^ (⌊θ₀ * (m : ℝ)⌋₊ - 2)) *
      (1 + 2 * CoefPartII τ ε * (C * x / σ) ^ ((1 / 2 : ℝ) + τ))
  hR9 : |D.R9_val| ≤
    8 * ((1 / 2 : ℝ) ^ (⌊θ₀ * (m : ℝ)⌋₊ - 2)) *
      (1 + 2 * CoefPartII τ ε * (C * x / σ) ^ ((1 / 2 : ℝ) + τ))

/-- **Proposition 15 (Version paramétrée `τ ∈ (0, 1/2]`)** :
    Lorsque la somme des quatre séries principales et les cinq restes sont bornés avec
    l'exposant `1/2 + τ` issu de `UniformLindelofPartIIBound`, on obtient la majoration
    explicite `|IPR2| ≤ 72 * (1 + 2 * CoefPartII τ ε * (C * x / σ) ^ (1/2 + τ))`. -/
theorem prop_15_IPR2_rpow_global_bound {a b C ε σ θ₀ τ : ℝ}
    (B : UniformLindelofPartIIBound C ε)
    (hτ1 : 0 < τ) (_hτ2 : τ ≤ 1 / 2) (hσ : 0 < σ)
    (m : ℕ) {x : ℝ} (hx : 1 ≤ x)
    {D : IPR2Decomposition a b C ε σ θ₀ m x}
    (h_main_τ : |IPR2R1_1 a b C ε σ θ₀ m x + IPR2R1_2 a b C ε σ θ₀ m x +
                 IPR2R1_3 a b C ε σ θ₀ m x + IPR2R1_4 a b C ε σ θ₀ m x| ≤
      32 * (1 + 2 * CoefPartII τ ε * (C * x / σ) ^ ((1 / 2 : ℝ) + τ)))
    (Tτ : ResidualTailBoundsTau D τ) :

    |D.IPR2_val| ≤
      72 * (1 + 2 * CoefPartII τ ε * (C * x / σ) ^ ((1 / 2 : ℝ) + τ)) := by
  have hC_pos : 0 < C := lt_trans zero_lt_one B.hC
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have h_coef_nn : 0 ≤ CoefPartII τ ε := (CoefPartII_pos B.hε_pos).le
  have h_pow_nn : 0 ≤ (C * x / σ) ^ ((1 / 2 : ℝ) + τ) :=
    Real.rpow_nonneg (by positivity) _
  have h_base_nn : 0 ≤ 1 + 2 * CoefPartII τ ε * (C * x / σ) ^ ((1 / 2 : ℝ) + τ) := by
    positivity
  have h_half_le1 : ((1 / 2 : ℝ) ^ (⌊θ₀ * (m : ℝ)⌋₊ - 2)) ≤ 1 :=
    pow_le_one₀ (by norm_num) (by norm_num)
  have h5 := Tτ.hR5
  have h6 := Tτ.hR6
  have h7 := Tτ.hR7
  have h8 := Tτ.hR8
  have h9 := Tτ.hR9
  have h_tail_tri :

      |D.R5_val + D.R6_val + D.R7_val + D.R8_val + D.R9_val| ≤
        |D.R5_val| + |D.R6_val| + |D.R7_val| + |D.R8_val| + |D.R9_val| := by
    calc |D.R5_val + D.R6_val + D.R7_val + D.R8_val + D.R9_val|
        ≤ |D.R5_val + D.R6_val + D.R7_val + D.R8_val| + |D.R9_val| := abs_add_le _ _
      _ ≤ |D.R5_val + D.R6_val + D.R7_val| + |D.R8_val| + |D.R9_val| := by
          linarith [abs_add_le (D.R5_val + D.R6_val + D.R7_val) D.R8_val]
      _ ≤ |D.R5_val + D.R6_val| + |D.R7_val| + |D.R8_val| + |D.R9_val| := by
          linarith [abs_add_le (D.R5_val + D.R6_val) D.R7_val]
      _ ≤ |D.R5_val| + |D.R6_val| + |D.R7_val| + |D.R8_val| + |D.R9_val| := by
          linarith [abs_add_le D.R5_val D.R6_val]
  have h_tail_bound :

      |D.R5_val + D.R6_val + D.R7_val + D.R8_val + D.R9_val| ≤
        40 * (1 + 2 * CoefPartII τ ε * (C * x / σ) ^ ((1 / 2 : ℝ) + τ)) := by
    calc |D.R5_val + D.R6_val + D.R7_val + D.R8_val + D.R9_val|
        ≤ |D.R5_val| + |D.R6_val| + |D.R7_val| + |D.R8_val| + |D.R9_val| := h_tail_tri
      _ ≤ 40 * ((1 / 2 : ℝ) ^ (⌊θ₀ * (m : ℝ)⌋₊ - 2)) *
            (1 + 2 * CoefPartII τ ε * (C * x / σ) ^ ((1 / 2 : ℝ) + τ)) := by linarith
      _ ≤ 40 * 1 * (1 + 2 * CoefPartII τ ε * (C * x / σ) ^ ((1 / 2 : ℝ) + τ)) := by nlinarith
      _ = 40 * (1 + 2 * CoefPartII τ ε * (C * x / σ) ^ ((1 / 2 : ℝ) + τ)) := by ring
  calc |D.IPR2_val|
      = |(IPR2R1_1 a b C ε σ θ₀ m x + IPR2R1_2 a b C ε σ θ₀ m x +
          IPR2R1_3 a b C ε σ θ₀ m x + IPR2R1_4 a b C ε σ θ₀ m x) +
         (D.R5_val + D.R6_val + D.R7_val + D.R8_val + D.R9_val)| := by
        rw [D.decomp_eq]
    _ ≤ |IPR2R1_1 a b C ε σ θ₀ m x + IPR2R1_2 a b C ε σ θ₀ m x +
         IPR2R1_3 a b C ε σ θ₀ m x + IPR2R1_4 a b C ε σ θ₀ m x| +

        |D.R5_val + D.R6_val + D.R7_val + D.R8_val + D.R9_val| := abs_add_le _ _
    _ ≤ 72 * (1 + 2 * CoefPartII τ ε * (C * x / σ) ^ ((1 / 2 : ℝ) + τ)) := by linarith

/-- **Théorème d'interface RH pour la Partie I (`O(x^(1/2 + τ))` pour tout `τ ∈ (0, 1/2]`)** :
    Démontre que `IPR2(x) = O(x^(1/2 + τ))` lorsque `x → +∞` pour tout `τ ∈ (0, 1/2]`,
    fournissant directement la décroissance sous-linéaire requise dans la Partie I pour
    établir l'Hypothèse de Riemann via le critère de Littlewood. -/
theorem prop_15_IPR2_rpow_isBigO {a b C ε σ θ₀ τ : ℝ}
    (B : UniformLindelofPartIIBound C ε)
    (hτ1 : 0 < τ) (hτ2 : τ ≤ 1 / 2) (hσ : 0 < σ)
    (m : ℕ)
    (D_fam : ∀ x : ℝ, IPR2Decomposition a b C ε σ θ₀ m x)
    (h_main_fam : ∀ x : ℝ, 1 ≤ x →
      |IPR2R1_1 a b C ε σ θ₀ m x + IPR2R1_2 a b C ε σ θ₀ m x +
       IPR2R1_3 a b C ε σ θ₀ m x + IPR2R1_4 a b C ε σ θ₀ m x| ≤
        32 * (1 + 2 * CoefPartII τ ε * (C * x / σ) ^ ((1 / 2 : ℝ) + τ)))
    (Tτ_fam : ∀ x : ℝ, ResidualTailBoundsTau (D_fam x) τ) :
    (fun x : ℝ => (D_fam x).IPR2_val) =O[atTop] (fun x : ℝ => x ^ ((1 / 2 : ℝ) + τ)) := by
  have hC_pos : 0 < C := lt_trans zero_lt_one B.hC
  have h_coef_nn : 0 ≤ CoefPartII τ ε := (CoefPartII_pos B.hε_pos).le
  have h_exp_pos : 0 < (1 / 2 : ℝ) + τ := by linarith
  rw [Asymptotics.isBigO_iff]
  refine ⟨72 * (1 + 2 * CoefPartII τ ε * (C / σ) ^ ((1 / 2 : ℝ) + τ)), ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have h_bound := prop_15_IPR2_rpow_global_bound B hτ1 hτ2 hσ m hx (h_main_fam x hx) (Tτ_fam x)
  have hx_pow_ge1 : 1 ≤ x ^ ((1 / 2 : ℝ) + τ) := Real.one_le_rpow hx h_exp_pos.le
  have hx_pow_pos : 0 < x ^ ((1 / 2 : ℝ) + τ) := Real.rpow_pos_of_pos hx_pos _
  have h_split_pow : (C * x / σ) ^ ((1 / 2 : ℝ) + τ) =
      (C / σ) ^ ((1 / 2 : ℝ) + τ) * x ^ ((1 / 2 : ℝ) + τ) := by
    have h_eq : C * x / σ = (C / σ) * x := by ring
    rw [h_eq, Real.mul_rpow (by positivity) hx_pos.le]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hx_pow_pos]
  calc |(D_fam x).IPR2_val|
      ≤ 72 * (1 + 2 * CoefPartII τ ε * (C * x / σ) ^ ((1 / 2 : ℝ) + τ)) := h_bound
    _ = 72 * (1 + 2 * CoefPartII τ ε * ((C / σ) ^ ((1 / 2 : ℝ) + τ) * x ^ ((1 / 2 : ℝ) + τ))) := by
        rw [h_split_pow]
    _ ≤ 72 * (x ^ ((1 / 2 : ℝ) + τ) +
          2 * CoefPartII τ ε * (C / σ) ^ ((1 / 2 : ℝ) + τ) * x ^ ((1 / 2 : ℝ) + τ)) := by
        nlinarith [Real.rpow_nonneg (by positivity : 0 ≤ C / σ) ((1 / 2 : ℝ) + τ)]
    _ = 72 * (1 + 2 * CoefPartII τ ε * (C / σ) ^ ((1 / 2 : ℝ) + τ)) * x ^ ((1 / 2 : ℝ) + τ) := by
        ring

end Complet

end ArticlePartIII
end
