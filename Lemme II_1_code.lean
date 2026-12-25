import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Data.Finset.Basic

open Real Finset BigOperators Filter Topology MeasureTheory

noncomputable section

/-!
# Approche différentielle de l'hypothèse de Riemann : Partie II
## Bloc 1A : Définitions fondamentales (Section II.1, pages 2–8)
-/

section Definitions_II_1

/-- La suite de Tchebychev $(a_u)_{u \in \mathbb{N}}$ (Formule II.7, page 3). -/
opaque a : ℕ → ℝ
axiom a_pos : ∀ u : ℕ, 0 < a u
axiom a_strictMono : StrictMono a
axiom a_one_ge : 6 ≤ a 1
axiom a_tendsto_atTop : Tendsto a atTop atTop

/-- L'ensemble $\{1, 2, 3, 5, 30\}$ (Page 2). -/
def SigmaSet : Finset ℕ := {1, 2, 3, 5, 30}

/-- La fonction de signe $sign(\sigma)$ définie sur $\{1, 2, 3, 5, 30\}$ (Formule II.3). -/
def sign_sigma (σ : ℕ) : ℝ :=
  if σ = 1 ∨ σ = 30 then 1
  else if σ = 2 ∨ σ = 3 ∨ σ = 5 then -1
  else 0

/-- La fonction $T(x) = \ln \Gamma(x + 1)$ (Page 3). -/
def T (x : ℝ) : ℝ := Real.log (Real.Gamma (x + 1))

/-- La fonction $S(x)$ (Formule II.4). -/
def S (x : ℝ) : ℝ :=
  ∑ σ ∈ SigmaSet, sign_sigma σ * T (x / (σ : ℝ))

/-- La fonction périodique $\overline{B}_2(t) = B_2(t - [t])$ et sa borne $1/6$ (Pages 2, 38). -/
opaque B2_frac : ℝ → ℝ
axiom B2_frac_measurable : Measurable B2_frac
axiom B2_frac_bound : ∀ t : ℝ, |B2_frac t| ≤ 1 / 6

/-- Les intégrales $B_{2i} = \int_0^\infty \frac{B_2(t - [t])}{(1+t)^{2+i}} dt$ (Page 48). -/
def B_2i (i : ℕ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), B2_frac t / (1 + t) ^ (2 + i)

/-- Ensemble des vecteurs d'indices $(u_r, \dots, u_k)$ avec $1 \le u_i \le w_i$ (Page 3). -/
abbrev MultiIdxType (r k : ℕ) : Type := (i : ℕ) → i ∈ Finset.Icc r k → ℕ

def MultiIdx (r k : ℕ) (w : ℕ → ℕ) : Finset (MultiIdxType r k) :=
  (Finset.Icc r k).pi (fun i => Finset.Icc 1 (w i))

/-- Produit $\prod_{i=r}^k a_{u_i}$ et signe alterné $(-1)^{\sum_{i=r}^k (u_i + 1)}$ (Page 3). -/
def prod_a (r k : ℕ) (u : MultiIdxType r k) : ℝ :=
  ∏ i ∈ (Finset.Icc r k).attach, a (u i.val i.property)

def sign_multi (r k : ℕ) (u : MultiIdxType r k) : ℝ :=
  (-1 : ℝ) ^ (∑ i ∈ (Finset.Icc r k).attach, (u i.val i.property + 1))

/-- Les fonctions $g_{w_r,\dots,w_k,n}(x)$ et $g_{w,n}(x)$ (Page 3). -/
def g_wr_wn_n (r k₀ n : ℕ) (w : ℕ → ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc k₀ n, ∑ u ∈ MultiIdx r k w,
    sign_multi r k u * S (x / prod_a r k u)

def g_w_n (w n : ℕ) (x : ℝ) : ℝ :=
  g_wr_wn_n 2 1 n (fun _ => w) x

/-- Les opérateurs $H_{w_r,\dots,w_n,n}[f](x)$ et $H_{w,n}[f](x)$ (Formules II.9A–B, Page 7). -/
def H_wr_wn_n (r k₀ n : ℕ) (w : ℕ → ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc k₀ n, ∑ u ∈ MultiIdx r k w,
    sign_multi r k u * f (x / prod_a r k u)

def H_w_n (w n : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  H_wr_wn_n 2 1 n (fun _ => w) f x

/-- Terme constant $g_{w_r,\dots,w_n,n,1}(x)$ (Formule II.10A, Page 7). -/
def g_wr_wn_n_1 (r k₀ n : ℕ) (w : ℕ → ℕ) (_x : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc k₀ n, ∑ u ∈ MultiIdx r k w,
    sign_multi r k u * (Real.log (Real.sqrt (2 * Real.pi)) - 1 + 1 / 12 -
      (1 / 2) * ∫ t in Set.Ioi (0 : ℝ), B2_frac t / (1 + t) ^ 2)

/-- Terme général et série $g_{w_r,\dots,w_n,n,2}(\sigma, c, p, x)$ (Formule II.10B, Pages 7–8). -/
def g_wr_wn_n_2_term (r k₀ n : ℕ) (w : ℕ → ℕ) (σ : ℕ) (c p : ℤ) (m x : ℝ) (t : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc k₀ n, ∑ u ∈ MultiIdx r k w,
    sign_multi r k u *
      (((t + c).toNat.factorial : ℝ) / (t.factorial : ℝ)) *
      ∑ i ∈ Finset.Icc 2 t,
        (-1 : ℝ) ^ i * (Nat.choose t i : ℝ) * (m / (m + 1)) ^ (t - i) *
        (x ^ i / (m + 1) ^ ((i : ℤ) + p)) * (1 / ((σ : ℝ) ^ i * (prod_a r k u) ^ i))

def g_wr_wn_n_2 (r k₀ n : ℕ) (w : ℕ → ℕ) (σ : ℕ) (c p : ℤ) (m x : ℝ) : ℝ :=
  ∑' t : ℕ, if t ≥ 2 then g_wr_wn_n_2_term r k₀ n w σ c p m x t else 0

/-- Terme général et série $g_{w_r,\dots,w_n,n,3}(\sigma, x)$ (Formule II.10C, Page 8). -/
def g_wr_wn_n_3_term (r h₀ n : ℕ) (w : ℕ → ℕ) (σ d : ℕ) (m x : ℝ) : ℝ :=
  ∑ h ∈ Finset.Icc h₀ n, ∑ u ∈ MultiIdx r h w,
    sign_multi r h u * (1 / (2 * (m + 1) ^ 2)) * ((d + 1 : ℝ)) * (m / (m + 1)) ^ d *
    ∑ i ∈ Finset.Icc 2 d,
      (-1 : ℝ) ^ i * (Nat.choose d i : ℝ) * (x / m) ^ i *
      (1 / ((σ : ℝ) ^ i * (prod_a r h u) ^ i)) * B_2i i

def g_wr_wn_n_3 (r h₀ n : ℕ) (w : ℕ → ℕ) (σ : ℕ) (m x : ℝ) : ℝ :=
  ∑' d : ℕ, if d ≥ 2 then g_wr_wn_n_3_term r h₀ n w σ d m x else 0

end Definitions_II_1

/-!
## Bloc 1B : Convergence uniforme des suites multiples (Lemme II.1, page 7)
-/

section Convergence_Suites_Multiples

/-- Limite d'une suite multiple $F(n, w)$ lorsque $n \to \infty$ et $w_h \to \infty$ ($h \ge r$). -/
def HasMultipleLimit (r : ℕ) (F : ℕ → (ℕ → ℕ) → ℝ) (L : ℝ) : Prop :=
  ∀ ε > 0, ∃ N W : ℕ, ∀ n ≥ N, ∀ w : ℕ → ℕ, (∀ h ≥ r, w h ≥ W) → |F n w - L| < ε

/-- Convergence uniforme en $w_h$ ($h \ge r$) lorsque $n$ tend vers l'infini (Page 7). -/
def ConvergesUniformlyInW (_r : ℕ) (F : ℕ → (ℕ → ℕ) → ℝ) (L : ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ w : ℕ → ℕ, |F n w - L| < ε

/-- Convergence uniforme en une partie $I \subseteq \{h \ge r\}$ des entiers $w_h$ (Page 7). -/
def ConvergesUniformlyInPart (r : ℕ) (I : Set ℕ) (F : ℕ → (ℕ → ℕ) → ℝ) (L : ℝ) : Prop :=
  ∀ ε > 0, ∃ N W : ℕ, ∀ n ≥ N, ∀ w : ℕ → ℕ, (∀ h ≥ r, h ∉ I → w h ≥ W) → |F n w - L| < ε

/-- Critère de Cauchy uniforme pour les suites multiples. -/
def IsUniformlyCauchyMultiple (r : ℕ) (F : ℕ → (ℕ → ℕ) → ℝ) : Prop :=
  ∀ ε > 0, ∃ N W : ℕ, ∀ n₁ ≥ N, ∀ n₂ ≥ N, ∀ w₁ w₂ : ℕ → ℕ,
    (∀ h ≥ r, w₁ h ≥ W) → (∀ h ≥ r, w₂ h ≥ W) → |F n₁ w₁ - F n₂ w₂| < ε

/-- Toute suite multiple de Cauchy uniforme dans $\mathbb{R}$ converge vers une limite unique. -/
lemma exists_limit_of_isUniformlyCauchyMultiple {r : ℕ} {F : ℕ → (ℕ → ℕ) → ℝ}
    (hC : IsUniformlyCauchyMultiple r F) :
    ∃ L : ℝ, HasMultipleLimit r F L := by
  let u : ℕ → ℝ := fun k => F k (fun _ => k)
  have hu : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, W, hNW⟩ := hC ε hε
    refine ⟨max N W, fun m hm n hn => ?_⟩
    rw [Real.dist_eq]
    exact hNW m (le_trans (le_max_left N W) hm) n (le_trans (le_max_left N W) hn)
      (fun _ => m) (fun _ => n)
      (fun _ _ => le_trans (le_max_right N W) hm)
      (fun _ _ => le_trans (le_max_right N W) hn)
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hu
  refine ⟨L, fun ε hε => ?_⟩
  obtain ⟨N₁, W₁, hNW₁⟩ := hC (ε / 2) (half_pos hε)
  rw [Metric.tendsto_atTop] at hL
  obtain ⟨N₂, hN₂⟩ := hL (ε / 2) (half_pos hε)
  let M := max (max N₁ W₁) N₂
  refine ⟨M, M, fun n hn w hw => ?_⟩
  have hn1 : n ≥ N₁ := le_trans (le_trans (le_max_left N₁ W₁) (le_max_left _ N₂)) hn
  have hw1 : ∀ h ≥ r, w h ≥ W₁ := fun h hh =>
    le_trans (le_trans (le_max_right N₁ W₁) (le_max_left _ N₂)) (hw h hh)
  have hM1 : M ≥ N₁ := le_trans (le_max_left N₁ W₁) (le_max_left _ N₂)
  have hMW1 : ∀ h ≥ r, M ≥ W₁ := fun _ _ => le_trans (le_max_right N₁ W₁) (le_max_left _ N₂)
  have hM2 : M ≥ N₂ := le_max_right _ N₂
  calc |F n w - L|
    _ ≤ |F n w - u M| + |u M - L| := abs_sub_le (F n w) (u M) L
    _ < ε / 2 + ε / 2 := add_lt_add (hNW₁ n hn1 M hM1 w (fun _ => M) hw1 hMW1)
                                    (by simpa [Real.dist_eq] using hN₂ M hM2)
    _ = ε := add_halves ε

/-- Additivité de la limite multiple. -/
lemma hasMultipleLimit_add {r : ℕ} {F G : ℕ → (ℕ → ℕ) → ℝ} {LF LG : ℝ}
    (hF : HasMultipleLimit r F LF) (hG : HasMultipleLimit r G LG) :
    HasMultipleLimit r (fun n w => F n w + G n w) (LF + LG) := by
  intro ε hε
  obtain ⟨N₁, W₁, h₁⟩ := hF (ε / 2) (half_pos hε)
  obtain ⟨N₂, W₂, h₂⟩ := hG (ε / 2) (half_pos hε)
  refine ⟨max N₁ N₂, max W₁ W₂, fun n hn w hw => ?_⟩
  have hF' := h₁ n (le_trans (le_max_left _ _) hn) w
    (fun h hh => le_trans (le_max_left _ _) (hw h hh))
  have hG' := h₂ n (le_trans (le_max_right _ _) hn) w
    (fun h hh => le_trans (le_max_right _ _) (hw h hh))
  calc |(F n w + G n w) - (LF + LG)|
    _ = |(F n w - LF) + (G n w - LG)| := by ring_nf
    _ ≤ |F n w - LF| + |G n w - LG| := abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hF' hG'
    _ = ε := add_halves ε

/-- Homogénéité de la limite multiple. -/
lemma hasMultipleLimit_smul {r : ℕ} {F : ℕ → (ℕ → ℕ) → ℝ} {LF : ℝ} (c : ℝ)
    (hF : HasMultipleLimit r F LF) :
    HasMultipleLimit r (fun n w => c * F n w) (c * LF) := by
  by_cases hc : c = 0
  · subst hc
    intro ε hε
    exact ⟨0, 0, fun n _ w _ => by simpa using hε⟩
  · intro ε hε
    have hc_pos : 0 < |c| := abs_pos.mpr hc
    obtain ⟨N, W, hN⟩ := hF (ε / |c|) (div_pos hε hc_pos)
    refine ⟨N, W, fun n hn w hw => ?_⟩
    calc |c * F n w - c * LF|
      _ = |c| * |F n w - LF| := by rw [← mul_sub, abs_mul]
      _ < |c| * (ε / |c|) := mul_lt_mul_of_pos_left (hN n hn w hw) hc_pos
      _ = ε := mul_div_cancel₀ ε (ne_of_gt hc_pos)

end Convergence_Suites_Multiples
/-!
## Bloc 1C : Lemmes analytiques préliminaires (Annexe II.1, pages 48–50)
-/

section Lemmes_Preliminaires

/-- Primitive $F(t) = -\frac{(1+t)^{-(1+i)}}{1+i}$ et sa dérivée sur $[0, +\infty[$. -/
lemma hasDerivAt_prim_B2i (i : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s : ℝ => -((1 + s) ^ (-(1 + (i : ℝ))) / (1 + (i : ℝ))))
      ((1 + t) ^ (-(2 + (i : ℝ)))) t := by
  have ht_pos : 0 < 1 + t := by linarith
  have hi_ne : (1 + (i : ℝ)) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) i]
  have h1 : HasDerivAt (fun s : ℝ => 1 + s) 1 t := (hasDerivAt_id t).const_add 1
  have h2 := HasDerivAt.rpow_const h1 (p := -(1 + (i : ℝ))) (Or.inl (ne_of_gt ht_pos))
  have h3 := (h2.div_const (1 + (i : ℝ))).neg
  refine h3.congr_deriv ?_
  have h_exp : -(1 + (i : ℝ)) - 1 = -(2 + (i : ℝ)) := by ring
  rw [h_exp]
  field_simp [hi_ne]

/-- Intégrabilité et calcul exact : $\int_0^\infty (1 + t)^{-(2+i)} dt = \frac{1}{1+i}$. -/
lemma integrable_and_integral_one_add_rpow (i : ℕ) :
    IntegrableOn (fun t : ℝ => (1 + t) ^ (-(2 + (i : ℝ)))) (Set.Ioi 0) ∧
    ∫ t in Set.Ioi (0 : ℝ), (1 + t) ^ (-(2 + (i : ℝ))) = 1 / (1 + (i : ℝ)) := by
  let F : ℝ → ℝ := fun s => -((1 + s) ^ (-(1 + (i : ℝ))) / (1 + (i : ℝ)))
  let f : ℝ → ℝ := fun s => (1 + s) ^ (-(2 + (i : ℝ)))
  have h_cont : ContinuousWithinAt F (Set.Ici 0) 0 :=
    (hasDerivAt_prim_B2i i le_rfl).continuousAt.continuousWithinAt
  have h_deriv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt F (f t) t :=
    fun t ht => hasDerivAt_prim_B2i i (le_of_lt (Set.mem_Ioi.mp ht))
  have h_nonneg : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ f t :=
    fun t ht => Real.rpow_nonneg (by linarith [Set.mem_Ioi.mp ht]) _
  have h_tendsto : Tendsto F atTop (𝓝 0) := by
    have hi_pos : 0 < 1 + (i : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) i]
    have h_lim1 : Tendsto (fun s : ℝ => 1 + s) atTop atTop :=
      tendsto_atTop_add_const_left atTop 1 tendsto_id
    have h_lim2 : Tendsto (fun s : ℝ => (1 + s) ^ (-(1 + (i : ℝ)))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hi_pos).comp h_lim1
    have h_lim3 := (h_lim2.div_const (1 + (i : ℝ))).neg
    simpa [F] using h_lim3
  have h_int : IntegrableOn f (Set.Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg h_cont h_deriv h_nonneg h_tendsto
  have h_F0 : F 0 = -(1 / (1 + (i : ℝ))) := by
    simp [F, Real.one_rpow]
  refine ⟨h_int, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto h_cont h_deriv h_int h_tendsto, h_F0]
  ring

/-- Majoration de $|B_{2i}| \le \frac{1}{6(1+i)}$ (Page 48). -/
lemma abs_B_2i_le (i : ℕ) : |B_2i i| ≤ 1 / (6 * (1 + (i : ℝ))) := by
  obtain ⟨h_int1, h_val1⟩ := integrable_and_integral_one_add_rpow i
  have h_dom : IntegrableOn
      (fun t : ℝ => (1 / 6 : ℝ) * (1 + t) ^ (-(2 + (i : ℝ)))) (Set.Ioi 0) :=
    h_int1.const_mul (1 / 6 : ℝ)
  have h_bound : ∀ t ∈ Set.Ioi (0 : ℝ),
      ‖B2_frac t / (1 + t) ^ (2 + i)‖ ≤ (1 / 6 : ℝ) * (1 + t) ^ (-(2 + (i : ℝ))) := by
    intro t ht
    have ht_pos : 0 < 1 + t := by linarith [Set.mem_Ioi.mp ht]
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos ht_pos _)]
    have h_rpow : ((1 + t) ^ (2 + i))⁻¹ = (1 + t) ^ (-(2 + (i : ℝ))) := by
      rw [← Real.rpow_natCast, ← Real.rpow_neg (le_of_lt ht_pos)]
      push_cast; rfl
    rw [div_eq_mul_inv, h_rpow]
    exact mul_le_mul_of_nonneg_right (B2_frac_bound t) (Real.rpow_nonneg (le_of_lt ht_pos) _)
  have h_meas : AEStronglyMeasurable
      (fun t : ℝ => ‖B2_frac t / (1 + t) ^ (2 + i)‖) (volume.restrict (Set.Ioi 0)) := by
    refine Measurable.aestronglyMeasurable ?_
    exact (B2_frac_measurable.div ((measurable_const.add measurable_id).pow_const _)).norm
  have h_bound_norm : ∀ t ∈ Set.Ioi (0 : ℝ),
      ‖‖B2_frac t / (1 + t) ^ (2 + i)‖‖ ≤ (1 / 6 : ℝ) * (1 + t) ^ (-(2 + (i : ℝ))) := by
    intro t ht
    rw [norm_norm]
    exact h_bound t ht
  have hi_ne : (1 + (i : ℝ)) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) i]
  calc |B_2i i|
    _ ≤ ∫ t in Set.Ioi (0 : ℝ), ‖B2_frac t / (1 + t) ^ (2 + i)‖ :=
        MeasureTheory.norm_integral_le_integral_norm _
    _ ≤ ∫ t in Set.Ioi (0 : ℝ), (1 / 6 : ℝ) * (1 + t) ^ (-(2 + (i : ℝ))) :=
        MeasureTheory.setIntegral_mono_on (h_dom.mono' h_meas
          (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioi h_bound_norm))
          h_dom measurableSet_Ioi h_bound
    _ = (1 / 6 : ℝ) * ∫ t in Set.Ioi (0 : ℝ), (1 + t) ^ (-(2 + (i : ℝ))) :=
        MeasureTheory.integral_const_mul _ _
    _ = 1 / (6 * (1 + (i : ℝ))) := by rw [h_val1]; field_simp [hi_ne]

/-- Encadrement des sommes alternées décroissantes (Page 50) :
    $0 \le \sum_{u = u_0}^{u_1} (-1)^{u - u_0} b_u \le b_{u_0}$. -/
lemma alt_sum_bounds {b : ℕ → ℝ} (hb_nonneg : ∀ u, 0 ≤ b u) (hb_anti : Antitone b)
    (u₀ u₁ : ℕ) (hu : u₀ ≤ u₁) :
    0 ≤ ∑ u ∈ Finset.Icc u₀ u₁, (-1 : ℝ) ^ (u - u₀) * b u ∧
    ∑ u ∈ Finset.Icc u₀ u₁, (-1 : ℝ) ^ (u - u₀) * b u ≤ b u₀ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hu
  induction k using Nat.strong_induction_on generalizing u₀ with
  | ind k ih =>
    rcases k with _ | _ | k'
    · simp [hb_nonneg u₀]
    · have h_icc : Finset.Icc u₀ (u₀ + 1) = insert u₀ {u₀ + 1} := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
      rw [h_icc, Finset.sum_insert (by simp)]
      simp only [Finset.sum_singleton, Nat.sub_self, pow_zero, one_mul,
        Nat.add_sub_cancel_left, pow_one, neg_one_mul]
      have h1 : b (u₀ + 1) ≤ b u₀ := hb_anti (Nat.le_succ u₀)
      have h2 : 0 ≤ b (u₀ + 1) := hb_nonneg (u₀ + 1)
      constructor <;> linarith
    · have h_split : Finset.Icc u₀ (u₀ + (k' + 2)) =
          insert u₀ (insert (u₀ + 1) (Finset.Icc (u₀ + 2) (u₀ + (k' + 2)))) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have h_not1 : u₀ ∉ insert (u₀ + 1) (Finset.Icc (u₀ + 2) (u₀ + (k' + 2))) := by
        simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      have h_not2 : u₀ + 1 ∉ Finset.Icc (u₀ + 2) (u₀ + (k' + 2)) := by
        simp only [Finset.mem_Icc]; omega
      rw [h_split, Finset.sum_insert h_not1, Finset.sum_insert h_not2]
      have h_shift : ∑ u ∈ Finset.Icc (u₀ + 2) (u₀ + (k' + 2)), (-1 : ℝ) ^ (u - u₀) * b u =
          ∑ u ∈ Finset.Icc (u₀ + 2) ((u₀ + 2) + k'), (-1 : ℝ) ^ (u - (u₀ + 2)) * b u := by
        have h_eq_set : Finset.Icc (u₀ + 2) (u₀ + (k' + 2)) =
            Finset.Icc (u₀ + 2) ((u₀ + 2) + k') := by congr 1; omega
        rw [h_eq_set]
        refine Finset.sum_congr rfl fun u hu' => ?_
        have hu_ge : u₀ + 2 ≤ u := (Finset.mem_Icc.mp hu').1
        have h_pow : u - u₀ = (u - (u₀ + 2)) + 2 := by omega
        rw [h_pow, pow_add]
        norm_num
      rw [h_shift]
      obtain ⟨ih_lo, ih_hi⟩ := ih k' (by omega) (u₀ + 2) (by omega)
      simp only [Nat.sub_self, pow_zero, one_mul, Nat.add_sub_cancel_left, pow_one, neg_one_mul]
      have h_d1 : b (u₀ + 1) ≤ b u₀ := hb_anti (Nat.le_succ u₀)
      have h_d2 : b (u₀ + 2) ≤ b (u₀ + 1) := hb_anti (by omega)
      constructor <;> linarith

/-- Existence des seuils $J_x$ et $v_x$ (impair) pour $x > 0$ fixé (Pages 7, 44, 48, 49). -/
lemma exists_thresholds (x : ℝ) (_hx : 0 < x) :
    ∃ (J_x v_x : ℕ), Odd v_x ∧ x < (a 1) ^ J_x ∧ x < a v_x := by
  have ha1_gt : 1 < a 1 := by linarith [a_one_ge]
  obtain ⟨J_x, hJx⟩ := pow_unbounded_of_one_lt x ha1_gt
  have h_lim := tendsto_atTop_atTop.mp a_tendsto_atTop
  obtain ⟨V, hV⟩ := h_lim (x + 1)
  let v_x := 2 * V + 1
  refine ⟨J_x, v_x, ⟨V, rfl⟩, hJx, ?_⟩
  have hv_ge : V ≤ v_x := by omega
  linarith [hV v_x hv_ge]

end Lemmes_Preliminaires
/-!
## Bloc 2A.1 : Décomposition locale de $S(x / \prod a_{u_i})$ (Section II.1, pages 2–10)
-/

section Decomposition_Section_II_1

/-- Formule (II.2) (Page 2) : évaluation du terme constant de $\ln \Gamma(x/a + 1)$ en $x = 0$. -/
axiom formule_II_2 :
  Real.log (Real.sqrt (2 * Real.pi)) - 1 + 1 / 12 -
    (1 / 2) * ∫ t in Set.Ioi (0 : ℝ), B2_frac t / (1 + t) ^ 2 = 0

/-- Le terme constant $g_{w_r,\dots,w_n,n,1}(x)$ est identiquement nul (Formule II.10A, Page 7). -/
lemma g_wr_wn_n_1_eq_zero (r k₀ n : ℕ) (w : ℕ → ℕ) (x : ℝ) :
    g_wr_wn_n_1 r k₀ n w x = 0 := by
  unfold g_wr_wn_n_1
  simp_rw [formule_II_2]
  simp

/-- Les couples $(c, p) \in \{(0, 1), (-1, 0), (-2, -1)\}$ (Page 10). -/
def CouplesCP : Finset (ℤ × ℤ) := {(0, 1), (-1, 0), (-2, -1)}

/-- La fonction $\tau(c, p)$ définie par la formule (II.12A) (Page 10). -/
def tau (cp : ℤ × ℤ) : ℝ :=
  if cp = (0, 1) then 1
  else if cp = (-1, 0) then 1 / 2
  else if cp = (-2, -1) then 1 / 12
  else 0

/-- Terme élémentaire de la série 2 pour un multi-indice $(k, u)$ fixé. -/
def term2_ku (r k : ℕ) (u : MultiIdxType r k) (σ : ℕ) (cp : ℤ × ℤ) (m x : ℝ) (t : ℕ) : ℝ :=
  if t ≥ 2 then
    (((t + cp.1).toNat.factorial : ℝ) / (t.factorial : ℝ)) *
    ∑ i ∈ Finset.Icc 2 t,
      (-1 : ℝ) ^ i * (Nat.choose t i : ℝ) * (m / (m + 1)) ^ (t - i) *
      (x ^ i / (m + 1) ^ ((i : ℤ) + cp.2)) *
      (1 / ((σ : ℝ) ^ i * (prod_a r k u) ^ i))
  else 0

/-- Terme élémentaire de la série 3 pour un multi-indice $(k, u)$ fixé. -/
def term3_ku (r k : ℕ) (u : MultiIdxType r k) (σ : ℕ) (m x : ℝ) (d : ℕ) : ℝ :=
  if d ≥ 2 then
    (1 / (2 * (m + 1) ^ 2)) * ((d + 1 : ℝ)) * (m / (m + 1)) ^ d *
    ∑ i ∈ Finset.Icc 2 d,
      (-1 : ℝ) ^ i * (Nat.choose d i : ℝ) * (x / m) ^ i *
      (1 / ((σ : ℝ) ^ i * (prod_a r k u) ^ i)) * B_2i i
  else 0

/-- Décomposition de $S(x/a)$ issue des développements de Taylor autour de $m > x$
    (Formules II.5–II.11). -/
axiom decomposition_S_div_a (σ : ℕ) (hσ : σ ∈ SigmaSet) (a_val m x : ℝ)
    (ha : 0 < a_val) (hx : 0 < x) (hm : x < m) :
  sign_sigma σ * T (x / ((σ : ℝ) * a_val)) =
    sign_sigma σ * (
      (Real.log (Real.sqrt (2 * Real.pi)) - 1 + 1 / 12 -
        (1 / 2) * ∫ t in Set.Ioi (0 : ℝ), B2_frac t / (1 + t) ^ 2) +
      (x / ((σ : ℝ) * a_val)) * (Real.log (m + 1) + 1 - 1 / 2 - 1 / 12) +
      ∑ cp ∈ CouplesCP, tau cp *
        ∑' t : ℕ, (if t ≥ 2 then
          (((t + cp.1).toNat.factorial : ℝ) / (t.factorial : ℝ)) *
          ∑ i ∈ Finset.Icc 2 t,
            (-1 : ℝ) ^ i * (Nat.choose t i : ℝ) * (m / (m + 1)) ^ (t - i) *
            (x ^ i / (m + 1) ^ ((i : ℤ) + cp.2)) * (1 / ((σ : ℝ) ^ i * a_val ^ i))
        else 0) -
      ∑' d : ℕ, (if d ≥ 2 then
        (1 / (2 * (m + 1) ^ 2)) * ((d + 1 : ℝ)) * (m / (m + 1)) ^ d *
        ∑ i ∈ Finset.Icc 2 d,
          (-1 : ℝ) ^ i * (Nat.choose d i : ℝ) * (x / m) ^ i *
          (1 / ((σ : ℝ) ^ i * a_val ^ i)) * B_2i i
      else 0))

/-- Identité arithmétique (Formule II.6, Page 3) :
    $\sum_{\sigma \in \{1, 2, 3, 5, 30\}} \frac{sign(\sigma)}{\sigma} = 0$. -/
lemma sum_sign_div_sigma :
    ∑ σ ∈ SigmaSet, sign_sigma σ / (σ : ℝ) = 0 := by
  simp only [SigmaSet, sign_sigma]
  norm_num

/-- Positivité du produit $\prod_{i=r}^k a_{u_i}$. -/
lemma prod_a_pos (r k : ℕ) (u : MultiIdxType r k) : 0 < prod_a r k u := by
  unfold prod_a
  exact Finset.prod_pos fun i _ => a_pos _

/-- Décomposition locale de $sign(u) \cdot S(x / \prod_{i=r}^k a_{u_i})$ pour un $(k, u)$ fixé. -/
lemma decomposition_term_ku (r k : ℕ) (u : MultiIdxType r k) (m x : ℝ)
    (hx : 0 < x) (hm : x < m) :
    sign_multi r k u * S (x / prod_a r k u) =
      ∑ σ ∈ SigmaSet, sign_sigma σ *
        (∑ cp ∈ CouplesCP, tau cp * ∑' t : ℕ, sign_multi r k u * term2_ku r k u σ cp m x t) -
      ∑ σ ∈ SigmaSet, sign_sigma σ *
        (∑' d : ℕ, sign_multi r k u * term3_ku r k u σ m x d) := by
  unfold S term2_ku term3_ku
  have ha_pos' := prod_a_pos r k u
  have h_div_eq : ∀ σ : ℕ, (x / prod_a r k u) / (σ : ℝ) = x / ((σ : ℝ) * prod_a r k u) := by
    intro σ; ring
  simp_rw [h_div_eq]
  have h_lin : ∑ σ ∈ SigmaSet,
      sign_sigma σ * ((x / ((σ : ℝ) * prod_a r k u)) *
        (Real.log (m + 1) + 1 - 1 / 2 - 1 / 12)) =
      (∑ σ ∈ SigmaSet, sign_sigma σ / (σ : ℝ)) *
        ((x / prod_a r k u) * (Real.log (m + 1) + 1 - 1 / 2 - 1 / 12)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ => ?_
    ring
  have h_sum_sigma :
      ∑ σ ∈ SigmaSet, sign_sigma σ * T (x / ((σ : ℝ) * prod_a r k u)) =
      ∑ σ ∈ SigmaSet, sign_sigma σ *
        (∑ cp ∈ CouplesCP, tau cp *
          ∑' t : ℕ, (if t ≥ 2 then
            (((t + cp.1).toNat.factorial : ℝ) / (t.factorial : ℝ)) *
            ∑ i ∈ Finset.Icc 2 t,
              (-1 : ℝ) ^ i * (Nat.choose t i : ℝ) * (m / (m + 1)) ^ (t - i) *
              (x ^ i / (m + 1) ^ ((i : ℤ) + cp.2)) *
              (1 / ((σ : ℝ) ^ i * (prod_a r k u) ^ i))
          else 0)) -
      ∑ σ ∈ SigmaSet, sign_sigma σ *
        (∑' d : ℕ, (if d ≥ 2 then
          (1 / (2 * (m + 1) ^ 2)) * ((d + 1 : ℝ)) * (m / (m + 1)) ^ d *
          ∑ i ∈ Finset.Icc 2 d,
            (-1 : ℝ) ^ i * (Nat.choose d i : ℝ) * (x / m) ^ i *
            (1 / ((σ : ℝ) ^ i * (prod_a r k u) ^ i)) * B_2i i
        else 0)) := by
    calc ∑ σ ∈ SigmaSet, sign_sigma σ * T (x / ((σ : ℝ) * prod_a r k u))
      _ = ∑ σ ∈ SigmaSet, sign_sigma σ * (
            (Real.log (Real.sqrt (2 * Real.pi)) - 1 + 1 / 12 -
              (1 / 2) * ∫ t in Set.Ioi (0 : ℝ), B2_frac t / (1 + t) ^ 2) +
            (x / ((σ : ℝ) * prod_a r k u)) * (Real.log (m + 1) + 1 - 1 / 2 - 1 / 12) +
            ∑ cp ∈ CouplesCP, tau cp *
              ∑' t : ℕ, (if t ≥ 2 then
                (((t + cp.1).toNat.factorial : ℝ) / (t.factorial : ℝ)) *
                ∑ i ∈ Finset.Icc 2 t,
                  (-1 : ℝ) ^ i * (Nat.choose t i : ℝ) * (m / (m + 1)) ^ (t - i) *
                  (x ^ i / (m + 1) ^ ((i : ℤ) + cp.2)) *
                  (1 / ((σ : ℝ) ^ i * (prod_a r k u) ^ i))
              else 0) -
            ∑' d : ℕ, (if d ≥ 2 then
              (1 / (2 * (m + 1) ^ 2)) * ((d + 1 : ℝ)) * (m / (m + 1)) ^ d *
              ∑ i ∈ Finset.Icc 2 d,
                (-1 : ℝ) ^ i * (Nat.choose d i : ℝ) * (x / m) ^ i *
                (1 / ((σ : ℝ) ^ i * (prod_a r k u) ^ i)) * B_2i i
            else 0)) :=
          Finset.sum_congr rfl fun σ hσ => decomposition_S_div_a σ hσ _ m x ha_pos' hx hm
      _ = ∑ σ ∈ SigmaSet, (
            sign_sigma σ * ((x / ((σ : ℝ) * prod_a r k u)) *
              (Real.log (m + 1) + 1 - 1 / 2 - 1 / 12)) +
            sign_sigma σ * (∑ cp ∈ CouplesCP, tau cp *
              ∑' t : ℕ, (if t ≥ 2 then
                (((t + cp.1).toNat.factorial : ℝ) / (t.factorial : ℝ)) *
                ∑ i ∈ Finset.Icc 2 t,
                  (-1 : ℝ) ^ i * (Nat.choose t i : ℝ) * (m / (m + 1)) ^ (t - i) *
                  (x ^ i / (m + 1) ^ ((i : ℤ) + cp.2)) *
                  (1 / ((σ : ℝ) ^ i * (prod_a r k u) ^ i))
              else 0)) -
            sign_sigma σ * (∑' d : ℕ, (if d ≥ 2 then
              (1 / (2 * (m + 1) ^ 2)) * ((d + 1 : ℝ)) * (m / (m + 1)) ^ d *
              ∑ i ∈ Finset.Icc 2 d,
                (-1 : ℝ) ^ i * (Nat.choose d i : ℝ) * (x / m) ^ i *
                (1 / ((σ : ℝ) ^ i * (prod_a r k u) ^ i)) * B_2i i
            else 0))) := by
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [formule_II_2, zero_add]
          ring
      _ = _ := by
          rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, h_lin, sum_sign_div_sigma,
            zero_mul, zero_add]
  rw [h_sum_sigma, mul_sub, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← mul_assoc, mul_comm (sign_multi r k u) (sign_sigma σ), mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun cp _ => ?_
    rw [← mul_assoc, mul_comm (sign_multi r k u) (tau cp), mul_assoc]
    congr 1
    rw [← tsum_mul_left]
  · refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← mul_assoc, mul_comm (sign_multi r k u) (sign_sigma σ), mul_assoc]
    congr 1
    rw [← tsum_mul_left]
/-!
## Bloc 2A.2 : Décomposition globale de $g_{w_r,\dots,w_n,n}(x)$ (Formules II.12B–C, page 10)
-/

/-- Lemme abstrait de permutation $\sum_{k=k_0}^n \sum_{u} \sum_{t=0}^\infty f(k, u, t)
    = \sum_{t=0}^\infty \sum_{k=k_0}^n \sum_{u} f(k, u, t)$. -/
lemma sum_sum_tsum_comm (r k₀ n : ℕ) (w : ℕ → ℕ)
    (f : (k : ℕ) → MultiIdxType r k → ℕ → ℝ)
    (hf : ∀ k u, Summable (f k u)) :
    (∑ k ∈ Finset.Icc k₀ n, ∑ u ∈ MultiIdx r k w, ∑' t : ℕ, f k u t) =
      ∑' t : ℕ, ∑ k ∈ Finset.Icc k₀ n, ∑ u ∈ MultiIdx r k w, f k u t := by
  have h_inner : ∀ k, (∑ u ∈ MultiIdx r k w, ∑' t : ℕ, f k u t) =
      ∑' t : ℕ, ∑ u ∈ MultiIdx r k w, f k u t :=
    fun k => (Summable.tsum_finsetSum (fun u _ => hf k u)).symm
  simp_rw [h_inner]
  exact (Summable.tsum_finsetSum (fun k _ => summable_sum fun u _ => hf k u)).symm

/-- Lemme abstrait de permutation de somme finie triple. -/
lemma sum_sum_sum_comm {α : Type*} (S : Finset α) (r k₀ n : ℕ) (w : ℕ → ℕ)
    (f : (k : ℕ) → MultiIdxType r k → α → ℝ) :
    (∑ k ∈ Finset.Icc k₀ n, ∑ u ∈ MultiIdx r k w, ∑ a ∈ S, f k u a) =
      ∑ a ∈ S, ∑ k ∈ Finset.Icc k₀ n, ∑ u ∈ MultiIdx r k w, f k u a := by
  have h_inner : ∀ k, (∑ u ∈ MultiIdx r k w, ∑ a ∈ S, f k u a) =
      ∑ a ∈ S, ∑ u ∈ MultiIdx r k w, f k u a :=
    fun _ => Finset.sum_comm
  simp_rw [h_inner]
  exact Finset.sum_comm

/-- Mise en facteur d'un scalaire dans une somme double. -/
lemma mul_sum_sum (r k₀ n : ℕ) (w : ℕ → ℕ) (c : ℝ)
    (f : (k : ℕ) → MultiIdxType r k → ℝ) :
    (∑ k ∈ Finset.Icc k₀ n, ∑ u ∈ MultiIdx r k w, c * f k u) =
      c * (∑ k ∈ Finset.Icc k₀ n, ∑ u ∈ MultiIdx r k w, f k u) := by
  simp_rw [← Finset.mul_sum]

/-- Raccordement de la somme multiple de `term2_ku` avec `g_wr_wn_n_2`. -/
lemma tsum_term2_eq_g2 (r k₀ n : ℕ) (w : ℕ → ℕ) (σ : ℕ) (cp : ℤ × ℤ) (m x : ℝ) :
    (∑' t : ℕ, ∑ k ∈ Finset.Icc k₀ n, ∑ u ∈ MultiIdx r k w,
      sign_multi r k u * term2_ku r k u σ cp m x t) =
    g_wr_wn_n_2 r k₀ n w σ cp.1 cp.2 m x := by
  unfold g_wr_wn_n_2
  refine tsum_congr fun t => ?_
  by_cases ht : t ≥ 2
  · simp only [ht, ↓reduceIte]
    unfold g_wr_wn_n_2_term
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun u _ => ?_
    simp only [term2_ku, ht, ↓reduceIte, mul_assoc]
  · simp only [ht, ↓reduceIte, term2_ku, mul_zero]
    exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => rfl

/-- Raccordement de la somme multiple de `term3_ku` avec `g_wr_wn_n_3`. -/
lemma tsum_term3_eq_g3 (r h₀ n : ℕ) (w : ℕ → ℕ) (σ : ℕ) (m x : ℝ) :
    (∑' d : ℕ, ∑ h ∈ Finset.Icc h₀ n, ∑ u ∈ MultiIdx r h w,
      sign_multi r h u * term3_ku r h u σ m x d) =
    g_wr_wn_n_3 r h₀ n w σ m x := by
  unfold g_wr_wn_n_3
  refine tsum_congr fun d => ?_
  by_cases hd : d ≥ 2
  · simp only [hd, ↓reduceIte]
    unfold g_wr_wn_n_3_term
    refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun u _ => ?_
    simp only [term3_ku, hd, ↓reduceIte, mul_assoc]
  · simp only [hd, ↓reduceIte, term3_ku, mul_zero]
    exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => rfl

/-- **Formules (II.12B) et (II.12C)** (Page 10) :
    La fonction $g_{w_r,\dots,w_n,n}(x) = H_{w_r,\dots,w_n,n}[S](x)$ est une combinaison linéaire
    finie des fonctions $g_{w_r,\dots,w_n,n,2}(\sigma, c, p, x)$ et $g_{w_r,\dots,w_n,n,3}(\sigma, x)$
    pour $\sigma \in \{1, 2, 3, 5, 30\}$ et $(c, p) \in \{(0, 1), (-1, 0), (-2, -1)\}$. -/
lemma decomposition_g_wr_wn_n (r k₀ n : ℕ) (w : ℕ → ℕ) (m x : ℝ)
    (hx : 0 < x) (hm : x < m)
    (h_summ2 : ∀ (k : ℕ) (u : MultiIdxType r k) (σ : ℕ) (cp : ℤ × ℤ),
      Summable (term2_ku r k u σ cp m x))
    (h_summ3 : ∀ (k : ℕ) (u : MultiIdxType r k) (σ : ℕ),
      Summable (term3_ku r k u σ m x)) :
    g_wr_wn_n r k₀ n w x =
      ∑ σ ∈ SigmaSet, sign_sigma σ *
        (∑ cp ∈ CouplesCP, tau cp * g_wr_wn_n_2 r k₀ n w σ cp.1 cp.2 m x) -
      ∑ σ ∈ SigmaSet, sign_sigma σ * g_wr_wn_n_3 r k₀ n w σ m x := by
  unfold g_wr_wn_n
  simp_rw [decomposition_term_ku r _ _ m x hx hm, Finset.sum_sub_distrib]
  congr 1
  · rw [sum_sum_sum_comm SigmaSet r k₀ n w]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [mul_sum_sum r k₀ n w (sign_sigma σ)]
    congr 1
    rw [sum_sum_sum_comm CouplesCP r k₀ n w]
    refine Finset.sum_congr rfl fun cp _ => ?_
    rw [mul_sum_sum r k₀ n w (tau cp)]
    congr 1
    rw [sum_sum_tsum_comm r k₀ n w
      (fun k u t => sign_multi r k u * term2_ku r k u σ cp m x t)
      (fun k u => (h_summ2 k u σ cp).mul_left _)]
    exact tsum_term2_eq_g2 r k₀ n w σ cp m x
  · rw [sum_sum_sum_comm SigmaSet r k₀ n w]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [mul_sum_sum r k₀ n w (sign_sigma σ)]
    congr 1
    rw [sum_sum_tsum_comm r k₀ n w
      (fun k u d => sign_multi r k u * term3_ku r k u σ m x d)
      (fun k u => (h_summ3 k u σ).mul_left _)]
    exact tsum_term3_eq_g3 r k₀ n w σ m x


end Decomposition_Section_II_1
/-!
## Bloc 2B.1 : Convergence et majoration de $\sum_{u=1}^\infty \frac{1}{a_u^2}$ (Annexe II.1, p. 45)
-/

section Estimations_Annexe_II_1_Partie_1

/-- Croissance linéaire de la suite de Tchebychev ($a_u \ge 3u$ pour $u \ge 1$, page 3). -/
axiom a_ge_linear : ∀ u : ℕ, 1 ≤ u → (3 : ℝ) * (u : ℝ) ≤ a u

/-- Majorant télescopique $b_{tel}(u) = \frac{1}{4 u (u + 1)}$ pour $u \ge 1$ (et $0$ en $0$). -/
def b_tel (u : ℕ) : ℝ :=
  if u ≥ 1 then 1 / (4 * (u : ℝ) * ((u : ℝ) + 1)) else 0

lemma b_tel_nonneg (u : ℕ) : 0 ≤ b_tel u := by
  unfold b_tel
  split_ifs <;> positivity

lemma partial_sum_b_tel (N : ℕ) :
    ∑ u ∈ Finset.range (N + 1), b_tel u = 1 / 4 - 1 / (4 * ((N : ℝ) + 1)) := by
  induction N with
  | zero =>
    simp [b_tel]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have hk : k + 1 ≥ 1 := by omega
    simp only [b_tel, hk, ↓reduceIte]
    push_cast
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have hk2 : (k : ℝ) + 1 + 1 ≠ 0 := by positivity
    field_simp [hk1, hk2]
    ring

lemma hasSum_b_tel : HasSum b_tel (1 / 4) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg b_tel_nonneg]
  have h_eq : (fun N : ℕ => ∑ u ∈ Finset.range N, b_tel u) =
      (fun N : ℕ => if N = 0 then 0 else 1 / 4 - 1 / (4 * (N : ℝ))) := by
    ext N
    rcases N with _ | k
    · simp
    · simp only [Nat.add_eq_zero, one_ne_zero, and_false, ↓reduceIte]
      rw [partial_sum_b_tel k]
      push_cast
      ring
  rw [h_eq]
  have h_lim0 : Tendsto (fun N : ℕ => 1 / (4 * (N : ℝ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ => 4 * (N : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop
    exact tendsto_const_nhds.div_atTop h1
  have h_lim : Tendsto (fun N : ℕ => 1 / 4 - 1 / (4 * (N : ℝ))) atTop (𝓝 (1 / 4)) := by
    simpa using tendsto_const_nhds.sub h_lim0
  refine h_lim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN0 : N ≠ 0 := by omega
  simp [hN0]

lemma inv_a_sq_le_b_tel (u : ℕ) :
    (if u ≥ 1 then 1 / (a u) ^ 2 else 0) ≤ b_tel u := by
  unfold b_tel
  split_ifs with hu
  · have hu_ge1 : (1 : ℝ) ≤ (u : ℝ) := Nat.one_le_cast.mpr hu
    have hu_pos : (0 : ℝ) < (u : ℝ) := by linarith
    have ha_ge : (3 : ℝ) * (u : ℝ) ≤ a u := a_ge_linear u hu
    have hsq : 9 * (u : ℝ) ^ 2 ≤ (a u) ^ 2 := by
      calc 9 * (u : ℝ) ^ 2 = ((3 : ℝ) * (u : ℝ)) ^ 2 := by ring
        _ ≤ (a u) ^ 2 := sq_le_sq.mpr
            (by rw [abs_of_pos (by positivity), abs_of_pos (a_pos u)]; exact ha_ge)
    have h_cmp : 4 * (u : ℝ) * ((u : ℝ) + 1) ≤ (a u) ^ 2 := by nlinarith
    rw [div_le_div_iff₀ (sq_pos_of_pos (a_pos u)) (by positivity)]
    linarith
  · exact le_rfl

/-- Convergence de la série $\sum_{u=1}^{\infty} \frac{1}{a_u^2}$. -/
lemma summable_inv_a_sq : Summable (fun u : ℕ => if u ≥ 1 then 1 / (a u) ^ 2 else 0) :=
  Summable.of_nonneg_of_le (fun u => by split_ifs <;> positivity) inv_a_sq_le_b_tel
    hasSum_b_tel.summable

/-- Constante $C_a = \sum_{u=1}^{\infty} \frac{1}{a_u^2} \in (0, 1)$. -/
def C_a : ℝ := ∑' u : ℕ, if u ≥ 1 then 1 / (a u) ^ 2 else 0

lemma C_a_pos : 0 < C_a := by
  unfold C_a
  have ha1 : 0 < 1 / (a 1) ^ 2 := div_pos zero_lt_one (sq_pos_of_pos (a_pos 1))
  refine lt_of_lt_of_le ha1 ?_
  have h1 : (if (1 : ℕ) ≥ 1 then 1 / (a 1) ^ 2 else 0) = 1 / (a 1) ^ 2 := by simp
  rw [← h1]
  exact summable_inv_a_sq.le_tsum 1 (fun u _ => by split_ifs <;> positivity)

lemma C_a_lt_one : C_a < 1 := by
  unfold C_a
  have h_le : (∑' u : ℕ, if u ≥ 1 then 1 / (a u) ^ 2 else 0) ≤ ∑' u : ℕ, b_tel u :=
    summable_inv_a_sq.tsum_le_tsum inv_a_sq_le_b_tel hasSum_b_tel.summable
  rw [hasSum_b_tel.tsum_eq] at h_le
  linarith

/-- Majoration d'une somme partielle $\sum_{u=u_0}^w \frac{1}{a_u^2} \le C_a$. -/
lemma sum_Icc_inv_a_sq_le_C_a (u₀ w : ℕ) (hu₀ : 1 ≤ u₀) :
    ∑ u ∈ Finset.Icc u₀ w, 1 / (a u) ^ 2 ≤ C_a := by
  unfold C_a
  have h_eq : ∑ u ∈ Finset.Icc u₀ w, 1 / (a u) ^ 2 =
      ∑ u ∈ Finset.Icc u₀ w, (if u ≥ 1 then 1 / (a u) ^ 2 else 0) := by
    refine Finset.sum_congr rfl fun u hu => ?_
    have hu1 : u ≥ 1 := le_trans hu₀ (Finset.mem_Icc.mp hu).1
    simp [hu1]
  rw [h_eq]
  exact summable_inv_a_sq.sum_le_tsum (Finset.Icc u₀ w) (fun u _ => by split_ifs <;> positivity)

/-!
## Bloc 2B.2 : Identité combinatoire sur les coefficients binomiaux
-/

/-- Identité d'absorption sur $\mathbb{N}$ : $(k + 1) \binom{n + 1}{k + 1} = (n + 1) \binom{n}{k}$. -/
lemma succ_mul_choose_succ (n k : ℕ) :
    (k + 1) * Nat.choose (n + 1) (k + 1) = (n + 1) * Nat.choose n k := by
  induction n generalizing k with
  | zero =>
    rcases k with _ | k'
    · simp
    · simp [Nat.choose_eq_zero_of_lt (by omega : 1 < k' + 1 + 1)]
  | succ n ih =>
    rcases k with _ | k'
    · simp [Nat.choose_one_right]
    · have h1 := ih (k' + 1)
      have h2 := ih k'
      rw [Nat.choose_succ_succ (n + 1) (k' + 1), Nat.choose_succ_succ n k']
      rw [Nat.choose_succ_succ n k'] at h2
      simp only [Nat.succ_eq_add_one] at h1 h2 ⊢
      nlinarith

/-- Pour $2 \le i \le t$, $\binom{t}{i} \le \frac{t(t-1)}{2} \binom{t-2}{i-2}$. -/
lemma choose_le_pair_choose (t i : ℕ) (hi : 2 ≤ i) (hit : i ≤ t) :
    (Nat.choose t i : ℝ) ≤ ((t * (t - 1) : ℕ) / 2 : ℝ) * (Nat.choose (t - 2) (i - 2) : ℝ) := by
  have h_id : i * (i - 1) * Nat.choose t i = t * (t - 1) * Nat.choose (t - 2) (i - 2) := by
    obtain ⟨t', rfl⟩ := Nat.exists_eq_add_of_le (by omega : 2 ≤ t)
    obtain ⟨i', rfl⟩ := Nat.exists_eq_add_of_le hi
    have hi't' : i' ≤ t' := by omega
    have h_sub_t2 : (2 + t') - 2 = t' := by omega
    have h_sub_i2 : (2 + i') - 2 = i' := by omega
    have h_sub_t1 : (2 + t') - 1 = t' + 1 := by omega
    have h_sub_i1 : (2 + i') - 1 = i' + 1 := by omega
    have h_t_eq : 2 + t' = (t' + 1) + 1 := by omega
    have h_i_eq : 2 + i' = (i' + 1) + 1 := by omega
    rw [h_sub_t2, h_sub_i2, h_sub_t1, h_sub_i1, h_t_eq, h_i_eq]
    have h1 := succ_mul_choose_succ (t' + 1) (i' + 1)
    have h2 := succ_mul_choose_succ t' i'
    nlinarith
  have hi_ge2 : (2 : ℝ) ≤ ((i * (i - 1) : ℕ) : ℝ) := by
    have h_nat : 2 ≤ i * (i - 1) := by
      obtain ⟨i', rfl⟩ := Nat.exists_eq_add_of_le hi
      have h_sub_i1 : (2 + i') - 1 = i' + 1 := by omega
      rw [h_sub_i1]
      nlinarith
    exact Nat.cast_le.mpr h_nat
  have h_cast : ((i * (i - 1) : ℕ) : ℝ) * (Nat.choose t i : ℝ) =
      ((t * (t - 1) : ℕ) : ℝ) * (Nat.choose (t - 2) (i - 2) : ℝ) := by
    exact_mod_cast h_id
  have h_nonneg : (0 : ℝ) ≤ (Nat.choose t i : ℝ) := Nat.cast_nonneg _
  nlinarith

/-!
## Bloc 2B.3 : Réduction binomiale de la somme sur $i \in \{2, \dots, t\}$
-/

/-- Réindexation et formule du binôme pour $t \ge 2$ :
    $\sum_{i=2}^t \binom{t-2}{i-2} \left(\frac{m}{m+1}\right)^{t-i} \left(\frac{y}{m+1}\right)^{i-2}
    = \left(\frac{m+y}{m+1}\right)^{t-2}$. -/
lemma binom_sum_shifted (m y : ℝ) (hm1 : 0 < m + 1) (t : ℕ) (ht : 2 ≤ t) :
    ∑ i ∈ Finset.Icc 2 t,
      (Nat.choose (t - 2) (i - 2) : ℝ) * (m / (m + 1)) ^ (t - i) * (y / (m + 1)) ^ (i - 2) =
    ((m + y) / (m + 1)) ^ (t - 2) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le ht
  simp only [Nat.add_sub_cancel_left]
  have h_bij : ∑ i ∈ Finset.Icc 2 (2 + s),
      (Nat.choose s (i - 2) : ℝ) * (m / (m + 1)) ^ (2 + s - i) * (y / (m + 1)) ^ (i - 2) =
      ∑ j ∈ Finset.range (s + 1),
        (y / (m + 1)) ^ j * (m / (m + 1)) ^ (s - j) * (Nat.choose s j : ℝ) := by
    refine Finset.sum_nbij (fun i => i - 2) ?_ ?_ ?_ ?_
    · intro i hi
      have := Finset.mem_Icc.mp hi
      exact Finset.mem_range.mpr (by omega)
    · intro i₁ hi₁ i₂ hi₂ h_eq
      dsimp only at h_eq
      have := (Finset.mem_Icc.mp hi₁).1
      have := (Finset.mem_Icc.mp hi₂).1
      omega
    · intro j hj
      have hj' := Finset.mem_range.mp hj
      refine ⟨j + 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      simp
    · intro i hi
      have := (Finset.mem_Icc.mp hi).1
      have h_sub : 2 + s - i = s - (i - 2) := by omega
      rw [h_sub]
      ring
  rw [h_bij, ← add_pow]
  congr 1
  field_simp [ne_of_gt hm1]
  ring

/-!
## Bloc 2B.4 : Majoration de la somme interne de `term2_ku` (Annexe II.1, pages 44–45)
-/

/-- Majoration de la somme binomiale interne dans `term2_ku` (Pages 44–45). -/
lemma abs_binom_sum_term2_le (σ : ℕ) (hσ : 1 ≤ σ) (p : ℤ) (m x A : ℝ)
    (hx : 0 < x) (hm : 0 < m) (hA : 0 < A) (t : ℕ) (ht : 2 ≤ t) :
    |∑ i ∈ Finset.Icc 2 t, (-1 : ℝ) ^ i * (Nat.choose t i : ℝ) * (m / (m + 1)) ^ (t - i) *
      (x ^ i / (m + 1) ^ ((i : ℤ) + p)) * (1 / ((σ : ℝ) ^ i * A ^ i))| ≤
    (1 / (m + 1) ^ p) * ((t * (t - 1) : ℕ) / 2 : ℝ) *
      ((m + x / ((σ : ℝ) * A)) / (m + 1)) ^ (t - 2) *
      (x / ((m + 1) * (σ : ℝ) * A)) ^ 2 := by
  have hm1_pos : 0 < m + 1 := by linarith
  have hσ_pos : (0 : ℝ) < (σ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hσA_pos : 0 < (σ : ℝ) * A := mul_pos hσ_pos hA
  let y : ℝ := x / ((σ : ℝ) * A)
  have h_term : ∀ i ∈ Finset.Icc 2 t,
      |(-1 : ℝ) ^ i * (Nat.choose t i : ℝ) * (m / (m + 1)) ^ (t - i) *
        (x ^ i / (m + 1) ^ ((i : ℤ) + p)) * (1 / ((σ : ℝ) ^ i * A ^ i))| ≤
      (1 / (m + 1) ^ p) * ((t * (t - 1) : ℕ) / 2 : ℝ) *
        (y / (m + 1)) ^ 2 *
        ((Nat.choose (t - 2) (i - 2) : ℝ) * (m / (m + 1)) ^ (t - i) *
          (y / (m + 1)) ^ (i - 2)) := by
    intro i hi
    obtain ⟨hi2, hit⟩ := Finset.mem_Icc.mp hi
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    rw [abs_of_nonneg (pow_nonneg (div_nonneg (le_of_lt hm) (le_of_lt hm1_pos)) _)]
    rw [abs_of_nonneg (div_nonneg (pow_nonneg (le_of_lt hx) _) (zpow_nonneg (le_of_lt hm1_pos) _))]
    rw [abs_of_nonneg (div_nonneg zero_le_one
      (mul_nonneg (pow_nonneg (le_of_lt hσ_pos) _) (pow_nonneg (le_of_lt hA) _)))]
    have h_zpow : (m + 1) ^ ((i : ℤ) + p) = (m + 1) ^ i * (m + 1) ^ p := by
      rw [zpow_add₀ (ne_of_gt hm1_pos), zpow_natCast]
    have h_y_div : y / (m + 1) = x / ((m + 1) * (σ : ℝ) * A) := by
      simp only [y]; rw [div_div]; ring
    have h_split_pow : (x ^ i / ((m + 1) ^ i * (m + 1) ^ p)) * (1 / ((σ : ℝ) ^ i * A ^ i)) =
        (1 / (m + 1) ^ p) * (y / (m + 1)) ^ 2 * (y / (m + 1)) ^ (i - 2) := by
      rw [h_y_div]
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi2
      simp only [Nat.add_sub_cancel_left]
      rw [pow_add, pow_add, pow_add, pow_add]
      have h_pow_j : (x / ((m + 1) * (σ : ℝ) * A)) ^ j =
          x ^ j / ((m + 1) ^ j * (σ : ℝ) ^ j * A ^ j) := by
        rw [div_pow, mul_pow, mul_pow]
      have h_pow_2 : (x / ((m + 1) * (σ : ℝ) * A)) ^ 2 =
          x ^ 2 / ((m + 1) ^ 2 * (σ : ℝ) ^ 2 * A ^ 2) := by
        rw [div_pow, mul_pow, mul_pow]
      rw [h_pow_j, h_pow_2]
      field_simp [ne_of_gt hm1_pos, ne_of_gt hσ_pos, ne_of_gt hA]
    calc (Nat.choose t i : ℝ) * (m / (m + 1)) ^ (t - i) *
          (x ^ i / (m + 1) ^ ((i : ℤ) + p)) * (1 / ((σ : ℝ) ^ i * A ^ i))
      _ = (Nat.choose t i : ℝ) * (m / (m + 1)) ^ (t - i) *
            ((x ^ i / ((m + 1) ^ i * (m + 1) ^ p)) * (1 / ((σ : ℝ) ^ i * A ^ i))) := by
          rw [h_zpow]; ring
      _ = (Nat.choose t i : ℝ) * (m / (m + 1)) ^ (t - i) *
            ((1 / (m + 1) ^ p) * (y / (m + 1)) ^ 2 * (y / (m + 1)) ^ (i - 2)) := by
          rw [h_split_pow]
      _ ≤ (((t * (t - 1) : ℕ) / 2 : ℝ) * (Nat.choose (t - 2) (i - 2) : ℝ)) *
            (m / (m + 1)) ^ (t - i) *
            ((1 / (m + 1) ^ p) * (y / (m + 1)) ^ 2 * (y / (m + 1)) ^ (i - 2)) := by
          gcongr
          exact choose_le_pair_choose t i hi2 hit
      _ = (1 / (m + 1) ^ p) * ((t * (t - 1) : ℕ) / 2 : ℝ) *
            (y / (m + 1)) ^ 2 *
            ((Nat.choose (t - 2) (i - 2) : ℝ) * (m / (m + 1)) ^ (t - i) *
              (y / (m + 1)) ^ (i - 2)) := by
          ring
  have hy_eq : y / (m + 1) = x / ((m + 1) * (σ : ℝ) * A) := by
    simp only [y]; rw [div_div]; ring
  calc |∑ i ∈ Finset.Icc 2 t, (-1 : ℝ) ^ i * (Nat.choose t i : ℝ) * (m / (m + 1)) ^ (t - i) *
        (x ^ i / (m + 1) ^ ((i : ℤ) + p)) * (1 / ((σ : ℝ) ^ i * A ^ i))|
    _ ≤ ∑ i ∈ Finset.Icc 2 t, |(-1 : ℝ) ^ i * (Nat.choose t i : ℝ) * (m / (m + 1)) ^ (t - i) *
          (x ^ i / (m + 1) ^ ((i : ℤ) + p)) * (1 / ((σ : ℝ) ^ i * A ^ i))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.Icc 2 t,
          (1 / (m + 1) ^ p) * ((t * (t - 1) : ℕ) / 2 : ℝ) *
          (y / (m + 1)) ^ 2 *
          ((Nat.choose (t - 2) (i - 2) : ℝ) * (m / (m + 1)) ^ (t - i) *
            (y / (m + 1)) ^ (i - 2)) :=
        Finset.sum_le_sum h_term
    _ = (1 / (m + 1) ^ p) * ((t * (t - 1) : ℕ) / 2 : ℝ) *
          (y / (m + 1)) ^ 2 *
          ∑ i ∈ Finset.Icc 2 t,
            (Nat.choose (t - 2) (i - 2) : ℝ) * (m / (m + 1)) ^ (t - i) *
            (y / (m + 1)) ^ (i - 2) := by
        rw [← Finset.mul_sum]
    _ = (1 / (m + 1) ^ p) * ((t * (t - 1) : ℕ) / 2 : ℝ) *
          ((m + x / ((σ : ℝ) * A)) / (m + 1)) ^ (t - 2) *
          (x / ((m + 1) * (σ : ℝ) * A)) ^ 2 := by
        rw [binom_sum_shifted m y hm1_pos t ht, hy_eq]
        simp only [y]
        ring

end Estimations_Annexe_II_1_Partie_1
/-!
## Bloc 2C.1A.1 : Majorations factorielles et série polynomiale-géométrique (Pages 45–46)
-/

section Annexe_II_1_Partie_1_Convergence

/-- Majoration du rapport factoriel $\frac{(t+c)!}{t!} \le (t + 2)^2$ pour $c \in \{0, -1, -2\}$. -/
lemma factorial_ratio_le (t : ℕ) (c : ℤ) (hc : c ∈ ({0, -1, -2} : Finset ℤ)) :
    (((t + c).toNat.factorial : ℝ) / (t.factorial : ℝ)) ≤ ((t : ℝ) + 2) ^ 2 := by
  have ht_pos : (0 : ℝ) < (t.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos t)
  have h_le_nat : (t + c).toNat ≤ t := by
    fin_cases hc <;> omega
  have h_fact_le : ((t + c).toNat.factorial : ℝ) ≤ (t.factorial : ℝ) :=
    Nat.cast_le.mpr (Nat.factorial_le h_le_nat)
  have h_div_le_one : (((t + c).toNat.factorial : ℝ) / (t.factorial : ℝ)) ≤ 1 :=
    (div_le_one ht_pos).mpr h_fact_le
  have ht_nonneg : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
  nlinarith

/-- Majoration élémentaire : pour tout $q \in (0, 1)$, il existe $r \in (0, 1)$ et $C > 0$
    tels que $(t + 2)^4 q^{t - 2} \le C r^t$ pour tout $t \ge 2$. -/
lemma poly_geom_le_geom {q : ℝ} (hq_pos : 0 < q) (hq1 : q < 1) :
    ∃ (r C : ℝ), 0 ≤ r ∧ r < 1 ∧ 0 ≤ C ∧
      ∀ t : ℕ, 2 ≤ t → ((t : ℝ) + 2) ^ 4 * q ^ (t - 2) ≤ C * r ^ t := by
  let r : ℝ := (q + 1) / 2
  have hr_pos : 0 < r := by dsimp [r]; linarith
  have hr_lt1 : r < 1 := by dsimp [r]; linarith
  have h_qr : q < r := by dsimp [r]; linarith
  have h_lim : Tendsto (fun t : ℕ => (((t : ℝ) + 3) / ((t : ℝ) + 2)) ^ 4 * q) atTop (𝓝 q) := by
    have h1 : Tendsto (fun t : ℕ => ((t : ℝ) + 3) / ((t : ℝ) + 2)) atTop (𝓝 1) := by
      have h_eq : (fun t : ℕ => ((t : ℝ) + 3) / ((t : ℝ) + 2)) =
          (fun t : ℕ => 1 + 1 / ((t : ℝ) + 2)) := by
        ext t
        have ht_ne : (t : ℝ) + 2 ≠ 0 := by positivity
        field_simp [ht_ne]
        ring
      rw [h_eq]
      have h_inv0 : Tendsto (fun t : ℕ => 1 / ((t : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
      simpa using tendsto_const_nhds.add h_inv0
    simpa using (h1.pow 4).mul_const q
  rw [Metric.tendsto_atTop] at h_lim
  obtain ⟨T₁, hT₁⟩ := h_lim (r - q) (by linarith)
  let T₀ := max T₁ 2
  let u : ℕ → ℝ := fun t => (((t : ℝ) + 2) ^ 4 * q ^ (t - 2)) / r ^ t
  have hu_anti : ∀ t ≥ T₀, u (t + 1) ≤ u t := by
    intro t ht
    have ht1 : T₁ ≤ t := le_trans (le_max_left _ _) ht
    have ht2 : 2 ≤ t := le_trans (le_max_right _ _) ht
    have h_dist := hT₁ t ht1
    rw [Real.dist_eq, abs_lt] at h_dist
    have h_step_le : (((t : ℝ) + 3) / ((t : ℝ) + 2)) ^ 4 * q ≤ r := by linarith [h_dist.2]
    dsimp only [u]
    have hsub : (t + 1) - 2 = (t - 2) + 1 := by omega
    rw [hsub, pow_succ q, pow_succ r]
    have ht_pos : (0 : ℝ) < (t : ℝ) + 2 := by positivity
    have hr_pow_pos : 0 < r ^ t := pow_pos hr_pos _
    rw [div_le_div_iff₀ (mul_pos hr_pow_pos hr_pos) hr_pow_pos]
    have h_lhs : (((t + 1 : ℕ) : ℝ) + 2) ^ 4 * (q ^ (t - 2) * q) * r ^ t =
        ((((t : ℝ) + 3) / ((t : ℝ) + 2)) ^ 4 * q) *
          (((t : ℝ) + 2) ^ 4 * q ^ (t - 2) * r ^ t) := by
      push_cast
      rw [div_pow]
      field_simp [ne_of_gt ht_pos]
      ring
    have h_rhs : ((t : ℝ) + 2) ^ 4 * q ^ (t - 2) * (r ^ t * r) =
        r * (((t : ℝ) + 2) ^ 4 * q ^ (t - 2) * r ^ t) := by ring
    rw [h_lhs, h_rhs]
    exact mul_le_mul_of_nonneg_right h_step_le (by positivity)
  have hu_le_T₀ : ∀ t ≥ T₀, u t ≤ u T₀ := by
    intro t ht
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
    induction d with
    | zero => simp
    | succ d ih =>
      have h_step := hu_anti (T₀ + d) (by omega)
      have h_prev := ih (by omega)
      have h_eq : T₀ + (d + 1) = (T₀ + d) + 1 := by omega
      rw [h_eq]
      linarith
  let M_fin : ℝ := ∑ k ∈ Finset.Icc 2 T₀, u k
  refine ⟨r, M_fin + u T₀, le_of_lt hr_pos, hr_lt1, ?_, fun t ht2 => ?_⟩
  · have h1 : 0 ≤ M_fin := Finset.sum_nonneg fun k _ => by dsimp [u]; positivity
    have h2 : 0 ≤ u T₀ := by dsimp [u]; positivity
    linarith
  · have hu_bound : u t ≤ M_fin + u T₀ := by
      by_cases htT : t ≤ T₀
      · have h_mem : t ∈ Finset.Icc 2 T₀ := Finset.mem_Icc.mpr ⟨ht2, htT⟩
        have h_le_sum : u t ≤ M_fin :=
          Finset.single_le_sum (fun k _ => by dsimp [u]; positivity) h_mem
        have h2 : 0 ≤ u T₀ := by dsimp [u]; positivity
        linarith
      · have h1 : 0 ≤ M_fin := Finset.sum_nonneg fun k _ => by dsimp [u]; positivity
        linarith [hu_le_T₀ t (by omega)]
    have hr_pow_pos : 0 < r ^ t := pow_pos hr_pos _
    dsimp only [u] at hu_bound
    rw [div_le_iff₀ hr_pow_pos] at hu_bound
    exact hu_bound

/-- Pour tout $q \in [0, 1)$, la série $\sum_{t=2}^{\infty} (t + 2)^4 q^{t - 2}$ est sommable. -/
lemma summable_poly_geom {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun t : ℕ => if t ≥ 2 then ((t : ℝ) + 2) ^ 4 * q ^ (t - 2) else 0) := by
  rcases eq_or_lt_of_le hq0 with rfl | hq_pos
  · refine summable_of_ne_finset_zero (s := Finset.range 3) fun t ht => ?_
    have ht3 : 3 ≤ t := by simp only [Finset.mem_range] at ht; omega
    have ht2 : t ≥ 2 := by omega
    have hsub : t - 2 ≠ 0 := by omega
    simp [ht2, zero_pow hsub]
  · obtain ⟨r, C, hr0, hr1, _, h_bound⟩ := poly_geom_le_geom hq_pos hq1
    refine Summable.of_nonneg_of_le
      (fun t => by split_ifs <;> positivity)
      (fun t => ?_)
      ((summable_geometric_of_lt_one hr0 hr1).mul_left C)
    split_ifs with ht2
    · exact h_bound t ht2
    · positivity
/-!
## Bloc 2C.1A.2 : Minoration des produits et sommabilité de `term2_ku` (Page 45)
-/

/-- Monotonie faible $a_1 \le a_u$ pour tout $u \ge 1$. -/
lemma a_one_le_of_ge_one (u : ℕ) (hu : 1 ≤ u) : a 1 ≤ a u := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hu
  induction d with
  | zero => simp
  | succ d ih =>
    have h_step : a (1 + d) ≤ a (1 + (d + 1)) :=
      le_of_lt (a_strictMono (by omega))
    linarith [ih (by omega)]

/-- Tout produit fini de termes $\ge 1$ dans $\mathbb{R}$ est $\ge 1$. -/
lemma finset_prod_ge_one {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 1 ≤ f i) :
    1 ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx]
    have hx1 : 1 ≤ f x := hf x (Finset.mem_insert_self x s)
    have hs1 : 1 ≤ ∏ i ∈ s, f i := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    nlinarith

/-- Pour tout multi-indice $u \in \text{MultiIdx}(r, k, w)$, on a $\prod_{i=r}^k a_{u_i} \ge 1$. -/
lemma prod_a_ge_one {r k : ℕ} {w : ℕ → ℕ} {u : MultiIdxType r k} (hu : u ∈ MultiIdx r k w) :
    1 ≤ prod_a r k u := by
  unfold prod_a
  refine finset_prod_ge_one _ _ fun i _ => ?_
  have ha1_gt1 : (1 : ℝ) ≤ a 1 := by linarith [a_one_ge]
  have hu_mem := (Finset.mem_pi.mp hu) i.val i.property
  have hu1 : 1 ≤ u i.val i.property := (Finset.mem_Icc.mp hu_mem).1
  exact le_trans ha1_gt1 (a_one_le_of_ge_one _ hu1)

/-- Sommabilité individuelle de `term2_ku` lorsque $\prod_{i=r}^k a_{u_i} > x$ (Page 45). -/
lemma summable_term2_ku (r k : ℕ) {w : ℕ → ℕ} {u : MultiIdxType r k} (_hu : u ∈ MultiIdx r k w)
    (σ : ℕ) (hσ : 1 ≤ σ) (cp : ℤ × ℤ) (hc : cp.1 ∈ ({0, -1, -2} : Finset ℤ)) (m x : ℝ)
    (hx : 0 < x) (hm : 0 < m) (hA_gt : x < prod_a r k u) :
    Summable (term2_ku r k u σ cp m x) := by
  have hm1_pos : 0 < m + 1 := by linarith
  have hA_pos : 0 < prod_a r k u := lt_trans hx hA_gt
  have hσ_pos : (0 : ℝ) < (σ : ℝ) := Nat.cast_pos.mpr (by omega)
  let q : ℝ := (m + x / ((σ : ℝ) * prod_a r k u)) / (m + 1)
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := by
    have hσ1 : (1 : ℝ) ≤ (σ : ℝ) := Nat.one_le_cast.mpr hσ
    have h_div_lt1 : x / ((σ : ℝ) * prod_a r k u) < 1 := by
      rw [div_lt_one (mul_pos hσ_pos hA_pos)]
      nlinarith
    have h_num_lt : m + x / ((σ : ℝ) * prod_a r k u) < m + 1 := by linarith
    dsimp only [q]
    exact (div_lt_one hm1_pos).mpr h_num_lt
  let C : ℝ := (1 / (m + 1) ^ cp.2) * (x / ((m + 1) * (σ : ℝ) * prod_a r k u)) ^ 2
  have h_dom : Summable
      (fun t : ℕ => C * (if t ≥ 2 then ((t : ℝ) + 2) ^ 4 * q ^ (t - 2) else 0)) :=
    (summable_poly_geom hq0 hq1).mul_left C
  refine Summable.of_norm_bounded h_dom fun t => ?_
  rw [Real.norm_eq_abs]
  unfold term2_ku
  split_ifs with ht
  · rw [abs_mul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
    have h1 := factorial_ratio_le t cp.1 hc
    have h2 := abs_binom_sum_term2_le σ hσ cp.2 m x (prod_a r k u) hx hm hA_pos t ht
    have h_choose_le : ((t * (t - 1) : ℕ) / 2 : ℝ) ≤ ((t : ℝ) + 2) ^ 2 := by
      have h_nat : t * (t - 1) ≤ (t + 2) ^ 2 := by
        calc t * (t - 1) ≤ t * t := Nat.mul_le_mul_left _ (Nat.sub_le t 1)
          _ ≤ (t + 2) ^ 2 := by nlinarith
      have h_cast : ((t * (t - 1) : ℕ) : ℝ) ≤ (((t + 2) ^ 2 : ℕ) : ℝ) := Nat.cast_le.mpr h_nat
      have h_rhs : (((t + 2) ^ 2 : ℕ) : ℝ) = ((t : ℝ) + 2) ^ 2 := by push_cast; ring
      linarith
    calc (((t + cp.1).toNat.factorial : ℝ) / (t.factorial : ℝ)) *
          |∑ i ∈ Finset.Icc 2 t, (-1 : ℝ) ^ i * (Nat.choose t i : ℝ) * (m / (m + 1)) ^ (t - i) *
            (x ^ i / (m + 1) ^ ((i : ℤ) + cp.2)) * (1 / ((σ : ℝ) ^ i * (prod_a r k u) ^ i))|
      _ ≤ ((t : ℝ) + 2) ^ 2 *
            ((1 / (m + 1) ^ cp.2) * ((t * (t - 1) : ℕ) / 2 : ℝ) *
              q ^ (t - 2) * (x / ((m + 1) * (σ : ℝ) * prod_a r k u)) ^ 2) := by
          gcongr
      _ ≤ ((t : ℝ) + 2) ^ 2 *
            ((1 / (m + 1) ^ cp.2) * ((t : ℝ) + 2) ^ 2 *
              q ^ (t - 2) * (x / ((m + 1) * (σ : ℝ) * prod_a r k u)) ^ 2) := by
          have h_nonneg1 : 0 ≤ (1 / (m + 1) ^ cp.2) :=
            one_div_nonneg.mpr (zpow_nonneg (le_of_lt hm1_pos) _)
          have h_nonneg2 : 0 ≤ q ^ (t - 2) * (x / ((m + 1) * (σ : ℝ) * prod_a r k u)) ^ 2 :=
            by positivity
          have h_mid : (1 / (m + 1) ^ cp.2) * ((t * (t - 1) : ℕ) / 2 : ℝ) *
              (q ^ (t - 2) * (x / ((m + 1) * (σ : ℝ) * prod_a r k u)) ^ 2) ≤
              (1 / (m + 1) ^ cp.2) * ((t : ℝ) + 2) ^ 2 *
              (q ^ (t - 2) * (x / ((m + 1) * (σ : ℝ) * prod_a r k u)) ^ 2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_choose_le h_nonneg1) h_nonneg2
          have h_mid' : (1 / (m + 1) ^ cp.2) * ((t * (t - 1) : ℕ) / 2 : ℝ) *
              q ^ (t - 2) * (x / ((m + 1) * (σ : ℝ) * prod_a r k u)) ^ 2 ≤
              (1 / (m + 1) ^ cp.2) * ((t : ℝ) + 2) ^ 2 *
              q ^ (t - 2) * (x / ((m + 1) * (σ : ℝ) * prod_a r k u)) ^ 2 := by
            linarith [h_mid]
          exact mul_le_mul_of_nonneg_left h_mid' (by positivity)
      _ = C * (((t : ℝ) + 2) ^ 4 * q ^ (t - 2)) := by
          simp only [C]; ring
  · simp [C]

/-!
## Bloc 2C.1B : Constante uniforme $K_2$ lorsque $\prod_{i=r}^k a_{u_i} \ge 2x$ (Pages 45–46)
-/

/-- Constante uniforme $K_2(p, m) \ge 0$ pour $q_m = \frac{m + 1/2}{m + 1} < 1$
    (valable dès que $\prod_{i=r}^k a_{u_i} \ge 2x$, Pages 45–46). -/
def K2_unif (p : ℤ) (m : ℝ) : ℝ :=
  (1 / (m + 1) ^ p) *
    ∑' t : ℕ, if t ≥ 2 then ((t : ℝ) + 2) ^ 4 * ((m + 1 / 2) / (m + 1)) ^ (t - 2) else 0

lemma K2_unif_nonneg (p : ℤ) {m : ℝ} (hm : 0 < m) : 0 ≤ K2_unif p m := by
  unfold K2_unif
  have hm1 : 0 < m + 1 := by linarith
  refine mul_nonneg (one_div_nonneg.mpr (zpow_nonneg (le_of_lt hm1) p)) ?_
  exact tsum_nonneg fun t => by split_ifs <;> positivity

/-- Majoration uniforme de $\left|\sum_{t=2}^\infty term2\_ku\right|$ par
    $K_2(p, m) \cdot \left(\frac{x}{(m+1)\sigma A}\right)^2$ dès que $A \ge 2x$. -/
lemma abs_tsum_term2_ku_le_K2 (r k : ℕ) {w : ℕ → ℕ} {u : MultiIdxType r k}
    (hu : u ∈ MultiIdx r k w) (σ : ℕ) (hσ : 1 ≤ σ)
    (cp : ℤ × ℤ) (hc : cp.1 ∈ ({0, -1, -2} : Finset ℤ)) (m x : ℝ)
    (hx : 0 < x) (hm : x < m) (hA_ge : 2 * x ≤ prod_a r k u) :

    |∑' t : ℕ, term2_ku r k u σ cp m x t| ≤
      K2_unif cp.2 m * (x / ((m + 1) * (σ : ℝ) * prod_a r k u)) ^ 2 := by
  have hm_pos : 0 < m := lt_trans hx hm
  have hm1_pos : 0 < m + 1 := by linarith
  have hA_pos : 0 < prod_a r k u := lt_of_lt_of_le (by linarith) hA_ge
  have hA_gt : x < prod_a r k u := by linarith
  have hσ_ge1 : (1 : ℝ) ≤ (σ : ℝ) := Nat.one_le_cast.mpr hσ
  have hσ_pos : (0 : ℝ) < (σ : ℝ) := by linarith
  let qm : ℝ := (m + 1 / 2) / (m + 1)
  have hqm0 : 0 ≤ qm := by positivity
  have hqm1 : qm < 1 := by
    dsimp only [qm]
    rw [div_lt_one hm1_pos]
    linarith
  have h_base_le : (m + x / ((σ : ℝ) * prod_a r k u)) / (m + 1) ≤ qm := by
    apply div_le_div_of_nonneg_right _ (le_of_lt hm1_pos)
    have h_div_le : x / ((σ : ℝ) * prod_a r k u) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (mul_pos hσ_pos hA_pos) (by norm_num)]
      nlinarith
    linarith
  let C : ℝ := (1 / (m + 1) ^ cp.2) * (x / ((m + 1) * (σ : ℝ) * prod_a r k u)) ^ 2
  have h_summ_dom : Summable
      (fun t : ℕ => C * (if t ≥ 2 then ((t : ℝ) + 2) ^ 4 * qm ^ (t - 2) else 0)) :=
    (summable_poly_geom hqm0 hqm1).mul_left C
  have h_summ_t2 := summable_term2_ku r k hu σ hσ cp hc m x hx hm_pos hA_gt
  calc |∑' t : ℕ, term2_ku r k u σ cp m x t|
    _ ≤ ∑' t : ℕ, |term2_ku r k u σ cp m x t| := by
        simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm h_summ_t2.norm
    _ ≤ ∑' t : ℕ, C * (if t ≥ 2 then ((t : ℝ) + 2) ^ 4 * qm ^ (t - 2) else 0) := by
        refine h_summ_t2.abs.tsum_le_tsum (fun t => ?_) h_summ_dom
        unfold term2_ku
        split_ifs with ht
        · rw [abs_mul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
          have h1 := factorial_ratio_le t cp.1 hc
          have h2 := abs_binom_sum_term2_le σ hσ cp.2 m x (prod_a r k u) hx hm_pos hA_pos t ht
          have h_choose_le : ((t * (t - 1) : ℕ) / 2 : ℝ) ≤ ((t : ℝ) + 2) ^ 2 := by
            have h_nat : t * (t - 1) ≤ (t + 2) ^ 2 := by
              calc t * (t - 1) ≤ t * t := Nat.mul_le_mul_left _ (Nat.sub_le t 1)
                _ ≤ (t + 2) ^ 2 := by nlinarith
            have h_cast : ((t * (t - 1) : ℕ) : ℝ) ≤ (((t + 2) ^ 2 : ℕ) : ℝ) :=
              Nat.cast_le.mpr h_nat
            have h_rhs : (((t + 2) ^ 2 : ℕ) : ℝ) = ((t : ℝ) + 2) ^ 2 := by push_cast; ring
            linarith
          have h_pow_le : ((m + x / ((σ : ℝ) * prod_a r k u)) / (m + 1)) ^ (t - 2) ≤
              qm ^ (t - 2) :=
            pow_le_pow_left₀ (by positivity) h_base_le _
          have h_nonneg1 : 0 ≤ (1 / (m + 1) ^ cp.2) :=
            one_div_nonneg.mpr (zpow_nonneg (le_of_lt hm1_pos) _)
          have h_nonneg2 : 0 ≤ (x / ((m + 1) * (σ : ℝ) * prod_a r k u)) ^ 2 := by positivity
          have h_step1 : (1 / (m + 1) ^ cp.2) * ((t * (t - 1) : ℕ) / 2 : ℝ) *
              ((m + x / ((σ : ℝ) * prod_a r k u)) / (m + 1)) ^ (t - 2) *
              (x / ((m + 1) * (σ : ℝ) * prod_a r k u)) ^ 2 ≤
              (1 / (m + 1) ^ cp.2) * ((t * (t - 1) : ℕ) / 2 : ℝ) *
              qm ^ (t - 2) * (x / ((m + 1) * (σ : ℝ) * prod_a r k u)) ^ 2 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h_pow_le (by positivity)) h_nonneg2
          have h_step2 : (1 / (m + 1) ^ cp.2) * ((t * (t - 1) : ℕ) / 2 : ℝ) *
              qm ^ (t - 2) * (x / ((m + 1) * (σ : ℝ) * prod_a r k u)) ^ 2 ≤
              (1 / (m + 1) ^ cp.2) * ((t : ℝ) + 2) ^ 2 *
              qm ^ (t - 2) * (x / ((m + 1) * (σ : ℝ) * prod_a r k u)) ^ 2 := by
            have h_inner : (1 / (m + 1) ^ cp.2) * ((t * (t - 1) : ℕ) / 2 : ℝ) ≤
                (1 / (m + 1) ^ cp.2) * ((t : ℝ) + 2) ^ 2 :=
              mul_le_mul_of_nonneg_left h_choose_le h_nonneg1
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right h_inner (by positivity)) h_nonneg2
          calc (((t + cp.1).toNat.factorial : ℝ) / (t.factorial : ℝ)) *
                |∑ i ∈ Finset.Icc 2 t, (-1 : ℝ) ^ i * (Nat.choose t i : ℝ) *
                  (m / (m + 1)) ^ (t - i) *
                  (x ^ i / (m + 1) ^ ((i : ℤ) + cp.2)) *
                  (1 / ((σ : ℝ) ^ i * (prod_a r k u) ^ i))|
            _ ≤ ((t : ℝ) + 2) ^ 2 *
                  ((1 / (m + 1) ^ cp.2) * ((t * (t - 1) : ℕ) / 2 : ℝ) *
                    ((m + x / ((σ : ℝ) * prod_a r k u)) / (m + 1)) ^ (t - 2) *
                    (x / ((m + 1) * (σ : ℝ) * prod_a r k u)) ^ 2) := by
                gcongr
            _ ≤ ((t : ℝ) + 2) ^ 2 *
                  ((1 / (m + 1) ^ cp.2) * ((t : ℝ) + 2) ^ 2 *
                    qm ^ (t - 2) *
                    (x / ((m + 1) * (σ : ℝ) * prod_a r k u)) ^ 2) :=
                mul_le_mul_of_nonneg_left (le_trans h_step1 h_step2) (by positivity)
            _ = C * (((t : ℝ) + 2) ^ 4 * qm ^ (t - 2)) := by
                simp only [C]; ring
        · simp [C]
    _ = K2_unif cp.2 m * (x / ((m + 1) * (σ : ℝ) * prod_a r k u)) ^ 2 := by
        rw [tsum_mul_left]
        unfold K2_unif
        simp only [C, qm]
        ring

end Annexe_II_1_Partie_1_Convergence
/-!
## Bloc 2C.2A : Factorisation sur `MultiIdx` et borne $C_a^{k - r + 1}$ (Pages 45–46)
-/

section Majoration_MultiIdx

/-- Inverse d'un produit fini : $(\prod_{i \in s} f(i))^{-1} = \prod_{i \in s} (f(i))^{-1}$. -/
lemma finset_inv_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∏ i ∈ s, f i)⁻¹ = ∏ i ∈ s, (f i)⁻¹ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx, mul_inv, ih]

/-- Réécriture de $(\prod_{i=r}^k a_{u_i})^{-2}$ comme produit $\prod_{i=r}^k a_{u_i}^{-2}$. -/
lemma inv_prod_a_sq_eq_prod (r k : ℕ) (u : MultiIdxType r k) :
    1 / (prod_a r k u) ^ 2 =
      ∏ i ∈ (Finset.Icc r k).attach, (1 / (a (u i.val i.property)) ^ 2) := by
  unfold prod_a
  rw [← Finset.prod_pow]
  simp only [one_div]
  exact finset_inv_prod _ _

/-- Factorisation d'une somme sur un `Finset.pi` de `Finset ℕ` (Fubini fini). -/
lemma sum_pi_prod (s : Finset ℕ) (t : ℕ → Finset ℕ) (g : ℕ → ℕ → ℝ) :
    ∑ u ∈ s.pi t, ∏ i ∈ s.attach, g i.val (u i.val i.property) =
      ∏ i ∈ s, ∑ v ∈ t i, g i v := by
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert x s hx ih =>
    rw [Finset.pi_insert hx]
    rw [Finset.sum_biUnion]
    · simp_rw [Finset.sum_image (fun u₁ _ u₂ _ h => Finset.Pi.cons_injective hx h)]
      rw [Finset.prod_insert hx]
      have h_step : ∀ v ∈ t x,
          ∑ u ∈ s.pi t, ∏ i ∈ (insert x s).attach,
            g i.val ((Finset.Pi.cons s x v u) i.val i.property) =
          g x v * ∑ u ∈ s.pi t, ∏ i ∈ s.attach, g i.val (u i.val i.property) := by
        intro v _
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.attach_insert, Finset.prod_insert (by simp [hx])]
        simp only [Finset.Pi.cons_same]
        congr 1
        rw [Finset.prod_image (fun a _ b _ hab => Subtype.ext (Subtype.mk.inj hab))]
        refine Finset.prod_congr rfl fun i _ => ?_
        have h_ne : i.val ≠ x := ne_of_mem_of_not_mem i.property hx
        simp [Finset.Pi.cons, Multiset.Pi.cons, h_ne]
      calc ∑ v ∈ t x, ∑ u ∈ s.pi t,
            ∏ i ∈ (insert x s).attach, g i.val ((Finset.Pi.cons s x v u) i.val i.property)
        _ = ∑ v ∈ t x,
              (g x v * ∑ u ∈ s.pi t, ∏ i ∈ s.attach, g i.val (u i.val i.property)) :=
            Finset.sum_congr rfl h_step
        _ = (∑ v ∈ t x, g x v) * ∑ u ∈ s.pi t, ∏ i ∈ s.attach, g i.val (u i.val i.property) := by
            rw [Finset.sum_mul]
        _ = (∑ v ∈ t x, g x v) * ∏ i ∈ s, ∑ v ∈ t i, g i v := by
            rw [ih]
    · intro v₁ _ v₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro u hu₁ hu₂
      rw [Finset.mem_image] at hu₁ hu₂
      obtain ⟨u₁, _, rfl⟩ := hu₁
      obtain ⟨u₂, _, h_eq⟩ := hu₂
      have h_at_x := congr_fun (congr_fun h_eq x) (Finset.mem_insert_self x s)
      simp only [Finset.Pi.cons_same] at h_at_x
      exact hne h_at_x.symm

/-- Monotonie du produit fini sur $\mathbb{R}_{\ge 0}$. -/
lemma finset_prod_le_prod_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx]
    have hx0 : 0 ≤ f x := hf x (Finset.mem_insert_self x s)
    have hfg_x : f x ≤ g x := hfg x (Finset.mem_insert_self x s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hfg_s : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
         (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hfg_x hfg_s hs0 (le_trans hx0 hfg_x)

/-- Factorisation exacte de $\sum_{u \in \text{MultiIdx}(r, k, w)} (\prod_{i=r}^k a_{u_i})^{-2}$. -/
lemma sum_MultiIdx_inv_prod_a_sq (r k : ℕ) (w : ℕ → ℕ) :
    ∑ u ∈ MultiIdx r k w, 1 / (prod_a r k u) ^ 2 =
      ∏ i ∈ Finset.Icc r k, ∑ v ∈ Finset.Icc 1 (w i), 1 / (a v) ^ 2 := by
  unfold MultiIdx
  simp_rw [inv_prod_a_sq_eq_prod]
  exact sum_pi_prod (Finset.Icc r k) (fun i => Finset.Icc 1 (w i)) (fun _ v => 1 / (a v) ^ 2)

/-- Borne géométrique pour tout $k \ge r$ :
    $\sum_{u \in \text{MultiIdx}(r, k, w)} (\prod_{i=r}^k a_{u_i})^{-2} \le C_a^{k - r + 1}$. -/
lemma sum_MultiIdx_inv_prod_a_sq_le (r k : ℕ) (_hk : r ≤ k) (w : ℕ → ℕ) :
    ∑ u ∈ MultiIdx r k w, 1 / (prod_a r k u) ^ 2 ≤ C_a ^ (k - r + 1) := by
  rw [sum_MultiIdx_inv_prod_a_sq]
  have h_card : (Finset.Icc r k).card = k - r + 1 := by
    rw [Nat.card_Icc]; omega
  have h_prod_le : ∏ i ∈ Finset.Icc r k, ∑ v ∈ Finset.Icc 1 (w i), 1 / (a v) ^ 2 ≤
      ∏ _i ∈ Finset.Icc r k, C_a := by
    refine finset_prod_le_prod_nonneg _ _ _
      (fun i _ => Finset.sum_nonneg fun v _ => by positivity)
      (fun i _ => sum_Icc_inv_a_sq_le_C_a 1 (w i) le_rfl)
  rw [Finset.prod_const, h_card] at h_prod_le
  exact h_prod_le

end Majoration_MultiIdx

/-!
## Bloc 2C.2B : Seuils $J_{2x}$, $v_{2x}$ et majoration de queue des multi-indices (Pages 45–46)
-/

section Seuils_Et_Queue_MultiIdx

/-- Tout produit fini de termes $\ge c$ (avec $c \ge 0$) sur un ensemble fini $s$ est $\ge c^{|s|}$. -/
lemma finset_prod_ge_pow {ι : Type*} (s : Finset ι) (f : ι → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hf : ∀ i ∈ s, c ≤ f i) :
    c ^ s.card ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.card_insert_of_notMem hx, Finset.prod_insert hx, pow_succ']
    have hx1 : c ≤ f x := hf x (Finset.mem_insert_self x s)
    have hs1 : c ^ s.card ≤ ∏ i ∈ s, f i := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul hx1 hs1 (pow_nonneg hc _) (le_trans hc hx1)

/-- Si $k \ge r + J$ et $(a_1)^J \ge 2x$, alors $\prod_{i=r}^k a_{u_i} \ge 2x$ pour tout
    $u \in \text{MultiIdx}(r, k, w)$. -/
lemma prod_a_ge_of_k_ge (r k J : ℕ) {w : ℕ → ℕ} {u : MultiIdxType r k}
    (hu : u ∈ MultiIdx r k w) (hk : r + J ≤ k) {x : ℝ} (hJx : 2 * x ≤ (a 1) ^ J) :
    2 * x ≤ prod_a r k u := by
  have ha1_gt1 : 1 ≤ a 1 := by linarith [a_one_ge]
  have ha1_pos : 0 < a 1 := by linarith
  have h_prod_ge : (a 1) ^ ((Finset.Icc r k).attach.card) ≤ prod_a r k u := by
    unfold prod_a
    refine finset_prod_ge_pow _ _ (a 1) (le_of_lt ha1_pos) fun i _ => ?_
    have hu_mem := (Finset.mem_pi.mp hu) i.val i.property
    have hu1 : 1 ≤ u i.val i.property := (Finset.mem_Icc.mp hu_mem).1
    exact a_one_le_of_ge_one _ hu1
  have h_card : (Finset.Icc r k).attach.card = k - r + 1 := by
    rw [Finset.card_attach, Nat.card_Icc]; omega
  have hJ_le : J ≤ (Finset.Icc r k).attach.card := by omega
  have h_pow_le : (a 1) ^ J ≤ (a 1) ^ ((Finset.Icc r k).attach.card) :=
    pow_le_pow_right₀ ha1_gt1 hJ_le
  linarith

/-- Si $u \in \text{MultiIdx}(r, k, w)$ possède au moins une coordonnée $u_j \ge v_0 \ge 1$
    avec $a_{v_0} \ge 2x$, alors $\prod_{i=r}^k a_{u_i} \ge 2x$. -/
lemma prod_a_ge_of_coord_ge (r k v₀ : ℕ) (_hv₀ : 1 ≤ v₀) {w : ℕ → ℕ} {u : MultiIdxType r k}
    (hu : u ∈ MultiIdx r k w) (j : ℕ) (hj : j ∈ Finset.Icc r k) (huj : v₀ ≤ u j hj)
    {x : ℝ} (hvx : 2 * x ≤ a v₀) :
    2 * x ≤ prod_a r k u := by
  have ha_ge1 : ∀ i ∈ (Finset.Icc r k).attach, 1 ≤ a (u i.val i.property) := by
    intro i _
    have ha1_gt1 : (1 : ℝ) ≤ a 1 := by linarith [a_one_ge]
    have hu_mem := (Finset.mem_pi.mp hu) i.val i.property
    have hu1 : 1 ≤ u i.val i.property := (Finset.mem_Icc.mp hu_mem).1
    exact le_trans ha1_gt1 (a_one_le_of_ge_one _ hu1)
  have hj_att : (⟨j, hj⟩ : {i // i ∈ Finset.Icc r k}) ∈ (Finset.Icc r k).attach :=
    Finset.mem_attach _ _
  have h_rest_ge1 : 1 ≤ ∏ i ∈ (Finset.Icc r k).attach.erase ⟨j, hj⟩, a (u i.val i.property) :=
    finset_prod_ge_one _ _ fun i hi => ha_ge1 i (Finset.mem_of_mem_erase hi)
  have h_split : prod_a r k u =
      a (u j hj) * ∏ i ∈ (Finset.Icc r k).attach.erase ⟨j, hj⟩, a (u i.val i.property) := by
    unfold prod_a
    exact (Finset.mul_prod_erase (Finset.Icc r k).attach _ hj_att).symm
  have hav_le : a v₀ ≤ a (u j hj) := by
    rcases eq_or_lt_of_le huj with rfl | hlt
    · exact le_rfl
    · exact le_of_lt (a_strictMono hlt)
  have h_ge_av : a v₀ ≤ prod_a r k u := by
    rw [h_split]
    nlinarith [a_pos v₀]
  linarith

/-- Reste de la série $\sum_{v=V}^{\infty} \frac{1}{a_v^2}$ et sa convergence vers $0$ quand $V \to \infty$. -/
def tail_inv_a_sq (V : ℕ) : ℝ :=
  ∑' v : ℕ, if v ≥ V then 1 / (a v) ^ 2 else 0

lemma tail_inv_a_sq_nonneg (V : ℕ) : 0 ≤ tail_inv_a_sq V :=
  tsum_nonneg fun v => by split_ifs <;> positivity

lemma sum_Icc_inv_a_sq_le_tail (V w : ℕ) (_hV : 1 ≤ V) :
    ∑ v ∈ Finset.Icc V w, 1 / (a v) ^ 2 ≤ tail_inv_a_sq V := by
  unfold tail_inv_a_sq
  have h_summ : Summable (fun v : ℕ => if v ≥ V then 1 / (a v) ^ 2 else 0) := by
    refine Summable.of_nonneg_of_le (fun v => by split_ifs <;> positivity) (fun v => ?_)
      summable_inv_a_sq
    split_ifs with hvV hv1
    · exact le_rfl
    · omega
    · positivity
    · exact le_rfl
  have h_eq : ∑ v ∈ Finset.Icc V w, 1 / (a v) ^ 2 =
      ∑ v ∈ Finset.Icc V w, (if v ≥ V then 1 / (a v) ^ 2 else 0) := by
    refine Finset.sum_congr rfl fun v hv => ?_
    have hvV : v ≥ V := (Finset.mem_Icc.mp hv).1
    simp [hvV]
  rw [h_eq]
  exact h_summ.sum_le_tsum (Finset.Icc V w) (fun v _ => by split_ifs <;> positivity)

lemma tendsto_tail_inv_a_sq : Tendsto tail_inv_a_sq atTop (𝓝 0) := by
  have h_tend := summable_inv_a_sq.hasSum.tendsto_sum_nat
  have h_lim : Tendsto (fun V : ℕ =>
      C_a - ∑ v ∈ Finset.range V, (if v ≥ 1 then 1 / (a v) ^ 2 else 0)) atTop (𝓝 0) := by
    simpa [C_a, sub_self] using (tendsto_const_nhds (x := C_a)).sub h_tend
  refine h_lim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with V hV
  obtain ⟨V', rfl⟩ := Nat.exists_eq_add_of_le hV
  have hV1 : 1 + V' = V' + 1 := by omega
  rw [hV1]
  unfold tail_inv_a_sq C_a
  rw [← Summable.sum_add_tsum_nat_add (V' + 1) summable_inv_a_sq]
  have h_tail_shift : (∑' v : ℕ, if v ≥ V' + 1 then 1 / (a v) ^ 2 else 0) =
      ∑' i : ℕ, if i + (V' + 1) ≥ 1 then 1 / (a (i + (V' + 1))) ^ 2 else 0 := by
    rw [← Summable.sum_add_tsum_nat_add (V' + 1)]
    · have h_zero : ∑ i ∈ Finset.range (V' + 1),
          (if i ≥ V' + 1 then 1 / (a i) ^ 2 else 0) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have : i < V' + 1 := Finset.mem_range.mp hi
        simp [show ¬(i ≥ V' + 1) by omega]
      rw [h_zero, zero_add]
      refine tsum_congr fun i => ?_
      have hi1 : i + (V' + 1) ≥ V' + 1 := by omega
      have hi2 : i + (V' + 1) ≥ 1 := by omega
      simp [hi1, hi2]
    · refine Summable.of_nonneg_of_le (fun v => by split_ifs <;> positivity) (fun v => ?_)
        summable_inv_a_sq
      split_ifs with hv1 hv2
      · exact le_rfl
      · omega
      · positivity
      · exact le_rfl
  linarith

end Seuils_Et_Queue_MultiIdx
/-!
## Bloc 2C.3A : Troncature en $k$ et majoration géométrique des queues (Annexe II.1, pp. 45–46)
-/

section Annexe_II_1_Partie_1_Theoreme

/-- Valeur de la série individuelle $S_2(r, k, u)$ pour un multi-indice $(k, u)$. -/
def S2_ku (r k : ℕ) (u : MultiIdxType r k) (σ : ℕ) (cp : ℤ × ℤ) (m x : ℝ) : ℝ :=
  ∑' t : ℕ, term2_ku r k u σ cp m x t

/-- Permutation somme finie / série infinie restreinte aux domaines `Finset.Icc k₀ n` et `MultiIdx`. -/
lemma sum_sum_tsum_comm_on (r k₀ n : ℕ) (w : ℕ → ℕ)
    (f : (k : ℕ) → MultiIdxType r k → ℕ → ℝ)
    (hf : ∀ k ∈ Finset.Icc k₀ n, ∀ u ∈ MultiIdx r k w, Summable (f k u)) :
    (∑ k ∈ Finset.Icc k₀ n, ∑ u ∈ MultiIdx r k w, ∑' t : ℕ, f k u t) =
      ∑' t : ℕ, ∑ k ∈ Finset.Icc k₀ n, ∑ u ∈ MultiIdx r k w, f k u t := by
  have h_inner : ∀ k ∈ Finset.Icc k₀ n,
      (∑ u ∈ MultiIdx r k w, ∑' t : ℕ, f k u t) =
      ∑' t : ℕ, ∑ u ∈ MultiIdx r k w, f k u t :=
    fun k hk => (Summable.tsum_finsetSum (fun u hu => hf k hk u hu)).symm
  rw [Finset.sum_congr rfl h_inner]
  exact (Summable.tsum_finsetSum
    (fun k hk => summable_sum fun u hu => hf k hk u hu)).symm

/-- Raccordement sur une tranche $k \in [k_0, n]$ où tous les multi-indices vérifient $A > x$. -/
lemma g_wr_wn_n_2_slice_eq_sum_S2 (r k₀ n : ℕ) (w : ℕ → ℕ) (σ : ℕ) (hσ : 1 ≤ σ)
    (cp : ℤ × ℤ) (hc : cp.1 ∈ ({0, -1, -2} : Finset ℤ)) (m x : ℝ)
    (hx : 0 < x) (hm : x < m)
    (hA_gt : ∀ k ∈ Finset.Icc k₀ n, ∀ u ∈ MultiIdx r k w, x < prod_a r k u) :
    g_wr_wn_n_2 r k₀ n w σ cp.1 cp.2 m x =
      ∑ k ∈ Finset.Icc k₀ n, ∑ u ∈ MultiIdx r k w,
        sign_multi r k u * S2_ku r k u σ cp m x := by
  have hm_pos : 0 < m := lt_trans hx hm
  rw [← tsum_term2_eq_g2, ← sum_sum_tsum_comm_on]
  · simp_rw [tsum_mul_left]
    rfl
  · intro k hk u hu
    exact (summable_term2_ku r k hu σ hσ cp hc m x hx hm_pos (hA_gt k hk u hu)).mul_left _

/-- La valeur absolue de `sign_multi r k u` vaut $1$. -/
lemma abs_sign_multi (r k : ℕ) (u : MultiIdxType r k) :

    |sign_multi r k u| = 1 := by
  unfold sign_multi
  rw [abs_pow, abs_neg, abs_one, one_pow]

/-- Constante $M_2(\sigma, p, m, x) = K_2(p, m) \cdot (x / ((m+1)\sigma))^2 \ge 0$. -/
def M2_const (σ : ℕ) (p : ℤ) (m x : ℝ) : ℝ :=
  K2_unif p m * (x / ((m + 1) * (σ : ℝ))) ^ 2

lemma M2_const_nonneg (σ : ℕ) (p : ℤ) {m : ℝ} (hm : 0 < m) (x : ℝ) :
    0 ≤ M2_const σ p m x :=
  mul_nonneg (K2_unif_nonneg p hm) (sq_nonneg _)

/-- Majoration d'une tranche $k \in [k_1, k_2]$ avec $k_1 \ge r + J_{2x}$ :
    $\left|g_{w_r,\dots,w_{k_2}, k_2, 2} - g_{w_r,\dots,w_{k_1-1}, k_1-1, 2}\right|
    \le \frac{M_2}{1 - C_a} C_a^{k_1 - r + 1}$. -/
lemma abs_g2_tail_k_le (r k₁ k₂ J : ℕ) (hk₁ : r + J ≤ k₁)
    (w : ℕ → ℕ) (σ : ℕ) (hσ : 1 ≤ σ)
    (cp : ℤ × ℤ) (hc : cp.1 ∈ ({0, -1, -2} : Finset ℤ)) (m x : ℝ)
    (hx : 0 < x) (hm : x < m) (hJx : 2 * x ≤ (a 1) ^ J) :

    |g_wr_wn_n_2 r k₁ k₂ w σ cp.1 cp.2 m x| ≤
      (M2_const σ cp.2 m x / (1 - C_a)) * C_a ^ (k₁ - r + 1) := by
  have hm_pos : 0 < m := lt_trans hx hm
  have hm1_pos : 0 < m + 1 := by linarith
  have hσ_pos : (0 : ℝ) < (σ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM2_nonneg : 0 ≤ M2_const σ cp.2 m x := M2_const_nonneg σ cp.2 hm_pos x
  have hCa_pos : 0 < C_a := C_a_pos
  have hCa_lt1 : C_a < 1 := C_a_lt_one
  have h1Ca_pos : 0 < 1 - C_a := by linarith
  have hA_ge : ∀ k ∈ Finset.Icc k₁ k₂, ∀ u ∈ MultiIdx r k w, 2 * x ≤ prod_a r k u := by
    intro k hk u hu
    have hk_ge : r + J ≤ k := le_trans hk₁ (Finset.mem_Icc.mp hk).1
    exact prod_a_ge_of_k_ge r k J hu hk_ge hJx
  have hA_gt : ∀ k ∈ Finset.Icc k₁ k₂, ∀ u ∈ MultiIdx r k w, x < prod_a r k u := by
    intro k hk u hu
    linarith [hA_ge k hk u hu]
  rw [g_wr_wn_n_2_slice_eq_sum_S2 r k₁ k₂ w σ hσ cp hc m x hx hm hA_gt]
  have h_inner_bound : ∀ k ∈ Finset.Icc k₁ k₂,

      |∑ u ∈ MultiIdx r k w, sign_multi r k u * S2_ku r k u σ cp m x| ≤
        M2_const σ cp.2 m x * C_a ^ (k - r + 1) := by
    intro k hk
    have hk_ge_r : r ≤ k := by have := (Finset.mem_Icc.mp hk).1; omega
    calc |∑ u ∈ MultiIdx r k w, sign_multi r k u * S2_ku r k u σ cp m x|
      _ ≤ ∑ u ∈ MultiIdx r k w, |sign_multi r k u * S2_ku r k u σ cp m x| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ u ∈ MultiIdx r k w,
            M2_const σ cp.2 m x * (1 / (prod_a r k u) ^ 2) := by
          refine Finset.sum_le_sum fun u hu => ?_
          rw [abs_mul, abs_sign_multi, one_mul]
          have h_s2 := abs_tsum_term2_ku_le_K2 r k hu σ hσ cp hc m x hx hm (hA_ge k hk u hu)
          have h_sq_eq : (x / ((m + 1) * (σ : ℝ) * prod_a r k u)) ^ 2 =
              (x / ((m + 1) * (σ : ℝ))) ^ 2 * (1 / (prod_a r k u) ^ 2) := by
            have hA_ne : prod_a r k u ≠ 0 := ne_of_gt (prod_a_pos r k u)
            field_simp [ne_of_gt hm1_pos, ne_of_gt hσ_pos, hA_ne]
          calc |S2_ku r k u σ cp m x|
            _ ≤ K2_unif cp.2 m * (x / ((m + 1) * (σ : ℝ) * prod_a r k u)) ^ 2 := h_s2
            _ = M2_const σ cp.2 m x * (1 / (prod_a r k u) ^ 2) := by
                unfold M2_const; rw [h_sq_eq]; ring
      _ = M2_const σ cp.2 m x * ∑ u ∈ MultiIdx r k w, 1 / (prod_a r k u) ^ 2 := by
          rw [← Finset.mul_sum]
      _ ≤ M2_const σ cp.2 m x * C_a ^ (k - r + 1) :=
          mul_le_mul_of_nonneg_left (sum_MultiIdx_inv_prod_a_sq_le r k hk_ge_r w) hM2_nonneg
  have h_geom_sum : ∑ k ∈ Finset.Icc k₁ k₂, C_a ^ (k - r + 1) ≤
      C_a ^ (k₁ - r + 1) / (1 - C_a) := by
    by_cases hk12 : k₁ ≤ k₂
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk12
      have h_bij : ∑ k ∈ Finset.Icc k₁ (k₁ + d), C_a ^ (k - r + 1) =
          C_a ^ (k₁ - r + 1) * ∑ j ∈ Finset.range (d + 1), C_a ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_nbij (fun k => k - k₁) ?_ ?_ ?_ ?_
        · intro k hk
          have := Finset.mem_Icc.mp hk
          exact Finset.mem_range.mpr (by omega)
        · intro a₁ ha₁ a₂ ha₂ h_eq
          dsimp only at h_eq
          have := (Finset.mem_Icc.mp ha₁).1
          have := (Finset.mem_Icc.mp ha₂).1
          omega
        · intro j hj
          have hj' := Finset.mem_range.mp hj
          refine ⟨k₁ + j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
          simp
        · intro k hk
          have hk_ge1 : k₁ ≤ k := (Finset.mem_Icc.mp hk).1
          have hk_ge_r : r ≤ k₁ := by omega
          have h_exp : k - r + 1 = (k₁ - r + 1) + (k - k₁) := by omega
          rw [h_exp, pow_add]
      rw [h_bij]
      have h_geo_le : ∑ j ∈ Finset.range (d + 1), C_a ^ j ≤ 1 / (1 - C_a) := by
        rw [geom_sum_eq (ne_of_lt hCa_lt1)]
        have h_num_le : 1 - C_a ^ (d + 1) ≤ 1 := by
          have : 0 ≤ C_a ^ (d + 1) := pow_nonneg (le_of_lt hCa_pos) _
          linarith
        have h_eq_div : (C_a ^ (d + 1) - 1) / (C_a - 1) = (1 - C_a ^ (d + 1)) / (1 - C_a) := by
          have : C_a - 1 ≠ 0 := by linarith
          have : 1 - C_a ≠ 0 := by linarith
          field_simp
          ring
        rw [h_eq_div]
        exact div_le_div_of_nonneg_right h_num_le (le_of_lt h1Ca_pos)
      calc C_a ^ (k₁ - r + 1) * ∑ j ∈ Finset.range (d + 1), C_a ^ j
        _ ≤ C_a ^ (k₁ - r + 1) * (1 / (1 - C_a)) :=
            mul_le_mul_of_nonneg_left h_geo_le (pow_nonneg (le_of_lt hCa_pos) _)
        _ = C_a ^ (k₁ - r + 1) / (1 - C_a) := by ring
    · have h_empty : Finset.Icc k₁ k₂ = ∅ := Finset.Icc_eq_empty hk12
      rw [h_empty, Finset.sum_empty]
      exact div_nonneg (pow_nonneg (le_of_lt hCa_pos) _) (le_of_lt h1Ca_pos)
  calc |∑ k ∈ Finset.Icc k₁ k₂, ∑ u ∈ MultiIdx r k w, sign_multi r k u * S2_ku r k u σ cp m x|
    _ ≤ ∑ k ∈ Finset.Icc k₁ k₂,

          |∑ u ∈ MultiIdx r k w, sign_multi r k u * S2_ku r k u σ cp m x| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.Icc k₁ k₂, M2_const σ cp.2 m x * C_a ^ (k - r + 1) :=
        Finset.sum_le_sum h_inner_bound
    _ = M2_const σ cp.2 m x * ∑ k ∈ Finset.Icc k₁ k₂, C_a ^ (k - r + 1) := by
        rw [← Finset.mul_sum]
    _ ≤ M2_const σ cp.2 m x * (C_a ^ (k₁ - r + 1) / (1 - C_a)) :=
        mul_le_mul_of_nonneg_left h_geom_sum hM2_nonneg
    _ = (M2_const σ cp.2 m x / (1 - C_a)) * C_a ^ (k₁ - r + 1) := by ring

end Annexe_II_1_Partie_1_Theoreme
/-!
## Bloc 2C.3B.1 : Décomposition cœur / couronne extérieure de `MultiIdx` (Pages 45–46)
-/

section Annexe_II_1_Partie_1_Couronne

/-- Couronne extérieure : multi-indices de `MultiIdx r k w` ayant au moins une coordonnée $\ge W$. -/
def MultiIdxOuter (r k W : ℕ) (w : ℕ → ℕ) : Finset (MultiIdxType r k) :=
  (MultiIdx r k w).filter (fun u => ∃ (j : ℕ) (hj : j ∈ Finset.Icc r k), W ≤ u j hj)

/-- Cœur intérieur : multi-indices dont toutes les coordonnées sont dans $[1, W - 1]$. -/
def MultiIdxInner (r k W : ℕ) : Finset (MultiIdxType r k) :=
  MultiIdx r k (fun _ => W - 1)

/-- Lorsque $W \ge 1$ et $\forall h \in [r, k], W \le w_h$, `MultiIdxInner r k W` est le
    complémentaire exact de `MultiIdxOuter r k W w` dans `MultiIdx r k w`. -/
lemma filter_not_outer_eq_inner (r k W : ℕ) (hW : 1 ≤ W) (w : ℕ → ℕ)
    (hw : ∀ h ∈ Finset.Icc r k, W ≤ w h) :
    (MultiIdx r k w).filter (fun u => ¬∃ (j : ℕ) (hj : j ∈ Finset.Icc r k), W ≤ u j hj) =
      MultiIdxInner r k W := by
  ext u
  simp only [Finset.mem_filter, MultiIdxInner, MultiIdx, Finset.mem_pi, Finset.mem_Icc]
  push Not
  constructor
  · rintro ⟨hu_all, hu_lt⟩ j hj
    exact ⟨(hu_all j hj).1, by have := hu_lt j hj; omega⟩
  · intro hu_in
    refine ⟨fun j hj => ⟨(hu_in j hj).1, ?_⟩, fun j hj => ?_⟩
    · have := (hu_in j hj).2; have := hw j (Finset.mem_Icc.mpr hj); omega
    · have := (hu_in j hj).2; omega

/-- Sous-additivité d'une somme sur une réunion finie de `Finset` pour une fonction $\ge 0$. -/
lemma finset_sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hx]
    have h_union : ∑ b ∈ t x ∪ s.biUnion t, f b ≤
        ∑ b ∈ t x, f b + ∑ b ∈ s.biUnion t, f b := by
      have h_id := Finset.sum_union_inter (s₁ := t x) (s₂ := s.biUnion t) (f := f)
      have h_inter_nonneg : 0 ≤ ∑ b ∈ t x ∩ s.biUnion t, f b :=
        Finset.sum_nonneg fun b _ => hf b
      linarith
    linarith

/-- Majoration de $\sum_{u \in \text{MultiIdxOuter}(r, k, W, w)} (\prod_{i=r}^k a_{u_i})^{-2}$
    par $(k - r + 1) \cdot C_a^{k - r} \cdot \text{tail\_inv\_a\_sq}(W)$. -/
lemma sum_MultiIdxOuter_inv_prod_a_sq_le (r k W : ℕ) (hW : 1 ≤ W) (hk : r ≤ k)
    (w : ℕ → ℕ) (_hw : ∀ h ∈ Finset.Icc r k, W ≤ w h) :
    ∑ u ∈ MultiIdxOuter r k W w, 1 / (prod_a r k u) ^ 2 ≤
      ((k - r + 1 : ℕ) : ℝ) * C_a ^ (k - r) * tail_inv_a_sq W := by
  let sliceJ : ℕ → Finset (MultiIdxType r k) := fun j =>
    (Finset.Icc r k).pi (fun i => if i = j then Finset.Icc W (w i) else Finset.Icc 1 (w i))
  have h_sub_union : MultiIdxOuter r k W w ⊆ (Finset.Icc r k).biUnion sliceJ := by
    intro u hu
    simp only [MultiIdxOuter, Finset.mem_filter, MultiIdx, Finset.mem_pi] at hu
    obtain ⟨hu_all, j, hj, huj⟩ := hu
    rw [Finset.mem_biUnion]
    refine ⟨j, hj, ?_⟩
    simp only [sliceJ, Finset.mem_pi]
    intro i hi
    split_ifs with hij
    · subst hij
      exact Finset.mem_Icc.mpr ⟨huj, (Finset.mem_Icc.mp (hu_all i hi)).2⟩
    · exact hu_all i hi
  have h_slice_bound : ∀ j ∈ Finset.Icc r k,
      ∑ u ∈ sliceJ j, 1 / (prod_a r k u) ^ 2 ≤ C_a ^ (k - r) * tail_inv_a_sq W := by
    intro j hj
    dsimp only [sliceJ]
    simp_rw [inv_prod_a_sq_eq_prod]
    rw [sum_pi_prod (Finset.Icc r k)
      (fun i => if i = j then Finset.Icc W (w i) else Finset.Icc 1 (w i))
      (fun _ v => 1 / (a v) ^ 2)]
    rw [← Finset.mul_prod_erase (Finset.Icc r k) _ hj]
    simp only [↓reduceIte]
    have h_j_le : ∑ v ∈ Finset.Icc W (w j), 1 / (a v) ^ 2 ≤ tail_inv_a_sq W :=
      sum_Icc_inv_a_sq_le_tail W (w j) hW
    have h_rest_le : ∏ i ∈ (Finset.Icc r k).erase j,
        ∑ v ∈ (if i = j then Finset.Icc W (w i) else Finset.Icc 1 (w i)), 1 / (a v) ^ 2 ≤
        ∏ _i ∈ (Finset.Icc r k).erase j, C_a := by
      refine finset_prod_le_prod_nonneg _ _ _
        (fun i _ => Finset.sum_nonneg fun v _ => by positivity)
        (fun i hi => ?_)
      have hij : i ≠ j := (Finset.mem_erase.mp hi).1
      simp only [hij, ↓reduceIte]
      exact sum_Icc_inv_a_sq_le_C_a 1 (w i) le_rfl
    have h_erase_card : ((Finset.Icc r k).erase j).card = k - r := by
      rw [Finset.card_erase_of_mem hj, Nat.card_Icc]
      omega
    rw [Finset.prod_const, h_erase_card] at h_rest_le
    have h_j_nonneg : 0 ≤ ∑ v ∈ Finset.Icc W (w j), 1 / (a v) ^ 2 :=
      Finset.sum_nonneg fun v _ => by positivity
    have h_rest_nonneg : 0 ≤ ∏ i ∈ (Finset.Icc r k).erase j,
        ∑ v ∈ (if i = j then Finset.Icc W (w i) else Finset.Icc 1 (w i)), 1 / (a v) ^ 2 :=
      Finset.prod_nonneg fun i _ => Finset.sum_nonneg fun v _ => by positivity
    calc (∑ v ∈ Finset.Icc W (w j), 1 / (a v) ^ 2) *
          ∏ i ∈ (Finset.Icc r k).erase j,
            ∑ v ∈ (if i = j then Finset.Icc W (w i) else Finset.Icc 1 (w i)), 1 / (a v) ^ 2
      _ ≤ tail_inv_a_sq W * C_a ^ (k - r) :=
          mul_le_mul h_j_le h_rest_le h_rest_nonneg (tail_inv_a_sq_nonneg W)
      _ = C_a ^ (k - r) * tail_inv_a_sq W := by ring
  have h_card_Icc : (Finset.Icc r k).card = k - r + 1 := by
    rw [Nat.card_Icc]; omega
  calc ∑ u ∈ MultiIdxOuter r k W w, 1 / (prod_a r k u) ^ 2
    _ ≤ ∑ u ∈ (Finset.Icc r k).biUnion sliceJ, 1 / (prod_a r k u) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg h_sub_union fun u _ _ => by positivity
    _ ≤ ∑ j ∈ Finset.Icc r k, ∑ u ∈ sliceJ j, 1 / (prod_a r k u) ^ 2 :=
        finset_sum_biUnion_le_of_nonneg _ _ _ fun _ => by positivity
    _ ≤ ∑ _j ∈ Finset.Icc r k, C_a ^ (k - r) * tail_inv_a_sq W :=
        Finset.sum_le_sum h_slice_bound
    _ = ((k - r + 1 : ℕ) : ℝ) * C_a ^ (k - r) * tail_inv_a_sq W := by
        rw [Finset.sum_const, h_card_Icc, nsmul_eq_mul]
        ring

end Annexe_II_1_Partie_1_Couronne
/-!
## Bloc 2C.3B.2a.1 : Majoration de la couronne extérieure pour $r \le k < N$ (Pages 45–46)
-/

section Annexe_II_1_Partie_1_Final_A1

/-- Majoration de la couronne extérieure pour $r \le k < N$ et $W \ge \max(v_0, 1)$ :
    $\left|\sum_{u \in \text{MultiIdxOuter}(r, k, W, w)} \text{sign}(u) S_2(r, k, u)\right|
    \le M_2 \cdot N \cdot \text{tail\_inv\_a\_sq}(W)$. -/
lemma abs_sum_outer_g2_le (r k N W v₀ : ℕ) (hW : 1 ≤ W) (hv₀ : 1 ≤ v₀) (hvW : v₀ ≤ W)
    (hk : r ≤ k) (hkN : k < N) (w : ℕ → ℕ) (hw : ∀ h ∈ Finset.Icc r k, W ≤ w h)
    (σ : ℕ) (hσ : 1 ≤ σ) (cp : ℤ × ℤ) (hc : cp.1 ∈ ({0, -1, -2} : Finset ℤ))
    (m x : ℝ) (hx : 0 < x) (hm : x < m) (hvx : 2 * x ≤ a v₀) :

    |∑ u ∈ MultiIdxOuter r k W w, sign_multi r k u * S2_ku r k u σ cp m x| ≤
      M2_const σ cp.2 m x * (N : ℝ) * tail_inv_a_sq W := by
  have hm_pos : 0 < m := lt_trans hx hm
  have hm1_pos : 0 < m + 1 := by linarith
  have hσ_pos : (0 : ℝ) < (σ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM2_nonneg : 0 ≤ M2_const σ cp.2 m x := M2_const_nonneg σ cp.2 hm_pos x
  have hCa_pos : 0 < C_a := C_a_pos
  have hCa_lt1 : C_a < 1 := C_a_lt_one
  have h_outer_mem : ∀ u ∈ MultiIdxOuter r k W w, u ∈ MultiIdx r k w :=
    fun u hu => (Finset.mem_filter.mp hu).1
  have hA_ge : ∀ u ∈ MultiIdxOuter r k W w, 2 * x ≤ prod_a r k u := by
    intro u hu
    obtain ⟨hu_m, j, hj, huj⟩ := Finset.mem_filter.mp hu
    exact prod_a_ge_of_coord_ge r k v₀ hv₀ hu_m j hj (le_trans hvW huj) hvx
  have h_term_le : ∀ u ∈ MultiIdxOuter r k W w,

      |sign_multi r k u * S2_ku r k u σ cp m x| ≤
        M2_const σ cp.2 m x * (1 / (prod_a r k u) ^ 2) := by
    intro u hu
    rw [abs_mul, abs_sign_multi, one_mul]
    have h_s2 := abs_tsum_term2_ku_le_K2 r k (h_outer_mem u hu) σ hσ cp hc m x hx hm (hA_ge u hu)
    have h_sq_eq : (x / ((m + 1) * (σ : ℝ) * prod_a r k u)) ^ 2 =
        (x / ((m + 1) * (σ : ℝ))) ^ 2 * (1 / (prod_a r k u) ^ 2) := by
      have hA_ne : prod_a r k u ≠ 0 := ne_of_gt (prod_a_pos r k u)
      field_simp [ne_of_gt hm1_pos, ne_of_gt hσ_pos, hA_ne]
    calc |S2_ku r k u σ cp m x|
      _ ≤ K2_unif cp.2 m * (x / ((m + 1) * (σ : ℝ) * prod_a r k u)) ^ 2 := h_s2
      _ = M2_const σ cp.2 m x * (1 / (prod_a r k u) ^ 2) := by
          unfold M2_const; rw [h_sq_eq]; ring
  have hCa_pow_le1 : C_a ^ (k - r) ≤ 1 := pow_le_one₀ (le_of_lt hCa_pos) (le_of_lt hCa_lt1)
  have hk_le_N : ((k - r + 1 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (by omega)
  calc |∑ u ∈ MultiIdxOuter r k W w, sign_multi r k u * S2_ku r k u σ cp m x|
    _ ≤ ∑ u ∈ MultiIdxOuter r k W w, |sign_multi r k u * S2_ku r k u σ cp m x| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ u ∈ MultiIdxOuter r k W w, M2_const σ cp.2 m x * (1 / (prod_a r k u) ^ 2) :=
        Finset.sum_le_sum h_term_le
    _ = M2_const σ cp.2 m x * ∑ u ∈ MultiIdxOuter r k W w, 1 / (prod_a r k u) ^ 2 := by
        rw [← Finset.mul_sum]
    _ ≤ M2_const σ cp.2 m x * (((k - r + 1 : ℕ) : ℝ) * C_a ^ (k - r) * tail_inv_a_sq W) :=
        mul_le_mul_of_nonneg_left (sum_MultiIdxOuter_inv_prod_a_sq_le r k W hW hk w hw) hM2_nonneg
    _ ≤ M2_const σ cp.2 m x * ((N : ℝ) * 1 * tail_inv_a_sq W) := by
        have h_prod_le : ((k - r + 1 : ℕ) : ℝ) * C_a ^ (k - r) * tail_inv_a_sq W ≤
            (N : ℝ) * 1 * tail_inv_a_sq W := by
          have h1 : ((k - r + 1 : ℕ) : ℝ) * C_a ^ (k - r) ≤ (N : ℝ) * 1 :=
            mul_le_mul hk_le_N hCa_pow_le1 (pow_nonneg (le_of_lt hCa_pos) _) (Nat.cast_nonneg N)
          exact mul_le_mul_of_nonneg_right h1 (tail_inv_a_sq_nonneg W)
        exact mul_le_mul_of_nonneg_left h_prod_le hM2_nonneg
    _ = M2_const σ cp.2 m x * (N : ℝ) * tail_inv_a_sq W := by ring

end Annexe_II_1_Partie_1_Final_A1
/-!
## Bloc 2C.3B.2a.2 : Sommabilité universelle de `term2_ku` pour $0 < x < m$ (Pages 44–45)
-/

section Annexe_II_1_Partie_1_Final_A2

/-- Sommabilité universelle de `term2_ku` pour tout $u \in \text{MultiIdx}(r, k, w)$ et
    tout $0 < x < m$ (via l'identité alternée $(m - y)^t - m^t + t m^{t-1} y$, Pages 44–45). -/
lemma summable_term2_ku_of_lt_m (r k : ℕ) {w : ℕ → ℕ} {u : MultiIdxType r k}
    (hu : u ∈ MultiIdx r k w) (σ : ℕ) (hσ : 1 ≤ σ) (cp : ℤ × ℤ)
    (hc : cp.1 ∈ ({0, -1, -2} : Finset ℤ)) (m x : ℝ) (hx : 0 < x) (hm : x < m) :
    Summable (term2_ku r k u σ cp m x) := by
  have hm_pos : 0 < m := lt_trans hx hm
  have hm1_pos : 0 < m + 1 := by linarith
  have hA_pos : 0 < prod_a r k u := prod_a_pos r k u
  have hσ_pos : (0 : ℝ) < (σ : ℝ) := Nat.cast_pos.mpr (by omega)
  let qm : ℝ := m / (m + 1)
  have hqm0 : 0 ≤ qm := by positivity
  have hqm1 : qm < 1 := (div_lt_one hm1_pos).mpr (by linarith)
  let y : ℝ := x / ((σ : ℝ) * prod_a r k u)
  have hy_pos : 0 < y := by positivity
  have hy_lt_m : y < m := by
    have hσA_ge1 : 1 ≤ (σ : ℝ) * prod_a r k u := by
      have hσ1 : (1 : ℝ) ≤ (σ : ℝ) := Nat.one_le_cast.mpr hσ
      have hA1 : 1 ≤ prod_a r k u := prod_a_ge_one hu
      nlinarith
    have h_div_le : y ≤ x := by
      dsimp only [y]
      rw [div_le_iff₀ (mul_pos hσ_pos hA_pos)]
      nlinarith
    linarith
  let C : ℝ := 3 * (1 / (m + 1) ^ cp.2) * qm ^ 2
  have h_dom : Summable
      (fun t : ℕ => C * (if t ≥ 2 then ((t : ℝ) + 2) ^ 4 * qm ^ (t - 2) else 0)) :=
    (summable_poly_geom hqm0 hqm1).mul_left C
  refine Summable.of_norm_bounded h_dom fun t => ?_
  rw [Real.norm_eq_abs]
  unfold term2_ku
  split_ifs with ht
  · rw [abs_mul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
    have h1 := factorial_ratio_le t cp.1 hc
    have h_binom_alt :
        ∑ i ∈ Finset.Icc 2 t, (-1 : ℝ) ^ i * (Nat.choose t i : ℝ) * (m / (m + 1)) ^ (t - i) *
          (x ^ i / (m + 1) ^ ((i : ℤ) + cp.2)) * (1 / ((σ : ℝ) ^ i * (prod_a r k u) ^ i)) =
        (1 / (m + 1) ^ (cp.2 + (t : ℤ))) *
          ((m - y) ^ t - m ^ t + (t : ℝ) * m ^ (t - 1) * y) := by
      have h_full := add_pow (-y) m t
      have h_range_split : ∑ i ∈ Finset.range (t + 1), (-y) ^ i * m ^ (t - i) * (Nat.choose t i : ℝ) =
          (-y) ^ 0 * m ^ t * (Nat.choose t 0 : ℝ) +
          (-y) ^ 1 * m ^ (t - 1) * (Nat.choose t 1 : ℝ) +
          ∑ i ∈ Finset.Icc 2 t, (-y) ^ i * m ^ (t - i) * (Nat.choose t i : ℝ) := by
        have h_eq_set : Finset.range (t + 1) =
            insert 0 (insert 1 (Finset.Icc 2 t)) := by
          ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
        rw [h_eq_set, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
        simp only [Nat.sub_zero]
        ring
      have h_alt_id : ∑ i ∈ Finset.Icc 2 t, (-y) ^ i * m ^ (t - i) * (Nat.choose t i : ℝ) =
          (m - y) ^ t - m ^ t + (t : ℝ) * m ^ (t - 1) * y := by
        have h_sub_eq : -y + m = m - y := by ring
        rw [h_sub_eq] at h_full
        simp only [pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, mul_one,
          pow_one, Nat.choose_one_right] at h_range_split
        linarith
      rw [← h_alt_id, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hit : i ≤ t := (Finset.mem_Icc.mp hi).2
      have h_zpow1 : (m + 1) ^ ((i : ℤ) + cp.2) = (m + 1) ^ i * (m + 1) ^ cp.2 := by
        rw [zpow_add₀ (ne_of_gt hm1_pos), zpow_natCast]
      have h_zpow2 : (m + 1) ^ (cp.2 + (t : ℤ)) = (m + 1) ^ cp.2 * (m + 1) ^ t := by
        rw [zpow_add₀ (ne_of_gt hm1_pos), zpow_natCast]
      have h_pow_t : (m + 1) ^ t = (m + 1) ^ (t - i) * (m + 1) ^ i := by
        rw [← pow_add, Nat.sub_add_cancel hit]
      have h_neg_y : (-y) ^ i = (-1 : ℝ) ^ i * y ^ i := by
        rw [show -y = (-1 : ℝ) * y by ring, mul_pow]
      rw [h_zpow1, h_zpow2, h_pow_t, h_neg_y]
      dsimp only [y]
      rw [div_pow, div_pow, mul_pow]
      have hA_ne : prod_a r k u ≠ 0 := ne_of_gt hA_pos
      field_simp [ne_of_gt hm1_pos, ne_of_gt hσ_pos, hA_ne]
    have h_abs_alt : |(m - y) ^ t - m ^ t + (t : ℝ) * m ^ (t - 1) * y| ≤
        ((t : ℝ) + 2) * m ^ t := by
      have h_my_nonneg : 0 ≤ m - y := by linarith
      have h_my_le : (m - y) ^ t ≤ m ^ t := pow_le_pow_left₀ h_my_nonneg (by linarith) t
      have h_t_term : (t : ℝ) * m ^ (t - 1) * y ≤ (t : ℝ) * m ^ t := by
        have h_pow_m : m ^ t = m ^ (t - 1) * m := by
          conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ t), pow_succ]
        calc (t : ℝ) * m ^ (t - 1) * y
          _ ≤ (t : ℝ) * m ^ (t - 1) * m :=
              mul_le_mul_of_nonneg_left (le_of_lt hy_lt_m) (by positivity)
          _ = (t : ℝ) * m ^ t := by rw [h_pow_m]; ring
      calc |(m - y) ^ t - m ^ t + (t : ℝ) * m ^ (t - 1) * y|
        _ ≤ |(m - y) ^ t - m ^ t| + |(t : ℝ) * m ^ (t - 1) * y| := abs_add_le _ _
        _ ≤ (|(m - y) ^ t| + |m ^ t|) + |(t : ℝ) * m ^ (t - 1) * y| := by
            gcongr; exact abs_sub _ _
        _ = (m - y) ^ t + m ^ t + (t : ℝ) * m ^ (t - 1) * y := by
            rw [abs_of_nonneg (pow_nonneg h_my_nonneg _),
              abs_of_nonneg (pow_nonneg (le_of_lt hm_pos) _), abs_of_nonneg (by positivity)]
        _ ≤ m ^ t + m ^ t + (t : ℝ) * m ^ t := by linarith
        _ = ((t : ℝ) + 2) * m ^ t := by ring
    rw [h_binom_alt, abs_mul, abs_of_nonneg (one_div_nonneg.mpr (zpow_nonneg (le_of_lt hm1_pos) _))]
    have h_zpow_eq : (1 / (m + 1) ^ (cp.2 + (t : ℤ))) * m ^ t =
        (1 / (m + 1) ^ cp.2) * qm ^ 2 * qm ^ (t - 2) := by
      have h_zpow2 : (m + 1) ^ (cp.2 + (t : ℤ)) = (m + 1) ^ cp.2 * (m + 1) ^ t := by
        rw [zpow_add₀ (ne_of_gt hm1_pos), zpow_natCast]
      have h_pow_t : qm ^ t = qm ^ 2 * qm ^ (t - 2) := by
        rw [← pow_add, Nat.add_sub_cancel' ht]
      have h_pow_m1 : (m + 1) ^ t = (m + 1) ^ 2 * (m + 1) ^ (t - 2) := by
        rw [← pow_add, Nat.add_sub_cancel' ht]
      have h_pow_m : m ^ t = m ^ 2 * m ^ (t - 2) := by
        rw [← pow_add, Nat.add_sub_cancel' ht]
      rw [h_zpow2, h_pow_m1, h_pow_m]
      dsimp only [qm]
      rw [div_pow, div_pow]
      field_simp [ne_of_gt hm1_pos]
    have h_t2_le : ((t : ℝ) + 2) ≤ 3 * ((t : ℝ) + 2) ^ 2 := by
      have ht_nonneg : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
      nlinarith
    calc (((t + cp.1).toNat.factorial : ℝ) / (t.factorial : ℝ)) *
          ((1 / (m + 1) ^ (cp.2 + (t : ℤ))) * |(m - y) ^ t - m ^ t + (t : ℝ) * m ^ (t - 1) * y|)
      _ ≤ ((t : ℝ) + 2) ^ 2 *
            ((1 / (m + 1) ^ (cp.2 + (t : ℤ))) * (((t : ℝ) + 2) * m ^ t)) := by
          gcongr
      _ = ((t : ℝ) + 2) ^ 2 *
            (((t : ℝ) + 2) * ((1 / (m + 1) ^ (cp.2 + (t : ℤ))) * m ^ t)) := by
          ring
      _ = ((t : ℝ) + 2) ^ 2 *
            (((t : ℝ) + 2) * ((1 / (m + 1) ^ cp.2) * qm ^ 2 * qm ^ (t - 2))) := by
          rw [h_zpow_eq]
      _ ≤ ((t : ℝ) + 2) ^ 2 *
            ((3 * ((t : ℝ) + 2) ^ 2) * ((1 / (m + 1) ^ cp.2) * qm ^ 2 * qm ^ (t - 2))) := by
          gcongr
      _ = C * (((t : ℝ) + 2) ^ 4 * qm ^ (t - 2)) := by
          simp only [C]; ring
  · simp [C]

end Annexe_II_1_Partie_1_Final_A2

/-!
## Bloc 2C.3B.2b.1 : Réécriture globale de `g_wr_wn_n_2` et découpage en $N$ (Pages 44–46)
-/

section Annexe_II_1_Partie_1_Final_B1

/-- Réécriture globale de `g_wr_wn_n_2 r k₀ n w` comme somme double de `S2_ku` pour $0 < x < m$. -/
lemma g_wr_wn_n_2_eq_sum_S2 (r k₀ n : ℕ) (w : ℕ → ℕ) (σ : ℕ) (hσ : 1 ≤ σ)
    (cp : ℤ × ℤ) (hc : cp.1 ∈ ({0, -1, -2} : Finset ℤ)) (m x : ℝ)
    (hx : 0 < x) (hm : x < m) :
    g_wr_wn_n_2 r k₀ n w σ cp.1 cp.2 m x =
      ∑ k ∈ Finset.Icc k₀ n, ∑ u ∈ MultiIdx r k w,
        sign_multi r k u * S2_ku r k u σ cp m x := by
  rw [← tsum_term2_eq_g2, ← sum_sum_tsum_comm_on]
  · simp_rw [tsum_mul_left]
    rfl
  · intro k _ u hu
    exact (summable_term2_ku_of_lt_m r k hu σ hσ cp hc m x hx hm).mul_left _

/-- Décomposition de `g_wr_wn_n_2 r r n w` en somme jusqu'à $N - 1$ plus la queue $k \in [N, n]$
    (lorsque $r \le N \le n$). -/
lemma g2_split_at_N (r N n : ℕ) (hN : 1 ≤ N) (hrN : r ≤ N) (hNn : N ≤ n) (w : ℕ → ℕ)
    (σ : ℕ) (hσ : 1 ≤ σ) (cp : ℤ × ℤ) (hc : cp.1 ∈ ({0, -1, -2} : Finset ℤ))
    (m x : ℝ) (hx : 0 < x) (hm : x < m) :
    g_wr_wn_n_2 r r n w σ cp.1 cp.2 m x =
      g_wr_wn_n_2 r r (N - 1) w σ cp.1 cp.2 m x + g_wr_wn_n_2 r N n w σ cp.1 cp.2 m x := by
  rw [g_wr_wn_n_2_eq_sum_S2 r r n w σ hσ cp hc m x hx hm,
      g_wr_wn_n_2_eq_sum_S2 r r (N - 1) w σ hσ cp hc m x hx hm,
      g_wr_wn_n_2_eq_sum_S2 r N n w σ hσ cp hc m x hx hm]
  have h_icc_split : Finset.Icc r n = Finset.Icc r (N - 1) ∪ Finset.Icc N n := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have h_disj : Disjoint (Finset.Icc r (N - 1)) (Finset.Icc N n) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_Icc] at hx1 hx2
    omega
  rw [h_icc_split, Finset.sum_union h_disj]
/-- Décomposition de la partie basse $k \in [r, N - 1]$ en cœur intérieur et couronne extérieure. -/
lemma g2_low_split_inner_outer (r N W : ℕ) (hW : 1 ≤ W) (w : ℕ → ℕ) (hw : ∀ h ≥ r, W ≤ w h)
    (σ : ℕ) (hσ : 1 ≤ σ) (cp : ℤ × ℤ) (hc : cp.1 ∈ ({0, -1, -2} : Finset ℤ))
    (m x : ℝ) (hx : 0 < x) (hm : x < m) :
    g_wr_wn_n_2 r r (N - 1) w σ cp.1 cp.2 m x =
      (∑ k ∈ Finset.Icc r (N - 1), ∑ u ∈ MultiIdxInner r k W,
        sign_multi r k u * S2_ku r k u σ cp m x) +
      (∑ k ∈ Finset.Icc r (N - 1), ∑ u ∈ MultiIdxOuter r k W w,
        sign_multi r k u * S2_ku r k u σ cp m x) := by
  rw [g_wr_wn_n_2_eq_sum_S2 r r (N - 1) w σ hσ cp hc m x hx hm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [add_comm, ← Finset.sum_filter_add_sum_filter_not (MultiIdx r k w)
    (fun u => ∃ (j : ℕ) (hj : j ∈ Finset.Icc r k), W ≤ u j hj)]
  congr 1
  · rw [filter_not_outer_eq_inner r k W hW w (fun h hh => hw h (Finset.mem_Icc.mp hh).1)]

end Annexe_II_1_Partie_1_Final_B1

/-!
## Bloc 2C.3B.2b.2 : Théorème principal `annexe_II_1_partie_1` (Pages 44–47)
-/

section Annexe_II_1_Partie_1_Final_B2

/-- **Annexe II.1 — Partie 1 (Pages 44–47)** :
    Pour tout $r \ge 1$, tout $\sigma \in \{1, 2, 3, 5, 30\}$,
    tout $(c, p) \in \{(0, 1), (-1, 0), (-2, -1)\}$ et tout $0 < x < m$, la suite multiple
    $(n, w) \mapsto g_{w_r,\dots,w_n,n,2}(\sigma, c, p, m, x)$ vérifie le critère de Cauchy
    uniforme et converge vers une limite $L_2(\sigma, c, p, m, x)$. -/
theorem annexe_II_1_partie_1 (r : ℕ) (_hr : 1 ≤ r) (σ : ℕ) (hσ : 1 ≤ σ)
    (cp : ℤ × ℤ) (hc : cp.1 ∈ ({0, -1, -2} : Finset ℤ)) (m x : ℝ)
    (hx : 0 < x) (hm : x < m) :
    ∃ L₂ : ℝ, HasMultipleLimit r (fun n w => g_wr_wn_n_2 r r n w σ cp.1 cp.2 m x) L₂ := by
  refine exists_limit_of_isUniformlyCauchyMultiple ?_
  intro ε hε
  have hm_pos : 0 < m := lt_trans hx hm
  have hM2_nonneg : 0 ≤ M2_const σ cp.2 m x := M2_const_nonneg σ cp.2 hm_pos x
  have hCa_pos : 0 < C_a := C_a_pos
  have hCa_lt1 : C_a < 1 := C_a_lt_one
  have h1Ca_pos : 0 < 1 - C_a := by linarith
  obtain ⟨J, v₀, hv₀_odd, hJx_lt, hvx_lt⟩ := exists_thresholds (2 * x) (by linarith)
  have hJx : 2 * x ≤ (a 1) ^ J := le_of_lt hJx_lt
  have hvx : 2 * x ≤ a v₀ := le_of_lt hvx_lt
  have hv₀_pos : 1 ≤ v₀ := by obtain ⟨k, rfl⟩ := hv₀_odd; omega
  let C_tail_k : ℝ := M2_const σ cp.2 m x / (1 - C_a)
  have h_lim_k : Tendsto (fun d : ℕ => C_tail_k * C_a ^ (d + 1)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun d : ℕ => C_a ^ (d + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt hCa_pos) hCa_lt1).comp
        (tendsto_add_atTop_nat 1)
    simpa using h0.const_mul C_tail_k
  rw [Metric.tendsto_atTop] at h_lim_k
  obtain ⟨D₀, hD₀⟩ := h_lim_k (ε / 4) (by linarith)
  let N : ℕ := r + max J D₀
  have hN_ge_rJ : r + J ≤ N := by omega
  have hN_ge_r : r ≤ N := by omega
  have hN_pos : 1 ≤ N := by omega
  let C_tail_w : ℝ := M2_const σ cp.2 m x * ((N : ℝ) ^ 2)
  have hC_tail_w_nonneg : 0 ≤ C_tail_w := mul_nonneg hM2_nonneg (sq_nonneg _)
  have h_lim_w : Tendsto (fun W : ℕ => C_tail_w * tail_inv_a_sq W) atTop (𝓝 0) := by
    simpa using tendsto_tail_inv_a_sq.const_mul C_tail_w
  rw [Metric.tendsto_atTop] at h_lim_w
  obtain ⟨W₀, hW₀⟩ := h_lim_w (ε / 4) (by linarith)
  let W : ℕ := max (max v₀ 1) W₀
  have hW_ge_1 : 1 ≤ W := le_trans (le_max_right _ _) (le_max_left _ _)
  have hW_ge_v₀ : v₀ ≤ W := le_trans (le_max_left _ _) (le_max_left _ _)
  refine ⟨N, W, fun n₁ hn₁ n₂ hn₂ w₁ w₂ hw₁ hw₂ => ?_⟩
  dsimp only
  have h_tail_k_bound : ∀ (n : ℕ) (_hn : N ≤ n) (w : ℕ → ℕ),

      |g_wr_wn_n_2 r N n w σ cp.1 cp.2 m x| < ε / 4 := by
    intro n _hn w
    have h_le := abs_g2_tail_k_le r N n J hN_ge_rJ w σ hσ cp hc m x hx hm hJx
    have hD_ge : D₀ ≤ N - r := by omega
    have h_dist := hD₀ (N - r) hD_ge
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg (div_nonneg hM2_nonneg (le_of_lt h1Ca_pos))
        (pow_nonneg (le_of_lt hCa_pos) _))] at h_dist
    exact lt_of_le_of_lt h_le h_dist
  have h_outer_bound : ∀ (w : ℕ → ℕ), (∀ h ≥ r, W ≤ w h) →
      |∑ k ∈ Finset.Icc r (N - 1), ∑ u ∈ MultiIdxOuter r k W w,
        sign_multi r k u * S2_ku r k u σ cp m x| < ε / 4 := by
    intro w hw
    have h_card_le : ((Finset.Icc r (N - 1)).card : ℝ) ≤ (N : ℝ) := by
      have : (Finset.Icc r (N - 1)).card ≤ N := by rw [Nat.card_Icc]; omega
      exact Nat.cast_le.mpr this
    have h_sum_le : |∑ k ∈ Finset.Icc r (N - 1), ∑ u ∈ MultiIdxOuter r k W w,
        sign_multi r k u * S2_ku r k u σ cp m x| ≤
        C_tail_w * tail_inv_a_sq W := by
      calc |∑ k ∈ Finset.Icc r (N - 1), ∑ u ∈ MultiIdxOuter r k W w,
            sign_multi r k u * S2_ku r k u σ cp m x|
        _ ≤ ∑ k ∈ Finset.Icc r (N - 1),

              |∑ u ∈ MultiIdxOuter r k W w, sign_multi r k u * S2_ku r k u σ cp m x| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k ∈ Finset.Icc r (N - 1), M2_const σ cp.2 m x * (N : ℝ) * tail_inv_a_sq W := by
            refine Finset.sum_le_sum fun k hk => ?_
            obtain ⟨hkr, hkN1⟩ := Finset.mem_Icc.mp hk
            exact abs_sum_outer_g2_le r k N W v₀ hW_ge_1 hv₀_pos hW_ge_v₀ hkr (by omega) w
              (fun h hh => hw h (Finset.mem_Icc.mp hh).1) σ hσ cp hc m x hx hm hvx
        _ = ((Finset.Icc r (N - 1)).card : ℝ) *
              (M2_const σ cp.2 m x * (N : ℝ) * tail_inv_a_sq W) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (N : ℝ) * (M2_const σ cp.2 m x * (N : ℝ) * tail_inv_a_sq W) :=
            mul_le_mul_of_nonneg_right h_card_le
              (mul_nonneg (mul_nonneg hM2_nonneg (Nat.cast_nonneg N)) (tail_inv_a_sq_nonneg W))
        _ = C_tail_w * tail_inv_a_sq W := by
            dsimp only [C_tail_w]; ring
    have hW_ge : W₀ ≤ W := le_max_right _ _
    have h_dist := hW₀ W hW_ge
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg hC_tail_w_nonneg (tail_inv_a_sq_nonneg W))] at h_dist
    exact lt_of_le_of_lt h_sum_le h_dist
  rw [g2_split_at_N r N n₁ hN_pos hN_ge_r hn₁ w₁ σ hσ cp hc m x hx hm,
      g2_split_at_N r N n₂ hN_pos hN_ge_r hn₂ w₂ σ hσ cp hc m x hx hm,
      g2_low_split_inner_outer r N W hW_ge_1 w₁ hw₁ σ hσ cp hc m x hx hm,
      g2_low_split_inner_outer r N W hW_ge_1 w₂ hw₂ σ hσ cp hc m x hx hm]
  have h_rearrange :
      ((∑ k ∈ Finset.Icc r (N - 1), ∑ u ∈ MultiIdxInner r k W,
          sign_multi r k u * S2_ku r k u σ cp m x) +
        (∑ k ∈ Finset.Icc r (N - 1), ∑ u ∈ MultiIdxOuter r k W w₁,
          sign_multi r k u * S2_ku r k u σ cp m x) +
        g_wr_wn_n_2 r N n₁ w₁ σ cp.1 cp.2 m x) -
      ((∑ k ∈ Finset.Icc r (N - 1), ∑ u ∈ MultiIdxInner r k W,
          sign_multi r k u * S2_ku r k u σ cp m x) +
        (∑ k ∈ Finset.Icc r (N - 1), ∑ u ∈ MultiIdxOuter r k W w₂,
          sign_multi r k u * S2_ku r k u σ cp m x) +
        g_wr_wn_n_2 r N n₂ w₂ σ cp.1 cp.2 m x) =
      (∑ k ∈ Finset.Icc r (N - 1), ∑ u ∈ MultiIdxOuter r k W w₁,
        sign_multi r k u * S2_ku r k u σ cp m x) -
      (∑ k ∈ Finset.Icc r (N - 1), ∑ u ∈ MultiIdxOuter r k W w₂,
        sign_multi r k u * S2_ku r k u σ cp m x) +
      g_wr_wn_n_2 r N n₁ w₁ σ cp.1 cp.2 m x -
      g_wr_wn_n_2 r N n₂ w₂ σ cp.1 cp.2 m x := by ring
  rw [h_rearrange]
  have b1 := h_outer_bound w₁ hw₁
  have b2 := h_outer_bound w₂ hw₂
  have b3 := h_tail_k_bound n₁ hn₁ w₁
  have b4 := h_tail_k_bound n₂ hn₂ w₂
  calc |(∑ k ∈ Finset.Icc r (N - 1), ∑ u ∈ MultiIdxOuter r k W w₁,
          sign_multi r k u * S2_ku r k u σ cp m x) -
        (∑ k ∈ Finset.Icc r (N - 1), ∑ u ∈ MultiIdxOuter r k W w₂,
          sign_multi r k u * S2_ku r k u σ cp m x) +
        g_wr_wn_n_2 r N n₁ w₁ σ cp.1 cp.2 m x -
        g_wr_wn_n_2 r N n₂ w₂ σ cp.1 cp.2 m x|
    _ ≤ |(∑ k ∈ Finset.Icc r (N - 1), ∑ u ∈ MultiIdxOuter r k W w₁,
          sign_multi r k u * S2_ku r k u σ cp m x) -
        (∑ k ∈ Finset.Icc r (N - 1), ∑ u ∈ MultiIdxOuter r k W w₂,
          sign_multi r k u * S2_ku r k u σ cp m x) +
        g_wr_wn_n_2 r N n₁ w₁ σ cp.1 cp.2 m x| +

        |g_wr_wn_n_2 r N n₂ w₂ σ cp.1 cp.2 m x| := abs_sub _ _
    _ ≤ (|(∑ k ∈ Finset.Icc r (N - 1), ∑ u ∈ MultiIdxOuter r k W w₁,
          sign_multi r k u * S2_ku r k u σ cp m x) -
        (∑ k ∈ Finset.Icc r (N - 1), ∑ u ∈ MultiIdxOuter r k W w₂,
          sign_multi r k u * S2_ku r k u σ cp m x)| +

        |g_wr_wn_n_2 r N n₁ w₁ σ cp.1 cp.2 m x|) +
        |g_wr_wn_n_2 r N n₂ w₂ σ cp.1 cp.2 m x| := by
        gcongr; exact abs_add_le _ _
    _ ≤ ((|∑ k ∈ Finset.Icc r (N - 1), ∑ u ∈ MultiIdxOuter r k W w₁,
          sign_multi r k u * S2_ku r k u σ cp m x| +
        |∑ k ∈ Finset.Icc r (N - 1), ∑ u ∈ MultiIdxOuter r k W w₂,
          sign_multi r k u * S2_ku r k u σ cp m x|) +

        |g_wr_wn_n_2 r N n₁ w₁ σ cp.1 cp.2 m x|) +
        |g_wr_wn_n_2 r N n₂ w₂ σ cp.1 cp.2 m x| := by
        gcongr; exact abs_sub _ _
    _ < ((ε / 4 + ε / 4) + ε / 4) + ε / 4 := by linarith
    _ = ε := by ring

end Annexe_II_1_Partie_1_Final_B2
/-!
## Bloc 3A.1 : Majoration de la somme interne de `term3_ku` (Annexe II.1, Partie 2, pages 48–49)
-/

section Annexe_II_1_Partie_2_Estimations_1

/-- Formule du binôme décalée en $1 + z$ :
    $\sum_{i=2}^d \binom{d-2}{i-2} z^{i-2} = (1 + z)^{d - 2}$ pour tout $d \ge 2$. -/
lemma binom_sum_one_add (z : ℝ) (d : ℕ) (hd : 2 ≤ d) :
    ∑ i ∈ Finset.Icc 2 d, (Nat.choose (d - 2) (i - 2) : ℝ) * z ^ (i - 2) =
      (1 + z) ^ (d - 2) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hd
  simp only [Nat.add_sub_cancel_left]
  have h_bij : ∑ i ∈ Finset.Icc 2 (2 + s),
      (Nat.choose s (i - 2) : ℝ) * z ^ (i - 2) =
      ∑ j ∈ Finset.range (s + 1),
        z ^ j * (1 : ℝ) ^ (s - j) * (Nat.choose s j : ℝ) := by
    refine Finset.sum_nbij (fun i => i - 2) ?_ ?_ ?_ ?_
    · intro i hi
      have := Finset.mem_Icc.mp hi
      exact Finset.mem_range.mpr (by omega)
    · intro i₁ hi₁ i₂ hi₂ h_eq
      dsimp only at h_eq
      have := (Finset.mem_Icc.mp hi₁).1
      have := (Finset.mem_Icc.mp hi₂).1
      omega
    · intro j hj
      have hj' := Finset.mem_range.mp hj
      refine ⟨j + 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      simp
    · intro i _
      simp only [one_pow, mul_one]
      ring
  rw [h_bij, ← add_pow]
  ring_nf

/-- Majoration de la somme binomiale interne dans `term3_ku` (Pages 48–49). -/
lemma abs_binom_sum_term3_le (σ : ℕ) (hσ : 1 ≤ σ) (m x A : ℝ)
    (hx : 0 < x) (hm : 0 < m) (hA : 0 < A) (d : ℕ) (hd : 2 ≤ d) :
    |∑ i ∈ Finset.Icc 2 d,
      (-1 : ℝ) ^ i * (Nat.choose d i : ℝ) * (x / m) ^ i *
        (1 / ((σ : ℝ) ^ i * A ^ i)) * B_2i i| ≤
    (1 / 6 : ℝ) * ((d * (d - 1) : ℕ) / 2 : ℝ) *
      (1 + x / (m * (σ : ℝ) * A)) ^ (d - 2) *
      (x / (m * (σ : ℝ) * A)) ^ 2 := by
  have hσ_pos : (0 : ℝ) < (σ : ℝ) := Nat.cast_pos.mpr (by omega)
  let z : ℝ := x / (m * (σ : ℝ) * A)
  have hz_nonneg : 0 ≤ z := by positivity
  have h_term : ∀ i ∈ Finset.Icc 2 d,
      |(-1 : ℝ) ^ i * (Nat.choose d i : ℝ) * (x / m) ^ i *
        (1 / ((σ : ℝ) ^ i * A ^ i)) * B_2i i| ≤
      (1 / 6 : ℝ) * ((d * (d - 1) : ℕ) / 2 : ℝ) * z ^ 2 *
        ((Nat.choose (d - 2) (i - 2) : ℝ) * z ^ (i - 2)) := by
    intro i hi
    obtain ⟨hi2, hid⟩ := Finset.mem_Icc.mp hi
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one,
      one_pow, one_mul]
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    rw [abs_of_nonneg (pow_nonneg (div_nonneg (le_of_lt hx) (le_of_lt hm)) _)]
    rw [abs_of_nonneg (div_nonneg zero_le_one
      (mul_nonneg (pow_nonneg (le_of_lt hσ_pos) _) (pow_nonneg (le_of_lt hA) _)))]
    have hB : |B_2i i| ≤ 1 / 6 := by
      have hi1 : (1 : ℝ) ≤ 1 + (i : ℝ) :=
        by linarith [Nat.cast_nonneg (α := ℝ) i]
      calc |B_2i i| ≤ 1 / (6 * (1 + (i : ℝ))) := abs_B_2i_le i
        _ ≤ 1 / 6 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            linarith
    have h_split_z :
        (x / m) ^ i * (1 / ((σ : ℝ) ^ i * A ^ i)) = z ^ 2 * z ^ (i - 2) := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi2
      simp only [Nat.add_sub_cancel_left]
      rw [pow_add, pow_add, pow_add]
      dsimp only [z]
      simp only [div_pow, mul_pow]
      field_simp [ne_of_gt hm, ne_of_gt hσ_pos, ne_of_gt hA]
    calc (Nat.choose d i : ℝ) * (x / m) ^ i *
          (1 / ((σ : ℝ) ^ i * A ^ i)) * |B_2i i|
      _ ≤ (((d * (d - 1) : ℕ) / 2 : ℝ) * (Nat.choose (d - 2) (i - 2) : ℝ)) *
            ((x / m) ^ i * (1 / ((σ : ℝ) ^ i * A ^ i))) * (1 / 6 : ℝ) := by
          have h_ch := choose_le_pair_choose d i hi2 hid
          have h_nonneg_pow :
              0 ≤ (x / m) ^ i * (1 / ((σ : ℝ) ^ i * A ^ i)) := by positivity
          calc (Nat.choose d i : ℝ) * (x / m) ^ i *
                (1 / ((σ : ℝ) ^ i * A ^ i)) * |B_2i i|
            _ = (Nat.choose d i : ℝ) *
                  ((x / m) ^ i * (1 / ((σ : ℝ) ^ i * A ^ i))) * |B_2i i| := by
                ring
            _ ≤ (((d * (d - 1) : ℕ) / 2 : ℝ) *
                  (Nat.choose (d - 2) (i - 2) : ℝ)) *
                  ((x / m) ^ i * (1 / ((σ : ℝ) ^ i * A ^ i))) * (1 / 6 : ℝ) := by
                gcongr
      _ = (1 / 6 : ℝ) * ((d * (d - 1) : ℕ) / 2 : ℝ) * z ^ 2 *
            ((Nat.choose (d - 2) (i - 2) : ℝ) * z ^ (i - 2)) := by
          rw [h_split_z]
          ring
  calc |∑ i ∈ Finset.Icc 2 d,
        (-1 : ℝ) ^ i * (Nat.choose d i : ℝ) * (x / m) ^ i *
          (1 / ((σ : ℝ) ^ i * A ^ i)) * B_2i i|
    _ ≤ ∑ i ∈ Finset.Icc 2 d,
          |(-1 : ℝ) ^ i * (Nat.choose d i : ℝ) * (x / m) ^ i *
            (1 / ((σ : ℝ) ^ i * A ^ i)) * B_2i i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.Icc 2 d,
          (1 / 6 : ℝ) * ((d * (d - 1) : ℕ) / 2 : ℝ) * z ^ 2 *
          ((Nat.choose (d - 2) (i - 2) : ℝ) * z ^ (i - 2)) :=
        Finset.sum_le_sum h_term
    _ = (1 / 6 : ℝ) * ((d * (d - 1) : ℕ) / 2 : ℝ) * z ^ 2 *
          ∑ i ∈ Finset.Icc 2 d,
            (Nat.choose (d - 2) (i - 2) : ℝ) * z ^ (i - 2) := by
        rw [← Finset.mul_sum]
    _ = (1 / 6 : ℝ) * ((d * (d - 1) : ℕ) / 2 : ℝ) *
          (1 + x / (m * (σ : ℝ) * A)) ^ (d - 2) *
          (x / (m * (σ : ℝ) * A)) ^ 2 := by
        rw [binom_sum_one_add z d hd]
        dsimp only [z]
        ring

end Annexe_II_1_Partie_2_Estimations_1
/-!
## Bloc 3A.2 : Sommabilité de `term3_ku` et constante uniforme $K_3(m)$ (Pages 48–49)
-/

section Annexe_II_1_Partie_2_Estimations_2

/-- Sommabilité individuelle de `term3_ku` lorsque $\prod_{i=r}^k a_{u_i} > x$
    et $0 < x < m$. -/
lemma summable_term3_ku_of_lt_m (r k : ℕ) {w : ℕ → ℕ} {u : MultiIdxType r k}
    (hu : u ∈ MultiIdx r k w) (σ : ℕ) (hσ : 1 ≤ σ) (m x : ℝ)
    (hx : 0 < x) (hm : x < m) (hA_gt : x < prod_a r k u) :
    Summable (term3_ku r k u σ m x) := by
  have hm_pos : 0 < m := lt_trans hx hm
  have hm1_pos : 0 < m + 1 := by linarith
  have hA_pos : 0 < prod_a r k u := prod_a_pos r k u
  have hσ_pos : (0 : ℝ) < (σ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hσ1 : (1 : ℝ) ≤ (σ : ℝ) := Nat.one_le_cast.mpr hσ
  have hA1 : 1 ≤ prod_a r k u := prod_a_ge_one hu
  have hσA_ge1 : 1 ≤ (σ : ℝ) * prod_a r k u := by nlinarith
  let q : ℝ := (m / (m + 1)) * (1 + x / (m * (σ : ℝ) * prod_a r k u))
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := by
    have h_eq : q = (m + x / ((σ : ℝ) * prod_a r k u)) / (m + 1) := by
      dsimp only [q]
      field_simp [ne_of_gt hm_pos, ne_of_gt hm1_pos]
    have h_div_lt1 : x / ((σ : ℝ) * prod_a r k u) < 1 := by
      rw [div_lt_one (mul_pos hσ_pos hA_pos)]
      nlinarith
    rw [h_eq, div_lt_one hm1_pos]
    linarith
  let C : ℝ := (1 / (2 * (m + 1) ^ 2)) * (m / (m + 1)) ^ 2 *
      (1 / 6 : ℝ) * (x / (m * (σ : ℝ) * prod_a r k u)) ^ 2
  have h_dom : Summable
      (fun d : ℕ =>
        C * (if d ≥ 2 then ((d : ℝ) + 2) ^ 4 * q ^ (d - 2) else 0)) :=
    (summable_poly_geom hq0 hq1).mul_left C
  refine Summable.of_norm_bounded h_dom fun d => ?_
  rw [Real.norm_eq_abs]
  unfold term3_ku
  split_ifs with hd
  · rw [abs_mul, abs_of_nonneg (by positivity)]
    have h2 := abs_binom_sum_term3_le σ hσ m x (prod_a r k u) hx hm_pos hA_pos d hd
    have h_d1_le : ((d + 1 : ℝ)) ≤ ((d : ℝ) + 2) ^ 2 := by
      have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
      nlinarith
    have h_choose_le : ((d * (d - 1) : ℕ) / 2 : ℝ) ≤ ((d : ℝ) + 2) ^ 2 := by
      have h_nat : d * (d - 1) ≤ (d + 2) ^ 2 := by
        calc d * (d - 1) ≤ d * d := Nat.mul_le_mul_left _ (Nat.sub_le d 1)
          _ ≤ (d + 2) ^ 2 := by nlinarith
      have h_cast : ((d * (d - 1) : ℕ) : ℝ) ≤ (((d + 2) ^ 2 : ℕ) : ℝ) :=
        Nat.cast_le.mpr h_nat
      have h_rhs : (((d + 2) ^ 2 : ℕ) : ℝ) = ((d : ℝ) + 2) ^ 2 := by
        push_cast; ring
      linarith
    have h_pow_split :
        (m / (m + 1)) ^ d *
          (1 + x / (m * (σ : ℝ) * prod_a r k u)) ^ (d - 2) =
        (m / (m + 1)) ^ 2 * q ^ (d - 2) := by
      have hd_eq :
          (m / (m + 1)) ^ d = (m / (m + 1)) ^ 2 * (m / (m + 1)) ^ (d - 2) := by
        rw [← pow_add, Nat.add_sub_cancel' hd]
      rw [hd_eq, mul_assoc, ← mul_pow]
    calc (1 / (2 * (m + 1) ^ 2)) * ((d + 1 : ℝ)) * (m / (m + 1)) ^ d *
          |∑ i ∈ Finset.Icc 2 d,
            (-1 : ℝ) ^ i * (Nat.choose d i : ℝ) * (x / m) ^ i *
              (1 / ((σ : ℝ) ^ i * (prod_a r k u) ^ i)) * B_2i i|
      _ ≤ (1 / (2 * (m + 1) ^ 2)) * ((d + 1 : ℝ)) * (m / (m + 1)) ^ d *
            ((1 / 6 : ℝ) * ((d * (d - 1) : ℕ) / 2 : ℝ) *
              (1 + x / (m * (σ : ℝ) * prod_a r k u)) ^ (d - 2) *
              (x / (m * (σ : ℝ) * prod_a r k u)) ^ 2) := by
          gcongr
      _ = (1 / (2 * (m + 1) ^ 2)) * ((d + 1 : ℝ)) *
            ((1 / 6 : ℝ) * ((d * (d - 1) : ℕ) / 2 : ℝ) *
              ((m / (m + 1)) ^ d *
                (1 + x / (m * (σ : ℝ) * prod_a r k u)) ^ (d - 2)) *
              (x / (m * (σ : ℝ) * prod_a r k u)) ^ 2) := by ring
      _ = (1 / (2 * (m + 1) ^ 2)) * ((d + 1 : ℝ)) *
            ((1 / 6 : ℝ) * ((d * (d - 1) : ℕ) / 2 : ℝ) *
              ((m / (m + 1)) ^ 2 * q ^ (d - 2)) *
              (x / (m * (σ : ℝ) * prod_a r k u)) ^ 2) := by rw [h_pow_split]
      _ ≤ (1 / (2 * (m + 1) ^ 2)) * ((d : ℝ) + 2) ^ 2 *
            ((1 / 6 : ℝ) * ((d : ℝ) + 2) ^ 2 *
              ((m / (m + 1)) ^ 2 * q ^ (d - 2)) *
              (x / (m * (σ : ℝ) * prod_a r k u)) ^ 2) := by
          gcongr
      _ = C * (((d : ℝ) + 2) ^ 4 * q ^ (d - 2)) := by
          simp only [C]; ring
  · simp [C]

/-- Valeur de la série individuelle $S_3(r, k, u) = \sum_{d=0}^\infty \text{term3\_ku}$. -/
def S3_ku (r k : ℕ) (u : MultiIdxType r k) (σ : ℕ) (m x : ℝ) : ℝ :=
  ∑' d : ℕ, term3_ku r k u σ m x d

/-- Constante uniforme $K_3(m) \ge 0$ pour $q_m = \frac{m + 1/2}{m + 1} < 1$. -/
def K3_unif (m : ℝ) : ℝ :=
  (1 / (2 * (m + 1) ^ 2)) * (m / (m + 1)) ^ 2 * (1 / 6 : ℝ) *
    ∑' d : ℕ,
      if d ≥ 2 then ((d : ℝ) + 2) ^ 4 * ((m + 1 / 2) / (m + 1)) ^ (d - 2) else 0

lemma K3_unif_nonneg {m : ℝ} (hm : 0 < m) : 0 ≤ K3_unif m := by
  unfold K3_unif
  refine mul_nonneg (by positivity) ?_
  exact tsum_nonneg fun d => by split_ifs <;> positivity

/-- Majoration uniforme de $|S_3(r, k, u)| \le K_3(m) \cdot \left(\frac{x}{m \sigma A}\right)^2$
    dès que $0 < x < m$ et $A \ge 2x$ (Page 49). -/
lemma abs_S3_ku_le_K3 (r k : ℕ) {w : ℕ → ℕ} {u : MultiIdxType r k}
    (hu : u ∈ MultiIdx r k w) (σ : ℕ) (hσ : 1 ≤ σ) (m x : ℝ)
    (hx : 0 < x) (hm : x < m) (hA_ge : 2 * x ≤ prod_a r k u) :

    |S3_ku r k u σ m x| ≤ K3_unif m * (x / (m * (σ : ℝ) * prod_a r k u)) ^ 2 := by
  have hm_pos : 0 < m := lt_trans hx hm
  have hm1_pos : 0 < m + 1 := by linarith
  have hA_pos : 0 < prod_a r k u := lt_of_lt_of_le (by linarith) hA_ge
  have hσ_ge1 : (1 : ℝ) ≤ (σ : ℝ) := Nat.one_le_cast.mpr hσ
  have hσ_pos : (0 : ℝ) < (σ : ℝ) := by linarith
  let qm : ℝ := (m + 1 / 2) / (m + 1)
  have hqm0 : 0 ≤ qm := by positivity
  have hqm1 : qm < 1 := by
    dsimp only [qm]
    rw [div_lt_one hm1_pos]
    linarith
  have h_base_le :
      (m / (m + 1)) * (1 + x / (m * (σ : ℝ) * prod_a r k u)) ≤ qm := by
    have h_eq :
        (m / (m + 1)) * (1 + x / (m * (σ : ℝ) * prod_a r k u)) =
        (m + x / ((σ : ℝ) * prod_a r k u)) / (m + 1) := by
      field_simp [ne_of_gt hm_pos, ne_of_gt hm1_pos]
    rw [h_eq]
    apply div_le_div_of_nonneg_right _ (le_of_lt hm1_pos)
    have h_div_le : x / ((σ : ℝ) * prod_a r k u) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (mul_pos hσ_pos hA_pos) (by norm_num)]
      nlinarith
    linarith
  let C : ℝ := (1 / (2 * (m + 1) ^ 2)) * (m / (m + 1)) ^ 2 *
      (1 / 6 : ℝ) * (x / (m * (σ : ℝ) * prod_a r k u)) ^ 2
  have h_summ_dom : Summable
      (fun d : ℕ =>
        C * (if d ≥ 2 then ((d : ℝ) + 2) ^ 4 * qm ^ (d - 2) else 0)) :=
    (summable_poly_geom hqm0 hqm1).mul_left C
  have h_summ_t3 :=
    summable_term3_ku_of_lt_m r k hu σ hσ m x hx hm (by linarith)
  unfold S3_ku
  calc |∑' d : ℕ, term3_ku r k u σ m x d|
    _ ≤ ∑' d : ℕ, |term3_ku r k u σ m x d| := by
        simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm h_summ_t3.norm
    _ ≤ ∑' d : ℕ,
          C * (if d ≥ 2 then ((d : ℝ) + 2) ^ 4 * qm ^ (d - 2) else 0) := by
        refine h_summ_t3.abs.tsum_le_tsum (fun d => ?_) h_summ_dom
        unfold term3_ku
        split_ifs with hd
        · rw [abs_mul, abs_of_nonneg (by positivity)]
          have h2 :=
            abs_binom_sum_term3_le σ hσ m x (prod_a r k u) hx hm_pos hA_pos d hd
          have h_d1_le : ((d + 1 : ℝ)) ≤ ((d : ℝ) + 2) ^ 2 := by
            have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
            nlinarith
          have h_choose_le : ((d * (d - 1) : ℕ) / 2 : ℝ) ≤ ((d : ℝ) + 2) ^ 2 := by
            have h_nat : d * (d - 1) ≤ (d + 2) ^ 2 := by
              calc d * (d - 1) ≤ d * d := Nat.mul_le_mul_left _ (Nat.sub_le d 1)
                _ ≤ (d + 2) ^ 2 := by nlinarith
            have h_cast : ((d * (d - 1) : ℕ) : ℝ) ≤ (((d + 2) ^ 2 : ℕ) : ℝ) :=
              Nat.cast_le.mpr h_nat
            have h_rhs : (((d + 2) ^ 2 : ℕ) : ℝ) = ((d : ℝ) + 2) ^ 2 := by
              push_cast; ring
            linarith
          have h_pow_split :
              (m / (m + 1)) ^ d *
                (1 + x / (m * (σ : ℝ) * prod_a r k u)) ^ (d - 2) ≤
              (m / (m + 1)) ^ 2 * qm ^ (d - 2) := by
            have hd_eq :
                (m / (m + 1)) ^ d =
                  (m / (m + 1)) ^ 2 * (m / (m + 1)) ^ (d - 2) := by
              rw [← pow_add, Nat.add_sub_cancel' hd]
            rw [hd_eq, mul_assoc, ← mul_pow]
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by positivity) h_base_le _) (by positivity)
          calc (1 / (2 * (m + 1) ^ 2)) * ((d + 1 : ℝ)) * (m / (m + 1)) ^ d *
                |∑ i ∈ Finset.Icc 2 d,
                  (-1 : ℝ) ^ i * (Nat.choose d i : ℝ) * (x / m) ^ i *
                    (1 / ((σ : ℝ) ^ i * (prod_a r k u) ^ i)) * B_2i i|
            _ ≤ (1 / (2 * (m + 1) ^ 2)) * ((d + 1 : ℝ)) * (m / (m + 1)) ^ d *
                  ((1 / 6 : ℝ) * ((d * (d - 1) : ℕ) / 2 : ℝ) *
                    (1 + x / (m * (σ : ℝ) * prod_a r k u)) ^ (d - 2) *
                    (x / (m * (σ : ℝ) * prod_a r k u)) ^ 2) := by
                gcongr
            _ = (1 / (2 * (m + 1) ^ 2)) * ((d + 1 : ℝ)) *
                  ((1 / 6 : ℝ) * ((d * (d - 1) : ℕ) / 2 : ℝ) *
                    ((m / (m + 1)) ^ d *
                      (1 + x / (m * (σ : ℝ) * prod_a r k u)) ^ (d - 2)) *
                    (x / (m * (σ : ℝ) * prod_a r k u)) ^ 2) := by ring
            _ ≤ (1 / (2 * (m + 1) ^ 2)) * ((d : ℝ) + 2) ^ 2 *
                  ((1 / 6 : ℝ) * ((d : ℝ) + 2) ^ 2 *
                    ((m / (m + 1)) ^ 2 * qm ^ (d - 2)) *
                    (x / (m * (σ : ℝ) * prod_a r k u)) ^ 2) := by
                gcongr
            _ = C * (((d : ℝ) + 2) ^ 4 * qm ^ (d - 2)) := by
                simp only [C]; ring
        · simp [C]
    _ = K3_unif m * (x / (m * (σ : ℝ) * prod_a r k u)) ^ 2 := by
        rw [tsum_mul_left]
        unfold K3_unif
        simp only [C, qm]
        ring

end Annexe_II_1_Partie_2_Estimations_2

/-!
## Bloc 3B.1a : Sommabilité universelle de `term3_ku` pour $0 < x < m$ (Pages 48–49)
-/

section Annexe_II_1_Partie_2_Summable_All

/-- Identité algébrique sur la somme binomiale alternée
    $\sum_{i=2}^d (-1)^i \binom{d}{i} u^i = (1 - u)^d - 1 + d u$. -/
lemma binom_alt_one_sub (u : ℝ) (d : ℕ) (hd : 2 ≤ d) :
    ∑ i ∈ Finset.Icc 2 d, (-1 : ℝ) ^ i * (Nat.choose d i : ℝ) * u ^ i =
      (1 - u) ^ d - 1 + (d : ℝ) * u := by
  have h_full := add_pow (-u) (1 : ℝ) d
  have h_range_split :
      ∑ i ∈ Finset.range (d + 1),
        (-u) ^ i * (1 : ℝ) ^ (d - i) * (Nat.choose d i : ℝ) =
      (-u) ^ 0 * (1 : ℝ) ^ d * (Nat.choose d 0 : ℝ) +
      (-u) ^ 1 * (1 : ℝ) ^ (d - 1) * (Nat.choose d 1 : ℝ) +
      ∑ i ∈ Finset.Icc 2 d,
        (-u) ^ i * (1 : ℝ) ^ (d - i) * (Nat.choose d i : ℝ) := by
    have h_eq_set : Finset.range (d + 1) =
        insert 0 (insert 1 (Finset.Icc 2 d)) := by
      ext i
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [h_eq_set, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    simp only [Nat.sub_zero]
    ring
  have h_sub_eq : -u + 1 = 1 - u := by ring
  rw [h_sub_eq] at h_full
  simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right,
    Nat.cast_one, pow_one, Nat.choose_one_right] at h_full h_range_split
  have h_term_eq : ∑ i ∈ Finset.Icc 2 d, (-u) ^ i * (Nat.choose d i : ℝ) =
      ∑ i ∈ Finset.Icc 2 d, (-1 : ℝ) ^ i * (Nat.choose d i : ℝ) * u ^ i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show -u = (-1 : ℝ) * u by ring, mul_pow]
    ring
  rw [← h_term_eq]
  have h_comm : (-u) * (d : ℝ) = -((d : ℝ) * u) := by ring
  linarith

/-- Majoration universelle de la somme interne de `term3_ku` pour tout $0 < x < m$
    et $\sigma A \ge 1$. -/
lemma abs_binom_sum_term3_unif_lt_m (σ : ℕ) (hσ : 1 ≤ σ) (m x A : ℝ)
    (hx : 0 < x) (hm : x < m) (hA1 : 1 ≤ A) (d : ℕ) (hd : 2 ≤ d) :
    |∑ i ∈ Finset.Icc 2 d,
      (-1 : ℝ) ^ i * (Nat.choose d i : ℝ) * (x / m) ^ i *
        (1 / ((σ : ℝ) ^ i * A ^ i)) * B_2i i| ≤ ((d : ℝ) + 2) / 6 := by
  have hm_pos : 0 < m := lt_trans hx hm
  have hA_pos : 0 < A := by linarith
  have hσ_pos : (0 : ℝ) < (σ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hσ1 : (1 : ℝ) ≤ (σ : ℝ) := Nat.one_le_cast.mpr hσ
  let y : ℝ := x / (m * (σ : ℝ) * A)
  have hy_pos : 0 < y := by positivity
  have hy_lt1 : y < 1 := by
    have h_den_gt : x < m * (σ : ℝ) * A := by
      have h1 : 1 ≤ (σ : ℝ) * A := by nlinarith
      nlinarith
    dsimp only [y]
    exact (div_lt_one (by positivity)).mpr h_den_gt
  have h_int_eq :
      ∑ i ∈ Finset.Icc 2 d,
        (-1 : ℝ) ^ i * (Nat.choose d i : ℝ) * (x / m) ^ i *
          (1 / ((σ : ℝ) ^ i * A ^ i)) * B_2i i =
      ∫ t in Set.Ioi (0 : ℝ),
        (B2_frac t / (1 + t) ^ 2) *
          (((1 - y / (1 + t)) ^ d - 1 + (d : ℝ) * (y / (1 + t)))) := by
    have h_term_int : ∀ i ∈ Finset.Icc 2 d,
        (-1 : ℝ) ^ i * (Nat.choose d i : ℝ) * (x / m) ^ i *
          (1 / ((σ : ℝ) ^ i * A ^ i)) * B_2i i =
        ∫ t in Set.Ioi (0 : ℝ),
          (B2_frac t / (1 + t) ^ 2) *
            ((-1 : ℝ) ^ i * (Nat.choose d i : ℝ) * (y / (1 + t)) ^ i) := by
      intro i _
      unfold B_2i
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      have ht_pos : 0 < 1 + t := by linarith [Set.mem_Ioi.mp ht]
      have h_pow_add : (1 + t) ^ (2 + i) = (1 + t) ^ 2 * (1 + t) ^ i :=
        pow_add (1 + t) 2 i
      rw [h_pow_add]
      dsimp only [y]
      simp only [div_pow, mul_pow]
      field_simp [ne_of_gt ht_pos, ne_of_gt hm_pos, ne_of_gt hσ_pos, ne_of_gt hA_pos]
    have h_int_finset : ∀ (s : Finset ℕ) (g : ℕ → ℝ → ℝ),
        (∀ i ∈ s, IntegrableOn (g i) (Set.Ioi 0)) →
        (∑ i ∈ s, ∫ t in Set.Ioi (0 : ℝ), g i t =
          ∫ t in Set.Ioi (0 : ℝ), ∑ i ∈ s, g i t) ∧
        IntegrableOn (fun t => ∑ i ∈ s, g i t) (Set.Ioi 0) := by
      intro s g hg
      classical
      induction s using Finset.induction_on with
      | empty =>
        simp [integrableOn_zero]
      | @insert a s ha ih =>
        obtain ⟨ih_eq, ih_int⟩ := ih (fun i hi => hg i (Finset.mem_insert_of_mem hi))
        have ha_int := hg a (Finset.mem_insert_self a s)
        refine ⟨?_, ?_⟩
        · rw [Finset.sum_insert ha, ih_eq, ← MeasureTheory.integral_add ha_int ih_int]
          refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
          rw [Finset.sum_insert ha]
        · refine (ha_int.add ih_int).congr_fun (fun t _ => ?_) measurableSet_Ioi
          rw [Finset.sum_insert ha]
          rfl
    rw [Finset.sum_congr rfl h_term_int]
    refine (h_int_finset _ _ ?_).1.trans ?_
    · intro i _
      obtain ⟨h_int_i, _⟩ := integrable_and_integral_one_add_rpow i
      have h_dom_i : IntegrableOn
          (fun t : ℝ => (1 / 6 : ℝ) * (1 + t) ^ (-(2 + (i : ℝ)))) (Set.Ioi 0) :=
        h_int_i.const_mul (1 / 6 : ℝ)
      have h_meas_i : AEStronglyMeasurable
          (fun t : ℝ => (B2_frac t / (1 + t) ^ 2) *
            ((-1 : ℝ) ^ i * (Nat.choose d i : ℝ) * (y / (1 + t)) ^ i))
          (volume.restrict (Set.Ioi 0)) := by
        refine Measurable.aestronglyMeasurable ?_
        have h1 : Measurable (fun t : ℝ => B2_frac t / (1 + t) ^ 2) :=
          B2_frac_measurable.div ((measurable_const.add measurable_id).pow_const 2)
        have h2 : Measurable (fun t : ℝ =>
            (-1 : ℝ) ^ i * (Nat.choose d i : ℝ) * (y / (1 + t)) ^ i) :=
          measurable_const.mul
            ((measurable_const.div (measurable_const.add measurable_id)).pow_const i)
        exact h1.mul h2
      let C_i : ℝ := (Nat.choose d i : ℝ) * y ^ i
      refine (h_dom_i.const_mul C_i).mono' h_meas_i ?_
      refine MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
      have ht_pos : 0 < 1 + t := by linarith [Set.mem_Ioi.mp ht]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_div,
        abs_of_pos (pow_pos ht_pos 2), abs_pow, abs_neg, abs_one, one_pow,
        one_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (d.choose i)),
        abs_pow, abs_of_nonneg (div_nonneg (le_of_lt hy_pos) (le_of_lt ht_pos))]
      have h_rpow :
          ((1 + t) ^ 2)⁻¹ * ((1 + t) ^ i)⁻¹ = (1 + t) ^ (-(2 + (i : ℝ))) := by
        rw [← mul_inv, ← pow_add, ← Real.rpow_natCast,
          ← Real.rpow_neg (le_of_lt ht_pos)]
        push_cast; rfl
      have hB2 := B2_frac_bound t
      dsimp only [C_i]
      rw [div_pow]
      calc |B2_frac t| / (1 + t) ^ 2 *
            ((Nat.choose d i : ℝ) * (y ^ i / (1 + t) ^ i))
        _ = (Nat.choose d i : ℝ) * y ^ i *
              (|B2_frac t| * (((1 + t) ^ 2)⁻¹ * ((1 + t) ^ i)⁻¹)) := by ring
        _ ≤ (Nat.choose d i : ℝ) * y ^ i *
              ((1 / 6 : ℝ) * (1 + t) ^ (-(2 + (i : ℝ)))) := by
            rw [h_rpow]
            gcongr
    · refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
      rw [← Finset.mul_sum, binom_alt_one_sub _ d hd]
  rw [h_int_eq]
  obtain ⟨h_int0, h_val0⟩ := integrable_and_integral_one_add_rpow 0
  have h_dom0 : IntegrableOn
      (fun t : ℝ => (((d : ℝ) + 2) / 6) * (1 + t) ^ (-(2 + ((0 : ℕ) : ℝ))))
      (Set.Ioi 0) :=
    h_int0.const_mul (((d : ℝ) + 2) / 6)
  have h_bound0 : ∀ t ∈ Set.Ioi (0 : ℝ),
      ‖(B2_frac t / (1 + t) ^ 2) *
        ((1 - y / (1 + t)) ^ d - 1 + (d : ℝ) * (y / (1 + t)))‖ ≤
      (((d : ℝ) + 2) / 6) * (1 + t) ^ (-(2 + ((0 : ℕ) : ℝ))) := by
    intro t ht
    have ht_mem : 0 < t := Set.mem_Ioi.mp ht
    have ht_pos : 0 < 1 + t := by linarith
    let u : ℝ := y / (1 + t)
    have hu_pos : 0 < u := by positivity
    have hu_lt1 : u < 1 := by
      dsimp only [u]
      rw [div_lt_one ht_pos]
      linarith
    have h_u_abs : |(1 - u) ^ d - 1 + (d : ℝ) * u| ≤ (d : ℝ) + 2 := by
      have h_1u_nonneg : 0 ≤ 1 - u := by linarith
      have h_1u_le1 : (1 - u) ^ d ≤ 1 := pow_le_one₀ h_1u_nonneg (by linarith)
      calc |(1 - u) ^ d - 1 + (d : ℝ) * u|
        _ ≤ |(1 - u) ^ d - 1| + |(d : ℝ) * u| := abs_add_le _ _
        _ ≤ (|(1 - u) ^ d| + |1|) + |(d : ℝ) * u| := by gcongr; exact abs_sub _ _
        _ = (1 - u) ^ d + 1 + (d : ℝ) * u := by
            rw [abs_of_nonneg (pow_nonneg h_1u_nonneg _), abs_one,
              abs_of_nonneg (by positivity)]
        _ ≤ 1 + 1 + (d : ℝ) * 1 := by
            have : (d : ℝ) * u ≤ (d : ℝ) * 1 :=
              mul_le_mul_of_nonneg_left (le_of_lt hu_lt1) (Nat.cast_nonneg d)
            linarith
        _ = (d : ℝ) + 2 := by ring
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (pow_pos ht_pos 2)]
    have h_rpow0 : ((1 + t) ^ 2)⁻¹ = (1 + t) ^ (-(2 + ((0 : ℕ) : ℝ))) := by
      rw [← Real.rpow_natCast, ← Real.rpow_neg (le_of_lt ht_pos)]
      congr 1
      norm_num
    have hB2 := B2_frac_bound t
    calc |B2_frac t| / (1 + t) ^ 2 * |(1 - u) ^ d - 1 + (d : ℝ) * u|
      _ ≤ (1 / 6 : ℝ) / (1 + t) ^ 2 * ((d : ℝ) + 2) := by gcongr
      _ = (((d : ℝ) + 2) / 6) * ((1 + t) ^ 2)⁻¹ := by ring
      _ = (((d : ℝ) + 2) / 6) * (1 + t) ^ (-(2 + ((0 : ℕ) : ℝ))) := by rw [h_rpow0]
  have h_meas0 : AEStronglyMeasurable
      (fun t : ℝ => ‖(B2_frac t / (1 + t) ^ 2) *
        ((1 - y / (1 + t)) ^ d - 1 + (d : ℝ) * (y / (1 + t)))‖)
      (volume.restrict (Set.Ioi 0)) := by
    refine Measurable.aestronglyMeasurable ?_
    have h1 : Measurable (fun t : ℝ => B2_frac t / (1 + t) ^ 2) :=
      B2_frac_measurable.div ((measurable_const.add measurable_id).pow_const 2)
    have h2 : Measurable (fun t : ℝ =>
        (1 - y / (1 + t)) ^ d - 1 + (d : ℝ) * (y / (1 + t))) := by
      have hu : Measurable (fun t : ℝ => y / (1 + t)) :=
        measurable_const.div (measurable_const.add measurable_id)
      exact (((measurable_const.sub hu).pow_const d).sub measurable_const).add
        (measurable_const.mul hu)
    exact (h1.mul h2).norm
  have h_bound_norm0 : ∀ t ∈ Set.Ioi (0 : ℝ),
      ‖‖(B2_frac t / (1 + t) ^ 2) *
        ((1 - y / (1 + t)) ^ d - 1 + (d : ℝ) * (y / (1 + t)))‖‖ ≤
      (((d : ℝ) + 2) / 6) * (1 + t) ^ (-(2 + ((0 : ℕ) : ℝ))) := by
    intro t ht; rw [norm_norm]; exact h_bound0 t ht
  calc |∫ t in Set.Ioi (0 : ℝ),
          (B2_frac t / (1 + t) ^ 2) *
            ((1 - y / (1 + t)) ^ d - 1 + (d : ℝ) * (y / (1 + t)))|
    _ ≤ ∫ t in Set.Ioi (0 : ℝ),
          ‖(B2_frac t / (1 + t) ^ 2) *
            ((1 - y / (1 + t)) ^ d - 1 + (d : ℝ) * (y / (1 + t)))‖ :=
        MeasureTheory.norm_integral_le_integral_norm _
    _ ≤ ∫ t in Set.Ioi (0 : ℝ),
          (((d : ℝ) + 2) / 6) * (1 + t) ^ (-(2 + ((0 : ℕ) : ℝ))) :=
        MeasureTheory.setIntegral_mono_on (h_dom0.mono' h_meas0
          (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioi h_bound_norm0))
          h_dom0 measurableSet_Ioi h_bound0
    _ = (((d : ℝ) + 2) / 6) *
          ∫ t in Set.Ioi (0 : ℝ), (1 + t) ^ (-(2 + ((0 : ℕ) : ℝ))) :=
        MeasureTheory.integral_const_mul _ _
    _ = ((d : ℝ) + 2) / 6 := by rw [h_val0]; norm_num

/-- Sommabilité universelle de `term3_ku` pour tout $u \in \text{MultiIdx}(r, k, w)$ et
    tout $0 < x < m$. -/
lemma summable_term3_ku_of_lt_m_all (r k : ℕ) {w : ℕ → ℕ} {u : MultiIdxType r k}
    (hu : u ∈ MultiIdx r k w) (σ : ℕ) (hσ : 1 ≤ σ) (m x : ℝ)
    (hx : 0 < x) (hm : x < m) :
    Summable (term3_ku r k u σ m x) := by
  have hm_pos : 0 < m := lt_trans hx hm
  have hm1_pos : 0 < m + 1 := by linarith
  have hA1 : 1 ≤ prod_a r k u := prod_a_ge_one hu
  let qm : ℝ := m / (m + 1)
  have hqm0 : 0 ≤ qm := by positivity
  have hqm1 : qm < 1 := (div_lt_one hm1_pos).mpr (by linarith)
  let C : ℝ := (1 / (2 * (m + 1) ^ 2)) * qm ^ 2 * (1 / 6 : ℝ)
  have h_dom : Summable
      (fun d : ℕ =>
        C * (if d ≥ 2 then ((d : ℝ) + 2) ^ 4 * qm ^ (d - 2) else 0)) :=
    (summable_poly_geom hqm0 hqm1).mul_left C
  refine Summable.of_norm_bounded h_dom fun d => ?_
  rw [Real.norm_eq_abs]
  unfold term3_ku
  split_ifs with hd
  · rw [abs_mul, abs_of_nonneg (by positivity)]
    have h2 :
        |∑ i ∈ Finset.Icc 2 d,
          (-1 : ℝ) ^ i * (Nat.choose d i : ℝ) * (x / m) ^ i *
            (1 / ((σ : ℝ) ^ i * (prod_a r k u) ^ i)) * B_2i i| ≤
        (1 / 6 : ℝ) * ((d : ℝ) + 2) ^ 2 := by
      have h2' :=
        abs_binom_sum_term3_unif_lt_m σ hσ m x (prod_a r k u) hx hm hA1 d hd
      have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
      nlinarith
    have h_d1_le : ((d + 1 : ℝ)) ≤ ((d : ℝ) + 2) ^ 2 := by
      have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
      nlinarith
    have h_pow_split : (m / (m + 1)) ^ d = qm ^ 2 * qm ^ (d - 2) := by
      rw [← pow_add, Nat.add_sub_cancel' hd]
    calc (1 / (2 * (m + 1) ^ 2)) * ((d + 1 : ℝ)) * (m / (m + 1)) ^ d *
          |∑ i ∈ Finset.Icc 2 d,
            (-1 : ℝ) ^ i * (Nat.choose d i : ℝ) * (x / m) ^ i *
              (1 / ((σ : ℝ) ^ i * (prod_a r k u) ^ i)) * B_2i i|
      _ ≤ (1 / (2 * (m + 1) ^ 2)) * ((d : ℝ) + 2) ^ 2 *
            (qm ^ 2 * qm ^ (d - 2)) * ((1 / 6 : ℝ) * ((d : ℝ) + 2) ^ 2) := by
          rw [h_pow_split]
          gcongr
      _ = C * (((d : ℝ) + 2) ^ 4 * qm ^ (d - 2)) := by
          simp only [C]; ring
  · simp [C]

end Annexe_II_1_Partie_2_Summable_All
/-!
## Bloc 3B.1b-1 : Troncature en $h$ et décomposition cœur / couronne pour `g_wr_wn_n_3` (Pages 48–50)
-/

section Annexe_II_1_Partie_2_Troncature

/-- Réécriture globale de `g_wr_wn_n_3 r h₀ n w` comme somme double de `S3_ku` pour $0 < x < m$. -/
lemma g_wr_wn_n_3_eq_sum_S3 (r h₀ n : ℕ) (w : ℕ → ℕ) (σ : ℕ) (hσ : 1 ≤ σ)
    (m x : ℝ) (hx : 0 < x) (hm : x < m) :
    g_wr_wn_n_3 r h₀ n w σ m x =
      ∑ h ∈ Finset.Icc h₀ n, ∑ u ∈ MultiIdx r h w,
        sign_multi r h u * S3_ku r h u σ m x := by
  rw [← tsum_term3_eq_g3, ← sum_sum_tsum_comm_on]
  · simp_rw [tsum_mul_left]
    rfl
  · intro h _ u hu
    exact (summable_term3_ku_of_lt_m_all r h hu σ hσ m x hx hm).mul_left _

/-- Constante $M_3(\sigma, m, x) = K_3(m) \cdot (x / (m \sigma))^2 \ge 0$. -/
def M3_const (σ : ℕ) (m x : ℝ) : ℝ :=
  K3_unif m * (x / (m * (σ : ℝ))) ^ 2

lemma M3_const_nonneg (σ : ℕ) {m : ℝ} (hm : 0 < m) (x : ℝ) :
    0 ≤ M3_const σ m x :=
  mul_nonneg (K3_unif_nonneg hm) (sq_nonneg _)

/-- Majoration d'une tranche $h \in [h_1, h_2]$ avec $h_1 \ge r + J_{2x}$. -/
lemma abs_g3_tail_h_le (r h₁ h₂ J : ℕ) (hh₁ : r + J ≤ h₁)
    (w : ℕ → ℕ) (σ : ℕ) (hσ : 1 ≤ σ) (m x : ℝ)
    (hx : 0 < x) (hm : x < m) (hJx : 2 * x ≤ (a 1) ^ J) :

    |g_wr_wn_n_3 r h₁ h₂ w σ m x| ≤
      (M3_const σ m x / (1 - C_a)) * C_a ^ (h₁ - r + 1) := by
  have hm_pos : 0 < m := lt_trans hx hm
  have hσ_pos : (0 : ℝ) < (σ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM3_nonneg : 0 ≤ M3_const σ m x := M3_const_nonneg σ hm_pos x
  have hCa_pos : 0 < C_a := C_a_pos
  have hCa_lt1 : C_a < 1 := C_a_lt_one
  have h1Ca_pos : 0 < 1 - C_a := by linarith
  have hA_ge : ∀ h ∈ Finset.Icc h₁ h₂, ∀ u ∈ MultiIdx r h w, 2 * x ≤ prod_a r h u := by
    intro h hh u hu
    have hh_ge : r + J ≤ h := le_trans hh₁ (Finset.mem_Icc.mp hh).1
    exact prod_a_ge_of_k_ge r h J hu hh_ge hJx
  rw [g_wr_wn_n_3_eq_sum_S3 r h₁ h₂ w σ hσ m x hx hm]
  have h_inner_bound : ∀ h ∈ Finset.Icc h₁ h₂,

      |∑ u ∈ MultiIdx r h w, sign_multi r h u * S3_ku r h u σ m x| ≤
        M3_const σ m x * C_a ^ (h - r + 1) := by
    intro h hh
    have hh_ge_r : r ≤ h := by have := (Finset.mem_Icc.mp hh).1; omega
    calc |∑ u ∈ MultiIdx r h w, sign_multi r h u * S3_ku r h u σ m x|
      _ ≤ ∑ u ∈ MultiIdx r h w, |sign_multi r h u * S3_ku r h u σ m x| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ u ∈ MultiIdx r h w, M3_const σ m x * (1 / (prod_a r h u) ^ 2) := by
          refine Finset.sum_le_sum fun u hu => ?_
          rw [abs_mul, abs_sign_multi, one_mul]
          have h_s3 := abs_S3_ku_le_K3 r h hu σ hσ m x hx hm (hA_ge h hh u hu)
          have h_sq_eq : (x / (m * (σ : ℝ) * prod_a r h u)) ^ 2 =
              (x / (m * (σ : ℝ))) ^ 2 * (1 / (prod_a r h u) ^ 2) := by
            have hA_ne : prod_a r h u ≠ 0 := ne_of_gt (prod_a_pos r h u)
            field_simp [ne_of_gt hm_pos, ne_of_gt hσ_pos, hA_ne]
          calc |S3_ku r h u σ m x|
            _ ≤ K3_unif m * (x / (m * (σ : ℝ) * prod_a r h u)) ^ 2 := h_s3
            _ = M3_const σ m x * (1 / (prod_a r h u) ^ 2) := by
                unfold M3_const; rw [h_sq_eq]; ring
      _ = M3_const σ m x * ∑ u ∈ MultiIdx r h w, 1 / (prod_a r h u) ^ 2 := by
          rw [← Finset.mul_sum]
      _ ≤ M3_const σ m x * C_a ^ (h - r + 1) :=
          mul_le_mul_of_nonneg_left (sum_MultiIdx_inv_prod_a_sq_le r h hh_ge_r w) hM3_nonneg
  have h_geom_sum : ∑ h ∈ Finset.Icc h₁ h₂, C_a ^ (h - r + 1) ≤
      C_a ^ (h₁ - r + 1) / (1 - C_a) := by
    by_cases hh12 : h₁ ≤ h₂
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hh12
      have h_bij : ∑ h ∈ Finset.Icc h₁ (h₁ + d), C_a ^ (h - r + 1) =
          C_a ^ (h₁ - r + 1) * ∑ j ∈ Finset.range (d + 1), C_a ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_nbij (fun h => h - h₁) ?_ ?_ ?_ ?_
        · intro h hh
          have := Finset.mem_Icc.mp hh
          exact Finset.mem_range.mpr (by omega)
        · intro a₁ ha₁ a₂ ha₂ h_eq
          dsimp only at h_eq
          have := (Finset.mem_Icc.mp ha₁).1
          have := (Finset.mem_Icc.mp ha₂).1
          omega
        · intro j hj
          have hj' := Finset.mem_range.mp hj
          refine ⟨h₁ + j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
          simp
        · intro h hh
          have hh_ge1 : h₁ ≤ h := (Finset.mem_Icc.mp hh).1
          have hh_ge_r : r ≤ h₁ := by omega
          have h_exp : h - r + 1 = (h₁ - r + 1) + (h - h₁) := by omega
          rw [h_exp, pow_add]
      rw [h_bij]
      have h_geo_le : ∑ j ∈ Finset.range (d + 1), C_a ^ j ≤ 1 / (1 - C_a) := by
        rw [geom_sum_eq (ne_of_lt hCa_lt1)]
        have h_num_le : 1 - C_a ^ (d + 1) ≤ 1 := by
          have : 0 ≤ C_a ^ (d + 1) := pow_nonneg (le_of_lt hCa_pos) _
          linarith
        have h_eq_div : (C_a ^ (d + 1) - 1) / (C_a - 1) =
            (1 - C_a ^ (d + 1)) / (1 - C_a) := by
          have : C_a - 1 ≠ 0 := by linarith
          have : 1 - C_a ≠ 0 := by linarith
          field_simp
          ring
        rw [h_eq_div]
        exact div_le_div_of_nonneg_right h_num_le (le_of_lt h1Ca_pos)
      calc C_a ^ (h₁ - r + 1) * ∑ j ∈ Finset.range (d + 1), C_a ^ j
        _ ≤ C_a ^ (h₁ - r + 1) * (1 / (1 - C_a)) :=
            mul_le_mul_of_nonneg_left h_geo_le (pow_nonneg (le_of_lt hCa_pos) _)
        _ = C_a ^ (h₁ - r + 1) / (1 - C_a) := by ring
    · have h_empty : Finset.Icc h₁ h₂ = ∅ := Finset.Icc_eq_empty hh12
      rw [h_empty, Finset.sum_empty]
      exact div_nonneg (pow_nonneg (le_of_lt hCa_pos) _) (le_of_lt h1Ca_pos)
  calc |∑ h ∈ Finset.Icc h₁ h₂, ∑ u ∈ MultiIdx r h w, sign_multi r h u * S3_ku r h u σ m x|
    _ ≤ ∑ h ∈ Finset.Icc h₁ h₂,

          |∑ u ∈ MultiIdx r h w, sign_multi r h u * S3_ku r h u σ m x| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ h ∈ Finset.Icc h₁ h₂, M3_const σ m x * C_a ^ (h - r + 1) :=
        Finset.sum_le_sum h_inner_bound
    _ = M3_const σ m x * ∑ h ∈ Finset.Icc h₁ h₂, C_a ^ (h - r + 1) := by
        rw [← Finset.mul_sum]
    _ ≤ M3_const σ m x * (C_a ^ (h₁ - r + 1) / (1 - C_a)) :=
        mul_le_mul_of_nonneg_left h_geom_sum hM3_nonneg
    _ = (M3_const σ m x / (1 - C_a)) * C_a ^ (h₁ - r + 1) := by ring

/-- Majoration de la couronne extérieure pour `S3_ku` lorsque $r \le h < N$. -/
lemma abs_sum_outer_g3_le (r h N W v₀ : ℕ) (hW : 1 ≤ W) (hv₀ : 1 ≤ v₀) (hvW : v₀ ≤ W)
    (hh : r ≤ h) (hhN : h < N) (w : ℕ → ℕ) (hw : ∀ i ∈ Finset.Icc r h, W ≤ w i)
    (σ : ℕ) (hσ : 1 ≤ σ) (m x : ℝ) (hx : 0 < x) (hm : x < m) (hvx : 2 * x ≤ a v₀) :

    |∑ u ∈ MultiIdxOuter r h W w, sign_multi r h u * S3_ku r h u σ m x| ≤
      M3_const σ m x * (N : ℝ) * tail_inv_a_sq W := by
  have hm_pos : 0 < m := lt_trans hx hm
  have hσ_pos : (0 : ℝ) < (σ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM3_nonneg : 0 ≤ M3_const σ m x := M3_const_nonneg σ hm_pos x
  have hCa_pos : 0 < C_a := C_a_pos
  have hCa_lt1 : C_a < 1 := C_a_lt_one
  have h_outer_mem : ∀ u ∈ MultiIdxOuter r h W w, u ∈ MultiIdx r h w :=
    fun u hu => (Finset.mem_filter.mp hu).1
  have hA_ge : ∀ u ∈ MultiIdxOuter r h W w, 2 * x ≤ prod_a r h u := by
    intro u hu
    obtain ⟨hu_m, j, hj, huj⟩ := Finset.mem_filter.mp hu
    exact prod_a_ge_of_coord_ge r h v₀ hv₀ hu_m j hj (le_trans hvW huj) hvx
  have h_term_le : ∀ u ∈ MultiIdxOuter r h W w,

      |sign_multi r h u * S3_ku r h u σ m x| ≤
        M3_const σ m x * (1 / (prod_a r h u) ^ 2) := by
    intro u hu
    rw [abs_mul, abs_sign_multi, one_mul]
    have h_s3 := abs_S3_ku_le_K3 r h (h_outer_mem u hu) σ hσ m x hx hm (hA_ge u hu)
    have h_sq_eq : (x / (m * (σ : ℝ) * prod_a r h u)) ^ 2 =
        (x / (m * (σ : ℝ))) ^ 2 * (1 / (prod_a r h u) ^ 2) := by
      have hA_ne : prod_a r h u ≠ 0 := ne_of_gt (prod_a_pos r h u)
      field_simp [ne_of_gt hm_pos, ne_of_gt hσ_pos, hA_ne]
    calc |S3_ku r h u σ m x|
      _ ≤ K3_unif m * (x / (m * (σ : ℝ) * prod_a r h u)) ^ 2 := h_s3
      _ = M3_const σ m x * (1 / (prod_a r h u) ^ 2) := by
          unfold M3_const; rw [h_sq_eq]; ring
  have hCa_pow_le1 : C_a ^ (h - r) ≤ 1 := pow_le_one₀ (le_of_lt hCa_pos) (le_of_lt hCa_lt1)
  have hh_le_N : ((h - r + 1 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (by omega)
  calc |∑ u ∈ MultiIdxOuter r h W w, sign_multi r h u * S3_ku r h u σ m x|
    _ ≤ ∑ u ∈ MultiIdxOuter r h W w, |sign_multi r h u * S3_ku r h u σ m x| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ u ∈ MultiIdxOuter r h W w, M3_const σ m x * (1 / (prod_a r h u) ^ 2) :=
        Finset.sum_le_sum h_term_le
    _ = M3_const σ m x * ∑ u ∈ MultiIdxOuter r h W w, 1 / (prod_a r h u) ^ 2 := by
        rw [← Finset.mul_sum]
    _ ≤ M3_const σ m x * (((h - r + 1 : ℕ) : ℝ) * C_a ^ (h - r) * tail_inv_a_sq W) :=
        mul_le_mul_of_nonneg_left (sum_MultiIdxOuter_inv_prod_a_sq_le r h W hW hh w hw) hM3_nonneg
    _ ≤ M3_const σ m x * ((N : ℝ) * 1 * tail_inv_a_sq W) := by
        have h_prod_le : ((h - r + 1 : ℕ) : ℝ) * C_a ^ (h - r) * tail_inv_a_sq W ≤
            (N : ℝ) * 1 * tail_inv_a_sq W := by
          have h1 : ((h - r + 1 : ℕ) : ℝ) * C_a ^ (h - r) ≤ (N : ℝ) * 1 :=
            mul_le_mul hh_le_N hCa_pow_le1 (pow_nonneg (le_of_lt hCa_pos) _) (Nat.cast_nonneg N)
          exact mul_le_mul_of_nonneg_right h1 (tail_inv_a_sq_nonneg W)
        exact mul_le_mul_of_nonneg_left h_prod_le hM3_nonneg
    _ = M3_const σ m x * (N : ℝ) * tail_inv_a_sq W := by ring

end Annexe_II_1_Partie_2_Troncature
/-!
## Bloc 3B.1b-2 : Théorème principal `annexe_II_1_partie_2` (Pages 48–50)
-/

section Annexe_II_1_Partie_2_Final

/-- Décomposition de `g_wr_wn_n_3 r r n w` en somme jusqu'à $N - 1$ plus la queue $h \in [N, n]$. -/
lemma g3_split_at_N (r N n : ℕ) (_hN : 1 ≤ N) (hrN : r ≤ N) (hNn : N ≤ n) (w : ℕ → ℕ)
    (σ : ℕ) (hσ : 1 ≤ σ) (m x : ℝ) (hx : 0 < x) (hm : x < m) :
    g_wr_wn_n_3 r r n w σ m x =
      g_wr_wn_n_3 r r (N - 1) w σ m x + g_wr_wn_n_3 r N n w σ m x := by
  rw [g_wr_wn_n_3_eq_sum_S3 r r n w σ hσ m x hx hm,
      g_wr_wn_n_3_eq_sum_S3 r r (N - 1) w σ hσ m x hx hm,
      g_wr_wn_n_3_eq_sum_S3 r N n w σ hσ m x hx hm]
  have h_icc_split : Finset.Icc r n = Finset.Icc r (N - 1) ∪ Finset.Icc N n := by
    ext h; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have h_disj : Disjoint (Finset.Icc r (N - 1)) (Finset.Icc N n) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_Icc] at hx1 hx2
    omega
  rw [h_icc_split, Finset.sum_union h_disj]

/-- Décomposition de la partie basse $h \in [r, N - 1]$ de `g_wr_wn_n_3` en cœur intérieur et couronne extérieure. -/
lemma g3_low_split_inner_outer (r N W : ℕ) (hW : 1 ≤ W) (w : ℕ → ℕ) (hw : ∀ i ≥ r, W ≤ w i)
    (σ : ℕ) (hσ : 1 ≤ σ) (m x : ℝ) (hx : 0 < x) (hm : x < m) :
    g_wr_wn_n_3 r r (N - 1) w σ m x =
      (∑ h ∈ Finset.Icc r (N - 1), ∑ u ∈ MultiIdxInner r h W,
        sign_multi r h u * S3_ku r h u σ m x) +
      (∑ h ∈ Finset.Icc r (N - 1), ∑ u ∈ MultiIdxOuter r h W w,
        sign_multi r h u * S3_ku r h u σ m x) := by
  rw [g_wr_wn_n_3_eq_sum_S3 r r (N - 1) w σ hσ m x hx hm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [add_comm, ← Finset.sum_filter_add_sum_filter_not (MultiIdx r h w)
    (fun u => ∃ (j : ℕ) (hj : j ∈ Finset.Icc r h), W ≤ u j hj)]
  congr 1
  rw [filter_not_outer_eq_inner r h W hW w (fun i hi => hw i (Finset.mem_Icc.mp hi).1)]

/-- **Annexe II.1 — Partie 2 (Pages 48–50)** :
    Pour tout $r \ge 1$, tout $\sigma \ge 1$ et tout $0 < x < m$, la suite multiple
    $(n, w) \mapsto g_{w_r,\dots,w_n,n,3}(\sigma, m, x)$ vérifie le critère de Cauchy
    uniforme et converge vers une limite $L_3(\sigma, m, x)$. -/
theorem annexe_II_1_partie_2 (r : ℕ) (_hr : 1 ≤ r) (σ : ℕ) (hσ : 1 ≤ σ) (m x : ℝ)
    (hx : 0 < x) (hm : x < m) :
    ∃ L₃ : ℝ, HasMultipleLimit r (fun n w => g_wr_wn_n_3 r r n w σ m x) L₃ := by
  refine exists_limit_of_isUniformlyCauchyMultiple ?_
  intro ε hε
  have hm_pos : 0 < m := lt_trans hx hm
  have hM3_nonneg : 0 ≤ M3_const σ m x := M3_const_nonneg σ hm_pos x
  have hCa_pos : 0 < C_a := C_a_pos
  have hCa_lt1 : C_a < 1 := C_a_lt_one
  have h1Ca_pos : 0 < 1 - C_a := by linarith
  obtain ⟨J, v₀, hv₀_odd, hJx_lt, hvx_lt⟩ := exists_thresholds (2 * x) (by linarith)
  have hJx : 2 * x ≤ (a 1) ^ J := le_of_lt hJx_lt
  have hvx : 2 * x ≤ a v₀ := le_of_lt hvx_lt
  have hv₀_pos : 1 ≤ v₀ := by obtain ⟨k, rfl⟩ := hv₀_odd; omega
  let C_tail_h : ℝ := M3_const σ m x / (1 - C_a)
  have h_lim_h : Tendsto (fun d : ℕ => C_tail_h * C_a ^ (d + 1)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun d : ℕ => C_a ^ (d + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt hCa_pos) hCa_lt1).comp
        (tendsto_add_atTop_nat 1)
    simpa using h0.const_mul C_tail_h
  rw [Metric.tendsto_atTop] at h_lim_h
  obtain ⟨D₀, hD₀⟩ := h_lim_h (ε / 4) (by linarith)
  let N : ℕ := r + max J D₀
  have hN_ge_rJ : r + J ≤ N := by omega
  have hN_ge_r : r ≤ N := by omega
  have hN_pos : 1 ≤ N := by omega
  let C_tail_w : ℝ := M3_const σ m x * ((N : ℝ) ^ 2)
  have hC_tail_w_nonneg : 0 ≤ C_tail_w := mul_nonneg hM3_nonneg (sq_nonneg _)
  have h_lim_w : Tendsto (fun W : ℕ => C_tail_w * tail_inv_a_sq W) atTop (𝓝 0) := by
    simpa using tendsto_tail_inv_a_sq.const_mul C_tail_w
  rw [Metric.tendsto_atTop] at h_lim_w
  obtain ⟨W₀, hW₀⟩ := h_lim_w (ε / 4) (by linarith)
  let W : ℕ := max (max v₀ 1) W₀
  have hW_ge_1 : 1 ≤ W := le_trans (le_max_right _ _) (le_max_left _ _)
  have hW_ge_v₀ : v₀ ≤ W := le_trans (le_max_left _ _) (le_max_left _ _)
  refine ⟨N, W, fun n₁ hn₁ n₂ hn₂ w₁ w₂ hw₁ hw₂ => ?_⟩
  dsimp only
  have h_tail_h_bound : ∀ (n : ℕ) (_hn : N ≤ n) (w : ℕ → ℕ),

      |g_wr_wn_n_3 r N n w σ m x| < ε / 4 := by
    intro n _hn w
    have h_le := abs_g3_tail_h_le r N n J hN_ge_rJ w σ hσ m x hx hm hJx
    have hD_ge : D₀ ≤ N - r := by omega
    have h_dist := hD₀ (N - r) hD_ge
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg (div_nonneg hM3_nonneg (le_of_lt h1Ca_pos))
        (pow_nonneg (le_of_lt hCa_pos) _))] at h_dist
    exact lt_of_le_of_lt h_le h_dist
  have h_outer_bound : ∀ (w : ℕ → ℕ), (∀ i ≥ r, W ≤ w i) →
      |∑ h ∈ Finset.Icc r (N - 1), ∑ u ∈ MultiIdxOuter r h W w,
        sign_multi r h u * S3_ku r h u σ m x| < ε / 4 := by
    intro w hw
    have h_card_le : ((Finset.Icc r (N - 1)).card : ℝ) ≤ (N : ℝ) := by
      have : (Finset.Icc r (N - 1)).card ≤ N := by rw [Nat.card_Icc]; omega
      exact Nat.cast_le.mpr this
    have h_sum_le : |∑ h ∈ Finset.Icc r (N - 1), ∑ u ∈ MultiIdxOuter r h W w,
        sign_multi r h u * S3_ku r h u σ m x| ≤
        C_tail_w * tail_inv_a_sq W := by
      calc |∑ h ∈ Finset.Icc r (N - 1), ∑ u ∈ MultiIdxOuter r h W w,
            sign_multi r h u * S3_ku r h u σ m x|
        _ ≤ ∑ h ∈ Finset.Icc r (N - 1),

              |∑ u ∈ MultiIdxOuter r h W w, sign_multi r h u * S3_ku r h u σ m x| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _h ∈ Finset.Icc r (N - 1), M3_const σ m x * (N : ℝ) * tail_inv_a_sq W := by
            refine Finset.sum_le_sum fun h hh => ?_
            obtain ⟨hhr, hhN1⟩ := Finset.mem_Icc.mp hh
            exact abs_sum_outer_g3_le r h N W v₀ hW_ge_1 hv₀_pos hW_ge_v₀ hhr (by omega) w
              (fun i hi => hw i (Finset.mem_Icc.mp hi).1) σ hσ m x hx hm hvx
        _ = ((Finset.Icc r (N - 1)).card : ℝ) *
              (M3_const σ m x * (N : ℝ) * tail_inv_a_sq W) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (N : ℝ) * (M3_const σ m x * (N : ℝ) * tail_inv_a_sq W) :=
            mul_le_mul_of_nonneg_right h_card_le
              (mul_nonneg (mul_nonneg hM3_nonneg (Nat.cast_nonneg N)) (tail_inv_a_sq_nonneg W))
        _ = C_tail_w * tail_inv_a_sq W := by
            dsimp only [C_tail_w]; ring
    have hW_ge : W₀ ≤ W := le_max_right _ _
    have h_dist := hW₀ W hW_ge
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg hC_tail_w_nonneg (tail_inv_a_sq_nonneg W))] at h_dist
    exact lt_of_le_of_lt h_sum_le h_dist
  rw [g3_split_at_N r N n₁ hN_pos hN_ge_r hn₁ w₁ σ hσ m x hx hm,
      g3_split_at_N r N n₂ hN_pos hN_ge_r hn₂ w₂ σ hσ m x hx hm,
      g3_low_split_inner_outer r N W hW_ge_1 w₁ hw₁ σ hσ m x hx hm,
      g3_low_split_inner_outer r N W hW_ge_1 w₂ hw₂ σ hσ m x hx hm]
  have h_rearrange :
      ((∑ h ∈ Finset.Icc r (N - 1), ∑ u ∈ MultiIdxInner r h W,
          sign_multi r h u * S3_ku r h u σ m x) +
        (∑ h ∈ Finset.Icc r (N - 1), ∑ u ∈ MultiIdxOuter r h W w₁,
          sign_multi r h u * S3_ku r h u σ m x) +
        g_wr_wn_n_3 r N n₁ w₁ σ m x) -
      ((∑ h ∈ Finset.Icc r (N - 1), ∑ u ∈ MultiIdxInner r h W,
          sign_multi r h u * S3_ku r h u σ m x) +
        (∑ h ∈ Finset.Icc r (N - 1), ∑ u ∈ MultiIdxOuter r h W w₂,
          sign_multi r h u * S3_ku r h u σ m x) +
        g_wr_wn_n_3 r N n₂ w₂ σ m x) =
      (∑ h ∈ Finset.Icc r (N - 1), ∑ u ∈ MultiIdxOuter r h W w₁,
        sign_multi r h u * S3_ku r h u σ m x) -
      (∑ h ∈ Finset.Icc r (N - 1), ∑ u ∈ MultiIdxOuter r h W w₂,
        sign_multi r h u * S3_ku r h u σ m x) +
      g_wr_wn_n_3 r N n₁ w₁ σ m x -
      g_wr_wn_n_3 r N n₂ w₂ σ m x := by ring
  rw [h_rearrange]
  have b1 := h_outer_bound w₁ hw₁
  have b2 := h_outer_bound w₂ hw₂
  have b3 := h_tail_h_bound n₁ hn₁ w₁
  have b4 := h_tail_h_bound n₂ hn₂ w₂
  calc |(∑ h ∈ Finset.Icc r (N - 1), ∑ u ∈ MultiIdxOuter r h W w₁,
          sign_multi r h u * S3_ku r h u σ m x) -
        (∑ h ∈ Finset.Icc r (N - 1), ∑ u ∈ MultiIdxOuter r h W w₂,
          sign_multi r h u * S3_ku r h u σ m x) +
        g_wr_wn_n_3 r N n₁ w₁ σ m x -
        g_wr_wn_n_3 r N n₂ w₂ σ m x|
    _ ≤ |(∑ h ∈ Finset.Icc r (N - 1), ∑ u ∈ MultiIdxOuter r h W w₁,
          sign_multi r h u * S3_ku r h u σ m x) -
        (∑ h ∈ Finset.Icc r (N - 1), ∑ u ∈ MultiIdxOuter r h W w₂,
          sign_multi r h u * S3_ku r h u σ m x) +
        g_wr_wn_n_3 r N n₁ w₁ σ m x| +

        |g_wr_wn_n_3 r N n₂ w₂ σ m x| := abs_sub _ _
    _ ≤ (|(∑ h ∈ Finset.Icc r (N - 1), ∑ u ∈ MultiIdxOuter r h W w₁,
          sign_multi r h u * S3_ku r h u σ m x) -
        (∑ h ∈ Finset.Icc r (N - 1), ∑ u ∈ MultiIdxOuter r h W w₂,
          sign_multi r h u * S3_ku r h u σ m x)| +

        |g_wr_wn_n_3 r N n₁ w₁ σ m x|) +
        |g_wr_wn_n_3 r N n₂ w₂ σ m x| := by
        gcongr; exact abs_add_le _ _
    _ ≤ ((|∑ h ∈ Finset.Icc r (N - 1), ∑ u ∈ MultiIdxOuter r h W w₁,
          sign_multi r h u * S3_ku r h u σ m x| +
        |∑ h ∈ Finset.Icc r (N - 1), ∑ u ∈ MultiIdxOuter r h W w₂,
          sign_multi r h u * S3_ku r h u σ m x|) +

        |g_wr_wn_n_3 r N n₁ w₁ σ m x|) +
        |g_wr_wn_n_3 r N n₂ w₂ σ m x| := by
        gcongr; exact abs_sub _ _
    _ < ((ε / 4 + ε / 4) + ε / 4) + ε / 4 := by linarith
    _ = ε := by ring

end Annexe_II_1_Partie_2_Final
/-!
## Bloc 3B.2 : Synthèse globale — Démonstration du Lemme II.1 (Section II.1, page 7)
-/

section Lemme_II_1_Final

/-- Décomposition globale de `g_wr_wn_n r k₀ n w x` restreinte aux domaines sommés. -/
lemma decomposition_g_wr_wn_n_on (r k₀ n : ℕ) (w : ℕ → ℕ) (m x : ℝ)
    (hx : 0 < x) (hm : x < m)
    (h_summ2 : ∀ k ∈ Finset.Icc k₀ n, ∀ u ∈ MultiIdx r k w,
      ∀ σ ∈ SigmaSet, ∀ cp ∈ CouplesCP, Summable (term2_ku r k u σ cp m x))
    (h_summ3 : ∀ k ∈ Finset.Icc k₀ n, ∀ u ∈ MultiIdx r k w,
      ∀ σ ∈ SigmaSet, Summable (term3_ku r k u σ m x)) :
    g_wr_wn_n r k₀ n w x =
      ∑ σ ∈ SigmaSet, sign_sigma σ *
        (∑ cp ∈ CouplesCP, tau cp * g_wr_wn_n_2 r k₀ n w σ cp.1 cp.2 m x) -
      ∑ σ ∈ SigmaSet, sign_sigma σ * g_wr_wn_n_3 r k₀ n w σ m x := by
  unfold g_wr_wn_n
  simp_rw [decomposition_term_ku r _ _ m x hx hm, Finset.sum_sub_distrib]
  congr 1
  · rw [sum_sum_sum_comm SigmaSet r k₀ n w]
    refine Finset.sum_congr rfl fun σ hσ => ?_
    rw [mul_sum_sum r k₀ n w (sign_sigma σ)]
    congr 1
    rw [sum_sum_sum_comm CouplesCP r k₀ n w]
    refine Finset.sum_congr rfl fun cp hcp => ?_
    rw [mul_sum_sum r k₀ n w (tau cp)]
    congr 1
    rw [sum_sum_tsum_comm_on r k₀ n w
      (fun k u t => sign_multi r k u * term2_ku r k u σ cp m x t)
      (fun k hk u hu => (h_summ2 k hk u hu σ hσ cp hcp).mul_left _)]
    exact tsum_term2_eq_g2 r k₀ n w σ cp m x
  · rw [sum_sum_sum_comm SigmaSet r k₀ n w]
    refine Finset.sum_congr rfl fun σ hσ => ?_
    rw [mul_sum_sum r k₀ n w (sign_sigma σ)]
    congr 1
    rw [sum_sum_tsum_comm_on r k₀ n w
      (fun k u d => sign_multi r k u * term3_ku r k u σ m x d)
      (fun k hk u hu => (h_summ3 k hk u hu σ hσ).mul_left _)]
    exact tsum_term3_eq_g3 r k₀ n w σ m x

/-- Additivité de `HasMultipleLimit` sur une somme finie `Finset`. -/
lemma hasMultipleLimit_finset_sum {ι : Type*} (s : Finset ι) (r : ℕ)
    (F : ι → ℕ → (ℕ → ℕ) → ℝ) (L : ι → ℝ)
    (hF : ∀ i ∈ s, HasMultipleLimit r (F i) (L i)) :
    HasMultipleLimit r (fun n w => ∑ i ∈ s, F i n w) (∑ i ∈ s, L i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro ε hε
    exact ⟨0, 0, fun _ _ _ _ => by simpa using hε⟩
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact hasMultipleLimit_add
      (hF a (Finset.mem_insert_self a s))
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

/-- **Lemme II.1 (Page 7)** :
    Pour tout $r \ge 1$ et tout $x > 0$, la suite multiple
    $(n, w) \mapsto g_{w_r,\dots,w_n,n}(x) = H_{w_r,\dots,w_n,n}[S](x)$ admet une limite finie
    $g(x)$ lorsque $n \to \infty$ et $w_h \to \infty$ ($h \ge r$). -/
theorem lemme_II_1 (r : ℕ) (hr : 1 ≤ r) (x : ℝ) (hx : 0 < x) :
    ∃ L : ℝ, HasMultipleLimit r (fun n w => g_wr_wn_n r r n w x) L := by
  let m : ℝ := x + 1
  have hm : x < m := by dsimp [m]; linarith
  have hσ_pos : ∀ σ ∈ SigmaSet, 1 ≤ σ := by
    intro σ hσ
    simp only [SigmaSet, Finset.mem_insert, Finset.mem_singleton] at hσ
    omega
  have hcp_c : ∀ cp ∈ CouplesCP, cp.1 ∈ ({0, -1, -2} : Finset ℤ) := by
    intro cp hcp
    simp only [CouplesCP, Finset.mem_insert, Finset.mem_singleton] at hcp
    rcases hcp with rfl | rfl | rfl <;> decide
  have h_ex2 : ∀ σ ∈ SigmaSet, ∀ cp ∈ CouplesCP,
      ∃ L₂ : ℝ, HasMultipleLimit r (fun n w => g_wr_wn_n_2 r r n w σ cp.1 cp.2 m x) L₂ :=
    fun σ hσ cp hcp => annexe_II_1_partie_1 r hr σ (hσ_pos σ hσ) cp (hcp_c cp hcp) m x hx hm
  have h_ex3 : ∀ σ ∈ SigmaSet,
      ∃ L₃ : ℝ, HasMultipleLimit r (fun n w => g_wr_wn_n_3 r r n w σ m x) L₃ :=
    fun σ hσ => annexe_II_1_partie_2 r hr σ (hσ_pos σ hσ) m x hx hm
  choose L₂ hL₂ using h_ex2
  choose L₃ hL₃ using h_ex3
  let L : ℝ :=
    (∑ σ ∈ SigmaSet.attach, sign_sigma σ.val *
      ∑ cp ∈ CouplesCP.attach, tau cp.val * L₂ σ.val σ.property cp.val cp.property) +
    (-1 : ℝ) * (∑ σ ∈ SigmaSet.attach, sign_sigma σ.val * L₃ σ.val σ.property)
  refine ⟨L, ?_⟩
  have h_eq_fn : (fun n w => g_wr_wn_n r r n w x) =
      (fun n w =>
        (∑ σ ∈ SigmaSet.attach, sign_sigma σ.val *
          ∑ cp ∈ CouplesCP.attach, tau cp.val *
            g_wr_wn_n_2 r r n w σ.val cp.val.1 cp.val.2 m x) +
        (-1 : ℝ) * (∑ σ ∈ SigmaSet.attach, sign_sigma σ.val *
          g_wr_wn_n_3 r r n w σ.val m x)) := by
    ext n w
    rw [decomposition_g_wr_wn_n_on r r n w m x hx hm
      (fun k _ u hu σ hσ cp hcp =>
        summable_term2_ku_of_lt_m r k hu σ (hσ_pos σ hσ) cp (hcp_c cp hcp) m x hx hm)
      (fun k _ u hu σ hσ =>
        summable_term3_ku_of_lt_m_all r k hu σ (hσ_pos σ hσ) m x hx hm)]
    rw [← Finset.sum_attach SigmaSet, ← Finset.sum_attach SigmaSet]
    have h_att_cp : ∀ σ : ℕ,
        ∑ cp ∈ CouplesCP, tau cp * g_wr_wn_n_2 r r n w σ cp.1 cp.2 m x =
        ∑ cp ∈ CouplesCP.attach, tau cp.val *
          g_wr_wn_n_2 r r n w σ cp.val.1 cp.val.2 m x :=
      fun σ => (Finset.sum_attach CouplesCP
        (fun cp => tau cp * g_wr_wn_n_2 r r n w σ cp.1 cp.2 m x)).symm
    simp_rw [h_att_cp]
    ring
  have h_part2 : HasMultipleLimit r
      (fun n w => ∑ σ ∈ SigmaSet.attach, sign_sigma σ.val *
        ∑ cp ∈ CouplesCP.attach, tau cp.val *
          g_wr_wn_n_2 r r n w σ.val cp.val.1 cp.val.2 m x)
      (∑ σ ∈ SigmaSet.attach, sign_sigma σ.val *
        ∑ cp ∈ CouplesCP.attach, tau cp.val * L₂ σ.val σ.property cp.val cp.property) := by
    refine hasMultipleLimit_finset_sum SigmaSet.attach r _ _ fun σ _ => ?_
    refine hasMultipleLimit_smul (sign_sigma σ.val) ?_
    refine hasMultipleLimit_finset_sum CouplesCP.attach r _ _ fun cp _ => ?_
    exact hasMultipleLimit_smul (tau cp.val) (hL₂ σ.val σ.property cp.val cp.property)
  have h_part3 : HasMultipleLimit r
      (fun n w => (-1 : ℝ) * ∑ σ ∈ SigmaSet.attach, sign_sigma σ.val *
        g_wr_wn_n_3 r r n w σ.val m x)
      ((-1 : ℝ) * ∑ σ ∈ SigmaSet.attach, sign_sigma σ.val * L₃ σ.val σ.property) := by
    refine hasMultipleLimit_smul (-1 : ℝ) ?_
    refine hasMultipleLimit_finset_sum SigmaSet.attach r _ _ fun σ _ => ?_
    exact hasMultipleLimit_smul (sign_sigma σ.val) (hL₃ σ.val σ.property)
  rw [h_eq_fn]
  exact hasMultipleLimit_add h_part2 h_part3

end Lemme_II_1_Final
end
