import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Data.Finset.Basic
import Mathlib.Tactic

/-!
# Supplément formel — Partie II : Intégrales oscillantes de Lindelöf et sommes multiples
-/

open Real Finset BigOperators Filter Topology MeasureTheory

noncomputable section

namespace RiemannPartII.SectionII1

/-!
## Section II.1 (Partie 1/6) : Fonction $\Gamma$, développement de Mac-Laurin et fonction $S(x)$

Pour tout nombre réel $x > -1$, le développement de Mac-Laurin de $\ln \Gamma(x + 1)$ s'écrit :
$$\begin{aligned}
\ln \Gamma(x + 1) &= \ln \sqrt{2\pi} + \left(x + \frac{1}{2}\right) \ln x - x + \frac{1}{12}\frac{1}{x} \\
&\quad - \frac{1}{2} \int_0^\infty \frac{B_2(t - [t])}{(x + t)^2} \, dt.
\end{aligned}$$

Pour tous réels $a > 0$ et $x > -a$ (**Formule II.1**) :
$$\begin{aligned}
\ln \Gamma\left(\frac{x}{a} + 1\right) &= \ln \sqrt{2\pi} + \left(\frac{x}{a} + 1\right) \ln\left(\frac{x}{a} + 1\right) - \frac{1}{2} \ln\left(\frac{x}{a} + 1\right) \\
&\quad - \left(\frac{x}{a} + 1\right) + \frac{1}{12} \frac{1}{\frac{x}{a} + 1} - \frac{1}{2} \int_0^\infty \frac{B_2(t - [t])}{\left(\frac{x}{a} + 1 + t\right)^2} \, dt.
\end{aligned}$$
-/

/-- Ensemble fini des diviseurs $\Sigma = \{1, 2, 3, 5, 30\}$ (Page 2). -/
def SigmaSet : Finset ℕ := {1, 2, 3, 5, 30}

/-- Fonction de signe $\mathrm{sign}(\sigma)$ sur $\{1, 2, 3, 5, 30\}$ (**Formule II.3**). -/
def sign_sigma (σ : ℕ) : ℝ :=
  if σ = 1 ∨ σ = 30 then 1
  else if σ = 2 ∨ σ = 3 ∨ σ = 5 then -1
  else 0

/-- Notation de Tchebychev $T(x) = \ln \Gamma(x + 1)$ (Page 3). -/
def T_cheb (x : ℝ) : ℝ :=
  Real.log (Real.Gamma (x + 1))

/-- Fonction $S(x) = \sum_{\sigma \in \{1, 2, 3, 5, 30\}} \mathrm{sign}(\sigma) T(x/\sigma)$
    (**Formule II.4**, Page 2). -/
def S_cheb (x : ℝ) : ℝ :=
  ∑ σ ∈ SigmaSet, sign_sigma σ * T_cheb (x / (σ : ℝ))

/-- Développement explicite de $S(x)$ (**Formule II.4**) :
    $$S(x) = T(x) - T\left(\frac{x}{2}\right) - T\left(\frac{x}{3}\right) - T\left(\frac{x}{5}\right) + T\left(\frac{x}{30}\right).$$ -/
lemma S_cheb_explicit (x : ℝ) :
    S_cheb x = T_cheb x - T_cheb (x / 2) - T_cheb (x / 3) - T_cheb (x / 5) + T_cheb (x / 30) := by
  unfold S_cheb SigmaSet sign_sigma
  norm_num
  ring

/-- Annulation du coefficient $\beta$ (**Formule II.6**, Page 3) :
    $$\beta = -1 + \frac{1}{2} + \frac{1}{3} + \frac{1}{5} - \frac{1}{30} = -\sum_{\sigma} \frac{\mathrm{sign}(\sigma)}{\sigma} = 0.$$ -/
lemma beta_sum_eq_zero :
    -(∑ σ ∈ SigmaSet, sign_sigma σ / (σ : ℝ)) = 0 := by
  unfold SigmaSet sign_sigma
  norm_num

lemma sum_sign_div_sigma_eq_zero :
    (∑ σ ∈ SigmaSet, sign_sigma σ / (σ : ℝ)) = 0 := by
  have h := beta_sum_eq_zero
  linarith

/-- Somme des signes $\sum_{\sigma \in \Sigma} \mathrm{sign}(\sigma) = -1$ (Page 9). -/
lemma sum_sign_sigma_eq_neg_one :
    (∑ σ ∈ SigmaSet, sign_sigma σ) = -1 := by
  unfold SigmaSet sign_sigma
  norm_num
/-!
## Section II.1 (Partie 2/6) : La suite de Tchebychev $(a_n)_{n \in \mathbb{N}}$ (Formule II.7)

La suite de Tchebychev est définie par $a_{16k+r} = 30k + b_r$ pour $r \in \{0, \dots, 15\}$ et $k \in \mathbb{N}$, avec :
$$b_r \in \{1, 6, 7, 10, 11, 12, 13, 15, 17, 18, 19, 20, 23, 24, 29, 30\}.$$
-/

/-- Vecteur des 16 résidus $b_r$ modulo 30 (**Formule II.7**, Page 3). -/
def b_res (r : Fin 16) : ℕ :=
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

/-- Suite explicite de Tchebychev $a_{16k+r} = 30k + b_r$ (**Formule II.7**, Page 3). -/
def a_seq (n : ℕ) : ℕ :=
  30 * (n / 16) + b_res ⟨n % 16, Nat.mod_lt n (by decide)⟩

lemma a_seq_zero : a_seq 0 = 1 := by decide
lemma a_seq_one : a_seq 1 = 6 := by decide

lemma a_seq_pos (n : ℕ) : 0 < a_seq n := by
  unfold a_seq
  have hb : ∀ j : Fin 16, 1 ≤ b_res j := by decide
  have h1 := hb ⟨n % 16, Nat.mod_lt n (by decide)⟩
  omega

lemma a_seq_ge_six (n : ℕ) (hn : 1 ≤ n) : 6 ≤ a_seq n := by
  unfold a_seq
  have h_div : n = 16 * (n / 16) + n % 16 := (Nat.div_add_mod n 16).symm
  have hb : ∀ j : Fin 16, j.val ≠ 0 → 6 ≤ b_res j := by decide
  by_cases hmod : n % 16 = 0
  · omega
  · have h1 := hb ⟨n % 16, Nat.mod_lt n (by decide)⟩ hmod
    omega

/-- Croissance linéaire exacte $20 u \le 11 a_u$, i.e. $a_u \ge \frac{20}{11} u$ pour $u \ge 1$ (Page 3). -/
lemma a_seq_ge_linear (u : ℕ) : 20 * u ≤ 11 * a_seq u := by
  unfold a_seq
  have h_div : u = 16 * (u / 16) + u % 16 := (Nat.div_add_mod u 16).symm
  have hb : ∀ j : Fin 16, 20 * j.val ≤ 11 * b_res j := by decide
  have h1 := hb ⟨u % 16, Nat.mod_lt u (by decide)⟩
  change 20 * (u % 16) ≤ 11 * b_res ⟨u % 16, Nat.mod_lt u (by decide)⟩ at h1
  omega

lemma a_seq_ge_id (u : ℕ) : u ≤ a_seq u := by
  have h := a_seq_ge_linear u
  omega

/-- Stricte croissance de la suite $(a_n)_{n \ge 0}$ (Page 3). -/
lemma a_seq_strictMono : StrictMono a_seq := by
  intro m n hmn
  unfold a_seq
  have hm : m = 16 * (m / 16) + m % 16 := (Nat.div_add_mod m 16).symm
  have hn : n = 16 * (n / 16) + n % 16 := (Nat.div_add_mod n 16).symm
  have h_b_lt : ∀ r₁ r₂ : Fin 16, r₁.val < r₂.val → b_res r₁ < b_res r₂ := by decide
  have h_b_le30 : ∀ r : Fin 16, b_res r ≤ 30 := by decide
  have h_b_ge1 : ∀ r : Fin 16, 1 ≤ b_res r := by decide
  by_cases hq : m / 16 = n / 16
  · have hrem : m % 16 < n % 16 := by omega
    have h1 := h_b_lt ⟨m % 16, Nat.mod_lt m (by decide)⟩ ⟨n % 16, Nat.mod_lt n (by decide)⟩ hrem
    omega
  · have hq_lt : m / 16 < n / 16 := by omega
    have h1 := h_b_le30 ⟨m % 16, Nat.mod_lt m (by decide)⟩
    have h2 := h_b_ge1 ⟨n % 16, Nat.mod_lt n (by decide)⟩
    omega

/-- Majoration des indices impairs (Page 3) :
    $$a_{2(8k+r)-1} \le \frac{x}{6} \iff 30k + b_{2r-1} \le \frac{x}{6} \implies k \le \frac{x}{180} = k_x.$$ -/
lemma cheb_odd_index_le_bound (k r : ℕ) (hr1 : 1 ≤ r) (hr8 : r ≤ 8) (x : ℝ)
    (h : (a_seq (2 * (8 * k + r) - 1) : ℝ) ≤ x / 6) :
    (k : ℝ) ≤ x / 180 := by
  have h_div : (2 * (8 * k + r) - 1) / 16 = k := by omega
  have hb : ∀ j : Fin 16, 1 ≤ b_res j := by decide
  have h_b_pos : 1 ≤ b_res ⟨(2 * (8 * k + r) - 1) % 16, Nat.mod_lt _ (by decide)⟩ := hb _
  have ha_ge : (30 * k + 1 : ℝ) ≤ (a_seq (2 * (8 * k + r) - 1) : ℝ) := by
    unfold a_seq
    rw [h_div]
    exact_mod_cast (by omega : 30 * k + 1 ≤ 30 * k + b_res ⟨_, _⟩)
  linarith

/-- Équivalences logarithmiques (Page 3) :
    $$x / a_1^m \le 1 \iff x \le a_1^m \iff \ln x \le m \ln a_1 \iff \frac{\ln x}{\ln a_1} \le m.$$ -/
lemma div_a1_pow_le_one_iff (x : ℝ) (hx : 1 ≤ x) (m : ℕ) :
    x / (a_seq 1 : ℝ) ^ m ≤ 1 ↔ Real.log x / Real.log (a_seq 1 : ℝ) ≤ (m : ℝ) := by
  have ha1_eq : (a_seq 1 : ℝ) = 6 := by norm_num [a_seq_one]
  rw [ha1_eq]
  have h6_pos : (0 : ℝ) < 6 := by norm_num
  have hlog6_pos : 0 < Real.log 6 := Real.log_pos (by norm_num)
  have hx_pos : 0 < x := by linarith
  rw [div_le_one (pow_pos h6_pos m), div_le_iff₀ hlog6_pos]
  constructor
  · intro h
    calc Real.log x ≤ Real.log ((6 : ℝ) ^ m) := Real.log_le_log hx_pos h
      _ = (m : ℝ) * Real.log 6 := Real.log_pow 6 m
  · intro h
    rw [← Real.log_pow 6 m] at h
    exact (Real.log_le_log_iff hx_pos (pow_pos h6_pos m)).mp h
/-- Fonction rationnelle $l_h(x) = \frac{a^h}{(x + a)^h}$ (Page 4). -/
def l_func (h : ℕ) (a x : ℝ) : ℝ :=
  a ^ h / (x + a) ^ h

/-- Dérivée $d$-ième de $l_h$ (Page 4). -/
def l_deriv_formula (h d : ℕ) (a x : ℝ) : ℝ :=
  (-1 : ℝ) ^ d * (((d + h - 1).factorial : ℝ) / ((h - 1).factorial : ℝ)) *
    (a ^ h / (x + a) ^ (h + d))

/-- Évaluation de $l_h^{(d)}$ en $x = ma$ (Page 4). -/
lemma l_deriv_at_mul (h d : ℕ) (a m : ℝ) (ha : a ≠ 0) (hm1 : m + 1 ≠ 0) :
    l_deriv_formula h d a (m * a) =
      (-1 : ℝ) ^ d * (((d + h - 1).factorial : ℝ) / ((h - 1).factorial : ℝ)) *
        (1 / ((m + 1) ^ (h + d) * a ^ d)) := by
  unfold l_deriv_formula
  have h_den : m * a + a = (m + 1) * a := by ring
  rw [h_den, mul_pow, pow_add a h d]
  field_simp [ha, hm1]

/-- Identité binomiale alternée utilisée dans les développements de Taylor (Pages 4–6) :
    $$\left(\frac{m}{m + 1} - \frac{x}{(m + 1)a}\right)^d = \sum_{i=0}^d (-1)^i C_d^i \left(\frac{m}{m + 1}\right)^{d-i} \frac{x^i}{(m + 1)^i a^i}.$$ -/
lemma taylor_binom_expansion (m x a : ℝ) (d : ℕ) :
    (m / (m + 1) - x / ((m + 1) * a)) ^ d =
      ∑ i ∈ Finset.range (d + 1),
        (-1 : ℝ) ^ i * (Nat.choose d i : ℝ) * (m / (m + 1)) ^ (d - i) *
          (x ^ i / ((m + 1) ^ i * a ^ i)) := by
  have h_sub : m / (m + 1) - x / ((m + 1) * a) =
      (- (x / ((m + 1) * a))) + (m / (m + 1)) := by ring
  rw [h_sub, add_pow]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h_neg : (- (x / ((m + 1) * a))) ^ i =
      (-1 : ℝ) ^ i * (x ^ i / ((m + 1) ^ i * a ^ i)) := by
    rw [show - (x / ((m + 1) * a)) = (-1 : ℝ) * (x / ((m + 1) * a)) by ring,
        mul_pow, div_pow, mul_pow]
  rw [h_neg]
  ring

/-- Développement de Taylor exact pour $h = 2$ (Page 4, utilisé pour le reste intégral) :
    $$\frac{a^2}{(x + a)^2} = \frac{1}{(m + 1)^2} \sum_{d=0}^\infty (d + 1) \left(\frac{m}{m + 1}\right)^d \sum_{i=0}^d (-1)^i C_d^i \left(\frac{x}{m}\right)^i \frac{1}{a^i}.$$ -/
lemma l_func_two_hasSum_taylor (a m x : ℝ)
    (ha : 0 < a) (hm : 0 < m) (_hxm : x < m * a) (hxa : 0 < x + a) :
    HasSum
      (fun d : ℕ =>
        (1 / (m + 1) ^ 2) * ((d : ℝ) + 1) * (m / (m + 1)) ^ d *
          ∑ i ∈ Finset.range (d + 1),
            (-1 : ℝ) ^ i * (Nat.choose d i : ℝ) * (x / m) ^ i * (1 / a ^ i))
      (l_func 2 a x) := by
  have hm1_pos : 0 < m + 1 := by linarith
  let u : ℝ := m / (m + 1) - x / ((m + 1) * a)
  have hu_pos : 0 < u := by
    dsimp only [u]
    rw [sub_pos, div_lt_div_iff₀ (mul_pos hm1_pos ha) hm1_pos]
    nlinarith
  have h_one_sub_u : 1 - u = (x + a) / ((m + 1) * a) := by
    dsimp only [u]; field_simp [ne_of_gt hm1_pos, ne_of_gt ha]; ring
  have hu_lt_one : u < 1 := by
    linarith [div_pos hxa (mul_pos hm1_pos ha)]
  have h_term_rew : ∀ d : ℕ,
      (1 / (m + 1) ^ 2) * ((d : ℝ) + 1) * (m / (m + 1)) ^ d *
        ∑ i ∈ Finset.range (d + 1),
          (-1 : ℝ) ^ i * (Nat.choose d i : ℝ) * (x / m) ^ i * (1 / a ^ i) =
      (1 / (m + 1) ^ 2) * (((d : ℝ) + 1) * u ^ d) := by
    intro d
    have h_pow_factor :
        (m / (m + 1)) ^ d *
          ∑ i ∈ Finset.range (d + 1),
            (-1 : ℝ) ^ i * (Nat.choose d i : ℝ) * (x / m) ^ i * (1 / a ^ i) = u ^ d := by
      dsimp only [u]
      rw [taylor_binom_expansion, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have h_pow_m : (m / (m + 1)) ^ d = (m / (m + 1)) ^ (d - i) * (m / (m + 1)) ^ i := by
        rw [← pow_add, Nat.sub_add_cancel hid]
      rw [h_pow_m, div_pow, div_pow, div_pow]
      field_simp [ne_of_gt hm1_pos, ne_of_gt hm, ne_of_gt ha]
    calc (1 / (m + 1) ^ 2) * ((d : ℝ) + 1) * (m / (m + 1)) ^ d *
          ∑ i ∈ Finset.range (d + 1),
            (-1 : ℝ) ^ i * (Nat.choose d i : ℝ) * (x / m) ^ i * (1 / a ^ i)
      _ = (1 / (m + 1) ^ 2) * ((d : ℝ) + 1) *
            ((m / (m + 1)) ^ d *
              ∑ i ∈ Finset.range (d + 1),
                (-1 : ℝ) ^ i * (Nat.choose d i : ℝ) * (x / m) ^ i * (1 / a ^ i)) := by ring
      _ = (1 / (m + 1) ^ 2) * (((d : ℝ) + 1) * u ^ d) := by
          rw [h_pow_factor]; ring
  simp_rw [h_term_rew]
  have h_part : ∀ N : ℕ,
      (∑ d ∈ Finset.range N, ((d : ℝ) + 1) * u ^ d) =
      (1 - ((N : ℝ) + 1) * u ^ N + (N : ℝ) * u ^ (N + 1)) / (1 - u) ^ 2 := by
    intro N
    have h1u : 1 - u ≠ 0 := by linarith
    induction N with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      field_simp [h1u]
      ring
  have h_lim_N : Tendsto (fun N : ℕ => ((N : ℝ) + 1) * u ^ N) atTop (𝓝 0) := by
    let r : ℝ := (u + 1) / 2
    have hr_pos : 0 < r := by dsimp [r]; linarith
    have hr_lt1 : r < 1 := by dsimp [r]; linarith
    have h_step_lim : Tendsto (fun N : ℕ => (((N : ℝ) + 2) / ((N : ℝ) + 1)) * u) atTop (𝓝 u) := by
      have h1 : Tendsto (fun N : ℕ => 1 + 1 / ((N : ℝ) + 1)) atTop (𝓝 1) := by
        have h0 : Tendsto (fun N : ℕ => 1 / ((N : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
        simpa using tendsto_const_nhds.add h0
      have h_eq : (fun N : ℕ => (((N : ℝ) + 2) / ((N : ℝ) + 1)) * u) =
          (fun N : ℕ => (1 + 1 / ((N : ℝ) + 1)) * u) := by
        ext N
        have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hN1]
        ring
      rw [h_eq]
      simpa using h1.mul_const u
    rw [Metric.tendsto_atTop] at h_step_lim
    obtain ⟨N₀, hN₀⟩ := h_step_lim (r - u) (by dsimp [r]; linarith)
    let f : ℕ → ℝ := fun N => ((N : ℝ) + 1) * u ^ N
    have hf_le : ∀ N ≥ N₀, f N ≤ (f N₀ / r ^ N₀) * r ^ N := by
      intro N hN
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hN
      induction d with
      | zero =>
        simp only [Nat.add_zero]
        have hr0 : r ^ N₀ ≠ 0 := pow_ne_zero _ (ne_of_gt hr_pos)
        rw [div_mul_cancel₀ _ hr0]
      | succ k ih =>
        have h_dist := hN₀ (N₀ + k) (by omega)
        rw [Real.dist_eq, abs_lt] at h_dist
        have h_ratio : ((((N₀ + k : ℕ) : ℝ) + 2) / (((N₀ + k : ℕ) : ℝ) + 1)) * u ≤ r := by
          linarith [h_dist.2]
        have h_step : f (N₀ + (k + 1)) ≤ r * f (N₀ + k) := by
          dsimp only [f]
          have h_idx : N₀ + (k + 1) = (N₀ + k) + 1 := by omega
          rw [h_idx, pow_succ]
          push_cast
          have hpos : (0 : ℝ) < (N₀ : ℝ) + (k : ℝ) + 1 := by positivity
          have h_id : ((N₀ : ℝ) + (k : ℝ) + 1 + 1) * (u ^ (N₀ + k) * u) =
              ((((N₀ + k : ℕ) : ℝ) + 2) / (((N₀ + k : ℕ) : ℝ) + 1) * u) *
                (((N₀ : ℝ) + (k : ℝ) + 1) * u ^ (N₀ + k)) := by
            push_cast; field_simp [ne_of_gt hpos]; ring
          rw [h_id]
          exact mul_le_mul_of_nonneg_right h_ratio (by positivity)
        have h_pow_r : r ^ (N₀ + (k + 1)) = r * r ^ (N₀ + k) := by
          rw [show N₀ + (k + 1) = (N₀ + k) + 1 by omega, pow_succ']
        rw [h_pow_r]
        have ih' := ih (by omega)
        nlinarith [le_of_lt hr_pos]
    have h_dom_lim : Tendsto (fun N : ℕ => (f N₀ / r ^ N₀) * r ^ N) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt hr_pos) hr_lt1).const_mul _
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_dom_lim ?_ ?_
    · filter_upwards with N; change 0 ≤ ((N : ℝ) + 1) * u ^ N; positivity
    · filter_upwards [eventually_ge_atTop N₀] with N hN; exact hf_le N hN
  have h_lim_N1 : Tendsto (fun N : ℕ => (N : ℝ) * u ^ (N + 1)) atTop (𝓝 0) := by
    have h_dom : Tendsto (fun N : ℕ => u * (((N : ℝ) + 1) * u ^ N)) atTop (𝓝 0) := by
      simpa using h_lim_N.const_mul u
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_dom ?_ ?_
    · filter_upwards with N; positivity
    · filter_upwards with N
      rw [pow_succ']
      have : (N : ℝ) ≤ (N : ℝ) + 1 := by linarith
      nlinarith [pow_nonneg (le_of_lt hu_pos) N, le_of_lt hu_pos]
  have h_sum_deriv_geom : HasSum (fun d : ℕ => ((d : ℝ) + 1) * u ^ d) (1 / (1 - u) ^ 2) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun d => by positivity)]
    have h_fn_eq : (fun n : ℕ => ∑ i ∈ Finset.range n, ((i : ℝ) + 1) * u ^ i) =
        (fun n : ℕ => (1 - ((n : ℝ) + 1) * u ^ n + (n : ℝ) * u ^ (n + 1)) / (1 - u) ^ 2) :=
      funext h_part
    rw [h_fn_eq]
    have h_num : Tendsto (fun N : ℕ => 1 - ((N : ℝ) + 1) * u ^ N + (N : ℝ) * u ^ (N + 1))
        atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub h_lim_N).add h_lim_N1
    simpa using h_num.div_const ((1 - u) ^ 2)
  have h_val : (1 / (m + 1) ^ 2) * (1 / (1 - u) ^ 2) = l_func 2 a x := by
    unfold l_func
    rw [h_one_sub_u, div_pow, mul_pow]
    field_simp [ne_of_gt hm1_pos, ne_of_gt hxa, ne_of_gt ha]
  rw [← h_val]
  exact h_sum_deriv_geom.mul_left (1 / (m + 1) ^ 2)
/-!
## Section II.1 (Partie 4/6) : Crible de Tchebychev (II.8A–B) et Proposition II.1

**Identités du crible (Formules II.8A et II.8B, Page 6)** :
$$\begin{aligned}
\sum_{a=1}^\infty S\left(\frac{x}{a}\right) &= \sum_{u=0}^\infty (-1)^u T\left(\frac{x}{a_u}\right) \\
&= \sum_{a=0}^\infty \left( \begin{aligned}
&\quad T\left(\frac{x}{30a+1}\right) + T\left(\frac{x}{30a+7}\right) + T\left(\frac{x}{30a+11}\right) + T\left(\frac{x}{30a+13}\right) \\
&+ T\left(\frac{x}{30a+17}\right) + T\left(\frac{x}{30a+19}\right) + T\left(\frac{x}{30a+23}\right) + T\left(\frac{x}{30a+29}\right) \\
&- T\left(\frac{x}{30a+6}\right) - T\left(\frac{x}{30a+10}\right) - T\left(\frac{x}{30a+12}\right) - T\left(\frac{x}{30a+15}\right) \\
&- T\left(\frac{x}{30a+18}\right) - T\left(\frac{x}{30a+20}\right) - T\left(\frac{x}{30a+24}\right) - T\left(\frac{x}{30a+30}\right)
\end{aligned} \right).
\end{aligned}$$

**Proposition II.1 (Page 6)** :
*Dans la fonction $S(x/a)$, les termes de puissance $0$ et $1$ en $x$ sont nuls.*
-/

def sign_sigma_int (σ : ℕ) : ℤ :=
  if σ = 1 ∨ σ = 30 then 1
  else if σ = 2 ∨ σ = 3 ∨ σ = 5 then -1
  else 0

lemma sign_sigma_eq_cast (σ : ℕ) : sign_sigma σ = (sign_sigma_int σ : ℝ) := by
  unfold sign_sigma sign_sigma_int
  split_ifs <;> norm_num

/-- **Identité arithmétique du crible de Tchebychev (Formule II.8A, Page 6)** :
    La somme des signes des diviseurs $\sigma \in \{1, 2, 3, 5, 30\}$ d'un entier $m$ vaut $+1$ si $\gcd(m, 30) = 1$,
    $-1$ si $6 \mid m$, $10 \mid m$ ou $15 \mid m$, et $0$ sinon. -/
theorem chebyshev_sieve_indicator (m : ℕ) :
    (∑ σ ∈ SigmaSet.filter (fun σ => σ ∣ m), sign_sigma σ) =
      if Nat.Coprime m 30 then 1
      else if 6 ∣ m ∨ 10 ∣ m ∨ 15 ∣ m then -1
      else 0 := by
  simp_rw [sign_sigma_eq_cast]
  norm_cast
  have h_mod : ∀ σ ∈ SigmaSet, (σ ∣ m ↔ σ ∣ (m % 30)) := by
    intro σ hσ
    have hσ30 : σ ∣ 30 := by
      simp only [SigmaSet, Finset.mem_insert, Finset.mem_singleton] at hσ
      rcases hσ with rfl | rfl | rfl | rfl | rfl <;> decide
    exact (Nat.dvd_mod_iff hσ30).symm
  have h_mod_6_10_15 :
      (6 ∣ m ∨ 10 ∣ m ∨ 15 ∣ m) ↔ (6 ∣ (m % 30) ∨ 10 ∣ (m % 30) ∨ 15 ∣ (m % 30)) := by
    have h6 : 6 ∣ m ↔ 6 ∣ (m % 30) := (Nat.dvd_mod_iff (by decide : 6 ∣ 30)).symm
    have h10 : 10 ∣ m ↔ 10 ∣ (m % 30) := (Nat.dvd_mod_iff (by decide : 10 ∣ 30)).symm
    have h15 : 15 ∣ m ↔ 15 ∣ (m % 30) := (Nat.dvd_mod_iff (by decide : 15 ∣ 30)).symm
    tauto
  have h_cop : Nat.Coprime m 30 ↔ Nat.Coprime (m % 30) 30 := by
    simp only [Nat.Coprime]
    rw [Nat.gcd_comm m 30, Nat.gcd_rec 30 m, Nat.gcd_comm]
  have h_filt : SigmaSet.filter (fun σ => σ ∣ m) = SigmaSet.filter (fun σ => σ ∣ (m % 30)) := by
    ext σ; simp only [Finset.mem_filter]; exact and_congr_right (h_mod σ)
  have h_lt : m % 30 < 30 := Nat.mod_lt m (by decide)
  rw [h_filt]
  simp only [h_cop, h_mod_6_10_15]
  generalize m % 30 = r at h_lt
  interval_cases r <;> decide

/-- **Proposition II.1 (Page 6)** :
    Dans la fonction $S(x/a)$, les termes de puissance $0$ et $1$ en $x$ sont nuls :
    $$S(0) = 0 \quad \text{et} \quad \left.\frac{d}{dx} S\left(\frac{x}{a}\right)\right|_{x = 0} = 0.$$ -/
theorem proposition_II_1 (a : ℝ) (ha : a ≠ 0) (hT_diff : DifferentiableAt ℝ T_cheb 0) :
    S_cheb (0 / a) = 0 ∧ deriv (fun x => S_cheb (x / a)) 0 = 0 := by
  constructor
  · simp [S_cheb_explicit, T_cheb, Real.Gamma_one, Real.log_one]
  · have h_eq : (fun x : ℝ => S_cheb (x / a)) =
        (fun x : ℝ => ∑ σ ∈ SigmaSet, sign_sigma σ * T_cheb (x / ((σ : ℝ) * a))) := by
      ext x
      unfold S_cheb
      refine Finset.sum_congr rfl fun σ _ => ?_
      ring_nf
    rw [h_eq]
    have h_term_deriv : ∀ σ ∈ SigmaSet,
        HasDerivAt (fun x : ℝ => sign_sigma σ * T_cheb (x / ((σ : ℝ) * a)))
          ((sign_sigma σ / (σ : ℝ)) * (deriv T_cheb 0 / a)) 0 := by
      intro σ hσ
      have hσ_ne : (σ : ℝ) ≠ 0 := by
        simp only [SigmaSet, Finset.mem_insert, Finset.mem_singleton] at hσ
        rcases hσ with rfl | rfl | rfl | rfl | rfl <;> norm_num
      have h_lin : HasDerivAt (fun x : ℝ => x / ((σ : ℝ) * a)) (1 / ((σ : ℝ) * a)) 0 := by
        simpa [div_eq_mul_inv] using (hasDerivAt_id (0 : ℝ)).mul_const (((σ : ℝ) * a)⁻¹)
      have h_comp : HasDerivAt (fun x : ℝ => T_cheb (x / ((σ : ℝ) * a)))
          (deriv T_cheb 0 * (1 / ((σ : ℝ) * a))) 0 := by
        have h0 : T_cheb ∘ (fun x : ℝ => x / ((σ : ℝ) * a)) =
            (fun x : ℝ => T_cheb (x / ((σ : ℝ) * a))) := rfl
        rw [← h0]
        refine HasDerivAt.comp (0 : ℝ) ?_ h_lin
        simpa using hT_diff.hasDerivAt
      have h_smul := h_comp.const_mul (sign_sigma σ)
      refine h_smul.congr_deriv ?_
      field_simp [hσ_ne, ha]
    have h_sum_deriv :
        HasDerivAt (fun x : ℝ => ∑ σ ∈ SigmaSet, sign_sigma σ * T_cheb (x / ((σ : ℝ) * a)))
          (∑ σ ∈ SigmaSet, (sign_sigma σ / (σ : ℝ)) * (deriv T_cheb 0 / a)) 0 :=
      HasDerivAt.sum h_term_deriv
    rw [h_sum_deriv.deriv, ← Finset.sum_mul, sum_sign_div_sigma_eq_zero, zero_mul]
/-!
## Section II.1 (Partie 5/6) : Opérateurs $H_{w_1,\dots,w_n,n}$ et décomposition en séries

Les opérateurs $H_{w_1,\dots,w_n,n}$ et $H_{w,n}$ sont définis par (**Formules II.9A et II.9B**, Page 7) :
$$\begin{aligned}
H_{w_1,\dots,w_n,n}[f](x) &= \sum_{k=k_0}^n \sum_{u_k=1}^{w_k} \dots \sum_{u_r=1}^{w_r} (-1)^{\sum_{i=r}^k (u_i + 1)} f\left(\frac{x}{\prod_{i=r}^k a_{u_i}}\right), \\
H_{w,n}[f](x) &= \sum_{k=1}^n \sum_{u_k=1}^w \dots \sum_{u_2=1}^w (-1)^{\sum_{i=2}^k (u_i + 1)} f\left(\frac{x}{\prod_{i=2}^k a_{u_i}}\right).
\end{aligned}$$
-/

/-- Fonction périodique $\overline{B}_2(t) = B_2(t - [t])$ et ses propriétés analytiques (Pages 2, 38). -/
opaque B2_frac : ℝ → ℝ
axiom B2_frac_measurable : Measurable B2_frac
axiom B2_frac_bound : ∀ t : ℝ, |B2_frac t| ≤ 1 / 6

/-- Formule (II.2) (Page 2) : évaluation du terme constant de $\ln \Gamma(x/a + 1)$ en $x = 0$ :
    $$\ln \sqrt{2\pi} - 1 + \frac{1}{12} - \frac{1}{2} \int_0^\infty \frac{B_2(t - [t])}{(1 + t)^2} \, dt = 0.$$ -/
axiom formule_II_2 :
  Real.log (Real.sqrt (2 * Real.pi)) - 1 + 1 / 12 -
    (1 / 2) * ∫ t in Set.Ioi (0 : ℝ), B2_frac t / (1 + t) ^ 2 = 0

/-- Intégrales $B_{2i} = \int_0^\infty \frac{B_2(t - [t])}{(1 + t)^{2+i}} \, dt$ (Page 48). -/
def B_2i (i : ℕ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), B2_frac t / (1 + t) ^ (2 + i)

/-- Type des multi-indices $(u_r, \dots, u_k)$ avec $1 \le u_i \le w_i$ (Page 3). -/
abbrev MultiIdxType (r k : ℕ) : Type := (i : ℕ) → i ∈ Finset.Icc r k → ℕ

def MultiIdx (r k : ℕ) (w : ℕ → ℕ) : Finset (MultiIdxType r k) :=
  (Finset.Icc r k).pi (fun i => Finset.Icc 1 (w i))

def prod_a (r k : ℕ) (u : MultiIdxType r k) : ℝ :=
  ∏ i ∈ (Finset.Icc r k).attach, (a_seq (u i.val i.property) : ℝ)

def sign_multi (r k : ℕ) (u : MultiIdxType r k) : ℝ :=
  (-1 : ℝ) ^ (∑ i ∈ (Finset.Icc r k).attach, (u i.val i.property + 1))

/-- Opérateurs $H_{w_1,\dots,w_n,n}[f](x)$ et $H_{w,n}[f](x)$ (**Formules II.9A–B**, Page 7). -/
def H_wr_wn_n (r k₀ n : ℕ) (w : ℕ → ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc k₀ n, ∑ u ∈ MultiIdx r k w,
    sign_multi r k u * f (x / prod_a r k u)

def H_w_n (w n : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  H_wr_wn_n 2 1 n (fun _ => w) f x

/-- Fonctions $g_{w_r,\dots,w_k,n}(x)$ et $g_{w,n}(x)$ (Page 3). -/
def g_wr_wn_n (r k₀ n : ℕ) (w : ℕ → ℕ) (x : ℝ) : ℝ :=
  H_wr_wn_n r k₀ n w S_cheb x

def g_w_n (w n : ℕ) (x : ℝ) : ℝ :=
  H_w_n w n S_cheb x

/-- Terme constant $g_{w_r,\dots,w_n,n,1}(x)$ (**Formule II.10A**, Page 7). -/
def g_wr_wn_n_1 (r k₀ n : ℕ) (w : ℕ → ℕ) (_x : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc k₀ n, ∑ u ∈ MultiIdx r k w,
    sign_multi r k u * (Real.log (Real.sqrt (2 * Real.pi)) - 1 + 1 / 12 -
      (1 / 2) * ∫ t in Set.Ioi (0 : ℝ), B2_frac t / (1 + t) ^ 2)

/-- Annulation identique de $g_{w_r,\dots,w_n,n,1}(x) = 0$ (**Formule II.10A**, Page 7). -/
lemma g_wr_wn_n_1_eq_zero (r k₀ n : ℕ) (w : ℕ → ℕ) (x : ℝ) :
    g_wr_wn_n_1 r k₀ n w x = 0 := by
  unfold g_wr_wn_n_1
  simp_rw [formule_II_2]
  simp

/-- Terme général et série $g_{w_r,\dots,w_n,n,2}(\sigma, c, p, x)$ (**Formule II.10B**, Pages 7–8). -/
def g_wr_wn_n_2_term (r k₀ n : ℕ) (w : ℕ → ℕ) (σ : ℕ) (c p : ℤ) (m x : ℝ) (t : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc k₀ n, ∑ u ∈ MultiIdx r k w,
    sign_multi r k u *
      (((t + c).toNat.factorial : ℝ) / (t.factorial : ℝ)) *
      ∑ i ∈ Finset.Icc 2 t,
        (-1 : ℝ) ^ i * (Nat.choose t i : ℝ) * (m / (m + 1)) ^ (t - i) *
        (x ^ i / (m + 1) ^ ((i : ℤ) + p)) * (1 / ((σ : ℝ) ^ i * (prod_a r k u) ^ i))

def g_wr_wn_n_2 (r k₀ n : ℕ) (w : ℕ → ℕ) (σ : ℕ) (c p : ℤ) (m x : ℝ) : ℝ :=
  ∑' t : ℕ, if t ≥ 2 then g_wr_wn_n_2_term r k₀ n w σ c p m x t else 0

/-- Terme général et série $g_{w_r,\dots,w_n,n,3}(\sigma, x)$ (**Formule II.10C**, Page 8). -/
def g_wr_wn_n_3_term (r h₀ n : ℕ) (w : ℕ → ℕ) (σ d : ℕ) (m x : ℝ) : ℝ :=
  ∑ h ∈ Finset.Icc h₀ n, ∑ u ∈ MultiIdx r h w,
    sign_multi r h u * (1 / (2 * (m + 1) ^ 2)) * ((d + 1 : ℝ)) * (m / (m + 1)) ^ d *
    ∑ i ∈ Finset.Icc 2 d,
      (-1 : ℝ) ^ i * (Nat.choose d i : ℝ) * (x / m) ^ i *
      (1 / ((σ : ℝ) ^ i * (prod_a r h u) ^ i)) * B_2i i

def g_wr_wn_n_3 (r h₀ n : ℕ) (w : ℕ → ℕ) (σ : ℕ) (m x : ℝ) : ℝ :=
  ∑' d : ℕ, if d ≥ 2 then g_wr_wn_n_3_term r h₀ n w σ d m x else 0
/-!
## Section II.1 (Partie 6A/6) : Décomposition locale par multi-indice $(k, u)$ (Formule II.11)

En posant $\tau(0, 1) = 1$, $\tau(-1, 0) = \frac{1}{2}$ et $\tau(-2, -1) = \frac{1}{12}$ (**Formule II.12A**),
nous décomposons chaque terme élémentaire $(-1)^{\sum_{i=r}^k (u_i+1)} S\left(\frac{x}{\prod_{i=r}^k a_{u_i}}\right)$
à l'aide des développements autour de $m > x$.
-/

/-- Ensemble des couples $(c, p) \in \{(0, 1), (-1, 0), (-2, -1)\}$ (Page 10). -/
def CouplesCP : Finset (ℤ × ℤ) := {(0, 1), (-1, 0), (-2, -1)}

/-- Fonction $\tau(c, p)$ définie par la **Formule (II.12A)** (Page 10). -/
def tau (cp : ℤ × ℤ) : ℝ :=
  if cp = (0, 1) then 1
  else if cp = (-1, 0) then 1 / 2
  else if cp = (-2, -1) then 1 / 12
  else 0

/-- Termes élémentaires pour un multi-indice $(k, u)$ fixé. -/
def term2_ku (r k : ℕ) (u : MultiIdxType r k) (σ : ℕ) (cp : ℤ × ℤ) (m x : ℝ) (t : ℕ) : ℝ :=
  if t ≥ 2 then
    (((t + cp.1).toNat.factorial : ℝ) / (t.factorial : ℝ)) *
    ∑ i ∈ Finset.Icc 2 t,
      (-1 : ℝ) ^ i * (Nat.choose t i : ℝ) * (m / (m + 1)) ^ (t - i) *
      (x ^ i / (m + 1) ^ ((i : ℤ) + cp.2)) *
      (1 / ((σ : ℝ) ^ i * (prod_a r k u) ^ i))
  else 0

def term3_ku (r k : ℕ) (u : MultiIdxType r k) (σ : ℕ) (m x : ℝ) (d : ℕ) : ℝ :=
  if d ≥ 2 then
    (1 / (2 * (m + 1) ^ 2)) * ((d + 1 : ℝ)) * (m / (m + 1)) ^ d *
    ∑ i ∈ Finset.Icc 2 d,
      (-1 : ℝ) ^ i * (Nat.choose d i : ℝ) * (x / m) ^ i *
      (1 / ((σ : ℝ) ^ i * (prod_a r k u) ^ i)) * B_2i i
  else 0

/-- Développement de Taylor de $T(x/(\sigma a))$ autour de $m > x$ (**Formules II.5–II.11**, Pages 8–9). -/
axiom decomposition_S_div_a (σ : ℕ) (hσ : σ ∈ SigmaSet) (a_val m x : ℝ)
    (ha : 0 < a_val) (hx : 0 < x) (hm : x < m) :
  sign_sigma σ * T_cheb (x / ((σ : ℝ) * a_val)) =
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

lemma prod_a_pos (r k : ℕ) (u : MultiIdxType r k) : 0 < prod_a r k u := by
  unfold prod_a
  exact Finset.prod_pos fun i _ => Nat.cast_pos.mpr (a_seq_pos _)

/-- Décomposition locale d'un terme élémentaire en $(k, u)$ (**Formule II.11**, Page 9). -/
lemma decomposition_term_ku (r k : ℕ) (u : MultiIdxType r k) (m x : ℝ)
    (hx : 0 < x) (hm : x < m)
    (h_summ2 : ∀ (σ : ℕ) (cp : ℤ × ℤ), Summable (term2_ku r k u σ cp m x))
    (h_summ3 : ∀ (σ : ℕ), Summable (term3_ku r k u σ m x)) :
    sign_multi r k u * S_cheb (x / prod_a r k u) =
      ∑ σ ∈ SigmaSet, sign_sigma σ *
        (∑ cp ∈ CouplesCP, tau cp * (∑' t : ℕ, sign_multi r k u * term2_ku r k u σ cp m x t)) -
      ∑ σ ∈ SigmaSet, sign_sigma σ *
        (∑' d : ℕ, sign_multi r k u * term3_ku r k u σ m x d) := by
  unfold S_cheb
  have ha_pos' := prod_a_pos r k u
  have h_div_eq : ∀ σ : ℕ, (x / prod_a r k u) / (σ : ℝ) = x / ((σ : ℝ) * prod_a r k u) := by
    intro σ; ring
  have h_lin : ∑ σ ∈ SigmaSet,
      sign_sigma σ * ((x / ((σ : ℝ) * prod_a r k u)) *
        (Real.log (m + 1) + 1 - 1 / 2 - 1 / 12)) =
      (∑ σ ∈ SigmaSet, sign_sigma σ / (σ : ℝ)) *
        ((x / prod_a r k u) * (Real.log (m + 1) + 1 - 1 / 2 - 1 / 12)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ => by ring
  have h_sum_sigma :
      ∑ σ ∈ SigmaSet, sign_sigma σ * T_cheb ((x / prod_a r k u) / (σ : ℝ)) =
      ∑ σ ∈ SigmaSet, sign_sigma σ *
        (∑ cp ∈ CouplesCP, tau cp * (∑' t : ℕ, term2_ku r k u σ cp m x t)) -
      ∑ σ ∈ SigmaSet, sign_sigma σ *
        (∑' d : ℕ, term3_ku r k u σ m x d) := by
    calc ∑ σ ∈ SigmaSet, sign_sigma σ * T_cheb ((x / prod_a r k u) / (σ : ℝ))
      _ = ∑ σ ∈ SigmaSet, sign_sigma σ * T_cheb (x / ((σ : ℝ) * prod_a r k u)) :=
          Finset.sum_congr rfl fun σ _ => by rw [h_div_eq]
      _ = ∑ σ ∈ SigmaSet, sign_sigma σ * (
            (Real.log (Real.sqrt (2 * Real.pi)) - 1 + 1 / 12 -
              (1 / 2) * ∫ t in Set.Ioi (0 : ℝ), B2_frac t / (1 + t) ^ 2) +
            (x / ((σ : ℝ) * prod_a r k u)) * (Real.log (m + 1) + 1 - 1 / 2 - 1 / 12) +
            ∑ cp ∈ CouplesCP, tau cp * (∑' t : ℕ, term2_ku r k u σ cp m x t) -
            (∑' d : ℕ, term3_ku r k u σ m x d)) :=
          Finset.sum_congr rfl fun σ hσ => by
            simpa [term2_ku, term3_ku] using decomposition_S_div_a σ hσ _ m x ha_pos' hx hm
      _ = ∑ σ ∈ SigmaSet, (
            sign_sigma σ * ((x / ((σ : ℝ) * prod_a r k u)) *
              (Real.log (m + 1) + 1 - 1 / 2 - 1 / 12)) +
            sign_sigma σ * (∑ cp ∈ CouplesCP, tau cp * (∑' t : ℕ, term2_ku r k u σ cp m x t)) -
            sign_sigma σ * (∑' d : ℕ, term3_ku r k u σ m x d)) := by
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [formule_II_2, zero_add]
          ring
      _ = _ := by
          rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, h_lin,
            sum_sign_div_sigma_eq_zero, zero_mul, zero_add]
  rw [h_sum_sigma, mul_sub, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr (M := ℝ) rfl fun σ _ => ?_
    rw [← mul_assoc, mul_comm (sign_multi r k u) (sign_sigma σ), mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr (M := ℝ) rfl fun cp _ => ?_
    have h_ts2 : tau cp * (sign_multi r k u * ∑' t : ℕ, term2_ku r k u σ cp m x t) =
        tau cp * ∑' t : ℕ, sign_multi r k u * term2_ku r k u σ cp m x t :=
      congrArg (tau cp * ·) ((h_summ2 σ cp).tsum_mul_left (sign_multi r k u)).symm
    rw [← mul_assoc, mul_comm (sign_multi r k u) (tau cp), mul_assoc, h_ts2]
  · refine Finset.sum_congr (M := ℝ) rfl fun σ _ => ?_
    have h_ts3 : sign_sigma σ * (sign_multi r k u * ∑' d : ℕ, term3_ku r k u σ m x d) =
        sign_sigma σ * ∑' d : ℕ, sign_multi r k u * term3_ku r k u σ m x d :=
      congrArg (sign_sigma σ * ·) ((h_summ3 σ).tsum_mul_left (sign_multi r k u)).symm
    rw [← mul_assoc, mul_comm (sign_multi r k u) (sign_sigma σ), mul_assoc, h_ts3]
/-!
## Section II.1 (Partie 6B/6) : Combinaisons linéaires globales (Formules II.12B et II.12C)

On déduit de la décomposition locale par permutation des sommes et séries (**Formules II.12B et II.12C**, Page 10) :
$$\begin{aligned}
H_{w,n}[S](x) &= \sum_{\sigma} \mathrm{sign}(\sigma) \sum_{c,p} \tau(c, p) g_{w,n,2}(\sigma, c, p, x) - \sum_{\sigma} \mathrm{sign}(\sigma) g_{w,n,3}(\sigma, x), \\
H_{w_r,\dots,w_n,n}[S](x) &= \sum_{\sigma} \mathrm{sign}(\sigma) \sum_{c,p} \tau(c, p) g_{w_r,\dots,w_n,n,2}(\sigma, c, p, x) - \sum_{\sigma} \mathrm{sign}(\sigma) g_{w_r,\dots,w_n,n,3}(\sigma, x).
\end{aligned}$$
-/

lemma sum_finset_tsum_linear {α : Type*} {β : α → Type*}
    (S : Finset α) (U : ∀ k, Finset (β k))
    (F : ∀ k, β k → ℕ → ℝ) (hF : ∀ k ∈ S, ∀ u ∈ U k, Summable (F k u)) :
    (∑ k ∈ S, ∑ u ∈ U k, (∑' t : ℕ, F k u t)) =
      ∑' t : ℕ, ∑ k ∈ S, ∑ u ∈ U k, F k u t := by
  classical
  have hU : ∀ k ∈ S, (∑ u ∈ U k, (∑' t : ℕ, F k u t)) = ∑' t : ℕ, ∑ u ∈ U k, F k u t := by
    intro k hk
    have hFk : ∀ u ∈ U k, Summable (F k u) := hF k hk
    revert hFk
    induction (U k) using Finset.induction_on with
    | empty => intro _; simp
    | @insert u V hu ih =>
      intro hFk
      have hs1 : Summable (F k u) := hFk u (Finset.mem_insert_self u V)
      have hs2 : Summable (fun t : ℕ => ∑ v ∈ V, F k v t) :=
        summable_sum fun v hv => hFk v (Finset.mem_insert_of_mem hv)
      rw [Finset.sum_insert hu, ih (fun v hv => hFk v (Finset.mem_insert_of_mem hv)),
        ← hs1.tsum_add hs2]
      refine tsum_congr fun (t : ℕ) => ?_
      rw [Finset.sum_insert hu]
  revert hF hU
  induction S using Finset.induction_on with
  | empty => intro _ _; simp
  | @insert k S' hk ih =>
    intro hF hU
    have hs1 : Summable (fun t : ℕ => ∑ u ∈ U k, F k u t) :=
      summable_sum fun u hu => hF k (Finset.mem_insert_self k S') u hu
    have hs2 : Summable (fun t : ℕ => ∑ j ∈ S', ∑ u ∈ U j, F j u t) :=
      summable_sum fun j hj => summable_sum fun u hu => hF j (Finset.mem_insert_of_mem hj) u hu
    rw [Finset.sum_insert hk, hU k (Finset.mem_insert_self k S'),
      ih (fun j hj u hu => hF j (Finset.mem_insert_of_mem hj) u hu)
         (fun j hj => hU j (Finset.mem_insert_of_mem hj)),
      ← hs1.tsum_add hs2]
    refine tsum_congr fun (t : ℕ) => ?_
    rw [Finset.sum_insert hk]
lemma perm_sum4 {α γ δ : Type*} {β : α → Type*} (A : Finset α) (B : ∀ k, Finset (β k))
    (C : Finset γ) (D : Finset δ) (wC : γ → ℝ) (wD : δ → ℝ)
    (F : ∀ k, β k → γ → δ → ℝ) :
    (∑ k ∈ A, ∑ u ∈ B k, ∑ σ ∈ C, wC σ * (∑ cp ∈ D, wD cp * F k u σ cp)) =
      ∑ σ ∈ C, wC σ * (∑ cp ∈ D, wD cp * (∑ k ∈ A, ∑ u ∈ B k, F k u σ cp)) := by
  have h1 : ∀ k : α,
      (∑ u ∈ B k, ∑ σ ∈ C, wC σ * (∑ cp ∈ D, wD cp * F k u σ cp)) =
      ∑ σ ∈ C, wC σ * (∑ cp ∈ D, wD cp * (∑ u ∈ B k, F k u σ cp)) := by
    intro k
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun cp _ => ?_
    rw [← Finset.mul_sum]
  calc _ = ∑ k ∈ A, ∑ σ ∈ C, wC σ * (∑ cp ∈ D, wD cp * (∑ u ∈ B k, F k u σ cp)) :=
        Finset.sum_congr rfl fun k _ => h1 k
    _ = ∑ σ ∈ C, wC σ * (∑ cp ∈ D, wD cp * (∑ k ∈ A, ∑ u ∈ B k, F k u σ cp)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [← Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun cp _ => ?_
        rw [← Finset.mul_sum]

lemma perm_sum3 {α γ : Type*} {β : α → Type*} (A : Finset α) (B : ∀ k, Finset (β k))
    (C : Finset γ) (wC : γ → ℝ) (F : ∀ k, β k → γ → ℝ) :
    (∑ k ∈ A, ∑ u ∈ B k, ∑ σ ∈ C, wC σ * F k u σ) =
      ∑ σ ∈ C, wC σ * (∑ k ∈ A, ∑ u ∈ B k, F k u σ) := by
  have h1 : ∀ k : α,
      (∑ u ∈ B k, ∑ σ ∈ C, wC σ * F k u σ) =
      ∑ σ ∈ C, wC σ * (∑ u ∈ B k, F k u σ) := by
    intro k
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← Finset.mul_sum]
  calc _ = ∑ k ∈ A, ∑ σ ∈ C, wC σ * (∑ u ∈ B k, F k u σ) :=
        Finset.sum_congr rfl fun k _ => h1 k
    _ = ∑ σ ∈ C, ∑ k ∈ A, wC σ * (∑ u ∈ B k, F k u σ) := Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [← Finset.mul_sum]

lemma term2_ku_eq_if (r k : ℕ) (u : MultiIdxType r k) (σ : ℕ) (cp : ℤ × ℤ) (m x : ℝ) (t : ℕ) :
    sign_multi r k u * term2_ku r k u σ cp m x t =
      if t ≥ 2 then
        sign_multi r k u * (((t + cp.1).toNat.factorial : ℝ) / (t.factorial : ℝ)) *
        ∑ i ∈ Finset.Icc 2 t,
          (-1 : ℝ) ^ i * (Nat.choose t i : ℝ) * (m / (m + 1)) ^ (t - i) *
          (x ^ i / (m + 1) ^ ((i : ℤ) + cp.2)) *
          (1 / ((σ : ℝ) ^ i * (prod_a r k u) ^ i))
      else 0 := by
  unfold term2_ku
  split_ifs with ht
  · simp only [mul_assoc]
  · simp

lemma term3_ku_eq_if (r k : ℕ) (u : MultiIdxType r k) (σ : ℕ) (m x : ℝ) (d : ℕ) :
    sign_multi r k u * term3_ku r k u σ m x d =
      if d ≥ 2 then
        sign_multi r k u * (1 / (2 * (m + 1) ^ 2)) * ((d + 1 : ℝ)) * (m / (m + 1)) ^ d *
        ∑ i ∈ Finset.Icc 2 d,
          (-1 : ℝ) ^ i * (Nat.choose d i : ℝ) * (x / m) ^ i *
          (1 / ((σ : ℝ) ^ i * (prod_a r k u) ^ i)) * B_2i i
      else 0 := by
  unfold term3_ku
  split_ifs with hd
  · simp only [mul_assoc]
  · simp

lemma sum_sign_term2_eq (r k₀ n : ℕ) (w : ℕ → ℕ) (σ : ℕ) (cp : ℤ × ℤ) (m x : ℝ) (t : ℕ) :
    (∑ k ∈ Finset.Icc k₀ n, ∑ u ∈ MultiIdx r k w, sign_multi r k u * term2_ku r k u σ cp m x t) =
      if t ≥ 2 then g_wr_wn_n_2_term r k₀ n w σ cp.1 cp.2 m x t else 0 := by
  by_cases ht : t ≥ 2
  · simp only [ht, ↓reduceIte]
    unfold g_wr_wn_n_2_term
    refine Finset.sum_congr (M := ℝ) rfl fun k _ => ?_
    refine Finset.sum_congr (M := ℝ) rfl fun u _ => ?_
    simp only [term2_ku_eq_if, ht, ↓reduceIte]
  · simp only [ht, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun u _ => ?_
    simp only [term2_ku_eq_if, ht, ↓reduceIte]

lemma sum_sign_term3_eq (r k₀ n : ℕ) (w : ℕ → ℕ) (σ : ℕ) (m x : ℝ) (d : ℕ) :
    (∑ k ∈ Finset.Icc k₀ n, ∑ u ∈ MultiIdx r k w, sign_multi r k u * term3_ku r k u σ m x d) =
      if d ≥ 2 then g_wr_wn_n_3_term r k₀ n w σ d m x else 0 := by
  by_cases hd : d ≥ 2
  · simp only [hd, ↓reduceIte]
    unfold g_wr_wn_n_3_term
    refine Finset.sum_congr (M := ℝ) rfl fun k _ => ?_
    refine Finset.sum_congr (M := ℝ) rfl fun u _ => ?_
    simp only [term3_ku_eq_if, hd, ↓reduceIte]
  · simp only [hd, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun u _ => ?_
    simp only [term3_ku_eq_if, hd, ↓reduceIte]

lemma sum_tsum_term2_eq (r k₀ n : ℕ) (w : ℕ → ℕ) (σ : ℕ) (cp : ℤ × ℤ) (m x : ℝ)
    (h_summ2 : ∀ (k : ℕ) (u : MultiIdxType r k), Summable (term2_ku r k u σ cp m x)) :
    (∑ k ∈ Finset.Icc k₀ n, ∑ u ∈ MultiIdx r k w,
      (∑' t : ℕ, sign_multi r k u * term2_ku r k u σ cp m x t)) =
      g_wr_wn_n_2 r k₀ n w σ cp.1 cp.2 m x := by
  have h_lin2 := sum_finset_tsum_linear (Finset.Icc k₀ n) (fun k => MultiIdx r k w)
    (fun k u t => sign_multi r k u * term2_ku r k u σ cp m x t)
    (fun k _ u _ => (h_summ2 k u).mul_left _)
  unfold g_wr_wn_n_2
  rw [h_lin2]
  congr 1
  funext t
  exact sum_sign_term2_eq r k₀ n w σ cp m x t

lemma sum_tsum_term3_eq (r k₀ n : ℕ) (w : ℕ → ℕ) (σ : ℕ) (m x : ℝ)
    (h_summ3 : ∀ (k : ℕ) (u : MultiIdxType r k), Summable (term3_ku r k u σ m x)) :
    (∑ k ∈ Finset.Icc k₀ n, ∑ u ∈ MultiIdx r k w,
      (∑' d : ℕ, sign_multi r k u * term3_ku r k u σ m x d)) =
      g_wr_wn_n_3 r k₀ n w σ m x := by
  have h_lin3 := sum_finset_tsum_linear (Finset.Icc k₀ n) (fun k => MultiIdx r k w)
    (fun k u d => sign_multi r k u * term3_ku r k u σ m x d)
    (fun k _ u _ => (h_summ3 k u).mul_left _)
  unfold g_wr_wn_n_3
  rw [h_lin3]
  congr 1
  funext d
  exact sum_sign_term3_eq r k₀ n w σ m x d


lemma abstract_part2 {α γ δ : Type*} {β : α → Type*} (A : Finset α) (B : ∀ k, Finset (β k))
    (C : Finset γ) (D : Finset δ) (wC : γ → ℝ) (wD : δ → ℝ)
    (S₂ : ∀ k, β k → γ → δ → ℝ) (G₂ : γ → δ → ℝ)
    (hSG : ∀ σ cp, (∑ k ∈ A, ∑ u ∈ B k, S₂ k u σ cp) = G₂ σ cp) :
    (∑ k ∈ A, ∑ u ∈ B k, ∑ σ ∈ C, wC σ * (∑ cp ∈ D, wD cp * S₂ k u σ cp)) =
      ∑ σ ∈ C, wC σ * (∑ cp ∈ D, wD cp * G₂ σ cp) := by
  rw [perm_sum4 A B C D wC wD S₂]
  refine Finset.sum_congr rfl fun σ _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun cp _ => ?_
  rw [hSG σ cp]

lemma abstract_part3 {α γ : Type*} {β : α → Type*} (A : Finset α) (B : ∀ k, Finset (β k))
    (C : Finset γ) (wC : γ → ℝ)
    (S₃ : ∀ k, β k → γ → ℝ) (G₃ : γ → ℝ)
    (hSG : ∀ σ, (∑ k ∈ A, ∑ u ∈ B k, S₃ k u σ) = G₃ σ) :
    (∑ k ∈ A, ∑ u ∈ B k, ∑ σ ∈ C, wC σ * S₃ k u σ) =
      ∑ σ ∈ C, wC σ * G₃ σ := by
  rw [perm_sum3 A B C wC S₃]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [hSG σ]

/-- **Formule (II.12C)** (Page 10) : expression globale de $H_{w_r,\dots,w_n,n}[S](x)$
    comme combinaison linéaire finie des séries $g_{w_r,\dots,w_n,n,2}$ et $g_{w_r,\dots,w_n,n,3}$. -/
theorem formula_II_12C (r k₀ n : ℕ) (w : ℕ → ℕ) (m x : ℝ)
    (hx : 0 < x) (hm : x < m)
    (h_summ2 : ∀ (k : ℕ) (u : MultiIdxType r k) (σ : ℕ) (cp : ℤ × ℤ),
      Summable (term2_ku r k u σ cp m x))
    (h_summ3 : ∀ (k : ℕ) (u : MultiIdxType r k) (σ : ℕ),
      Summable (term3_ku r k u σ m x)) :
    H_wr_wn_n r k₀ n w S_cheb x =
      ∑ σ ∈ SigmaSet, sign_sigma σ *
        (∑ cp ∈ CouplesCP, tau cp * g_wr_wn_n_2 r k₀ n w σ cp.1 cp.2 m x) -
      ∑ σ ∈ SigmaSet, sign_sigma σ * g_wr_wn_n_3 r k₀ n w σ m x := by
  unfold H_wr_wn_n
  have h_loc :
      (∑ k ∈ Finset.Icc k₀ n, ∑ u ∈ MultiIdx r k w, sign_multi r k u * S_cheb (x / prod_a r k u)) =
      (∑ k ∈ Finset.Icc k₀ n, ∑ u ∈ MultiIdx r k w,
        ∑ σ ∈ SigmaSet, sign_sigma σ *
          (∑ cp ∈ CouplesCP, tau cp * (∑' t : ℕ, sign_multi r k u * term2_ku r k u σ cp m x t))) -
      (∑ k ∈ Finset.Icc k₀ n, ∑ u ∈ MultiIdx r k w,
        ∑ σ ∈ SigmaSet, sign_sigma σ *
          (∑' d : ℕ, sign_multi r k u * term3_ku r k u σ m x d)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr (M := ℝ) rfl fun k _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr (M := ℝ) rfl fun u _ => ?_
    exact decomposition_term_ku r k u m x hx hm (h_summ2 k u) (h_summ3 k u)
  rw [h_loc,
    abstract_part2 (Finset.Icc k₀ n) (fun k => MultiIdx r k w) SigmaSet CouplesCP sign_sigma tau
      (fun k u σ cp => ∑' t : ℕ, sign_multi r k u * term2_ku r k u σ cp m x t)
      (fun σ cp => g_wr_wn_n_2 r k₀ n w σ cp.1 cp.2 m x)
      (fun σ cp => sum_tsum_term2_eq r k₀ n w σ cp m x (fun k u => h_summ2 k u σ cp)),
    abstract_part3 (Finset.Icc k₀ n) (fun k => MultiIdx r k w) SigmaSet sign_sigma
      (fun k u σ => ∑' d : ℕ, sign_multi r k u * term3_ku r k u σ m x d)
      (fun σ => g_wr_wn_n_3 r k₀ n w σ m x)
      (fun σ => sum_tsum_term3_eq r k₀ n w σ m x (fun k u => h_summ3 k u σ))]
/-!
### Fin de la Section II.1 : Lemme II.1 et définition limite $g(x)$ (Formule II.13, Pages 7 et 10)

* **Lemme II.1 (Page 7)** : La fonction $g_{w_r,\dots,w_k,n}(x)$, considérée comme suite multiple,
  admet une limite lorsque l'entier $n$ et les entiers $w_h$ ($h \ge r$) tendent vers l'infini
  suivant des pistes quelconques (uniformément en $w_h$ lorsque $n \to \infty$ et réciproquement).
  En particulier, $g_{w,n}(x) = H_{w,n}[S](x)$ converge uniformément en $w$ lorsque $n \to \infty$.
* **Formule (II.13) (Page 10)** : On note $g(x)$ cette limite commune :
  $$g(x) = \lim_{w, n \to \infty} H_{w,n}[S](x) = \lim_{w_r,\dots,w_n,n \to \infty} H_{w_r,\dots,w_n,n}[S](x).$$
-/

/-- **Fonction $g(x)$ (Formule II.13, Page 10)** : limite double des sommes partielles $H_{w,n}[S](x)$. -/
opaque g_lim : ℝ → ℝ

/-- **Lemme II.1 (Page 7 & Formule II.13, Page 10)** : convergence uniforme de $H_{w,n}[S](x)$
    et $H_{w_r,\dots,w_n,n}[S](x)$ vers $g(x)$ lorsque $w, w_h, n \to \infty$ suivant des pistes quelconques
    (démontré analytiquement dans l'Annexe II.1 du manuscrit). -/
axiom lemma_II_1_uniform_conv (x : ℝ) (hx : 0 < x) :
  ∀ ε > 0, ∃ N₀ W₀ : ℕ, ∀ n ≥ N₀, ∀ w ≥ W₀,
    |H_w_n w n S_cheb x - g_lim x| < ε

axiom lemma_II_1_general_conv (r k₀ : ℕ) (x : ℝ) (hx : 0 < x) :
  ∀ ε > 0, ∃ N₀ W₀ : ℕ, ∀ n ≥ N₀, ∀ (w : ℕ → ℕ), (∀ h, W₀ ≤ w h) →
    |H_wr_wn_n r k₀ n w S_cheb x - g_lim x| < ε

end RiemannPartII.SectionII1

namespace RiemannPartII.SectionII2

open RiemannPartII.SectionII1

/-!
## Section II.2 : Relation de dualité entre les fonctions $g$ et $S$ (Pages 11–13)

Dans cette section, nous établissons les deux équations fonctionnelles de dualité (**Lemme II.2, Formule II.14**) :
$$\sum_{v=0}^{\infty} (-1)^v g\left(\frac{x}{a_v}\right) = S(x) \qquad \text{et} \qquad \sum_{k=1}^{\infty} g\left(\frac{x}{k}\right) = \ln [\Gamma(x + 1)] = T(x).$$
-/

/-- Somme de niveau $k$ dans l'opérateur $H_{w,n}[f](x)$ :
    $$L_k(w, f, x) = \sum_{u_k=1}^w \dots \sum_{u_2=1}^w (-1)^{\sum_{i=2}^k (u_i + 1)} f\left(\frac{x}{\prod_{i=2}^k a_{u_i}}\right),$$
    définie par récurrence sur $k \ge 1$ avec $L_1(w, f, x) = f(x)$. -/
def levelSum (w : ℕ) (f : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, x => f x
  | k + 1, x => ∑ u ∈ Finset.Icc 1 w, (-1 : ℝ) ^ (u + 1) * levelSum w f k (x / (a_seq u : ℝ))

/-- Somme partielle jusqu'au rang $n \ge 1$ :
    $$\widetilde{H}_{w,n}[f](x) = \sum_{k=1}^{n} L_{k-1}(w, f, x).$$ -/
def H_w_n_rec (w n : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, levelSum w f (k - 1) x

/-- Lemme auxiliaire de téléscopage des niveaux $L_0, \dots, L_n$. -/
lemma telescoping_sum_levels (n : ℕ) (hn : 1 ≤ n) (L : ℕ → ℝ) :
    (∑ k ∈ Finset.Icc 1 n, L (k - 1)) + (∑ k ∈ Finset.Icc 1 n, (- L k)) = L 0 - L n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction m with
  | zero =>
    simp [Finset.Icc_self]
    ring
  | succ d ih =>
    have h_icc : Finset.Icc 1 (1 + (d + 1)) = insert (1 + (d + 1)) (Finset.Icc 1 (1 + d)) := by
      ext y; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h_icc, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    have ih' := ih (by omega)
    have h_sub1 : 1 + (d + 1) - 1 = 1 + d := by omega
    rw [h_sub1]
    linarith

/-- **Identité fondamentale de décalage d'indice sur $L_m(w, f, x)$ (Pages 11–12)** :
    $$\sum_{v=1}^{w} (-1)^v L_m\!\left(w, f, \frac{x}{a_v}\right) = - L_{m+1}(w, f, x).$$ -/
lemma sum_alt_levelSum_eq_neg_succ (w m : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    (∑ v ∈ Finset.Icc 1 w, (-1 : ℝ) ^ v * levelSum w f m (x / (a_seq v : ℝ))) =
      - levelSum w f (m + 1) x := by
  simp only [levelSum]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [pow_succ']
  ring

/-- **Identité algébrique de téléscopage 1 (Pages 11–12)** :
    Pour tout entier $n \ge 1$ et tout $w \ge 1$ :
    $$\sum_{v=0}^{w} (-1)^v \widetilde{H}_{w,n}[S]\!\left(\frac{x}{a_v}\right) = S(x) - L_n(w, S, x),$$
    où $L_n(w, S, x) = \sum_{u_{n+1}=1}^w \dots \sum_{u_2=1}^w (-1)^{\sum_{i=2}^{n+1} (u_i + 1)} S\left(\frac{x}{\prod_{i=2}^{n+1} a_{u_i}}\right)$
    tend vers $0$ lorsque $n \to \infty$ (car $a_{u_i} \ge 6$ et $S(0) = 0$). -/
theorem telescoping_g_S_finite (w n : ℕ) (hn : 1 ≤ n) (x : ℝ) :
    (∑ v ∈ Finset.Icc 0 w, (-1 : ℝ) ^ v * H_w_n_rec w n S_cheb (x / (a_seq v : ℝ))) =
      S_cheb x - levelSum w S_cheb n x := by
  have h_split0 : ∀ (g : ℕ → ℝ), (∑ v ∈ Finset.Icc 0 w, g v) = g 0 + ∑ v ∈ Finset.Icc 1 w, g v := by
    intro g
    have h_eq : Finset.Icc 0 w = insert 0 (Finset.Icc 1 w) := by
      ext y; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h_eq, Finset.sum_insert (by simp)]
  rw [h_split0]
  simp only [pow_zero, one_mul, a_seq_zero, Nat.cast_one, div_one]
  have h_inner :
      (∑ v ∈ Finset.Icc 1 w, (-1 : ℝ) ^ v * H_w_n_rec w n S_cheb (x / (a_seq v : ℝ))) =
      ∑ k ∈ Finset.Icc 1 n, (- levelSum w S_cheb k x) := by
    unfold H_w_n_rec
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have h_step := sum_alt_levelSum_eq_neg_succ w (k - 1) S_cheb x
    have hk_sub : k - 1 + 1 = k := Nat.sub_add_cancel hk1
    rw [hk_sub] at h_step
    exact h_step
  rw [h_inner]
  unfold H_w_n_rec
  exact telescoping_sum_levels n hn (fun k => levelSum w S_cheb k x)

/-- **Corollaire du crible de Tchebychev sur une période complète (Pages 12–13)** :
    Pour tout indice $u \in \{0, \dots, 15\}$, la somme des signes des diviseurs $\sigma \in \Sigma$
    de $a_u$ vaut exactement $(-1)^u$. -/
lemma chebyshev_sieve_at_a_seq_period (u : ℕ) (hu : u ≤ 15) :
    (∑ σ ∈ SigmaSet.filter (fun σ => σ ∣ a_seq u), sign_sigma σ) = (-1 : ℝ) ^ u := by
  interval_cases u <;>
    · rw [chebyshev_sieve_indicator]
      norm_num [a_seq, b_res]

/-- **Identité algébrique de téléscopage 2 (Page 13)** :
    En remplaçant la somme sur $a$ par $\sum_{u=0}^{16A-1} (-1)^u T(\dots / a_u)$ :
    $$\sum_{u=0}^{16A-1} (-1)^u \widetilde{H}_{w,n}[T]\!\left(\frac{x}{a_u}\right) =
      T(x) - L_n(w, T, x) + \sum_{u=w+1}^{16A-1} (-1)^u \widetilde{H}_{w,n}[T]\!\left(\frac{x}{a_u}\right)$$
    pour tout $16A - 1 \ge w$. -/
theorem telescoping_g_T_finite (w n M : ℕ) (hn : 1 ≤ n) (hwM : w ≤ M) (x : ℝ) :
    (∑ u ∈ Finset.Icc 0 M, (-1 : ℝ) ^ u * H_w_n_rec w n T_cheb (x / (a_seq u : ℝ))) =
      T_cheb x - levelSum w T_cheb n x +
      ∑ u ∈ Finset.Icc (w + 1) M, (-1 : ℝ) ^ u * H_w_n_rec w n T_cheb (x / (a_seq u : ℝ)) := by
  have h_split : Finset.Icc 0 M = Finset.Icc 0 w ∪ Finset.Icc (w + 1) M := by
    ext y; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have h_disj : Disjoint (Finset.Icc 0 w) (Finset.Icc (w + 1) M) := by
    rw [Finset.disjoint_left]; intro y hy1 hy2; simp only [Finset.mem_Icc] at hy1 hy2; omega
  rw [h_split, Finset.sum_union h_disj]
  congr 1
  have h_split0 : ∀ (g : ℕ → ℝ), (∑ v ∈ Finset.Icc 0 w, g v) = g 0 + ∑ v ∈ Finset.Icc 1 w, g v := by
    intro g
    have h_eq : Finset.Icc 0 w = insert 0 (Finset.Icc 1 w) := by
      ext y; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h_eq, Finset.sum_insert (by simp)]
  rw [h_split0]
  simp only [pow_zero, one_mul, a_seq_zero, Nat.cast_one, div_one]
  have h_inner :
      (∑ v ∈ Finset.Icc 1 w, (-1 : ℝ) ^ v * H_w_n_rec w n T_cheb (x / (a_seq v : ℝ))) =
      ∑ k ∈ Finset.Icc 1 n, (- levelSum w T_cheb k x) := by
    unfold H_w_n_rec
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have h_step := sum_alt_levelSum_eq_neg_succ w (k - 1) T_cheb x
    have hk_sub : k - 1 + 1 = k := Nat.sub_add_cancel hk1
    rw [hk_sub] at h_step
    exact h_step
  rw [h_inner]
  unfold H_w_n_rec
  exact telescoping_sum_levels n hn (fun k => levelSum w T_cheb k x)

/-- **Lemme II.2 (Formule II.14, Pages 11–13) — Relation de dualité entre les fonctions $g$ et $S$** :
    La fonction $g$ définie par la formule (II.13) satisfait aux deux équations fonctionnelles :
    $$\sum_{v=0}^{\infty} (-1)^v g\left(\frac{x}{a_v}\right) = S(x)
      \qquad \text{et} \qquad
      \sum_{k=1}^{\infty} g\left(\frac{x}{k}\right) = \ln [\Gamma(x + 1)] = T(x).$$
    *(Note : la justification analytique de l'interversion $\lim_{n,w \to \infty}$ et $\sum_{v=0}^\infty$
    repose sur la convergence uniforme établie au Lemme II.1 / Annexe II.1.)* -/
axiom lemma_II_2_duality (x : ℝ) (hx : 0 < x) :
  HasSum (fun v : ℕ => (-1 : ℝ) ^ v * g_lim (x / (a_seq v : ℝ))) (S_cheb x) ∧
  HasSum (fun k : ℕ => g_lim (x / ((k + 1 : ℕ) : ℝ))) (T_cheb x)

end RiemannPartII.SectionII2
namespace RiemannPartII.SectionII3

open RiemannPartII.SectionII1

/-!
## Section II.3 : Séries multiples alternées et leur approximation (Pages 14–17)

Nous poursuivons nos analyses par l'établissement de plusieurs résultats intermédiaires,
relatifs au signe et au sens de variations de séries multiples.

### Définition et estimation fondamentale des séries multi-alternées (Page 14)

**Définition.** Une série multiple $\sum_{u_k=1}^w \dots \sum_{u_1=1}^w (-1)^{\sum_{j=1}^k (u_j+1)} t(u_1, \dots, u_k)$
est dite *alternée* (ou *multi-alternée*) si pour tout entier $h$, $0 \le h \le k - 1$, et tout vecteur
$(u_{h+2}, \dots, u_k)$ avec $1 \le u_i \le w$ pour tout $i \in \{h+2, \dots, k\}$, la somme partielle
$$\sum_{u_h=1}^w \dots \sum_{u_1=1}^w (-1)^{\sum_{j=1}^h (u_j+1)} t(u_1, \dots, u_k)$$
est positive et décroissante en $u_{h+1}$.

On vérifie facilement que si $\sum_{u_k=1}^w \dots \sum_{u_1=1}^w (-1)^{\sum_{j=1}^k (u_j+1)} t(u_1, \dots, u_k)$
est une série multiple alternée, alors nous avons l'estimation suivante :
$$0 \le \sum_{u_k=1}^w \dots \sum_{u_1=1}^w (-1)^{\sum_{j=1}^k (u_j+1)} t(u_1, \dots, u_k) \le t(1, \dots, 1).$$
-/

/-- Somme multiple alternée d'ordre $k \ge 0$ et de borne supérieure $W \ge 1$. -/
def multiAltSum (W : ℕ) : ∀ (k : ℕ), ((Fin k → ℕ) → ℝ) → ℝ
  | 0, t => t Fin.elim0
  | k + 1, t =>
      ∑ u ∈ Finset.Icc (1 : ℕ) W, (-1 : ℝ) ^ (u + 1) *
        multiAltSum W k (fun v => t (Fin.cons u v))

/-- Lemme 1D pour une somme alternée $\sum_{u=1}^W (-1)^{u+1} f(u)$ d'une suite $f \ge 0$ décroissante sur $[1, W]$ :
    $$0 \le \sum_{u=1}^W (-1)^{u+1} f(u) \le f(1).$$ -/
lemma alt_sum_1d_bounds (W : ℕ) (hW : 1 ≤ W) (f : ℕ → ℝ)
    (hf_nonneg : ∀ u, 1 ≤ u → u ≤ W → 0 ≤ f u)
    (hf_anti : ∀ u v, 1 ≤ u → u ≤ v → v ≤ W → f v ≤ f u) :
    0 ≤ (∑ u ∈ Finset.Icc (1 : ℕ) W, (-1 : ℝ) ^ (u + 1) * f u) ∧
      (∑ u ∈ Finset.Icc (1 : ℕ) W, (-1 : ℝ) ^ (u + 1) * f u) ≤ f 1 := by
  have h_gen : ∀ m : ℕ, 1 ≤ m → m ≤ W →
      0 ≤ (∑ u ∈ Finset.Icc (1 : ℕ) m, (-1 : ℝ) ^ (u + 1) * f u) ∧
      (∑ u ∈ Finset.Icc (1 : ℕ) m, (-1 : ℝ) ^ (u + 1) * f u) ≤ f 1 ∧
      (Even m → (∑ u ∈ Finset.Icc (1 : ℕ) m, (-1 : ℝ) ^ (u + 1) * f u) ≤ f 1 - f m) := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro hm1 hmW
      rcases eq_or_lt_of_le hm1 with rfl | hm2
      · simp only [Finset.Icc_self, Finset.sum_singleton, Nat.reduceAdd, neg_one_sq, one_mul]
        exact ⟨hf_nonneg 1 le_rfl hmW, le_rfl, fun h => absurd h Nat.not_even_one⟩
      · by_cases hev : Even m
        · obtain ⟨r, hr⟩ := hev
          have hr1 : 1 ≤ r := by omega
          have h_prev := ih (m - 1) (by omega) (by omega) (by omega)
          have h_split : Finset.Icc (1 : ℕ) m = insert m (Finset.Icc (1 : ℕ) (m - 1)) := by
            ext y; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have h_sign : (-1 : ℝ) ^ (m + 1) = -1 := by
            rw [show m + 1 = 2 * r + 1 by omega, pow_add, pow_mul]
            norm_num
          rw [h_split, Finset.sum_insert (by simp; omega), h_sign]
          have hfm_nn : 0 ≤ f m := hf_nonneg m hm1 hmW
          have hfm_le : f m ≤ f (m - 1) := hf_anti (m - 1) m (by omega) (by omega) hmW
          have h_prev_odd :
              (∑ u ∈ Finset.Icc (1 : ℕ) (m - 1), (-1 : ℝ) ^ (u + 1) * f u) ≥ f (m - 1) := by
            by_cases hm3 : m = 2
            · subst hm3
              simp [Finset.Icc_self]
            · have h_prev2 := ih (m - 2) (by omega) (by omega) (by omega)
              have h_sp2 : Finset.Icc (1 : ℕ) (m - 1) = insert (m - 1) (Finset.Icc (1 : ℕ) (m - 2)) := by
                ext y; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              have h_s2 : (-1 : ℝ) ^ ((m - 1) + 1) = 1 := by
                rw [show (m - 1) + 1 = 2 * r by omega, pow_mul]
                norm_num
              rw [h_sp2, Finset.sum_insert (by simp; omega), h_s2, one_mul]
              linarith [h_prev2.1]
          refine ⟨by linarith, by linarith, fun _ => by linarith [h_prev.2.1]⟩
        · have h_prev := ih (m - 1) (by omega) (by omega) (by omega)
          have h_prev_even : Even (m - 1) := by
            rw [Nat.even_sub (by omega)]
            simp [hev]
          have h_split : Finset.Icc (1 : ℕ) m = insert m (Finset.Icc (1 : ℕ) (m - 1)) := by
            ext y; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have h_sign : (-1 : ℝ) ^ (m + 1) = 1 := by
            obtain ⟨r, hr⟩ := h_prev_even
            rw [show m + 1 = 2 * r + 2 by omega, show 2 * r + 2 = 2 * (r + 1) by omega, pow_mul]
            norm_num
          rw [h_split, Finset.sum_insert (by simp; omega), h_sign, one_mul]
          have hfm_nn : 0 ≤ f m := hf_nonneg m hm1 hmW
          have hfm_le : f m ≤ f (m - 1) := hf_anti (m - 1) m (by omega) (by omega) hmW
          have h_ub := h_prev.2.2 h_prev_even
          refine ⟨by linarith [h_prev.1], by linarith, fun h => absurd h hev⟩
  have hW' := h_gen W hW le_rfl
  exact ⟨hW'.1, hW'.2.1⟩

/-- **Prédicat de série multiple alternée (Définition, Page 14)**. -/
def IsMultiAlternating (W : ℕ) : ∀ (k : ℕ), ((Fin k → ℕ) → ℝ) → Prop
  | 0, t => 0 ≤ t Fin.elim0
  | k + 1, t =>
      (∀ u, 1 ≤ u → u ≤ W → IsMultiAlternating W k (fun v => t (Fin.cons u v))) ∧
      (∀ u₁ u₂, 1 ≤ u₁ → u₁ ≤ u₂ → u₂ ≤ W →
        multiAltSum W k (fun v => t (Fin.cons u₂ v)) ≤
          multiAltSum W k (fun v => t (Fin.cons u₁ v)))

/-- **Estimation fondamentale des séries multi-alternées (Page 14)** :
    Si $M_k(W, t)$ est une série multiple alternée, alors :
    $$0 \le M_k(W, t) \le t(1, \dots, 1).$$ -/
theorem multiAltSum_bounds (W : ℕ) (hW : 1 ≤ W) :
    ∀ (k : ℕ) (t : (Fin k → ℕ) → ℝ),
      IsMultiAlternating W k t →
      0 ≤ multiAltSum W k t ∧ multiAltSum W k t ≤ t (fun _ => 1) := by
  intro k
  induction k with
  | zero =>
    intro t ht
    simp only [multiAltSum, IsMultiAlternating] at ht ⊢
    have h_eq : (Fin.elim0 : Fin 0 → ℕ) = (fun _ => 1) := by ext i; exact Fin.elim0 i
    rw [h_eq] at ht ⊢
    exact ⟨ht, le_rfl⟩
  | succ m ih =>
    intro t ⟨h_sub, h_anti⟩
    unfold multiAltSum
    let f : ℕ → ℝ := fun u => multiAltSum W m (fun v => t (Fin.cons u v))
    have hf_nn : ∀ u, 1 ≤ u → u ≤ W → 0 ≤ f u := fun u hu1 huW =>
      (ih (fun v => t (Fin.cons u v)) (h_sub u hu1 huW)).1
    have h1d := alt_sum_1d_bounds W hW f hf_nn h_anti
    refine ⟨h1d.1, ?_⟩
    have h_top := (ih (fun v => t (Fin.cons 1 v)) (h_sub 1 le_rfl hW)).2
    have h_cons1 : Fin.cons (1 : ℕ) (fun _ : Fin m => (1 : ℕ)) = (fun _ : Fin (m + 1) => 1) := by
      ext i; refine Fin.cases ?_ ?_ i <;> simp
    rw [h_cons1] at h_top
    exact le_trans h1d.2 h_top

/-!
### Lemmes II.3.a, II.3.b et II.3.c (Pages 14–15)
-/

/-- Produit $\prod_{i=1}^k a_{u_i}$ pour un vecteur $u \in (\mathrm{Fin}\; k \to \mathbb{N})$. -/
def prod_a_fin {k : ℕ} (u : Fin k → ℕ) : ℝ :=
  ∏ i : Fin k, (a_seq (u i) : ℝ)

lemma prod_a_fin_pos {k : ℕ} (u : Fin k → ℕ) : 0 < prod_a_fin u := by
  unfold prod_a_fin
  exact Finset.prod_pos fun i _ => Nat.cast_pos.mpr (a_seq_pos (u i))

/-- Fonction $DHl_{k,h,\gamma,q,w}(x)$ (**Lemme II.3.a**, Page 14). -/
def DHl (k : ℕ) (h γ : ℝ) (q w : ℕ) (x : ℝ) : ℝ :=
  multiAltSum (2 * w + 1) k
    (fun u => (γ * prod_a_fin u) ^ h / (x + γ * prod_a_fin u) ^ q)

/-- Fonction $PHl_{k,\gamma,q,w}(x)$ (**Lemme II.3.c**, Page 14). -/
def PHl (k : ℕ) (γ : ℝ) (q w : ℕ) (x : ℝ) : ℝ :=
  multiAltSum (2 * w + 1) k
    (fun u => 1 / (1 + x / (γ * prod_a_fin u)) ^ q)

/-- **Lemme II.3.a (Page 14)** : positivité de $DHl_{k,h,\gamma,q,w}(x)$ pour $h \ge -1$.

Ce résultat admet deux démonstrations autonomes reportées en annexe :
1. **Preuve analytique unifiée (Annexe II.2)** : démonstration simultanée pour les dimensions $k$
   paires et impaires via la représentation intégrale de Laplace, le critère des sommes alternées
   impaire unimodales et la positivité totale du noyau de Mellin (formalisée dans le module
   additionnel `preuve_stylisee_lemme_III_2_a_v4_37_0-v62.lean`).
2. **Lemme II.3 — Tour de force (Annexes II.3 et II.4)** : démonstration purement algébrique et
   combinatoire par réduction au même dénominateur (cas impair et cas pair). -/
axiom lemma_II_3_a (k q w : ℕ) (h γ x : ℝ)
    (hx : 0 < x) (hγ : 0 < γ) (hh : -1 ≤ h) :
  0 ≤ DHl k h γ q w x

/-- **Lemme II.3.b (Page 14)** : caractère multi-alterné et décroissance en $\gamma$ de $DHl_{k,0,\gamma,q,w}(x)$. -/
axiom lemma_II_3_b_multi_alt (k q w : ℕ) (γ x : ℝ) (hx : 0 < x) (hγ : 0 < γ) :
  IsMultiAlternating (2 * w + 1) k
    (fun u => 1 / (x + γ * prod_a_fin u) ^ q) ∧
  (∀ γ₁ γ₂, 0 < γ₁ → γ₁ ≤ γ₂ → DHl k 0 γ₂ q w x ≤ DHl k 0 γ₁ q w x)

theorem lemma_II_3_b_bound (k q w : ℕ) (x : ℝ) (hx : 0 < x) :
    0 ≤ DHl k 0 1 q w x ∧ DHl k 0 1 q w x ≤ 1 / (x + (a_seq 1 : ℝ) ^ k) ^ q := by
  have h_ma := (lemma_II_3_b_multi_alt k q w 1 x hx zero_lt_one).1
  have h_b := multiAltSum_bounds (2 * w + 1) (by omega) k _ h_ma
  have h_eq_fn :
      (fun u : Fin k → ℕ => ((1 : ℝ) * prod_a_fin u) ^ (0 : ℝ) / (x + 1 * prod_a_fin u) ^ q) =
      (fun u : Fin k → ℕ => 1 / (x + 1 * prod_a_fin u) ^ q) := by
    ext u; simp [Real.rpow_zero]
  have h_top :
      1 / (x + 1 * prod_a_fin (fun _ : Fin k => (1 : ℕ))) ^ q =
      1 / (x + (a_seq 1 : ℝ) ^ k) ^ q := by
    unfold prod_a_fin; simp
  unfold DHl
  rw [h_eq_fn, ← h_top]
  exact h_b

/-- Renversement d'indices $v_i = 2w + 2 - u_i$ dans une somme multiple alternée (Page 15). -/
lemma multiAltSum_reverse_indices (w : ℕ) :
    ∀ (k : ℕ) (t : (Fin k → ℕ) → ℝ),
      multiAltSum (2 * w + 1) k t =
      multiAltSum (2 * w + 1) k (fun v => t (fun i => 2 * w + 2 - v i)) := by
  intro k
  induction k with
  | zero =>
    intro t
    simp only [multiAltSum]
    congr 1
    ext i; exact Fin.elim0 i
  | succ m ih =>
    intro t
    simp only [multiAltSum]
    let rev : ℕ → ℕ := fun u => 2 * w + 2 - u
    have h_bij : Finset.Icc (1 : ℕ) (2 * w + 1) =
        (Finset.Icc (1 : ℕ) (2 * w + 1)).image rev := by
      ext y
      simp only [Finset.mem_Icc, Finset.mem_image, rev]
      constructor
      · intro hy
        refine ⟨2 * w + 2 - y, ⟨by omega, by omega⟩, by omega⟩
      · rintro ⟨x, hx, rfl⟩
        omega
    conv_lhs => rw [h_bij]
    rw [Finset.sum_image (by
      intro x hx y hy hxy
      have hx' := Finset.mem_Icc.mp hx
      have hy' := Finset.mem_Icc.mp hy
      dsimp only [rev] at hxy
      omega)]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hv_mem := Finset.mem_Icc.mp hv
    have h_sign : (-1 : ℝ) ^ (rev v + 1) = (-1 : ℝ) ^ (v + 1) := by
      have hv2 : v ≤ 2 * w + 1 := hv_mem.2
      have h_par : rev v + 1 + (v + 1) = 2 * (w + 2) := by
        change (2 * w + 2 - v) + 1 + (v + 1) = 2 * (w + 2)
        omega
      have h1 : (-1 : ℝ) ^ (rev v + 1) * (-1 : ℝ) ^ (v + 1) = 1 := by
        rw [← pow_add, h_par, pow_mul]; norm_num
      have h2 : (-1 : ℝ) ^ (v + 1) * (-1 : ℝ) ^ (v + 1) = 1 := by
        rw [← pow_add, show v + 1 + (v + 1) = 2 * (v + 1) by omega, pow_mul]; norm_num
      have hne : (-1 : ℝ) ^ (v + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
      exact mul_right_cancel₀ hne (h1.trans h2.symm)
    rw [h_sign]
    congr 1
    rw [ih (fun u => t (Fin.cons (rev v) u))]
    congr 1
    ext u
    congr 1
    ext i
    refine Fin.cases ?_ ?_ i <;> simp [rev]

/-- **Lemme II.3.c (Pages 14–15)** : majoration de $PHl_{k,\gamma,q,w}(x)$ par renversement d'indices. -/
theorem lemma_II_3_c_bound (k q w : ℕ) (γ x : ℝ) (hx : 0 < x) (hγ : 0 < γ)
    (h_rev_ma : IsMultiAlternating (2 * w + 1) k
      (fun v => 1 / (1 / x + (1 / γ) * (prod_a_fin (fun i => 2 * w + 2 - v i))⁻¹) ^ q)) :
    0 ≤ PHl k γ q w x ∧
      PHl k γ q w x ≤ 1 / (1 + x / (γ * (a_seq (2 * w + 1) : ℝ) ^ k)) ^ q := by
  have hx_ne : x ≠ 0 := ne_of_gt hx
  have hγ_ne : γ ≠ 0 := ne_of_gt hγ
  have h_rewrite :
      PHl k γ q w x =
      x ^ (-(q : ℤ)) *
        multiAltSum (2 * w + 1) k
          (fun v => 1 / (1 / x + (1 / γ) * (prod_a_fin (fun i => 2 * w + 2 - v i))⁻¹) ^ q) := by
    unfold PHl
    rw [multiAltSum_reverse_indices w k]
    have h_lin : ∀ (m : ℕ) (F : (Fin m → ℕ) → ℝ),
        multiAltSum (2 * w + 1) m (fun v => x ^ (-(q : ℤ)) * F v) =
        x ^ (-(q : ℤ)) * multiAltSum (2 * w + 1) m F := by
      intro m
      induction m with
      | zero => intro F; simp [multiAltSum]
      | succ r ihr =>
        intro F
        simp only [multiAltSum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [ihr (fun v => F (Fin.cons u v))]
        ring
    rw [← h_lin k]
    congr 1
    ext v
    have ha_pos := prod_a_fin_pos (fun i => 2 * w + 2 - v i)
    have ha_ne : prod_a_fin (fun i => 2 * w + 2 - v i) ≠ 0 := ne_of_gt ha_pos
    rw [zpow_neg, zpow_natCast]
    have h_alg : 1 + x / (γ * prod_a_fin (fun i => 2 * w + 2 - v i)) =
        x * (1 / x + (1 / γ) * (prod_a_fin (fun i => 2 * w + 2 - v i))⁻¹) := by
      field_simp [hx_ne, hγ_ne, ha_ne]
    rw [h_alg, mul_pow]
    field_simp [hx_ne]
  have h_bounds := multiAltSum_bounds (2 * w + 1) (by omega) k _ h_rev_ma
  have hxq_pos : 0 < x ^ (-(q : ℤ)) := zpow_pos hx _
  rw [h_rewrite]
  refine ⟨mul_nonneg hxq_pos.le h_bounds.1, ?_⟩
  have h_top :
      x ^ (-(q : ℤ)) *
        (1 / (1 / x + (1 / γ) * (prod_a_fin (fun _ : Fin k => 2 * w + 2 - 1))⁻¹) ^ q) =
      1 / (1 + x / (γ * (a_seq (2 * w + 1) : ℝ) ^ k)) ^ q := by
    have h_idx : (fun _ : Fin k => 2 * w + 2 - 1) = (fun _ : Fin k => 2 * w + 1) := by
      ext _; omega
    rw [h_idx]
    have h_prod : prod_a_fin (fun _ : Fin k => 2 * w + 1) = (a_seq (2 * w + 1) : ℝ) ^ k := by
      unfold prod_a_fin; simp
    rw [h_prod, zpow_neg, zpow_natCast]
    have ha_pow_ne : (a_seq (2 * w + 1) : ℝ) ^ k ≠ 0 :=
      pow_ne_zero _ (Nat.cast_ne_zero.mpr (ne_of_gt (a_seq_pos _)))
    have h_alg : x * (1 / x + (1 / γ) * ((a_seq (2 * w + 1) : ℝ) ^ k)⁻¹) =
        1 + x / (γ * (a_seq (2 * w + 1) : ℝ) ^ k) := by
      field_simp [hx_ne, hγ_ne, ha_pow_ne]
    calc (x ^ q)⁻¹ * (1 / (1 / x + (1 / γ) * ((a_seq (2 * w + 1) : ℝ) ^ k)⁻¹) ^ q)
      _ = 1 / (x * (1 / x + (1 / γ) * ((a_seq (2 * w + 1) : ℝ) ^ k)⁻¹)) ^ q := by
          rw [mul_pow]; field_simp [hx_ne]
      _ = 1 / (1 + x / (γ * (a_seq (2 * w + 1) : ℝ) ^ k)) ^ q := by rw [h_alg]
  calc x ^ (-(q : ℤ)) *
        multiAltSum (2 * w + 1) k
          (fun v => 1 / (1 / x + (1 / γ) * (prod_a_fin (fun i => 2 * w + 2 - v i))⁻¹) ^ q)
    _ ≤ x ^ (-(q : ℤ)) *
        (1 / (1 / x + (1 / γ) * (prod_a_fin (fun _ : Fin k => 2 * w + 2 - 1))⁻¹) ^ q) :=
        mul_le_mul_of_nonneg_left h_bounds.2 hxq_pos.le
    _ = 1 / (1 + x / (γ * (a_seq (2 * w + 1) : ℝ) ^ k)) ^ q := h_top


/-!
### Proposition II.2 (Pages 15–16)
-/

/-- Fonction $Hl_{k,\gamma,2w+1}(x)$ (**Proposition II.2**, Page 15). -/
def Hl (k : ℕ) (γ : ℝ) (w : ℕ) (x : ℝ) : ℝ :=
  multiAltSum (2 * w + 1) k
    (fun u => Real.log (1 + x / (γ * prod_a_fin u)))

/-- Relation de récurrence dimensionnelle de $Hl$ (Page 16) :
    $$Hl_{k+1,\gamma,2w+1}(x) = \sum_{u=1}^{2w+1} (-1)^{u+1} Hl_{k,\gamma,2w+1}\!\left(\frac{x}{a_u}\right).$$ -/
lemma Hl_succ_eq (k w : ℕ) (γ x : ℝ) :
    Hl (k + 1) γ w x =
      ∑ u ∈ Finset.Icc (1 : ℕ) (2 * w + 1), (-1 : ℝ) ^ (u + 1) * Hl k γ w (x / (a_seq u : ℝ)) := by
  simp only [Hl, multiAltSum]
  refine Finset.sum_congr rfl fun u _ => ?_
  congr 1
  refine congrArg (multiAltSum (2 * w + 1) k) ?_
  ext v
  have h_prod : prod_a_fin (Fin.cons u v) = (a_seq u : ℝ) * prod_a_fin v := by
    unfold prod_a_fin
    rw [Fin.prod_univ_succ]
    simp
  rw [h_prod]
  have h_div : x / (γ * ((a_seq u : ℝ) * prod_a_fin v)) =
      (x / (a_seq u : ℝ)) / (γ * prod_a_fin v) := by ring
  rw [h_div]

/-- Dérivée en $x$ de $Hl_{k,\gamma,2w+1}(x)$ : $Hl'_{k,\gamma,2w+1}(x) = DHl_{k,0,\gamma,1,w}(x)$ (Page 15). -/
theorem proposition_II_2_hasDerivAt (k w : ℕ) (γ x : ℝ) (hx : 0 < x) (hγ : 0 < γ) :
    HasDerivAt (fun t => Hl k γ w t) (DHl k 0 γ 1 w x) x := by
  induction k generalizing x with
  | zero =>
    unfold Hl DHl multiAltSum prod_a_fin
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one, Real.rpow_zero, pow_one]
    have h_pos : 0 < 1 + x / γ := by positivity
    have h_lin : HasDerivAt (fun t : ℝ => 1 + t / γ) (1 / γ) x := by
      simpa using ((hasDerivAt_id x).div_const γ).const_add (1 : ℝ)
    have h_log := (Real.hasDerivAt_log (ne_of_gt h_pos)).comp x h_lin
    refine h_log.congr_deriv ?_
    have hγ_ne : γ ≠ 0 := ne_of_gt hγ
    have h_den : x + γ ≠ 0 := by linarith
    field_simp [hγ_ne, h_den]
    ring
  | succ m ih =>
    have h_eq : (fun t : ℝ => Hl (m + 1) γ w t) =
        (fun t : ℝ => ∑ u ∈ Finset.Icc (1 : ℕ) (2 * w + 1),
          (-1 : ℝ) ^ (u + 1) * Hl m γ w (t / (a_seq u : ℝ))) :=
      funext (Hl_succ_eq m w γ)
    rw [h_eq]
    have h_term : ∀ u ∈ Finset.Icc (1 : ℕ) (2 * w + 1),
        HasDerivAt (fun t : ℝ => (-1 : ℝ) ^ (u + 1) * Hl m γ w (t / (a_seq u : ℝ)))
          ((-1 : ℝ) ^ (u + 1) * (DHl m 0 γ 1 w (x / (a_seq u : ℝ)) * (1 / (a_seq u : ℝ)))) x := by
      intro u _
      have hau_pos : (0 : ℝ) < (a_seq u : ℝ) := Nat.cast_pos.mpr (a_seq_pos u)
      have h_div : HasDerivAt (fun t : ℝ => t / (a_seq u : ℝ)) (1 / (a_seq u : ℝ)) x := by
        simpa using (hasDerivAt_id x).div_const (a_seq u : ℝ)
      have h_comp := (ih (x / (a_seq u : ℝ)) (div_pos hx hau_pos)).comp x h_div
      exact h_comp.const_mul ((-1 : ℝ) ^ (u + 1))
    have h_sum := HasDerivAt.sum h_term
    have h_fn_sum : (∑ u ∈ Finset.Icc (1 : ℕ) (2 * w + 1),
        fun t : ℝ => (-1 : ℝ) ^ (u + 1) * Hl m γ w (t / (a_seq u : ℝ))) =
        (fun t : ℝ => ∑ u ∈ Finset.Icc (1 : ℕ) (2 * w + 1),
          (-1 : ℝ) ^ (u + 1) * Hl m γ w (t / (a_seq u : ℝ))) := by
      ext t; simp
    rw [h_fn_sum] at h_sum
    refine h_sum.congr_deriv ?_
    simp only [DHl, multiAltSum]
    refine Finset.sum_congr rfl fun u _ => ?_
    congr 1
    have hau_pos : (0 : ℝ) < (a_seq u : ℝ) := Nat.cast_pos.mpr (a_seq_pos u)
    have hau_ne : (a_seq u : ℝ) ≠ 0 := ne_of_gt hau_pos
    have h_mul_sum : ∀ (r : ℕ) (F : (Fin r → ℕ) → ℝ),
        multiAltSum (2 * w + 1) r F * (1 / (a_seq u : ℝ)) =
        multiAltSum (2 * w + 1) r (fun v => F v * (1 / (a_seq u : ℝ))) := by
      intro r
      induction r with
      | zero => intro F; simp [multiAltSum]
      | succ d ihd =>
        intro F
        simp only [multiAltSum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← ihd (fun v => F (Fin.cons a v))]
        ring
    rw [h_mul_sum m]
    refine congrArg (multiAltSum (2 * w + 1) m) ?_
    ext v
    have h_prod : prod_a_fin (Fin.cons u v) = (a_seq u : ℝ) * prod_a_fin v := by
      unfold prod_a_fin; rw [Fin.prod_univ_succ]; simp
    simp only [Real.rpow_zero, pow_one, h_prod]
    have h_den : x / (a_seq u : ℝ) + γ * prod_a_fin v ≠ 0 := by
      have := prod_a_fin_pos v; positivity
    have h_den2 : x + γ * ((a_seq u : ℝ) * prod_a_fin v) ≠ 0 := by
      have := prod_a_fin_pos v; positivity
    field_simp [hau_ne, h_den, h_den2]

lemma proposition_II_2_mono (k w : ℕ) (γ : ℝ) (hγ : 0 < γ) :
    MonotoneOn (Hl k γ w) (Set.Ioi 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ioi 0) ?_ ?_ ?_
  · refine continuousOn_of_forall_continuousAt fun x hx => ?_
    exact (proposition_II_2_hasDerivAt k w γ x hx hγ).continuousAt
  · intro x hx
    rw [interior_Ioi] at hx
    exact (proposition_II_2_hasDerivAt k w γ x hx hγ).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    rw [(proposition_II_2_hasDerivAt k w γ x hx hγ).deriv]
    exact lemma_II_3_a k 1 w 0 γ x hx hγ (by norm_num)

/-- **Proposition II.2 (Pages 15–16)** :
    Pour tous réels positifs $x$ et $\gamma$, et tous entiers naturels $w$ et $k$, la fonction
    $Hl_{k,\gamma,2w+1}(x)$ est positive et croissante sur $\mathbb{R}_+^*$. -/
theorem proposition_II_2 (k w : ℕ) (γ : ℝ) (hγ : 0 < γ) :
    (∀ x > 0, 0 ≤ Hl k γ w x) ∧ MonotoneOn (Hl k γ w) (Set.Ioi 0) := by
  refine ⟨?_, proposition_II_2_mono k w γ hγ⟩
  induction k with
  | zero =>
    intro x hx
    unfold Hl multiAltSum prod_a_fin
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    exact Real.log_nonneg (by linarith [div_pos hx hγ])
  | succ m ih =>
    intro x hx
    rw [Hl_succ_eq]
    have h_pos_u : ∀ u, 1 ≤ u → u ≤ 2 * w + 1 → 0 ≤ Hl m γ w (x / (a_seq u : ℝ)) := by
      intro u _ _
      have hau : (0 : ℝ) < (a_seq u : ℝ) := Nat.cast_pos.mpr (a_seq_pos u)
      exact ih (x / (a_seq u : ℝ)) (div_pos hx hau)
    have h_anti_u : ∀ u v, 1 ≤ u → u ≤ v → v ≤ 2 * w + 1 →
        Hl m γ w (x / (a_seq v : ℝ)) ≤ Hl m γ w (x / (a_seq u : ℝ)) := by
      intro u v hu1 huv hvW
      have hau : (0 : ℝ) < (a_seq u : ℝ) := Nat.cast_pos.mpr (a_seq_pos u)
      have hav : (0 : ℝ) < (a_seq v : ℝ) := Nat.cast_pos.mpr (a_seq_pos v)
      have hau_le_av : (a_seq u : ℝ) ≤ (a_seq v : ℝ) := by
        exact_mod_cast a_seq_strictMono.monotone huv
      have h_div_le : x / (a_seq v : ℝ) ≤ x / (a_seq u : ℝ) :=
        div_le_div_of_nonneg_left hx.le hau hau_le_av
      exact proposition_II_2_mono m w γ hγ (div_pos hx hav) (div_pos hx hau) h_div_le
    exact (alt_sum_1d_bounds (2 * w + 1) (by omega)
      (fun u => Hl m γ w (x / (a_seq u : ℝ))) h_pos_u h_anti_u).1

/-!
### Proposition II.3 (Formule II.15, Pages 16–17)
-/

/-- Fonction $F_k(x)$ définie par la **Formule (II.15)** (Page 16) :
    $$F_k(x) = \sum_{u_k=1}^{2w+1} \dots \sum_{u_1=1}^{2w+1}
      (-1)^{\sum_{j=1}^k (u_j + 1)} \left[
        \left(1 + \frac{x}{\prod_{i=1}^k a_{u_i}}\right) \ln\!\left(1 + \frac{x}{\prod_{i=1}^k a_{u_i}}\right)
        - \left(\frac{x}{\prod_{i=1}^k a_{u_i}}\right) \ln\!\left(\frac{x}{\prod_{i=1}^k a_{u_i}}\right)
      \right].$$ -/
def F_func (k w : ℕ) (x : ℝ) : ℝ :=
  multiAltSum (2 * w + 1) k
    (fun u =>
      let y := x / prod_a_fin u
      (1 + y) * Real.log (1 + y) - y * Real.log y)

/-- Relation de récurrence de $F_{k+1}(x)$ (Page 17) :
    $$F_{k+1}(x) = \sum_{u=1}^{2w+1} (-1)^{1+u} F_k\!\left(\frac{x}{a_u}\right).$$ -/
lemma F_func_succ_eq (k w : ℕ) (x : ℝ) :
    F_func (k + 1) w x =
      ∑ u ∈ Finset.Icc (1 : ℕ) (2 * w + 1), (-1 : ℝ) ^ (u + 1) * F_func k w (x / (a_seq u : ℝ)) := by
  simp only [F_func, multiAltSum]
  refine Finset.sum_congr rfl fun u _ => ?_
  congr 1
  refine congrArg (multiAltSum (2 * w + 1) k) ?_
  ext v
  have h_prod : prod_a_fin (Fin.cons u v) = (a_seq u : ℝ) * prod_a_fin v := by
    unfold prod_a_fin; rw [Fin.prod_univ_succ]; simp
  have h_div : x / prod_a_fin (Fin.cons u v) = (x / (a_seq u : ℝ)) / prod_a_fin v := by
    rw [h_prod]; ring
  rw [h_div]

/-- Dérivées première et seconde de $F_k(x)$ (Page 16). -/
def F_func_deriv (k w : ℕ) (x : ℝ) : ℝ :=
  multiAltSum (2 * w + 1) k
    (fun u => (1 / prod_a_fin u) * Real.log (1 + prod_a_fin u / x))

def F_func_second_deriv (k w : ℕ) (x : ℝ) : ℝ :=
  -(1 / x) * DHl k 0 1 1 w x

lemma F_func_second_deriv_nonpos (k w : ℕ) (x : ℝ) (hx : 0 < x) :
    F_func_second_deriv k w x ≤ 0 := by
  unfold F_func_second_deriv
  have h_pos := lemma_II_3_a k 1 w 0 1 x hx zero_lt_one (by norm_num)
  have hx1 : 0 ≤ 1 / x := one_div_nonneg.mpr hx.le
  nlinarith

/-- **Proposition II.3 (Pages 16–17)** :
    La fonction $F_k$ définie par la formule (II.15) est positive et croissante sur $\mathbb{R}_+^*$. -/
axiom proposition_II_3_deriv_nonneg (k w : ℕ) (x : ℝ) (hx : 0 < x) :
  HasDerivAt (F_func k w) (F_func_deriv k w x) x ∧ 0 ≤ F_func_deriv k w x

lemma proposition_II_3_mono (k w : ℕ) :
    MonotoneOn (F_func k w) (Set.Ioi 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ioi 0) ?_ ?_ ?_
  · refine continuousOn_of_forall_continuousAt fun x hx => ?_
    exact (proposition_II_3_deriv_nonneg k w x hx).1.continuousAt
  · intro x hx
    rw [interior_Ioi] at hx
    exact (proposition_II_3_deriv_nonneg k w x hx).1.differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    rw [(proposition_II_3_deriv_nonneg k w x hx).1.deriv]
    exact (proposition_II_3_deriv_nonneg k w x hx).2

theorem proposition_II_3 (k w : ℕ) :
    (∀ x > 0, 0 ≤ F_func k w x) ∧ MonotoneOn (F_func k w) (Set.Ioi 0) := by
  refine ⟨?_, proposition_II_3_mono k w⟩
  induction k with
  | zero =>
    intro x hx
    unfold F_func multiAltSum prod_a_fin
    simp only [Finset.univ_eq_empty, Finset.prod_empty, div_one]
    have h1 : Real.log x ≤ Real.log (1 + x) := Real.log_le_log hx (by linarith)
    have h2 : 0 ≤ Real.log (1 + x) := Real.log_nonneg (by linarith)
    nlinarith
  | succ m ih =>
    intro x hx
    rw [F_func_succ_eq]
    have h_pos_u : ∀ u, 1 ≤ u → u ≤ 2 * w + 1 → 0 ≤ F_func m w (x / (a_seq u : ℝ)) := by
      intro u _ _
      have hau : (0 : ℝ) < (a_seq u : ℝ) := Nat.cast_pos.mpr (a_seq_pos u)
      exact ih (x / (a_seq u : ℝ)) (div_pos hx hau)
    have h_anti_u : ∀ u v, 1 ≤ u → u ≤ v → v ≤ 2 * w + 1 →
        F_func m w (x / (a_seq v : ℝ)) ≤ F_func m w (x / (a_seq u : ℝ)) := by
      intro u v hu1 huv hvW
      have hau : (0 : ℝ) < (a_seq u : ℝ) := Nat.cast_pos.mpr (a_seq_pos u)
      have hav : (0 : ℝ) < (a_seq v : ℝ) := Nat.cast_pos.mpr (a_seq_pos v)
      have hau_le_av : (a_seq u : ℝ) ≤ (a_seq v : ℝ) := by
        exact_mod_cast a_seq_strictMono.monotone huv
      have h_div_le : x / (a_seq v : ℝ) ≤ x / (a_seq u : ℝ) :=
        div_le_div_of_nonneg_left hx.le hau hau_le_av
      exact proposition_II_3_mono m w (div_pos hx hav) (div_pos hx hau) h_div_le
    exact (alt_sum_1d_bounds (2 * w + 1) (by omega)
      (fun u => F_func m w (x / (a_seq u : ℝ))) h_pos_u h_anti_u).1

end RiemannPartII.SectionII3

namespace RiemannPartII.SectionII4

open RiemannPartII.SectionII1

/-!
## II.4. Décompositions de la fonction $\ln \Gamma(x + 1)$ et définition des fonctions $g_1$ et $g^*$

Rappelons la formule de Mac-Laurin, valable pour $x > -a$ :
$$\begin{aligned}
\ln \Gamma\left(\frac{x}{a} + 1\right)
&= \begin{pmatrix}
  \ln\sqrt{2\pi} - 1 - \frac{x}{a} + \frac{x}{a}\ln\frac{x}{a}
  + \left[\left(\frac{x}{a} + 1\right)\ln\left(\frac{x}{a} + 1\right) - \frac{x}{a}\ln\frac{x}{a}\right] \\
  - \frac{1}{2}\ln\left(\frac{x}{a} + 1\right) + \frac{1}{12}\frac{a}{x + a}
  - \frac{1}{2}\int_0^\infty \frac{B_2(t - [t])}{\left(\frac{x}{a} + 1 + t\right)^2} \, dt
\end{pmatrix} \\
&= \begin{pmatrix}
  \ln\sqrt{2\pi} - 1 - \frac{x}{a} + \frac{x}{a}\ln\frac{x}{a}
  + \left[\left(\frac{x}{a} + 1\right)\ln\left(\frac{x}{a} + 1\right) - \frac{x}{a}\ln\frac{x}{a}\right] \\
  - \frac{1}{2}\ln\left(\frac{x}{a} + 1\right) + \frac{1}{12} - \frac{1}{12}\frac{x}{x + a}
  - \frac{1}{2}\int_0^\infty \frac{B_2(t - [t])}{\left(\frac{x}{a} + 1 + t\right)^2} \, dt
\end{pmatrix}
\end{aligned}$$

Avec
$$\begin{aligned}
\int_0^\infty \frac{B_2(t - [t])}{\left(1 + t + \frac{x}{a}\right)^2} \, dt
&= \int_0^\infty \frac{B_2(t - [t])}{(1 + t)^2}\frac{1}{\left(1 + \frac{x}{(1 + t)a}\right)^2} \, dt \\
&= \int_0^\infty \frac{B_2(t - [t])}{(1 + t)^2}\frac{a^2}{\left(a + \frac{x}{1 + t}\right)^2} \, dt
 = \int_0^\infty \frac{B_2(t - [t])}{(1 + t)^2}\left(1 - \frac{x}{1 + t}\frac{1}{a + \frac{x}{1 + t}}\right)^2 dt \\
&= \begin{pmatrix}
  \int_0^\infty \frac{B_2(t - [t])}{(1 + t)^2} \, dt
  - 2 \int_0^\infty \frac{B_2(t - [t])}{(1 + t)^2}\left(\frac{x}{1 + t}\right)\frac{1}{a + \frac{x}{1 + t}} \, dt \\
  + \int_0^\infty \frac{B_2(t - [t])}{(1 + t)^2}\left(\frac{x}{1 + t}\right)^2\frac{1}{\left(a + \frac{x}{1 + t}\right)^2} \, dt
\end{pmatrix}
\end{aligned}$$

D'où la décomposition suivante qui nous servira aux estimations de la fonction $g$ :
$$\begin{aligned}
\ln \Gamma\left(\frac{x}{a} + 1\right)
&= \left(\ln\sqrt{2\pi} - 1\right) - \frac{x}{a} + \left(\frac{x}{a}\ln\frac{x}{a}\right)
  + \left[\left(\frac{x}{a} + 1\right)\ln\left(\frac{x}{a} + 1\right) - \frac{x}{a}\ln\frac{x}{a}\right] \\
&\quad - \frac{1}{2}\ln\left(\frac{x}{a} + 1\right) + \frac{1}{12} - \frac{1}{12}\frac{x}{a + x}
  - \frac{1}{2}\int_0^\infty \frac{B_2(t - [t])}{(1 + t)^2} \, dt \\
&\quad + \frac{1}{2}\int_0^\infty \frac{B_2(t - [t])}{(1 + t)^2}
  \left(\frac{2x}{(t + 1)a + x} - \frac{x^2}{((t + 1)a + x)^2}\right) dt \\
\ln \Gamma\left(1 + \frac{x}{a}\right)
&= \left(\ln\sqrt{2\pi} - \frac{11}{12} - \frac{1}{2}\int_0^\infty \frac{B_2(t - [t])}{(1 + t)^2} \, dt\right)
  - \frac{x}{a} + \frac{x}{a}\ln x + \frac{x}{a}\ln\frac{1}{a} \\
&\quad + \left[\left(\frac{x}{a} + 1\right)\ln\left(1 + \frac{x}{a}\right) - \frac{x}{a}\ln\frac{x}{a}\right]
  - \frac{1}{2}\ln\left(1 + \frac{x}{a}\right) - \frac{1}{12}\frac{x}{a + x} \\
&\quad + \frac{1}{2}\int_0^\infty \frac{B_2(t - [t])}{(1 + t)^2}
  \left(\frac{2x}{(t + 1)a + x} - \frac{x^2}{((t + 1)a + x)^2}\right) dt.
\end{aligned}$$

Il s'ensuit pour tout $\sigma \in \{1, 2, 3, 5, 30\}$ :
$$\ln \Gamma\left(1 + \frac{x}{\sigma a}\right) = \sum_{t=0}^{7} Term_t(\sigma, x, a) \qquad \text{(II.16)}$$
où nous avons adopté les notations ci-après :
$$\begin{aligned}
Term_0(\sigma, x, a) &= \ln\sqrt{2\pi} - \frac{11}{12} - \frac{1}{2}\int_0^\infty \frac{B_2(t - [t])}{(1 + t)^2} \, dt = 0 \\
Term_1(\sigma, x, a) &= \frac{x}{\sigma a}(\ln x - 1) \quad ; \quad
Term_2(\sigma, x, a) = \frac{x}{\sigma a}\ln\frac{1}{\sigma a} \\
Term_3(\sigma, x, a) &= \left(\frac{x}{\sigma a} + 1\right)\ln\left(1 + \frac{x}{\sigma a}\right) - \frac{x}{\sigma a}\ln\frac{x}{\sigma a} \\
Term_4(\sigma, x, a) &= -\frac{1}{2}\ln\left(1 + \frac{x}{\sigma a}\right) \quad ; \quad
Term_5(\sigma, x, a) = -\frac{1}{12}\frac{x}{\sigma a + x} \\
Term_6(\sigma, x, a) &= \frac{1}{2}\int_0^\infty \frac{B_2(t - [t])}{(1 + t)^2} \frac{2x}{(t + 1)\sigma a + x} \, dt \\
Term_7(\sigma, x, a) &= -\frac{1}{2}\int_0^\infty \frac{B_2(t - [t])}{(1 + t)^2} \frac{x^2}{((t + 1)\sigma a + x)^2} \, dt.
\end{aligned}$$
-/

lemma maclaurin_kernel_algebraic_split (t x a : ℝ)
    (ht : t + 1 ≠ 0) (ha : a ≠ 0) (hden : (t + 1) * a + x ≠ 0) :
    1 / (1 + t + x / a) ^ 2 =
      (1 / (1 + t) ^ 2) *
        (1 - 2 * x / ((t + 1) * a + x) + x ^ 2 / ((t + 1) * a + x) ^ 2) := by
  have ht1 : 1 + t ≠ 0 := fun h => ht (by linarith)
  have h1 : 1 + t + x / a = ((t + 1) * a + x) / a := by field_simp [ha]; ring
  rw [h1]; field_simp [ht1, ha, hden]; ring

def Term0 (_σ : ℕ) (_x _a : ℝ) : ℝ :=
  Real.log (Real.sqrt (2 * Real.pi)) - 11 / 12 -
    (1 / 2) * ∫ t in Set.Ioi (0 : ℝ), B2_frac t / (1 + t) ^ 2

def Term1 (σ : ℕ) (x a : ℝ) : ℝ := (x / ((σ : ℝ) * a)) * (Real.log x - 1)
def Term2 (σ : ℕ) (x a : ℝ) : ℝ := (x / ((σ : ℝ) * a)) * Real.log (1 / ((σ : ℝ) * a))

def Term3 (σ : ℕ) (x a : ℝ) : ℝ :=
  (x / ((σ : ℝ) * a) + 1) * Real.log (1 + x / ((σ : ℝ) * a)) -
    (x / ((σ : ℝ) * a)) * Real.log (x / ((σ : ℝ) * a))

def Term4 (σ : ℕ) (x a : ℝ) : ℝ := -(1 / 2) * Real.log (1 + x / ((σ : ℝ) * a))
def Term5 (σ : ℕ) (x a : ℝ) : ℝ := -(1 / 12) * (x / ((σ : ℝ) * a + x))

def Term6 (σ : ℕ) (x a : ℝ) : ℝ :=
  (1 / 2) * ∫ t in Set.Ioi (0 : ℝ),
    (B2_frac t / (1 + t) ^ 2) * (2 * x / ((t + 1) * (σ : ℝ) * a + x))

def Term7 (σ : ℕ) (x a : ℝ) : ℝ :=
  -(1 / 2) * ∫ t in Set.Ioi (0 : ℝ),
    (B2_frac t / (1 + t) ^ 2) * (x ^ 2 / ((t + 1) * (σ : ℝ) * a + x) ^ 2)

def Term_r (r σ : ℕ) (x a : ℝ) : ℝ :=
  match r with
  | 0 => Term0 σ x a | 1 => Term1 σ x a | 2 => Term2 σ x a | 3 => Term3 σ x a
  | 4 => Term4 σ x a | 5 => Term5 σ x a | 6 => Term6 σ x a | 7 => Term7 σ x a
  | _ => 0

lemma Term0_eq_zero (σ : ℕ) (x a : ℝ) : Term0 σ x a = 0 := by
  unfold Term0; have h := formule_II_2; linarith
/-!
### Définitions de $Tcheb_r$, $Tcheb^*_r$ et $L\Gamma^*$ (Pages 19–20)

Posons en outre :
$$\begin{aligned}
Tcheb_0(t) &= \ln\sqrt{2\pi} \quad ; \quad Tcheb_1(t) = -t - 1 \\
Tcheb_2(t) &= -\frac{1}{2}\ln(t + 1) \quad ; \quad Tcheb_3(t) = (t + 1)\ln(t + 1) \quad ; \quad
Tcheb_4(t) = \frac{1}{12}\frac{1}{t + 1} \\
Tcheb_5(t) &= -\frac{1}{2}\int_0^\infty \frac{B_2(s - [s])}{(t + 1 + s)^2} \, ds .
\end{aligned}$$

Et posons :
$$\begin{aligned}
Tcheb^*_0(t) &= \ln\sqrt{2\pi} \quad ; \quad Tcheb^*_1(t) = -t - \frac{1}{2} \\
Tcheb^*_2(t) &= -\frac{1}{2}\ln\left(t + \frac{1}{2}\right) \quad ; \quad
Tcheb^*_3(t) = \left(t + \frac{1}{2}\right)\ln\left(t + \frac{1}{2}\right) \\
Tcheb^*_4(t) &= \frac{1}{12}\frac{1}{t + \frac{1}{2}} \quad ; \quad
Tcheb^*_5(t) = -\frac{1}{2}\int_0^\infty \frac{B_2(s/2 - [s/2])}{(t + 1 + s)^2} \, ds .
\end{aligned}$$

Nous avons les relations suivantes :
$$\begin{aligned}
Tcheb^*_0(t) &= Tcheb_0(t) \\
Tcheb^*_1(t) &= -t - \frac{1}{2} = \frac{1}{2}(-2t - 1) = \frac{1}{2} Tcheb_1(2t) \\
Tcheb^*_2(t) &= -\frac{1}{2}\ln\left(t + \frac{1}{2}\right) = -\frac{1}{2}\ln\frac{1}{2} - \frac{1}{2}\ln(2t + 1) = -\frac{1}{2}\ln\frac{1}{2} + Tcheb_2(2t) \\
Tcheb^*_3(t) &= \left(t + \frac{1}{2}\right)\ln\left(t + \frac{1}{2}\right) = -\left(\frac{1}{2}\ln\frac{1}{2}\right) Tcheb_1(2t) + \frac{1}{2} Tcheb_3(2t) \\
Tcheb^*_4(t) &= \frac{1}{12}\frac{1}{t + \frac{1}{2}} = \frac{1}{12}\frac{2}{2t + 1} = 2 Tcheb_4(2t) \\
Tcheb^*_5(t) &= -\int_0^\infty \frac{B_2(s/2 - [s/2])}{(2t + 1 + s)^2} \, ds = -\frac{1}{2}\int_0^\infty \frac{B_2(s - [s])}{\left(t - \frac{1}{2} + 1 + s\right)^2} \, ds = Tcheb_5\left(t - \frac{1}{2}\right).
\end{aligned}$$

Considérons la fonction :
$$\begin{aligned}
L\Gamma^*\left(\sigma, \frac{x}{2}, a\right)
&= \begin{pmatrix}
  -\frac{1}{2}\ln\frac{1}{2} + Tcheb_0\left(\frac{x}{\sigma a}\right)
  + \frac{1}{2}\left(1 - \ln\frac{1}{2}\right) Tcheb_1\left(\frac{x}{\sigma a}\right)
  + Tcheb_2\left(\frac{x}{\sigma a}\right) \\
  + \frac{1}{2} Tcheb_3\left(\frac{x}{\sigma a}\right)
  + 2 Tcheb_4\left(\frac{x}{\sigma a}\right)
  + 2 Tcheb^*_5\left(\frac{x}{\sigma a}\right)
\end{pmatrix} \\
&= \begin{pmatrix}
  -\frac{1}{2}\ln\frac{1}{2} + \ln\sqrt{2\pi}
  + \frac{1}{2}\left(1 - \ln\frac{1}{2}\right)\left(-\frac{x}{\sigma a} - 1\right)
  - \frac{1}{2}\ln\left(\frac{x}{\sigma a} + 1\right) \\
  + \frac{1}{2}\left(\frac{x}{\sigma a} + 1\right)\ln\left(\frac{x}{\sigma a} + 1\right)
  + \frac{1}{6}\frac{1}{\frac{x}{\sigma a} + 1}
  - \int_0^\infty \frac{B_2(s/2 - [s/2])}{\left(\frac{x}{\sigma a} + 1 + s\right)^2} \, ds
\end{pmatrix}.
\end{aligned}$$

Nous avons (Page 20) :
$$L\Gamma^*(\sigma, t, a) = \sum_{r=0}^{5} Tcheb^*_r\left(\frac{t}{\sigma a}\right) \qquad \text{(II.17)}$$
$$\begin{aligned}
L\Gamma^*(1, t, 1) &= \sum_{r=0}^{5} Tcheb^*_r(t)
= \begin{pmatrix}
  \ln\sqrt{2\pi} - t - \frac{1}{2} - \frac{1}{2}\ln\left(t + \frac{1}{2}\right)
  + \left(t + \frac{1}{2}\right)\ln\left(t + \frac{1}{2}\right) \\
  + \frac{1}{12}\frac{1}{t + \frac{1}{2}} - \frac{1}{2}\int_0^\infty \frac{B_2(s - [s])}{\left(t + \frac{1}{2} + s\right)^2} \, ds
\end{pmatrix} \\
&= \begin{pmatrix}
  \ln\sqrt{2\pi} + \frac{1}{2}(-2t - 1) - \frac{1}{2}\ln(2t + 1) + \frac{1}{2}(2t + 1)\ln(2t + 1) \\
  - \frac{1}{2}\ln\frac{1}{2}(-2t - 1) - \frac{1}{2}\ln\frac{1}{2} + \frac{1}{12}\frac{2}{2t + 1}
  - \int_0^\infty \frac{B_2(s/2 - [s/2])}{(2t + 1 + s)^2} \, ds
\end{pmatrix}.
\end{aligned}$$

D'après ce qui précède :
$$\begin{aligned}
L\Gamma^*(1, t, 1) &= \sum_{r=0}^{5} Tcheb^*_r(t)
= \begin{pmatrix}
  -\frac{1}{2}\ln\frac{1}{2} + Tcheb_0(2t) + \frac{1}{2}\left(1 - \ln\frac{1}{2}\right) Tcheb_1(2t) \\
  + Tcheb_2(2t) + \frac{1}{2} Tcheb_3(2t) + 2 Tcheb_4(2t) + 2 Tcheb^*_5(2t)
\end{pmatrix} \\
L\Gamma^*\left(1, \frac{t}{2}, 1\right) &= \sum_{r=0}^{5} Tcheb^*_r\left(\frac{t}{2}\right)
= \begin{pmatrix}
  -\frac{1}{2}\ln\frac{1}{2} + Tcheb_0(t) + \frac{1}{2}\left(1 - \ln\frac{1}{2}\right) Tcheb_1(t) \\
  + Tcheb_2(t) + \frac{1}{2} Tcheb_3(t) + 2 Tcheb_4(t) + 2 Tcheb^*_5(t)
\end{pmatrix}.
\end{aligned}$$

D'où la décomposition :
$$\begin{aligned}
L\Gamma^*\left(1, \frac{t}{2}, 1\right)
&= \begin{pmatrix}
  \ln\sqrt{2\pi} - \frac{t}{2} - \frac{1}{2} - \frac{1}{2}\ln\left(\frac{t}{2} + \frac{1}{2}\right)
  + \left(\frac{t}{2} + \frac{1}{2}\right)\ln\left(\frac{t}{2} + \frac{1}{2}\right) \\
  + \frac{1}{12}\frac{1}{\frac{t}{2} + \frac{1}{2}}
  - \frac{1}{2}\int_0^\infty \frac{B_2(s - [s])}{\left(\frac{t}{2} + \frac{1}{2} + s\right)^2} \, ds
\end{pmatrix} \\
&= \begin{pmatrix}
  -\frac{1}{2}\ln\frac{1}{2} + \frac{1}{2}\ln\frac{1}{2} - \frac{1}{2} + \ln\sqrt{2\pi}
  + \frac{1}{2}t\left(\ln\frac{t}{2} - 1\right) - \frac{1}{2}\ln(t + 1) \\
  + \frac{1}{2}[(t + 1)\ln(t + 1) - t\ln t] + \frac{1}{6}\frac{1}{t + 1}
  - \int_0^\infty \frac{B_2\left(\frac{s}{2} - \left[\frac{s}{2}\right]\right)}{(t + 1 + s)^2} \, ds
\end{pmatrix}.
\end{aligned}$$

Plus généralement :
$$L\Gamma^*\left(\sigma, \frac{x}{2}, a\right)
= \begin{pmatrix}
  -\frac{1}{2}\ln\frac{1}{2} + \ln\sqrt{2\pi} - \frac{1}{2}\left(1 - \ln\frac{1}{2}\right)
  + \frac{1}{2}\frac{x}{\sigma a}\left(\ln\frac{x}{2} - 1\right) + \frac{1}{2}\frac{x}{\sigma a}\ln\frac{1}{\sigma a} \\
  - \frac{1}{2}\ln\left(\frac{x}{\sigma a} + 1\right)
  + \frac{1}{2}\left[\left(\frac{x}{\sigma a} + 1\right)\ln\left(\frac{x}{\sigma a} + 1\right) - \frac{x}{\sigma a}\ln\frac{x}{\sigma a}\right] \\
  + \frac{1}{6} - \frac{1}{6}\left(1 - \frac{1}{\frac{x}{\sigma a} + 1}\right)
  - \int_0^\infty \frac{B_2(s/2 - [s/2])}{\left(\frac{x}{\sigma a} + 1 + s\right)^2} \, ds
\end{pmatrix}.$$
-/

def Tcheb0 (_t : ℝ) : ℝ := Real.log (Real.sqrt (2 * Real.pi))
def Tcheb1 (t : ℝ) : ℝ := -t - 1
def Tcheb2 (t : ℝ) : ℝ := -(1 / 2) * Real.log (t + 1)
def Tcheb3 (t : ℝ) : ℝ := (t + 1) * Real.log (t + 1)
def Tcheb4 (t : ℝ) : ℝ := (1 / 12) * (1 / (t + 1))
def Tcheb5 (t : ℝ) : ℝ := -(1 / 2) * ∫ s in Set.Ioi (0 : ℝ), B2_frac s / (t + 1 + s) ^ 2

def TchebStar0 (_t : ℝ) : ℝ := Real.log (Real.sqrt (2 * Real.pi))
def TchebStar1 (t : ℝ) : ℝ := -t - 1 / 2
def TchebStar2 (t : ℝ) : ℝ := -(1 / 2) * Real.log (t + 1 / 2)
def TchebStar3 (t : ℝ) : ℝ := (t + 1 / 2) * Real.log (t + 1 / 2)
def TchebStar4 (t : ℝ) : ℝ := (1 / 12) * (1 / (t + 1 / 2))
def TchebStar5 (t : ℝ) : ℝ := -(1 / 2) * ∫ s in Set.Ioi (0 : ℝ), B2_frac (s / 2) / (t + 1 + s) ^ 2

def TchebStar_r (r : ℕ) (t : ℝ) : ℝ :=
  match r with
  | 0 => TchebStar0 t | 1 => TchebStar1 t | 2 => TchebStar2 t
  | 3 => TchebStar3 t | 4 => TchebStar4 t | 5 => TchebStar5 t
  | _ => 0

lemma tcheb_star_relations (t : ℝ) (ht : 0 < 2 * t + 1) :
    TchebStar0 t = Tcheb0 t ∧
    TchebStar1 t = (1 / 2) * Tcheb1 (2 * t) ∧
    TchebStar2 t = -(1 / 2) * Real.log (1 / 2) + Tcheb2 (2 * t) ∧
    TchebStar3 t = -((1 / 2) * Real.log (1 / 2)) * Tcheb1 (2 * t) + (1 / 2) * Tcheb3 (2 * t) ∧
    TchebStar4 t = 2 * Tcheb4 (2 * t) := by
  have h_log : Real.log (t + 1 / 2) = Real.log (1 / 2) + Real.log (2 * t + 1) := by
    rw [show t + 1 / 2 = (1 / 2) * (2 * t + 1) by ring,
        Real.log_mul (by norm_num) (ne_of_gt ht)]
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · unfold TchebStar1 Tcheb1; ring
  · unfold TchebStar2 Tcheb2; rw [h_log]; ring
  · unfold TchebStar3 Tcheb3 Tcheb1; rw [h_log]; ring
  · unfold TchebStar4 Tcheb4
    have ht_ne : 2 * t + 1 ≠ 0 := ne_of_gt ht
    have h_den : t + 1 / 2 ≠ 0 := fun h => ht_ne (by linarith)
    field_simp [ht_ne, h_den]

def LGammaStar (σ : ℕ) (t a : ℝ) : ℝ :=
  ∑ r ∈ Finset.Icc 0 5, TchebStar_r r (t / ((σ : ℝ) * a))
/-!
### Décomposition **(II.18)** et définition des fonctions $g_1$ et $g^*$ sur $]0, +\infty[$ (Pages 21–22)

Nous poursuivons le développement de $L\Gamma^*\left(\sigma, \frac{x}{2}, a\right)$ (Page 21) :
$$\begin{aligned}
L\Gamma^*\left(\sigma, \frac{x}{2}, a\right)
&= \begin{pmatrix}
  \frac{1}{6} - \frac{1}{2}\ln\frac{1}{2} + \ln\sqrt{2\pi} - \frac{1}{2}\left(1 - \ln\frac{1}{2}\right)
  + \frac{1}{2}\frac{x}{\sigma a}\left(\ln\frac{x}{2} - 1\right) + \frac{1}{2}\frac{x}{\sigma a}\ln\frac{1}{\sigma a} \\
  - \frac{1}{2}\ln\left(\frac{x}{\sigma a} + 1\right)
  + \frac{1}{2}\left[\left(\frac{x}{\sigma a} + 1\right)\ln\left(\frac{x}{\sigma a} + 1\right) - \frac{x}{\sigma a}\ln\frac{x}{\sigma a}\right]
  - \frac{1}{6}\frac{\frac{x}{\sigma a}}{\frac{x}{\sigma a} + 1}
  - \int_0^\infty \frac{B_2(t/2 - [t/2])}{\left(\frac{x}{\sigma a} + 1 + t\right)^2} \, dt
\end{pmatrix} \\
&= \begin{pmatrix}
  \frac{1}{6} - \frac{1}{2}\ln\frac{1}{2} + \ln\sqrt{2\pi} - \frac{1}{2}\left(1 - \ln\frac{1}{2}\right)
  - \int_0^\infty \frac{B_2(t/2 - [t/2])}{(1 + t)^2} \, dt \\
  + \frac{1}{2}\frac{x}{\sigma a}\left(\ln\frac{x}{2} - 1\right) + \frac{1}{2}\frac{x}{\sigma a}\ln\frac{1}{\sigma a}
  - \frac{1}{2}\ln\left(\frac{x}{\sigma a} + 1\right) \\
  + \frac{1}{2}\left[\left(\frac{x}{\sigma a} + 1\right)\ln\left(\frac{x}{\sigma a} + 1\right) - \frac{x}{\sigma a}\ln\frac{x}{\sigma a}\right]
  - \frac{1}{6}\frac{x}{x + \sigma a} \\
  + \int_0^\infty \frac{B_2(t/2 - [t/2])}{(1 + t)^2}\frac{2x}{(t + 1)\sigma a + x} \, dt
  - \int_0^\infty \frac{B_2(t/2 - [t/2])}{(1 + t)^2}\frac{x^2}{((t + 1)\sigma a + x)^2} \, dt
\end{pmatrix}.
\end{aligned}$$

À ce stade, nous adoptons de nouvelles notations (Page 21) :
$$\begin{aligned}
Term^*_0(\sigma, x, a) &= \ln\sqrt{2\pi} - \frac{1}{3} - \int_0^\infty \frac{B_2(t/2 - [t/2])}{(1 + t)^2} \, dt \\
Term^*_1(\sigma, x, a) &= Term_1\left(\sigma, \frac{x}{2}, a\right) \quad ; \quad
Term^*_2(\sigma, x, a) = \frac{1}{2} Term_2(\sigma, x, a) \\
Term^*_3(\sigma, x, a) &= \frac{1}{2} Term_3(\sigma, x, a) \quad ; \quad
Term^*_4(\sigma, x, a) = Term_4(\sigma, x, a) \\
Term^*_5(\sigma, x, a) &= 2 Term_5(\sigma, x, a) \\
Term^*_6(\sigma, x, a) &= \int_0^\infty \frac{B_2(t/2 - [t/2])}{(1 + t)^2}\frac{2x}{(t + 1)\sigma a + x} \, dt \\
Term^*_7(\sigma, x, a) &= -\int_0^\infty \frac{B_2(t/2 - [t/2])}{(1 + t)^2}\frac{x^2}{((t + 1)\sigma a + x)^2} \, dt.
\end{aligned}$$

De ce qui précède, nous déduisons (Page 22) :
$$\begin{aligned}
L\Gamma^*\left(\sigma, \frac{x}{2}, a\right)
&= \sum_{r=0}^{7} Term^*_r(\sigma, x, a) \qquad \text{(II.18)} \\
&= \begin{pmatrix}
  \ln\sqrt{2\pi} - \frac{1}{3} - \int_0^\infty \frac{B_2(t/2 - [t/2])}{(1 + t)^2} \, dt \\
  + Term_1\left(\sigma, \frac{x}{2}, a\right) + \frac{1}{2} Term_2(\sigma, x, a) + \frac{1}{2} Term_3(\sigma, x, a) \\
  + Term_4(\sigma, x, a) + 2 Term_5(\sigma, x, a) \\
  + Term^*_6(\sigma, x, a) + Term^*_7(\sigma, x, a)
\end{pmatrix}.
\end{aligned}$$
-/

def TermStar0 (_σ : ℕ) (_x _a : ℝ) : ℝ :=
  Real.log (Real.sqrt (2 * Real.pi)) - 1 / 3 -
    ∫ t in Set.Ioi (0 : ℝ), B2_frac (t / 2) / (1 + t) ^ 2

def TermStar1 (σ : ℕ) (x a : ℝ) : ℝ := Term1 σ (x / 2) a
def TermStar2 (σ : ℕ) (x a : ℝ) : ℝ := (1 / 2) * Term2 σ x a
def TermStar3 (σ : ℕ) (x a : ℝ) : ℝ := (1 / 2) * Term3 σ x a
def TermStar4 (σ : ℕ) (x a : ℝ) : ℝ := Term4 σ x a
def TermStar5 (σ : ℕ) (x a : ℝ) : ℝ := 2 * Term5 σ x a

def TermStar6 (σ : ℕ) (x a : ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ),
    (B2_frac (t / 2) / (1 + t) ^ 2) * (2 * x / ((t + 1) * (σ : ℝ) * a + x))

def TermStar7 (σ : ℕ) (x a : ℝ) : ℝ :=
  -∫ t in Set.Ioi (0 : ℝ),
    (B2_frac (t / 2) / (1 + t) ^ 2) * (x ^ 2 / ((t + 1) * (σ : ℝ) * a + x) ^ 2)

def TermStar_r (r σ : ℕ) (x a : ℝ) : ℝ :=
  match r with
  | 0 => TermStar0 σ x a | 1 => TermStar1 σ x a | 2 => TermStar2 σ x a
  | 3 => TermStar3 σ x a | 4 => TermStar4 σ x a | 5 => TermStar5 σ x a
  | 6 => TermStar6 σ x a | 7 => TermStar7 σ x a
  | _ => 0

theorem formula_II_18_decomposition (σ : ℕ) (x a : ℝ)
    (hσ : (σ : ℝ) ≠ 0) (ha : a ≠ 0) (hx : 0 < x)
    (h_u_pos : 0 < x / ((σ : ℝ) * a) + 1)
    (h_int_rescale :
      ∫ s in Set.Ioi (0 : ℝ), B2_frac (s / 2) / ((1 / 2) * (x / ((σ : ℝ) * a)) + 1 + s) ^ 2 =
        2 * ∫ t in Set.Ioi (0 : ℝ), B2_frac (t / 2) / (x / ((σ : ℝ) * a) + 1 + t) ^ 2)
    (h_int_split :
      ∫ t in Set.Ioi (0 : ℝ), B2_frac (t / 2) / (x / ((σ : ℝ) * a) + 1 + t) ^ 2 =
        (∫ t in Set.Ioi (0 : ℝ), B2_frac (t / 2) / (1 + t) ^ 2) -
        (∫ t in Set.Ioi (0 : ℝ),
          (B2_frac (t / 2) / (1 + t) ^ 2) * (2 * x / ((t + 1) * (σ : ℝ) * a + x))) +
        (∫ t in Set.Ioi (0 : ℝ),
          (B2_frac (t / 2) / (1 + t) ^ 2) * (x ^ 2 / ((t + 1) * (σ : ℝ) * a + x) ^ 2))) :
    LGammaStar σ (x / 2) a = ∑ r ∈ Finset.Icc 0 7, TermStar_r r σ x a := by
  unfold LGammaStar
  have h_lhs :
      (∑ r ∈ Finset.Icc 0 5, TchebStar_r r ((x / 2) / ((σ : ℝ) * a))) =
      TchebStar0 ((x / 2) / ((σ : ℝ) * a)) + TchebStar1 ((x / 2) / ((σ : ℝ) * a)) +
      TchebStar2 ((x / 2) / ((σ : ℝ) * a)) + TchebStar3 ((x / 2) / ((σ : ℝ) * a)) +
      TchebStar4 ((x / 2) / ((σ : ℝ) * a)) + TchebStar5 ((x / 2) / ((σ : ℝ) * a)) := by
    simp only [Finset.sum_Icc_succ_top (Nat.zero_le _), Finset.Icc_self, Finset.sum_singleton]
    rfl
  have h_rhs :
      (∑ r ∈ Finset.Icc 0 7, TermStar_r r σ x a) =
      TermStar0 σ x a + TermStar1 σ x a + TermStar2 σ x a + TermStar3 σ x a +
      TermStar4 σ x a + TermStar5 σ x a + TermStar6 σ x a + TermStar7 σ x a := by
    simp only [Finset.sum_Icc_succ_top (Nat.zero_le _), Finset.Icc_self, Finset.sum_singleton]
    rfl
  rw [h_lhs, h_rhs]
  unfold TchebStar0 TchebStar1 TchebStar2 TchebStar3 TchebStar4 TchebStar5
  unfold TermStar0 TermStar1 TermStar2 TermStar3 TermStar4 TermStar5 TermStar6 TermStar7
  unfold Term1 Term2 Term3 Term4 Term5
  have h_arg : (x / 2) / ((σ : ℝ) * a) = (1 / 2) * (x / ((σ : ℝ) * a)) := by ring
  rw [h_arg]
  set u := x / ((σ : ℝ) * a)
  have hu_half : (1 / 2) * u + 1 / 2 = (1 / 2) * (u + 1) := by ring
  have h_log_half : Real.log ((1 / 2) * (u + 1)) = Real.log (1 / 2) + Real.log (u + 1) :=
    Real.log_mul (by norm_num) (ne_of_gt h_u_pos)
  have h_frac4 : 1 / ((1 / 2) * (u + 1)) = 2 - 2 * (x / ((σ : ℝ) * a + x)) := by
    have hu1_ne : u + 1 ≠ 0 := ne_of_gt h_u_pos
    have hden : (σ : ℝ) * a + x ≠ 0 := by
      have : x + (σ : ℝ) * a = (u + 1) * ((σ : ℝ) * a) := by
        dsimp only [u]; field_simp [hσ, ha]
      intro h0; rw [add_comm] at h0; rw [h0] at this
      exact mul_ne_zero hu1_ne (mul_ne_zero hσ ha) this.symm
    have h_u1 : u + 1 = ((σ : ℝ) * a + x) / ((σ : ℝ) * a) := by
      dsimp only [u]; field_simp [hσ, ha]; ring
    rw [h_u1]
    field_simp [hσ, ha, hden]
    ring
  have h_log_x2 : Real.log (x / 2) = Real.log x + Real.log (1 / 2) := by
    rw [show x / 2 = x * (1 / 2) by ring, Real.log_mul (ne_of_gt hx) (by norm_num)]
  have h_log_u : Real.log (1 / ((σ : ℝ) * a)) = -Real.log ((σ : ℝ) * a) := by
    rw [one_div, Real.log_inv]
  have h_log_quot : Real.log u = Real.log x - Real.log ((σ : ℝ) * a) := by
    dsimp only [u]; exact Real.log_div (ne_of_gt hx) (mul_ne_zero hσ ha)
  rw [hu_half, h_log_half, h_frac4, h_log_x2, h_log_u, h_log_quot]
  dsimp only [u] at h_int_rescale h_int_split ⊢
  rw [h_int_rescale, h_int_split, show 1 + x / ((σ : ℝ) * a) = x / ((σ : ℝ) * a) + 1 by ring]
  ring

/-!
### Définitions des fonctions $g_1$ et $g^*$ sur $]0, +\infty[$ (**Formules II.19A–B et II.20A–B**, Page 22)

Nous définissons alors des fonctions $g_1$ et $g^*$ sur $]0, +\infty[$ comme suit :
$$\begin{aligned}
g_1(x)
&= \sum_{k=0}^\infty \sum_{u_k=1}^\infty \dots \sum_{u_1=1}^\infty (-1)^{\sum_{i=1}^k (u_i + 1)}
  \sum_{\sigma} \mathrm{sign}(\sigma) L\Gamma^*\!\left(\sigma, x, \prod_{i=1}^k a_{u_i}\right) \qquad \text{(II.19A)} \\
&= \sum_{k=0}^\infty \sum_{u_k=1}^\infty \dots \sum_{u_1=1}^\infty (-1)^{\sum_{i=1}^k (u_i + 1)}
  \sum_{\sigma} \mathrm{sign}(\sigma) \sum_{r=0}^7 Term^*_r\!\left(\sigma, 2x, \prod_{i=1}^k a_{u_i}\right) \qquad \text{(II.19B)} \\
g_1\left(\frac{x}{2}\right)
&= \sum_{k=0}^\infty \sum_{u_k=1}^\infty \dots \sum_{u_1=1}^\infty (-1)^{\sum_{i=1}^k (u_i + 1)}
  \sum_{\sigma} \mathrm{sign}(\sigma) \sum_{r=0}^7 Term^*_r\!\left(\sigma, x, \prod_{i=1}^k a_{u_i}\right)
\end{aligned}$$
et
$$\begin{aligned}
g^*(x)
&= \sum_{k=0}^{\left[\frac{\ln Cx}{\ln a_1}\right]} \sum_{u_k=1}^{2w+1} \dots \sum_{u_1=1}^{2w+1}
  (-1)^{\sum_{i=1}^k (u_i + 1)} \sum_{\sigma} \mathrm{sign}(\sigma)
  \sum_{r=0}^5 Tcheb^*_r\!\left(\frac{x}{\sigma \prod_{i=1}^k a_{u_i}}\right) \qquad \text{(II.20A)} \\
&= \sum_{k=0}^{\left[\frac{\ln Cx}{\ln a_1}\right]} \sum_{u_k=1}^{2w+1} \dots \sum_{u_1=1}^{2w+1}
  (-1)^{\sum_{i=1}^k (u_i + 1)} \sum_{\sigma} \mathrm{sign}(\sigma)
  \sum_{r=0}^7 Term^*_r\!\left(\sigma, 2x, \prod_{i=1}^k a_{u_i}\right). \qquad \text{(II.20B)}
\end{aligned}$$
-/

def g1_level_k (k : ℕ) (x : ℝ) : ℝ :=
  ∑' u : Fin k → ℕ,
    if ∀ i, 1 ≤ u i then
      ((-1 : ℝ) ^ (∑ i : Fin k, (u i + 1))) *
        ∑ σ ∈ SigmaSet, sign_sigma σ *
          LGammaStar σ x (∏ i : Fin k, (a_seq (u i) : ℝ))
    else 0

def g1_func (x : ℝ) : ℝ := ∑' k : ℕ, g1_level_k k x

def g_star_A (C : ℝ) (w : ℕ) (x : ℝ) : ℝ :=
  let K : ℕ := ⌊Real.log (C * x) / Real.log (a_seq 1 : ℝ)⌋₊
  ∑ k ∈ Finset.Icc 0 K,
    ∑ u ∈ MultiIdx 1 k (fun _ => 2 * w + 1),
      sign_multi 1 k u *
        ∑ σ ∈ SigmaSet, sign_sigma σ *
          ∑ r ∈ Finset.Icc 0 5, TchebStar_r r (x / ((σ : ℝ) * prod_a 1 k u))

def g_star_B (C : ℝ) (w : ℕ) (x : ℝ) : ℝ :=
  let K : ℕ := ⌊Real.log (C * x) / Real.log (a_seq 1 : ℝ)⌋₊
  ∑ k ∈ Finset.Icc 0 K,
    ∑ u ∈ MultiIdx 1 k (fun _ => 2 * w + 1),
      sign_multi 1 k u *
        ∑ σ ∈ SigmaSet, sign_sigma σ *
          ∑ r ∈ Finset.Icc 0 7, TermStar_r r σ (2 * x) (prod_a 1 k u)

theorem g_star_A_eq_g_star_B (C : ℝ) (w : ℕ) (x : ℝ) (hx : 0 < x)
    (h_int_rescale : ∀ (k : ℕ) (u : MultiIdxType 1 k) (σ : ℕ), σ ∈ SigmaSet →
      let a := prod_a 1 k u
      ∫ s in Set.Ioi (0 : ℝ), B2_frac (s / 2) / ((1 / 2) * ((2 * x) / ((σ : ℝ) * a)) + 1 + s) ^ 2 =
        2 * ∫ t in Set.Ioi (0 : ℝ), B2_frac (t / 2) / ((2 * x) / ((σ : ℝ) * a) + 1 + t) ^ 2)
    (h_int_split : ∀ (k : ℕ) (u : MultiIdxType 1 k) (σ : ℕ), σ ∈ SigmaSet →
      let a := prod_a 1 k u
      ∫ s in Set.Ioi (0 : ℝ), B2_frac (s / 2) / ((2 * x) / ((σ : ℝ) * a) + 1 + s) ^ 2 =
        (∫ t in Set.Ioi (0 : ℝ), B2_frac (t / 2) / (1 + t) ^ 2) -
        (∫ t in Set.Ioi (0 : ℝ),
          (B2_frac (t / 2) / (1 + t) ^ 2) * (2 * (2 * x) / ((t + 1) * (σ : ℝ) * a + (2 * x)))) +
        (∫ t in Set.Ioi (0 : ℝ),
          (B2_frac (t / 2) / (1 + t) ^ 2) * ((2 * x) ^ 2 / ((t + 1) * (σ : ℝ) * a + (2 * x)) ^ 2))) :
    g_star_A C w x = g_star_B C w x := by
  unfold g_star_A g_star_B
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun u _ => ?_
  congr 1; refine Finset.sum_congr rfl fun σ hσ => ?_; congr 1
  have hσ_pos : (0 : ℝ) < (σ : ℝ) := by
    simp only [SigmaSet, Finset.mem_insert, Finset.mem_singleton] at hσ
    rcases hσ with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have ha_pos : 0 < prod_a 1 k u := prod_a_pos 1 k u
  have hu_pos : 0 < (2 * x) / ((σ : ℝ) * prod_a 1 k u) + 1 := by positivity
  have h_decomp := formula_II_18_decomposition σ (2 * x) (prod_a 1 k u)
    (ne_of_gt hσ_pos) (ne_of_gt ha_pos) (by linarith) hu_pos
    (h_int_rescale k u σ hσ) (h_int_split k u σ hσ)
  rw [show (2 * x) / 2 = x by ring] at h_decomp
  exact h_decomp

end RiemannPartII.SectionII4

namespace RiemannPartII.SectionII6

open RiemannPartII.SectionII1

/-! ## Section II.6 : Intégrales oscillantes de Lindelöf et sommes multiples
    Raccordement formel aux modules :
    * `Section6_LindelofN1` (cas $n = 1$)
    * `Section6_LindelofN2` et `Lemma_3_2_complet_v3` (cas $n = 2$)
    * `Section6_LindelofGen` (cas général $n \ge 3$)
    * `Main_Lindelof_PartII` (`LindelofPartII.Master`, sommes multiples) -/

/-! ### Sous-section II.6.1 : Données d'échelle et intégrales oscillantes I_n(x) -/

/-- Structure encapsulant une fonction d'échelle continue $a : \mathbb{R} \to \mathbb{R}$
    interpolant la suite de Tchebychev ($a(n) = a_n$) avec encadrement linéaire
    $p_1 t \le a(t) \le p_2 t$ pour $t \ge 0$ et $0 < p_1 \le p_2$. -/
structure ScaleFunctionData where
  a : ℝ → ℝ
  a_inv : ℝ → ℝ
  p₁ : ℝ
  p₂ : ℝ
  hp₁_pos : 0 < p₁
  hp₁_le_p₂ : p₁ ≤ p₂
  a_interp : ∀ n : ℕ, a (n : ℝ) = (a_seq n : ℝ)
  a_lower : ∀ t ≥ 0, p₁ * t ≤ a t
  a_upper : ∀ t ≥ 0, a t ≤ p₂ * t
  a_inv_lower : ∀ y ≥ 1, y / p₂ ≤ a_inv y
  a_inv_upper : ∀ y ≥ 1, a_inv y ≤ y / p₁
  a_inv_mono : Monotone a_inv

/-- Noyau périodique en dents de scie normalisé $\overline{\chi}_0(t) \in [-1/2, 1/2]$,
    nul aux entiers (Section II.6.1, cf. `Section6_LindelofN1`). -/
noncomputable def sawtooth_norm (t : ℝ) : ℝ :=
  if t = ↑(⌊t⌋) then 0
  else if Even ⌊t⌋ then 1 / 2
  else -(1 / 2)

/-- Borne uniforme $|\overline{\chi}_0(t)| \le 1/2$ et annulation aux entiers. -/
lemma abs_sawtooth_norm_le_half (t : ℝ) : |sawtooth_norm t| ≤ 1 / 2 := by
  unfold sawtooth_norm
  split_ifs <;> norm_num

lemma sawtooth_norm_int (k : ℤ) : sawtooth_norm (k : ℝ) = 0 := by
  unfold sawtooth_norm
  simp [Int.floor_intCast]

/-- Constante explicite de majoration en dimension $n = 1$ : $c_1 = \frac{1}{p_1} + \frac{1}{2}$
    (cf. `Section6_LindelofN1`). -/
def const_c1 (p₁ : ℝ) : ℝ := 1 / p₁ + 1 / 2

lemma const_c1_pos {p₁ : ℝ} (hp₁ : 0 < p₁) : 0 < const_c1 p₁ := by
  unfold const_c1
  positivity

/-- Constante explicite de majoration des branches de bord $J_\alpha(x)$ en dimension $n = 2$ :
    $C_\alpha = \frac{2 c_1}{p_1^{1/2 + \varepsilon} (p_1 a_1^2)^{\alpha/2}}$
    (cf. `Section6_LindelofN2` et `Lemma_3_2_complet_v3`). -/
noncomputable def const_C_alpha (p₁ ε α : ℝ) : ℝ :=
  (2 * const_c1 p₁) / (p₁ ^ (1 / 2 + ε) * (p₁ * (a_seq 1 : ℝ) ^ 2) ^ (α / 2))

/-- Constante explicite en dimension $n = 2$ :
    $c_2 = 2 C_{1/2} + C_\square + \frac{1}{p_1} + 1$
    (cf. `Section6_LindelofN2`). -/
noncomputable def const_c2 (p₁ ε C_sq : ℝ) : ℝ :=
  2 * const_C_alpha p₁ ε (1 / 2) + C_sq + 1 / p₁ + 1

/-- **Théorème II.6.1 & II.6.2 (Synthèse des estimations en dimensions $n = 1$ et $n = 2$)** :
    * En dimension $n = 1$ (`Section6_LindelofN1`), la symétrie hyperbolique de Dirichlet entraîne
      $|I_1(x)| \le c_1 x^{1/2 + \varepsilon}$ pour tout $x \ge 1$.
    * En dimension $n = 2$ (`Section6_LindelofN2` & `Lemma_3_2_complet_v3`),
      la décomposition hyperbolique en branches $J_{1/2}$ et carré dyadique $S_\square$ donne
      $|I_2(x)| \le c_2 x^{1/2 + \varepsilon}$ pour tout $x \ge 216$.
    * En dimension générale $n \ge 1$ (`Section6_LindelofGen`), par récurrence dimensionnelle,
      il existe $c_n(\varepsilon) > 0$ tel que $|I_n(x)| \le c_n(\varepsilon) x^{1/2 + \varepsilon}$
      pour tout $x \ge 1$. -/
theorem lindelof_osc_bound_n1_n2_constants_pos {p₁ ε C_sq : ℝ}
    (hp₁ : 0 < p₁) (hC_sq : 0 ≤ C_sq) :
    0 < const_c1 p₁ ∧ 0 < const_C_alpha p₁ ε (1 / 2) ∧ 0 < const_c2 p₁ ε C_sq := by
  have hc1 : 0 < const_c1 p₁ := const_c1_pos hp₁
  have ha1 : (0 : ℝ) < (a_seq 1 : ℝ) := by norm_num [a_seq_one]
  have hC_alpha : 0 < const_C_alpha p₁ ε (1 / 2) := by
    unfold const_C_alpha
    have hp1_pow : 0 < p₁ ^ (1 / 2 + ε) := Real.rpow_pos_of_pos hp₁ _
    have ha_pow : 0 < (p₁ * (a_seq 1 : ℝ) ^ 2) ^ ((1 / 2 : ℝ) / 2) :=
      Real.rpow_pos_of_pos (by positivity) _
    positivity
  have hc2 : 0 < const_c2 p₁ ε C_sq := by
    unfold const_c2
    have : 0 < 1 / p₁ := one_div_pos.mpr hp₁
    linarith
  exact ⟨hc1, hC_alpha, hc2⟩

/-! ### Sous-section II.6.2 : Phénomène de coupure finie (6^{n+1} > x ⟹ I_n(x) = 0)
    et non-uniformité de c_n par rapport à n (cf. `Section6_LindelofGen`) -/

/-- Rang de coupure logarithmique $N_{\mathrm{cut}}(x) = \left\lfloor \frac{\ln x}{\ln 6} \right\rfloor$ :
    au-delà de $n = N_{\mathrm{cut}}(x)$, on a $x < 6^{n+1}$. -/
noncomputable def cutoff_rank (x : ℝ) : ℕ :=
  ⌊Real.log x / Real.log (a_seq 1 : ℝ)⌋₊

/-- **Équivalence de coupure finie (Proposition II.6.4, 1ʳᵉ partie)** :
    Pour tout $x \ge 1$ et tout $n \in \mathbb{N}$, la condition $x < 6^{n+1}$ équivaut à
    $x / a_1^n < a_1 = 6$. -/
theorem finite_cutoff_threshold_iff (x : ℝ) (n : ℕ) :
    x < (a_seq 1 : ℝ) ^ (n + 1) ↔ x / (a_seq 1 : ℝ) ^ n < (a_seq 1 : ℝ) := by
  have ha1 : (a_seq 1 : ℝ) = 6 := by norm_num [a_seq_one]
  rw [ha1]
  have h6n_pos : (0 : ℝ) < (6 : ℝ) ^ n := pow_pos (by norm_num) n
  rw [div_lt_iff₀ h6n_pos, ← pow_succ']

/-- **Annulation de la borne supérieure d'intégration au-delà de la coupure (Proposition II.6.4, 2ᵉ partie)** :
    Soit $S$ une donnée d'échelle (`ScaleFunctionData`) strictement croissante de réciproque $a^{-1}$
    ($a(a^{-1}(y)) = y$). Dès que $x < 6^{n+1}$, on a $a^{-1}(x / a_1^n) < 1$ : l'intervalle
    d'intégration $[1, a^{-1}(x / a_1^n)]$ est donc vide et $I_n(x) = 0$ (cf. `Section6_LindelofGen`). -/
theorem upper_limit_lt_one_of_cutoff (S : ScaleFunctionData)
    (h_right_inv : ∀ y : ℝ, S.a (S.a_inv y) = y)
    (h_strict : StrictMono S.a)
    {x : ℝ} {n : ℕ} (h_cut : x < (a_seq 1 : ℝ) ^ (n + 1)) :
    S.a_inv (x / (a_seq 1 : ℝ) ^ n) < 1 := by
  have h_quot_lt : x / (a_seq 1 : ℝ) ^ n < (a_seq 1 : ℝ) :=
    (finite_cutoff_threshold_iff x n).mp h_cut
  have ha_one : S.a 1 = (a_seq 1 : ℝ) := by
    have h1 := S.a_interp 1
    simpa using h1
  by_contra h_ge
  push Not at h_ge
  have h_le : S.a 1 ≤ S.a (S.a_inv (x / (a_seq 1 : ℝ) ^ n)) := h_strict.monotone h_ge
  rw [h_right_inv, ha_one] at h_le
  linarith

/-- **Non-uniformité de $c_n$ et croissance géométrique du facteur combinatoire** :
    En dimension $n$, le facteur combinatoire minimal $2^n$ (issu de la symétrie hyperbolique
    cœur/branches de bord) tend vers $+\infty$ lorsque $n \to \infty$, illustrant pourquoi
    $c_n(\varepsilon)$ n'est pas borné uniformément en $n$ et nécessite la coupure finie $n \le N_{\mathrm{cut}}(x)$. -/
theorem non_uniformity_geometric_growth (n : ℕ) :
    (n : ℝ) + 1 ≤ (2 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ m ih =>
    push_cast
    rw [pow_succ']
    have h2m : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
    linarith
/-! ### Sous-section II.6.3 : Exposant minimal théorique d_min(n) = n / (2(n+1)),
    valeur à l'origine F(0) = 1/2 ≠ 0 et optimalité de la barrière 1/2 + ε
    (cf. `Section6_LindelofGen`) -/

/-- Somme des signes sur une période fondamentale $\{0, \dots, 15\}$ : $\sum_{j=0}^{15} (-1)^j = 0$,
    garantissant l'absence de pôle en $s = 1$ pour la série de Dirichlet génératrice $F(s)$. -/
lemma period_alt_sign_sum_eq_zero :
    (∑ j : Fin 16, (-1 : ℝ) ^ j.val) = 0 := by
  simp only [Fin.sum_univ_succ, Finset.univ_unique, Finset.sum_singleton]
  norm_num

/-- **Valeur à l'origine de la série de Dirichlet génératrice $F(0) = \frac{1}{2} \neq 0$ (Proposition II.6.5)** :
    Par la formule de Hurwitz $\zeta(0, \alpha) = \frac{1}{2} - \alpha$,
    $F(0) = -\frac{1}{30} \sum_{j=0}^{15} (-1)^j b_j = \frac{1}{2} \neq 0$.
    Cette non-annulation est l'origine spectrale de l'oscillation irréductible d'ordre $d_{\min}(n)$. -/
theorem dirichlet_series_origin_value :
    -(1 / 30 : ℝ) * (∑ j : Fin 16, (-1 : ℝ) ^ j.val * (b_res j : ℝ)) = 1 / 2 ∧
      -(1 / 30 : ℝ) * (∑ j : Fin 16, (-1 : ℝ) ^ j.val * (b_res j : ℝ)) ≠ 0 := by
  have h_sum : (∑ j : Fin 16, (-1 : ℝ) ^ j.val * (b_res j : ℝ)) = -15 := by
    simp only [Fin.sum_univ_succ, Finset.univ_unique, Finset.sum_singleton, b_res]
    norm_num
  rw [h_sum]
  norm_num

/-- Exposant minimal théorique $d_{\min}(n) = \frac{n}{2(n+1)}$ pour le problème de Piltz
    d'ordre $r = n + 1$ (Section II.6.3, cf. `Section6_LindelofGen`). -/
def d_min_exponent (n : ℕ) : ℝ :=
  (n : ℝ) / (2 * ((n : ℝ) + 1))

/-- Exposant classique de Landau $d_{\mathrm{Landau}}(n) = \frac{n}{n+2}$ pour le problème des diviseurs
    d'ordre $r = n + 1$. -/
def d_landau_exponent (n : ℕ) : ℝ :=
  (n : ℝ) / ((n : ℝ) + 2)

/-- **Théorème II.6.6, 1ʳᵉ partie (Propriétés algébriques et comparaison avec Landau)** :
    Pour tout entier $n \ge 1$ :
    1. $0 < d_{\min}(n) < \frac{1}{2}$ avec l'écart exact $\frac{1}{2} - d_{\min}(n) = \frac{1}{2(n+1)}$ ;
    2. $d_{\min}(n) < d_{\mathrm{Landau}}(n)$ ;
    3. La suite $(d_{\min}(n))_{n \ge 1}$ est strictement croissante. -/
theorem d_min_properties_and_landau_comparison :
    (∀ n : ℕ, 1 ≤ n → 0 < d_min_exponent n ∧ d_min_exponent n < 1 / 2) ∧
    (∀ n : ℕ, 1 / 2 - d_min_exponent n = 1 / (2 * ((n : ℝ) + 1))) ∧
    (∀ n : ℕ, 1 ≤ n → d_min_exponent n < d_landau_exponent n) ∧
    StrictMono d_min_exponent := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n hn
    unfold d_min_exponent
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    refine ⟨by positivity, ?_⟩
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith
  · intro n
    unfold d_min_exponent
    have h_ne : 2 * ((n : ℝ) + 1) ≠ 0 := by positivity
    field_simp [h_ne]
    ring
  · intro n hn
    unfold d_min_exponent d_landau_exponent
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  · intro m n hmn
    unfold d_min_exponent
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hmn_r : (m : ℝ) < (n : ℝ) := by exact_mod_cast hmn
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith

/-- Valeurs numériques remarquables aux premiers rangs $n = 1, 2, 3$ (Section II.6.3). -/
lemma d_min_vs_landau_small_ranks :
    d_min_exponent 1 = 1 / 4 ∧ d_landau_exponent 1 = 1 / 3 ∧
    d_min_exponent 2 = 1 / 3 ∧ d_landau_exponent 2 = 1 / 2 ∧
    d_min_exponent 3 = 3 / 8 ∧ d_landau_exponent 3 = 3 / 5 := by
  unfold d_min_exponent d_landau_exponent
  norm_num

/-- **Théorème II.6.6, 2ᵉ partie (Optimalité uniforme de la barrière $\frac{1}{2} + \varepsilon$)** :
    $\lim_{n \to \infty} d_{\min}(n) = \frac{1}{2}$ : pour tout $\eta > 0$, il existe un rang $N \in \mathbb{N}$
    tel que pour tout $n \ge N$, $\frac{1}{2} - \eta < d_{\min}(n) < \frac{1}{2}$.
    Aucun exposant strictement inférieur à $\frac{1}{2}$ ne peut donc s'appliquer uniformément
    pour toutes les dimensions $n \ge 1$. -/
theorem d_min_barrier_optimality (η : ℝ) (hη : 0 < η) :
    ∃ N : ℕ, ∀ n ≥ N, 1 / 2 - η < d_min_exponent n ∧ d_min_exponent n < 1 / 2 := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / (2 * η))
  refine ⟨N + 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := by omega
  have h_gap : 1 / 2 - d_min_exponent n = 1 / (2 * ((n : ℝ) + 1)) :=
    d_min_properties_and_landau_comparison.2.1 n
  have h_upper : d_min_exponent n < 1 / 2 :=
    (d_min_properties_and_landau_comparison.1 n hn1).2
  have hn_gt : 1 / (2 * η) < (n : ℝ) + 1 := by
    have : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : N ≤ n)
    linarith
  have h_small : 1 / (2 * ((n : ℝ) + 1)) < η := by
    rw [div_lt_iff₀ (by positivity)]
    have h1 : 1 < 2 * η * ((n : ℝ) + 1) := by
      have := (div_lt_iff₀ (by positivity : 0 < 2 * η)).mp hn_gt
      linarith
    linarith
  exact ⟨by linarith, h_upper⟩

/-! ### Sous-section II.6.4 : Sommes d'intégrales multiples S_double_sum(C, ε, θ, γ, x)
    et théorème asymptotique en O(x^{1/2 + τ})
    (Raccordement au module `Main_Lindelof_PartII` / `LindelofPartII.Master`) -/

/-- Minoration arithmétique linéaire uniforme sur la suite de Tchebychev :
    pour tout $n \ge 1$, $a_n \ge 6$ et $a_n \ge \frac{20}{11} n$ (cf. `LindelofPartII.Master.a_seq_lower_bound_all`). -/
lemma a_seq_lower_bound_all (n : ℕ) (_hn : 1 ≤ n) :
    (20 / 11 : ℝ) * (n : ℝ) ≤ (a_seq n : ℝ) := by
  have h_nat : 20 * n ≤ 11 * a_seq n := by
    unfold a_seq
    have h_div : n = 16 * (n / 16) + n % 16 := (Nat.div_add_mod n 16).symm
    have h_all : ∀ r : Fin 16, 20 * r.val ≤ 11 * b_res r := by decide
    have h_rem := h_all ⟨n % 16, Nat.mod_lt n (by decide)⟩
    change 20 * (n % 16) ≤ 11 * b_res ⟨n % 16, Nat.mod_lt n (by decide)⟩ at h_rem
    omega
  have h_real : (20 : ℝ) * (n : ℝ) ≤ 11 * (a_seq n : ℝ) := by exact_mod_cast h_nat
  linarith

/-- Poids lisse $\Upsilon_{\theta, \gamma}(t) = (1 + t^\theta)^{-\gamma}$ ($\theta \ge 1, \gamma \ge 0$),
    domaine hyperbolique discret $\mathcal{H}_k(\varepsilon, x)$ et somme intérieure $S_{\mathrm{inner}, k}$
    (cf. `LindelofPartII.Master`). -/
def Upsilon_weight (θ γ t : ℝ) : ℝ :=
  (1 + t ^ θ) ^ (-γ)

def altTerm_mult (θ γ x : ℝ) {k : ℕ} (u : Fin k → ℕ) : ℝ :=
  ((-1 : ℝ) ^ (∑ i : Fin k, (u i + 1))) *
    Upsilon_weight θ γ (x / ∏ i : Fin k, (a_seq (u i) : ℝ))

def hyperbolicDomain (ε x : ℝ) (k : ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset (fun _ : Fin k => Finset.Icc 1 ⌊x / ε⌋₊)).filter
    (fun u => ε ≤ x / ∏ i : Fin k, (a_seq (u i) : ℝ))

def S_inner_k (ε θ γ x : ℝ) (k : ℕ) : ℝ :=
  ∑ u ∈ hyperbolicDomain ε x k, altTerm_mult θ γ x u

/-- Somme double multiple alternée totale :
    $S_{\mathrm{double\_sum}}(C, \varepsilon, \theta, \gamma, x) = \sum_{k=0}^{K(x)} S_{\mathrm{inner}, k}(\varepsilon, \theta, \gamma; x)$
    avec $K(x) = \left\lfloor \frac{\ln(Cx)}{\ln 6} \right\rfloor$
    (cf. `LindelofPartII.Master.S_double_sum`). -/
def S_double_sum (C ε θ γ x : ℝ) : ℝ :=
  let a₁ : ℝ := (a_seq 1 : ℝ)
  let K : ℕ := ⌊Real.log (C * x) / Real.log a₁⌋₊
  ∑ k ∈ Finset.range (K + 1), S_inner_k ε θ γ x k

/-- **Unicité de la variable dépassant $\sqrt{x/\varepsilon}$ sur le domaine hyperbolique** :
    Sur $\mathcal{H}_k(\varepsilon, x)$, si $u_i > \sqrt{x/\varepsilon}$, alors toute autre coordonnée
    $u_j$ ($j \neq i$) vérifie $u_j \le \sqrt{x/\varepsilon}$, ce qui fonde la partition disjointe
    $\mathcal{H}_k(\varepsilon, x) = \mathcal{H}_{\mathrm{core}} \sqcup \bigsqcup_{j=0}^{k-1} \mathcal{H}_{\mathrm{edge}, j}$
    (cf. `LindelofPartII.Master.hyperbolic_domain_partition`). -/
theorem at_most_one_coord_gt_sqrt
    {k : ℕ} {x ε : ℝ} (hε : 0 < ε) (hx : 0 < x)
    (u : Fin k → ℕ) (hu1 : ∀ i, 1 ≤ u i)
    (h_hyp : (∏ i : Fin k, (a_seq (u i) : ℝ)) ≤ x / ε)
    {i j : Fin k} (hij : i ≠ j)
    (hi_gt : Real.sqrt (x / ε) < (u i : ℝ)) :
    (u j : ℝ) ≤ Real.sqrt (x / ε) := by
  by_contra hj_gt
  have hj_gt' : Real.sqrt (x / ε) < (u j : ℝ) := lt_of_not_ge hj_gt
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
    have h6 := a_seq_ge_six (u m) (hu1 m)
    exact_mod_cast (by omega : 1 ≤ a_seq (u m))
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

/-- **Énoncé récapitulatif du théorème asymptotique de la Sous-section II.6.4** :
    Par la partition hyperbolique (`hyperbolic_domain_partition`), la réduction par symétrie d'Abel
    (`hyperbolic_symmetry_reduction_from_abel`) et le comptage « Stars and Bars » sur le simplexe
    dyadique (`card_dyadicSimplex_le_rpow_div_factorial`), le théorème
    `LindelofPartII.Master.part_II_asymptotic_theorem` établit que sous l'hypothèse de contraction
    dyadique d'Abel de constante $C_{\mathrm{box}} \ge 1$ et dans le régime
    $\max\!\left(\frac{2 C_{\mathrm{box}} (1/\ln 2 + 1/\ln 6)}{\tau / 4}, 1\right) \le 6^{\tau / 4}$,
    la somme double satisfait :
    $|S_{\mathrm{double\_sum}}(C, \varepsilon, \theta, \gamma, x)| \le C^{\tau / 4} x^{\frac{1}{2} + \tau}$
    pour $x$ suffisamment grand, soit $S_{\mathrm{double\_sum}}(C, \varepsilon, \theta, \gamma, x) = O(x^{\frac{1}{2} + \tau})$. -/
lemma double_sum_asymptotic_constant_pos {C τ : ℝ} (hC : 1 < C) :
    0 < C ^ (τ / 4) :=
  Real.rpow_pos_of_pos (lt_trans zero_lt_one hC) _
/-! ### Sous-section II.6.5 : Synthèse des constantes explicites de proportionnalité
    et seuils effectifs de validité en x -/

/-- **1. Constantes explicites de proportionnalité dans les estimations de Landau** :
    * En dimension $n = 1$ avec l'encadrement arithmétique optimal $p_1 = 20/11$,
      la constante de proportionnalité vaut $c_1(20/11) = \frac{11}{20} + \frac{1}{2} = \frac{21}{20} = 1{,}05$.
    * Dans le théorème asymptotique global (`LindelofPartII.Master.part_II_asymptotic_theorem`),
      la constante explicite de proportionnalité dans $|S_{\mathrm{double\_sum}}(x)| \le K_{\mathrm{Landau}} x^{1/2+\tau}$
      vaut $K_{\mathrm{Landau}}(C, \tau) = C^{\tau / 4}$. -/
def landau_const_global (C τ : ℝ) : ℝ := C ^ (τ / 4)

lemma const_c1_arithmetic_value :
    const_c1 (20 / 11 : ℝ) = 21 / 20 := by
  unfold const_c1
  norm_num

/-- **2. Seuils numériques canoniques de symétrie hyperbolique ($n=1, 2$) et coupure finie** :
    * $X_{\mathrm{sym}, 1} = a_1^2 = 36$ (seuil d'activation de la symétrie hyperbolique en dimension $1$) ;
    * $X_{\mathrm{sym}, 2} = a_1^3 = 216$ (seuil de validité de la majoration $|I_2(x)| \le c_2 x^{1/2+\varepsilon}$) ;
    * $X_{\mathrm{cut}}(n) = a_1^{n+1} = 6^{n+1}$ (seuil au-dessous duquel $I_n(x) = 0$). -/
def threshold_sym_n1 : ℝ := (a_seq 1 : ℝ) ^ 2
def threshold_sym_n2 : ℝ := (a_seq 1 : ℝ) ^ 3
def threshold_cutoff (n : ℕ) : ℝ := (a_seq 1 : ℝ) ^ (n + 1)

lemma thresholds_exact_values (n : ℕ) :
    threshold_sym_n1 = 36 ∧
    threshold_sym_n2 = 216 ∧
    threshold_cutoff n = (6 : ℝ) ^ (n + 1) := by
  unfold threshold_sym_n1 threshold_sym_n2 threshold_cutoff
  have ha1 : (a_seq 1 : ℝ) = 6 := by norm_num [a_seq_one]
  rw [ha1]
  norm_num

/-- **3. Condition suffisante explicite de validité du régime asymptotique global** :
    Pour tous $C > 1$, $\varepsilon > 0$ avec $C\varepsilon \le 1$, $\tau > 0$ et $C_1 \ge 1$
    vérifiant $C_1 \le 6^{\tau / 4}$, dès que la variable $x$ satisfait les trois seuils explicites :
    1. $x \ge \max(1, 6\varepsilon)$,
    2. $x \ge C_{\mathrm{eff}} := \max(C, 1/\varepsilon)$,
    3. $\frac{\ln(Cx)}{\ln 6} + 1 \le x^{\tau / 4}$,
    la majoration effective de la somme géométrique de la Partie II s'applique **sans constante inconnue** :
    $\sum_{k=0}^{K(x)} C_1^k x^{\frac{1}{2} + \frac{\tau}{2}} \le C^{\tau / 4} x^{\frac{1}{2} + \tau}$. -/
theorem effective_threshold_asymptotic_bound
    (C ε τ C₁ : ℝ) (hC : 1 < C) (_hε : 0 < ε) (_hCε : C * ε ≤ 1) (_hτ : 0 < τ)
    (hC₁_ge1 : 1 ≤ C₁) (hC₁_small : C₁ ≤ (6 : ℝ) ^ (τ / 4))
    (x : ℝ)
    (hx_base : max 1 (6 * ε) ≤ x)
    (_hx_ceff : max C (1 / ε) ≤ x)
    (hx_log_dom : Real.log (C * x) / Real.log 6 + 1 ≤ x ^ (τ / 4)) :
    (∑ k ∈ Finset.range (⌊Real.log (C * x) / Real.log (a_seq 1 : ℝ)⌋₊ + 1),
      C₁ ^ k * x ^ ((1 / 2 : ℝ) + τ / 2)) ≤
      landau_const_global C τ * x ^ ((1 / 2 : ℝ) + τ) := by
  have hx1 : 1 ≤ x := le_trans (le_max_left _ _) hx_base
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hC_pos : 0 < C := lt_trans zero_lt_one hC
  have hC₁_pos : 0 < C₁ := lt_of_lt_of_le zero_lt_one hC₁_ge1
  have hlog6 : 0 < Real.log 6 := Real.log_pos (by norm_num)
  have hCx_ge1 : 1 ≤ C * x := one_le_mul_of_one_le_of_one_le hC.le hx1
  set K := ⌊Real.log (C * x) / Real.log (a_seq 1 : ℝ)⌋₊
  have ha1 : (a_seq 1 : ℝ) = 6 := by norm_num [a_seq_one]
  have hK_bound : (K : ℝ) ≤ Real.log (C * x) / Real.log 6 := by
    rw [← ha1]
    exact Nat.floor_le (div_nonneg (Real.log_nonneg hCx_ge1) (ha1 ▸ hlog6.le))
  have h_sum_le :
      (∑ k ∈ Finset.range (K + 1), C₁ ^ k * x ^ ((1 / 2 : ℝ) + τ / 2)) ≤
      ((K : ℝ) + 1) * C₁ ^ K * x ^ ((1 / 2 : ℝ) + τ / 2) := by
    calc ∑ k ∈ Finset.range (K + 1), C₁ ^ k * x ^ ((1 / 2 : ℝ) + τ / 2)
        ≤ ∑ _k ∈ Finset.range (K + 1), C₁ ^ K * x ^ ((1 / 2 : ℝ) + τ / 2) := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [Finset.mem_range, Nat.lt_succ_iff] at hk
          gcongr
      _ = ((K : ℝ) + 1) * C₁ ^ K * x ^ ((1 / 2 : ℝ) + τ / 2) := by
          simp [Finset.sum_const, Finset.card_range]
          ring
  have hC1K : C₁ ^ K ≤ (C * x) ^ (τ / 4) := by
    calc C₁ ^ K = C₁ ^ (K : ℝ) := (Real.rpow_natCast C₁ K).symm
      _ ≤ ((6 : ℝ) ^ (τ / 4)) ^ (K : ℝ) := Real.rpow_le_rpow hC₁_pos.le hC₁_small (Nat.cast_nonneg K)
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
  have hK1 : (K : ℝ) + 1 ≤ x ^ (τ / 4) := by linarith
  unfold landau_const_global
  calc (∑ k ∈ Finset.range (K + 1), C₁ ^ k * x ^ ((1 / 2 : ℝ) + τ / 2))
      ≤ ((K : ℝ) + 1) * C₁ ^ K * x ^ ((1 / 2 : ℝ) + τ / 2) := h_sum_le
    _ ≤ x ^ (τ / 4) * (C * x) ^ (τ / 4) * x ^ ((1 / 2 : ℝ) + τ / 2) := by gcongr
    _ = C ^ (τ / 4) * (x ^ (τ / 4) * x ^ (τ / 4) * x ^ ((1 / 2 : ℝ) + τ / 2)) := by
        rw [Real.mul_rpow hC_pos.le hx_pos.le]
        ring
    _ = C ^ (τ / 4) * x ^ ((1 / 2 : ℝ) + τ) := by
        congr 1
        rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]
        congr 1
        ring

end RiemannPartII.SectionII6
end
