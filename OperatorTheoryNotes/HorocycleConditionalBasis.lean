import Mathlib

/-!
# Horocycle semigroups on conditional bases (Zwart's question)

H. Zwart (arXiv:2611.25759, §2 Item 4), building on the counterexample of Lorist, Meyries and
Veraar (arXiv:2608.06272), considered `y_1 = 1`, `y_{k+1} = y_k² + 1`, `μ_k = −1 + i y_k`, and
the diagonal operators `A⁻¹ : φ_k ↦ μ_k φ_k`, `A_cc⁻¹ : φ_k ↦ \bar μ_k φ_k` on a space with a
conditional basis `(φ_k)`. He proved that at least one of them is not a `C₀`-generator and
suggested that neither is. Here the sequence is 0-indexed (`y 0 = 1`).

Main statements (machine-checked, standard axioms only):

* `nested_windows`: a single time `t ∈ (0, t₀)` meets prescribed phase windows
  `e^{± i y_k t} ≈ ε_k` for all `k` simultaneously, with tolerances `4π / y_k`;
* `simultaneous_blowup`, `zwart_conjecture_simultaneous`, `zwart_not_locally_bounded`: for any
  families of bounded operators acting on the basis by `e^{μ_k t}` and `e^{\bar μ_k t}`, both
  families have norms exceeding any prescribed `C` at one common time arbitrarily close to `0`;
* `zwart_conjecture`: on a Banach space neither family is strongly continuous on `[0, t₀]`.

Hypotheses in the statements above: the candidate families act on basis vectors by
`e^{μ_k t}` (resp. `e^{\bar μ_k t}`) (`hT`, `hTcc`); the basis satisfies a Grünblum bound
(`GrunblumBound`); and "conditional" is encoded as failure of sign unconditionality
(`¬ SignUnconditional`).

These hypotheses are addressed below:

* `eigen_action_of_generator`, `eigen_semigroup_action`: for a `C₀`-semigroup whose generator
  has the eigenpair `(φ, μ)`, the orbit is `T t φ = e^{μ t} φ`; hence `zwart_no_C0_semigroup`
  states directly that no `C₀`-semigroup has generator eigenpairs `(φ_k, μ_k)` (nor
  `(φ_k, \bar μ_k)`);
* `complexUnconditional_iff_signUnconditional`: sign unconditionality is equivalent to
  unconditionality with respect to complex multipliers of modulus at most one
  (`zwart_no_C0_semigroup_complex`);
* `exists_bound_basisProj`, `grunblumBound_of_schauder`: for a biorthogonal Schauder basis
  (`IsSchauderBasis`) of a complex Banach space the partial-sum projections are uniformly
  bounded (Banach–Steinhaus), which gives the Grünblum bound; hence
  `zwart_no_C0_semigroup_schauder` assumes only a Schauder basis that is not sign-unconditional.

* `cexp_mu_pi`: parity `y_k ≡ k (mod 2)` (1-indexed), hence `e^{π μ_k} = e^{π \bar μ_k} =
  e^{−π}(−1)^k`;
* `window_criterion`, `window_of_hadamard`, `y_window`, `lmv_variation_bounded`: a
  two-window lacunarity condition (at most `W` points in every window `[√s, s]`) implies
  bounded variation of `t ↦ (e^{λ_k t})_k`, `λ_k = (−1 + i z_k)⁻¹`;
* `window_of_variation_bounded`, `window_criterion_iff`: the converse, so that for positive
  uniformly separated sequences the two-window condition is equivalent to the uniform
  boundedness of the variation. The proof averages the variation over `t = τ T`, `τ ∈ [1, 2]`,
  using `‖e^{α + iθ} − 1‖ ≥ (1 − cos θ)/2` for `α ≥ 0` (`norm_cexp_sub_one_ge`) and
  `∫_1^2 (1 − cos βτ) dτ ≥ min(1/3, 2c²/π²)` for `|β| ≥ c` (`integral_one_sub_cos_ge`), and
  combines a bound on each dyadic shell (`shell_count_bound`) with a bound on chains of ratio at
  least two (`doubling_set_bound`).
-/

open Finset Complex

namespace OperatorTheoryNotes.HorocycleConditionalBasis

/-! ### Zwart's sequence (0-indexed: `y 0 = 1`)

Zwart (arXiv:2611.25759) starts the recursion `y_{k+1} = y_k² + 1` at `y_1 = 1`; Lorist,
Meyries and Veraar (arXiv:2608.06272v3) start it at `y_1 = 2`.  With `y 0 = 1` the sequence
below is Zwart's sequence shifted by one (`y n = y_{n+1}^{Zwart}`) and agrees with the LMV
sequence for `n ≥ 1` (`y n = y_n^{LMV}`). -/

/-- `y 0 = 1`, `y (n+1) = y n ^ 2 + 1` (Zwart's `y_{n+1}`; for `n ≥ 1` the LMV `y_n`). -/
noncomputable def y : ℕ → ℝ
  | 0 => 1
  | n + 1 => y n ^ 2 + 1

theorem y_zero : y 0 = 1 := rfl

theorem y_succ (n : ℕ) : y (n + 1) = y n ^ 2 + 1 := rfl

theorem one_le_y (n : ℕ) : 1 ≤ y n := by
  induction n with
  | zero => simp [y_zero]
  | succ n ih => rw [y_succ]; nlinarith

theorem y_pos (n : ℕ) : 0 < y n := lt_of_lt_of_le one_pos (one_le_y n)

theorem two_mul_y_le (n : ℕ) : 2 * y n ≤ y (n + 1) := by
  rw [y_succ]; nlinarith [sq_nonneg (y n - 1)]

theorem sq_y_le (n : ℕ) : y n ^ 2 ≤ y (n + 1) := by rw [y_succ]; linarith

theorem two_le_y_succ (n : ℕ) : 2 ≤ y (n + 1) := by
  rw [y_succ]; nlinarith [one_le_y n]

theorem y_lt_succ (n : ℕ) : y n < y (n + 1) := by
  have := two_mul_y_le n; linarith [y_pos n]

theorem y_strictMono : StrictMono y := strictMono_nat_of_lt_succ y_lt_succ

theorem nat_add_one_le_y (n : ℕ) : (n : ℝ) + 1 ≤ y n := by
  induction n with
  | zero => simp [y_zero]
  | succ n ih =>
    have := two_mul_y_le n; have := one_le_y n; push_cast; linarith

/-- Integer version of the sequence (for the parity statement). -/
def yN : ℕ → ℕ
  | 0 => 1
  | n + 1 => yN n ^ 2 + 1

theorem yN_cast (n : ℕ) : ((yN n : ℕ) : ℝ) = y n := by
  induction n with
  | zero => simp [yN, y_zero]
  | succ n ih => simp [yN, y_succ, ih]

/-- Parity: `y_n ≡ n + 1 (mod 2)` in 0-indexing (Zwart: `y_k ≡ k (mod 2)`). -/
theorem yN_mod_two (n : ℕ) : yN n % 2 = (n + 1) % 2 := by
  induction n with
  | zero => simp [yN]
  | succ n ih =>
    simp only [yN]
    rcases Nat.mod_two_eq_zero_or_one (yN n) with h | h
    · have hn : (n + 1) % 2 = 0 := by omega
      have : (yN n ^ 2 + 1) % 2 = 1 := by
        rw [Nat.add_mod, Nat.pow_mod, h]
      omega
    · have hn : (n + 1) % 2 = 1 := by omega
      have : (yN n ^ 2 + 1) % 2 = 0 := by
        rw [Nat.add_mod, Nat.pow_mod, h]
      omega

/-- Eigenvalues of `A⁻¹`: `μ_k = -1 + i y_k`. -/
noncomputable def μ (k : ℕ) : ℂ := -1 + I * (y k : ℂ)

theorem cexp_I_mul_nat_pi (m : ℕ) : cexp (I * ((m : ℝ) : ℂ) * (Real.pi : ℂ)) = (-1) ^ m := by
  rw [show I * ((m : ℝ) : ℂ) * (Real.pi : ℂ) = (m : ℂ) * (Real.pi * I) by push_cast; ring,
    Complex.exp_nat_mul, Complex.exp_pi_mul_I]

/-- Bonus parity theorem: at `t = π` both candidate semigroups act by the same sign multiplier,
`e^{μ_k π} = e^{\bar μ_k π} = e^{-π} (-1)^{k+1}` (0-indexed). -/
theorem cexp_mu_pi (k : ℕ) :
    cexp (μ k * (Real.pi : ℂ)) = (Real.exp (-Real.pi) : ℂ) * (-1) ^ (k + 1) ∧
    cexp ((starRingEnd ℂ) (μ k) * (Real.pi : ℂ)) = (Real.exp (-Real.pi) : ℂ) * (-1) ^ (k + 1) := by
  have hpar : ((-1 : ℂ)) ^ (yN k) = (-1) ^ (k + 1) := by
    rw [← Nat.mod_add_div (yN k) 2, ← Nat.mod_add_div (k + 1) 2, pow_add, pow_add, pow_mul,
      pow_mul, yN_mod_two]
    norm_num
  have h1 : cexp (I * ((yN k : ℝ) : ℂ) * (Real.pi : ℂ)) = (-1) ^ (k + 1) := by
    rw [cexp_I_mul_nat_pi, hpar]
  have h2 : cexp (-(I * ((yN k : ℝ) : ℂ) * (Real.pi : ℂ))) = (-1) ^ (k + 1) := by
    rw [Complex.exp_neg, h1]
    rcases neg_one_pow_eq_or ℂ (k + 1) with h | h <;> rw [h] <;> norm_num
  have hy : (y k : ℂ) = ((yN k : ℝ) : ℂ) := by rw [yN_cast]
  constructor
  · rw [show μ k * (Real.pi : ℂ) = (-(Real.pi : ℂ)) + I * ((yN k : ℝ) : ℂ) * (Real.pi : ℂ) by
      rw [μ, hy]; ring, Complex.exp_add, h1, Complex.ofReal_exp]
    push_cast; ring
  · have hc : (starRingEnd ℂ) (μ k) = -1 - I * (y k : ℂ) := by
      simp [μ, Complex.conj_ofReal]; ring
    rw [hc, show (-1 - I * (y k : ℂ)) * (Real.pi : ℂ) =
        (-(Real.pi : ℂ)) + -(I * ((yN k : ℝ) : ℂ) * (Real.pi : ℂ)) by rw [hy]; ring,
      Complex.exp_add, h2, Complex.ofReal_exp]
    push_cast; ring


/-! ### Simultaneous phase approximation along `y` (nested windows) -/

/-- Base window: a point `a ∈ (0, 2π/Y]` with `Y a ∈ θ + 2πℤ`. -/
theorem exists_base_point (θ : ℝ) :
    ∃ m : ℤ, 0 < θ + 2 * Real.pi * m ∧ θ + 2 * Real.pi * m ≤ 2 * Real.pi := by
  have hp : 0 < 2 * Real.pi := by positivity
  refine ⟨⌊-θ / (2 * Real.pi)⌋ + 1, ?_, ?_⟩
  · have h := Int.lt_floor_add_one (-θ / (2 * Real.pi))
    have : -θ < 2 * Real.pi * ((⌊-θ / (2 * Real.pi)⌋ + 1 : ℤ) : ℝ) := by
      rw [div_lt_iff₀ hp] at h; push_cast; linarith
    linarith
  · have h := Int.floor_le (-θ / (2 * Real.pi))
    rw [le_div_iff₀ hp] at h
    push_cast; nlinarith

/-- Refinement step: inside `[a, a + 2π/Y)` there is a point `a'` with `Y a' ∈ θ + 2πℤ`. -/
theorem exists_next_point (Y θ a : ℝ) (hY : 0 < Y) :
    ∃ m : ℤ, a ≤ (θ + 2 * Real.pi * m) / Y ∧ (θ + 2 * Real.pi * m) / Y < a + 2 * Real.pi / Y := by
  have hp : 0 < 2 * Real.pi := by positivity
  set q := (Y * a - θ) / (2 * Real.pi)
  refine ⟨⌈q⌉, ?_, ?_⟩
  · rw [le_div_iff₀ hY]
    have h := Int.le_ceil q
    rw [div_le_iff₀ hp] at h
    linarith
  · rw [div_lt_iff₀ hY, add_mul, div_mul_cancel₀ _ hY.ne']
    have h := Int.ceil_lt_add_one q
    rw [show (⌈q⌉ : ℝ) < q + 1 ↔ (⌈q⌉ : ℝ) * (2 * Real.pi) < (q + 1) * (2 * Real.pi) from
      (mul_lt_mul_iff_left₀ hp).symm] at h
    rw [add_mul, div_mul_cancel₀ _ hp.ne'] at h
    nlinarith

/-- Nested windows along `y`: for any target phases `θ`, any starting index `k0` and any depth `j`
there is `a ∈ (0, 6π/y k0]` such that every `t ∈ [a, a + 4π / y(k0+j)^2]` satisfies
`y(k0+i) t ∈ θ(k0+i) + 2πℤ + [0, 4π / y(k0+i)]` for all `i ≤ j`. -/
theorem nested_windows (θ : ℕ → ℝ) (k0 : ℕ) : ∀ j : ℕ, ∃ a : ℝ, 0 < a ∧
    a + 4 * Real.pi / y (k0 + j) ^ 2 ≤ 6 * Real.pi / y k0 ∧
    ∀ t ∈ Set.Icc a (a + 4 * Real.pi / y (k0 + j) ^ 2), ∀ i ≤ j, ∃ m : ℤ,
      0 ≤ y (k0 + i) * t - θ (k0 + i) - 2 * Real.pi * m ∧
      y (k0 + i) * t - θ (k0 + i) - 2 * Real.pi * m ≤ 4 * Real.pi / y (k0 + i) := by
  have hpi := Real.pi_pos
  intro j
  induction j with
  | zero =>
    set Y := y k0
    have hY1 : 1 ≤ Y := one_le_y k0
    have hY : 0 < Y := by linarith
    obtain ⟨m, hm0, hm1⟩ := exists_base_point (θ k0)
    refine ⟨(θ k0 + 2 * Real.pi * m) / Y, div_pos hm0 hY, ?_, ?_⟩
    · simp only [add_zero]
      have hA : (θ k0 + 2 * Real.pi * m) / Y ≤ 2 * Real.pi / Y :=
        div_le_div_of_nonneg_right hm1 hY.le
      have hYY : Y ≤ Y ^ 2 := by nlinarith
      have hB : 4 * Real.pi / Y ^ 2 ≤ 4 * Real.pi / Y :=
        div_le_div_of_nonneg_left (by positivity) hY hYY
      have hC : 2 * Real.pi / Y + 4 * Real.pi / Y = 6 * Real.pi / Y := by ring
      linarith
    · intro t ht i hi
      have hi0 : i = 0 := by omega
      subst hi0
      simp only [add_zero] at ht ⊢
      refine ⟨m, ?_, ?_⟩
      · have := ht.1; rw [div_le_iff₀ hY] at this; nlinarith
      · have h2 := ht.2
        have : Y * t ≤ Y * ((θ k0 + 2 * Real.pi * m) / Y + 4 * Real.pi / Y ^ 2) :=
          mul_le_mul_of_nonneg_left h2 hY.le
        rw [mul_add, mul_div_cancel₀ _ hY.ne', show Y * (4 * Real.pi / Y ^ 2) = 4 * Real.pi / Y by
          field_simp] at this
        linarith
  | succ j ih =>
    obtain ⟨a, ha0, haL, hwin⟩ := ih
    set Yp := y (k0 + j)
    set Y := y (k0 + (j + 1))
    have hYeq : Y = y (k0 + j + 1) := rfl
    have hY2 : 2 ≤ Y := by rw [hYeq]; exact two_le_y_succ _
    have hY : 0 < Y := by linarith
    have hYp : 0 < Yp := y_pos _
    have hsq : Yp ^ 2 ≤ Y := by rw [hYeq]; exact sq_y_le _
    obtain ⟨m, hm0, hm1⟩ := exists_next_point Y (θ (k0 + (j + 1))) a hY
    set a' := (θ (k0 + (j + 1)) + 2 * Real.pi * m) / Y
    -- length bookkeeping
    have hlen : 2 * Real.pi / Y + 4 * Real.pi / Y ^ 2 ≤ 4 * Real.pi / Yp ^ 2 := by
      have h1 : 4 * Real.pi / Y ^ 2 ≤ 2 * Real.pi / Y := by
        rw [div_le_div_iff₀ (by positivity) hY]
        nlinarith [mul_nonneg (mul_nonneg hpi.le hY.le) (sub_nonneg.mpr hY2)]
      have h2 : 4 * Real.pi / Y ≤ 4 * Real.pi / Yp ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hsq
      have h3 : 2 * Real.pi / Y + 2 * Real.pi / Y = 4 * Real.pi / Y := by ring
      linarith
    have hsub : a' + 4 * Real.pi / Y ^ 2 ≤ a + 4 * Real.pi / Yp ^ 2 := by linarith
    refine ⟨a', by linarith, by linarith, ?_⟩
    intro t ht i hi
    rcases Nat.lt_or_ge i (j + 1) with hij | hij
    · exact hwin t ⟨by linarith [ht.1], by linarith [ht.2]⟩ i (by omega)
    · have hi : i = j + 1 := by omega
      subst hi
      refine ⟨m, ?_, ?_⟩
      · have := ht.1; rw [div_le_iff₀ hY] at this; nlinarith
      · have h2 := ht.2
        have : Y * t ≤ Y * (a' + 4 * Real.pi / Y ^ 2) := mul_le_mul_of_nonneg_left h2 hY.le
        rw [mul_add, show Y * a' = θ (k0 + (j + 1)) + 2 * Real.pi * m from
          mul_div_cancel₀ _ hY.ne', show Y * (4 * Real.pi / Y ^ 2) = 4 * Real.pi / Y by
          field_simp] at this
        linarith


/-! ### From phases to unimodular approximations -/

theorem norm_cexp_sub_cexp_le (s θ : ℝ) (m : ℤ) :
    ‖cexp (↑s * I) - cexp (↑θ * I)‖ ≤ |s - θ - 2 * Real.pi * m| := by
  set w := s - θ - 2 * Real.pi * m
  have hs : (s : ℂ) * I = (θ : ℂ) * I + ((m : ℂ) * (2 * Real.pi * I) + I * (w : ℂ)) := by
    simp only [w]; push_cast; ring
  rw [hs, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul,
    show cexp (↑θ * I) * cexp (I * ↑w) - cexp (↑θ * I) = cexp (↑θ * I) * (cexp (I * ↑w) - 1) by
      ring, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  simpa [Real.norm_eq_abs] using (Real.norm_exp_I_mul_ofReal_sub_one_le (x := w))

/-- Phase attached to a sign. -/
noncomputable def signPhase (e : ℂ) : ℝ := if e = 1 then 0 else Real.pi

theorem cexp_signPhase {e : ℂ} (he : e = 1 ∨ e = -1) :
    cexp (↑(signPhase e) * I) = e ∧ cexp (↑(-signPhase e) * I) = e := by
  rcases he with h | h
  · subst h; simp [signPhase]
  · subst h
    have : (-1 : ℂ) ≠ 1 := by norm_num
    simp only [signPhase, this, ite_false]
    refine ⟨Complex.exp_pi_mul_I, ?_⟩
    rw [show ((-Real.pi : ℝ) : ℂ) * I = -(↑Real.pi * I) by push_cast; ring, Complex.exp_neg,
      Complex.exp_pi_mul_I]; norm_num

theorem cexp_mu_mul (k : ℕ) (t : ℝ) :
    cexp (μ k * t) = (Real.exp (-t) : ℂ) * cexp (↑(y k * t) * I) := by
  rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; simp only [μ]; push_cast; ring

theorem cexp_conj_mu_mul (k : ℕ) (t : ℝ) :
    cexp ((starRingEnd ℂ) (μ k) * t) = (Real.exp (-t) : ℂ) * cexp (↑(-(y k * t)) * I) := by
  rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1
  simp only [μ, map_add, map_neg, map_one, map_mul, Complex.conj_I, Complex.conj_ofReal]
  push_cast; ring

/-- Geometric tail: `∑_{i<n} 1 / y(k0+i) ≤ 2 / y k0`. -/
theorem sum_inv_y_le (k0 n : ℕ) : ∑ i ∈ range n, 1 / y (k0 + i) ≤ 2 / y k0 := by
  have key : ∀ n, ∑ i ∈ range n, 1 / y (k0 + i) + 2 / y (k0 + n) ≤ 2 / y k0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have h2 : 2 / y (k0 + (n + 1)) ≤ 1 / y (k0 + n) := by
        rw [div_le_div_iff₀ (y_pos _) (y_pos _), show k0 + (n + 1) = k0 + n + 1 by ring]
        linarith [two_mul_y_le (k0 + n)]
      have h3 : 1 / y (k0 + n) + 1 / y (k0 + n) = 2 / y (k0 + n) := by ring
      linarith
  have := key n
  have : 0 ≤ 2 / y (k0 + n) := by have := y_pos (k0 + n); positivity
  linarith

/-! ### The simultaneous blow-up theorem -/

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- **Simultaneous blow-up.** Let `φ` be a sequence in a complex normed space with uniformly
bounded coefficient maps (`‖α_k φ_k‖ ≤ K ‖∑ α_j φ_j‖`, true for every Schauder basis with
`K = 2 · basis constant`) whose tails are not sign-unconditional. Then for every `t0 > 0` and
every `M` there is ONE time `t ∈ (0, t0)` and ONE finite vector `x` with `‖x‖ ≤ 1` such that
both `S(t) x = ∑ e^{μ_k t} α_k φ_k` and `S_cc(t) x = ∑ e^{\bar μ_k t} α_k φ_k` have norm `> M`. -/
theorem simultaneous_blowup (φ : ℕ → X) (K : ℝ)
    (hK : ∀ (s : Finset ℕ) (α : ℕ → ℂ), ∀ k ∈ s, ‖α k • φ k‖ ≤ K * ‖∑ j ∈ s, α j • φ j‖)
    (hcond : ∀ (M : ℝ) (k0 : ℕ), ∃ (s : Finset ℕ) (α ε : ℕ → ℂ), (∀ k ∈ s, k0 ≤ k) ∧
      (∀ k, ε k = 1 ∨ ε k = -1) ∧ ‖∑ k ∈ s, α k • φ k‖ ≤ 1 ∧
      M < ‖∑ k ∈ s, (ε k * α k) • φ k‖)
    (t0 : ℝ) (ht0 : 0 < t0) (M : ℝ) :
    ∃ t ∈ Set.Ioo 0 t0, ∃ (s : Finset ℕ) (α : ℕ → ℂ), ‖∑ k ∈ s, α k • φ k‖ ≤ 1 ∧
      M < ‖∑ k ∈ s, (cexp (μ k * t) * α k) • φ k‖ ∧
      M < ‖∑ k ∈ s, (cexp ((starRingEnd ℂ) (μ k) * t) * α k) • φ k‖ := by
  have hpi := Real.pi_pos
  set K' := max K 0
  have hK'0 : 0 ≤ K' := le_max_right _ _
  have hK' : ∀ (s : Finset ℕ) (α : ℕ → ℂ), ∀ k ∈ s, ‖α k • φ k‖ ≤ K' * ‖∑ j ∈ s, α j • φ j‖ :=
    fun s α k hk => (hK s α k hk).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  -- choice of the starting index
  set R := 16 * Real.pi * K' + 6 * Real.pi / t0 + 1
  set k0 := ⌈R⌉₊
  have hyk0 : R ≤ y k0 := by
    have h1 := Nat.le_ceil R
    have h2 := nat_add_one_le_y k0
    linarith
  have hy0 : 0 < y k0 := y_pos k0
  have hyK : 16 * Real.pi * K' ≤ y k0 := by
    have : 0 ≤ 6 * Real.pi / t0 := by positivity
    linarith
  have hyt : 6 * Real.pi / y k0 < t0 := by
    rw [div_lt_iff₀ hy0]
    have h : 6 * Real.pi / t0 < y k0 := by
      have : 0 ≤ 16 * Real.pi * K' := by positivity
      linarith
    rw [div_lt_iff₀ ht0] at h; linarith
  -- the badly unconditional vector
  set M' := |M| * Real.exp t0 + 1 with hM'
  obtain ⟨s, α, ε, hs, hε, hx, hxε⟩ := hcond M' k0
  set n := s.sup id + 1
  have hsub : s ⊆ Finset.Ico k0 (k0 + n) := by
    intro k hk
    have := Finset.le_sup (f := id) hk
    simp only [id] at this
    simp only [Finset.mem_Ico]; exact ⟨hs k hk, by omega⟩
  clear_value n M' k0 R K'
  obtain ⟨a, ha0, haL, hwin⟩ := nested_windows (fun k => signPhase (ε k)) k0 n
  have hlen0 : 0 ≤ 4 * Real.pi / y (k0 + n) ^ 2 := by have := y_pos (k0 + n); positivity
  have hat : a ∈ Set.Icc a (a + 4 * Real.pi / y (k0 + n) ^ 2) := ⟨le_rfl, by linarith⟩
  have hta : a < t0 := by
    have : 0 ≤ 4 * Real.pi / y (k0 + n) ^ 2 := by have := y_pos (k0 + n); positivity
    linarith
  refine ⟨a, ⟨ha0, hta⟩, s, α, hx, ?_⟩
  -- pointwise phase errors
  have hph : ∀ k ∈ s, ‖cexp (↑(y k * a) * I) - ε k‖ ≤ 4 * Real.pi / y k ∧
      ‖cexp (↑(-(y k * a)) * I) - ε k‖ ≤ 4 * Real.pi / y k := by
    intro k hk
    have hk0 := hs k hk
    have hkn : k - k0 ≤ n := by have := hsub hk; simp only [Finset.mem_Ico] at this; omega
    obtain ⟨m, hm0, hm1⟩ := hwin a hat (k - k0) hkn
    rw [show k0 + (k - k0) = k by omega] at hm0 hm1
    have habs : |y k * a - signPhase (ε k) - 2 * Real.pi * m| ≤ 4 * Real.pi / y k :=
      abs_le.mpr ⟨by linarith [show 0 ≤ 4 * Real.pi / y k by have := y_pos k; positivity], hm1⟩
    obtain ⟨he1, he2⟩ := cexp_signPhase (hε k)
    constructor
    · rw [← he1]; exact (norm_cexp_sub_cexp_le _ _ m).trans habs
    · rw [← he2]
      refine (norm_cexp_sub_cexp_le _ _ (-m)).trans ?_
      rw [show -(y k * a) - -signPhase (ε k) - 2 * Real.pi * ((-m : ℤ) : ℝ) =
        -(y k * a - signPhase (ε k) - 2 * Real.pi * m) by push_cast; ring, abs_neg]
      exact habs
  -- the sum of the tolerances
  have hsumy : ∑ k ∈ s, 1 / y k ≤ 2 / y k0 := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => ?_)).trans ?_
    · have := y_pos k; positivity
    · rw [Finset.sum_Ico_eq_sum_range, show k0 + n - k0 = n by omega]
      exact sum_inv_y_le k0 n
  -- generic estimate for a perturbed vector
  have hgen : ∀ c : ℕ → ℂ, (∀ k ∈ s, ‖c k - ε k‖ ≤ 4 * Real.pi / y k) →
      M < ‖∑ k ∈ s, ((Real.exp (-a) : ℂ) * c k * α k) • φ k‖ := by
    intro c hc
    have herr : ‖∑ k ∈ s, (c k * α k) • φ k - ∑ k ∈ s, (ε k * α k) • φ k‖ ≤ 1 / 2 := by
      rw [← Finset.sum_sub_distrib]
      calc ‖∑ k ∈ s, ((c k * α k) • φ k - (ε k * α k) • φ k)‖
          ≤ ∑ k ∈ s, ‖(c k * α k) • φ k - (ε k * α k) • φ k‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ s, (4 * Real.pi / y k) * K' := by
          refine Finset.sum_le_sum (fun k hk => ?_)
          rw [← sub_smul, ← sub_mul, mul_smul, norm_smul]
          have h1 := hK' s α k hk
          have h2 : K' * ‖∑ j ∈ s, α j • φ j‖ ≤ K' := mul_le_of_le_one_right hK'0 hx
          exact mul_le_mul (hc k hk) (h1.trans h2) (norm_nonneg _)
            (by have := y_pos k; positivity)
        _ = 4 * Real.pi * K' * ∑ k ∈ s, 1 / y k := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun k _ => ?_); ring
        _ ≤ 4 * Real.pi * K' * (2 / y k0) :=
          mul_le_mul_of_nonneg_left hsumy (by positivity)
        _ ≤ 1 / 2 := by
          rw [show 4 * Real.pi * K' * (2 / y k0) = 8 * Real.pi * K' / y k0 by ring,
            div_le_div_iff₀ hy0 (by norm_num)]
          linarith
    have hlow : M' - 1 / 2 ≤ ‖∑ k ∈ s, (c k * α k) • φ k‖ := by
      have := norm_sub_norm_le (∑ k ∈ s, (ε k * α k) • φ k) (∑ k ∈ s, (c k * α k) • φ k)
      rw [norm_sub_rev] at this
      linarith
    have hfac : ∑ k ∈ s, ((Real.exp (-a) : ℂ) * c k * α k) • φ k =
        (Real.exp (-a) : ℂ) • ∑ k ∈ s, (c k * α k) • φ k := by
      rw [Finset.smul_sum]; refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [smul_smul, mul_assoc]
    rw [hfac, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hea : 1 ≤ Real.exp (-a) * Real.exp t0 := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
    have hpos : 0 < Real.exp (-a) := Real.exp_pos _
    calc M ≤ |M| := le_abs_self M
      _ ≤ Real.exp (-a) * Real.exp t0 * |M| := le_mul_of_one_le_left (abs_nonneg _) hea
      _ < Real.exp (-a) * (M' - 1 / 2) := by
          rw [mul_assoc]; apply mul_lt_mul_of_pos_left _ hpos
          have : M' - 1 / 2 = |M| * Real.exp t0 + 1 / 2 := by rw [hM']; ring
          rw [this]; linarith
      _ ≤ Real.exp (-a) * ‖∑ k ∈ s, (c k * α k) • φ k‖ :=
          mul_le_mul_of_nonneg_left hlow hpos.le
  obtain ⟨c1, hc1⟩ : ∃ c1 : ℕ → ℂ, ∀ k, c1 k = cexp (↑(y k * a) * I) := ⟨_, fun _ => rfl⟩
  obtain ⟨c2, hc2⟩ : ∃ c2 : ℕ → ℂ, ∀ k, c2 k = cexp (↑(-(y k * a)) * I) := ⟨_, fun _ => rfl⟩
  have h1 : ∀ k ∈ s, ‖c1 k - ε k‖ ≤ 4 * Real.pi / y k := fun k hk => by
    rw [hc1]; exact (hph k hk).1
  have h2 : ∀ k ∈ s, ‖c2 k - ε k‖ ≤ 4 * Real.pi / y k := fun k hk => by
    rw [hc2]; exact (hph k hk).2
  constructor
  · have e : ∑ k ∈ s, (cexp (μ k * a) * α k) • φ k =
        ∑ k ∈ s, ((Real.exp (-a) : ℂ) * c1 k * α k) • φ k :=
      Finset.sum_congr rfl (fun k _ => by rw [cexp_mu_mul, hc1])
    rw [e]; exact hgen c1 h1
  · have e : ∑ k ∈ s, (cexp ((starRingEnd ℂ) (μ k) * a) * α k) • φ k =
        ∑ k ∈ s, ((Real.exp (-a) : ℂ) * c2 k * α k) • φ k :=
      Finset.sum_congr rfl (fun k _ => by rw [cexp_conj_mu_mul, hc2])
    rw [e]; exact hgen c2 h2


/-! ### Schauder-basis hypotheses: Grünblum bound and failure of unconditionality -/

/-- Grünblum bound: the basis projections `P_N` are uniformly bounded by `Kb` on finite sums.
Every Schauder basis satisfies this with `Kb` its basis constant. -/
def GrunblumBound (φ : ℕ → X) (Kb : ℝ) : Prop :=
  ∀ (s : Finset ℕ) (α : ℕ → ℂ) (N : ℕ),
    ‖∑ j ∈ s.filter (· < N), α j • φ j‖ ≤ Kb * ‖∑ j ∈ s, α j • φ j‖

/-- Sign-unconditionality. A basis is unconditional iff this holds; a *conditional* basis is one
for which it fails. -/
def SignUnconditional (φ : ℕ → X) : Prop :=
  ∃ C : ℝ, ∀ (s : Finset ℕ) (α ε : ℕ → ℂ), (∀ k, ε k = 1 ∨ ε k = -1) →
    ‖∑ k ∈ s, (ε k * α k) • φ k‖ ≤ C * ‖∑ k ∈ s, α k • φ k‖

theorem coeff_bound_of_grunblum {φ : ℕ → X} {Kb : ℝ} (hG : GrunblumBound φ Kb) :
    ∀ (s : Finset ℕ) (α : ℕ → ℂ), ∀ k ∈ s, ‖α k • φ k‖ ≤ (2 * Kb) * ‖∑ j ∈ s, α j • φ j‖ := by
  intro s α k hk
  have hdiff : α k • φ k = ∑ j ∈ s.filter (· < k + 1), α j • φ j -
      ∑ j ∈ s.filter (· < k), α j • φ j := by
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
    have : ∀ j ∈ s, ((if j < k + 1 then α j • φ j else 0) - if j < k then α j • φ j else 0) =
        if j = k then α j • φ j else 0 := by
      intro j _
      by_cases h1 : j = k
      · subst h1; simp
      · by_cases h2 : j < k
        · simp [h1, h2, show j < k + 1 by omega]
        · simp [h1, h2, show ¬ j < k + 1 by omega]
    rw [Finset.sum_congr rfl this, Finset.sum_ite_eq' s k]; simp [hk]
  rw [hdiff]
  calc ‖∑ j ∈ s.filter (· < k + 1), α j • φ j - ∑ j ∈ s.filter (· < k), α j • φ j‖
      ≤ ‖∑ j ∈ s.filter (· < k + 1), α j • φ j‖ + ‖∑ j ∈ s.filter (· < k), α j • φ j‖ :=
        norm_sub_le _ _
    _ ≤ Kb * ‖∑ j ∈ s, α j • φ j‖ + Kb * ‖∑ j ∈ s, α j • φ j‖ :=
        add_le_add (hG s α (k + 1)) (hG s α k)
    _ = (2 * Kb) * ‖∑ j ∈ s, α j • φ j‖ := by ring

theorem sum_scale (s : Finset ℕ) (φ : ℕ → X) (α : ℕ → ℂ) (c : ℂ) :
    ∑ k ∈ s, (c * α k) • φ k = c • ∑ k ∈ s, α k • φ k := by
  rw [Finset.smul_sum]; exact Finset.sum_congr rfl (fun k _ => by rw [smul_smul])

/-- Failure of unconditionality survives deleting any finite head of the basis. -/
theorem tail_not_unconditional {φ : ℕ → X} {K : ℝ}
    (hK : ∀ (s : Finset ℕ) (α : ℕ → ℂ), ∀ k ∈ s, ‖α k • φ k‖ ≤ K * ‖∑ j ∈ s, α j • φ j‖)
    (hnu : ¬ SignUnconditional φ) :
    ∀ (M : ℝ) (k0 : ℕ), ∃ (s : Finset ℕ) (α ε : ℕ → ℂ), (∀ k ∈ s, k0 ≤ k) ∧
      (∀ k, ε k = 1 ∨ ε k = -1) ∧ ‖∑ k ∈ s, α k • φ k‖ ≤ 1 ∧
      M < ‖∑ k ∈ s, (ε k * α k) • φ k‖ := by
  intro M k0
  set K' := max K 0
  have hK'0 : 0 ≤ K' := le_max_right _ _
  have hK' : ∀ (s : Finset ℕ) (α : ℕ → ℂ), ∀ k ∈ s, ‖α k • φ k‖ ≤ K' * ‖∑ j ∈ s, α j • φ j‖ :=
    fun s α k hk => (hK s α k hk).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  set L := K' * k0
  have hL0 : 0 ≤ L := by positivity
  set C := (|M| + 1) * (1 + L) + L
  unfold SignUnconditional at hnu
  push Not at hnu
  obtain ⟨s, α, ε, hε, hbig⟩ := hnu C
  set x := ∑ k ∈ s, α k • φ k
  set ν := ‖x‖
  have hεn : ∀ k, ‖ε k‖ = 1 := fun k => by rcases hε k with h | h <;> simp [h]
  -- `ν > 0`
  have hν : 0 < ν := by
    rcases (norm_nonneg x).lt_or_eq with h | h
    · exact h
    · exfalso
      have hz : ∀ k ∈ s, (ε k * α k) • φ k = 0 := by
        intro k hk
        have := hK' s α k hk
        rw [← h, mul_zero] at this
        rw [mul_smul, norm_le_zero_iff.mp this, smul_zero]
      rw [Finset.sum_eq_zero hz, norm_zero] at hbig
      have hν0 : ν = 0 := h.symm
      rw [hν0, mul_zero] at hbig
      exact lt_irrefl _ hbig
  -- head / tail split
  set s1 := s.filter (· < k0)
  set s2 := s.filter (fun k => ¬ k < k0)
  have hcard : (s1.card : ℝ) ≤ k0 := by
    have : s1 ⊆ Finset.range k0 := fun k hk => by
      simp only [s1, Finset.mem_filter] at hk; simpa using hk.2
    exact_mod_cast (Finset.card_le_card this).trans (by simp)
  have hhead : ∀ e : ℕ → ℂ, (∀ k, ‖e k‖ = 1) →
      ‖∑ k ∈ s1, (e k * α k) • φ k‖ ≤ L * ν := by
    intro e he
    calc ‖∑ k ∈ s1, (e k * α k) • φ k‖ ≤ ∑ k ∈ s1, ‖(e k * α k) • φ k‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ s1, K' * ν := by
          refine Finset.sum_le_sum (fun k hk => ?_)
          rw [mul_smul, norm_smul, he, one_mul]
          exact hK' s α k (Finset.mem_of_mem_filter k hk)
      _ = s1.card * (K' * ν) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ k0 * (K' * ν) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = L * ν := by simp only [L]; ring
  have hsplit : ∀ e : ℕ → ℂ, ∑ k ∈ s, (e k * α k) • φ k =
      ∑ k ∈ s1, (e k * α k) • φ k + ∑ k ∈ s2, (e k * α k) • φ k := fun e =>
    (Finset.sum_filter_add_sum_filter_not s (· < k0) _).symm
  have h1 : ∀ k : ℕ, ‖(fun _ : ℕ => (1 : ℂ)) k‖ = 1 := fun _ => norm_one
  have htail1 : ‖∑ k ∈ s2, α k • φ k‖ ≤ (1 + L) * ν := by
    have hs := hsplit (fun _ => 1)
    have hh := hhead (fun _ => 1) h1
    simp only [one_mul] at hs hh
    have : ∑ k ∈ s2, α k • φ k = x - ∑ k ∈ s1, α k • φ k := by
      have hs' : x = ∑ k ∈ s1, α k • φ k + ∑ k ∈ s2, α k • φ k := hs
      rw [hs']; abel
    rw [this]
    calc ‖x - ∑ k ∈ s1, α k • φ k‖ ≤ ν + ‖∑ k ∈ s1, α k • φ k‖ := norm_sub_le _ _
      _ ≤ ν + L * ν := by linarith
      _ = (1 + L) * ν := by ring
  have htail2 : C * ν - L * ν ≤ ‖∑ k ∈ s2, (ε k * α k) • φ k‖ := by
    have hs := hsplit ε
    have hh := hhead ε hεn
    have := norm_add_le (∑ k ∈ s1, (ε k * α k) • φ k) (∑ k ∈ s2, (ε k * α k) • φ k)
    rw [← hs] at this
    linarith
  -- rescale
  set c : ℂ := ((1 / (ν * (1 + L)) : ℝ) : ℂ)
  have hc : ‖c‖ = 1 / (ν * (1 + L)) := by
    simp only [c, Complex.norm_real, Real.norm_eq_abs]
    exact abs_of_pos (by positivity)
  refine ⟨s2, fun k => c * α k, ε, fun k hk => ?_, hε, ?_, ?_⟩
  · simp only [s2, Finset.mem_filter] at hk; omega
  · rw [sum_scale, norm_smul, hc]
    calc 1 / (ν * (1 + L)) * ‖∑ k ∈ s2, α k • φ k‖ ≤ 1 / (ν * (1 + L)) * ((1 + L) * ν) :=
          mul_le_mul_of_nonneg_left htail1 (by positivity)
      _ = 1 := by field_simp
  · have : ∑ k ∈ s2, (ε k * (c * α k)) • φ k = c • ∑ k ∈ s2, (ε k * α k) • φ k := by
      rw [← sum_scale]; exact Finset.sum_congr rfl (fun k _ => by ring_nf)
    rw [this, norm_smul, hc]
    have hpos : 0 < 1 / (ν * (1 + L)) := by positivity
    calc M < |M| + 1 := by linarith [le_abs_self M]
      _ = 1 / (ν * (1 + L)) * (C * ν - L * ν) := by
          simp only [C]; field_simp; ring
      _ ≤ 1 / (ν * (1 + L)) * ‖∑ k ∈ s2, (ε k * α k) • φ k‖ :=
          mul_le_mul_of_nonneg_left htail2 hpos.le


/-! ### Zwart's remark (arXiv:2611.25759, §2, remark (4)) -/

theorem apply_finite_sum (T : X →L[ℂ] X) (φ : ℕ → X) (c : ℕ → ℂ)
    (hT : ∀ k, T (φ k) = c k • φ k) (s : Finset ℕ) (α : ℕ → ℂ) :
    T (∑ k ∈ s, α k • φ k) = ∑ k ∈ s, (c k * α k) • φ k := by
  rw [map_sum]; refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [map_smul, hT, smul_smul, mul_comm]

/-- **Zwart's remark [Zw26, §2(4)], simultaneous form.** Let `φ` be a conditional Schauder basis
(Grünblum bound `Kb`, not sign-unconditional) of a complex normed space `X`. Let `T t`, `Tcc t`
be ANY bounded operators acting diagonally as the candidate semigroups of `A⁻¹` and `A_cc⁻¹`:
`T t φ_k = e^{μ_k t} φ_k`, `Tcc t φ_k = e^{\bar μ_k t} φ_k`. Then for every `t0 > 0` and every
`C` there is one `t ∈ (0, t0)` at which BOTH `‖T t‖ > C` and `‖Tcc t‖ > C`. -/
theorem zwart_conjecture_simultaneous (φ : ℕ → X) (Kb : ℝ) (hG : GrunblumBound φ Kb)
    (hnu : ¬ SignUnconditional φ) (T Tcc : ℝ → X →L[ℂ] X)
    (hT : ∀ t, 0 ≤ t → ∀ k, T t (φ k) = cexp (μ k * t) • φ k)
    (hTcc : ∀ t, 0 ≤ t → ∀ k, Tcc t (φ k) = cexp ((starRingEnd ℂ) (μ k) * t) • φ k)
    (t0 : ℝ) (ht0 : 0 < t0) (C : ℝ) :
    ∃ t ∈ Set.Ioo 0 t0, C < ‖T t‖ ∧ C < ‖Tcc t‖ := by
  have hK := coeff_bound_of_grunblum hG
  obtain ⟨t, ht, s, α, hx, h1, h2⟩ :=
    simultaneous_blowup φ (2 * Kb) hK (tail_not_unconditional hK hnu) t0 ht0 C
  refine ⟨t, ht, ?_, ?_⟩
  · rw [← apply_finite_sum (T t) φ _ (hT t ht.1.le) s α] at h1
    exact h1.trans_le (((T t).le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) hx))
  · rw [← apply_finite_sum (Tcc t) φ _ (hTcc t ht.1.le) s α] at h2
    exact h2.trans_le (((Tcc t).le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) hx))

/-- Neither candidate family is bounded on any interval `(0, t0)`. -/
theorem zwart_not_locally_bounded (φ : ℕ → X) (Kb : ℝ) (hG : GrunblumBound φ Kb)
    (hnu : ¬ SignUnconditional φ) (T Tcc : ℝ → X →L[ℂ] X)
    (hT : ∀ t, 0 ≤ t → ∀ k, T t (φ k) = cexp (μ k * t) • φ k)
    (hTcc : ∀ t, 0 ≤ t → ∀ k, Tcc t (φ k) = cexp ((starRingEnd ℂ) (μ k) * t) • φ k)
    (t0 : ℝ) (ht0 : 0 < t0) :
    (¬ ∃ C, ∀ t ∈ Set.Ioo 0 t0, ‖T t‖ ≤ C) ∧ (¬ ∃ C, ∀ t ∈ Set.Ioo 0 t0, ‖Tcc t‖ ≤ C) := by
  constructor
  · rintro ⟨C, hC⟩
    obtain ⟨t, ht, h1, -⟩ := zwart_conjecture_simultaneous φ Kb hG hnu T Tcc hT hTcc t0 ht0 C
    exact absurd (hC t ht) (not_le.mpr h1)
  · rintro ⟨C, hC⟩
    obtain ⟨t, ht, -, h2⟩ := zwart_conjecture_simultaneous φ Kb hG hnu T Tcc hT hTcc t0 ht0 C
    exact absurd (hC t ht) (not_le.mpr h2)

/-- A strongly continuous (on `[0, t0]`) family of operators on a Banach space is uniformly
bounded on `[0, t0]` (Banach–Steinhaus). -/
theorem bounded_of_strongly_continuousOn [CompleteSpace X] (T : ℝ → X →L[ℂ] X) (t0 : ℝ)
    (hc : ∀ x, ContinuousOn (fun t => T t x) (Set.Icc 0 t0)) :
    ∃ C, ∀ t ∈ Set.Icc 0 t0, ‖T t‖ ≤ C := by
  have hpt : ∀ x, ∃ C, ∀ i : Set.Icc (0 : ℝ) t0, ‖T i x‖ ≤ C := by
    intro x
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := t0)).exists_bound_of_continuousOn (hc x)
    exact ⟨C, fun i => hC i i.2⟩
  obtain ⟨C, hC⟩ := banach_steinhaus (g := fun i : Set.Icc (0 : ℝ) t0 => T i) hpt
  exact ⟨C, fun t ht => hC ⟨t, ht⟩⟩

/-- **Zwart's remark (arXiv:2611.25759, §2, remark (4)).** For every conditional
Schauder basis of a complex Banach space, neither `A⁻¹` (`φ_k ↦ μ_k φ_k`) nor `A_cc⁻¹`
(`φ_k ↦ \bar μ_k φ_k`) admits a strongly continuous family of bounded operators with the
eigen-relations of its candidate semigroup on any interval `[0, t0]`, `t0 > 0`. In particular
neither generates a `C₀`-semigroup (a `C₀`-semigroup generated by `A⁻¹` necessarily satisfies
`T(t) φ_k = e^{μ_k t} φ_k`, since `φ_k` is an eigenvector of the generator). -/
theorem zwart_conjecture [CompleteSpace X] (φ : ℕ → X) (Kb : ℝ) (hG : GrunblumBound φ Kb)
    (hnu : ¬ SignUnconditional φ) (T Tcc : ℝ → X →L[ℂ] X)
    (hT : ∀ t, 0 ≤ t → ∀ k, T t (φ k) = cexp (μ k * t) • φ k)
    (hTcc : ∀ t, 0 ≤ t → ∀ k, Tcc t (φ k) = cexp ((starRingEnd ℂ) (μ k) * t) • φ k)
    (t0 : ℝ) (ht0 : 0 < t0) :
    (¬ ∀ x, ContinuousOn (fun t => T t x) (Set.Icc 0 t0)) ∧
    (¬ ∀ x, ContinuousOn (fun t => Tcc t x) (Set.Icc 0 t0)) := by
  obtain ⟨h1, h2⟩ := zwart_not_locally_bounded φ Kb hG hnu T Tcc hT hTcc t0 ht0
  constructor
  · intro hc
    obtain ⟨C, hC⟩ := bounded_of_strongly_continuousOn T t0 hc
    exact h1 ⟨C, fun t ht => hC t (Set.Ioo_subset_Icc_self ht)⟩
  · intro hc
    obtain ⟨C, hC⟩ := bounded_of_strongly_continuousOn Tcc t0 hc
    exact h2 ⟨C, fun t ht => hC t (Set.Ioo_subset_Icc_self ht)⟩

/-! ### Zwart §4: window-counting (Hadamard-lacunarity) criterion for uniform boundedness -/

/-- `λ_k = (-1 + i z_k)⁻¹`. -/
noncomputable def lam (z : ℕ → ℝ) (k : ℕ) : ℂ := (-1 + I * (z k : ℂ))⁻¹

/-- `‖e^{λ_{k+1} t} - e^{λ_k t}‖`. -/
noncomputable def varTerm (z : ℕ → ℝ) (t : ℝ) (k : ℕ) : ℝ :=
  ‖cexp (lam z (k + 1) * t) - cexp (lam z k * t)‖

theorem lam_re (z : ℕ → ℝ) (k : ℕ) : (lam z k).re = -1 / (1 + z k ^ 2) := by
  simp [lam, Complex.inv_re, Complex.normSq_apply]; ring

theorem re_lam_mul (z : ℕ → ℝ) (k : ℕ) (t : ℝ) :
    (lam z k * t).re = -t / (1 + z k ^ 2) := by
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, lam_re]; ring

theorem norm_cexp_lam (z : ℕ → ℝ) (k : ℕ) (t : ℝ) :
    ‖cexp (lam z k * t)‖ = Real.exp (-t / (1 + z k ^ 2)) := by
  rw [Complex.norm_exp, re_lam_mul]

theorem re_lam_mul_nonpos (z : ℕ → ℝ) (k : ℕ) {t : ℝ} (ht : 0 ≤ t) : (lam z k * t).re ≤ 0 := by
  rw [re_lam_mul]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)

theorem norm_cexp_lam_le_one (z : ℕ → ℝ) (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ‖cexp (lam z k * t)‖ ≤ 1 := by
  rw [Complex.norm_exp]; exact Real.exp_le_one_iff.mpr (re_lam_mul_nonpos z k ht)

/-- `exp` is 1-Lipschitz on the closed left half-plane. -/
theorem norm_cexp_sub_cexp_le_of_re_nonpos {a b : ℂ} (ha : a.re ≤ 0) (hb : b.re ≤ 0) :
    ‖cexp a - cexp b‖ ≤ ‖a - b‖ := by
  have := (convex_halfSpace_re_le 0).norm_image_sub_le_of_norm_deriv_le (f := cexp) (C := 1)
    (fun x _ => Complex.differentiableAt_exp)
    (fun x hx => by rw [Complex.deriv_exp, Complex.norm_exp]; exact Real.exp_le_one_iff.mpr hx)
    (show b ∈ {c : ℂ | c.re ≤ 0} from hb) (show a ∈ {c : ℂ | c.re ≤ 0} from ha)
  simpa using this

theorem norm_lam_sub_le (z : ℕ → ℝ) (k : ℕ) (h0 : 0 < z k) (h1 : z k ≤ z (k + 1)) :
    ‖lam z (k + 1) - lam z k‖ ≤ 1 / z k - 1 / z (k + 1) := by
  set a := (-1 + I * (z k : ℂ))
  set b := (-1 + I * (z (k + 1) : ℂ))
  have hz1 : 0 < z (k + 1) := lt_of_lt_of_le h0 h1
  have hna : z k ≤ ‖a‖ := by
    have := Complex.abs_im_le_norm a; simp [a] at this; rwa [abs_of_pos h0] at this
  have hnb : z (k + 1) ≤ ‖b‖ := by
    have := Complex.abs_im_le_norm b; simp [b] at this; rwa [abs_of_pos hz1] at this
  have ha0 : a ≠ 0 := by
    intro h; rw [h, norm_zero] at hna; linarith
  have hb0 : b ≠ 0 := by
    intro h; rw [h, norm_zero] at hnb; linarith
  have hdiff : lam z (k + 1) - lam z k = (a - b) / (a * b) := by
    have e1 : lam z k = a⁻¹ := rfl
    have e2 : lam z (k + 1) = b⁻¹ := rfl
    rw [e1, e2]; field_simp
  have hab : ‖a - b‖ = z (k + 1) - z k := by
    have : a - b = ((z k - z (k + 1) : ℝ) : ℂ) * I := by simp [a, b]; ring
    rw [this, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonpos (by linarith)]; ring
  rw [hdiff, norm_div, norm_mul, hab]
  rw [show 1 / z k - 1 / z (k + 1) = (z (k + 1) - z k) / (z k * z (k + 1)) by
    field_simp]
  exact div_le_div_of_nonneg_left (by linarith) (by positivity)
    (mul_le_mul hna hnb hz1.le (norm_nonneg _))

theorem varTerm_le_lip (z : ℕ → ℝ) (k : ℕ) (h0 : 0 < z k) (h1 : z k ≤ z (k + 1)) {t : ℝ}
    (ht : 0 ≤ t) : varTerm z t k ≤ t * (1 / z k - 1 / z (k + 1)) := by
  unfold varTerm
  refine (norm_cexp_sub_cexp_le_of_re_nonpos (re_lam_mul_nonpos z _ ht)
    (re_lam_mul_nonpos z _ ht)).trans ?_
  rw [← sub_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht, mul_comm]
  exact mul_le_mul_of_nonneg_left (norm_lam_sub_le z k h0 h1) ht

theorem varTerm_le_two (z : ℕ → ℝ) (k : ℕ) {t : ℝ} (ht : 0 ≤ t) : varTerm z t k ≤ 2 := by
  unfold varTerm
  refine (norm_sub_le _ _).trans ?_
  linarith [norm_cexp_lam_le_one z (k + 1) ht, norm_cexp_lam_le_one z k ht]

theorem varTerm_le_exp (z : ℕ → ℝ) (k : ℕ) {t r : ℝ} (ht : 0 ≤ t) (hz : 0 ≤ z k)
    (hmono : z k ≤ z (k + 1)) (hr : z (k + 1) < r) :
    varTerm z t k ≤ 2 * Real.exp (-t / (1 + r ^ 2)) := by
  unfold varTerm
  refine (norm_sub_le _ _).trans ?_
  rw [norm_cexp_lam, norm_cexp_lam]
  have hb : ∀ w, 0 ≤ w → w < r → Real.exp (-t / (1 + w ^ 2)) ≤ Real.exp (-t / (1 + r ^ 2)) := by
    intro w hw hwr
    apply Real.exp_le_exp.mpr
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left ht (by positivity) (by nlinarith)
  linarith [hb _ (hz.trans hmono) hr, hb _ hz (lt_of_le_of_lt hmono hr)]


/-- Zone `z_k > t`: exact telescoping, `∑_{k<n, z_k>t} (1/z_k - 1/z_{k+1}) ≤ 1/t`. -/
theorem telescoping_zone (z : ℕ → ℝ) (hpos : ∀ k, 0 < z k) (hmono : Monotone z) {t : ℝ}
    (ht : 0 < t) (n : ℕ) :
    ∑ k ∈ range n, (if t < z k then 1 / z k - 1 / z (k + 1) else 0) ≤ 1 / t := by
  set g : ℕ → ℝ := fun m => if t < z m then 1 / z m else 1 / t
  have hg_le : ∀ m, g m ≤ 1 / t := by
    intro m; simp only [g]; split_ifs with h
    · exact one_div_le_one_div_of_le ht h.le
    · exact le_rfl
  have hg_nn : ∀ m, 0 ≤ g m := by
    intro m; simp only [g]; split_ifs
    · exact (one_div_pos.mpr (hpos m)).le
    · exact (one_div_pos.mpr ht).le
  have key : ∀ n, ∑ k ∈ range n, (if t < z k then 1 / z k - 1 / z (k + 1) else 0) + g n ≤ 1 / t := by
    intro n
    induction n with
    | zero => simpa using hg_le 0
    | succ n ih =>
      rw [Finset.sum_range_succ]
      by_cases h : t < z n
      · have h' : t < z (n + 1) := lt_of_lt_of_le h (hmono (Nat.le_succ n))
        have e1 : g n = 1 / z n := by simp [g, h]
        have e2 : g (n + 1) = 1 / z (n + 1) := by simp [g, h']
        simp only [h, ↓reduceIte]; rw [e2]; rw [e1] at ih; linarith
      · have e1 : g n = 1 / t := by simp [g, h]
        simp only [h, ↓reduceIte]; rw [e1] at ih; linarith [hg_le (n + 1)]
  linarith [key n, hg_nn n]

/-- **Window-counting criterion (closes the sufficiency half of Zwart §4).** Let `z` be positive
and uniformly separated (`z_{k+1} ≥ z_k + ε`), and assume the two-window lacunarity condition:
every window `[√s, s]`, `s ≥ 1`, contains at most `W` of the `z_k`. Then
`sup_{t ≥ 0} ∑_k ‖e^{λ_{k+1} t} - e^{λ_k t}‖ < ∞`, `λ_k = (-1 + i z_k)⁻¹`. -/
theorem window_criterion (z : ℕ → ℝ) (ε : ℝ) (hε : 0 < ε) (hz0 : 0 < z 0)
    (hsep : ∀ k, z k + ε ≤ z (k + 1)) (W : ℕ)
    (hW : ∀ s : ℝ, 1 ≤ s → ∀ F : Finset ℕ, (∀ k ∈ F, Real.sqrt s ≤ z k ∧ z k ≤ s) → F.card ≤ W) :
    ∃ C, ∀ t, 0 ≤ t → ∀ n, ∑ k ∈ range n, varTerm z t k ≤ C := by
  have hmono : Monotone z := monotone_nat_of_le_succ (fun k => by linarith [hsep k])
  have hlow : ∀ k, z 0 + k * ε ≤ z k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => push_cast; linarith [hsep k]
  have hpos : ∀ k, 0 < z k := fun k => by
    have := hlow k; have : 0 ≤ (k : ℝ) * ε := by positivity
    linarith
  have hsucc : ∀ k, z k ≤ z (k + 1) := fun k => hmono (Nat.le_succ k)
  have hlipnn : ∀ k, 0 ≤ 1 / z k - 1 / z (k + 1) := fun k =>
    sub_nonneg.mpr (one_div_le_one_div_of_le (hpos k) (hsucc k))
  refine ⟨(2 * (2 / ε + 1) + 4 * W + 3) + 1 / z 0, ?_⟩
  intro t ht n
  have hC1 : 0 ≤ 2 * (2 / ε + 1) + 4 * (W : ℝ) + 3 := by positivity
  have hC2 : 0 ≤ 1 / z 0 := (one_div_pos.mpr hz0).le
  rcases lt_or_ge t 1 with ht1 | ht1
  · -- small times: global telescoping
    have : ∑ k ∈ range n, varTerm z t k ≤ ∑ k ∈ range n, t * (1 / z k - 1 / z (k + 1)) :=
      Finset.sum_le_sum (fun k _ => varTerm_le_lip z k (hpos k) (hsucc k) ht)
    rw [← Finset.mul_sum, Finset.sum_range_sub' (fun k => 1 / z k)] at this
    have hzn : 0 < 1 / z n := one_div_pos.mpr (hpos n)
    have : t * (1 / z 0 - 1 / z n) ≤ 1 / z 0 := by nlinarith
    linarith
  · -- large times: four zones
    set u := Real.sqrt t
    set r := Real.sqrt u
    have hu1 : 1 ≤ u := Real.one_le_sqrt.mpr ht1
    have hr0 : 0 ≤ r := Real.sqrt_nonneg _
    have hr2 : r ^ 2 = u := Real.sq_sqrt (by linarith)
    have hu2 : u ^ 2 = t := Real.sq_sqrt ht
    have hr1 : 1 ≤ r := by nlinarith
    have hru : r ≤ u := by nlinarith
    have hut : u ≤ t := by nlinarith
    have htpos : 0 < t := by linarith
    set S := range n
    set A := S.filter (fun k => z (k + 1) < r)
    set S1 := S.filter (fun k => ¬ z (k + 1) < r)
    set B1 := S1.filter (fun k => z (k + 1) < u)
    set S2 := S1.filter (fun k => ¬ z (k + 1) < u)
    set B2 := S2.filter (fun k => z (k + 1) ≤ t)
    set S3 := S2.filter (fun k => ¬ z (k + 1) ≤ t)
    set Cr := S3.filter (fun k => z k ≤ t)
    set D := S3.filter (fun k => ¬ z k ≤ t)
    have hsplit : ∑ k ∈ S, varTerm z t k = ∑ k ∈ A, varTerm z t k + (∑ k ∈ B1, varTerm z t k +
        (∑ k ∈ B2, varTerm z t k + (∑ k ∈ Cr, varTerm z t k + ∑ k ∈ D, varTerm z t k))) := by
      rw [(Finset.sum_filter_add_sum_filter_not S (fun k => z (k + 1) < r) _).symm,
        (Finset.sum_filter_add_sum_filter_not S1 (fun k => z (k + 1) < u) _).symm,
        (Finset.sum_filter_add_sum_filter_not S2 (fun k => z (k + 1) ≤ t) _).symm,
        (Finset.sum_filter_add_sum_filter_not S3 (fun k => z k ≤ t) _).symm]
    -- zone A
    have hA : ∑ k ∈ A, varTerm z t k ≤ 2 * (2 / ε + 1) := by
      have hcardA : (A.card : ℝ) ≤ r / ε + 1 := by
        have hsub : A ⊆ range ⌈r / ε⌉₊ := by
          intro k hk
          simp only [A, S, Finset.mem_filter, Finset.mem_range] at hk
          have h1 := hlow (k + 1)
          have h2 : ((k + 1 : ℕ) : ℝ) * ε < r := by linarith [hk.2]
          have h3 : ((k + 1 : ℕ) : ℝ) < r / ε := by rw [lt_div_iff₀ hε]; exact h2
          have h4 := Nat.le_ceil (r / ε)
          simp only [Finset.mem_range]
          have : ((k : ℕ) : ℝ) < ⌈r / ε⌉₊ := by push_cast at h3; linarith
          exact_mod_cast this
        have := Finset.card_le_card hsub
        rw [Finset.card_range] at this
        have h5 := Nat.ceil_lt_add_one (show 0 ≤ r / ε by positivity)
        have : (A.card : ℝ) ≤ ⌈r / ε⌉₊ := by exact_mod_cast this
        linarith
      have hterm : ∀ k ∈ A, varTerm z t k ≤ 2 * Real.exp (-t / (1 + r ^ 2)) := by
        intro k hk
        simp only [A, Finset.mem_filter] at hk
        exact varTerm_le_exp z k ht (hpos k).le (hsucc k) hk.2
      have hexp : Real.exp (-t / (1 + r ^ 2)) ≤ Real.exp (-(u / 2)) := by
        apply Real.exp_le_exp.mpr
        rw [hr2, ← hu2, neg_div, neg_le_neg_iff, le_div_iff₀ (by positivity)]
        nlinarith
      have hue : u * Real.exp (-(u / 2)) ≤ 2 := by
        have h1 := Real.add_one_le_exp (u / 2)
        have h2 : Real.exp (u / 2) * Real.exp (-(u / 2)) = 1 := by
          rw [← Real.exp_add]; simp
        have h3 := Real.exp_pos (-(u / 2))
        nlinarith
      have he1 : Real.exp (-(u / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      calc ∑ k ∈ A, varTerm z t k ≤ ∑ k ∈ A, 2 * Real.exp (-t / (1 + r ^ 2)) :=
            Finset.sum_le_sum hterm
        _ = A.card * (2 * Real.exp (-t / (1 + r ^ 2))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (r / ε + 1) * (2 * Real.exp (-(u / 2))) :=
            mul_le_mul hcardA (by linarith) (by positivity) (by positivity)
        _ ≤ (u / ε + 1) * (2 * Real.exp (-(u / 2))) :=
            mul_le_mul_of_nonneg_right (by
              have : r / ε ≤ u / ε := div_le_div_of_nonneg_right hru hε.le
              linarith) (by positivity)
        _ = 2 * ((u * Real.exp (-(u / 2))) / ε + Real.exp (-(u / 2))) := by ring
        _ ≤ 2 * (2 / ε + 1) := by
            have : (u * Real.exp (-(u / 2))) / ε ≤ 2 / ε := div_le_div_of_nonneg_right hue hε.le
            linarith
    -- windows
    have hwin : ∀ (F : Finset ℕ) (s : ℝ), 1 ≤ s →
        (∀ k ∈ F, Real.sqrt s ≤ z (k + 1) ∧ z (k + 1) ≤ s) → ∑ k ∈ F, varTerm z t k ≤ 2 * W := by
      intro F s hs hF
      have hcard : (F.image (· + 1)).card ≤ W := by
        apply hW s hs
        intro m hm
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hm
        exact hF k hk
      rw [Finset.card_image_of_injective _ (add_left_injective 1)] at hcard
      calc ∑ k ∈ F, varTerm z t k ≤ ∑ k ∈ F, (2 : ℝ) :=
            Finset.sum_le_sum (fun k _ => varTerm_le_two z k ht)
        _ = F.card * 2 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ W * 2 := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by norm_num)
        _ = 2 * W := by ring
    have hB1 : ∑ k ∈ B1, varTerm z t k ≤ 2 * W := by
      refine hwin B1 u hu1 (fun k hk => ?_)
      simp only [B1, S1, Finset.mem_filter] at hk
      exact ⟨by simp only [r] at hk; linarith [hk.1.2], hk.2.le⟩
    have hB2 : ∑ k ∈ B2, varTerm z t k ≤ 2 * W := by
      refine hwin B2 t ht1 (fun k hk => ?_)
      simp only [B2, S2, Finset.mem_filter] at hk
      exact ⟨by simp only [u] at hk; linarith [hk.1.2], hk.2⟩
    -- crossing index
    have hCr : ∑ k ∈ Cr, varTerm z t k ≤ 2 := by
      have hcard : Cr.card ≤ 1 := by
        apply Finset.card_le_one.mpr
        intro a ha b hb
        simp only [Cr, S3, Finset.mem_filter] at ha hb
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with h | h
        · have := hmono (show a + 1 ≤ b by omega); linarith [ha.1.2, hb.2]
        · have := hmono (show b + 1 ≤ a by omega); linarith [hb.1.2, ha.2]
      calc ∑ k ∈ Cr, varTerm z t k ≤ ∑ k ∈ Cr, (2 : ℝ) :=
            Finset.sum_le_sum (fun k _ => varTerm_le_two z k ht)
        _ = Cr.card * 2 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 1 * 2 := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by norm_num)
        _ = 2 := by ring
    -- zone D: telescoping
    have hD : ∑ k ∈ D, varTerm z t k ≤ 1 := by
      have hsubD : D ⊆ S.filter (fun k => t < z k) := by
        intro k hk
        simp only [D, S3, S2, S1, Finset.mem_filter] at hk
        simp only [Finset.mem_filter]
        exact ⟨hk.1.1.1.1, lt_of_not_ge hk.2⟩
      calc ∑ k ∈ D, varTerm z t k ≤ ∑ k ∈ D, t * (1 / z k - 1 / z (k + 1)) :=
            Finset.sum_le_sum (fun k _ => varTerm_le_lip z k (hpos k) (hsucc k) ht)
        _ ≤ ∑ k ∈ S.filter (fun k => t < z k), t * (1 / z k - 1 / z (k + 1)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsubD
              (fun k _ _ => mul_nonneg ht (hlipnn k))
        _ = t * ∑ k ∈ S, (if t < z k then 1 / z k - 1 / z (k + 1) else 0) := by
            rw [Finset.sum_filter, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun k _ => ?_)
            split_ifs <;> simp
        _ ≤ t * (1 / t) :=
            mul_le_mul_of_nonneg_left (telescoping_zone z hpos hmono htpos n) ht
        _ = 1 := by field_simp
    rw [hsplit]
    linarith


/-- The Lorist–Meyries–Veraar sequence is two-window lacunary with `W = 1`. -/
theorem y_window (s : ℝ) (hs : 1 ≤ s) (F : Finset ℕ)
    (hF : ∀ k ∈ F, Real.sqrt s ≤ y k ∧ y k ≤ s) : F.card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro a ha b hb
  by_contra hne
  have key : ∀ a b, a ∈ F → b ∈ F → a < b → False := by
    intro a b ha hb hab
    have h1 := (hF a ha).1
    have h2 := (hF b hb).2
    have h3 : y (a + 1) ≤ y b := y_strictMono.monotone (by omega)
    have h4 := sq_y_le a
    have h5 : Real.sqrt s ^ 2 = s := Real.sq_sqrt (by linarith)
    have h6 : Real.sqrt s ^ 2 ≤ y a ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    have h7 := y_lt_succ a
    have : y a ^ 2 < y (a + 1) := by rw [y_succ]; linarith
    linarith
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact key a b ha hb h
  · exact key b a hb ha h

/-- Hadamard lacunarity `z_k² < z_{k+M}` implies the two-window condition with `W = M`. -/
theorem window_of_hadamard (z : ℕ → ℝ) (hmono : Monotone z) (M : ℕ)
    (hH : ∀ k, z k ^ 2 < z (k + M)) (s : ℝ) (hs : 1 ≤ s) (F : Finset ℕ)
    (hF : ∀ k ∈ F, Real.sqrt s ≤ z k ∧ z k ≤ s) : F.card ≤ M := by
  by_contra hc
  push Not at hc
  have hne : F.Nonempty := Finset.card_pos.mp (by omega)
  set a := F.min' hne
  set b := F.max' hne
  have hsub : F ⊆ Finset.Icc a b := fun k hk =>
    Finset.mem_Icc.mpr ⟨F.min'_le k hk, F.le_max' k hk⟩
  have hcard := Finset.card_le_card hsub
  rw [Nat.card_Icc] at hcard
  have hab : a + M ≤ b := by omega
  have h1 := (hF a (F.min'_mem hne)).1
  have h2 := (hF b (F.max'_mem hne)).2
  have h3 := hmono hab
  have h4 := hH a
  have h5 : Real.sqrt s ^ 2 = s := Real.sq_sqrt (by linarith)
  have h6 : Real.sqrt s ^ 2 ≤ z a ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
  linarith

/-- Corollary: uniform boundedness of the variation for the LMV/Zwart sequence `y`
(the boundedness of the semigroup `e^{tA}` used in Zwart's §2), re-derived from the window
criterion. -/
theorem lmv_variation_bounded :
    ∃ C, ∀ t, 0 ≤ t → ∀ n, ∑ k ∈ range n, varTerm y t k ≤ C :=
  window_criterion y 1 one_pos (y_pos 0) (fun k => by linarith [two_mul_y_le k, one_le_y k]) 1
    (fun s hs F hF => y_window s hs F hF)


theorem lam_im (z : ℕ → ℝ) (k : ℕ) : (lam z k).im = -z k / (1 + z k ^ 2) := by
  simp [lam, Complex.inv_im, Complex.normSq_apply]; ring

theorem norm_cexp_sub_one_ge (w : ℂ) (hw : 0 ≤ w.re) :
    (1 - Real.cos w.im) / 2 ≤ ‖cexp w - 1‖ := by
  have hsq : ‖cexp w - 1‖ ^ 2 =
      (Real.exp w.re - 1) ^ 2 + 2 * Real.exp w.re * (1 - Real.cos w.im) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.exp_re, Complex.exp_im, Complex.one_re,
      Complex.one_im, sub_zero]
    have := Real.sin_sq_add_cos_sq w.im
    linear_combination (Real.exp w.re) ^ 2 * this
  have he : 1 ≤ Real.exp w.re := Real.one_le_exp hw
  have hc1 : 0 ≤ 1 - Real.cos w.im := by linarith [Real.cos_le_one w.im]
  have hc2 : 1 - Real.cos w.im ≤ 2 := by linarith [Real.neg_one_le_cos w.im]
  have hN := norm_nonneg (cexp w - 1)
  have h2 : 2 * (1 - Real.cos w.im) ≤ ‖cexp w - 1‖ ^ 2 := by
    rw [hsq]; nlinarith [sq_nonneg (Real.exp w.re - 1)]
  nlinarith

theorem integral_one_sub_cos_ge (β c : ℝ) (hc : 0 < c) (hβ : c ≤ |β|) :
    min (1 / 3) (2 * c ^ 2 / Real.pi ^ 2) ≤ ∫ τ in (1 : ℝ)..2, (1 - Real.cos (β * τ)) := by
  -- reduce to `b = |β| > 0`
  have hcos : ∀ τ : ℝ, Real.cos (β * τ) = Real.cos (|β| * τ) := by
    intro τ
    rcases abs_cases β with ⟨h, -⟩ | ⟨h, -⟩
    · rw [h]
    · rw [h, neg_mul, Real.cos_neg]
  simp_rw [hcos]
  set b := |β| with hb
  have hb0 : 0 < b := lt_of_lt_of_le hc hβ
  have hpi := Real.pi_pos
  by_cases hsmall : b ≤ Real.pi / 2
  · -- pointwise bound
    have hpt : ∀ τ ∈ Set.Icc (1 : ℝ) 2, 2 * c ^ 2 / Real.pi ^ 2 ≤ 1 - Real.cos (b * τ) := by
      intro τ hτ
      set x := b * τ
      have hx1 : c ≤ x := by
        have : b ≤ b * τ := le_mul_of_one_le_right hb0.le hτ.1
        linarith
      have hx2 : x ≤ Real.pi := by
        have : b * τ ≤ b * 2 := mul_le_mul_of_nonneg_left hτ.2 hb0.le
        linarith
      have hcx : Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 := by
        have h1 := Real.cos_two_mul (x / 2)
        have h2 := Real.sin_sq_add_cos_sq (x / 2)
        rw [show 2 * (x / 2) = x by ring] at h1
        nlinarith
      have hs : 2 / Real.pi * (x / 2) ≤ Real.sin (x / 2) :=
        Real.mul_le_sin (by linarith) (by linarith)
      have hs' : c / Real.pi ≤ Real.sin (x / 2) := by
        have : c / Real.pi ≤ 2 / Real.pi * (x / 2) := by
          rw [show 2 / Real.pi * (x / 2) = x / Real.pi by field_simp]
          exact div_le_div_of_nonneg_right hx1 hpi.le
        linarith
      have hcp : 0 ≤ c / Real.pi := div_nonneg hc.le hpi.le
      have : (c / Real.pi) ^ 2 ≤ Real.sin (x / 2) ^ 2 := pow_le_pow_left₀ hcp hs' 2
      rw [hcx]
      have : 2 * c ^ 2 / Real.pi ^ 2 = 2 * (c / Real.pi) ^ 2 := by ring
      nlinarith
    have hint := intervalIntegral.integral_mono_on (by norm_num : (1 : ℝ) ≤ 2)
      ((continuous_const : Continuous fun _ : ℝ => 2 * c ^ 2 / Real.pi ^ 2).intervalIntegrable (μ := MeasureTheory.volume) 1 2)
      ((by fun_prop : Continuous fun τ : ℝ => 1 - Real.cos (b * τ)).intervalIntegrable (μ := MeasureTheory.volume) 1 2)
      hpt
    rw [intervalIntegral.integral_const] at hint
    simp only [smul_eq_mul] at hint
    norm_num at hint
    exact (min_le_right _ _).trans (by linarith)
  · push Not at hsmall
    have hval : ∫ τ in (1 : ℝ)..2, (1 - Real.cos (b * τ)) =
        1 - (Real.sin (2 * b) - Real.sin b) / b := by
      rw [intervalIntegral.integral_sub (f := fun _ => (1 : ℝ)) (g := fun τ => Real.cos (b * τ))
        ((continuous_const : Continuous fun _ : ℝ => (1 : ℝ)).intervalIntegrable 1 2)
        ((by fun_prop : Continuous fun τ : ℝ => Real.cos (b * τ)).intervalIntegrable 1 2)]
      rw [intervalIntegral.integral_const]
      have := intervalIntegral.integral_comp_mul_left (a := (1 : ℝ)) (b := 2)
        Real.cos hb0.ne'
      rw [this, integral_cos]
      simp only [smul_eq_mul]
      rw [mul_one, show b * 2 = 2 * b by ring]
      field_simp
      ring
    rw [hval]
    refine (min_le_left _ _).trans ?_
    by_cases hmid : b ≤ Real.pi
    · have h1 : 0 ≤ Real.sin b := Real.sin_nonneg_of_nonneg_of_le_pi hb0.le hmid
      have h2 : Real.sin (2 * b) ≤ 0 := by
        have : Real.sin (2 * b) = - Real.sin (2 * b - Real.pi) := by
          rw [Real.sin_sub_pi]; ring
        rw [this]
        have : 0 ≤ Real.sin (2 * b - Real.pi) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
        linarith
      have : (Real.sin (2 * b) - Real.sin b) / b ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) hb0.le
      linarith
    · push Not at hmid
      have h3 := Real.pi_gt_three
      have hnum : Real.sin (2 * b) - Real.sin b ≤ 2 := by
        linarith [Real.sin_le_one (2 * b), Real.neg_one_le_sin b]
      have : (Real.sin (2 * b) - Real.sin b) / b ≤ 2 / 3 := by
        rw [div_le_iff₀ hb0]; nlinarith
      linarith

theorem norm_cexp_lam_sub_telescope (z : ℕ → ℝ) (t : ℝ) {a b : ℕ} (hab : a ≤ b) :
    ‖cexp (lam z b * t) - cexp (lam z a * t)‖ ≤ ∑ k ∈ Ico a b, varTerm z t k := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [Finset.sum_Ico_succ_top hab]
    calc ‖cexp (lam z (b + 1) * t) - cexp (lam z a * t)‖
        = ‖(cexp (lam z (b + 1) * t) - cexp (lam z b * t)) +
            (cexp (lam z b * t) - cexp (lam z a * t))‖ := by ring_nf
      _ ≤ varTerm z t b + ∑ k ∈ Ico a b, varTerm z t k := by
          exact (norm_add_le _ _).trans (add_le_add (le_of_eq rfl) ih)
      _ = _ := by ring

theorem sum_chain_Ico (f : ℕ → ℝ) (p : ℕ → ℕ) : ∀ m : ℕ, (∀ i < m, p i ≤ p (i + 1)) →
    p 0 ≤ p m ∧ ∑ i ∈ range m, ∑ k ∈ Ico (p i) (p (i + 1)), f k = ∑ k ∈ Ico (p 0) (p m), f k
  | 0, _ => by simp
  | m + 1, h => by
    obtain ⟨h0, ih⟩ := sum_chain_Ico f p m (fun i hi => h i (by omega))
    have hm := h m (by omega)
    refine ⟨h0.trans hm, ?_⟩
    rw [Finset.sum_range_succ, ih, Finset.sum_Ico_consecutive _ h0 hm]

theorem varTerm_nonneg (z : ℕ → ℝ) (t : ℝ) (k : ℕ) : 0 ≤ varTerm z t k := norm_nonneg _

/-- Lower bound for one jump of the variation: `‖e^{λ_q t} − e^{λ_p t}‖ ≥
e^{−t/(1+z_p²)} (1 − cos((Im λ_q − Im λ_p) t)) / 2` whenever `z_p² ≤ z_q²`, `t ≥ 0`. -/
theorem norm_cexp_lam_sub_ge (z : ℕ → ℝ) {p q : ℕ} (hpq : z p ^ 2 ≤ z q ^ 2) {t : ℝ}
    (ht : 0 ≤ t) :
    Real.exp (-t / (1 + z p ^ 2)) * ((1 - Real.cos (((lam z q).im - (lam z p).im) * t)) / 2) ≤
      ‖cexp (lam z q * t) - cexp (lam z p * t)‖ := by
  have hsplit : cexp (lam z q * t) - cexp (lam z p * t) =
      cexp (lam z p * t) * (cexp ((lam z q - lam z p) * t) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]; ring_nf
  rw [hsplit, norm_mul, norm_cexp_lam]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  have hre : 0 ≤ ((lam z q - lam z p) * t).re := by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      Complex.sub_re, lam_re, lam_re]
    refine mul_nonneg ?_ ht
    rw [div_sub_div _ _ (by positivity) (by positivity)]
    apply div_nonneg _ (by positivity)
    nlinarith
  have him : ((lam z q - lam z p) * t).im = ((lam z q).im - (lam z p).im) * t := by
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add,
      Complex.sub_im]
  have := norm_cexp_sub_one_ge _ hre
  rwa [him] at this

/-- **Chain lemma.** If the variation `∑_k ‖e^{λ_{k+1} t} − e^{λ_k t}‖` is bounded by `V` for all
`t ≥ 0`, then any increasing chain of indices `p 0 < ⋯ < p m` whose scaled imaginary gaps
`T |Im λ_{p(i+1)} − Im λ_{p i}|` are at least `c`, at a scale `T ≤ 1 + z_{p i}²`, has length
`m ≤ V / (e^{−2}/2 · min(1/3, 2c²/π²))`. -/
theorem chain_lower_bound (z : ℕ → ℝ) (hmono : Monotone z) (hpos : ∀ k, 0 < z k) (V : ℝ)
    (hV : ∀ t, 0 ≤ t → ∀ n, ∑ k ∈ range n, varTerm z t k ≤ V)
    (p : ℕ → ℕ) (m : ℕ) (hp : ∀ i < m, p i < p (i + 1)) (T c : ℝ) (hT : 0 < T) (hc : 0 < c)
    (hTz : ∀ i < m, T ≤ 1 + z (p i) ^ 2)
    (hgap : ∀ i < m, c ≤ |T * ((lam z (p (i + 1))).im - (lam z (p i)).im)|) :
    (m : ℝ) * (Real.exp (-2) / 2 * min (1 / 3) (2 * c ^ 2 / Real.pi ^ 2)) ≤ V := by
  set β : ℕ → ℝ := fun i => T * ((lam z (p (i + 1))).im - (lam z (p i)).im) with hβ
  set κ : ℝ := Real.exp (-2) / 2
  have hκ : 0 < κ := by positivity
  have hpt : ∀ τ ∈ Set.Icc (1 : ℝ) 2,
      ∑ i ∈ range m, κ * (1 - Real.cos (β i * τ)) ≤ V := by
    intro τ hτ
    set t := τ * T
    have ht : 0 ≤ t := by have := hτ.1; positivity
    have hterm : ∀ i ∈ range m, κ * (1 - Real.cos (β i * τ)) ≤
        ∑ k ∈ Ico (p i) (p (i + 1)), varTerm z t k := by
      intro i hi
      have hi' := Finset.mem_range.mp hi
      have hle : p i ≤ p (i + 1) := (hp i hi').le
      have hzz : z (p i) ^ 2 ≤ z (p (i + 1)) ^ 2 :=
        pow_le_pow_left₀ (hpos _).le (hmono hle) 2
      refine le_trans ?_ (norm_cexp_lam_sub_telescope z t hle)
      refine le_trans ?_ (norm_cexp_lam_sub_ge z hzz ht)
      have hexp : Real.exp (-2) ≤ Real.exp (-t / (1 + z (p i) ^ 2)) := by
        apply Real.exp_le_exp.mpr
        rw [neg_div, neg_le_neg_iff, div_le_iff₀ (by positivity)]
        have := hTz i hi'
        have h2 := hτ.2
        nlinarith
      have hcos : Real.cos (β i * τ) =
          Real.cos (((lam z (p (i + 1))).im - (lam z (p i)).im) * t) := by
        congr 1; simp only [hβ, t]; ring
      rw [hcos]
      have h0 : 0 ≤ (1 - Real.cos (((lam z (p (i + 1))).im - (lam z (p i)).im) * t)) / 2 := by
        linarith [Real.cos_le_one (((lam z (p (i + 1))).im - (lam z (p i)).im) * t)]
      calc κ * (1 - Real.cos (((lam z (p (i + 1))).im - (lam z (p i)).im) * t))
          = Real.exp (-2) *
              ((1 - Real.cos (((lam z (p (i + 1))).im - (lam z (p i)).im) * t)) / 2) := by
            simp only [κ]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hexp h0
    obtain ⟨-, hsum⟩ := sum_chain_Ico (varTerm z t) p m (fun i hi => (hp i hi).le)
    calc ∑ i ∈ range m, κ * (1 - Real.cos (β i * τ))
        ≤ ∑ i ∈ range m, ∑ k ∈ Ico (p i) (p (i + 1)), varTerm z t k := Finset.sum_le_sum hterm
      _ = ∑ k ∈ Ico (p 0) (p m), varTerm z t k := hsum
      _ ≤ ∑ k ∈ range (p m), varTerm z t k := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro k hk; simp only [Finset.mem_Ico] at hk; exact Finset.mem_range.mpr hk.2
          · intro k _ _; exact varTerm_nonneg z t k
      _ ≤ V := hV t ht (p m)
  have hint := intervalIntegral.integral_mono_on (by norm_num : (1 : ℝ) ≤ 2)
    ((by fun_prop : Continuous fun τ : ℝ => ∑ i ∈ range m, κ * (1 - Real.cos (β i * τ))).intervalIntegrable
      (μ := MeasureTheory.volume) 1 2)
    ((continuous_const : Continuous fun _ : ℝ => V).intervalIntegrable (μ := MeasureTheory.volume) 1 2)
    hpt
  rw [intervalIntegral.integral_const, intervalIntegral.integral_finsetSum] at hint
  · simp only [smul_eq_mul] at hint
    norm_num at hint
    have hlow : ∀ i ∈ range m, κ * min (1 / 3) (2 * c ^ 2 / Real.pi ^ 2) ≤
        ∫ τ in (1 : ℝ)..2, κ * (1 - Real.cos (β i * τ)) := by
      intro i hi
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left
        (integral_one_sub_cos_ge (β i) c hc (hgap i (Finset.mem_range.mp hi))) hκ.le
    have := Finset.sum_le_sum hlow
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
    simp_rw [intervalIntegral.integral_const_mul] at this
    linarith
  · intro i _
    exact (by fun_prop : Continuous fun τ : ℝ => κ * (1 - Real.cos (β i * τ))).intervalIntegrable _ _

theorem lam_im_sub (z : ℕ → ℝ) (p q : ℕ) :
    (lam z q).im - (lam z p).im =
      (z q - z p) * (z p * z q - 1) / ((1 + z p ^ 2) * (1 + z q ^ 2)) := by
  rw [lam_im, lam_im, div_sub_div _ _ (by positivity) (by positivity),
    div_eq_div_iff (by positivity) (by positivity)]
  ring

/-- Scaled gap inside one dyadic shell `[u, 2u]`, `u ≥ 2`, for `ε`-separated points. -/
theorem shell_gap {x y u ε : ℝ} (hu : 2 ≤ u) (hε : 0 < ε) (hux : u ≤ x) (hxy : x + ε ≤ y)
    (hy : y ≤ 2 * u) :
    ε / 10 ≤ |u ^ 2 * ((y - x) * (x * y - 1) / ((1 + x ^ 2) * (1 + y ^ 2)))| := by
  have hx2 : 2 ≤ x := hu.trans hux
  have hy2 : 2 ≤ y := by linarith
  have hD : 0 < (1 + x ^ 2) * (1 + y ^ 2) := by positivity
  have hxy4 : 4 ≤ x * y := by nlinarith
  have hnum : 0 ≤ u ^ 2 * ((y - x) * (x * y - 1)) := by
    have : 0 ≤ (y - x) * (x * y - 1) := mul_nonneg (by linarith) (by linarith)
    positivity
  rw [← mul_div_assoc, abs_of_nonneg (div_nonneg hnum hD.le), le_div_iff₀ hD]
  have h1 : 1 + x ^ 2 ≤ 5 / 4 * x ^ 2 := by nlinarith
  have h2 : 1 + y ^ 2 ≤ 5 / 4 * y ^ 2 := by nlinarith
  have hDle : (1 + x ^ 2) * (1 + y ^ 2) ≤ 25 / 16 * (x * y) ^ 2 := by
    have := mul_le_mul h1 h2 (by positivity) (by positivity); nlinarith
  have hxyu : x * y ≤ 4 * u ^ 2 := by nlinarith
  have hN : ε * (3 / 4 * (x * y)) * u ^ 2 ≤ u ^ 2 * ((y - x) * (x * y - 1)) := by
    have hA : ε ≤ y - x := by linarith
    have hB : 3 / 4 * (x * y) ≤ x * y - 1 := by linarith
    have := mul_le_mul hA hB (by positivity) (by linarith)
    nlinarith [sq_nonneg u]
  have hxy0 : 0 < x * y := by positivity
  calc ε / 10 * ((1 + x ^ 2) * (1 + y ^ 2)) ≤ ε / 10 * (25 / 16 * (x * y) ^ 2) :=
        mul_le_mul_of_nonneg_left hDle (by positivity)
    _ = 5 / 32 * ε * (x * y) * (x * y) := by ring
    _ ≤ 5 / 32 * ε * (x * y) * (4 * u ^ 2) :=
        mul_le_mul_of_nonneg_left hxyu (by positivity)
    _ ≤ ε * (3 / 4 * (x * y)) * u ^ 2 := by
        have h0 : 0 ≤ ε * (x * y) * u ^ 2 := by positivity
        linarith
    _ ≤ _ := hN

/-- Scaled gap between two points with ratio at least `2`, at scale `s ≥ x`. -/
theorem doubling_gap {x y s : ℝ} (hx : 2 ≤ x) (hxy : 2 * x ≤ y) (hxs : x ≤ s) :
    1 / 5 ≤ |s * ((y - x) * (x * y - 1) / ((1 + x ^ 2) * (1 + y ^ 2)))| := by
  have hy : 4 ≤ y := by linarith
  have hD : 0 < (1 + x ^ 2) * (1 + y ^ 2) := by positivity
  have hxy4 : 4 ≤ x * y := by nlinarith
  have hp : 0 ≤ (y - x) * (x * y - 1) := mul_nonneg (by linarith) (by linarith)
  have hs0 : 0 ≤ s := by linarith
  rw [← mul_div_assoc, abs_of_nonneg (div_nonneg (mul_nonneg hs0 hp) hD.le), le_div_iff₀ hD]
  have h1 : 1 + x ^ 2 ≤ 5 / 4 * x ^ 2 := by nlinarith
  have h2 : 1 + y ^ 2 ≤ 5 / 4 * y ^ 2 := by nlinarith
  have hDle : (1 + x ^ 2) * (1 + y ^ 2) ≤ 25 / 16 * (x * y) ^ 2 := by
    have := mul_le_mul h1 h2 (by positivity) (by positivity); nlinarith
  have hA : y / 2 ≤ y - x := by linarith
  have hB : 3 / 4 * (x * y) ≤ x * y - 1 := by linarith
  have hAB : y / 2 * (3 / 4 * (x * y)) ≤ (y - x) * (x * y - 1) :=
    mul_le_mul hA hB (by positivity) (by linarith)
  calc 1 / 5 * ((1 + x ^ 2) * (1 + y ^ 2)) ≤ 1 / 5 * (25 / 16 * (x * y) ^ 2) := by linarith
    _ ≤ x * (y / 2 * (3 / 4 * (x * y))) := by nlinarith [sq_nonneg (x * y)]
    _ ≤ x * ((y - x) * (x * y - 1)) := mul_le_mul_of_nonneg_left hAB (by linarith)
    _ ≤ s * ((y - x) * (x * y - 1)) := mul_le_mul_of_nonneg_right hxs hp

/-- **Shell bound.** Under a variation bound `V`, an `ε`-separated sequence has at most
`V / (e^{−2}/2 · η)` + 1 points in each dyadic shell `[u, 2u]`, `u ≥ 2`, where
`η = min(1/3, 2(ε/10)²/π²)`. -/
theorem shell_count_bound (z : ℕ → ℝ) (ε : ℝ) (hε : 0 < ε) (hz0 : 0 < z 0)
    (hsep : ∀ k, z k + ε ≤ z (k + 1)) (V : ℝ)
    (hV : ∀ t, 0 ≤ t → ∀ n, ∑ k ∈ range n, varTerm z t k ≤ V)
    {u : ℝ} (hu : 2 ≤ u) {a b : ℕ} (hab : a ≤ b) (ha : u ≤ z a) (hb : z b ≤ 2 * u) :
    ((b - a : ℕ) : ℝ) * (Real.exp (-2) / 2 * min (1 / 3) (2 * (ε / 10) ^ 2 / Real.pi ^ 2)) ≤
      V := by
  have hmono : Monotone z := monotone_nat_of_le_succ (fun k => by linarith [hsep k])
  have hpos : ∀ k, 0 < z k := fun k => lt_of_lt_of_le hz0 (hmono (Nat.zero_le k))
  refine chain_lower_bound z hmono hpos V hV (fun i => a + i) (b - a) (fun i _ => by omega)
    (u ^ 2) (ε / 10) (by positivity) (by positivity) ?_ ?_
  · intro i _
    have : u ≤ z (a + i) := ha.trans (hmono (by omega))
    nlinarith
  · intro i hi
    rw [lam_im_sub]
    exact shell_gap hu hε (ha.trans (hmono (by omega))) (hsep (a + i))
      ((hmono (show a + (i + 1) ≤ b by omega)).trans hb)

/-- **Doubling-chain bound.** Under a variation bound `V`, a finite set of indices whose points
lie in `[√s, s]`, `s ≥ 4`, and pairwise have ratio at least `2`, has at most
`V / (e^{−2}/2 · min(1/3, 2/(25π²)))` + 1 elements. -/
theorem doubling_set_bound (z : ℕ → ℝ) (hmono : Monotone z) (hpos : ∀ k, 0 < z k) (V : ℝ)
    (hV : ∀ t, 0 ≤ t → ∀ n, ∑ k ∈ range n, varTerm z t k ≤ V)
    {s : ℝ} (hs : 4 ≤ s) (P : Finset ℕ) (hP : ∀ k ∈ P, Real.sqrt s ≤ z k ∧ z k ≤ s)
    (hsep2 : ∀ p ∈ P, ∀ q ∈ P, p < q → 2 * z p ≤ z q) :
    ((P.card : ℝ) - 1) * (Real.exp (-2) / 2 * min (1 / 3) (2 * (1 / 5) ^ 2 / Real.pi ^ 2)) ≤
      V := by
  have hV0 : 0 ≤ V := by simpa using hV 0 le_rfl 0
  have hη : 0 < Real.exp (-2) / 2 * min (1 / 3) (2 * (1 / 5) ^ 2 / Real.pi ^ 2) := by
    have := Real.pi_pos; positivity
  rcases Nat.eq_zero_or_pos P.card with h0 | hpos'
  · rw [h0]; push_cast; nlinarith
  set n := P.card with hn
  set e := P.orderEmbOfFin rfl
  set p : ℕ → ℕ := fun i => e ⟨min i (n - 1), by omega⟩ with hpdef
  have hmem : ∀ i, p i ∈ P := fun i => Finset.orderEmbOfFin_mem P rfl _
  have hsqrt : 2 ≤ Real.sqrt s := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hs
  have hp : ∀ i < n - 1, p i < p (i + 1) := by
    intro i hi
    simp only [hpdef]
    apply e.strictMono
    simp only [Fin.mk_lt_mk]; omega
  have key := chain_lower_bound z hmono hpos V hV p (n - 1) hp s (1 / 5) (by linarith)
    (by norm_num) ?_ ?_
  · have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    rwa [hcast] at key
  · intro i _
    have h1 := (hP _ (hmem i)).1
    have : Real.sqrt s ^ 2 ≤ z (p i) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    rw [Real.sq_sqrt (by linarith)] at this
    linarith
  · intro i hi
    rw [lam_im_sub]
    exact doubling_gap (hsqrt.trans (hP _ (hmem i)).1)
      (hsep2 _ (hmem i) _ (hmem (i + 1)) (hp i hi)) (hP _ (hmem i)).2

/-- Dyadic index `⌊log₂ r⌋` of a real `r ≥ 1`: `2^j ≤ r < 2^(j+1)`. -/
theorem dyadic_index_spec {r : ℝ} (hr : 1 ≤ r) :
    (2 : ℝ) ^ Nat.log 2 ⌊r⌋₊ ≤ r ∧ r < (2 : ℝ) ^ (Nat.log 2 ⌊r⌋₊ + 1) := by
  have hf : 1 ≤ ⌊r⌋₊ := Nat.le_floor (by exact_mod_cast hr)
  constructor
  · have h1 : 2 ^ Nat.log 2 ⌊r⌋₊ ≤ ⌊r⌋₊ := Nat.pow_log_le_self 2 (by omega)
    have h2 : ((⌊r⌋₊ : ℕ) : ℝ) ≤ r := Nat.floor_le (by linarith)
    calc (2 : ℝ) ^ Nat.log 2 ⌊r⌋₊ = ((2 ^ Nat.log 2 ⌊r⌋₊ : ℕ) : ℝ) := by push_cast; ring
      _ ≤ _ := by exact_mod_cast h1
      _ ≤ r := h2
  · have h1 : ⌊r⌋₊ < 2 ^ (Nat.log 2 ⌊r⌋₊).succ := Nat.lt_pow_succ_log_self (by norm_num) _
    have h2 : r < (⌊r⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one r
    have h3 : ((⌊r⌋₊ : ℕ) : ℝ) + 1 ≤ ((2 ^ (Nat.log 2 ⌊r⌋₊ + 1) : ℕ) : ℝ) := by
      exact_mod_cast h1
    push_cast at h3
    linarith

/-- **Converse of the window criterion (Zwart §4).** If `z` is positive and `ε`-separated and the
variation `∑_k ‖e^{λ_{k+1} t} − e^{λ_k t}‖`, `λ_k = (−1 + i z_k)⁻¹`, is bounded uniformly in
`t ≥ 0`, then the two-window condition holds: every window `[√s, s]`, `s ≥ 1`, contains a
uniformly bounded number of the `z_k`. -/
theorem window_of_variation_bounded (z : ℕ → ℝ) (ε : ℝ) (hε : 0 < ε) (hz0 : 0 < z 0)
    (hsep : ∀ k, z k + ε ≤ z (k + 1)) (V : ℝ)
    (hV : ∀ t, 0 ≤ t → ∀ n, ∑ k ∈ range n, varTerm z t k ≤ V) :
    ∃ W : ℕ, ∀ s : ℝ, 1 ≤ s → ∀ F : Finset ℕ,
      (∀ k ∈ F, Real.sqrt s ≤ z k ∧ z k ≤ s) → F.card ≤ W := by
  have hmono : Monotone z := monotone_nat_of_le_succ (fun k => by linarith [hsep k])
  have hpos : ∀ k, 0 < z k := fun k => lt_of_lt_of_le hz0 (hmono (Nat.zero_le k))
  have hlow : ∀ k : ℕ, z 0 + k * ε ≤ z k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => push_cast; linarith [hsep k]
  have hsmono : StrictMono z := strictMono_nat_of_lt_succ (fun k => by linarith [hsep k])
  have hpi := Real.pi_pos
  set κ : ℝ := Real.exp (-2) / 2 with hκ
  set η₁ : ℝ := min (1 / 3) (2 * (ε / 10) ^ 2 / Real.pi ^ 2) with hη₁
  set η₂ : ℝ := min (1 / 3) (2 * (1 / 5) ^ 2 / Real.pi ^ 2) with hη₂
  have hκη₁ : 0 < κ * η₁ := by positivity
  have hκη₂ : 0 < κ * η₂ := by positivity
  set K : ℕ := ⌊V / (κ * η₁)⌋₊
  set L : ℕ := ⌊V / (κ * η₂)⌋₊
  set N₀ : ℕ := ⌊4 / ε⌋₊ + 1
  refine ⟨max N₀ (2 * (L + 1) * (K + 1)), ?_⟩
  intro s hs F hF
  by_cases hs4 : s < 4
  · -- small windows: all points satisfy `z_k < 4`
    refine le_trans ?_ (le_max_left _ _)
    have hsub : F ⊆ range N₀ := by
      intro k hk
      have h1 := (hF k hk).2
      have h2 := hlow k
      have hk' : (k : ℝ) < 4 / ε := by
        rw [lt_div_iff₀ hε]; linarith [hpos 0]
      have : k ≤ ⌊4 / ε⌋₊ := Nat.le_floor hk'.le
      exact Finset.mem_range.mpr (by omega)
    simpa using Finset.card_le_card hsub
  push Not at hs4
  refine le_trans ?_ (le_max_right _ _)
  rcases F.eq_empty_or_nonempty with hFe | hne
  · simp [hFe]
  have hsqrt : 2 ≤ Real.sqrt s := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hs4
  set a := F.min' hne
  have haF : a ∈ F := F.min'_mem hne
  have hza : 2 ≤ z a := hsqrt.trans (hF a haF).1
  have hza0 : 0 < z a := by linarith
  set φ : ℕ → ℕ := fun k => Nat.log 2 ⌊z k / z a⌋₊ with hφ
  have hratio : ∀ k ∈ F, 1 ≤ z k / z a := by
    intro k hk
    rw [le_div_iff₀ hza0, one_mul]; exact hmono (F.min'_le k hk)
  have hspec : ∀ k ∈ F, (2 : ℝ) ^ φ k * z a ≤ z k ∧ z k < (2 : ℝ) ^ (φ k + 1) * z a := by
    intro k hk
    obtain ⟨h1, h2⟩ := dyadic_index_spec (hratio k hk)
    exact ⟨(le_div_iff₀ hza0).mp h1, (div_lt_iff₀ hza0).mp h2⟩
  have hφmono : ∀ k k', k ≤ k' → φ k ≤ φ k' := by
    intro k k' h
    apply Nat.log_mono_right
    apply Nat.floor_le_floor
    exact div_le_div_of_nonneg_right (hmono h) hza0.le
  -- fibres have at most `K + 1` elements
  have hfib : ∀ j ∈ F.image φ, (F.filter (fun k => φ k = j)).card ≤ K + 1 := by
    intro j hj
    obtain ⟨k0, hk0, hk0j⟩ := Finset.mem_image.mp hj
    have hne' : (F.filter (fun k => φ k = j)).Nonempty := ⟨k0, by simp [hk0, hk0j]⟩
    set Fj := F.filter (fun k => φ k = j)
    set p := Fj.min' hne'
    set q := Fj.max' hne'
    have hpF : p ∈ Fj := Fj.min'_mem hne'
    have hqF : q ∈ Fj := Fj.max'_mem hne'
    simp only [Fj, Finset.mem_filter] at hpF hqF
    have hpq : p ≤ q := Fj.min'_le_max' hne'
    set u : ℝ := (2 : ℝ) ^ j * z a
    have hu : 2 ≤ u := by
      have : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
      nlinarith
    have hup : u ≤ z p := by
      have := (hspec p hpF.1).1; rwa [hpF.2] at this
    have huq : z q ≤ 2 * u := by
      have := (hspec q hqF.1).2; rw [hqF.2, pow_succ] at this
      simp only [u]; linarith
    have hb := shell_count_bound z ε hε hz0 hsep V hV hu hpq hup huq
    have hqp : q - p ≤ K := by
      apply Nat.le_floor
      rw [le_div_iff₀ hκη₁]
      calc ((q - p : ℕ) : ℝ) * (κ * η₁) = ((q - p : ℕ) : ℝ) * (Real.exp (-2) / 2 *
          min (1 / 3) (2 * (ε / 10) ^ 2 / Real.pi ^ 2)) := by simp only [κ, η₁]
        _ ≤ V := hb
    have hsub : Fj ⊆ Finset.Icc p q := fun k hk =>
      Finset.mem_Icc.mpr ⟨Fj.min'_le k hk, Fj.le_max' k hk⟩
    have := Finset.card_le_card hsub
    rw [Nat.card_Icc] at this
    omega
  -- a set of dyadic indices that are pairwise `≥ 2` apart has at most `L + 1` elements
  have hsel : ∀ S ⊆ F.image φ, (∀ j ∈ S, ∀ j' ∈ S, j < j' → j + 2 ≤ j') → S.card ≤ L + 1 := by
    intro S hS hgap
    classical
    let rep : ℕ → ℕ := fun j => if h : ∃ k ∈ F, φ k = j then h.choose else 0
    have hrep : ∀ j ∈ S, rep j ∈ F ∧ φ (rep j) = j := by
      intro j hj
      have h : ∃ k ∈ F, φ k = j := by
        obtain ⟨k, hk, hkj⟩ := Finset.mem_image.mp (hS hj); exact ⟨k, hk, hkj⟩
      have e : rep j = h.choose := dite_eq_left_of_eq_true (eq_true h)
      rw [e]
      exact h.choose_spec
    have hinj : Set.InjOn rep S := by
      intro j hj j' hj' h
      have := congrArg φ h
      rwa [(hrep j hj).2, (hrep j' hj').2] at this
    set P := S.image rep
    have hcard : P.card = S.card := Finset.card_image_of_injOn hinj
    have hPF : ∀ k ∈ P, k ∈ F := by
      intro k hk
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
      exact (hrep j hj).1
    have hsep2 : ∀ p ∈ P, ∀ q ∈ P, p < q → 2 * z p ≤ z q := by
      intro p hp q hq hpq
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨j', hj', rfl⟩ := Finset.mem_image.mp hq
      have hle := hφmono _ _ hpq.le
      rw [(hrep j hj).2, (hrep j' hj').2] at hle
      have hne : j ≠ j' := by
        intro h; subst h; exact (lt_irrefl _ hpq)
      have hjj := hgap j hj j' hj' (lt_of_le_of_ne hle hne)
      have h1 := (hspec _ (hrep j hj).1).2
      have h2 := (hspec _ (hrep j' hj').1).1
      rw [(hrep j hj).2] at h1
      rw [(hrep j' hj').2] at h2
      have h3 : (2 : ℝ) ^ (j + 2) ≤ 2 ^ j' := pow_le_pow_right₀ (by norm_num) hjj
      have h4 : (2 : ℝ) ^ (j + 2) = 2 * 2 ^ (j + 1) := by ring
      nlinarith
    have hb := doubling_set_bound z hmono hpos V hV hs4 P
      (fun k hk => hF k (hPF k hk)) hsep2
    have : P.card - 1 ≤ L := by
      apply Nat.le_floor
      rw [le_div_iff₀ hκη₂]
      rcases Nat.eq_zero_or_pos P.card with h0 | h0
      · rw [h0]; simp; have := hV 0 le_rfl 0; simpa using this
      · have hc : ((P.card - 1 : ℕ) : ℝ) = (P.card : ℝ) - 1 := by
          rw [Nat.cast_sub h0]; simp
        rw [hc]; simpa only [κ, η₂] using hb
    omega
  have hcard := Finset.card_eq_sum_card_image φ F
  have hsum : ∑ j ∈ F.image φ, (F.filter (fun k => φ k = j)).card ≤
      (F.image φ).card * (K + 1) := by
    have := Finset.sum_le_card_nsmul (F.image φ) _ (K + 1) hfib
    simpa using this
  have himg : (F.image φ).card ≤ 2 * (L + 1) := by
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := F.image φ) (fun j => j % 2 = 0)
    have he := hsel ((F.image φ).filter (fun j => j % 2 = 0)) (Finset.filter_subset _ _)
      (fun j hj j' hj' h => by
        simp only [Finset.mem_filter] at hj hj'; omega)
    have ho := hsel ((F.image φ).filter (fun j => ¬ j % 2 = 0)) (Finset.filter_subset _ _)
      (fun j hj j' hj' h => by
        simp only [Finset.mem_filter] at hj hj'; omega)
    omega
  calc F.card = ∑ j ∈ F.image φ, (F.filter (fun k => φ k = j)).card := hcard
    _ ≤ (F.image φ).card * (K + 1) := hsum
    _ ≤ 2 * (L + 1) * (K + 1) := Nat.mul_le_mul_right _ himg

/-- **A two-window lacunarity condition characterizing Zwart's variation bound (both directions).** For a positive `ε`-separated sequence `z`,
the variation `∑_k ‖e^{λ_{k+1} t} − e^{λ_k t}‖`, `λ_k = (−1 + i z_k)⁻¹`, is bounded uniformly
in `t ≥ 0` if and only if every window `[√s, s]`, `s ≥ 1`, contains a uniformly bounded number
of the `z_k`. -/
theorem window_criterion_iff (z : ℕ → ℝ) (ε : ℝ) (hε : 0 < ε) (hz0 : 0 < z 0)
    (hsep : ∀ k, z k + ε ≤ z (k + 1)) :
    (∃ W : ℕ, ∀ s : ℝ, 1 ≤ s → ∀ F : Finset ℕ,
      (∀ k ∈ F, Real.sqrt s ≤ z k ∧ z k ≤ s) → F.card ≤ W) ↔
    (∃ C, ∀ t, 0 ≤ t → ∀ n, ∑ k ∈ range n, varTerm z t k ≤ C) := by
  constructor
  · rintro ⟨W, hW⟩
    exact window_criterion z ε hε hz0 hsep W hW
  · rintro ⟨C, hC⟩
    exact window_of_variation_bounded z ε hε hz0 hsep C hC

/-! ### Discharging the eigen-relation hypothesis -/

section Eigen

/-- An orbit `t ↦ T t φ` that is continuous on `[0, ∞)` and has right derivative `μ • T t φ` at
every `t ≥ 0`, with `T 0 φ = φ`, is the exponential orbit `T t φ = e^{μ t} φ`. -/
theorem eigen_action_of_right_deriv (T : ℝ → X →L[ℂ] X) (φ : X) (μ : ℂ) (h0 : T 0 φ = φ)
    (hcont : ContinuousOn (fun t => T t φ) (Set.Ici 0))
    (hd : ∀ t, 0 ≤ t → HasDerivWithinAt (fun s => T s φ) (μ • T t φ) (Set.Ici t) t) :
    ∀ t, 0 ≤ t → T t φ = cexp (μ * t) • φ := by
  set g : ℝ → X := fun s => cexp (-μ * s) • T s φ with hg
  have hcexp : ∀ t : ℝ, HasDerivAt (fun s : ℝ => cexp (-μ * s)) (cexp (-μ * t) * (-μ)) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => -μ * (s : ℂ)) (-μ * 1) t :=
      (hasDerivAt_id t).ofReal_comp.const_mul (-μ)
    simpa using h1.cexp
  have hgd : ∀ t, 0 ≤ t → HasDerivWithinAt g 0 (Set.Ici t) t := by
    intro t ht
    have := ((hcexp t).hasDerivWithinAt (s := Set.Ici t)).smul (hd t ht)
    convert this using 1
    rw [smul_smul, ← add_smul]
    have : cexp (-μ * t) * μ + cexp (-μ * t) * -μ = 0 := by ring
    rw [this, zero_smul]
  have hgc : ContinuousOn g (Set.Ici 0) := by
    apply ContinuousOn.smul _ hcont
    exact (Continuous.continuousOn (by fun_prop))
  intro t ht
  have hconst := constant_of_has_deriv_right_zero (f := g) (a := 0) (b := t)
    (hgc.mono Set.Icc_subset_Ici_self) (fun x hx => hgd x hx.1) t ⟨ht, le_rfl⟩
  simp only [hg, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul, h0] at hconst
  calc T t φ = cexp (μ * t) • (cexp (-μ * t) • T t φ) := by
        rw [smul_smul, ← Complex.exp_add]; ring_nf; rw [Complex.exp_zero, one_smul]
    _ = cexp (μ * t) • φ := by rw [hconst]

/-- **Eigen-relation from derivative data.** If `T 0 φ = φ` and `t ↦ T t φ` has derivative
`μ • T t φ` within `[0, ∞)` at every `t ≥ 0`, then `T t φ = e^{μ t} φ` for all `t ≥ 0`. -/
theorem eigen_semigroup_action (T : ℝ → X →L[ℂ] X) (φ : X) (μ : ℂ) (h0 : T 0 φ = φ)
    (hd : ∀ t, 0 ≤ t → HasDerivWithinAt (fun s => T s φ) (μ • T t φ) (Set.Ici 0) t) :
    ∀ t, 0 ≤ t → T t φ = cexp (μ * t) • φ :=
  eigen_action_of_right_deriv T φ μ h0
    (fun t ht => (hd t ht).continuousWithinAt)
    (fun t ht => (hd t ht).mono (Set.Ici_subset_Ici.mpr ht))

/-- **Eigenvectors of the generator of a `C₀`-semigroup.** Let `T` satisfy the semigroup law on
`[0, ∞)`, `T 0 φ = φ`, let `t ↦ T t φ` be continuous on `[0, ∞)`, and let `φ` lie in the domain
of the generator with eigenvalue `μ`, i.e. `(T h φ − φ)/h → μ φ` as `h ↓ 0`. Then
`T t φ = e^{μ t} φ` for all `t ≥ 0`. -/
theorem eigen_action_of_generator (T : ℝ → X →L[ℂ] X) (φ : X) (μ : ℂ)
    (hsg : ∀ s t, 0 ≤ s → 0 ≤ t → T (s + t) = T s * T t) (h0 : T 0 φ = φ)
    (hcont : ContinuousOn (fun t => T t φ) (Set.Ici 0))
    (hgen : HasDerivWithinAt (fun h => T h φ) (μ • φ) (Set.Ici 0) 0) :
    ∀ t, 0 ≤ t → T t φ = cexp (μ * t) • φ := by
  refine eigen_action_of_right_deriv T φ μ h0 hcont (fun t ht => ?_)
  have hshift : HasDerivWithinAt (fun s : ℝ => s - t) 1 (Set.Ici t) t :=
    ((hasDerivAt_id t).sub_const t).hasDerivWithinAt
  have hmaps : Set.MapsTo (fun s : ℝ => s - t) (Set.Ici t) (Set.Ici 0) :=
    fun s hs => by simp only [Set.mem_Ici] at hs ⊢; linarith
  have hgen' : HasDerivWithinAt (fun h => T h φ) (μ • φ) (Set.Ici 0) (t - t) := by
    rwa [sub_self]
  have hcomp := HasDerivWithinAt.scomp (h := fun s : ℝ => s - t) t hgen' hshift hmaps
  have happ := ((T t).restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt t hcomp
  have hval : ((T t).restrictScalars ℝ) ((1 : ℝ) • μ • φ) = μ • T t φ := by
    rw [one_smul, ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.map_smul]
  rw [hval] at happ
  have happ' : HasDerivWithinAt (fun s => T t (T (s - t) φ)) (μ • T t φ) (Set.Ici t) t := happ
  refine happ'.congr (fun s hs => ?_) ?_
  · simp only [Set.mem_Ici] at hs
    have e : s = t + (s - t) := by ring
    conv_lhs => rw [e, hsg t (s - t) ht (by linarith)]
    rfl
  · have e : t = t + (t - t) := by ring
    conv_lhs => rw [e, hsg t (t - t) ht (by simp)]
    rfl

end Eigen

/-! ### Complex versus sign unconditionality -/

section Unconditional

/-- Unconditionality with respect to complex multipliers of modulus at most one. -/
def ComplexUnconditional (φ : ℕ → X) : Prop :=
  ∃ C : ℝ, ∀ (s : Finset ℕ) (α ξ : ℕ → ℂ), (∀ k, ‖ξ k‖ ≤ 1) →
    ‖∑ k ∈ s, (ξ k * α k) • φ k‖ ≤ C * ‖∑ k ∈ s, α k • φ k‖

/-- Sign bounds extend to real multipliers in `[-1, 1]` with the same constant (every point of the
cube `[-1, 1]^s` is a convex combination of its vertices). -/
theorem real_multiplier_bound (φ : ℕ → X) (C : ℝ)
    (hC : ∀ (s : Finset ℕ) (α ε : ℕ → ℂ), (∀ k, ε k = 1 ∨ ε k = -1) →
      ‖∑ k ∈ s, (ε k * α k) • φ k‖ ≤ C * ‖∑ k ∈ s, α k • φ k‖)
    (s : Finset ℕ) (α : ℕ → ℂ) :
    ∀ a : ℕ → ℝ, (∀ k, |a k| ≤ 1) →
      ‖∑ k ∈ s, ((a k : ℂ) * α k) • φ k‖ ≤ C * ‖∑ k ∈ s, α k • φ k‖ := by
  classical
  set M := C * ‖∑ k ∈ s, α k • φ k‖
  suffices h : ∀ n : ℕ, ∀ a : ℕ → ℝ, (∀ k, |a k| ≤ 1) →
      (s.filter (fun k => a k ≠ 1 ∧ a k ≠ -1)).card ≤ n →
      ‖∑ k ∈ s, ((a k : ℂ) * α k) • φ k‖ ≤ M from
    fun a ha => h _ a ha le_rfl
  intro n
  induction n with
  | zero =>
    intro a _ hcard
    have hall : ∀ k ∈ s, a k = 1 ∨ a k = -1 := by
      intro k hk
      by_contra hne
      push Not at hne
      have : k ∈ s.filter (fun k => a k ≠ 1 ∧ a k ≠ -1) := by simp [hk, hne.1, hne.2]
      have := Finset.card_pos.mpr ⟨k, this⟩
      omega
    set ε : ℕ → ℂ := fun k => if a k = 1 ∨ a k = -1 then (a k : ℂ) else 1
    have hε : ∀ k, ε k = 1 ∨ ε k = -1 := by
      intro k
      simp only [ε]
      split_ifs with h
      · rcases h with h | h
        · left; rw [h]; simp
        · right; rw [h]; simp
      · left; rfl
    have hsum : ∑ k ∈ s, ((a k : ℂ) * α k) • φ k = ∑ k ∈ s, (ε k * α k) • φ k := by
      refine Finset.sum_congr rfl (fun k hk => ?_)
      simp [ε, hall k hk]
    rw [hsum]; exact hC s α ε hε
  | succ n ih =>
    intro a ha hcard
    by_cases hle : (s.filter (fun k => a k ≠ 1 ∧ a k ≠ -1)).card ≤ n
    · exact ih a ha hle
    push Not at hle
    obtain ⟨j, hj⟩ : (s.filter (fun k => a k ≠ 1 ∧ a k ≠ -1)).Nonempty :=
      Finset.card_pos.mp (by omega)
    set ap := Function.update a j 1
    set am := Function.update a j (-1)
    have hap : ∀ k, |ap k| ≤ 1 := by
      intro k; by_cases hk : k = j
      · subst hk; simp [ap]
      · simp [ap, Function.update_of_ne hk, ha k]
    have ham : ∀ k, |am k| ≤ 1 := by
      intro k; by_cases hk : k = j
      · subst hk; simp [am]
      · simp [am, Function.update_of_ne hk, ha k]
    have hsub : ∀ b : ℝ, b = 1 ∨ b = -1 →
        (s.filter (fun k => Function.update a j b k ≠ 1 ∧ Function.update a j b k ≠ -1)) ⊆
          (s.filter (fun k => a k ≠ 1 ∧ a k ≠ -1)).erase j := by
      intro b hb k hk
      simp only [Finset.mem_filter] at hk
      have hkj : k ≠ j := by
        intro h; subst h; simp only [Function.update_self] at hk
        rcases hb with hb | hb <;> simp_all
      rw [Function.update_of_ne hkj] at hk
      simp [hkj, hk]
    have hcj := Finset.card_erase_of_mem hj
    have hcp : (s.filter (fun k => ap k ≠ 1 ∧ ap k ≠ -1)).card ≤ n := by
      have := Finset.card_le_card (hsub 1 (Or.inl rfl)); simp only [ap]; omega
    have hcm : (s.filter (fun k => am k ≠ 1 ∧ am k ≠ -1)).card ≤ n := by
      have := Finset.card_le_card (hsub (-1) (Or.inr rfl)); simp only [am]; omega
    have hjb := ha j
    have h1 : 0 ≤ (1 + a j) / 2 := by linarith [neg_abs_le (a j)]
    have h2 : 0 ≤ (1 - a j) / 2 := by linarith [le_abs_self (a j)]
    have hid : ∑ k ∈ s, ((a k : ℂ) * α k) • φ k =
        (((1 + a j) / 2 : ℝ) : ℂ) • ∑ k ∈ s, ((ap k : ℂ) * α k) • φ k +
        (((1 - a j) / 2 : ℝ) : ℂ) • ∑ k ∈ s, ((am k : ℂ) * α k) • φ k := by
      rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [smul_smul, smul_smul, ← add_smul]
      congr 1
      by_cases hk : k = j
      · subst hk; simp only [ap, am, Function.update_self]; push_cast; ring
      · simp only [ap, am, Function.update_of_ne hk]; push_cast; ring
    rw [hid]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg h1, abs_of_nonneg h2]
    have e1 := ih ap hap hcp
    have e2 := ih am ham hcm
    nlinarith

/-- **Complex and sign unconditionality coincide** (the complex constant is at most twice the
sign constant). In particular "conditional" may equivalently be read as failure of either. -/
theorem complexUnconditional_iff_signUnconditional (φ : ℕ → X) :
    ComplexUnconditional φ ↔ SignUnconditional φ := by
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨C, fun s α ε hε => hC s α ε (fun k => ?_)⟩
    rcases hε k with h | h <;> simp [h]
  · rintro ⟨C, hC⟩
    refine ⟨2 * C, fun s α ξ hξ => ?_⟩
    have hre := real_multiplier_bound φ C hC s α (fun k => (ξ k).re)
      (fun k => (Complex.abs_re_le_norm _).trans (hξ k))
    have him := real_multiplier_bound φ C hC s α (fun k => (ξ k).im)
      (fun k => (Complex.abs_im_le_norm _).trans (hξ k))
    have hsplit : ∑ k ∈ s, (ξ k * α k) • φ k =
        ∑ k ∈ s, (((ξ k).re : ℂ) * α k) • φ k + I • ∑ k ∈ s, (((ξ k).im : ℂ) * α k) • φ k := by
      rw [Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [smul_smul, ← add_smul]
      congr 1
      conv_lhs => rw [← Complex.re_add_im (ξ k)]
      ring
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Complex.norm_I, one_mul]
    linarith

end Unconditional

/-! ### Zwart's remark for `C₀`-semigroups, eigen-relations discharged -/

section NoSemigroup

theorem family_unbounded (φ : ℕ → X) (Kb : ℝ) (hG : GrunblumBound φ Kb)
    (hnu : ¬ SignUnconditional φ) (c : ℕ → ℂ) (hc : (∀ k, c k = μ k) ∨
      (∀ k, c k = (starRingEnd ℂ) (μ k))) (T : ℝ → X →L[ℂ] X)
    (hT : ∀ t, 0 ≤ t → ∀ k, T t (φ k) = cexp (c k * t) • φ k)
    (t0 : ℝ) (ht0 : 0 < t0) (C : ℝ) : ∃ t ∈ Set.Ioo 0 t0, C < ‖T t‖ := by
  have hK := coeff_bound_of_grunblum hG
  obtain ⟨t, ht, s, α, hx, h1, h2⟩ :=
    simultaneous_blowup φ (2 * Kb) hK (tail_not_unconditional hK hnu) t0 ht0 C
  refine ⟨t, ht, ?_⟩
  have hsum : T t (∑ k ∈ s, α k • φ k) = ∑ k ∈ s, (cexp (c k * t) * α k) • φ k :=
    apply_finite_sum (T t) φ _ (hT t ht.1.le) s α
  have hbig : C < ‖T t (∑ k ∈ s, α k • φ k)‖ := by
    rw [hsum]
    rcases hc with hc | hc
    · simp_rw [hc]; exact h1
    · simp_rw [hc]; exact h2
  exact hbig.trans_le (((T t).le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) hx))

/-- **Zwart's remark (arXiv:2611.25759, §2, remark (4)) for `C₀`-semigroups.** Let `φ` be a
Schauder basis of a complex Banach space with Grünblum bound `Kb` that is not (sign-, or
equivalently complex-) unconditional. Then there is no `C₀`-semigroup (`T 0 = 1`, semigroup law,
strong continuity on `[0, ∞)`) whose generator has the eigenpairs `(φ_k, μ_k)`, and none whose
generator has the eigenpairs `(φ_k, \bar μ_k)`. Here the eigenpair condition is the generator
relation `(T h φ_k − φ_k)/h → μ_k φ_k` as `h ↓ 0`; the action `T t φ_k = e^{μ_k t} φ_k` is
derived (`eigen_action_of_generator`), not assumed. -/
theorem zwart_no_C0_semigroup [CompleteSpace X] (φ : ℕ → X) (Kb : ℝ) (hG : GrunblumBound φ Kb)
    (hnu : ¬ SignUnconditional φ) (c : ℕ → ℂ)
    (hc : (∀ k, c k = μ k) ∨ (∀ k, c k = (starRingEnd ℂ) (μ k))) :
    ¬ ∃ T : ℝ → X →L[ℂ] X, T 0 = 1 ∧
      (∀ s t, 0 ≤ s → 0 ≤ t → T (s + t) = T s * T t) ∧
      (∀ x, ContinuousOn (fun t => T t x) (Set.Ici 0)) ∧
      ∀ k, HasDerivWithinAt (fun h => T h (φ k)) (c k • φ k) (Set.Ici 0) 0 := by
  rintro ⟨T, hT0, hsg, hcont, hgen⟩
  have hT : ∀ t, 0 ≤ t → ∀ k, T t (φ k) = cexp (c k * t) • φ k := fun t ht k =>
    eigen_action_of_generator T (φ k) (c k) hsg (by rw [hT0]; rfl) (hcont (φ k)) (hgen k) t ht
  obtain ⟨C, hC⟩ := bounded_of_strongly_continuousOn T 1
    (fun x => (hcont x).mono Set.Icc_subset_Ici_self)
  obtain ⟨t, ht, hbig⟩ := family_unbounded φ Kb hG hnu c hc T hT 1 one_pos C
  exact absurd (hC t (Set.Ioo_subset_Icc_self ht)) (not_le.mpr hbig)

/-- The same statement with conditionality expressed through complex multipliers. -/
theorem zwart_no_C0_semigroup_complex [CompleteSpace X] (φ : ℕ → X) (Kb : ℝ)
    (hG : GrunblumBound φ Kb) (hnu : ¬ ComplexUnconditional φ) (c : ℕ → ℂ)
    (hc : (∀ k, c k = μ k) ∨ (∀ k, c k = (starRingEnd ℂ) (μ k))) :
    ¬ ∃ T : ℝ → X →L[ℂ] X, T 0 = 1 ∧
      (∀ s t, 0 ≤ s → 0 ≤ t → T (s + t) = T s * T t) ∧
      (∀ x, ContinuousOn (fun t => T t x) (Set.Ici 0)) ∧
      ∀ k, HasDerivWithinAt (fun h => T h (φ k)) (c k • φ k) (Set.Ici 0) 0 :=
  zwart_no_C0_semigroup φ Kb hG
    (fun h => hnu ((complexUnconditional_iff_signUnconditional φ).mpr h)) c hc

/-! ### Schauder bases: the Grünblum bound via Banach–Steinhaus -/

/-- A Schauder basis `φ` with biorthogonal coordinate functionals `coord`: `coord j (φ k) = δ_{jk}`
and the partial sums `∑_{k < n} coord k x • φ k` converge to `x` for every `x`. -/
structure IsSchauderBasis (φ : ℕ → X) (coord : ℕ → X →L[ℂ] ℂ) : Prop where
  biorth : ∀ j k, coord j (φ k) = if j = k then 1 else 0
  expand : ∀ x, Filter.Tendsto (fun n => ∑ k ∈ Finset.range n, coord k x • φ k) Filter.atTop
    (nhds x)

/-- The partial-sum projections `P_n x = ∑_{k < n} coord_k(x) φ_k`. -/
noncomputable def basisProj (φ : ℕ → X) (coord : ℕ → X →L[ℂ] ℂ) (n : ℕ) : X →L[ℂ] X :=
  ∑ k ∈ Finset.range n, (coord k).smulRight (φ k)

theorem basisProj_apply (φ : ℕ → X) (coord : ℕ → X →L[ℂ] ℂ) (n : ℕ) (x : X) :
    basisProj φ coord n x = ∑ k ∈ Finset.range n, coord k x • φ k := by
  simp [basisProj]

/-- Banach–Steinhaus: the partial-sum projections of a Schauder basis of a Banach space are
uniformly bounded. -/
theorem exists_bound_basisProj [CompleteSpace X] {φ : ℕ → X} {coord : ℕ → X →L[ℂ] ℂ}
    (hb : IsSchauderBasis φ coord) : ∃ C, ∀ n, ‖basisProj φ coord n‖ ≤ C := by
  apply banach_steinhaus
  intro x
  obtain ⟨C, hC⟩ :=
    isBounded_iff_forall_norm_le.1 (Metric.isBounded_range_of_tendsto _ (hb.expand x))
  exact ⟨C, fun n => by rw [basisProj_apply]; exact hC _ ⟨n, rfl⟩⟩

theorem coord_finsum {φ : ℕ → X} {coord : ℕ → X →L[ℂ] ℂ} (hb : IsSchauderBasis φ coord)
    (s : Finset ℕ) (α : ℕ → ℂ) (k : ℕ) :
    coord k (∑ j ∈ s, α j • φ j) = if k ∈ s then α k else 0 := by
  rw [map_sum]
  simp only [map_smul, hb.biorth, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]

/-- Every Schauder basis of a complex Banach space satisfies a Grünblum bound. -/
theorem grunblumBound_of_schauder [CompleteSpace X] {φ : ℕ → X} {coord : ℕ → X →L[ℂ] ℂ}
    (hb : IsSchauderBasis φ coord) : ∃ Kb, GrunblumBound φ Kb := by
  obtain ⟨C, hC⟩ := exists_bound_basisProj hb
  refine ⟨C, fun s α N => ?_⟩
  have hP : basisProj φ coord N (∑ j ∈ s, α j • φ j) = ∑ j ∈ s.filter (· < N), α j • φ j := by
    rw [basisProj_apply]
    simp only [coord_finsum hb, ite_smul, zero_smul]
    rw [← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext j; simp [and_comm]
  calc ‖∑ j ∈ s.filter (· < N), α j • φ j‖
        = ‖basisProj φ coord N (∑ j ∈ s, α j • φ j)‖ := by rw [hP]
    _ ≤ ‖basisProj φ coord N‖ * ‖∑ j ∈ s, α j • φ j‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ C * ‖∑ j ∈ s, α j • φ j‖ := by gcongr; exact hC N

/-- **Zwart's remark [Zw26, §2(4)] for Schauder bases**, with no Grünblum hypothesis. H. Zwart
(arXiv:2611.25759, Section 2, Item 4) writes: "I think that both $A^{-1}$ and $A_{cc}^{-1}$ do
not generate a $C_0$-semigroup on $X$." For a conditional Schauder basis `φ` (with biorthogonal
functionals `coord`) of a complex Banach space, no `C₀`-semigroup has a generator with the
eigenpairs `(φ_k, μ_k)`, and none has a generator with the eigenpairs `(φ_k, \bar μ_k)`. The
Grünblum bound is derived from Banach–Steinhaus (`grunblumBound_of_schauder`). -/
theorem zwart_no_C0_semigroup_schauder [CompleteSpace X] (φ : ℕ → X)
    (coord : ℕ → X →L[ℂ] ℂ) (hb : IsSchauderBasis φ coord)
    (hnu : ¬ SignUnconditional φ) (c : ℕ → ℂ)
    (hc : (∀ k, c k = μ k) ∨ (∀ k, c k = (starRingEnd ℂ) (μ k))) :
    ¬ ∃ T : ℝ → X →L[ℂ] X, T 0 = 1 ∧
      (∀ s t, 0 ≤ s → 0 ≤ t → T (s + t) = T s * T t) ∧
      (∀ x, ContinuousOn (fun t => T t x) (Set.Ici 0)) ∧
      ∀ k, HasDerivWithinAt (fun h => T h (φ k)) (c k • φ k) (Set.Ici 0) 0 := by
  obtain ⟨Kb, hG⟩ := grunblumBound_of_schauder hb
  exact zwart_no_C0_semigroup φ Kb hG hnu c hc

end NoSemigroup

end OperatorTheoryNotes.HorocycleConditionalBasis
