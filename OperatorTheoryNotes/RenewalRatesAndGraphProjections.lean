import Mathlib

/-!
# Renewal sequences

Discrete renewal sequences, as in Gomilko–Tomilov (*On Erdős–de Bruijn–Kingman's problem on
regularity of reciprocals for exponential series*, Rev. Mat. Iberoam. 37(3) (2021) 1045–1081; arXiv:1701.04357).
The question on `p ∈ (2, 3]` is due to Gomilko–Tomilov (introduction of arXiv v3). For a probability-type sequence `a` (`aₖ ≥ 0` for `k ≥ 1`,
`∑_{k ≥ 1} aₖ ≤ 1`) the renewal sequence is `b₀ = 1`, `bₙ = ∑_{k=1}^{n} aₖ b_{n-k}`.

* `renewal_nonneg`, `renewal_le_one`: `0 ≤ bₙ ≤ 1`;
* `renewal_powerSeries`: the generating-function identity `(1 - F) G = 1` in `ℝ⟦X⟧`,
  where `F = ∑_{k ≥ 1} aₖ Xᵏ` and `G = ∑ bₙ Xⁿ`.

* Stone's graph projection (used by Gesztesy–Gomilko–Sukochev–Tomilov, Israel J. Math. 188 (2012)
  195–219, arXiv:1002.2733):
  in a star ring with `K = (1 + T⋆T)⁻¹`, `L = (1 + TT⋆)⁻¹`, the block matrix
  `P = [[K, T⋆L], [TK, TT⋆L]]` is a self-adjoint idempotent (`graphProj_mul_self`,
  `graphProj_conjTranspose`) which fixes the graph column `(1, T)` (`graphProj_mul_graph`)
  and whose second row is `T` times its first row (`graphProj_row_two`), i.e. its range is the
  graph of `T`.

* Renewal differences: `(1 - X) G` has coefficients `d₀ = 1`, `d_{n+1} = b_{n+1} - b_n`
  (`coeff_one_sub_X_mul_renewalSeries`) and `(1 - F)(1 - X) G = 1 - X`
  (`one_sub_stepSeries_mul_diff`); the truncated Parseval identity
  `∫₀^{2π} |∑_{n<N} dₙ (re^{iθ})ⁿ|² dθ = 2π ∑_{n<N} |dₙ|² r^{2n}` (`integral_norm_sq_polynomial`,
  `renewalDiff_energy`).
* Boundary estimates for finitely supported `a` (`∑ aₖ = 1`): `Re (1 - F(e^{iθ})) =
  ∑ aₖ (1 - cos kθ)`, the lower bound `Re (1 - F) ≥ 2 n₀² a_{n₀} θ²/π²` for `|n₀θ| ≤ π`,
  the energy domination `|(1 - e^{iθ})/(1 - F)|² ≤ π²/(2 n₀² a_{n₀}) Re (1/(1 - F))`
  (`norm_sq_div_le_re_inv`) and the near-resonance bound
  `|1 - F(e^{iθ})| ≤ ∑ aₖ |kθ - 2π mₖ|` (`norm_one_sub_boundaryStep_le`).

* A finite-dimensional, non-densely defined family `T(t)` on `ℂ²` with one-dimensional domains
  `ℂ · (1, u(t))`, `u = 𝟙_{ℝ∖E}`: `t ↦ T(t) f(t)` is measurable for every measurable selection,
  while the graph projection entry `P(t)₀₁ = 𝟙_{ℝ∖E}(t)/3` is not a.e.-measurable when `E` is
  not Lebesgue measurable (`nussbaum_selection_counterexample`). A Vitali set (one point of
  `[0, 1]` from each coset of `ℚ` in `ℝ`) is not Lebesgue null-measurable
  (`not_nullMeasurableSet_vitaliSet`, `exists_not_nullMeasurableSet`), so the counterexample
  holds unconditionally (`nussbaum_selection_counterexample_exists`).

Not formalized: the limit `N → ∞`, `r → 1` in the Parseval identity (hence the full statement
`∑ (b_{k+1} - b_k)² < ∞`), the constructions of arXiv:1701.04357 showing
`(1 - z)/(1 - F) ∉ L^p(𝕋)` for `p > 3`, Nussbaum's equivalence for bounded families, and the
densely defined unbounded counterexamples of arXiv:1002.2733, Section 4 (Examples 4.1–4.2).
Settled later in this library (question of Gomilko–Tomilov, arXiv:1701.04357, `p ∈ (2, 3]`):
`(1 - z)/(1 - F(z)) ∈ L^p(𝕋)` for `p < 3` (`RenewalCriticalWindow.memLp_of_lt_three`), not in `L³`
in general (`RenewalCriticalExponentThree`), weak-`L³` (`RenewalWeakLThreeAndContinuousTime`).
-/

namespace OperatorTheoryNotes.RenewalRatesAndGraphProjections

open Finset

/-- The renewal sequence of `a`: `b 0 = 1`, `b (n+1) = ∑_{k=0}^{n} a (k+1) * b (n - k)`. -/
noncomputable def renewal (a : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => ∑ k : Fin (n + 1), a (k + 1) * renewal a (n - k)
decreasing_by omega

theorem renewal_zero (a : ℕ → ℝ) : renewal a 0 = 1 := by
  rw [renewal]

theorem renewal_succ (a : ℕ → ℝ) (n : ℕ) :
    renewal a (n + 1) = ∑ k ∈ range (n + 1), a (k + 1) * renewal a (n - k) := by
  rw [renewal, ← Fin.sum_univ_eq_sum_range (fun k => a (k + 1) * renewal a (n - k))]

/-- The renewal sequence of a nonnegative sequence is nonnegative. -/
theorem renewal_nonneg {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) (n : ℕ) : 0 ≤ renewal a n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => rw [renewal_zero]; norm_num
    | succ n =>
      rw [renewal_succ]
      exact sum_nonneg fun k hk => mul_nonneg (ha _) (ih _ (by omega))

/-- **Boundedness.** If `aₖ ≥ 0` and `∑_{k=1}^{n} aₖ ≤ 1` for all `n`, then `0 ≤ bₙ ≤ 1`. -/
theorem renewal_le_one {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k)
    (hsum : ∀ n, ∑ k ∈ range n, a (k + 1) ≤ 1) (n : ℕ) : renewal a n ≤ 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => rw [renewal_zero]
    | succ n =>
      rw [renewal_succ]
      calc ∑ k ∈ range (n + 1), a (k + 1) * renewal a (n - k)
          ≤ ∑ k ∈ range (n + 1), a (k + 1) * 1 := by
            apply sum_le_sum
            intro k hk
            exact mul_le_mul_of_nonneg_left (ih _ (by omega)) (ha _)
        _ ≤ 1 := by simpa using hsum (n + 1)

/-- `0 ≤ bₙ ≤ 1`. -/
theorem renewal_mem_Icc {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k)
    (hsum : ∀ n, ∑ k ∈ range n, a (k + 1) ≤ 1) (n : ℕ) : renewal a n ∈ Set.Icc 0 1 :=
  ⟨renewal_nonneg ha n, renewal_le_one ha hsum n⟩

/-- The generating series `F = ∑_{k ≥ 1} aₖ Xᵏ` (the coefficient `a 0` is ignored). -/
noncomputable def stepSeries (a : ℕ → ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun k => if k = 0 then 0 else a k

/-- The generating series `G = ∑ bₙ Xⁿ` of the renewal sequence. -/
noncomputable def renewalSeries (a : ℕ → ℝ) : PowerSeries ℝ :=
  PowerSeries.mk (renewal a)

/-- **Renewal equation for generating functions:** `(1 - F) G = 1`. -/
theorem renewal_powerSeries (a : ℕ → ℝ) :
    (1 - stepSeries a) * renewalSeries a = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_one]
  cases n with
  | zero =>
    simp [renewalSeries, stepSeries, PowerSeries.coeff_mul, renewal_zero]
  | succ n =>
    have hF : PowerSeries.coeff (n + 1) (stepSeries a * renewalSeries a) =
        ∑ k ∈ range (n + 1), a (k + 1) * renewal a (n - k) := by
      rw [PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ']
      simp only [stepSeries, renewalSeries, PowerSeries.coeff_mk, Nat.succ_ne_zero, ite_false,
        ite_true, zero_mul, add_zero]
      apply sum_congr rfl
      intro k hk
      congr 2
      omega
    rw [renewalSeries] at hF
    simp [renewalSeries, hF, renewal_succ]

/-! ### Differences of the renewal sequence and a truncated Parseval identity -/

/-- The coefficients of `(1 - z) G(z)`: `d₀ = 1`, `d_{n+1} = b_{n+1} - b_n`. -/
noncomputable def renewalDiff (a : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => renewal a (n + 1) - renewal a n

/-- The coefficients of `(1 - X) G` are the renewal differences. -/
theorem coeff_one_sub_X_mul_renewalSeries (a : ℕ → ℝ) (n : ℕ) :
    PowerSeries.coeff n ((1 - PowerSeries.X) * renewalSeries a) = renewalDiff a n := by
  rw [sub_mul, one_mul, map_sub]
  cases n with
  | zero => simp [renewalSeries, renewalDiff, renewal_zero]
  | succ n => simp [PowerSeries.coeff_succ_X_mul, renewalSeries, renewalDiff]

/-- `(1 - F) · (1 - X) G = 1 - X`: `(1 - X) G` is the power series of `(1 - z)/(1 - F(z))`. -/
theorem one_sub_stepSeries_mul_diff (a : ℕ → ℝ) :
    (1 - stepSeries a) * ((1 - PowerSeries.X) * renewalSeries a) = 1 - PowerSeries.X := by
  rw [mul_left_comm, renewal_powerSeries, mul_one]

section Parseval

open Complex ComplexConjugate

/-- `∫₀^{2π} e^{ikθ} dθ = 2π δ_{k0}` for `k ∈ ℤ`. -/
theorem integral_exp_int_mul_I (k : ℤ) :
    ∫ θ in (0 : ℝ)..2 * Real.pi, Complex.exp ((k : ℂ) * I * θ)
      = if k = 0 then (2 * Real.pi : ℂ) else 0 := by
  split_ifs with hk
  · subst hk; simp
  · have hc : (k : ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast hk) I_ne_zero
    rw [integral_exp_mul_complex hc]
    have h1 : Complex.exp ((k : ℂ) * I * (2 * (Real.pi : ℂ))) = 1 := by
      rw [← exp_int_mul_two_pi_mul_I k]; congr 1; ring
    push_cast
    simp [h1]

/-- Expansion of `|P(re^{iθ})|²` as a double trigonometric sum. -/
theorem norm_sq_poly_expand (d : ℕ → ℂ) (r θ : ℝ) (N : ℕ) :
    (((‖∑ n ∈ range N, d n * ((r : ℂ) * Complex.exp (θ * I)) ^ n‖ ^ 2 : ℝ)) : ℂ)
      = ∑ n ∈ range N, ∑ m ∈ range N,
          d n * conj (d m) * (r : ℂ) ^ n * (r : ℂ) ^ m * Complex.exp ((((n : ℤ) - m : ℤ) : ℂ) * I * θ) := by
  rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl; intro n _
  apply Finset.sum_congr rfl; intro m _
  have e1 : Complex.exp (θ * I) ^ n = Complex.exp (n * (θ * I)) := by
    rw [Complex.exp_nat_mul]
  have e2 : conj (Complex.exp (θ * I)) ^ m = Complex.exp (m * (-(θ * I))) := by
    rw [← Complex.exp_conj, Complex.exp_nat_mul]; simp
  rw [map_mul, map_pow, map_mul, Complex.conj_ofReal, mul_pow, mul_pow, e1, e2]
  have e3 : Complex.exp (n * (θ * I)) * Complex.exp (m * (-(θ * I)))
      = Complex.exp ((((n : ℤ) - m : ℤ) : ℂ) * I * θ) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [← e3]; ring

/-- **Truncated Parseval identity on the circle of radius `r`**: for a polynomial
`P(z) = ∑_{n<N} dₙ zⁿ`, `∫₀^{2π} |P(r e^{iθ})|² dθ = 2π ∑_{n<N} |dₙ|² r^{2n}`. -/
theorem integral_norm_sq_polynomial (d : ℕ → ℂ) (r : ℝ) (N : ℕ) :
    ∫ θ in (0 : ℝ)..2 * Real.pi,
        ‖∑ n ∈ range N, d n * ((r : ℂ) * Complex.exp (θ * I)) ^ n‖ ^ 2
      = 2 * Real.pi * ∑ n ∈ range N, ‖d n‖ ^ 2 * r ^ (2 * n) := by
  have hint : ∀ n m : ℕ, IntervalIntegrable
      (fun θ : ℝ => d n * conj (d m) * (r : ℂ) ^ n * (r : ℂ) ^ m *
        Complex.exp ((((n : ℤ) - m : ℤ) : ℂ) * I * θ))
      MeasureTheory.volume 0 (2 * Real.pi) := by
    intro n m
    apply Continuous.intervalIntegrable
    fun_prop
  have hI : ∀ n m : ℕ, ∫ θ in (0 : ℝ)..2 * Real.pi, d n * conj (d m) * (r : ℂ) ^ n * (r : ℂ) ^ m *
        Complex.exp ((((n : ℤ) - m : ℤ) : ℂ) * I * θ)
      = if n = m then d n * conj (d m) * (r : ℂ) ^ n * (r : ℂ) ^ m * (2 * Real.pi : ℂ) else 0 := by
    intro n m
    rw [intervalIntegral.integral_const_mul, integral_exp_int_mul_I]
    by_cases h : n = m
    · subst h; simp
    · have h' : ((n : ℤ) - m) ≠ 0 := by omega
      simp [h, h']
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  have hpt := norm_sq_poly_expand d r
  simp only [hpt]
  have hrowint : ∀ n ∈ range N, IntervalIntegrable (fun θ : ℝ => ∑ m ∈ range N,
      d n * conj (d m) * (r : ℂ) ^ n * (r : ℂ) ^ m * Complex.exp ((((n : ℤ) - m : ℤ) : ℂ) * I * θ))
      MeasureTheory.volume 0 (2 * Real.pi) := by
    intro n _
    apply Continuous.intervalIntegrable
    fun_prop
  rw [intervalIntegral.integral_finsetSum (f := fun n θ => ∑ m ∈ range N,
      d n * conj (d m) * (r : ℂ) ^ n * (r : ℂ) ^ m * Complex.exp ((((n : ℤ) - m : ℤ) : ℂ) * I * θ))
    hrowint]
  have hrow : ∀ n ∈ range N, ∫ θ in (0 : ℝ)..2 * Real.pi, ∑ m ∈ range N,
      d n * conj (d m) * (r : ℂ) ^ n * (r : ℂ) ^ m * Complex.exp ((((n : ℤ) - m : ℤ) : ℂ) * I * θ)
      = (2 * Real.pi : ℂ) * (((‖d n‖ ^ 2 * r ^ (2 * n) : ℝ)) : ℂ) := by
    intro n hn
    rw [intervalIntegral.integral_finsetSum (f := fun m θ =>
      d n * conj (d m) * (r : ℂ) ^ n * (r : ℂ) ^ m * Complex.exp ((((n : ℤ) - m : ℤ) : ℂ) * I * θ))
      fun m _ => hint n m]
    simp only [hI]
    rw [Finset.sum_ite_eq, if_pos hn]
    have hdd := Complex.mul_conj' (d n)
    push_cast
    rw [pow_mul, ← hdd]
    ring
  rw [Finset.sum_congr rfl hrow, ← Finset.mul_sum]
  push_cast
  ring

end Parseval

/-- **Finite-energy identity for renewal differences.** For every `N` and `r`,
`(2π)⁻¹ ∫₀^{2π} |∑_{n<N} dₙ (r e^{iθ})ⁿ|² dθ = ∑_{n<N} dₙ² r^{2n}`, where `d₀ = 1`,
`d_{n+1} = b_{n+1} - b_n` are the Taylor coefficients of `(1 - z)/(1 - F(z))`
(`coeff_one_sub_X_mul_renewalSeries`, `one_sub_stepSeries_mul_diff`). Letting `N → ∞` for
`r < 1` gives `∑ₙ dₙ² r^{2n} = (2π)⁻¹ ∫ |(1 - re^{iθ})/(1 - F(re^{iθ}))|² dθ`; that limit is not
formalized here. -/
theorem renewalDiff_energy (a : ℕ → ℝ) (r : ℝ) (N : ℕ) :
    (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi,
        ‖∑ n ∈ range N, (renewalDiff a n : ℂ) * ((r : ℂ) * Complex.exp (θ * Complex.I)) ^ n‖ ^ 2
      = ∑ n ∈ range N, renewalDiff a n ^ 2 * r ^ (2 * n) := by
  rw [integral_norm_sq_polynomial, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  apply Finset.sum_congr rfl
  intro n _
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-! ### Boundary estimates for finitely supported step distributions

For a finite set of frequencies `s` and weights `aₖ ≥ 0` with `∑ aₖ = 1`, let
`F(e^{iθ}) = ∑_{k ∈ s} aₖ e^{ikθ}`. The following exact inequalities are the two sides of the
mechanism in arXiv:1701.04357: the real part of `1 - F` controls `(1 - z)/(1 - F)` in `L²`
(the positive result `∑ (b_{k+1} - b_k)² < ∞`), while near-resonances `kθ ≈ 2πm` make `1 - F`
small (the Hawkes–Croft–Ibragimov constructions). The question whether `(1 - z)/(1 - F) ∈ L^p(𝕋)`
for every aperiodic `F` and `p ∈ (2, 3]` (arXiv:1701.04357, end of the introduction) is settled in
`RenewalCriticalWindow` (`p < 3`), `RenewalCriticalExponentThree` (not `L³`) and
`RenewalWeakLThreeAndContinuousTime` (weak `L³`).
-/

/-- The boundary value `F(e^{iθ}) = ∑_{k ∈ s} aₖ e^{ikθ}`. -/
noncomputable def boundaryStep (s : Finset ℕ) (a : ℕ → ℝ) (θ : ℝ) : ℂ :=
  ∑ k ∈ s, (a k : ℂ) * Complex.exp ((k : ℂ) * θ * Complex.I)

theorem one_sub_boundaryStep (s : Finset ℕ) (a : ℕ → ℝ) (hsum : ∑ k ∈ s, a k = 1) (θ : ℝ) :
    1 - boundaryStep s a θ
      = ∑ k ∈ s, (a k : ℂ) * (1 - Complex.exp ((k : ℂ) * θ * Complex.I)) := by
  have h1 : (1 : ℂ) = ∑ k ∈ s, (a k : ℂ) := by exact_mod_cast hsum.symm
  rw [boundaryStep]
  conv_lhs => rw [h1]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro k _; ring

/-- `Re (1 - F(e^{iθ})) = ∑ aₖ (1 - cos kθ)`. -/
theorem re_one_sub_boundaryStep (s : Finset ℕ) (a : ℕ → ℝ) (hsum : ∑ k ∈ s, a k = 1)
    (θ : ℝ) : (1 - boundaryStep s a θ).re = ∑ k ∈ s, a k * (1 - Real.cos (k * θ)) := by
  rw [one_sub_boundaryStep s a hsum, Complex.re_sum]
  apply Finset.sum_congr rfl; intro k _
  have : (k : ℂ) * θ * Complex.I = ((k * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [this, Complex.re_ofReal_mul, Complex.sub_re, Complex.one_re, Complex.exp_ofReal_mul_I_re]

/-- Lower bound: if `n₀ ∈ s` and `|n₀ θ| ≤ π`, then `Re (1 - F) ≥ 2 n₀² a_{n₀} θ²/π²`. -/
theorem re_one_sub_boundaryStep_ge (s : Finset ℕ) (a : ℕ → ℝ) (ha : ∀ k ∈ s, 0 ≤ a k)
    (hsum : ∑ k ∈ s, a k = 1) {n₀ : ℕ} (hn₀ : n₀ ∈ s) {θ : ℝ} (hθ : |n₀ * θ| ≤ Real.pi) :
    2 / Real.pi ^ 2 * (n₀ : ℝ) ^ 2 * a n₀ * θ ^ 2 ≤ (1 - boundaryStep s a θ).re := by
  rw [re_one_sub_boundaryStep s a hsum]
  have hterm : ∀ k ∈ s, 0 ≤ a k * (1 - Real.cos (k * θ)) := fun k hk =>
    mul_nonneg (ha k hk) (by linarith [Real.cos_le_one (k * θ)])
  refine le_trans ?_ (Finset.single_le_sum hterm hn₀)
  have hc := Real.cos_le_one_sub_mul_cos_sq hθ
  have := mul_le_mul_of_nonneg_left (by linarith : 2 / Real.pi ^ 2 * (n₀ * θ) ^ 2
    ≤ 1 - Real.cos (n₀ * θ)) (ha n₀ hn₀)
  nlinarith [this]

/-- `|1 - e^{iθ}|² ≤ θ²`. -/
theorem norm_one_sub_exp_sq_le (θ : ℝ) : ‖1 - Complex.exp (θ * Complex.I)‖ ^ 2 ≤ θ ^ 2 := by
  have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := θ)
  rw [norm_sub_rev, mul_comm] at h
  rw [Real.norm_eq_abs] at h
  calc ‖1 - Complex.exp (θ * Complex.I)‖ ^ 2 ≤ |θ| ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = θ ^ 2 := sq_abs θ

/-- **Energy domination.** If `n₀ ∈ s`, `a_{n₀} > 0`, `|n₀ θ| ≤ π` and `F(e^{iθ}) ≠ 1`, then
`|(1 - e^{iθ})/(1 - F(e^{iθ}))|² ≤ π²/(2 n₀² a_{n₀}) · Re (1/(1 - F(e^{iθ})))`.
Since `Re (1/(1 - F))` is integrable on `𝕋` (Fatou), this is the mechanism behind
`∑ (b_{k+1} - b_k)² < ∞` near `θ = 0`. -/
theorem norm_sq_div_le_re_inv (s : Finset ℕ) (a : ℕ → ℝ) (ha : ∀ k ∈ s, 0 ≤ a k)
    (hsum : ∑ k ∈ s, a k = 1) {n₀ : ℕ} (hn₀ : n₀ ∈ s) (hpos : 0 < a n₀) (hn₀0 : n₀ ≠ 0)
    {θ : ℝ} (hθ : |n₀ * θ| ≤ Real.pi) (hF : 1 - boundaryStep s a θ ≠ 0) :
    ‖(1 - Complex.exp (θ * Complex.I)) / (1 - boundaryStep s a θ)‖ ^ 2
      ≤ Real.pi ^ 2 / (2 * (n₀ : ℝ) ^ 2 * a n₀) * ((1 - boundaryStep s a θ)⁻¹).re := by
  set w := 1 - boundaryStep s a θ with hw
  have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hF
  have hre := re_one_sub_boundaryStep_ge s a ha hsum hn₀ hθ
  have hnum := norm_one_sub_exp_sq_le θ
  have hn : (0 : ℝ) < (n₀ : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn₀0
  have hK : 0 < 2 * (n₀ : ℝ) ^ 2 * a n₀ := by positivity
  rw [norm_div, div_pow, Complex.inv_re, Complex.normSq_eq_norm_sq]
  have hpi : 0 < Real.pi ^ 2 := by positivity
  -- θ² ≤ π²/(2 n₀² a) · Re w
  have hθ2 : θ ^ 2 ≤ Real.pi ^ 2 / (2 * (n₀ : ℝ) ^ 2 * a n₀) * w.re := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hK]
    have : 2 / Real.pi ^ 2 * (n₀ : ℝ) ^ 2 * a n₀ * θ ^ 2 * Real.pi ^ 2
        = θ ^ 2 * (2 * (n₀ : ℝ) ^ 2 * a n₀) := by field_simp
    nlinarith [this]
  rw [mul_div_assoc']
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith

/-- **Near-resonance bound.** For any integers `mₖ`,
`|1 - F(e^{iθ})| ≤ ∑_{k ∈ s} aₖ |kθ - 2π mₖ|`. If the mass of `a` sits on frequencies `k` with
`kθ_j` within `o(θ_j)` of `2πℤ` along `θ_j → 0`, then `|1 - F(e^{iθ_j})|/θ_j → 0`, as in Hawkes'
lacunary construction (`θ_j λ_j = 2π - θ_j^{2/3}`). -/
theorem norm_one_sub_boundaryStep_le (s : Finset ℕ) (a : ℕ → ℝ) (ha : ∀ k ∈ s, 0 ≤ a k)
    (hsum : ∑ k ∈ s, a k = 1) (m : ℕ → ℤ) (θ : ℝ) :
    ‖1 - boundaryStep s a θ‖ ≤ ∑ k ∈ s, a k * |k * θ - 2 * Real.pi * m k| := by
  rw [one_sub_boundaryStep s a hsum]
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun k hk => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ha k hk)]
  apply mul_le_mul_of_nonneg_left _ (ha k hk)
  have hexp : Complex.exp ((k : ℂ) * θ * Complex.I)
      = Complex.exp (Complex.I * ((k * θ - 2 * Real.pi * m k : ℝ) : ℂ)) := by
    have h2 : Complex.exp ((m k : ℂ) * (2 * Real.pi * Complex.I)) = 1 :=
      Complex.exp_int_mul_two_pi_mul_I (m k)
    rw [← mul_one (Complex.exp (Complex.I * _)), ← h2, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [hexp, norm_sub_rev]
  have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := k * θ - 2 * Real.pi * m k)
  rwa [Real.norm_eq_abs] at this

/-! ### Stone's graph projection -/

section GraphProjection

variable {A : Type*} [Ring A] [StarRing A]

/-- Stone's block matrix `[[K, T⋆L], [TK, TT⋆L]]` for `K = (1 + T⋆T)⁻¹`, `L = (1 + TT⋆)⁻¹`. -/
def graphProj (T K L : A) : Matrix (Fin 2) (Fin 2) A :=
  !![K, star T * L; T * K, T * star T * L]

variable {T K L : A}

/-- Push-through: `L T = T K` when `K`, `L` invert `1 + T⋆T`, `1 + TT⋆`. -/
theorem push_through (hK : (1 + star T * T) * K = 1) (hL : L * (1 + T * star T) = 1) :
    L * T = T * K := by
  calc L * T = L * T * ((1 + star T * T) * K) := by rw [hK, mul_one]
    _ = L * ((1 + T * star T) * T) * K := by noncomm_ring
    _ = T * K := by rw [← mul_assoc L, hL, one_mul]

/-- Push-through: `K T⋆ = T⋆ L`. -/
theorem push_through_star (hK : K * (1 + star T * T) = 1) (hL : (1 + T * star T) * L = 1) :
    K * star T = star T * L := by
  calc K * star T = K * star T * ((1 + T * star T) * L) := by rw [hL, mul_one]
    _ = K * ((1 + star T * T) * star T) * L := by noncomm_ring
    _ = star T * L := by rw [← mul_assoc K, hK, one_mul]

/-- The `(0,0)` entry of `P²`. -/
theorem graphProj_sq_00 (hK : (1 + star T * T) * K = 1) (hL : L * (1 + T * star T) = 1) :
    K * K + star T * L * (T * K) = K := by
  have e1 := push_through hK hL
  calc K * K + star T * L * (T * K) = K * K + star T * (L * T) * K := by noncomm_ring
    _ = K * K + star T * (T * K) * K := by rw [e1]
    _ = (1 + star T * T) * K * K := by noncomm_ring
    _ = K := by rw [hK, one_mul]

/-- The `(0,1)` entry of `P²`. -/
theorem graphProj_sq_01 (hK : (1 + star T * T) * K = 1) (hK' : K * (1 + star T * T) = 1)
    (hL : L * (1 + T * star T) = 1) (hL' : (1 + T * star T) * L = 1) :
    K * (star T * L) + star T * L * (T * star T * L) = star T * L := by
  have e1 := push_through hK hL
  have e2 := push_through_star hK' hL'
  calc K * (star T * L) + star T * L * (T * star T * L)
      = (K * star T) * L + star T * (L * T) * star T * L := by noncomm_ring
    _ = (star T * L) * L + star T * (T * K) * star T * L := by rw [e1, e2]
    _ = star T * L * L + star T * T * (K * star T) * L := by noncomm_ring
    _ = star T * L * L + star T * T * (star T * L) * L := by rw [e2]
    _ = star T * ((1 + T * star T) * L) * L := by noncomm_ring
    _ = star T * L := by rw [hL', mul_one]

/-- The graph projection is idempotent. -/
theorem graphProj_mul_self (hK : (1 + star T * T) * K = 1) (hK' : K * (1 + star T * T) = 1)
    (hL : L * (1 + T * star T) = 1) (hL' : (1 + T * star T) * L = 1) :
    graphProj T K L * graphProj T K L = graphProj T K L := by
  have h00 := graphProj_sq_00 hK hL
  have h01 := graphProj_sq_01 hK hK' hL hL'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [graphProj, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
      Matrix.cons_val_fin_one, Fin.zero_eta, Fin.mk_one, Fin.isValue]
  · exact h00
  · exact h01
  · calc T * K * K + T * star T * L * (T * K) = T * (K * K + star T * L * (T * K)) := by
          noncomm_ring
      _ = T * K := by rw [h00]
  · calc T * K * (star T * L) + T * star T * L * (T * star T * L)
        = T * (K * (star T * L) + star T * L * (T * star T * L)) := by noncomm_ring
      _ = T * star T * L := by rw [h01, mul_assoc]

/-- The graph projection is self-adjoint, provided `K` and `L` are self-adjoint
(as inverses of the self-adjoint elements `1 + T⋆T`, `1 + TT⋆`). -/
theorem graphProj_conjTranspose (hKs : star K = K) (hLs : star L = L)
    (hK : (1 + star T * T) * K = 1) (hK' : K * (1 + star T * T) = 1)
    (hL : L * (1 + T * star T) = 1) (hL' : (1 + T * star T) * L = 1) :
    (graphProj T K L).conjTranspose = graphProj T K L := by
  have e1 := push_through hK hL
  have e2 := push_through_star hK' hL'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [graphProj, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
      Fin.zero_eta, Fin.mk_one, Fin.isValue, star_mul, star_star, hKs, hLs]
  all_goals first
    | rfl
    | exact e1
    | exact e2
    | exact e1.symm
    | exact e2.symm
    | calc _ = (L * T) * star T := by noncomm_ring
        _ = T * (K * star T) := by rw [e1, mul_assoc]
        _ = T * star T * L := by rw [e2, mul_assoc]

/-- The graph projection fixes the graph column `(1, T)`. -/
theorem graphProj_mul_graph (hK : (1 + star T * T) * K = 1) (hL : L * (1 + T * star T) = 1) :
    graphProj T K L * !![(1 : A); T] = !![(1 : A); T] := by
  have e1 := push_through hK hL
  have h1 : K + star T * T * K = 1 := by
    calc K + star T * T * K = (1 + star T * T) * K := by noncomm_ring
      _ = 1 := hK
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [graphProj, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
      Matrix.cons_val_fin_one, Fin.zero_eta, Fin.mk_one, Fin.isValue, mul_one]
  · calc K + star T * L * T = K + star T * (L * T) := by noncomm_ring
      _ = 1 := by rw [e1, ← mul_assoc]; exact h1
  · calc T * K + T * star T * L * T = T * (K + star T * (L * T)) := by noncomm_ring
      _ = T := by rw [e1, ← mul_assoc, h1, mul_one]

/-- The second row of the graph projection is `T` times its first row, so its range lies in
the graph `{(x, T x)}`. -/
theorem graphProj_row_two (T K L : A) (j : Fin 2) :
    graphProj T K L 1 j = T * graphProj T K L 0 j := by
  fin_cases j <;> simp [graphProj, mul_assoc]

end GraphProjection

/-! ### A finite-dimensional measurable-selection counterexample (non-densely defined)

Fibre `ℂ²`, graph space `ℂ² × ℂ² ≅ ℂ⁴` (coordinates `(x₀, x₁, y₀, y₁)`). For a set `E ⊆ ℝ` let
`u(t) = 0` on `E`, `u(t) = 1` off `E`, `dom T(t) = ℂ · (1, u(t))` and `T(t) x = (x₀, 0)`.
Then `T(t)` is the restriction of one fixed bounded operator to a one-dimensional domain, so
`t ↦ T(t) f(t)` is measurable for every measurable selection `f` (weak measurability in the sense
of arXiv:1002.2733, Definition (ii)), while the graph projection
`P(t) = |w(t)|⁻² w(t) w(t)*`, `w(t) = (1, u(t), 1, 0)`, has the entry `P(t)₀₁ = 𝟙_{ℝ∖E}(t)/3`,
which is not (a.e.-)measurable when `E` is not Lebesgue measurable.

Caveat: the domains here are not dense, whereas arXiv:1002.2733 (Section 4, Examples 4.1–4.2)
works with densely defined closed unbounded operators; those examples are not formalized here.
A non-measurable `E` is supplied by the Vitali set constructed below.
-/

section NussbaumSelection

open MeasureTheory

/-- The parameter `u(t)`: `0` on `E`, `1` off `E`. -/
noncomputable def domParam (E : Set ℝ) (t : ℝ) : ℂ := by
  classical exact if t ∈ E then 0 else 1

/-- The domain `dom T(t) = ℂ · (1, u(t))`. -/
def nussbaumDom (E : Set ℝ) (t : ℝ) : Set (Fin 2 → ℂ) :=
  {x | x 1 = domParam E t * x 0}

/-- The action `T(t) x = (x₀, 0)` on `dom T(t)`. -/
def nussbaumOp (x : Fin 2 → ℂ) : Fin 2 → ℂ := ![x 0, 0]

/-- The graph direction `w(t) = (1, u(t), 1, 0)`. -/
noncomputable def graphVec (E : Set ℝ) (t : ℝ) : Fin 4 → ℂ := ![1, domParam E t, 1, 0]

/-- The orthogonal projection onto the graph: `|w|⁻² w w*` with `|w|² = 2` on `E`, `3` off `E`. -/
noncomputable def nussbaumGraphProj (E : Set ℝ) (t : ℝ) : Matrix (Fin 4) (Fin 4) ℂ := by
  classical exact
    (if t ∈ E then (1 / 2 : ℂ) else 1 / 3) • Matrix.vecMulVec (graphVec E t) (graphVec E t)

/-- Every graph vector `(x, T(t) x)`, `x ∈ dom T(t)`, is the multiple `x₀ • w(t)`. -/
theorem graph_eq_smul (E : Set ℝ) (t : ℝ) {x : Fin 2 → ℂ} (hx : x ∈ nussbaumDom E t) :
    ![x 0, x 1, nussbaumOp x 0, nussbaumOp x 1] = x 0 • graphVec E t := by
  simp only [nussbaumDom, Set.mem_ofPred_eq] at hx
  ext i; fin_cases i <;> simp [graphVec, nussbaumOp, hx, mul_comm]

/-- `P(t)` is idempotent. -/
theorem nussbaumGraphProj_mul_self (E : Set ℝ) (t : ℝ) :
    nussbaumGraphProj E t * nussbaumGraphProj E t = nussbaumGraphProj E t := by
  classical
  unfold nussbaumGraphProj graphVec domParam
  by_cases ht : t ∈ E <;> simp only [ht, ite_true, ite_false] <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

/-- `P(t)` is self-adjoint. -/
theorem nussbaumGraphProj_conjTranspose (E : Set ℝ) (t : ℝ) :
    (nussbaumGraphProj E t).conjTranspose = nussbaumGraphProj E t := by
  classical
  unfold nussbaumGraphProj graphVec domParam
  by_cases ht : t ∈ E <;> simp only [ht, ite_true, ite_false] <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
    simp

/-- `P(t)` fixes the graph direction `w(t)`. -/
theorem nussbaumGraphProj_mulVec_graphVec (E : Set ℝ) (t : ℝ) :
    (nussbaumGraphProj E t).mulVec (graphVec E t) = graphVec E t := by
  classical
  unfold nussbaumGraphProj graphVec domParam
  by_cases ht : t ∈ E <;> simp only [ht, ite_true, ite_false] <;>
    ext i <;> fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> norm_num

/-- The range of `P(t)` lies in the line `ℂ · w(t)`, i.e. in the graph of `T(t)`. -/
theorem nussbaumGraphProj_mulVec_mem (E : Set ℝ) (t : ℝ) (z : Fin 4 → ℂ) :
    ∃ c : ℂ, (nussbaumGraphProj E t).mulVec z = c • graphVec E t := by
  classical
  refine ⟨(if t ∈ E then (1 / 2 : ℂ) else 1 / 3) * dotProduct (graphVec E t) z, ?_⟩
  unfold nussbaumGraphProj
  rw [Matrix.smul_mulVec, Matrix.vecMulVec_mulVec]
  ext i
  by_cases ht : t ∈ E <;> simp [ht, mul_assoc]

/-- The `(0,1)` entry of `P(t)` is `𝟙_{ℝ∖E}(t)/3`. -/
theorem nussbaumGraphProj_apply_zero_one (E : Set ℝ) (t : ℝ) :
    nussbaumGraphProj E t 0 1 = Set.indicator Eᶜ (fun _ => (1 / 3 : ℂ)) t := by
  classical
  unfold nussbaumGraphProj graphVec domParam
  by_cases ht : t ∈ E <;> simp [ht]

/-- **Weak measurability.** For every measurable selection `f`, `t ↦ T(t) f(t)` is measurable. -/
theorem measurable_nussbaumOp_comp {f : ℝ → Fin 2 → ℂ} (hf : Measurable f) :
    Measurable fun t => nussbaumOp (f t) := by
  have h0 : Measurable fun t => f t 0 := (measurable_pi_apply 0).comp hf
  rw [measurable_pi_iff]
  intro i
  fin_cases i
  · simpa [nussbaumOp] using h0
  · simp [nussbaumOp]

/-- **Failure of `N`-measurability.** If the entry `t ↦ P(t)₀₁` is a.e.-measurable for Lebesgue
measure, then `E` is Lebesgue (null-)measurable. -/
theorem nullMeasurableSet_of_aemeasurable_entry {E : Set ℝ}
    (h : AEMeasurable (fun t => nussbaumGraphProj E t 0 1) volume) : NullMeasurableSet E volume := by
  have hpre := h.nullMeasurableSet_preimage (measurableSet_singleton (1 / 3 : ℂ))
  have heq : (fun t => nussbaumGraphProj E t 0 1) ⁻¹' {(1 / 3 : ℂ)} = Eᶜ := by
    ext t
    simp only [Set.mem_preimage, Set.mem_singleton_iff, nussbaumGraphProj_apply_zero_one]
    by_cases ht : t ∈ E <;> simp [ht]
  rw [heq] at hpre
  simpa using hpre.compl

/-- **Measurable selections versus graph projections** (finite-dimensional, non-densely
defined version of the phenomenon in arXiv:1002.2733, Section 4): for a non-Lebesgue-measurable
`E`, `t ↦ T(t) f(t)` is measurable for every measurable selection `f`, but the graph projection
entry `t ↦ P(t)₀₁` is not a.e.-measurable. -/
theorem nussbaum_selection_counterexample {E : Set ℝ} (hE : ¬ NullMeasurableSet E volume) :
    (∀ f : ℝ → Fin 2 → ℂ, Measurable f → Measurable fun t => nussbaumOp (f t)) ∧
      ¬ AEMeasurable (fun t => nussbaumGraphProj E t 0 1) volume :=
  ⟨fun _ hf => measurable_nussbaumOp_comp hf,
    fun h => hE (nullMeasurableSet_of_aemeasurable_entry h)⟩

/-! #### The Vitali set

Choose one representative in `[0, 1]` from each coset of `ℚ` in `ℝ`. The rational translates by
`q ∈ [-1, 1] ∩ ℚ` are pairwise disjoint, cover `[0, 1]` and lie in `[-1, 2]`; with translation
invariance and countable additivity this forces `1 ≤ ∑ μ(V) ≤ 3` over an infinite countable index
set, which is impossible. -/

/-- The additive subgroup `ℚ ⊆ ℝ`. -/
noncomputable def ratSubgroup : AddSubgroup ℝ := (Rat.castHom ℝ).toAddMonoidHom.range

theorem mem_ratSubgroup {x : ℝ} : x ∈ ratSubgroup ↔ ∃ q : ℚ, (q : ℝ) = x := by
  simp [ratSubgroup]

theorem exists_vitaliRep (c : ℝ ⧸ ratSubgroup) :
    ∃ x ∈ Set.Icc (0 : ℝ) 1, (x : ℝ ⧸ ratSubgroup) = c := by
  induction c using QuotientAddGroup.induction_on with
  | H y =>
    refine ⟨Int.fract y, ⟨Int.fract_nonneg y, (Int.fract_lt_one y).le⟩, ?_⟩
    rw [QuotientAddGroup.eq_iff_sub_mem, mem_ratSubgroup]
    exact ⟨((-⌊y⌋ : ℤ) : ℚ), by rw [Int.fract]; push_cast; ring⟩

/-- A representative in `[0, 1]` of each coset of `ℚ` in `ℝ`. -/
noncomputable def vitaliRep (c : ℝ ⧸ ratSubgroup) : ℝ := (exists_vitaliRep c).choose

theorem vitaliRep_mem (c : ℝ ⧸ ratSubgroup) : vitaliRep c ∈ Set.Icc (0 : ℝ) 1 :=
  (exists_vitaliRep c).choose_spec.1

theorem mk_vitaliRep (c : ℝ ⧸ ratSubgroup) : ((vitaliRep c : ℝ) : ℝ ⧸ ratSubgroup) = c :=
  (exists_vitaliRep c).choose_spec.2

/-- The Vitali set: one point of `[0, 1]` from each coset of `ℚ`. -/
noncomputable def vitaliSet : Set ℝ := Set.range vitaliRep

/-- The Vitali set is not Lebesgue (null-)measurable. -/
theorem not_nullMeasurableSet_vitaliSet : ¬ NullMeasurableSet vitaliSet volume := by
  intro hV
  let T : Set ℚ := Set.Icc (-1) 1
  let A : ℚ → Set ℝ := fun q => (fun x => x + -(q : ℝ)) ⁻¹' vitaliSet
  have hA : ∀ q, NullMeasurableSet (A q) volume := fun q =>
    hV.preimage (measurePreserving_add_right volume (-(q : ℝ))).quasiMeasurePreserving
  have hμA : ∀ q, volume (A q) = volume vitaliSet := fun q =>
    measure_preimage_add_right _ _ _
  have hdisj : Pairwise (fun q₁ q₂ : T => Disjoint (A q₁) (A q₂)) := by
    intro q₁ q₂ hne
    rw [Set.disjoint_left]
    rintro x ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩
    have hsub : vitaliRep c₁ - vitaliRep c₂ ∈ ratSubgroup :=
      mem_ratSubgroup.2 ⟨(q₂ : ℚ) - q₁, by rw [hc₁, hc₂]; push_cast; ring⟩
    have hc : c₁ = c₂ := by
      rw [← mk_vitaliRep c₁, ← mk_vitaliRep c₂]
      exact (QuotientAddGroup.eq_iff_sub_mem).2 hsub
    subst hc
    apply hne
    apply Subtype.ext
    have : ((q₁ : ℚ) : ℝ) = ((q₂ : ℚ) : ℝ) := by linarith
    exact_mod_cast this
  have hU : volume (⋃ q : T, A q) = ∑' _ : T, volume vitaliSet := by
    rw [measure_iUnion₀ (hdisj.mono fun _ _ h => h.aedisjoint) (fun q => hA q)]
    simp only [hμA]
  have hcover : Set.Icc (0 : ℝ) 1 ⊆ ⋃ q : T, A q := by
    intro x hx
    obtain ⟨q', hq'⟩ := mem_ratSubgroup.1
      ((QuotientAddGroup.eq_iff_sub_mem).1
        (mk_vitaliRep (x : ℝ ⧸ ratSubgroup)))
    have hr := vitaliRep_mem (x : ℝ ⧸ ratSubgroup)
    have h1 : (-1 : ℚ) ≤ -q' := by
      have : ((-1 : ℚ) : ℝ) ≤ ((-q' : ℚ) : ℝ) := by
        push_cast; linarith [hx.1, hx.2, hr.1, hr.2]
      exact_mod_cast this
    have h2 : -q' ≤ (1 : ℚ) := by
      have : ((-q' : ℚ) : ℝ) ≤ ((1 : ℚ) : ℝ) := by
        push_cast; linarith [hx.1, hx.2, hr.1, hr.2]
      exact_mod_cast this
    refine Set.mem_iUnion.2 ⟨⟨-q', h1, h2⟩, ?_⟩
    show x + -((-q' : ℚ) : ℝ) ∈ vitaliSet
    refine ⟨(x : ℝ ⧸ ratSubgroup), ?_⟩
    push_cast; linarith
  have hbound : (⋃ q : T, A q) ⊆ Set.Icc (-1 : ℝ) 2 := by
    intro x hx
    obtain ⟨⟨q, hq1, hq2⟩, ⟨c, hc⟩⟩ := Set.mem_iUnion.1 hx
    have hr := vitaliRep_mem c
    have hq1' : ((-1 : ℚ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
    have hq2' : (q : ℝ) ≤ ((1 : ℚ) : ℝ) := by exact_mod_cast hq2
    push_cast at hq1' hq2'
    have hc' : vitaliRep c = x + -(q : ℝ) := hc
    constructor <;> linarith [hr.1, hr.2]
  have hlow : 1 ≤ volume (⋃ q : T, A q) := by
    calc (1 : ENNReal) = volume (Set.Icc (0 : ℝ) 1) := by simp
      _ ≤ _ := measure_mono hcover
  have hup : volume (⋃ q : T, A q) ≤ 3 := by
    calc _ ≤ volume (Set.Icc (-1 : ℝ) 2) := measure_mono hbound
      _ = 3 := by rw [Real.volume_Icc]; norm_num
  by_cases h0 : volume vitaliSet = 0
  · rw [hU, h0, tsum_zero] at hlow
    simp at hlow
  · have : Infinite T := (Set.Icc_infinite (by norm_num : (-1 : ℚ) < 1)).to_subtype
    rw [hU, ENNReal.tsum_const_eq_top_of_ne_zero h0] at hup
    simp at hup

theorem exists_not_nullMeasurableSet : ∃ E : Set ℝ, ¬ NullMeasurableSet E volume :=
  ⟨vitaliSet, not_nullMeasurableSet_vitaliSet⟩

/-- **Unconditional counterexample.** There is `E ⊆ ℝ` such that `t ↦ T(t) f(t)` is measurable
for every measurable selection `f`, while the graph projection entry `t ↦ P(t)₀₁` is not
a.e.-measurable. -/
theorem nussbaum_selection_counterexample_exists :
    ∃ E : Set ℝ,
      (∀ f : ℝ → Fin 2 → ℂ, Measurable f → Measurable fun t => nussbaumOp (f t)) ∧
        ¬ AEMeasurable (fun t => nussbaumGraphProj E t 0 1) volume :=
  let ⟨_, hE⟩ := exists_not_nullMeasurableSet
  ⟨_, nussbaum_selection_counterexample hE⟩

end NussbaumSelection

end OperatorTheoryNotes.RenewalRatesAndGraphProjections
