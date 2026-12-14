import Mathlib
import OperatorTheoryNotes.RenewalRatesAndGraphProjections

/-!
# Arnold–Le Merdy norms of Cayley powers; `ℓ²` renewal increments

## Part 1: the `𝒜`-calculus and the Cayley transform question (arXiv:2202.03143, Section 5;
Batty–Gomilko–Tomilov, Oper. Theory Adv. Appl. (2023) 27–60)

Arnold and Le Merdy define a Banach algebra `𝒜(ℂ₊) ⊂ H^∞(ℂ₊)` (Poisson extensions of
projective convolution sums `∑ gₖ * hₖ`, `gₖ ∈ BUC(ℝ)`, `hₖ ∈ H¹(ℝ)`) and a bounded
homomorphism `𝒜(ℂ₊) → L(X)` for every negative generator `A` of a bounded `C₀`-semigroup on a
Hilbert space `X`. Hence `‖V(A)ⁿ‖ ≤ C_A ‖Vⁿ‖_𝒜` for the Cayley function `V(z) = (z-1)/(z+1)`.
Batty–Gomilko–Tomilov record that `1/C ≤ ‖Vⁿ‖_𝒜 = O(log n)` and that the asymptotics of
`‖Vⁿ‖_𝒜` are unknown; bounded norms would give a positive answer to the Cayley transform
question on Hilbert spaces.

Formalized here, abstractly for any bounded ring homomorphism `Φ : 𝒜 → B` of normed rings:
`‖Φ(V)ⁿ‖ ≤ C ‖Vⁿ‖` (`norm_pow_map_le`), bounded powers transfer (`bddAbove_norm_pow_map`), the
contrapositive (`not_bddAbove_norm_pow_of_map`) and the lower bound `C⁻¹ ≤ ‖Vⁿ‖` whenever
`‖Φ(V)ⁿ‖ ≥ 1` (`inv_le_norm_pow_of_map`); the Cayley function maps the closed right half-plane to
the closed disc and is unimodular on the imaginary axis (`norm_cayley_le_one`,
`norm_cayley_imaginary`); characters are idempotent under normalized circle convolution
(`character_conv_self`), the identity behind `‖eₙ‖ ≤ 1` in Peller's projective convolution norm.

The contrapositive `not_bddAbove_norm_pow_of_map` yields `sup ‖Vⁿ‖_𝒜 = ∞` only from a Hilbert-space
generator of a bounded semigroup whose cogenerator `V(A)` is not power-bounded. Such an operator
exists: Lorist, Meyries and Veraar (arXiv:2608.06272) answer the Cayley transform question on
Hilbert spaces negatively. Combined with the bounded `𝒜`-calculus (arXiv:2202.03143), this gives
`sup ‖Vⁿ‖_𝒜 = ∞` at the level of the papers; the operator of arXiv:2608.06272 and the
`𝒜`-calculus are not formalized here.

## Part 2: `∑ (b_{n+1} - bₙ)² < ∞` for aperiodic renewal sequences (arXiv:1701.04357;
Gomilko–Tomilov, Rev. Mat. Iberoam. 37(3) (2021) 1045–1081)

For `aₖ ≥ 0`, `∑_{k ≥ 1} aₖ = 1` and `F` aperiodic (`IsAperiodic`: `F(z) = 1`, `|z| ≤ 1` only at
`z = 1`), the renewal sequence satisfies `∑ₙ (b_{n+1} - bₙ)² < ∞`
(`summable_sq_renewal_sub_of_isAperiodic`). The proof stays inside the disc:

* `(1 - F(z)) G(z) = 1` for `|z| < 1` (`oneSubStep_mul_renewalGen`);
* aperiodicity gives an integer relation `∑ cₖ (k + 1) = 1` among the charged frequencies
  (`one_mem_span_of_isAperiodic`, `exists_bezout_of_one_mem_span`), whence
  `|1 - z|² ≤ C · Re (1 - F(z))` on the whole disc (`norm_one_sub_sq_le_re`) and
  `|(1 - z) G(z)|² ≤ C · Re G(z)` (`norm_sq_mul_renewalGen_le`);
* the mean value `∫₀^{2π} Re G(re^{iθ}) dθ = 2π` (`integral_re_renewalGen_radial`), the finite
  energy identity `renewalDiff_energy` and dominated convergence give
  `∑_{n<N} dₙ² r^{2n} ≤ C` for `r < 1` (`sum_sq_renewalDiff_mul_le`); letting `r ↑ 1` in the
  finite sum gives `∑_{n<N} dₙ² ≤ C` (`sum_sq_renewalDiff_le`), with
  `1 + ∑ (b_{n+1} - bₙ)² ≤ C` (`one_add_tsum_sq_renewal_sub_le`).

Aperiodicity cannot be dropped: for `a₂ = 1`, `bₙ = 𝟙[n even]`
(`not_summable_sq_renewal_sub_periodTwoStep`). OPEN (arXiv:1701.04357): whether
`(1 - z)/(1 - F(z)) ∈ L^p(𝕋)` for every aperiodic `F` and `p ∈ (2, 3]`.
-/

namespace OperatorTheoryNotes.ArnoldLeMerdyAndRenewalClosure

open Finset Filter Topology
open OperatorTheoryNotes.RenewalRatesAndGraphProjections

/-! ### Bounded homomorphisms and powers -/

section Domination

variable {𝒜 B : Type*} [NormedRing 𝒜] [NormedRing B]

/-- `‖Φ(V)ⁿ‖ ≤ C ‖Vⁿ‖` for a bounded ring homomorphism `Φ`. -/
theorem norm_pow_map_le (Φ : 𝒜 →+* B) {C : ℝ} (hΦ : ∀ x, ‖Φ x‖ ≤ C * ‖x‖) (V : 𝒜) (n : ℕ) :
    ‖Φ V ^ n‖ ≤ C * ‖V ^ n‖ := by
  rw [← map_pow]; exact hΦ _

/-- Bounded powers in the domain algebra give bounded powers of the image. -/
theorem bddAbove_norm_pow_map (Φ : 𝒜 →+* B) {C : ℝ} (hC : 0 ≤ C)
    (hΦ : ∀ x, ‖Φ x‖ ≤ C * ‖x‖) {V : 𝒜} (h : BddAbove (Set.range fun n : ℕ => ‖V ^ n‖)) :
    BddAbove (Set.range fun n : ℕ => ‖Φ V ^ n‖) := by
  obtain ⟨M, hM⟩ := h
  refine ⟨C * M, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact (norm_pow_map_le Φ hΦ V n).trans (mul_le_mul_of_nonneg_left (hM ⟨n, rfl⟩) hC)

/-- Contrapositive: an image with unbounded powers forces `sup ‖Vⁿ‖ = ∞`. -/
theorem not_bddAbove_norm_pow_of_map (Φ : 𝒜 →+* B) {C : ℝ} (hC : 0 ≤ C)
    (hΦ : ∀ x, ‖Φ x‖ ≤ C * ‖x‖) {V : 𝒜}
    (h : ¬ BddAbove (Set.range fun n : ℕ => ‖Φ V ^ n‖)) :
    ¬ BddAbove (Set.range fun n : ℕ => ‖V ^ n‖) :=
  fun hb => h (bddAbove_norm_pow_map Φ hC hΦ hb)

/-- Lower bound `C⁻¹ ≤ ‖Vⁿ‖` when `‖Φ(V)ⁿ‖ ≥ 1`. -/
theorem inv_le_norm_pow_of_map (Φ : 𝒜 →+* B) {C : ℝ} (hC : 0 < C)
    (hΦ : ∀ x, ‖Φ x‖ ≤ C * ‖x‖) (V : 𝒜) {n : ℕ} (hn : 1 ≤ ‖Φ V ^ n‖) :
    C⁻¹ ≤ ‖V ^ n‖ := by
  have := hn.trans (norm_pow_map_le Φ hΦ V n)
  rw [inv_le_iff_one_le_mul₀ hC]; linarith

end Domination

/-- The Cayley function `V(z) = (z - 1)/(z + 1)` maps the closed right half-plane into the
closed unit disc. -/
theorem norm_cayley_le_one {z : ℂ} (hz : 0 ≤ z.re) : ‖(z - 1) / (z + 1)‖ ≤ 1 := by
  have h1 : ‖z - 1‖ ≤ ‖z + 1‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
    simp; nlinarith
  rcases eq_or_ne (z + 1) 0 with h | h
  · simp [h]
  · rw [norm_div, div_le_one (norm_pos_iff.mpr h)]; exact h1

/-- On the imaginary axis `|V(iy)| = 1`, so `sup_{Re z > 0} |V(z)^n| = 1` for all `n`. -/
theorem norm_cayley_imaginary (y : ℝ) : ‖((y : ℂ) * Complex.I - 1) / ((y : ℂ) * Complex.I + 1)‖ = 1 := by
  have h : (y : ℂ) * Complex.I + 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  rw [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.mpr h)]
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
  simp

/-- Characters are idempotent for the normalized convolution on the circle:
`(2π)⁻¹ ∫₀^{2π} e^{in(θ - t)} e^{int} dt = e^{inθ}`. -/
theorem character_conv_self (n : ℤ) (θ : ℝ) :
    (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..2 * Real.pi,
        Complex.exp ((n : ℂ) * ((θ - t : ℝ) : ℂ) * Complex.I) *
          Complex.exp ((n : ℂ) * (t : ℂ) * Complex.I)
      = Complex.exp ((n : ℂ) * θ * Complex.I) := by
  have h : ∀ t : ℝ, Complex.exp ((n : ℂ) * ((θ - t : ℝ) : ℂ) * Complex.I) *
      Complex.exp ((n : ℂ) * (t : ℂ) * Complex.I) = Complex.exp ((n : ℂ) * θ * Complex.I) := by
    intro t; rw [← Complex.exp_add]; congr 1; push_cast; ring
  simp_rw [h, intervalIntegral.integral_const]
  rw [Complex.real_smul]
  push_cast
  rw [sub_zero]
  field_simp

/-! ### Renewal sequences: `ℓ²` increments -/

section Renewal

/-- Taylor coefficients of `1 - F`: `1` at `0` and `-aₙ` for `n ≥ 1`. -/
noncomputable def oneSubCoeff (a : ℕ → ℝ) (n : ℕ) : ℝ := if n = 0 then 1 else -a n

theorem coeff_one_sub_stepSeries (a : ℕ → ℝ) (n : ℕ) :
    PowerSeries.coeff n (1 - stepSeries a) = oneSubCoeff a n := by
  rcases n with _ | n <;> simp [stepSeries, oneSubCoeff, PowerSeries.coeff_one]

theorem sum_antidiagonal_oneSubCoeff_mul_renewal (a : ℕ → ℝ) (n : ℕ) :
    ∑ kl ∈ antidiagonal n, oneSubCoeff a kl.1 * renewal a kl.2 = if n = 0 then 1 else 0 := by
  have h := congrArg (PowerSeries.coeff n) (renewal_powerSeries a)
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_one] at h
  simpa [coeff_one_sub_stepSeries, renewalSeries] using h

variable {a : ℕ → ℝ}

theorem sum_range_step_le_one (ha : ∀ k, 0 ≤ a k) (hsum : HasSum (fun k => a (k + 1)) 1)
    (n : ℕ) : ∑ k ∈ range n, a (k + 1) ≤ 1 :=
  sum_le_hasSum (range n) (fun _ _ => ha _) hsum

theorem abs_oneSubCoeff_le (ha : ∀ k, 0 ≤ a k) (hsum : HasSum (fun k => a (k + 1)) 1)
    (n : ℕ) : |oneSubCoeff a n| ≤ 1 := by
  rcases n with _ | n
  · simp [oneSubCoeff]
  · simp only [oneSubCoeff, Nat.succ_ne_zero, ite_false, abs_neg, abs_of_nonneg (ha _)]
    exact le_hasSum hsum n (fun i _ => ha _)

theorem abs_renewal_le (ha : ∀ k, 0 ≤ a k) (hsum : HasSum (fun k => a (k + 1)) 1)
    (n : ℕ) : |renewal a n| ≤ 1 := by
  rw [abs_of_nonneg (renewal_nonneg ha n)]
  exact renewal_le_one ha (sum_range_step_le_one ha hsum) n

theorem abs_renewalDiff_le (ha : ∀ k, 0 ≤ a k) (hsum : HasSum (fun k => a (k + 1)) 1)
    (n : ℕ) : |renewalDiff a n| ≤ 1 := by
  rcases n with _ | n
  · simp [renewalDiff]
  · have h1 := renewal_mem_Icc ha (sum_range_step_le_one ha hsum) (n + 1)
    have h2 := renewal_mem_Icc ha (sum_range_step_le_one ha hsum) n
    simp only [renewalDiff, abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem summable_norm_coeff_mul_pow {c : ℕ → ℝ} (hc : ∀ n, |c n| ≤ 1) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable fun n => ‖(c n : ℂ) * z ^ n‖ := by
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
    (summable_geometric_of_lt_one (norm_nonneg _) hz)
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (by positivity) (hc n)

theorem norm_sum_coeff_mul_pow_le {c : ℕ → ℝ} (hc : ∀ n, |c n| ≤ 1) {z : ℂ} (hz : ‖z‖ < 1)
    (N : ℕ) : ‖∑ n ∈ range N, (c n : ℂ) * z ^ n‖ ≤ (1 - ‖z‖)⁻¹ := by
  refine (norm_sum_le _ _).trans ?_
  rw [← tsum_geometric_of_lt_one (norm_nonneg _) hz]
  refine le_trans (sum_le_sum fun n _ => ?_)
    ((summable_geometric_of_lt_one (norm_nonneg _) hz).sum_le_tsum (range N)
      (fun _ _ => by positivity))
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (by positivity) (hc n)

/-- `1 - F(z) = ∑ cₙ zⁿ` on the unit disc. -/
noncomputable def oneSubStep (a : ℕ → ℝ) (z : ℂ) : ℂ := ∑' n, (oneSubCoeff a n : ℂ) * z ^ n

/-- The renewal generating function `G(z) = ∑ bₙ zⁿ` on the unit disc. -/
noncomputable def renewalGen (a : ℕ → ℝ) (z : ℂ) : ℂ := ∑' n, (renewal a n : ℂ) * z ^ n

/-- `(1 - F(z)) G(z) = 1` for `|z| < 1`. -/
theorem oneSubStep_mul_renewalGen (ha : ∀ k, 0 ≤ a k) (hsum : HasSum (fun k => a (k + 1)) 1)
    {z : ℂ} (hz : ‖z‖ < 1) : oneSubStep a z * renewalGen a z = 1 := by
  rw [oneSubStep, renewalGen, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
    (summable_norm_coeff_mul_pow (abs_oneSubCoeff_le ha hsum) hz)
    (summable_norm_coeff_mul_pow (abs_renewal_le ha hsum) hz)]
  have hterm : ∀ n, ∑ kl ∈ antidiagonal n,
      (oneSubCoeff a kl.1 : ℂ) * z ^ kl.1 * ((renewal a kl.2 : ℂ) * z ^ kl.2)
        = if n = 0 then 1 else 0 := by
    intro n
    calc _ = ∑ kl ∈ antidiagonal n, ((oneSubCoeff a kl.1 * renewal a kl.2 : ℝ) : ℂ) * z ^ n := by
          apply sum_congr rfl; intro kl hkl; rw [Finset.HasAntidiagonal.mem_antidiagonal] at hkl
          rw [← hkl, pow_add]; push_cast; ring
      _ = ((∑ kl ∈ antidiagonal n, oneSubCoeff a kl.1 * renewal a kl.2 : ℝ) : ℂ) * z ^ n := by
          rw [Complex.ofReal_sum, sum_mul]
      _ = _ := by
          rw [sum_antidiagonal_oneSubCoeff_mul_renewal]
          split_ifs with h <;> simp [h]
  simp_rw [hterm]
  exact tsum_ite_eq 0 1

theorem re_pow_le_one {z : ℂ} (hz : ‖z‖ ≤ 1) (m : ℕ) : (z ^ m).re ≤ 1 :=
  (Complex.re_le_norm _).trans (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hz)

/-- `Re (1 - F(z)) = ∑_{k ≥ 1} aₖ (1 - Re zᵏ)`. -/
theorem re_oneSubStep (ha : ∀ k, 0 ≤ a k) (hsum : HasSum (fun k => a (k + 1)) 1)
    {z : ℂ} (hz : ‖z‖ < 1) :
    (oneSubStep a z).re = ∑' k, a (k + 1) * (1 - (z ^ (k + 1)).re) := by
  have hs : Summable fun n => (oneSubCoeff a n : ℂ) * z ^ n :=
    (summable_norm_coeff_mul_pow (abs_oneSubCoeff_le ha hsum) hz).of_norm
  have hs1 : Summable fun n => (oneSubCoeff a (n + 1) : ℂ) * z ^ (n + 1) :=
    (summable_nat_add_iff 1).mpr hs
  have h1 : Summable fun k => a (k + 1) * (z ^ (k + 1)).re := by
    refine Summable.of_norm_bounded hsum.summable (fun k => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ha _)]
    refine mul_le_of_le_one_right (ha _) ((Complex.abs_re_le_norm _).trans ?_)
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hz.le
  rw [oneSubStep, hs.tsum_eq_zero_add, Complex.add_re, Complex.re_tsum hs1]
  have e : ∀ k, ((oneSubCoeff a (k + 1) : ℂ) * z ^ (k + 1)).re = -(a (k + 1) * (z ^ (k + 1)).re) := by
    intro k; simp [oneSubCoeff]
  simp_rw [e]
  rw [tsum_neg]
  have : ∑' k, a (k + 1) * (1 - (z ^ (k + 1)).re)
      = ∑' k, a (k + 1) - ∑' k, a (k + 1) * (z ^ (k + 1)).re := by
    rw [← hsum.summable.tsum_sub h1]; congr 1; ext k; ring
  rw [this, hsum.tsum_eq]
  simp [oneSubCoeff]
  ring

theorem sum_le_re_oneSubStep (ha : ∀ k, 0 ≤ a k) (hsum : HasSum (fun k => a (k + 1)) 1)
    {z : ℂ} (hz : ‖z‖ < 1) (s : Finset ℕ) :
    ∑ k ∈ s, a (k + 1) * (1 - (z ^ (k + 1)).re) ≤ (oneSubStep a z).re := by
  have hnn : ∀ k, 0 ≤ a (k + 1) * (1 - (z ^ (k + 1)).re) := fun k =>
    mul_nonneg (ha _) (by linarith [re_pow_le_one hz.le (k + 1)])
  have h1 : Summable fun k => a (k + 1) * (1 - (z ^ (k + 1)).re) := by
    refine Summable.of_nonneg_of_le hnn (fun k => ?_) (hsum.summable.mul_left 2)
    have h := Complex.abs_re_le_norm (z ^ (k + 1))
    rw [norm_pow] at h
    have h' := pow_le_one₀ (n := k + 1) (norm_nonneg z) hz.le
    have := abs_le.mp (h.trans h')
    nlinarith [ha (k + 1)]
  rw [re_oneSubStep ha hsum hz]
  exact h1.sum_le_tsum s (fun k _ => hnn k)

/-! #### An integer relation among the frequencies controls `|1 - z|` -/

theorem norm_one_sub_mul_le {u v : ℂ} (hu : ‖u‖ ≤ 1) : ‖1 - u * v‖ ≤ ‖1 - u‖ + ‖1 - v‖ := by
  have e : 1 - u * v = (1 - u) + u * (1 - v) := by ring
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) hu

theorem norm_one_sub_pow_le {u : ℂ} (hu : ‖u‖ ≤ 1) (m : ℕ) : ‖1 - u ^ m‖ ≤ m * ‖1 - u‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ]
    have hum : ‖u ^ m‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hu
    calc ‖1 - u ^ m * u‖ ≤ ‖1 - u ^ m‖ + ‖1 - u‖ := norm_one_sub_mul_le hum
      _ ≤ m * ‖1 - u‖ + ‖1 - u‖ := by linarith
      _ = ((m + 1 : ℕ) : ℝ) * ‖1 - u‖ := by push_cast; ring

theorem norm_one_sub_prod_pow_le (s : Finset ℕ) (w : ℕ → ℂ) (e : ℕ → ℕ)
    (hw : ∀ k ∈ s, ‖w k‖ ≤ 1) :
    ‖1 - ∏ k ∈ s, w k ^ e k‖ ≤ ∑ k ∈ s, (e k : ℝ) * ‖1 - w k‖ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    rw [prod_insert hk, sum_insert hk]
    have h1 : ‖w k ^ e k‖ ≤ 1 := by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hw k (mem_insert_self _ _))
    exact (norm_one_sub_mul_le h1).trans (add_le_add
      (norm_one_sub_pow_le (hw k (mem_insert_self k s)) _)
      (ih fun j hj => hw j (mem_insert_of_mem hj)))

/-- If `∑_{k ∈ s} cₖ (k + 1) = 1` with integers `cₖ`, then for `|z| ≤ 1`,
`|1 - z| ≤ ∑_{k ∈ s} |cₖ| |1 - z^{k+1}|`. -/
theorem norm_one_sub_le_of_bezout {z : ℂ} (hz : ‖z‖ ≤ 1) (s : Finset ℕ) (c : ℕ → ℤ)
    (hc : ∑ k ∈ s, c k * ((k : ℤ) + 1) = 1) :
    ‖1 - z‖ ≤ ∑ k ∈ s, ((c k).natAbs : ℝ) * ‖1 - z ^ (k + 1)‖ := by
  set P := ∑ k ∈ s, (k + 1) * (c k).toNat with hP
  set N := ∑ k ∈ s, (k + 1) * (-(c k)).toNat with hN
  have hPN : P = N + 1 := by
    have : (P : ℤ) = N + 1 := by
      have hd : (P : ℤ) - N = ∑ k ∈ s, c k * ((k : ℤ) + 1) := by
        simp only [hP, hN]; push_cast
        rw [← sum_sub_distrib]
        apply sum_congr rfl; intro k _
        have := Int.toNat_sub_toNat_neg (c k)
        linear_combination ((k : ℤ) + 1) * this
      linear_combination hd + hc
    exact_mod_cast this
  have hp : ∏ k ∈ s, (z ^ (k + 1)) ^ (c k).toNat = z ^ P := by
    simp_rw [← pow_mul]; exact prod_pow_eq_pow_sum s _ z
  have hq : ∏ k ∈ s, (z ^ (k + 1)) ^ (-(c k)).toNat = z ^ N := by
    simp_rw [← pow_mul]; exact prod_pow_eq_pow_sum s _ z
  have key : ‖1 - z‖ ≤ ‖1 - z ^ P‖ + ‖1 - z ^ N‖ := by
    have e : 1 - z = (1 - z ^ P) + z * (z ^ N - 1) := by rw [hPN, pow_succ]; ring
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_mul, norm_sub_rev (z ^ N) 1]
    exact mul_le_of_le_one_left (norm_nonneg _) hz
  have hw : ∀ k ∈ s, ‖z ^ (k + 1)‖ ≤ 1 := fun k _ => by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hz
  have h1 := norm_one_sub_prod_pow_le s (fun k => z ^ (k + 1)) (fun k => (c k).toNat) hw
  have h2 := norm_one_sub_prod_pow_le s (fun k => z ^ (k + 1)) (fun k => (-(c k)).toNat) hw
  rw [hp] at h1; rw [hq] at h2
  calc ‖1 - z‖ ≤ _ := key
    _ ≤ _ := add_le_add h1 h2
    _ = _ := by
      rw [← sum_add_distrib]; apply sum_congr rfl; intro k _
      rw [← add_mul]; congr 1; exact_mod_cast Int.toNat_add_toNat_neg_eq_natAbs (c k)

theorem norm_one_sub_sq_le_two_mul {u : ℂ} (hu : ‖u‖ ≤ 1) : ‖1 - u‖ ^ 2 ≤ 2 * (1 - u.re) := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have h : Complex.normSq u ≤ 1 := by
    rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg u]
  rw [Complex.normSq_apply] at h
  simp; nlinarith

/-- The constant `2 (∑ |cₖ|)² · #s · ∑_{k ∈ s} 1/a_{k+1}`. -/
noncomputable def aperConst (a : ℕ → ℝ) (s : Finset ℕ) (c : ℕ → ℤ) : ℝ :=
  2 * (∑ k ∈ s, ((c k).natAbs : ℝ)) ^ 2 * s.card * ∑ k ∈ s, (a (k + 1))⁻¹

/-- **Quadratic lower bound for `Re (1 - F)`.** Under an integer relation
`∑_{k ∈ s} cₖ (k + 1) = 1` among frequencies with `a_{k+1} > 0`,
`|1 - z|² ≤ C · Re (1 - F(z))` on the whole open unit disc. -/
theorem norm_one_sub_sq_le_re (ha : ∀ k, 0 ≤ a k) (hsum : HasSum (fun k => a (k + 1)) 1)
    (s : Finset ℕ) (hs : ∀ k ∈ s, 0 < a (k + 1)) (c : ℕ → ℤ)
    (hc : ∑ k ∈ s, c k * ((k : ℤ) + 1) = 1) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖1 - z‖ ^ 2 ≤ aperConst a s c * (oneSubStep a z).re := by
  set M : ℝ := ∑ k ∈ s, ((c k).natAbs : ℝ)
  set K : ℝ := ∑ k ∈ s, (a (k + 1))⁻¹
  set x : ℕ → ℝ := fun k => ‖1 - z ^ (k + 1)‖
  have hM : 0 ≤ M := sum_nonneg fun _ _ => by positivity
  have hK : ∀ k ∈ s, (a (k + 1))⁻¹ ≤ K := fun k hk =>
    single_le_sum (f := fun k => (a (k + 1))⁻¹) (fun j hj => (inv_pos.mpr (hs j hj)).le) hk
  have hupow : ∀ k, ‖z ^ (k + 1)‖ ≤ 1 := fun k => by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hz.le
  have h1 : ‖1 - z‖ ≤ M * ∑ k ∈ s, x k := by
    refine (norm_one_sub_le_of_bezout hz.le s c hc).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun k hk => mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    exact single_le_sum (f := fun k => ((c k).natAbs : ℝ)) (fun j _ => by positivity) hk
  have h2 : ‖1 - z‖ ^ 2 ≤ M ^ 2 * (s.card * ∑ k ∈ s, x k ^ 2) := by
    calc ‖1 - z‖ ^ 2 ≤ (M * ∑ k ∈ s, x k) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = M ^ 2 * (∑ k ∈ s, x k) ^ 2 := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (sq_sum_le_card_mul_sum_sq) (by positivity)
  have h3 : ∑ k ∈ s, x k ^ 2 ≤ 2 * K * (oneSubStep a z).re := by
    calc ∑ k ∈ s, x k ^ 2 ≤ ∑ k ∈ s, 2 * K * (a (k + 1) * (1 - (z ^ (k + 1)).re)) := by
          refine sum_le_sum fun k hk => ?_
          have hx := norm_one_sub_sq_le_two_mul (hupow k)
          have hre : 0 ≤ 1 - (z ^ (k + 1)).re := by linarith [re_pow_le_one hz.le (k + 1)]
          have hak := hs k hk
          have : 1 - (z ^ (k + 1)).re ≤ K * (a (k + 1) * (1 - (z ^ (k + 1)).re)) := by
            calc 1 - (z ^ (k + 1)).re
                = (a (k + 1))⁻¹ * (a (k + 1) * (1 - (z ^ (k + 1)).re)) := by
                  field_simp
              _ ≤ K * (a (k + 1) * (1 - (z ^ (k + 1)).re)) :=
                  mul_le_mul_of_nonneg_right (hK k hk) (by positivity)
          simp only [x]; nlinarith
      _ = 2 * K * ∑ k ∈ s, a (k + 1) * (1 - (z ^ (k + 1)).re) := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * K * (oneSubStep a z).re := by
          have hK0 : 0 ≤ K := sum_nonneg fun j hj => (inv_pos.mpr (hs j hj)).le
          exact mul_le_mul_of_nonneg_left (sum_le_re_oneSubStep ha hsum hz s) (by positivity)
  calc ‖1 - z‖ ^ 2 ≤ M ^ 2 * (s.card * (2 * K * (oneSubStep a z).re)) :=
        h2.trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left h3 (by positivity)) (by positivity))
    _ = aperConst a s c * (oneSubStep a z).re := by simp only [aperConst, M, K]; ring

/-- **Pointwise energy domination:** `|(1 - z) G(z)|² ≤ C · Re G(z)` on the open unit disc. -/
theorem norm_sq_mul_renewalGen_le (ha : ∀ k, 0 ≤ a k) (hsum : HasSum (fun k => a (k + 1)) 1)
    (s : Finset ℕ) (hs : ∀ k ∈ s, 0 < a (k + 1)) (c : ℕ → ℤ)
    (hc : ∑ k ∈ s, c k * ((k : ℤ) + 1) = 1) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖(1 - z) * renewalGen a z‖ ^ 2 ≤ aperConst a s c * (renewalGen a z).re := by
  have hw := oneSubStep_mul_renewalGen ha hsum hz
  have hW : oneSubStep a z ≠ 0 := left_ne_zero_of_mul_eq_one hw
  have hG : renewalGen a z = (oneSubStep a z)⁻¹ := (inv_eq_of_mul_eq_one_right hw).symm
  have hn : 0 < Complex.normSq (oneSubStep a z) := Complex.normSq_pos.mpr hW
  have hb := norm_one_sub_sq_le_re ha hsum s hs c hc hz
  rw [hG, norm_mul, mul_pow, norm_inv, inv_pow, Complex.inv_re, Complex.normSq_eq_norm_sq,
    mul_div_assoc', ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right hb (by positivity)

/-! #### Radial limits and the `ℓ²` bound -/

/-- `rᵉⁱᶿ`. -/
noncomputable def radial (r θ : ℝ) : ℂ := (r : ℂ) * Complex.exp (θ * Complex.I)

theorem norm_radial {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) : ‖radial r θ‖ = r := by
  rw [radial, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr,
    Complex.norm_exp_ofReal_mul_I, mul_one]

theorem continuous_radial (r : ℝ) : Continuous (radial r) := by
  unfold radial; fun_prop

/-- `∑_{n ≤ M} dₙ zⁿ = (1 - z) ∑_{n ≤ M} bₙ zⁿ + b_M z^{M+1}`. -/
theorem sum_renewalDiff_mul_pow (a : ℕ → ℝ) (z : ℂ) (M : ℕ) :
    ∑ n ∈ range (M + 1), (renewalDiff a n : ℂ) * z ^ n
      = (1 - z) * ∑ n ∈ range (M + 1), (renewal a n : ℂ) * z ^ n + renewal a M * z ^ (M + 1) := by
  induction M with
  | zero => simp [renewalDiff, renewal_zero]
  | succ M ih =>
    rw [sum_range_succ, ih, sum_range_succ (fun n => (renewal a n : ℂ) * z ^ n) (M + 1)]
    simp only [renewalDiff]
    push_cast; ring

theorem tendsto_sum_renewalDiff_mul_pow (ha : ∀ k, 0 ≤ a k)
    (hsum : HasSum (fun k => a (k + 1)) 1) {z : ℂ} (hz : ‖z‖ < 1) :
    Tendsto (fun N => ∑ n ∈ range N, (renewalDiff a n : ℂ) * z ^ n) atTop
      (𝓝 ((1 - z) * renewalGen a z)) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  simp_rw [sum_renewalDiff_mul_pow]
  have hG : Tendsto (fun M => ∑ n ∈ range (M + 1), (renewal a n : ℂ) * z ^ n) atTop
      (𝓝 (renewalGen a z)) :=
    ((summable_norm_coeff_mul_pow (abs_renewal_le ha hsum) hz).of_norm.hasSum.tendsto_sum_nat).comp
      (tendsto_add_atTop_nat 1)
  have h0 : Tendsto (fun M => (renewal a M : ℂ) * z ^ (M + 1)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun M => ?_)
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg z) hz).comp (tendsto_add_atTop_nat 1))
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, Function.comp_apply]
    exact mul_le_of_le_one_left (by positivity) (abs_renewal_le ha hsum M)
  simpa using (hG.const_mul (1 - z)).add h0

theorem continuous_renewalGen_radial (ha : ∀ k, 0 ≤ a k)
    (hsum : HasSum (fun k => a (k + 1)) 1) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) :
    Continuous fun θ => renewalGen a (radial r θ) := by
  unfold renewalGen
  refine continuous_tsum (fun n => by unfold radial; fun_prop)
    (summable_geometric_of_lt_one hr0 hr) (fun n θ => ?_)
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, norm_radial hr0]
  exact mul_le_of_le_one_left (by positivity) (abs_renewal_le ha hsum n)

/-- `∫₀^{2π} ∑_{n<N} bₙ (re^{iθ})ⁿ dθ = 2π` for `N ≥ 1`. -/
theorem integral_sum_renewal_radial (a : ℕ → ℝ) (r : ℝ) {N : ℕ} (hN : 0 < N) :
    ∫ θ in (0 : ℝ)..2 * Real.pi, ∑ n ∈ range N, (renewal a n : ℂ) * radial r θ ^ n
      = 2 * Real.pi := by
  rw [intervalIntegral.integral_finsetSum (fun n _ =>
    (by unfold radial; fun_prop : Continuous fun θ : ℝ =>
      (renewal a n : ℂ) * radial r θ ^ n).intervalIntegrable _ _)]
  have h : ∀ n, ∫ θ in (0 : ℝ)..2 * Real.pi, (renewal a n : ℂ) * radial r θ ^ n
      = if n = 0 then (2 * Real.pi : ℂ) else 0 := by
    intro n
    have e : ∀ θ : ℝ, (renewal a n : ℂ) * radial r θ ^ n
        = ((renewal a n : ℂ) * (r : ℂ) ^ n) * Complex.exp (((n : ℤ) : ℂ) * Complex.I * θ) := by
      intro θ
      rw [radial, mul_pow, ← Complex.exp_nat_mul]
      push_cast; ring_nf
    simp_rw [e]
    rw [intervalIntegral.integral_const_mul, integral_exp_int_mul_I]
    rcases n with _ | n
    · simp [renewal_zero]
    · simp only [Nat.succ_ne_zero, ite_false]
      simp only [Int.natCast_eq_zero, Nat.succ_ne_zero, ite_false, mul_zero]
  rw [sum_congr rfl fun n _ => h n, sum_ite_eq']
  simp [mem_range.mpr hN]

/-- Mean value: `∫₀^{2π} G(re^{iθ}) dθ = 2π` for `0 ≤ r < 1`. -/
theorem integral_renewalGen_radial (ha : ∀ k, 0 ≤ a k)
    (hsum : HasSum (fun k => a (k + 1)) 1) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) :
    ∫ θ in (0 : ℝ)..2 * Real.pi, renewalGen a (radial r θ) = 2 * Real.pi := by
  have hlim : Tendsto (fun N => ∫ θ in (0 : ℝ)..2 * Real.pi,
      ∑ n ∈ range N, (renewal a n : ℂ) * radial r θ ^ n) atTop
      (𝓝 (∫ θ in (0 : ℝ)..2 * Real.pi, renewalGen a (radial r θ))) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => (1 - r)⁻¹)
    · exact Eventually.of_forall fun N =>
        (by unfold radial; fun_prop : Continuous fun θ : ℝ =>
          ∑ n ∈ range N, (renewal a n : ℂ) * radial r θ ^ n).aestronglyMeasurable
    · refine Eventually.of_forall fun N => MeasureTheory.ae_of_all _ fun θ _ => ?_
      have := norm_sum_coeff_mul_pow_le (abs_renewal_le ha hsum)
        (by rw [norm_radial hr0]; exact hr) N (z := radial r θ)
      rwa [norm_radial hr0] at this
    · exact intervalIntegrable_const
    · refine MeasureTheory.ae_of_all _ fun θ _ => ?_
      exact (summable_norm_coeff_mul_pow (abs_renewal_le ha hsum)
        (by rw [norm_radial hr0]; exact hr)).of_norm.hasSum.tendsto_sum_nat
  refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop 1] with N hN
  exact (integral_sum_renewal_radial a r hN).symm

theorem integral_re_renewalGen_radial (ha : ∀ k, 0 ≤ a k)
    (hsum : HasSum (fun k => a (k + 1)) 1) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) :
    ∫ θ in (0 : ℝ)..2 * Real.pi, (renewalGen a (radial r θ)).re = 2 * Real.pi := by
  have h := Complex.reCLM.intervalIntegral_comp_comm (μ := MeasureTheory.volume)
    ((continuous_renewalGen_radial ha hsum hr0 hr).intervalIntegrable 0 (2 * Real.pi))
  simp only [Complex.reCLM_apply] at h
  rw [h, integral_renewalGen_radial ha hsum hr0 hr]
  simp

/-- Truncated energies converge to `∫ |(1 - z) G(z)|²` on the circle of radius `r < 1`. -/
theorem tendsto_integral_energy (ha : ∀ k, 0 ≤ a k)
    (hsum : HasSum (fun k => a (k + 1)) 1) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) :
    Tendsto (fun N => ∫ θ in (0 : ℝ)..2 * Real.pi,
        ‖∑ n ∈ range N, (renewalDiff a n : ℂ) * radial r θ ^ n‖ ^ 2) atTop
      (𝓝 (∫ θ in (0 : ℝ)..2 * Real.pi,
        ‖(1 - radial r θ) * renewalGen a (radial r θ)‖ ^ 2)) := by
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ => ((1 - r)⁻¹) ^ 2)
  · exact Eventually.of_forall fun N =>
      (by unfold radial; fun_prop : Continuous fun θ : ℝ =>
        ‖∑ n ∈ range N, (renewalDiff a n : ℂ) * radial r θ ^ n‖ ^ 2).aestronglyMeasurable
  · refine Eventually.of_forall fun N => MeasureTheory.ae_of_all _ fun θ _ => ?_
    have := norm_sum_coeff_mul_pow_le (abs_renewalDiff_le ha hsum)
      (by rw [norm_radial hr0]; exact hr) N (z := radial r θ)
    rw [norm_radial hr0] at this
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) this 2
  · exact intervalIntegrable_const
  · refine MeasureTheory.ae_of_all _ fun θ _ => ?_
    exact ((tendsto_sum_renewalDiff_mul_pow ha hsum
      (by rw [norm_radial hr0]; exact hr)).norm).pow 2

/-- **Uniform radial bound.** `∑_{n<N} dₙ² r^{2n} ≤ C` for all `N` and `0 ≤ r < 1`. -/
theorem sum_sq_renewalDiff_mul_le (ha : ∀ k, 0 ≤ a k) (hsum : HasSum (fun k => a (k + 1)) 1)
    (s : Finset ℕ) (hs : ∀ k ∈ s, 0 < a (k + 1)) (c : ℕ → ℤ)
    (hc : ∑ k ∈ s, c k * ((k : ℤ) + 1) = 1) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) (N : ℕ) :
    ∑ n ∈ range N, renewalDiff a n ^ 2 * r ^ (2 * n) ≤ aperConst a s c := by
  set S : ℕ → ℝ := fun N => ∑ n ∈ range N, renewalDiff a n ^ 2 * r ^ (2 * n)
  set L := ∫ θ in (0 : ℝ)..2 * Real.pi, ‖(1 - radial r θ) * renewalGen a (radial r θ)‖ ^ 2
  have hpi : 0 < 2 * Real.pi := by positivity
  have hS : ∀ N, S N = (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi,
      ‖∑ n ∈ range N, (renewalDiff a n : ℂ) * radial r θ ^ n‖ ^ 2 :=
    fun N => (renewalDiff_energy a r N).symm
  have hlim : Tendsto S atTop (𝓝 ((2 * Real.pi)⁻¹ * L)) := by
    rw [funext hS]; exact (tendsto_integral_energy ha hsum hr0 hr).const_mul _
  have hmono : Monotone S := fun N M hNM =>
    sum_le_sum_of_subset_of_nonneg (range_mono hNM) (fun n _ _ => by positivity)
  have hL : L ≤ aperConst a s c * (2 * Real.pi) := by
    have hcont := continuous_renewalGen_radial ha hsum hr0 hr
    calc L ≤ ∫ θ in (0 : ℝ)..2 * Real.pi, aperConst a s c * (renewalGen a (radial r θ)).re := by
          apply intervalIntegral.integral_mono_on hpi.le
          · exact (((continuous_const.sub (continuous_radial r)).mul hcont).norm.pow 2).intervalIntegrable _ _
          · exact (continuous_const.mul (Complex.continuous_re.comp hcont)).intervalIntegrable _ _
          · intro θ _
            exact norm_sq_mul_renewalGen_le ha hsum s hs c hc
              (by rw [norm_radial hr0]; exact hr)
      _ = aperConst a s c * (2 * Real.pi) := by
          rw [intervalIntegral.integral_const_mul, integral_re_renewalGen_radial ha hsum hr0 hr]
  calc S N ≤ (2 * Real.pi)⁻¹ * L := hmono.ge_of_tendsto hlim N
    _ ≤ (2 * Real.pi)⁻¹ * (aperConst a s c * (2 * Real.pi)) :=
        mul_le_mul_of_nonneg_left hL (by positivity)
    _ = aperConst a s c := by field_simp

/-- Passing `r ↑ 1` in the finite sums: `∑_{n<N} dₙ² ≤ C`. -/
theorem sum_sq_renewalDiff_le (ha : ∀ k, 0 ≤ a k) (hsum : HasSum (fun k => a (k + 1)) 1)
    (s : Finset ℕ) (hs : ∀ k ∈ s, 0 < a (k + 1)) (c : ℕ → ℤ)
    (hc : ∑ k ∈ s, c k * ((k : ℤ) + 1) = 1) (N : ℕ) :
    ∑ n ∈ range N, renewalDiff a n ^ 2 ≤ aperConst a s c := by
  have hcont : Continuous fun r : ℝ => ∑ n ∈ range N, renewalDiff a n ^ 2 * r ^ (2 * n) := by
    fun_prop
  have hlim : Tendsto (fun r : ℝ => ∑ n ∈ range N, renewalDiff a n ^ 2 * r ^ (2 * n))
      (𝓝[<] 1) (𝓝 (∑ n ∈ range N, renewalDiff a n ^ 2)) := by
    have h1 := (hcont.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
    convert h1 using 2
    simp
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hr
  exact sum_sq_renewalDiff_mul_le ha hsum s hs c hc hr.1.le hr.2 N

/-- **`ℓ²`-summability of renewal increments** (arXiv:1701.04357, corollary at the end of
Section 6), under an integer relation `∑_{k ∈ s} cₖ (k + 1) = 1` among frequencies `k + 1`
with `a_{k+1} > 0` (equivalent to aperiodicity): `∑ₙ (b_{n+1} - bₙ)² < ∞`. -/
theorem summable_sq_renewal_sub (ha : ∀ k, 0 ≤ a k) (hsum : HasSum (fun k => a (k + 1)) 1)
    (s : Finset ℕ) (hs : ∀ k ∈ s, 0 < a (k + 1)) (c : ℕ → ℤ)
    (hc : ∑ k ∈ s, c k * ((k : ℤ) + 1) = 1) :
    Summable fun n => (renewal a (n + 1) - renewal a n) ^ 2 := by
  have h : Summable fun n => renewalDiff a n ^ 2 :=
    summable_of_sum_range_le (fun n => sq_nonneg _) (sum_sq_renewalDiff_le ha hsum s hs c hc)
  exact (summable_nat_add_iff 1).mpr h

/-- Quantitative form: `1 + ∑ₙ (b_{n+1} - bₙ)² ≤ C`. -/
theorem one_add_tsum_sq_renewal_sub_le (ha : ∀ k, 0 ≤ a k)
    (hsum : HasSum (fun k => a (k + 1)) 1)
    (s : Finset ℕ) (hs : ∀ k ∈ s, 0 < a (k + 1)) (c : ℕ → ℤ)
    (hc : ∑ k ∈ s, c k * ((k : ℤ) + 1) = 1) :
    1 + ∑' n, (renewal a (n + 1) - renewal a n) ^ 2 ≤ aperConst a s c := by
  have h : Summable fun n => renewalDiff a n ^ 2 :=
    summable_of_sum_range_le (fun n => sq_nonneg _) (sum_sq_renewalDiff_le ha hsum s hs c hc)
  have e := h.tsum_eq_zero_add
  simp only [renewalDiff] at e
  rw [one_pow] at e
  rw [← e]
  exact h.tsum_le_of_sum_range_le (sum_sq_renewalDiff_le ha hsum s hs c hc)

/-! #### Aperiodicity -/

/-- Aperiodicity in the sense of arXiv:1701.04357: `F(z) = 1`, `|z| ≤ 1` only for `z = 1`. -/
def IsAperiodic (a : ℕ → ℝ) : Prop :=
  ∀ z : ℂ, ‖z‖ ≤ 1 → ∑' k, (a (k + 1) : ℂ) * z ^ (k + 1) = 1 → z = 1

/-- The frequencies `k + 1` with `a_{k+1} > 0`, as integers. -/
def freqSet (a : ℕ → ℝ) : Set ℤ := (fun k : ℕ => (k : ℤ) + 1) '' {k | 0 < a (k + 1)}

/-- If the frequencies generate `ℤ`, there is a finite integer relation `∑ cₖ (k + 1) = 1`. -/
theorem exists_bezout_of_one_mem_span (h : (1 : ℤ) ∈ Submodule.span ℤ (freqSet a)) :
    ∃ (s : Finset ℕ) (c : ℕ → ℤ), (∀ k ∈ s, 0 < a (k + 1)) ∧
      ∑ k ∈ s, c k * ((k : ℤ) + 1) = 1 := by
  obtain ⟨l, hl, hsum⟩ := (Finsupp.mem_span_image_iff_linearCombination ℤ).mp h
  refine ⟨l.support, l, fun k hk => hl hk, ?_⟩
  rw [Finsupp.linearCombination_apply, Finsupp.sum] at hsum
  simpa [smul_eq_mul] using hsum

/-- Aperiodicity forces the frequencies to generate `ℤ` (greatest common divisor `1`). -/
theorem one_mem_span_of_isAperiodic (ha : ∀ k, 0 ≤ a k)
    (hsum : HasSum (fun k => a (k + 1)) 1) (hap : IsAperiodic a) :
    (1 : ℤ) ∈ Submodule.span ℤ (freqSet a) := by
  by_contra h1
  set I : Ideal ℤ := Submodule.span ℤ (freqSet a) with hI
  set g : ℤ := Submodule.IsPrincipal.generator I
  have hIg : I = Ideal.span {g} := (Ideal.span_singleton_generator I).symm
  have hdvd : ∀ k, 0 < a (k + 1) → g ∣ (k : ℤ) + 1 := by
    intro k hk
    have : (k : ℤ) + 1 ∈ I := Submodule.subset_span ⟨k, hk, rfl⟩
    rw [hIg, Ideal.mem_span_singleton] at this
    exact this
  -- some frequency is charged
  obtain ⟨k₀, hk₀⟩ : ∃ k, 0 < a (k + 1) := by
    by_contra hne
    simp only [not_exists, not_lt] at hne
    have : ∀ k, a (k + 1) = 0 := fun k => le_antisymm (hne k) (ha _)
    have h0 : HasSum (fun k => a (k + 1)) 0 := by simp only [this]; exact hasSum_zero
    exact absurd (h0.unique hsum) (by norm_num)
  set d : ℕ := g.natAbs
  have hd0 : d ≠ 0 := by
    intro hd
    have := hdvd k₀ hk₀
    rw [Int.natAbs_eq_zero.mp hd, zero_dvd_iff] at this
    omega
  have hd1 : d ≠ 1 := by
    intro hd
    apply h1
    have hu : IsUnit g := Int.isUnit_iff_natAbs_eq.mpr hd
    rw [hIg, Ideal.mem_span_singleton]
    exact hu.dvd
  have hprim := Complex.isPrimitiveRoot_exp d hd0
  set ζ := Complex.exp (2 * Real.pi * Complex.I / d)
  have hζ1 : ζ ≠ 1 := hprim.ne_one (by omega)
  have hζn : ‖ζ‖ = 1 := hprim.norm'_eq_one hd0
  have hterm : ∀ k, (a (k + 1) : ℂ) * ζ ^ (k + 1) = (a (k + 1) : ℂ) := by
    intro k
    rcases (ha (k + 1)).lt_or_eq with hk | hk
    · have hg := hdvd k hk
      have : d ∣ k + 1 := by
        have h2 := Int.natAbs_dvd_natAbs.mpr hg
        have e : ((k : ℤ) + 1).natAbs = k + 1 := by omega
        rwa [e] at h2
      rw [(hprim.pow_eq_one_iff_dvd _).mpr this, mul_one]
    · rw [← hk]; simp
  apply hζ1
  apply hap ζ hζn.le
  simp_rw [hterm]
  rw [← Complex.ofReal_tsum, hsum.tsum_eq, Complex.ofReal_one]

/-- **Theorem (arXiv:1701.04357, corollary at the end of Section 6).** For an aperiodic step
distribution `aₖ ≥ 0`, `∑_{k ≥ 1} aₖ = 1`, the renewal sequence satisfies
`∑ₙ (b_{n+1} - bₙ)² < ∞`. -/
theorem summable_sq_renewal_sub_of_isAperiodic (ha : ∀ k, 0 ≤ a k)
    (hsum : HasSum (fun k => a (k + 1)) 1) (hap : IsAperiodic a) :
    Summable fun n => (renewal a (n + 1) - renewal a n) ^ 2 := by
  obtain ⟨s, c, hs, hc⟩ := exists_bezout_of_one_mem_span (one_mem_span_of_isAperiodic ha hsum hap)
  exact summable_sq_renewal_sub ha hsum s hs c hc

/-! #### Aperiodicity cannot be dropped -/

/-- The period-two step distribution `a₂ = 1`. -/
def periodTwoStep (k : ℕ) : ℝ := if k = 2 then 1 else 0

theorem renewal_periodTwoStep (n : ℕ) :
    renewal periodTwoStep n = if Even n then 1 else 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | n
    · simp [renewal_zero]
    · rw [renewal_succ]; simp [periodTwoStep]
    · rw [renewal_succ, sum_range_succ', sum_range_succ']
      have hrest : ∑ k ∈ range n, periodTwoStep (k + 1 + 1 + 1) * renewal periodTwoStep (n + 1 - (k + 1 + 1)) = 0 :=
        sum_eq_zero fun k _ => by simp [periodTwoStep]
      rw [hrest]
      simp only [periodTwoStep]
      norm_num
      rw [ih n (by omega)]
      simp [Nat.even_add_one, parity_simps]

/-- Without aperiodicity the conclusion fails: for `a₂ = 1`, `|b_{n+1} - bₙ| = 1` for all `n`. -/
theorem not_summable_sq_renewal_sub_periodTwoStep :
    ¬ Summable fun n => (renewal periodTwoStep (n + 1) - renewal periodTwoStep n) ^ 2 := by
  intro h
  have h0 := h.tendsto_atTop_zero
  have h1 : ∀ n, (renewal periodTwoStep (n + 1) - renewal periodTwoStep n) ^ 2 = 1 := by
    intro n
    rw [renewal_periodTwoStep, renewal_periodTwoStep]
    rcases Nat.even_or_odd n with hn | hn
    · have : ¬ Even (n + 1) := by rw [Nat.even_add_one]; exact not_not.mpr hn
      simp [hn, this]
    · have : Even (n + 1) := hn.add_one
      have hn' : ¬ Even n := Nat.not_even_iff_odd.mpr hn
      simp [hn', this]
  simp_rw [h1] at h0
  exact absurd (tendsto_nhds_unique h0 tendsto_const_nhds) (by norm_num)

end Renewal

end OperatorTheoryNotes.ArnoldLeMerdyAndRenewalClosure
