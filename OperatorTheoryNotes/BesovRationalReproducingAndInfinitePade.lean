import OperatorTheoryNotes.PlancherelBesovBridge
import OperatorTheoryNotes.DiagonalPadeInstabilityAndHorocycleBarrier

set_option linter.style.header false
set_option linter.style.longLine false

/-!
# Rational reproducing formula for the Besov calculus, and one semigroup for all diagonal Padé schemes

## Part A: the resolvent is reproduced by the Besov calculus

Let `(T(t))_{t ≥ 0}` be a `C₀` contraction semigroup on a complex Hilbert space `H`, with
generator `A` and resolvent `R(λ) = (λ - A)⁻¹` (`Re λ > 0`), and let `besovGenerator S` be the
Hilbert-space Besov calculus of `B = -A` built in `PlancherelBesovBridge` from the reproducing
form of Batty, Gomilko and Tomilov (Math. Ann. 379 (2021) 23–93, arXiv:1810.11799, §4). We prove

* `memBesov_inv_add`, `colSup_inv_add`, `b0Seminorm_inv_add`, `valueAtInfinity_inv_add`:
  for `Re λ > 0` the symbol `f_λ(z) = (z + λ)⁻¹` lies in the analytic Besov algebra, with
  column supremum `(α + Re λ)⁻²`, `‖f_λ‖_{B₀} = (Re λ)⁻¹` and `f_λ(∞) = 0`;
* `bCalculus_besovGenerator_inv_add`: `(besovGenerator S).bCalculus f_λ = R(λ)`;
* `bCalculus_besovGenerator_add`, `bCalculus_besovGenerator_const_mul` (linearity on Besov
  symbols, with `memBesov_add`, `memBesov_const_mul`) and
  `bCalculus_besovGenerator_simpleRational`: for `r(z) = c₀ + ∑_j c_j (z + λ_j)⁻¹` with
  `Re λ_j > 0`, `r(B) = c₀ + ∑_j c_j R(λ_j)`.

The proof of the reproducing formula is a Fubini computation. The Laplace representation
`R(z)² x = ∫₀^∞ t e^{-zt} T(t) x dt` (`resolvent_resolvent_eq_integral`) is obtained by
comparing the complex derivative of `w ↦ R(w) x` computed from the resolvent identity with the
derivative of the Laplace integral; the Fourier integral
`∫_ℝ e^{iβt} (c + iβ)^{-2} dβ = 2π t e^{-ct}` (`integral_cexp_mul_inv_sq`, `t > 0`) follows from
Fourier inversion; and `∫₀^∞ 4α t² e^{-2αt} dα = 1` closes the computation
(`besov_double_integral_inv_add`).

Not formalized here: multiplicativity of the Besov calculus, and its value on rational
functions that are not of the partial-fraction form above (higher-order poles).

## Part B: a single Hilbert-space semigroup on which every `r_{[p,p]}` is unstable

On the Hilbert direct sum `H_∞ = ℓ²-⨁_{i ∈ ℕ × ℕ} ℂ^{2(i.1+1)}` (`infSpace`) we take the block
generators `G_i = (2 m_i/π) A_{i.1+1}` (`padeBlockGen`), where `A_n` is the tower generator of
Lorist, Meyries and Veraar (arXiv:2608.06272v3) in the form `towerGen n α` used for the
block-family result `diagonal_pade_unbounded_all_orders_hilbert`, and `m_i = N(i.1) + i.2` with the
threshold `N(n) = ⌈4π |μ_{2n+1}|⌉ + 1` (`padeThreshold`, `padeTime`). We prove:

* `infSemigroup_zero`, `infSemigroup_add`, `norm_infSemigroup_le`,
  `continuous_infSemigroup_apply`: `T_∞(t) = ⨁_i e^{t G_i}` is a strongly continuous semigroup
  on `H_∞` with `‖T_∞(t)‖ ≤ 1 + 195α/(1-α)` for all `t ≥ 0`;
* `norm_padeR_sub_one_le`: for every `p` and `p(p+1)|u| ≤ 1/4`, the denominator `q_p(-u)` of
  `R_p(u) = q_p(u)/q_p(-u)` does not vanish and `|R_p(u) - 1| ≤ 8 p(p+1)|u|` (from the
  coefficient bound `padeCoeff_le`, `c_{p-j} ≤ c_p (p(p+1))^j`);
* `padeBlock_denominator`, `norm_padeOp_padeBlockGen_le`: with the step `h_p = p(p+1)`
  (`padeStepSize`), every denominator `P_{p,p}(-h_p G_i)` is invertible,
  `P_{p,p}(-h_p G_i) r_{[p,p]}(h_p G_i) = P_{p,p}(h_p G_i)`, and
  `‖r_{[p,p]}(h_p G_i)‖ ≤ 3 + 20α/(1-α)` for all blocks `i`;
* `infPadeStep_not_powerBounded` and the summary
  `single_hilbert_semigroup_diagonal_pade_unbounded_all_orders`: for every `p ≥ 1` the bounded
  operator `R_p = ⨁_i r_{[p,p]}(h_p G_i)` on `H_∞` has `sup_k ‖R_p^k‖ = ∞`.

The semigroup does not depend on `p`; the order `p` enters only through the step `h_p = p(p+1)`,
which matches the residue `2p(p+1)` of `hasDerivAt_padeR` so that a single scaling of the blocks
serves all orders at once. The uniform bound on the one-step operators uses only that the
reciprocals `u = 1/(h_p λ)` of the eigenvalues `h_p λ` of `h_p G_i` lie in the disc
`p(p+1)|u| ≤ 1/4`; it does not use, and this module does not prove, the location of the poles
of `r_{[p,p]}` in a half-plane (A-stability).

Not formalized here: the unbounded generator `A = ⨁_i G_i` as a closed operator and the identity
`R_p = r_{[p,p]}(h_p A)` in a functional calculus for `A`; the result for step sizes other than
`h_p = p(p+1)`.
-/

namespace OperatorTheoryNotes.BesovRationalReproducingAndInfinitePade

section BesovReproducing

open MeasureTheory Set Filter Topology ComplexConjugate
open scoped InnerProductSpace ComplexInnerProductSpace NNReal FourierTransform
open OperatorTheoryNotes.PlancherelResolventSquareFunction
open OperatorTheoryNotes.AnalyticBesovCalculus
open OperatorTheoryNotes.PlancherelBesovBridge

/-! ### Scalar Laplace integrals -/

section ScalarLaplace

theorem norm_cexp_neg_mul_ofReal (w : ℂ) (s : ℝ) :
    ‖Complex.exp (-(w * s))‖ = Real.exp (-(w.re * s)) := by
  rw [Complex.norm_exp]; simp [Complex.mul_re]

theorem integrableOn_mul_exp_neg {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun s : ℝ => s * Real.exp (-(a * s))) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := 1) (p := 1) (b := a) (by norm_num)
    one_pos ha
  refine h.congr_fun (fun s _ => ?_) measurableSet_Ioi
  simp [Real.rpow_one, neg_mul]

theorem integrableOn_sq_mul_exp_neg {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun s : ℝ => s ^ 2 * Real.exp (-(a * s))) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := 2) (p := 1) (b := a) (by norm_num)
    one_pos ha
  refine h.congr_fun (fun s _ => ?_) measurableSet_Ioi
  simp [Real.rpow_one, neg_mul]

/-- `∫₀^∞ s e^{-rs} ds = r⁻²` for `r > 0`. -/
theorem integral_mul_exp_neg {r : ℝ} (hr : 0 < r) :
    ∫ s in Ioi (0 : ℝ), s * Real.exp (-(r * s)) = 1 / r ^ 2 := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := r) two_pos hr
  rw [Real.Gamma_two, mul_one, Real.rpow_two, div_pow, one_pow] at h
  rw [← h]
  refine setIntegral_congr_fun measurableSet_Ioi (fun s _ => ?_)
  norm_num

theorem integrableOn_mul_cexp_neg {w : ℂ} (hw : 0 < w.re) :
    IntegrableOn (fun s : ℝ => (s : ℂ) * Complex.exp (-(w * s))) (Ioi 0) := by
  refine Integrable.mono' (integrableOn_mul_exp_neg hw) (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  rw [norm_mul, norm_cexp_neg_mul_ofReal, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hs)]

theorem tendsto_mul_exp_neg_atTop {a : ℝ} (ha : 0 < a) :
    Tendsto (fun s : ℝ => s * Real.exp (-(a * s))) atTop (𝓝 0) := by
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    (tendsto_id.const_mul_atTop ha)).const_mul a⁻¹
  rw [mul_zero] at h
  refine h.congr fun s => ?_
  simp only [Function.comp_apply, id, pow_one]
  field_simp

/-- `∫₀^∞ s e^{-ws} ds = w⁻²` for `Re w > 0`. -/
theorem integral_mul_cexp_neg {w : ℂ} (hw : 0 < w.re) :
    ∫ s in Ioi (0 : ℝ), (s : ℂ) * Complex.exp (-(w * s)) = 1 / w ^ 2 := by
  have hw0 : w ≠ 0 := fun h => by simp [h] at hw
  set G : ℂ → ℂ := fun v => -(v / w + 1 / w ^ 2) * Complex.exp (-(w * v)) with hG
  have hGd : ∀ v : ℂ, HasDerivAt G (v * Complex.exp (-(w * v))) v := by
    intro v
    have h1 : HasDerivAt (fun v : ℂ => -(v / w + 1 / w ^ 2)) (-(1 / w)) v :=
      (((hasDerivAt_id v).div_const w).add_const (1 / w ^ 2)).neg
    have h2 : HasDerivAt (fun v : ℂ => Complex.exp (-(w * v)))
        (Complex.exp (-(w * v)) * (-(w * 1))) v :=
      (((hasDerivAt_id v).const_mul w).neg).cexp
    refine (h1.mul h2).congr_deriv ?_
    field_simp
    ring
  have hF : ∀ s ∈ Ici (0 : ℝ), HasDerivAt (fun s : ℝ => G s) ((s : ℂ) * Complex.exp (-(w * s))) s :=
    fun s _ => (hGd s).comp_ofReal
  have hlim : Tendsto (fun s : ℝ => G s) atTop (𝓝 0) := by
    have hb : Tendsto (fun s : ℝ => ‖w‖⁻¹ * (s * Real.exp (-(w.re * s))) +
        (‖w‖ ^ 2)⁻¹ * Real.exp (-(w.re * s))) atTop (𝓝 0) := by
      have h1 := (tendsto_mul_exp_neg_atTop hw).const_mul ‖w‖⁻¹
      have h2 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop hw)).const_mul (‖w‖ ^ 2)⁻¹
      simpa [Function.comp_def] using h1.add h2
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
    simp only [hG, norm_mul, norm_neg, norm_cexp_neg_mul_ofReal]
    have : ‖(s : ℂ) / w + 1 / w ^ 2‖ ≤ ‖w‖⁻¹ * s + (‖w‖ ^ 2)⁻¹ := by
      refine (norm_add_le _ _).trans (le_of_eq ?_)
      rw [norm_div, norm_div, norm_one, norm_pow, Complex.norm_real, Real.norm_of_nonneg hs]
      ring
    calc ‖(s : ℂ) / w + 1 / w ^ 2‖ * Real.exp (-(w.re * s))
        ≤ (‖w‖⁻¹ * s + (‖w‖ ^ 2)⁻¹) * Real.exp (-(w.re * s)) := by gcongr
      _ = _ := by ring
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hF (integrableOn_mul_cexp_neg hw) hlim
  rw [h]
  simp [hG]

end ScalarLaplace

/-! ### A Fourier integral of a rational function -/

section FourierRational

theorem norm_inv_sq_add_mul_I (c : ℂ) (u : ℝ) :
    ‖((c + u * Complex.I) ^ 2)⁻¹‖ = (c.re ^ 2 + (c.im + u) ^ 2)⁻¹ := by
  rw [norm_inv, norm_pow, Complex.sq_norm, Complex.normSq_apply]
  congr 1
  simp
  ring

theorem add_mul_I_ne_zero {c : ℂ} (hc : 0 < c.re) (u : ℝ) : c + u * Complex.I ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this
  linarith

/-- `u ↦ (c + iκu)^{-2}` is integrable on `ℝ` for `Re c > 0`, `κ ≠ 0`. -/
theorem integrable_inv_sq_add_mul_I {c : ℂ} (hc : 0 < c.re) {κ : ℝ} (hκ : κ ≠ 0) :
    Integrable (fun u : ℝ => ((c + ((κ * u : ℝ) : ℂ) * Complex.I) ^ 2)⁻¹) := by
  have hk : Integrable (fun u : ℝ => (c.re ^ 2)⁻¹ * (1 + ((κ / c.re) * u + c.im / c.re) ^ 2)⁻¹) :=
    ((integrable_inv_one_add_sq.comp_add_right (c.im / c.re)).comp_mul_left'
      (div_ne_zero hκ hc.ne')).const_mul _
  refine hk.mono' (Continuous.aestronglyMeasurable ?_) (ae_of_all _ fun u => ?_)
  · refine Continuous.inv₀ (by fun_prop) fun u => pow_ne_zero 2 (add_mul_I_ne_zero hc _)
  · rw [norm_inv_sq_add_mul_I]
    apply le_of_eq
    have ha : c.re ≠ 0 := hc.ne'
    rw [← mul_inv]
    congr 1
    field_simp
    ring

/-- **A Fourier integral.** For `Re c > 0` and `t > 0`,
`∫_ℝ e^{iβt} (c + iβ)^{-2} dβ = 2π t e^{-ct}` (Fourier inversion for `s ↦ 1_{s>0} s e^{-cs}`). -/
theorem integral_cexp_mul_inv_sq {c : ℂ} (hc : 0 < c.re) {t : ℝ} (ht : 0 < t) :
    ∫ β : ℝ, Complex.exp ((β : ℂ) * t * Complex.I) * ((c + β * Complex.I) ^ 2)⁻¹ =
      2 * Real.pi * t * Complex.exp (-(c * t)) := by
  set g : ℝ → ℂ := (Ioi (0 : ℝ)).indicator (fun s : ℝ => (s : ℂ) * Complex.exp (-(c * s)))
    with hg
  have hFg : ∀ ξ : ℝ, 𝓕 g ξ = ((c + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) ^ 2)⁻¹ := by
    intro ξ
    have hre : 0 < (c + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I).re := by simpa using hc
    rw [Real.fourier_real_eq_integral_exp_smul]
    have e : ∀ v : ℝ, Complex.exp (↑(-2 * Real.pi * v * ξ) * Complex.I) • g v =
        (Ioi (0 : ℝ)).indicator (fun v : ℝ => (v : ℂ) *
          Complex.exp (-((c + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) * v))) v := by
      intro v
      by_cases hv : v ∈ Ioi (0 : ℝ)
      · simp only [hg, indicator_of_mem hv, smul_eq_mul]
        rw [mul_left_comm, ← Complex.exp_add]
        congr 2
        push_cast
        ring
      · simp [hg, indicator_of_notMem hv]
    simp_rw [e]
    rw [integral_indicator measurableSet_Ioi, integral_mul_cexp_neg hre, one_div]
  have hint : Integrable (𝓕 g) := by
    have h := integrable_inv_sq_add_mul_I hc (κ := 2 * Real.pi) (by positivity)
    refine h.congr (ae_of_all _ fun ξ => ?_)
    rw [hFg]
  have hgi : Integrable g :=
    (integrable_indicator_iff measurableSet_Ioi).2 (integrableOn_mul_cexp_neg hc)
  have hgc : ContinuousAt g t := by
    have h1 : ContinuousAt (fun s : ℝ => (s : ℂ) * Complex.exp (-(c * s))) t := by fun_prop
    refine h1.congr ?_
    filter_upwards [Ioi_mem_nhds ht] with s hs
    simp [hg, indicator_of_mem hs]
  have hinv := hgi.fourierInv_fourier_eq hint hgc
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul] at hinv
  have hgt : g t = (t : ℂ) * Complex.exp (-(c * t)) := by simp [hg, indicator_of_mem (mem_Ioi.2 ht)]
  rw [hgt] at hinv
  -- change of variables `β = 2π ξ`
  have hcv := Measure.integral_comp_mul_left
    (fun β : ℝ => Complex.exp ((β : ℂ) * t * Complex.I) * ((c + β * Complex.I) ^ 2)⁻¹)
    (2 * Real.pi)
  have hpi : 0 < 2 * Real.pi := by positivity
  rw [abs_of_pos (inv_pos.2 hpi)] at hcv
  have hL : (∫ ξ : ℝ, Complex.exp (((2 * Real.pi * ξ : ℝ) : ℂ) * t * Complex.I) *
      ((c + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) ^ 2)⁻¹) = (t : ℂ) * Complex.exp (-(c * t)) := by
    rw [← hinv]
    refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    simp only [hFg, smul_eq_mul]
    congr 2
    push_cast
    ring
  have hL' : (∫ ξ : ℝ, Complex.exp (((2 * Real.pi * ξ : ℝ) : ℂ) * t * Complex.I) *
      ((c + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) ^ 2)⁻¹) =
      ∫ ξ : ℝ, (fun β : ℝ => Complex.exp ((β : ℂ) * t * Complex.I) * ((c + β * Complex.I) ^ 2)⁻¹)
        (2 * Real.pi * ξ) := by
    rfl
  rw [hL', hcv] at hL
  have hpi' : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
  rw [Complex.real_smul] at hL
  have := congrArg (fun z : ℂ => ((2 * Real.pi : ℝ) : ℂ) * z) hL
  rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hpi.ne', Complex.ofReal_one, one_mul]
    at this
  rw [this]
  push_cast
  ring

end FourierRational

/-! ### Laplace representation of the squared resolvent -/

section SquaredResolvent

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (S : ContractionSemigroup H)

omit [CompleteSpace H] in
theorem norm_smul_integrand_le (z : ℂ) (x : H) {t : ℝ} (ht : 0 ≤ t) :
    ‖(t : ℂ) • S.integrand z x t‖ ≤ t * Real.exp (-(z.re * t)) * ‖x‖ := by
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht, mul_assoc]
  gcongr
  simpa [neg_mul] using S.norm_integrand_le z x t

omit [CompleteSpace H] in
theorem integrableOn_smul_integrand {z : ℂ} (hz : 0 < z.re) (x : H) :
    IntegrableOn (fun t : ℝ => (t : ℂ) • S.integrand z x t) (Ioi 0) := by
  refine Integrable.mono' ((integrableOn_mul_exp_neg hz).mul_const ‖x‖)
    ((Complex.continuous_ofReal.smul (S.continuous_integrand z x)).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact norm_smul_integrand_le S z x (le_of_lt ht)

/-- **Laplace representation of `R(z)²`:** `R(z)² x = ∫₀^∞ t e^{-zt} T(t) x dt` for `Re z > 0`.
Proof: both sides are the negative of the complex derivative of `w ↦ R(w) x` at `z` (the left
by the resolvent identity, the right by differentiation under the Laplace integral). -/
theorem resolvent_resolvent_eq_integral {z : ℂ} (hz : 0 < z.re) (x : H) :
    S.resolvent z (S.resolvent z x) = ∫ t in Ioi (0 : ℝ), (t : ℂ) • S.integrand z x t := by
  -- derivative of the resolvent from the resolvent identity
  have hG : HasDerivAt (fun w => S.resolvent w x) (-(S.resolvent z (S.resolvent z x))) z := by
    rw [hasDerivAt_iff_tendsto_slope]
    have hc : Tendsto (fun w => -(S.resolvent w (S.resolvent z x))) (𝓝[≠] z)
        (𝓝 (-(S.resolvent z (S.resolvent z x)))) :=
      (((continuousAt_resolvent S hz).clm_apply continuousAt_const).neg).tendsto.mono_left
        nhdsWithin_le_nhds
    refine hc.congr' ?_
    have hev : ∀ᶠ w in 𝓝[≠] z, 0 < w.re :=
      ((Complex.continuous_re.tendsto z).eventually (lt_mem_nhds hz)).filter_mono
        nhdsWithin_le_nhds
    filter_upwards [hev, self_mem_nhdsWithin] with w hw hwz
    have hwz' : w - z ≠ 0 := sub_ne_zero.2 hwz
    rw [slope_def_module, resolvent_sub_apply S hw hz x, smul_smul,
      show (w - z)⁻¹ * (z - w) = -1 by field_simp; ring, neg_one_smul]
  -- derivative of the Laplace integral
  set r : ℝ := z.re / 2 with hr
  have hr0 : 0 < r := by rw [hr]; linarith
  have hball : ∀ w ∈ Metric.ball z r, r < w.re := by
    intro w hw
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have := Complex.abs_re_le_norm (w - z)
    rw [Complex.sub_re] at this
    have h2 := abs_lt.1 (lt_of_le_of_lt this hw)
    rw [hr] at h2 ⊢; linarith [h2.1]
  have hD := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi (0 : ℝ)))
    (𝕜 := ℂ) (x₀ := z) (s := Metric.ball z r)
    (bound := fun t => t * Real.exp (-(r * t)) * ‖x‖)
    (F := fun w t => S.integrand w x t) (F' := fun w t => -((t : ℂ) • S.integrand w x t))
    (Metric.ball_mem_nhds z hr0)
    (Eventually.of_forall fun w => (S.continuous_integrand w x).aestronglyMeasurable)
    (S.integrableOn_integrand hz x)
    ((Complex.continuous_ofReal.smul (S.continuous_integrand z x)).neg.aestronglyMeasurable)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht w hw
      rw [norm_neg]
      refine (norm_smul_integrand_le S w x (le_of_lt ht)).trans ?_
      have := hball w hw
      have ht' : 0 ≤ t := le_of_lt ht
      gcongr)
    ((integrableOn_mul_exp_neg hr0).mul_const ‖x‖)
    (by
      refine ae_of_all _ fun t w _ => ?_
      have h1 : HasDerivAt (fun w : ℂ => Complex.exp (-(w * t)))
          (Complex.exp (-(w * t)) * (-(1 * (t : ℂ)))) w :=
        (((hasDerivAt_id w).mul_const (t : ℂ)).neg).cexp
      have h2 := h1.smul_const (S.operator t.toNNReal x)
      simp only [ContractionSemigroup.integrand]
      refine h2.congr_deriv ?_
      have e : (Complex.exp (-(w * ↑t)) * -(1 * ↑t)) = -((t : ℂ) * Complex.exp (-(w * ↑t))) := by
        ring
      rw [e, neg_smul, smul_smul])
  have heq : (fun w => S.resolvent w x) =ᶠ[𝓝 z] fun w => ∫ t in Ioi (0 : ℝ), S.integrand w x t := by
    filter_upwards [(Complex.continuous_re.tendsto z).eventually (lt_mem_nhds hz)] with w hw
    exact S.resolvent_apply hw x
  have hU := hG.unique (hD.2.congr_of_eventuallyEq heq)
  rw [integral_neg] at hU
  exact neg_inj.1 hU

/-- The scalar orbit `φ(t) = ⟪T(t) x, y⟫`. -/
noncomputable def orbitPairing (x y : H) (t : ℝ) : ℂ := ⟪S.operator t.toNNReal x, y⟫_ℂ

omit [CompleteSpace H] in
theorem continuous_orbitPairing (x y : H) : Continuous (orbitPairing S x y) :=
  ((S.continuous_orbit x).comp continuous_real_toNNReal).inner continuous_const

omit [CompleteSpace H] in
theorem norm_orbitPairing_le (x y : H) (t : ℝ) : ‖orbitPairing S x y t‖ ≤ ‖x‖ * ‖y‖ :=
  (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (S.norm_operator_apply_le _ x)
    (norm_nonneg _))

/-- `⟪R(z)² x, y⟫ = ∫₀^∞ t e^{-z̄ t} ⟪T(t)x, y⟫ dt`. -/
theorem inner_resolvent_resolvent_eq_integral {z : ℂ} (hz : 0 < z.re) (x y : H) :
    ⟪S.resolvent z (S.resolvent z x), y⟫_ℂ =
      ∫ t in Ioi (0 : ℝ), (t : ℂ) * Complex.exp (-(conj z * t)) * orbitPairing S x y t := by
  rw [resolvent_resolvent_eq_integral S hz, ← inner_conj_symm,
    ← integral_inner (integrableOn_smul_integrand S hz x) y, ← integral_conj]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  simp only [ContractionSemigroup.integrand, orbitPairing, inner_smul_right, map_mul,
    inner_conj_symm, Complex.conj_ofReal, ← Complex.exp_conj, map_neg]
  ring

/-- `⟪R(λ) x, y⟫ = ∫₀^∞ e^{-λ̄ t} ⟪T(t)x, y⟫ dt`. -/
theorem inner_resolvent_eq_integral {lam : ℂ} (hl : 0 < lam.re) (x y : H) :
    ⟪S.resolvent lam x, y⟫_ℂ =
      ∫ t in Ioi (0 : ℝ), Complex.exp (-(conj lam * t)) * orbitPairing S x y t := by
  rw [S.resolvent_apply hl, ← inner_conj_symm,
    ← integral_inner (S.integrableOn_integrand hl x) y, ← integral_conj]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  simp only [ContractionSemigroup.integrand, orbitPairing, inner_smul_right, map_mul,
    inner_conj_symm, Complex.conj_ofReal, ← Complex.exp_conj, map_neg]

end SquaredResolvent

/-! ### The symbol `z ↦ (z + λ)⁻¹` -/

section InvSymbol

variable {lam : ℂ}

theorem add_ne_zero_of_mem_Cplus (hl : 0 < lam.re) {z : ℂ} (hz : z ∈ Cplus) : z + lam ≠ 0 := by
  intro h
  have h1 := congrArg Complex.re h
  have h2 : 0 < z.re := hz
  simp only [Complex.add_re, Complex.zero_re] at h1
  linarith

theorem hasDerivAt_inv_add {z : ℂ} (hz : z + lam ≠ 0) :
    HasDerivAt (fun w => (w + lam)⁻¹) (-((z + lam) ^ 2)⁻¹) z := by
  have h := ((hasDerivAt_id z).add_const lam).inv hz
  have e : -1 / (id z + lam) ^ 2 = -((z + lam) ^ 2)⁻¹ := by simp [neg_div]
  rw [e] at h
  exact h

theorem deriv_inv_add {z : ℂ} (hz : z + lam ≠ 0) :
    deriv (fun w => (w + lam)⁻¹) z = -((z + lam) ^ 2)⁻¹ :=
  (hasDerivAt_inv_add hz).deriv

theorem norm_inv_add_le (hl : 0 < lam.re) {z : ℂ} (hz : 0 ≤ z.re) :
    ‖(z + lam)⁻¹‖ ≤ (z.re + lam.re)⁻¹ := by
  have hpos : 0 < z.re + lam.re := by linarith
  rw [norm_inv]
  refine inv_anti₀ hpos ?_
  simpa using Complex.re_le_norm (z + lam)

theorem norm_inv_add_sq_le (hl : 0 < lam.re) {z : ℂ} (hz : 0 ≤ z.re) :
    ‖((z + lam) ^ 2)⁻¹‖ ≤ ((z.re + lam.re) ^ 2)⁻¹ := by
  have hpos : 0 < z.re + lam.re := by linarith
  rw [norm_inv, norm_pow]
  refine inv_anti₀ (by positivity) (pow_le_pow_left₀ hpos.le ?_ 2)
  simpa using Complex.re_le_norm (z + lam)

theorem norm_deriv_inv_add_le (hl : 0 < lam.re) {α : ℝ} (hα : 0 < α) (β : ℝ) :
    ‖deriv (fun z => (z + lam)⁻¹) ((α : ℂ) + (β : ℂ) * Complex.I)‖ ≤ ((α + lam.re) ^ 2)⁻¹ := by
  rw [deriv_inv_add (add_ne_zero_of_mem_Cplus hl (mem_Cplus_of_pos hα)), norm_neg]
  simpa using norm_inv_add_sq_le hl (z := (α : ℂ) + (β : ℂ) * Complex.I) (by simp [hα.le])

/-- The column supremum of `(z + λ)⁻¹` is `(α + Re λ)⁻²`, attained at `β = -Im λ`. -/
theorem colSup_inv_add (hl : 0 < lam.re) {α : ℝ} (hα : 0 < α) :
    colSup (fun z => (z + lam)⁻¹) α = ((α + lam.re) ^ 2)⁻¹ := by
  apply le_antisymm (ciSup_le (norm_deriv_inv_add_le hl hα))
  refine le_ciSup_of_le ⟨_, by rintro _ ⟨β, rfl⟩; exact norm_deriv_inv_add_le hl hα β⟩
    (-lam.im) (le_of_eq ?_)
  rw [deriv_inv_add (add_ne_zero_of_mem_Cplus hl (mem_Cplus_of_pos hα)), norm_neg]
  have e : (α : ℂ) + ((-lam.im : ℝ) : ℂ) * Complex.I + lam = ((α + lam.re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp
  rw [e, norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by linarith)]

theorem integrableOn_inv_add_sq {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun α : ℝ => ((α + a) ^ 2)⁻¹) (Ioi 0) := by
  refine integrableOn_Ioi_deriv_of_nonneg' (g := fun α => -(α + a)⁻¹) (l := 0)
    (fun α hα => ?_) (fun α _ => by positivity) ?_
  · have hα' : α + a ≠ 0 := by
      have : (0 : ℝ) ≤ α := hα
      linarith
    have h := (((hasDerivAt_id α).add_const a).inv hα').neg
    have e : -(-1 / (id α + a) ^ 2) = ((α + a) ^ 2)⁻¹ := by simp [neg_div]
    rw [e] at h
    exact h
  · simpa [Function.comp_def] using
      (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop a tendsto_id)).neg

/-- `(z + λ)⁻¹` belongs to the analytic Besov algebra for `Re λ > 0`. -/
theorem memBesov_inv_add (hl : 0 < lam.re) : MemBesov (fun z => (z + lam)⁻¹) where
  diff := fun z hz =>
    (hasDerivAt_inv_add (add_ne_zero_of_mem_Cplus hl hz)).differentiableAt.differentiableWithinAt
  bddSup := ⟨lam.re⁻¹, by
    rintro _ ⟨z, rfl⟩
    have hz : 0 < (z : ℂ).re := z.2
    exact (norm_inv_add_le hl hz.le).trans (inv_anti₀ hl (by linarith))⟩
  bddCol := fun α hα => ⟨((α + lam.re) ^ 2)⁻¹, by
    rintro _ ⟨β, rfl⟩
    exact norm_deriv_inv_add_le hl hα β⟩
  integ := (integrableOn_inv_add_sq hl).congr_fun
    (fun α hα => (colSup_inv_add hl hα).symm) measurableSet_Ioi

/-- `‖(z + λ)⁻¹‖_{B₀} = (Re λ)⁻¹`. -/
theorem b0Seminorm_inv_add (hl : 0 < lam.re) :
    b0Seminorm (fun z => (z + lam)⁻¹) = lam.re⁻¹ := by
  rw [b0Seminorm, setIntegral_congr_fun measurableSet_Ioi (fun α hα => colSup_inv_add hl hα)]
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (f := fun α : ℝ => -(α + lam.re)⁻¹)
    (f' := fun α => ((α + lam.re) ^ 2)⁻¹) (a := 0) (m := 0) (fun α hα => ?_)
    (integrableOn_inv_add_sq hl) ?_
  · rw [h]; simp
  · have hα' : α + lam.re ≠ 0 := by
      have : (0 : ℝ) ≤ α := hα
      linarith
    have h := (((hasDerivAt_id α).add_const lam.re).inv hα').neg
    have e : -(-1 / (id α + lam.re) ^ 2) = ((α + lam.re) ^ 2)⁻¹ := by simp [neg_div]
    rw [e] at h
    exact h
  · simpa [Function.comp_def] using
      (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop lam.re tendsto_id)).neg

theorem valueAtInfinity_inv_add (hl : 0 < lam.re) :
    valueAtInfinity (fun z => (z + lam)⁻¹) = 0 := by
  refine tendsto_nhds_unique (tendsto_valueAtInfinity (memBesov_inv_add hl)) ?_
  have hb : Tendsto (fun t : ℝ => (t + lam.re)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop lam.re tendsto_id)
  refine squeeze_zero_norm' ?_ hb
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  simpa using norm_inv_add_le hl (z := (t : ℂ)) (by simpa using ht)

end InvSymbol

/-! ### The rational reproducing formula -/

section Reproducing

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (S : ContractionSemigroup H)

theorem integrable_inv_sq_add_I {c : ℂ} (hc : 0 < c.re) :
    Integrable (fun u : ℝ => ((c + (u : ℂ) * Complex.I) ^ 2)⁻¹) :=
  (integrable_inv_sq_add_mul_I hc (κ := 1) one_ne_zero).congr
    (ae_of_all _ fun u => by simp)

/-- Inner (`β`) integral for the symbol `(z + λ)⁻¹`, computed by Fubini in `(β, t)` and the
Fourier integral `integral_cexp_mul_inv_sq`. -/
theorem inner_integral_inv_add {lam : ℂ} (hl : 0 < lam.re) {α : ℝ} (hα : 0 < α) (x y : H) :
    ∫ β : ℝ, (α : ℂ) * conj (deriv (fun z => (z + lam)⁻¹) ((α : ℂ) + ((-β : ℝ) : ℂ) * Complex.I)) *
        ⟪S.resolvent ((α : ℂ) + (β : ℂ) * Complex.I)
          (S.resolvent ((α : ℂ) + (β : ℂ) * Complex.I) x), y⟫_ℂ =
      -(α : ℂ) * (2 * Real.pi) * ∫ t in Ioi (0 : ℝ),
        (t : ℂ) ^ 2 * Complex.exp (-((2 * (α : ℂ) + conj lam) * t)) * orbitPairing S x y t := by
  set c : ℂ := (α : ℂ) + conj lam with hc_def
  have hc : 0 < c.re := by simp [hc_def]; linarith
  set F : ℝ → ℝ → ℂ := fun β t => ((c + (β : ℂ) * Complex.I) ^ 2)⁻¹ *
    ((t : ℂ) * Complex.exp (-(((α : ℂ) - (β : ℂ) * Complex.I) * t)) * orbitPairing S x y t)
    with hF
  -- pointwise rewriting of the integrand
  have hpt : ∀ β : ℝ, (α : ℂ) *
      conj (deriv (fun z => (z + lam)⁻¹) ((α : ℂ) + ((-β : ℝ) : ℂ) * Complex.I)) *
        ⟪S.resolvent ((α : ℂ) + (β : ℂ) * Complex.I)
          (S.resolvent ((α : ℂ) + (β : ℂ) * Complex.I) x), y⟫_ℂ =
      -(α : ℂ) * ∫ t in Ioi (0 : ℝ), F β t := by
    intro β
    have hmem : (α : ℂ) + ((-β : ℝ) : ℂ) * Complex.I ∈ Cplus := mem_Cplus_of_pos hα
    rw [deriv_inv_add (add_ne_zero_of_mem_Cplus hl hmem),
      inner_resolvent_resolvent_eq_integral S (by simpa using hα), ← integral_const_mul,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    have e1 : conj ((α : ℂ) + (β : ℂ) * Complex.I) = (α : ℂ) - (β : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    have e2 : conj (-(((α : ℂ) + ((-β : ℝ) : ℂ) * Complex.I + lam) ^ 2)⁻¹) =
        -((c + (β : ℂ) * Complex.I) ^ 2)⁻¹ := by
      rw [map_neg, map_inv₀, map_pow]
      congr 3
      apply Complex.ext
      · simp [hc_def]
      · simp [hc_def]; ring
    rw [e1, e2, hF]
    ring
  -- integrability on the product
  have hcontF : Continuous (Function.uncurry F) := by
    have h1 : Continuous fun p : ℝ × ℝ => ((c + (p.1 : ℂ) * Complex.I) ^ 2)⁻¹ :=
      Continuous.inv₀ (by fun_prop) fun p => pow_ne_zero 2 (add_mul_I_ne_zero hc p.1)
    have h3 : Continuous fun p : ℝ × ℝ => orbitPairing S x y p.2 :=
      (continuous_orbitPairing S x y).comp continuous_snd
    have h2 : Continuous fun p : ℝ × ℝ =>
        (p.2 : ℂ) * Complex.exp (-(((α : ℂ) - (p.1 : ℂ) * Complex.I) * p.2)) := by fun_prop
    exact h1.mul (h2.mul h3)
  have hFint : Integrable (Function.uncurry F) (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have hg : Integrable (fun t : ℝ => |t| * Real.exp (-(α * t)) * (‖x‖ * ‖y‖))
        (volume.restrict (Ioi (0 : ℝ))) := by
      have h0 : IntegrableOn (fun t : ℝ => t * Real.exp (-(α * t)) * (‖x‖ * ‖y‖)) (Ioi 0) :=
        (integrableOn_mul_exp_neg hα).mul_const _
      refine h0.congr_fun (fun t ht => ?_) measurableSet_Ioi
      simp [abs_of_pos (mem_Ioi.1 ht)]
    have hdom := Integrable.mul_prod (integrable_inv_sq_add_I hc).norm hg
    refine hdom.mono' hcontF.aestronglyMeasurable (ae_of_all _ fun p => ?_)
    simp only [Function.uncurry, hF, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hexp : ‖Complex.exp (-(((α : ℂ) - (p.1 : ℂ) * Complex.I) * p.2))‖ =
        Real.exp (-(α * p.2)) := by
      rw [Complex.norm_exp]; simp
    rw [hexp]
    have := norm_orbitPairing_le S x y p.2
    gcongr
  -- the inner `β`-integral for fixed `t > 0`
  have hβ : ∀ t ∈ Ioi (0 : ℝ), ∫ β : ℝ, F β t =
      2 * Real.pi * ((t : ℂ) ^ 2 * Complex.exp (-((2 * (α : ℂ) + conj lam) * t)) *
        orbitPairing S x y t) := by
    intro t ht
    have e : ∀ β : ℝ, F β t = ((t : ℂ) * Complex.exp (-((α : ℂ) * t)) * orbitPairing S x y t) *
        (Complex.exp ((β : ℂ) * t * Complex.I) * ((c + (β : ℂ) * Complex.I) ^ 2)⁻¹) := by
      intro β
      have : Complex.exp (-(((α : ℂ) - (β : ℂ) * Complex.I) * t)) =
          Complex.exp (-((α : ℂ) * t)) * Complex.exp ((β : ℂ) * t * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; ring
      rw [hF]; simp only; rw [this]; ring
    simp_rw [e]
    rw [integral_const_mul, integral_cexp_mul_inv_sq hc ht]
    have : Complex.exp (-((α : ℂ) * t)) * Complex.exp (-(c * t)) =
        Complex.exp (-((2 * (α : ℂ) + conj lam) * t)) := by
      rw [← Complex.exp_add]; congr 1; rw [hc_def]; ring
    rw [← this]
    ring
  calc ∫ β : ℝ, (α : ℂ) * conj (deriv (fun z => (z + lam)⁻¹)
          ((α : ℂ) + ((-β : ℝ) : ℂ) * Complex.I)) *
        ⟪S.resolvent ((α : ℂ) + (β : ℂ) * Complex.I)
          (S.resolvent ((α : ℂ) + (β : ℂ) * Complex.I) x), y⟫_ℂ
      = ∫ β : ℝ, -(α : ℂ) * ∫ t in Ioi (0 : ℝ), F β t := integral_congr_ae (ae_of_all _ hpt)
    _ = -(α : ℂ) * ∫ β : ℝ, ∫ t in Ioi (0 : ℝ), F β t := integral_const_mul _ _
    _ = -(α : ℂ) * ∫ t in Ioi (0 : ℝ), ∫ β : ℝ, F β t := by rw [integral_integral_swap hFint]
    _ = -(α : ℂ) * ∫ t in Ioi (0 : ℝ), 2 * Real.pi * ((t : ℂ) ^ 2 *
          Complex.exp (-((2 * (α : ℂ) + conj lam) * t)) * orbitPairing S x y t) := by
        rw [setIntegral_congr_fun measurableSet_Ioi hβ]
    _ = _ := by rw [integral_const_mul]; ring

/-- The Besov double integral of `(z + λ)⁻¹` equals `-(π/2) ⟪R(λ) x, y⟫`. -/
theorem besov_double_integral_inv_add {lam : ℂ} (hl : 0 < lam.re) (x y : H) :
    ∫ α in Ioi (0 : ℝ), ∫ β : ℝ, (α : ℂ) *
        conj (deriv (fun z => (z + lam)⁻¹) ((α : ℂ) + ((-β : ℝ) : ℂ) * Complex.I)) *
        ⟪S.resolvent ((α : ℂ) + (β : ℂ) * Complex.I)
          (S.resolvent ((α : ℂ) + (β : ℂ) * Complex.I) x), y⟫_ℂ =
      -((Real.pi : ℂ) / 2) * ⟪S.resolvent lam x, y⟫_ℂ := by
  set K : ℝ → ℂ := fun t => -(2 * (Real.pi : ℂ)) * (t : ℂ) ^ 2 *
    Complex.exp (-(conj lam * t)) * orbitPairing S x y t with hK
  set G : ℝ → ℝ → ℂ := fun α t => K t * ((α : ℂ) * Complex.exp (-(((2 * t : ℝ) : ℂ) * α)))
    with hG
  have hstep1 : ∀ α ∈ Ioi (0 : ℝ), (∫ β : ℝ, (α : ℂ) *
        conj (deriv (fun z => (z + lam)⁻¹) ((α : ℂ) + ((-β : ℝ) : ℂ) * Complex.I)) *
        ⟪S.resolvent ((α : ℂ) + (β : ℂ) * Complex.I)
          (S.resolvent ((α : ℂ) + (β : ℂ) * Complex.I) x), y⟫_ℂ) = ∫ t in Ioi (0 : ℝ), G α t := by
    intro α hα
    rw [inner_integral_inv_add S hl hα x y, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    have : Complex.exp (-((2 * (α : ℂ) + conj lam) * t)) =
        Complex.exp (-(conj lam * t)) * Complex.exp (-(((2 * t : ℝ) : ℂ) * α)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [this, hG, hK]
    ring
  have hnormK : ∀ t : ℝ, 0 < t → ‖K t‖ = 2 * Real.pi * t ^ 2 * Real.exp (-(lam.re * t)) *
      ‖orbitPairing S x y t‖ := by
    intro t ht
    simp only [hK, norm_mul, norm_neg, norm_pow, Complex.norm_real, norm_cexp_neg_mul_ofReal,
      Complex.conj_re, Real.norm_of_nonneg ht.le]
    norm_num [Real.norm_of_nonneg Real.pi_pos.le]
  have hinner : ∀ t ∈ Ioi (0 : ℝ), ∫ α in Ioi (0 : ℝ), G α t = K t / (2 * t) ^ 2 := by
    intro t ht
    have ht' : 0 < ((((2 * t : ℝ)) : ℂ)).re := by simpa using ht
    simp only [hG]
    rw [integral_const_mul, integral_mul_cexp_neg ht']
    push_cast
    ring
  have hinnerNorm : ∀ t ∈ Ioi (0 : ℝ), ∫ α in Ioi (0 : ℝ), ‖G α t‖ = ‖K t‖ / (2 * t) ^ 2 := by
    intro t ht
    have ht0 : 0 < t := ht
    have e : ∀ α ∈ Ioi (0 : ℝ), ‖G α t‖ = ‖K t‖ * (α * Real.exp (-((2 * t) * α))) := by
      intro α hα
      simp only [hG, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hα),
        norm_cexp_neg_mul_ofReal, Complex.ofReal_re]
    rw [setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul,
      integral_mul_exp_neg (by linarith)]
    ring
  have hcontG : Continuous (Function.uncurry G) := by
    have h3 : Continuous fun p : ℝ × ℝ => orbitPairing S x y p.2 :=
      (continuous_orbitPairing S x y).comp continuous_snd
    simp only [Function.uncurry_def, hG, hK]
    fun_prop
  have hGint : Integrable (Function.uncurry G)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    rw [integrable_prod_iff' hcontG.aestronglyMeasurable]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht' : 0 < ((((2 * t : ℝ)) : ℂ)).re := by simpa using ht
      exact (integrableOn_mul_cexp_neg ht').const_mul (K t)
    · have hdom : Integrable (fun t : ℝ => Real.pi / 2 * Real.exp (-(lam.re * t)) *
          ‖orbitPairing S x y t‖) (volume.restrict (Ioi (0 : ℝ))) := by
        refine Integrable.mono' (((exp_neg_integrableOn_Ioi 0 hl).const_mul (Real.pi / 2)).mul_const
          (‖x‖ * ‖y‖)) (Continuous.aestronglyMeasurable (by
            have := (continuous_orbitPairing S x y).norm
            fun_prop)) (ae_of_all _ fun t => ?_)
        rw [Real.norm_of_nonneg (by positivity)]
        have := norm_orbitPairing_le S x y t
        simp only [neg_mul]
        gcongr
      refine hdom.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      simp only [Function.uncurry_apply_pair]
      rw [hinnerNorm t ht, hnormK t ht]
      have : t ≠ 0 := ne_of_gt ht
      field_simp
  calc ∫ α in Ioi (0 : ℝ), ∫ β : ℝ, (α : ℂ) *
        conj (deriv (fun z => (z + lam)⁻¹) ((α : ℂ) + ((-β : ℝ) : ℂ) * Complex.I)) *
        ⟪S.resolvent ((α : ℂ) + (β : ℂ) * Complex.I)
          (S.resolvent ((α : ℂ) + (β : ℂ) * Complex.I) x), y⟫_ℂ
      = ∫ α in Ioi (0 : ℝ), ∫ t in Ioi (0 : ℝ), G α t := setIntegral_congr_fun measurableSet_Ioi hstep1
    _ = ∫ t in Ioi (0 : ℝ), ∫ α in Ioi (0 : ℝ), G α t := integral_integral_swap hGint
    _ = ∫ t in Ioi (0 : ℝ), K t / (2 * t) ^ 2 := setIntegral_congr_fun measurableSet_Ioi hinner
    _ = ∫ t in Ioi (0 : ℝ), -((Real.pi : ℂ) / 2) *
          (Complex.exp (-(conj lam * t)) * orbitPairing S x y t) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
        have : (t : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt (mem_Ioi.1 ht))
        simp only [hK]
        field_simp
    _ = _ := by rw [integral_const_mul, inner_resolvent_eq_integral S hl]

/-- **Rational reproducing formula for the Besov calculus.** For a `C₀` contraction semigroup on a
Hilbert space with generator `A` (so `B = -A`) and `Re λ > 0`, the Besov calculus of
`besovGenerator S` maps `z ↦ (z + λ)⁻¹` to the resolvent: `(λ + B)⁻¹ = R(λ)`. -/
theorem bCalculus_besovGenerator_inv_add {lam : ℂ} (hl : 0 < lam.re) :
    (besovGenerator S).bCalculus (fun z => (z + lam)⁻¹) = S.resolvent lam := by
  ext x
  refine ext_inner_right ℂ fun y => ?_
  rw [inner_bCalculus_besovGenerator S (memBesov_inv_add hl), valueAtInfinity_inv_add hl,
    map_zero, zero_mul, zero_sub, besov_double_integral_inv_add S hl x y]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp

end Reproducing

/-! ### Linearity on Besov symbols and partial fractions -/

section Linearity

/-- On `Re z = α > 0` the column supremum may be computed over rational ordinates, so it is a
measurable function of `α` on `(0, ∞)`. -/
theorem colSup_eq_iSup_rat {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f Cplus)
    (hb : ∀ α : ℝ, 0 < α →
      BddAbove (Set.range fun β : ℝ => ‖deriv f ((α : ℂ) + (β : ℂ) * Complex.I)‖))
    {α : ℝ} (hα : 0 < α) :
    colSup f α = ⨆ q : ℚ, ‖deriv f ((α : ℂ) + ((q : ℝ) : ℂ) * Complex.I)‖ := by
  have hbdd := hb α hα
  have hbddQ : BddAbove (range fun q : ℚ => ‖deriv f ((α : ℂ) + ((q : ℝ) : ℂ) * Complex.I)‖) := by
    obtain ⟨B, hB⟩ := hbdd
    exact ⟨B, by rintro _ ⟨q, rfl⟩; exact hB ⟨(q : ℝ), rfl⟩⟩
  apply le_antisymm
  · refine ciSup_le fun β => ?_
    have hcont : Continuous fun β : ℝ => ‖deriv f ((α : ℂ) + (β : ℂ) * Complex.I)‖ := by
      have hc : ContinuousOn (deriv f) Cplus :=
        ((hd.analyticOnNhd isOpen_Cplus).deriv).continuousOn
      exact (hc.comp_continuous (by fun_prop) fun β => mem_Cplus_of_pos hα).norm
    have hclosed : IsClosed {β : ℝ | ‖deriv f ((α : ℂ) + (β : ℂ) * Complex.I)‖ ≤
        ⨆ q : ℚ, ‖deriv f ((α : ℂ) + ((q : ℝ) : ℂ) * Complex.I)‖} :=
      isClosed_le hcont continuous_const
    have hsub : range (Rat.cast : ℚ → ℝ) ⊆ {β : ℝ | ‖deriv f ((α : ℂ) + (β : ℂ) * Complex.I)‖ ≤
        ⨆ q : ℚ, ‖deriv f ((α : ℂ) + ((q : ℝ) : ℂ) * Complex.I)‖} := by
      rintro _ ⟨q, rfl⟩
      exact le_ciSup hbddQ q
    have hβ : β ∈ closure (range (Rat.cast : ℚ → ℝ)) := by
      rw [Rat.denseRange_cast.closure_eq]; exact mem_univ β
    exact hclosed.closure_subset_iff.2 hsub hβ
  · exact ciSup_le fun q => le_ciSup hbdd (q : ℝ)

theorem aestronglyMeasurable_colSup {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f Cplus)
    (hb : ∀ α : ℝ, 0 < α →
      BddAbove (Set.range fun β : ℝ => ‖deriv f ((α : ℂ) + (β : ℂ) * Complex.I)‖)) :
    AEStronglyMeasurable (colSup f) (volume.restrict (Ioi (0 : ℝ))) := by
  have hm : Measurable fun α : ℝ => ⨆ q : ℚ, ‖deriv f ((α : ℂ) + ((q : ℝ) : ℂ) * Complex.I)‖ :=
    Measurable.iSup fun q =>
      ((measurable_deriv f).comp (by fun_prop : Measurable fun α : ℝ =>
        (α : ℂ) + ((q : ℝ) : ℂ) * Complex.I)).norm
  refine hm.aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with α hα
  exact (colSup_eq_iSup_rat hd hb hα).symm

theorem deriv_add_of_mem {f g : ℂ → ℂ} (hf : MemBesov f) (hg : MemBesov g) {z : ℂ}
    (hz : z ∈ Cplus) : deriv (fun w => f w + g w) z = deriv f z + deriv g z :=
  deriv_add (hf.diff.differentiableAt (isOpen_Cplus.mem_nhds hz))
    (hg.diff.differentiableAt (isOpen_Cplus.mem_nhds hz))

theorem deriv_const_mul_of_mem {f : ℂ → ℂ} (hf : MemBesov f) (c : ℂ) {z : ℂ}
    (hz : z ∈ Cplus) : deriv (fun w => c * f w) z = c * deriv f z :=
  deriv_const_mul c (hf.diff.differentiableAt (isOpen_Cplus.mem_nhds hz))

/-- The analytic Besov class is closed under addition. -/
theorem memBesov_add {f g : ℂ → ℂ} (hf : MemBesov f) (hg : MemBesov g) :
    MemBesov (fun z => f z + g z) := by
  have hcol : ∀ α : ℝ, 0 < α → ∀ β : ℝ,
      ‖deriv (fun w => f w + g w) ((α : ℂ) + (β : ℂ) * Complex.I)‖ ≤ colSup f α + colSup g α := by
    intro α hα β
    rw [deriv_add_of_mem hf hg (mem_Cplus_of_pos hα)]
    exact (norm_add_le _ _).trans (add_le_add (norm_deriv_le_colSup hf hα β)
      (norm_deriv_le_colSup hg hα β))
  have hbc : ∀ α : ℝ, 0 < α → BddAbove (Set.range fun β : ℝ =>
      ‖deriv (fun w => f w + g w) ((α : ℂ) + (β : ℂ) * Complex.I)‖) := fun α hα =>
    ⟨_, by rintro _ ⟨β, rfl⟩; exact hcol α hα β⟩
  have hd : DifferentiableOn ℂ (fun z => f z + g z) Cplus := hf.diff.add hg.diff
  refine ⟨hd, ?_, hbc, ?_⟩
  · obtain ⟨A, hA⟩ := hf.bddSup
    obtain ⟨B, hB⟩ := hg.bddSup
    exact ⟨A + B, by
      rintro _ ⟨z, rfl⟩
      exact (norm_add_le _ _).trans (add_le_add (hA ⟨z, rfl⟩) (hB ⟨z, rfl⟩))⟩
  · refine Integrable.mono' (hf.integ.add hg.integ) (aestronglyMeasurable_colSup hd hbc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with α hα
    rw [Real.norm_of_nonneg (colSup_nonneg _ _)]
    exact ciSup_le (hcol α hα)

/-- The analytic Besov class is closed under multiplication by constants. -/
theorem memBesov_const_mul {f : ℂ → ℂ} (hf : MemBesov f) (c : ℂ) :
    MemBesov (fun z => c * f z) := by
  have hcol : ∀ α : ℝ, 0 < α → ∀ β : ℝ,
      ‖deriv (fun w => c * f w) ((α : ℂ) + (β : ℂ) * Complex.I)‖ ≤ ‖c‖ * colSup f α := by
    intro α hα β
    rw [deriv_const_mul_of_mem hf c (mem_Cplus_of_pos hα), norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_deriv_le_colSup hf hα β) (norm_nonneg c)
  have hbc : ∀ α : ℝ, 0 < α → BddAbove (Set.range fun β : ℝ =>
      ‖deriv (fun w => c * f w) ((α : ℂ) + (β : ℂ) * Complex.I)‖) := fun α hα =>
    ⟨_, by rintro _ ⟨β, rfl⟩; exact hcol α hα β⟩
  have hd : DifferentiableOn ℂ (fun z => c * f z) Cplus := (differentiableOn_const c).mul hf.diff
  refine ⟨hd, ?_, hbc, ?_⟩
  · obtain ⟨A, hA⟩ := hf.bddSup
    exact ⟨‖c‖ * A, by
      rintro _ ⟨z, rfl⟩
      show ‖c * f z‖ ≤ ‖c‖ * A
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hA ⟨z, rfl⟩) (norm_nonneg c)⟩
  · refine Integrable.mono' (hf.integ.const_mul ‖c‖) (aestronglyMeasurable_colSup hd hbc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with α hα
    rw [Real.norm_of_nonneg (colSup_nonneg _ _)]
    exact ciSup_le (hcol α hα)

theorem valueAtInfinity_add {f g : ℂ → ℂ} (hf : MemBesov f) (hg : MemBesov g) :
    valueAtInfinity (fun z => f z + g z) = valueAtInfinity f + valueAtInfinity g :=
  tendsto_nhds_unique (tendsto_valueAtInfinity (memBesov_add hf hg))
    ((tendsto_valueAtInfinity hf).add (tendsto_valueAtInfinity hg))

theorem valueAtInfinity_const_mul {f : ℂ → ℂ} (hf : MemBesov f) (c : ℂ) :
    valueAtInfinity (fun z => c * f z) = c * valueAtInfinity f :=
  tendsto_nhds_unique (tendsto_valueAtInfinity (memBesov_const_mul hf c))
    ((tendsto_valueAtInfinity hf).const_mul c)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (S : ContractionSemigroup H)

theorem ae_besovMeasure_pos : ∀ᵐ p ∂(besovMeasure : Measure (ℝ × ℝ)), 0 < p.1 := by
  rw [besovMeasure_eq]
  exact (ae_restrict_mem (measurableSet_Ioi.prod MeasurableSet.univ)).mono fun p hp => hp.1

theorem besovPairing_add {f g : ℂ → ℂ} (hf : MemBesov f) (hg : MemBesov g) (x y : H) :
    besovPairing S (fun z => f z + g z) x y = besovPairing S f x y + besovPairing S g x y := by
  unfold besovPairing
  rw [← integral_add (integrable_besovIntegrand S x y hf) (integrable_besovIntegrand S x y hg)]
  refine integral_congr_ae ?_
  filter_upwards [ae_besovMeasure_pos] with p hp
  simp only [besovIntegrand]
  rw [deriv_add_of_mem hf hg (mem_Cplus_of_pos hp), map_add]
  ring

omit [CompleteSpace H] in
theorem besovPairing_const_mul {f : ℂ → ℂ} (hf : MemBesov f) (c : ℂ) (x y : H) :
    besovPairing S (fun z => c * f z) x y = conj c * besovPairing S f x y := by
  unfold besovPairing
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [ae_besovMeasure_pos] with p hp
  simp only [besovIntegrand]
  rw [deriv_const_mul_of_mem hf c (mem_Cplus_of_pos hp), map_mul]
  ring

/-- Additivity of the Besov calculus on Besov symbols. -/
theorem bCalculus_besovGenerator_add {f g : ℂ → ℂ} (hf : MemBesov f) (hg : MemBesov g) :
    (besovGenerator S).bCalculus (fun z => f z + g z) =
      (besovGenerator S).bCalculus f + (besovGenerator S).bCalculus g := by
  ext x
  refine ext_inner_right ℂ fun y => ?_
  change _ = ⟪(besovGenerator S).bCalculus f x + (besovGenerator S).bCalculus g x, y⟫_ℂ
  rw [inner_add_left]
  simp only [HilbertBesovGenerator.bCalculus_inner,
    besovGenerator_form_of_memBesov S (memBesov_add hf hg), besovGenerator_form_of_memBesov S hf,
    besovGenerator_form_of_memBesov S hg, besovForm_apply, besovFormFun,
    valueAtInfinity_add hf hg, besovPairing_add S hf hg, map_add]
  ring

/-- Homogeneity of the Besov calculus on Besov symbols. -/
theorem bCalculus_besovGenerator_const_mul {f : ℂ → ℂ} (hf : MemBesov f) (c : ℂ) :
    (besovGenerator S).bCalculus (fun z => c * f z) = c • (besovGenerator S).bCalculus f := by
  ext x
  refine ext_inner_right ℂ fun y => ?_
  change _ = ⟪c • (besovGenerator S).bCalculus f x, y⟫_ℂ
  rw [inner_smul_left]
  simp only [HilbertBesovGenerator.bCalculus_inner,
    besovGenerator_form_of_memBesov S (memBesov_const_mul hf c),
    besovGenerator_form_of_memBesov S hf, besovForm_apply, besovFormFun,
    valueAtInfinity_const_mul hf c, besovPairing_const_mul S hf c, map_mul]
  ring

/-- Partial fractions `c₀ + ∑_j c_j (z + λ_j)⁻¹` with `Re λ_j > 0` are Besov symbols. -/
theorem memBesov_simpleRational {ι : Type*} (c₀ : ℂ) (J : Finset ι) (c lam : ι → ℂ)
    (hlam : ∀ j ∈ J, 0 < (lam j).re) :
    MemBesov (fun z => c₀ + ∑ j ∈ J, c j * (z + lam j)⁻¹) := by
  classical
  induction J using Finset.induction_on with
  | empty => simpa using MemBesov_const c₀
  | insert a s ha ih =>
    have e : (fun z => c₀ + ∑ j ∈ insert a s, c j * (z + lam j)⁻¹) =
        fun z => (c₀ + ∑ j ∈ s, c j * (z + lam j)⁻¹) + c a * (z + lam a)⁻¹ := by
      funext z; rw [Finset.sum_insert ha]; ring
    rw [e]
    exact memBesov_add (ih fun j hj => hlam j (Finset.mem_insert_of_mem hj))
      (memBesov_const_mul (memBesov_inv_add (hlam a (Finset.mem_insert_self a s))) (c a))

/-- **Rational reproducing formula, partial-fraction form.** For `r(z) = c₀ + ∑_j c_j (z + λ_j)⁻¹`
with `Re λ_j > 0`, the Besov calculus of `besovGenerator S` gives `r(B) = c₀ + ∑_j c_j R(λ_j)`. -/
theorem bCalculus_besovGenerator_simpleRational {ι : Type*} (c₀ : ℂ) (J : Finset ι)
    (c lam : ι → ℂ) (hlam : ∀ j ∈ J, 0 < (lam j).re) :
    (besovGenerator S).bCalculus (fun z => c₀ + ∑ j ∈ J, c j * (z + lam j)⁻¹) =
      c₀ • (1 : H →L[ℂ] H) + ∑ j ∈ J, c j • S.resolvent (lam j) := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    ext x
    simp only [Finset.sum_empty, add_zero]
    rw [bCalculus_besovGenerator_const S c₀ x]
    simp
  | insert a s ha ih =>
    have hs : ∀ j ∈ s, 0 < (lam j).re := fun j hj => hlam j (Finset.mem_insert_of_mem hj)
    have ha' : 0 < (lam a).re := hlam a (Finset.mem_insert_self a s)
    have e : (fun z => c₀ + ∑ j ∈ insert a s, c j * (z + lam j)⁻¹) =
        fun z => (c₀ + ∑ j ∈ s, c j * (z + lam j)⁻¹) + c a * (z + lam a)⁻¹ := by
      funext z; rw [Finset.sum_insert ha]; ring
    rw [e]
    have h1 := bCalculus_besovGenerator_add S (memBesov_simpleRational c₀ s c lam hs)
      (memBesov_const_mul (memBesov_inv_add ha') (c a))
    have h2 := bCalculus_besovGenerator_const_mul S (memBesov_inv_add ha') (c a)
    rw [h1, h2, ih hs, bCalculus_besovGenerator_inv_add S ha', Finset.sum_insert ha]
    abel

end Linearity

end BesovReproducing

section InfinitePade

open Filter Topology Finset
open scoped NNReal
open OperatorTheoryNotes.ToeplitzBasisConstruction (mult norm_mult_le_variation)
open OperatorTheoryNotes.CogeneratorAndDiagonalPade (padeCoeff padeCoeff_pos padeNum padeRev padeR
  padeRev_zero padeNum_eq_rev padeNum_ratio_eq diagLp diagLp_apply norm_diagLp_le
  diagLp_not_powerBounded diagLp_single tower)
open OperatorTheoryNotes.SmallKreissAndSimilarity (mult_pow mult_congr mult_smul exp_smul_mult)
open OperatorTheoryNotes.DiagonalPadeInstabilityAndHorocycleBarrier

/-! ### Scalar estimates for the reversed Padé numerator near `0` -/

section PadeScalar

theorem factorial_add_le (p : ℕ) :
    ∀ j, j ≤ p → (p + j).factorial ≤ (p - j).factorial * (p * (p + 1)) ^ j
  | 0, _ => by simp
  | j + 1, hj => by
    have ih := factorial_add_le p j (by omega)
    have e1 : p + (j + 1) = (p + j) + 1 := by ring
    have e2 : p - j = (p - (j + 1)) + 1 := by omega
    rw [e1, Nat.factorial_succ]
    rw [e2, Nat.factorial_succ] at ih
    have key : (p + j + 1) * (p - (j + 1) + 1) ≤ p * (p + 1) := by
      obtain ⟨r, rfl⟩ : ∃ r, p = j + 1 + r := ⟨p - (j + 1), by omega⟩
      have : j + 1 + r - (j + 1) = r := by omega
      rw [this]; nlinarith
    calc (p + j + 1) * (p + j).factorial
        ≤ (p + j + 1) * ((p - (j + 1) + 1) * (p - (j + 1)).factorial * (p * (p + 1)) ^ j) :=
          Nat.mul_le_mul_left _ ih
      _ = ((p + j + 1) * (p - (j + 1) + 1)) * (p - (j + 1)).factorial * (p * (p + 1)) ^ j := by
          ring
      _ ≤ (p * (p + 1)) * (p - (j + 1)).factorial * (p * (p + 1)) ^ j := by gcongr
      _ = (p - (j + 1)).factorial * (p * (p + 1)) ^ (j + 1) := by ring

/-- Coefficient bound `c_{p-j} ≤ c_p (p(p+1))^j` for the diagonal Padé numerator. -/
theorem padeCoeff_le (p k : ℕ) (hk : k ≤ p) :
    padeCoeff p k ≤ padeCoeff p p * ((p : ℚ) * (p + 1)) ^ (p - k) := by
  obtain ⟨j, hj, rfl⟩ : ∃ j, j ≤ p ∧ k = p - j := ⟨p - k, by omega, by omega⟩
  have e1 : 2 * p - (p - j) = p + j := by omega
  have e2 : p - (p - j) = j := by omega
  have e3 : 2 * p - p = p := by omega
  unfold padeCoeff
  rw [e1, e2, e3, Nat.sub_self, Nat.factorial_zero]
  have hN : ((p + j).factorial : ℚ) ≤ (p - j).factorial * j.factorial * ((p : ℚ) * (p + 1)) ^ j := by
    have h1 : (1 : ℚ) ≤ j.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero j)
    have h2 : ((p + j).factorial : ℚ) ≤ (p - j).factorial * ((p : ℚ) * (p + 1)) ^ j := by
      exact_mod_cast factorial_add_le p j hj
    have h3 : (0 : ℚ) ≤ (p - j).factorial * ((p : ℚ) * (p + 1)) ^ j := by positivity
    nlinarith
  have hp1 : (0 : ℚ) < (2 * p).factorial := by exact_mod_cast Nat.factorial_pos _
  have hp2 : (0 : ℚ) < p.factorial := by exact_mod_cast Nat.factorial_pos _
  have hp3 : (0 : ℚ) < (p - j).factorial := by exact_mod_cast Nat.factorial_pos _
  have hp4 : (0 : ℚ) < j.factorial := by exact_mod_cast Nat.factorial_pos _
  rw [div_le_iff₀ (by positivity)]
  have e : (p.factorial : ℚ) * p.factorial / ((2 * p).factorial * p.factorial * ((1 : ℕ) : ℚ)) *
      ((p : ℚ) * (p + 1)) ^ j * ((2 * p).factorial * (p - j).factorial * j.factorial) =
      p.factorial * ((p - j).factorial * j.factorial * ((p : ℚ) * (p + 1)) ^ j) := by
    rw [Nat.cast_one, mul_one]
    field_simp
  rw [e]
  nlinarith

theorem sum_pow_le_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) (p : ℕ) :
    ∑ k ∈ range p, x ^ (p - k) ≤ 2 * x := by
  have hb : ∀ k ∈ range p, x ^ (p - k) ≤ x * (1 / 2) ^ (p - 1 - k) := by
    intro k hk
    have hk' : k < p := mem_range.1 hk
    have e : p - k = (p - 1 - k) + 1 := by omega
    rw [e, pow_succ, mul_comm]
    gcongr
  refine (sum_le_sum hb).trans ?_
  rw [← mul_sum, sum_range_reflect (fun k => (1 / 2 : ℝ) ^ k) p]
  have := sum_geometric_two_le p
  nlinarith

/-- `|q_p(w) - c_p| ≤ 2 c_p · p(p+1)|w|` when `p(p+1)|w| ≤ 1/2`, where `q_p = padeRev p`. -/
theorem norm_padeRev_sub_le (p : ℕ) {w : ℂ} (hw : (p : ℝ) * (p + 1) * ‖w‖ ≤ 1 / 2) :
    ‖padeRev p w - ((padeCoeff p p : ℚ) : ℂ)‖ ≤
      2 * (padeCoeff p p : ℝ) * ((p : ℝ) * (p + 1) * ‖w‖) := by
  set x : ℝ := (p : ℝ) * (p + 1) * ‖w‖ with hx
  have hx0 : 0 ≤ x := by positivity
  have e : padeRev p w - ((padeCoeff p p : ℚ) : ℂ) =
      ∑ k ∈ range p, ((padeCoeff p k : ℚ) : ℂ) * w ^ (p - k) := by
    unfold OperatorTheoryNotes.CogeneratorAndDiagonalPade.padeRev
    rw [sum_range_succ, Nat.sub_self, pow_zero, mul_one, add_sub_cancel_right]
  rw [e]
  have hterm : ∀ k ∈ range p, ‖((padeCoeff p k : ℚ) : ℂ) * w ^ (p - k)‖ ≤
      (padeCoeff p p : ℝ) * x ^ (p - k) := by
    intro k hk
    have hk' : k ≤ p := le_of_lt (mem_range.1 hk)
    have hc : ((padeCoeff p k : ℚ) : ℝ) ≤ (padeCoeff p p : ℝ) * ((p : ℝ) * (p + 1)) ^ (p - k) := by
      exact_mod_cast padeCoeff_le p k hk'
    rw [norm_mul, norm_pow]
    have hn : ‖((padeCoeff p k : ℚ) : ℂ)‖ = ((padeCoeff p k : ℚ) : ℝ) := by
      rw [show ((padeCoeff p k : ℚ) : ℂ) = (((padeCoeff p k : ℚ) : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg (by exact_mod_cast (padeCoeff_pos p k).le)]
    rw [hn, hx, mul_pow, ← mul_assoc]
    gcongr
  refine (norm_sum_le _ _).trans ((sum_le_sum hterm).trans ?_)
  rw [← mul_sum]
  have hcp : (0 : ℝ) ≤ (padeCoeff p p : ℝ) := by exact_mod_cast (padeCoeff_pos p p).le
  have := sum_pow_le_two_mul hx0 hw p
  nlinarith

/-- **Quantitative stability of `R_p` near `0`.** If `p(p+1)|u| ≤ 1/4`, then the denominator
`q_p(-u)` does not vanish and `|R_p(u) - 1| ≤ 8 p(p+1)|u|`. -/
theorem norm_padeR_sub_one_le (p : ℕ) {u : ℂ} (hu : (p : ℝ) * (p + 1) * ‖u‖ ≤ 1 / 4) :
    padeRev p (-u) ≠ 0 ∧ ‖padeR p u - 1‖ ≤ 8 * ((p : ℝ) * (p + 1) * ‖u‖) := by
  set x : ℝ := (p : ℝ) * (p + 1) * ‖u‖ with hx
  have hx0 : 0 ≤ x := by positivity
  set cp : ℂ := ((padeCoeff p p : ℚ) : ℂ) with hcp_def
  have hcpr : (0 : ℝ) < (padeCoeff p p : ℝ) := by exact_mod_cast padeCoeff_pos p p
  have hncp : ‖cp‖ = (padeCoeff p p : ℝ) := by
    rw [hcp_def, show ((padeCoeff p p : ℚ) : ℂ) = (((padeCoeff p p : ℚ) : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg hcpr.le]
  have h1 := norm_padeRev_sub_le p (w := u) (by linarith)
  have h2 := norm_padeRev_sub_le p (w := -u) (by rw [norm_neg]; linarith)
  rw [norm_neg] at h2
  have hlow : (padeCoeff p p : ℝ) / 2 ≤ ‖padeRev p (-u)‖ := by
    have := norm_sub_norm_le cp (cp - padeRev p (-u))
    rw [sub_sub_cancel, norm_sub_rev] at this
    nlinarith
  have hne : padeRev p (-u) ≠ 0 := by
    intro h; rw [h, norm_zero] at hlow; linarith
  refine ⟨hne, ?_⟩
  have hpos : 0 < ‖padeRev p (-u)‖ := norm_pos_iff.2 hne
  have e : padeR p u - 1 = (padeRev p u - padeRev p (-u)) / padeRev p (-u) := by
    unfold OperatorTheoryNotes.CogeneratorAndDiagonalPade.padeR
    field_simp
  rw [e, norm_div, div_le_iff₀ hpos]
  have hnum : ‖padeRev p u - padeRev p (-u)‖ ≤ 4 * (padeCoeff p p : ℝ) * x := by
    have := norm_sub_le (padeRev p u - cp) (padeRev p (-u) - cp)
    rw [sub_sub_sub_cancel_right] at this
    linarith
  nlinarith

end PadeScalar

/-! ### The tower points `μ_j = -1 + i y_j` grow at least geometrically -/

section TowerGrowth

theorem sq_norm_towerMu (k : ℕ) : ‖towerMu k‖ ^ 2 = 1 + ((tower 1 k : ℕ) : ℝ) ^ 2 := by
  have := sq_norm_neg_one_add ((tower 1 k : ℕ) : ℝ)
  simpa [towerMu] using this

theorem two_mul_norm_towerMu_le (j : ℕ) : 2 * ‖towerMu j‖ ≤ ‖towerMu (j + 1)‖ := by
  rw [← pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero, mul_pow,
    sq_norm_towerMu, sq_norm_towerMu, tower_one_succ_cast]
  have hy := tower_one_ge_two j
  nlinarith [sq_nonneg (((tower 1 j : ℕ) : ℝ) ^ 2 - 4)]

theorem sum_norm_towerMu_le : ∀ N : ℕ, ∑ j ∈ range (N + 1), ‖towerMu j‖ ≤ 2 * ‖towerMu N‖
  | 0 => by
    simp only [zero_add, sum_range_one]
    linarith [norm_nonneg (towerMu 0)]
  | N + 1 => by
    rw [sum_range_succ]
    have := sum_norm_towerMu_le N
    have h2 := two_mul_norm_towerMu_le N
    linarith

end TowerGrowth

/-! ### A single Hilbert space and a single bounded `C₀`-semigroup -/

section SingleSemigroup

/-- The blocks `E_i = ℂ^{2(i.1+1)}` (Euclidean norm), indexed by `i ∈ ℕ × ℕ`. -/
abbrev blockSpace (i : ℕ × ℕ) : Type := EuclideanSpace ℂ (Fin (i.1 + 1) ⊕ Fin (i.1 + 1))

/-- The Hilbert direct sum `H_∞ = ℓ²-⨁_i E_i`. -/
abbrev infSpace : Type := lp blockSpace 2

example : CompleteSpace infSpace := inferInstance

/-- The threshold `N(n) = ⌈4π |μ_{2n+1}|⌉ + 1`. -/
noncomputable def padeThreshold (n : ℕ) : ℕ := ⌈4 * Real.pi * ‖towerMu (2 * n + 1)‖⌉₊ + 1

/-- The time index `m_i = N(i.1) + i.2` of block `i`. -/
noncomputable def padeTime (i : ℕ × ℕ) : ℕ := padeThreshold i.1 + i.2

theorem one_le_padeTime (i : ℕ × ℕ) : 1 ≤ padeTime i := by
  unfold padeTime padeThreshold; omega

theorem four_pi_le_padeTime (i : ℕ × ℕ) :
    4 * Real.pi * ‖towerMu (2 * i.1 + 1)‖ ≤ (padeTime i : ℝ) := by
  unfold padeTime padeThreshold
  have := Nat.le_ceil (4 * Real.pi * ‖towerMu (2 * i.1 + 1)‖)
  push_cast
  linarith [(Nat.cast_nonneg i.2 : (0 : ℝ) ≤ i.2)]

/-- Block generator `G_i = (2 m_i/π) A_{i.1+1}`, where `A_n = towerGen n α` is the tower
generator of Lorist–Meyries–Veraar on `ℂ^{2n}`. -/
noncomputable def padeBlockGen (α : ℝ) (i : ℕ × ℕ) : blockSpace i →L[ℂ] blockSpace i :=
  ((2 * (padeTime i : ℝ) / Real.pi : ℝ) : ℂ) • towerGen (i.1 + 1) α

/-- The uniform semigroup bound `M_α = 1 + 195 α/(1-α)`. -/
noncomputable def semigroupBound (α : ℝ) : ℝ := 1 + 5 * α / (1 - α) * 39

theorem semigroupBound_nonneg {α : ℝ} (h0 : 0 ≤ α) (h1 : α < 1) : 0 ≤ semigroupBound α := by
  unfold semigroupBound
  have : 0 ≤ 5 * α / (1 - α) := div_nonneg (by linarith) (by linarith)
  positivity

theorem norm_exp_padeBlockGen_le {α : ℝ} (h0 : 0 ≤ α) (h1 : α < 1) (i : ℕ × ℕ) (t : ℝ)
    (ht : 0 ≤ t) : ‖NormedSpace.exp ((t : ℂ) • padeBlockGen α i)‖ ≤ semigroupBound α :=
  norm_exp_smul_towerGen_le (i.1 + 1) (by omega) h0 h1 _ (by positivity) t ht

theorem exp_smul_padeBlockGen (α : ℝ) (i : ℕ × ℕ) (t : ℝ) :
    NormedSpace.exp ((t : ℂ) • padeBlockGen α i) = mult (i.1 + 1) α
      (fun j => Complex.exp (t * (((2 * (padeTime i : ℝ) / Real.pi : ℝ) : ℂ) * towerLam j))) := by
  rw [padeBlockGen, towerGen, ← mult_smul, exp_smul_mult]

/-- **The single semigroup** `T_∞(t) = ⨁_i e^{t G_i}` on `H_∞`, `t ≥ 0`. -/
noncomputable def infSemigroup {α : ℝ} (h0 : 0 ≤ α) (h1 : α < 1) (t : ℝ≥0) :
    infSpace →L[ℂ] infSpace :=
  diagLp (E := blockSpace) (fun i => NormedSpace.exp (((t : ℝ) : ℂ) • padeBlockGen α i))
    (semigroupBound α) (semigroupBound_nonneg h0 h1)
    (fun i => norm_exp_padeBlockGen_le h0 h1 i t t.2)

variable {α : ℝ} (h0 : 0 ≤ α) (h1 : α < 1)

theorem infSemigroup_apply (t : ℝ≥0) (x : infSpace) (i : ℕ × ℕ) :
    infSemigroup h0 h1 t x i = NormedSpace.exp (((t : ℝ) : ℂ) • padeBlockGen α i) (x i) := rfl

theorem norm_infSemigroup_le (t : ℝ≥0) : ‖infSemigroup h0 h1 t‖ ≤ semigroupBound α :=
  norm_diagLp_le _ _ _ _

theorem infSemigroup_zero : infSemigroup h0 h1 0 = 1 := by
  refine ContinuousLinearMap.ext fun x => lp.ext (funext fun i => ?_)
  rw [infSemigroup_apply, exp_smul_padeBlockGen]
  simp only [NNReal.coe_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
  rw [mult_const_one]
  rfl

theorem infSemigroup_add (s t : ℝ≥0) :
    infSemigroup h0 h1 (s + t) = infSemigroup h0 h1 s * infSemigroup h0 h1 t := by
  refine ContinuousLinearMap.ext fun x => lp.ext (funext fun i => ?_)
  rw [mul_apply_eq_comp, infSemigroup_apply, infSemigroup_apply, infSemigroup_apply,
    exp_smul_padeBlockGen, exp_smul_padeBlockGen, exp_smul_padeBlockGen, ← mul_apply_eq_comp,
    mult_mul]
  congr 3
  funext j
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem continuous_exp_padeBlockGen (i : ℕ × ℕ) :
    Continuous fun t : ℝ≥0 => NormedSpace.exp (((t : ℝ) : ℂ) • padeBlockGen α i) := by
  have : CompleteSpace (blockSpace i →L[ℂ] blockSpace i) := FiniteDimensional.completeSpace ℂ _
  let _ : NormedAlgebra ℚ (blockSpace i →L[ℂ] blockSpace i) :=
    NormedAlgebra.restrictScalars ℚ ℂ _
  exact NormedSpace.exp_continuous.comp (by fun_prop)

theorem continuous_lp_single (i : ℕ × ℕ) :
    Continuous fun v : blockSpace i => (lp.single 2 i v : infSpace) := by
  classical
  refine Isometry.continuous (Isometry.of_dist_eq fun a b => ?_)
  rw [dist_eq_norm, dist_eq_norm, ← lp.single_sub, lp.norm_single (by norm_num)]

/-- **Strong continuity** of `T_∞` on `H_∞` (blockwise continuity plus the uniform bound). -/
theorem continuous_infSemigroup_apply (x : infSpace) :
    Continuous fun t : ℝ≥0 => infSemigroup h0 h1 t x := by
  classical
  have hsum := lp.hasSum_single (E := blockSpace) (p := 2) (by simp) x
  set M := semigroupBound α
  have hM : 0 ≤ M := semigroupBound_nonneg h0 h1
  refine TendstoUniformly.continuous
    (F := fun (s : Finset (ℕ × ℕ)) (t : ℝ≥0) =>
      infSemigroup h0 h1 t (∑ i ∈ s, lp.single 2 i (x i))) (p := atTop) ?_
    (Frequently.of_forall fun s => ?_)
  · rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have hε' : 0 < ε / (M + 1) := by positivity
    filter_upwards [Metric.tendsto_nhds.1 hsum _ hε'] with s hs t
    rw [dist_eq_norm, ← map_sub]
    refine lt_of_le_of_lt ((infSemigroup h0 h1 t).le_opNorm _) ?_
    rw [dist_eq_norm, norm_sub_rev] at hs
    calc ‖infSemigroup h0 h1 t‖ * ‖x - ∑ i ∈ s, lp.single 2 i (x i)‖
        ≤ M * ‖x - ∑ i ∈ s, lp.single 2 i (x i)‖ := by
          gcongr; exact norm_infSemigroup_le h0 h1 t
      _ ≤ M * (ε / (M + 1)) := by gcongr
      _ < ε := by
          rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
          nlinarith
  · simp only [map_sum]
    refine continuous_finsetSum _ fun i _ => ?_
    have e : ∀ t : ℝ≥0, infSemigroup h0 h1 t (lp.single 2 i (x i)) =
        lp.single 2 i (NormedSpace.exp (((t : ℝ) : ℂ) • padeBlockGen α i) (x i)) := fun t =>
      diagLp_single _ _ _ _ i (x i)
    simp_rw [e]
    exact (continuous_lp_single i).comp
      ((continuous_exp_padeBlockGen i).clm_apply continuous_const)

end SingleSemigroup

/-! ### The diagonal Padé step operators on `H_∞` -/

section PadeStep

/-- The step size `h_p = p(p+1)` used for the scheme `r_{[p,p]}`. -/
def padeStepSize (p : ℕ) : ℝ := p * (p + 1)

/-- The uniform bound `3 + 20 α/(1-α)` for the one-step operators. -/
noncomputable def padeStepBound (α : ℝ) : ℝ := 3 + 5 * α / (1 - α) * 4

theorem padeStepBound_nonneg {α : ℝ} (h0 : 0 ≤ α) (h1 : α < 1) : 0 ≤ padeStepBound α := by
  unfold padeStepBound
  have : 0 ≤ 5 * α / (1 - α) := div_nonneg (by linarith) (by linarith)
  positivity

theorem smul_padeBlockGen (p : ℕ) (α : ℝ) (i : ℕ × ℕ) :
    ((padeStepSize p : ℝ) : ℂ) • padeBlockGen α i =
      ((2 * p * (p + 1) * (padeTime i : ℕ) / Real.pi : ℝ) : ℂ) • towerGen (i.1 + 1) α := by
  rw [padeBlockGen, smul_smul, padeStepSize]
  congr 1
  push_cast
  ring

theorem smul_padeBlockGen_eq_mult (p : ℕ) (α : ℝ) (i : ℕ × ℕ) :
    ((padeStepSize p : ℝ) : ℂ) • padeBlockGen α i = mult (i.1 + 1) α
      (fun j => ((2 * p * (p + 1) * (padeTime i : ℕ) / Real.pi : ℝ) : ℂ) * towerLam j) := by
  rw [smul_padeBlockGen, towerGen, mult_smul]

/-- The quantities `x_j = π |μ_j|/(2 m_i)` controlling block `i`. -/
theorem sum_padeX_le (i : ℕ × ℕ) :
    ∑ j ∈ range (2 * (i.1 + 1)), Real.pi * ‖towerMu j‖ / (2 * (padeTime i : ℝ)) ≤ 1 / 4 := by
  have hm : (1 : ℝ) ≤ padeTime i := by exact_mod_cast one_le_padeTime i
  have hK := four_pi_le_padeTime i
  have hS := sum_norm_towerMu_le (2 * i.1 + 1)
  rw [show 2 * (i.1 + 1) = 2 * i.1 + 1 + 1 by ring, ← sum_div, ← mul_sum,
    div_le_iff₀ (by positivity)]
  nlinarith [Real.pi_pos]

theorem norm_scaled_towerMu (p : ℕ) (hp : 1 ≤ p) (i : ℕ × ℕ) (j : ℕ) :
    (p : ℝ) * (p + 1) * ‖(Real.pi * towerMu j / (2 * p * (p + 1) * (padeTime i : ℕ)) : ℂ)‖ =
      Real.pi * ‖towerMu j‖ / (2 * (padeTime i : ℝ)) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hm : (0 : ℝ) < padeTime i := by exact_mod_cast one_le_padeTime i
  have e : (2 * (p : ℂ) * (p + 1) * (padeTime i : ℕ)) =
      ((2 * p * (p + 1) * padeTime i : ℝ) : ℂ) := by push_cast; ring
  rw [e, norm_div, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Real.norm_of_nonneg (by positivity)]
  field_simp

theorem padeBlock_den_ne_zero (p : ℕ) (hp : 1 ≤ p) (i : ℕ × ℕ) (j : ℕ)
    (hj : j < 2 * (i.1 + 1)) :
    padeNum p (-(((2 * p * (p + 1) * (padeTime i : ℕ) / Real.pi : ℝ) : ℂ) * towerLam j)) ≠ 0 := by
  set m := padeTime i
  have hm : 1 ≤ m := one_le_padeTime i
  have hτ : (0 : ℝ) < 2 * p * (p + 1) * m / Real.pi := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have : (1 : ℝ) ≤ p := by exact_mod_cast hp
    positivity
  have hz : ((2 * p * (p + 1) * m / Real.pi : ℝ) : ℂ) * towerLam j ≠ 0 :=
    mul_ne_zero (by exact_mod_cast hτ.ne') (towerLam_ne_zero j)
  rw [OperatorTheoryNotes.CogeneratorAndDiagonalPade.padeNum_eq_rev p (neg_ne_zero.2 hz)]
  refine mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 hz)) ?_
  rw [show 1 / -(((2 * p * (p + 1) * m / Real.pi : ℝ) : ℂ) * towerLam j) =
    -(1 / (((2 * p * (p + 1) * m / Real.pi : ℝ) : ℂ) * towerLam j)) by ring,
    one_div_scale_mul_towerLam p hp m hm j]
  have hx : Real.pi * ‖towerMu j‖ / (2 * (m : ℝ)) ≤ 1 / 4 :=
    (single_le_sum (fun k _ => by positivity) (mem_range.2 hj)).trans (sum_padeX_le i)
  refine (norm_padeR_sub_one_le p ?_).1
  rw [norm_scaled_towerMu p hp i j]
  exact hx

/-- **Uniform bound for the one-step operators** `‖r_{[p,p]}(h_p G_i)‖ ≤ 3 + 20α/(1-α)`, for
every block `i` and every order `p ≥ 1` (no hypothesis: the denominators are invertible and the
symbols have uniformly bounded variation on each block). -/
theorem norm_padeOp_padeBlockGen_le (p : ℕ) (hp : 1 ≤ p) {α : ℝ} (h0 : 0 ≤ α) (h1 : α < 1)
    (i : ℕ × ℕ) : ‖padeOp p (((padeStepSize p : ℝ) : ℂ) • padeBlockGen α i)‖ ≤ padeStepBound α := by
  set m := padeTime i with hm_def
  have hm : 1 ≤ m := one_le_padeTime i
  set τ : ℝ := 2 * p * (p + 1) * m / Real.pi with hτ
  have hτ0 : (0 : ℝ) < τ := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have : (1 : ℝ) ≤ p := by exact_mod_cast hp
    rw [hτ]; positivity
  have hz : ∀ j, (τ : ℂ) * towerLam j ≠ 0 := fun j =>
    mul_ne_zero (by exact_mod_cast hτ0.ne') (towerLam_ne_zero j)
  set x : ℕ → ℝ := fun j => Real.pi * ‖towerMu j‖ / (2 * (m : ℝ)) with hx_def
  have hx0 : ∀ j, 0 ≤ x j := fun j => by positivity
  have hsum : ∑ j ∈ range (2 * (i.1 + 1)), x j ≤ 1 / 4 := sum_padeX_le i
  have hxj : ∀ j < 2 * (i.1 + 1), x j ≤ 1 / 4 := fun j hj =>
    (single_le_sum (fun k _ => hx0 k) (mem_range.2 hj)).trans hsum
  set u : ℕ → ℂ := fun j => Real.pi * towerMu j / (2 * p * (p + 1) * m) with hu_def
  have hR : ∀ j < 2 * (i.1 + 1), ‖padeR p (u j) - 1‖ ≤ 8 * x j := by
    intro j hj
    have h := (norm_padeR_sub_one_le p (u := u j) (by
      rw [hu_def]; simp only; rw [norm_scaled_towerMu p hp i j]; exact hxj j hj)).2
    rw [hu_def] at h; simp only at h
    rw [norm_scaled_towerMu p hp i j] at h
    exact h
  rw [smul_padeBlockGen_eq_mult, padeOp_mult (i.1 + 1) α p _ (padeBlock_den_ne_zero p hp i)]
  set ξ : ℕ → ℂ := fun j => padeNum p ((τ : ℂ) * towerLam j) / padeNum p (-((τ : ℂ) * towerLam j))
    with hξ_def
  have hξ : ∀ j, ξ j = (-1) ^ p * padeR p (u j) := fun j => by
    rw [hξ_def]; simp only
    rw [padeNum_ratio_eq p (hz j), hτ, one_div_scale_mul_towerLam p hp m hm j]
  have hbound : ∀ j < 2 * (i.1 + 1), ‖ξ j‖ ≤ 3 := by
    intro j hj
    rw [hξ, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    have := norm_sub_norm_le (padeR p (u j)) 1
    rw [norm_one] at this
    have := hR j hj
    have := hxj j hj
    linarith
  have hvar : ∑ k ∈ range (2 * (i.1 + 1) - 1), ‖ξ k - ξ (k + 1)‖ ≤ 4 := by
    have hk : ∀ k ∈ range (2 * (i.1 + 1) - 1), ‖ξ k - ξ (k + 1)‖ ≤ 8 * x k + 8 * x (k + 1) := by
      intro k hk
      have hk' := mem_range.1 hk
      rw [hξ, hξ, ← mul_sub, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        show padeR p (u k) - padeR p (u (k + 1)) =
          (padeR p (u k) - 1) - (padeR p (u (k + 1)) - 1) by ring]
      exact (norm_sub_le _ _).trans (add_le_add (hR k (by omega)) (hR (k + 1) (by omega)))
    refine (sum_le_sum hk).trans ?_
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    obtain ⟨M, hM⟩ : ∃ M, 2 * (i.1 + 1) = M + 1 := ⟨2 * (i.1 + 1) - 1, by omega⟩
    rw [hM] at hsum
    rw [show 2 * (i.1 + 1) - 1 = M by omega]
    have h1 : ∑ k ∈ range M, x k ≤ ∑ k ∈ range (M + 1), x k :=
      sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ M)) (fun k _ _ => hx0 k)
    have h2 : ∑ k ∈ range M, x (k + 1) ≤ ∑ k ∈ range (M + 1), x k := by
      rw [sum_range_succ']; linarith [hx0 0]
    nlinarith
  refine (norm_mult_le_variation (i.1 + 1) (by omega) h0 h1 ξ hbound).trans ?_
  unfold padeStepBound
  have : 0 ≤ 5 * α / (1 - α) := div_nonneg (by linarith) (by linarith)
  gcongr

/-- The denominators `Q_{p,p}(h_p G_i) = P_{p,p}(-h_p G_i)` are invertible, and the one-step
operator `R_i = r_{[p,p]}(h_p G_i)` satisfies `Q_{p,p}(h_p G_i) R_i = P_{p,p}(h_p G_i)`. -/
theorem padeBlock_denominator (p : ℕ) (hp : 1 ≤ p) (α : ℝ) (i : ℕ × ℕ) :
    IsUnit (padeNumOp p (-(((padeStepSize p : ℝ) : ℂ) • padeBlockGen α i))) ∧
      padeNumOp p (-(((padeStepSize p : ℝ) : ℂ) • padeBlockGen α i)) *
          padeOp p (((padeStepSize p : ℝ) : ℂ) • padeBlockGen α i) =
        padeNumOp p (((padeStepSize p : ℝ) : ℂ) • padeBlockGen α i) := by
  set τ : ℝ := 2 * p * (p + 1) * (padeTime i : ℕ) / Real.pi
  have hden := padeBlock_den_ne_zero p hp i
  rw [smul_padeBlockGen_eq_mult, ← mult_neg, padeNumOp_mult, padeNumOp_mult,
    padeOp_mult (i.1 + 1) α p _ hden]
  set d : ℕ → ℂ := fun j => padeNum p (-((τ : ℂ) * towerLam j))
  refine ⟨?_, ?_⟩
  · have h1 : mult (i.1 + 1) α d * mult (i.1 + 1) α (fun j => (d j)⁻¹) = 1 := by
      rw [mult_mul, ← mult_const_one (i.1 + 1) α]
      exact mult_congr (i.1 + 1) α fun j hj => mul_inv_cancel₀ (hden j hj)
    have h2 : mult (i.1 + 1) α (fun j => (d j)⁻¹) * mult (i.1 + 1) α d = 1 := by
      rw [mult_mul, ← mult_const_one (i.1 + 1) α]
      exact mult_congr (i.1 + 1) α fun j hj => inv_mul_cancel₀ (hden j hj)
    exact ⟨⟨mult (i.1 + 1) α d, mult (i.1 + 1) α (fun j => (d j)⁻¹), h1, h2⟩, rfl⟩
  · rw [mult_mul]
    exact mult_congr (i.1 + 1) α fun j hj => mul_div_cancel₀ _ (hden j hj)

/-- The diagonal Padé step operator `R_{p} = ⨁_i r_{[p,p]}(h_p G_i)` on `H_∞`, a bounded operator
by `norm_padeOp_padeBlockGen_le`. -/
noncomputable def infPadeStep (p : ℕ) (hp : 1 ≤ p) {α : ℝ} (h0 : 0 ≤ α) (h1 : α < 1) :
    infSpace →L[ℂ] infSpace :=
  diagLp (E := blockSpace) (fun i => padeOp p (((padeStepSize p : ℝ) : ℂ) • padeBlockGen α i))
    (padeStepBound α) (padeStepBound_nonneg h0 h1) (norm_padeOp_padeBlockGen_le p hp h0 h1)

theorem infPadeStep_apply (p : ℕ) (hp : 1 ≤ p) {α : ℝ} (h0 : 0 ≤ α) (h1 : α < 1)
    (x : infSpace) (i : ℕ × ℕ) :
    infPadeStep p hp h0 h1 x i = padeOp p (((padeStepSize p : ℝ) : ℂ) • padeBlockGen α i) (x i) :=
  rfl

/-- For every order `p ≥ 1`, the powers of the Padé step operator on `H_∞` are unbounded. -/
theorem infPadeStep_not_powerBounded (p : ℕ) (hp : 1 ≤ p) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    ¬ ∃ K : ℝ, ∀ k : ℕ, ‖infPadeStep p hp h0.le h1 ^ k‖ ≤ K := by
  refine diagLp_not_powerBounded _ _ _ _ (fun i => padeTime i)
    (fun i => ‖padeOp p (((padeStepSize p : ℝ) : ℂ) • padeBlockGen α i) ^ padeTime i‖)
    (fun _ => le_rfl) ?_
  intro C
  have hgrow : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ α) atTop atTop :=
    (tendsto_rpow_atTop h0).comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  obtain ⟨n, hn⟩ := (hgrow.eventually_gt_atTop (4 * Real.exp Real.pi * C)).exists
  obtain ⟨m, hm, hmN⟩ := ((padeOp_towerGen_pow_eventually_ge p hp (n + 1) (by omega) h0.le h1).and
    (eventually_ge_atTop (padeThreshold n))).exists
  refine ⟨(n, m - padeThreshold n), ?_⟩
  have hT : padeTime (n, m - padeThreshold n) = m := by
    simp only [padeTime]; omega
  rw [smul_padeBlockGen, hT]
  refine lt_of_lt_of_le ?_ hm
  have he : Real.exp (-Real.pi) * Real.exp Real.pi = 1 := by rw [← Real.exp_add]; simp
  have : C = Real.exp (-Real.pi) * (4 * Real.exp Real.pi * C) / 4 := by
    rw [show Real.exp (-Real.pi) * (4 * Real.exp Real.pi * C) / 4 =
      C * (Real.exp (-Real.pi) * Real.exp Real.pi) by ring, he, mul_one]
  rw [this]
  push_cast at hn ⊢
  gcongr

/-- **A single Hilbert space `C₀`-semigroup on which every diagonal Padé scheme is unstable.**
Fix `0 < α < 1`. On the Hilbert direct sum `H_∞ = ℓ²-⨁_{i ∈ ℕ×ℕ} ℂ^{2(i.1+1)}` the family
`T_∞(t) = ⨁_i e^{t G_i}` is a uniformly bounded strongly continuous semigroup
(`T_∞(0) = 1`, `T_∞(s+t) = T_∞(s) T_∞(t)`, `‖T_∞(t)‖ ≤ 1 + 195α/(1-α)`, `t ↦ T_∞(t)x`
continuous). For every order `p ≥ 1`, with the step size `h_p = p(p+1)`, the Padé denominators
`P_{p,p}(-h_p G_i)` are invertible, the one-step operators `r_{[p,p]}(h_p G_i)` are uniformly
bounded, so that `R_p = ⨁_i r_{[p,p]}(h_p G_i)` is a bounded operator on `H_∞`, and
`sup_k ‖R_p^k‖ = ∞`. -/
theorem single_hilbert_semigroup_diagonal_pade_unbounded_all_orders {α : ℝ} (h0 : 0 < α)
    (h1 : α < 1) :
    infSemigroup h0.le h1 0 = 1 ∧
    (∀ s t : ℝ≥0, infSemigroup h0.le h1 (s + t) = infSemigroup h0.le h1 s * infSemigroup h0.le h1 t) ∧
    (∀ t : ℝ≥0, ‖infSemigroup h0.le h1 t‖ ≤ semigroupBound α) ∧
    (∀ x : infSpace, Continuous fun t : ℝ≥0 => infSemigroup h0.le h1 t x) ∧
    (∀ (t : ℝ≥0) (x : infSpace) (i : ℕ × ℕ),
      infSemigroup h0.le h1 t x i = NormedSpace.exp (((t : ℝ) : ℂ) • padeBlockGen α i) (x i)) ∧
    ∀ p : ℕ, ∀ hp : 1 ≤ p,
      (∀ i : ℕ × ℕ,
        IsUnit (padeNumOp p (-(((padeStepSize p : ℝ) : ℂ) • padeBlockGen α i))) ∧
        padeNumOp p (-(((padeStepSize p : ℝ) : ℂ) • padeBlockGen α i)) *
            padeOp p (((padeStepSize p : ℝ) : ℂ) • padeBlockGen α i) =
          padeNumOp p (((padeStepSize p : ℝ) : ℂ) • padeBlockGen α i)) ∧
      (∀ (x : infSpace) (i : ℕ × ℕ), infPadeStep p hp h0.le h1 x i =
        padeOp p (((padeStepSize p : ℝ) : ℂ) • padeBlockGen α i) (x i)) ∧
      ‖infPadeStep p hp h0.le h1‖ ≤ padeStepBound α ∧
      ¬ ∃ K : ℝ, ∀ k : ℕ, ‖infPadeStep p hp h0.le h1 ^ k‖ ≤ K :=
  ⟨infSemigroup_zero h0.le h1, infSemigroup_add h0.le h1, norm_infSemigroup_le h0.le h1,
    continuous_infSemigroup_apply h0.le h1, infSemigroup_apply h0.le h1,
    fun p hp => ⟨fun i => padeBlock_denominator p hp α i, infPadeStep_apply p hp h0.le h1,
      norm_diagLp_le _ _ _ _, infPadeStep_not_powerBounded p hp h0 h1⟩⟩

end PadeStep

end InfinitePade

end OperatorTheoryNotes.BesovRationalReproducingAndInfinitePade
