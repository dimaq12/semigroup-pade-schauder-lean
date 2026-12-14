/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Mathlib

/-!
# Plancherel resolvent square-function estimate for Hilbert contraction semigroups

Let `(T(t))_{t ≥ 0}` be a `C₀` contraction semigroup on a complex Hilbert space `H` with
generator `A` (in the convention `T(t) = e^{tA}`), and let `R(λ) = (λ - A)⁻¹`, `Re λ > 0`.
We prove the quadratic resolvent estimate of Batty–Gomilko–Tomilov (Math. Ann. 379 (2021) 23–93;
arXiv:1810.11799, §4 in the numbering of arXiv v3: the
Hilbert-space example following conditions (4.1)–(4.2), with `K_A = sup ‖T(t)‖ = 1`):
`∫_ℝ |⟪R(α+iβ)² x, y⟫| dβ ≤ (π/α) ‖x‖ ‖y‖` for all `α > 0`, `x, y ∈ H`.
In the notation of the paper (where `-A` is the generator) this is the bound on
`∫_ℝ |⟨(α+iβ+A)^{-2}x, y⟩| dβ`; equivalently `γ_A ≤ 2`.

## Proof outline

1. *Vector-valued Plancherel on `L¹ ∩ L²`.* Mathlib provides the `L²` Fourier transform as a
   linear isometry (`MeasureTheory.Lp.fourierTransformₗᵢ`). We identify it with the Fourier
   integral for `u ∈ L¹ ∩ L²(ℝ; H)` (via tempered distributions, the multiplication formula and the
   fundamental lemma of the calculus of variations), giving `∫ ‖𝓕 u‖² = ∫ ‖u‖²`
   (`integral_norm_sq_fourier_eq`).
2. *Laplace = Fourier on vertical lines.* `R(α+iβ) x = 𝓕 u (β/2π)` with
   `u(t) = 1_{t>0} e^{-αt} T(t) x`; hence the energy identity
   `∫ ‖R(α+iβ)x‖² dβ = 2π ∫₀^∞ e^{-2αt} ‖T(t)x‖² dt ≤ (π/α) ‖x‖²`.
3. *Adjoint semigroup.* `T(t)*` is again a `C₀` contraction semigroup (strong continuity is proved
   from `‖T(t)*y - y‖² ≤ 2 Re ⟪y, y - T(t)y⟫`), and `R(λ)* = R_{T*}(λ̄)`.
4. *Cauchy–Schwarz.* `|⟪R(λ)²x, y⟫| ≤ ‖R(λ)x‖ ‖R_{T*}(λ̄)y‖` and Hölder in `L²(dβ)`.

The resolvent is defined as the Laplace transform `R(λ) x = ∫₀^∞ e^{-λt} T(t) x dt`; we prove
that it is the two-sided inverse of `λ - A` for the generator `A` (defined here by
difference quotients) (`resolvent_smul_sub_generator`, `generator_resolvent`).
The constant `π/α` is attained by `T(t) = I` on `ℂ`
(`integral_norm_inner_resolvent_sq_trivial`).

## Scope

Proved for *contraction* semigroups (`K_A = 1`). The bounded case `K_A > 1` (constant
`π K_A² / α`) follows from the same argument but is not formalized here. The estimate is
not yet connected to the structure `HilbertBesovGenerator` of `AnalyticBesovCalculus`
(which carries the Besov form bound as a hypothesis); doing so requires the Besov
functional-calculus pairing of `1810.11799` §4.
-/

open MeasureTheory SchwartzMap FourierTransform
open scoped ComplexInnerProductSpace ContDiff InnerProductSpace

namespace OperatorTheoryNotes.PlancherelResolventSquareFunction

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The `L²` Fourier transform of `u ∈ L¹ ∩ L²`, tested against a Schwartz function, agrees with
the pointwise Fourier integral `𝓕 u` (multiplication formula). -/
theorem fourier_toLp_pairing {u : ℝ → H} (hu1 : Integrable u) (hu2 : MemLp u 2)
    (g : 𝓢(ℝ, ℂ)) :
    ∫ ξ, g ξ • (𝓕 (hu2.toLp u) : Lp H 2) ξ = ∫ ξ, g ξ • 𝓕 u ξ := by
  have h1 := congrArg (fun T : 𝓢'(ℝ, H) => T g)
    (Lp.fourier_toTemperedDistribution_eq (hu2.toLp u))
  simp only [Lp.toTemperedDistribution_apply] at h1
  rw [← h1, TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply (μ := volume)]
  have h2 : ∫ x, (𝓕 g) x • (hu2.toLp u) x = ∫ x, (𝓕 g) x • u x := by
    apply integral_congr_ae
    filter_upwards [hu2.coeFn_toLp] with x hx
    rw [hx]
  rw [h2]
  have := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
    Real.continuous_fourierChar continuous_inner (g.integrable (μ := volume)) hu1
  simp only [flip_innerₗ] at this
  exact this


omit [CompleteSpace H] in
/-- The Fourier integral of an integrable function is continuous. -/
theorem continuous_fourier_of_integrable {u : ℝ → H} (hu1 : Integrable u) :
    Continuous (𝓕 u) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hu1

/-- For `u ∈ L¹ ∩ L²(ℝ; H)` the `L²` Fourier transform is a.e. the Fourier integral `𝓕 u`. -/
theorem fourier_toLp_ae_eq {u : ℝ → H} (hu1 : Integrable u) (hu2 : MemLp u 2) :
    (𝓕 (hu2.toLp u) : Lp H 2) =ᵐ[volume] 𝓕 u := by
  set w : Lp H 2 (volume : Measure ℝ) := 𝓕 (hu2.toLp u) with hw
  have hcont := continuous_fourier_of_integrable hu1
  have hwloc : LocallyIntegrable (fun ξ => w ξ) volume :=
    (Lp.memLp w).locallyIntegrable (by norm_num)
  have hloc : LocallyIntegrable (fun ξ => w ξ - 𝓕 u ξ) volume :=
    hwloc.sub hcont.locallyIntegrable
  have h0 := ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc ?_
  · filter_upwards [h0] with ξ h
    exact sub_eq_zero.1 h
  intro g g_diff g_supp
  let gc : ℝ → ℂ := fun x => (g x : ℂ)
  have gc_diff : ContDiff ℝ ∞ gc := Complex.ofRealCLM.contDiff.comp g_diff
  have gc_supp : HasCompactSupport gc := g_supp.comp_left Complex.ofReal_zero
  have gc_cont : Continuous gc := gc_diff.continuous
  have key := fourier_toLp_pairing hu1 hu2 (gc_supp.toSchwartzMap gc_diff)
  simp only [HasCompactSupport.toSchwartzMap_toFun] at key
  have e : ∀ x, g x • (w x - 𝓕 u x) = gc x • w x - gc x • 𝓕 u x := by
    intro x
    simp only [gc, smul_sub, Complex.coe_smul]
  simp_rw [e]
  rw [integral_sub, key, sub_self]
  · exact hwloc.integrable_smul_left_of_hasCompactSupport gc_cont gc_supp
  · exact hcont.locallyIntegrable.integrable_smul_left_of_hasCompactSupport gc_cont gc_supp

omit [CompleteSpace H] in
/-- `‖f‖²_{L²} = ∫ ‖f‖²`. -/
theorem Lp_two_norm_sq_eq_integral (f : Lp H 2 (volume : Measure ℝ)) :
    ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  rw [@norm_sq_eq_re_inner ℂ, L2.inner_def]
  simp_rw [inner_self_eq_norm_sq_to_K]
  simp_rw [← RCLike.ofReal_pow, integral_ofReal, RCLike.ofReal_re]

/-- Plancherel for `H`-valued functions in `L¹ ∩ L²(ℝ)`. -/
theorem integral_norm_sq_fourier_eq {u : ℝ → H} (hu1 : Integrable u) (hu2 : MemLp u 2) :
    Integrable (fun ξ => ‖𝓕 u ξ‖ ^ 2) ∧ ∫ ξ, ‖𝓕 u ξ‖ ^ 2 = ∫ x, ‖u x‖ ^ 2 := by
  have hae := fourier_toLp_ae_eq hu1 hu2
  set w : Lp H 2 (volume : Measure ℝ) := 𝓕 (hu2.toLp u) with hw
  have hae' : (fun ξ => ‖w ξ‖ ^ 2) =ᵐ[volume] fun ξ => ‖𝓕 u ξ‖ ^ 2 := by
    filter_upwards [hae] with ξ h
    rw [h]
  refine ⟨?_, ?_⟩
  · have : MemLp (fun ξ => w ξ) ((2 : ℕ) : ENNReal) volume := by
      simpa using Lp.memLp w
    exact (this.integrable_norm_pow two_ne_zero).congr hae'
  · rw [← integral_congr_ae hae', ← Lp_two_norm_sq_eq_integral, hw, Lp.norm_fourier_eq,
      Lp_two_norm_sq_eq_integral]
    apply integral_congr_ae
    filter_upwards [hu2.coeFn_toLp] with x hx
    rw [hx]


/-! ## Contraction semigroups on a complex Hilbert space -/

open Set Filter Topology ComplexConjugate
open scoped NNReal

omit [CompleteSpace H] in
/-- A contraction semigroup whose orbits converge strongly at `t = 0` has continuous orbits. -/
theorem continuous_orbit_of_tendsto_zero
    (T : ℝ≥0 → H →L[ℂ] H)
    (hadd : ∀ s t : ℝ≥0, T (s + t) = (T s).comp (T t))
    (hcontract : ∀ t : ℝ≥0, ‖T t‖ ≤ 1)
    (htend : ∀ x : H, Tendsto (fun t : ℝ≥0 => T t x) (𝓝 0) (𝓝 x))
    (x : H) :
    Continuous (fun t : ℝ≥0 => T t x) := by
  have hc : ∀ (s : ℝ≥0) (u v : H), dist (T s u) (T s v) ≤ dist u v := fun s u v =>
    ((T s).dist_le_opNorm u v).trans (mul_le_of_le_one_left dist_nonneg (hcontract s))
  rw [Metric.continuous_iff]
  intro t ε hε
  obtain ⟨δ, hδ, hnear⟩ := (Metric.tendsto_nhds_nhds.mp (htend x)) ε hε
  refine ⟨δ, hδ, fun s hst => ?_⟩
  rcases le_total t s with hts | hst'
  · have hgap : dist (s - t) 0 < δ := by
      simpa only [NNReal.dist_eq, NNReal.coe_sub hts, NNReal.coe_zero, sub_zero,
        Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hts))] using hst
    have hs : T s x = T t (T (s - t) x) := by
      rw [← ContinuousLinearMap.comp_apply, ← hadd, add_comm, tsub_add_cancel_of_le hts]
    rw [hs]
    exact (hc t _ _).trans_lt (hnear hgap)
  · have hgap : dist (t - s) 0 < δ := by
      rw [dist_comm] at hst
      simpa only [NNReal.dist_eq, NNReal.coe_sub hst', NNReal.coe_zero, sub_zero,
        Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst'))] using hst
    have ht : T t x = T s (T (t - s) x) := by
      rw [← ContinuousLinearMap.comp_apply, ← hadd, add_comm, tsub_add_cancel_of_le hst']
    rw [ht, dist_comm]
    exact (hc s _ _).trans_lt (hnear hgap)

/-- A strongly continuous (`C₀`) contraction semigroup of `ℂ`-linear operators on `H`. -/
structure ContractionSemigroup (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  /-- The operators `T(t)`, `t ≥ 0`. -/
  operator : ℝ≥0 → H →L[ℂ] H
  /-- `T(0) = I`. -/
  operator_zero : operator 0 = ContinuousLinearMap.id ℂ H
  /-- `T(s + t) = T(s) T(t)`. -/
  operator_add : ∀ s t : ℝ≥0, operator (s + t) = (operator s).comp (operator t)
  /-- `‖T(t)‖ ≤ 1`. -/
  opNorm_le_one : ∀ t : ℝ≥0, ‖operator t‖ ≤ 1
  /-- Strong continuity. -/
  continuous_orbit : ∀ x : H, Continuous fun t : ℝ≥0 => operator t x

namespace ContractionSemigroup

variable (S : ContractionSemigroup H)

omit [CompleteSpace H] in
/-- `‖T(t) x‖ ≤ ‖x‖`. -/
theorem norm_operator_apply_le (t : ℝ≥0) (x : H) : ‖S.operator t x‖ ≤ ‖x‖ :=
  ((S.operator t).le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg x) (S.opNorm_le_one t))

/-- Laplace integrand `t ↦ e^{-λt} T(t)x` (real time). -/
noncomputable def integrand (lam : ℂ) (x : H) (t : ℝ) : H :=
  Complex.exp (-(lam * t)) • S.operator t.toNNReal x

omit [CompleteSpace H] in
/-- The Laplace integrand is continuous. -/
theorem continuous_integrand (lam : ℂ) (x : H) : Continuous (S.integrand lam x) := by
  unfold integrand
  exact (Complex.continuous_exp.comp (by fun_prop)).smul
    ((S.continuous_orbit x).comp continuous_real_toNNReal)

omit [CompleteSpace H] in
/-- `‖e^{-λt} T(t) x‖ ≤ e^{-(Re λ) t} ‖x‖`. -/
theorem norm_integrand_le (lam : ℂ) (x : H) (t : ℝ) :
    ‖S.integrand lam x t‖ ≤ Real.exp (-lam.re * t) * ‖x‖ := by
  unfold integrand
  rw [norm_smul, Complex.norm_exp]
  gcongr
  · apply le_of_eq; simp
  · exact S.norm_operator_apply_le _ x

omit [CompleteSpace H] in
/-- The Laplace integrand is integrable on `(0, ∞)` for `Re λ > 0`. -/
theorem integrableOn_integrand {lam : ℂ} (h : 0 < lam.re) (x : H) :
    IntegrableOn (S.integrand lam x) (Ioi 0) := by
  refine Integrable.mono' ((exp_neg_integrableOn_Ioi 0 h).mul_const ‖x‖)
    (S.continuous_integrand lam x).aestronglyMeasurable (ae_of_all _ fun t => ?_)
  exact S.norm_integrand_le lam x t

/-- `∫₀^∞ e^{-at} dt = a⁻¹`. -/
theorem integral_exp_neg_mul_Ioi {a : ℝ} (ha : 0 < a) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-a * t) = a⁻¹ := by
  rw [integral_exp_mul_Ioi (by linarith) 0]
  simp [div_neg, neg_div]

omit [CompleteSpace H] in
/-- `‖∫₀^∞ e^{-λt} T(t) x dt‖ ≤ ‖x‖ / Re λ`. -/
theorem norm_setIntegral_integrand_le {lam : ℂ} (h : 0 < lam.re) (x : H) :
    ‖∫ t in Ioi 0, S.integrand lam x t‖ ≤ lam.re⁻¹ * ‖x‖ := by
  refine (norm_integral_le_of_norm_le ((exp_neg_integrableOn_Ioi 0 h).mul_const ‖x‖)
    (ae_of_all _ fun t => S.norm_integrand_le lam x t)).trans (le_of_eq ?_)
  rw [integral_mul_const, integral_exp_neg_mul_Ioi h]

omit [CompleteSpace H] in
/-- Additivity of the Laplace integrand in `x`. -/
theorem integrand_add (lam : ℂ) (x y : H) (t : ℝ) :
    S.integrand lam (x + y) t = S.integrand lam x t + S.integrand lam y t := by
  simp [integrand, smul_add]

omit [CompleteSpace H] in
/-- Homogeneity of the Laplace integrand in `x`. -/
theorem integrand_smul (lam c : ℂ) (x : H) (t : ℝ) :
    S.integrand lam (c • x) t = c • S.integrand lam x t := by
  simp [integrand, smul_comm c]

/-- The Laplace transform `R(λ) x = ∫₀^∞ e^{-λt} T(t) x dt` for `Re λ > 0` (and `0` otherwise). -/
noncomputable def resolvent (lam : ℂ) : H →L[ℂ] H :=
  if h : 0 < lam.re then
    LinearMap.mkContinuous
      { toFun := fun x => ∫ t in Ioi 0, S.integrand lam x t
        map_add' := fun x y => by
          simp only [integrand_add]
          exact integral_add (S.integrableOn_integrand h x) (S.integrableOn_integrand h y)
        map_smul' := fun c x => by
          simp only [integrand_smul, RingHom.id_apply]
          exact integral_smul c _ }
      lam.re⁻¹ (fun x => S.norm_setIntegral_integrand_le h x)
  else 0

omit [CompleteSpace H] in
/-- Laplace representation of `R(λ)` for `Re λ > 0`. -/
theorem resolvent_apply {lam : ℂ} (h : 0 < lam.re) (x : H) :
    S.resolvent lam x = ∫ t in Ioi 0, S.integrand lam x t := by
  simp [resolvent, h]

omit [CompleteSpace H] in
/-- `‖R(λ) x‖ ≤ ‖x‖ / Re λ`. -/
theorem norm_resolvent_apply_le {lam : ℂ} (h : 0 < lam.re) (x : H) :
    ‖S.resolvent lam x‖ ≤ lam.re⁻¹ * ‖x‖ := by
  rw [S.resolvent_apply h]; exact S.norm_setIntegral_integrand_le h x

/-- The damped orbit `u(t) = 1_{t>0} e^{-αt} T(t) x`. -/
noncomputable def dampedOrbit (α : ℝ) (x : H) : ℝ → H :=
  (Ioi (0 : ℝ)).indicator (S.integrand (α : ℂ) x)

omit [CompleteSpace H] in
/-- The damped orbit is integrable for `α > 0`. -/
theorem integrable_dampedOrbit {α : ℝ} (hα : 0 < α) (x : H) :
    Integrable (S.dampedOrbit α x) :=
  (integrable_indicator_iff measurableSet_Ioi).2 (S.integrableOn_integrand (by simpa using hα) x)

omit [CompleteSpace H] in
/-- Pointwise exponential bound for the damped orbit. -/
theorem norm_dampedOrbit_le (α : ℝ) (x : H) (t : ℝ) :
    ‖S.dampedOrbit α x t‖ ≤ (Ioi (0 : ℝ)).indicator (fun t => Real.exp (-α * t) * ‖x‖) t := by
  unfold dampedOrbit
  by_cases ht : t ∈ Ioi (0 : ℝ)
  · simp only [indicator_of_mem ht]
    simpa using S.norm_integrand_le (α : ℂ) x t
  · simp [indicator_of_notMem ht]

omit [CompleteSpace H] in
/-- Uniform bound `‖u(t)‖ ≤ ‖x‖`. -/
theorem norm_dampedOrbit_le' {α : ℝ} (hα : 0 ≤ α) (x : H) (t : ℝ) :
    ‖S.dampedOrbit α x t‖ ≤ ‖x‖ := by
  refine (S.norm_dampedOrbit_le α x t).trans ?_
  by_cases ht : t ∈ Ioi (0 : ℝ)
  · rw [indicator_of_mem ht]
    have : Real.exp (-α * t) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [mem_Ioi.1 ht])
    exact mul_le_of_le_one_left (norm_nonneg _) this
  · rw [indicator_of_notMem ht]; exact norm_nonneg _

omit [CompleteSpace H] in
/-- `‖u‖²` is integrable. -/
theorem integrable_sq_norm_dampedOrbit {α : ℝ} (hα : 0 < α) (x : H) :
    Integrable (fun t => ‖S.dampedOrbit α x t‖ ^ 2) := by
  have h1 := S.integrable_dampedOrbit hα x
  refine Integrable.mono' (h1.norm.const_mul ‖x‖) (h1.aestronglyMeasurable.norm.pow 2)
    (ae_of_all _ fun t => ?_)
  rw [Real.norm_of_nonneg (by positivity), sq]
  exact mul_le_mul_of_nonneg_right (S.norm_dampedOrbit_le' hα.le x t) (norm_nonneg _)

omit [CompleteSpace H] in
/-- The damped orbit lies in `L²(ℝ; H)`. -/
theorem memLp_dampedOrbit {α : ℝ} (hα : 0 < α) (x : H) : MemLp (S.dampedOrbit α x) 2 :=
  (memLp_two_iff_integrable_sq_norm (S.integrable_dampedOrbit hα x).aestronglyMeasurable).2
    (S.integrable_sq_norm_dampedOrbit hα x)

omit [CompleteSpace H] in
/-- `∫ ‖u‖² ≤ ‖x‖² / (2α)` (contractivity). -/
theorem integral_sq_norm_dampedOrbit_le {α : ℝ} (hα : 0 < α) (x : H) :
    ∫ t, ‖S.dampedOrbit α x t‖ ^ 2 ≤ ‖x‖ ^ 2 / (2 * α) := by
  have hb : ∀ t, ‖S.dampedOrbit α x t‖ ^ 2 ≤
      (Ioi (0 : ℝ)).indicator (fun t => Real.exp (-(2 * α) * t) * ‖x‖ ^ 2) t := by
    intro t
    have h := S.norm_dampedOrbit_le α x t
    by_cases ht : t ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem ht] at h ⊢
      calc ‖S.dampedOrbit α x t‖ ^ 2 ≤ (Real.exp (-α * t) * ‖x‖) ^ 2 := by gcongr
        _ = Real.exp (-(2 * α) * t) * ‖x‖ ^ 2 := by
          rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
    · rw [indicator_of_notMem ht] at h ⊢
      have : ‖S.dampedOrbit α x t‖ = 0 := le_antisymm h (norm_nonneg _)
      rw [this]; simp
  have hint : Integrable
      ((Ioi (0 : ℝ)).indicator (fun t => Real.exp (-(2 * α) * t) * ‖x‖ ^ 2)) :=
    (integrable_indicator_iff measurableSet_Ioi).2
      ((exp_neg_integrableOn_Ioi 0 (by linarith)).mul_const _)
  refine (integral_mono (S.integrable_sq_norm_dampedOrbit hα x) hint hb).trans (le_of_eq ?_)
  rw [integral_indicator measurableSet_Ioi, integral_mul_const,
    integral_exp_neg_mul_Ioi (by linarith)]
  field_simp

omit [CompleteSpace H] in
/-- The Laplace transform on the vertical line `Re λ = α` is the Fourier transform of the
damped orbit: `R(α + iβ) x = 𝓕 u (β / 2π)`. -/
theorem resolvent_eq_fourier {α : ℝ} (hα : 0 < α) (β : ℝ) (x : H) :
    S.resolvent (α + β * Complex.I) x = 𝓕 (S.dampedOrbit α x) (β / (2 * Real.pi)) := by
  rw [S.resolvent_apply (by simpa using hα), Real.fourier_real_eq_integral_exp_smul]
  unfold dampedOrbit
  have e : ∀ v : ℝ, Complex.exp (↑(-2 * Real.pi * v * (β / (2 * Real.pi))) * Complex.I) •
      (Ioi (0 : ℝ)).indicator (S.integrand (α : ℂ) x) v =
      (Ioi (0 : ℝ)).indicator (fun v => Complex.exp (↑(-2 * Real.pi * v * (β / (2 * Real.pi)))
        * Complex.I) • S.integrand (α : ℂ) x v) v := by
    intro v
    by_cases hv : v ∈ Ioi (0 : ℝ) <;> simp [hv]
  simp_rw [e]
  rw [integral_indicator measurableSet_Ioi]
  refine setIntegral_congr_fun measurableSet_Ioi (fun v _ => ?_)
  simp only [integrand, smul_smul, ← Complex.exp_add]
  congr 2
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp
  ring

omit [CompleteSpace H] in
/-- `β ↦ R(α + iβ) x` is continuous. -/
theorem continuous_resolvent_line {α : ℝ} (hα : 0 < α) (x : H) :
    Continuous fun β : ℝ => S.resolvent (α + β * Complex.I) x := by
  simp_rw [S.resolvent_eq_fourier hα]
  exact (continuous_fourier_of_integrable (S.integrable_dampedOrbit hα x)).comp
    (continuous_id.div_const _)

/-- **Plancherel energy identity** `∫_ℝ ‖R(α+iβ)x‖² dβ = 2π ∫₀^∞ e^{-2αt} ‖T(t)x‖² dt`. -/
theorem integral_sq_norm_resolvent_eq {α : ℝ} (hα : 0 < α) (x : H) :
    Integrable (fun β : ℝ => ‖S.resolvent (α + β * Complex.I) x‖ ^ 2) ∧
    ∫ β : ℝ, ‖S.resolvent (α + β * Complex.I) x‖ ^ 2
      = 2 * Real.pi * ∫ t, ‖S.dampedOrbit α x t‖ ^ 2 := by
  obtain ⟨hI, hE⟩ := integral_norm_sq_fourier_eq (S.integrable_dampedOrbit hα x)
    (S.memLp_dampedOrbit hα x)
  simp_rw [S.resolvent_eq_fourier hα]
  have h2pi : (2 * Real.pi) ≠ 0 := by positivity
  refine ⟨hI.comp_div h2pi, ?_⟩
  rw [Measure.integral_comp_div (fun ξ => ‖𝓕 (S.dampedOrbit α x) ξ‖ ^ 2) (2 * Real.pi), hE,
    abs_of_pos (by positivity), smul_eq_mul]

/-- `∫_ℝ ‖R(α+iβ) x‖² dβ ≤ (π/α) ‖x‖²`. -/
theorem integral_sq_norm_resolvent_le {α : ℝ} (hα : 0 < α) (x : H) :
    ∫ β : ℝ, ‖S.resolvent (α + β * Complex.I) x‖ ^ 2 ≤ Real.pi / α * ‖x‖ ^ 2 := by
  rw [(S.integral_sq_norm_resolvent_eq hα x).2]
  calc 2 * Real.pi * ∫ t, ‖S.dampedOrbit α x t‖ ^ 2 ≤ 2 * Real.pi * (‖x‖ ^ 2 / (2 * α)) := by
        gcongr; exact S.integral_sq_norm_dampedOrbit_le hα x
    _ = Real.pi / α * ‖x‖ ^ 2 := by field_simp


/-! ### The adjoint semigroup -/

/-- Strong continuity at `0` of the adjoint semigroup of a contraction semigroup on a Hilbert
space: `‖T(t)* y - y‖² ≤ 2 Re ⟪y, y - T(t) y⟫ → 0`. -/
theorem tendsto_adjoint_apply_zero (y : H) :
    Tendsto (fun t : ℝ≥0 => (ContinuousLinearMap.adjoint (S.operator t)) y) (𝓝 0) (𝓝 y) := by
  have hb : ∀ t : ℝ≥0, ‖(ContinuousLinearMap.adjoint (S.operator t)) y - y‖ ^ 2 ≤
      2 * RCLike.re ⟪y, y - S.operator t y⟫_ℂ := by
    intro t
    have h1 : ‖(ContinuousLinearMap.adjoint (S.operator t)) y‖ ≤ ‖y‖ := by
      refine (((ContinuousLinearMap.adjoint (S.operator t))).le_opNorm y).trans ?_
      rw [LinearIsometryEquiv.norm_map]
      exact mul_le_of_le_one_left (norm_nonneg y) (S.opNorm_le_one t)
    rw [@norm_sub_sq ℂ, ContinuousLinearMap.adjoint_inner_left, inner_sub_right, map_sub,
      inner_self_eq_norm_sq]
    nlinarith [norm_nonneg ((ContinuousLinearMap.adjoint (S.operator t)) y), norm_nonneg y]
  have hc : Tendsto (fun t : ℝ≥0 => 2 * RCLike.re ⟪y, y - S.operator t y⟫_ℂ) (𝓝 0) (𝓝 0) := by
    have hcont : Continuous fun t : ℝ≥0 => 2 * RCLike.re ⟪y, y - S.operator t y⟫_ℂ := by
      have := S.continuous_orbit y
      fun_prop
    have := hcont.tendsto 0
    simpa [S.operator_zero] using this
  have hsq : Tendsto (fun t : ℝ≥0 => ‖(ContinuousLinearMap.adjoint (S.operator t)) y - y‖ ^ 2) (𝓝 0) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc
      (fun t => by positivity) hb
  have hn : Tendsto (fun t : ℝ≥0 => ‖(ContinuousLinearMap.adjoint (S.operator t)) y - y‖) (𝓝 0) (𝓝 0) := by
    have := hsq.sqrt
    simpa [Real.sqrt_sq (norm_nonneg _)] using this
  exact tendsto_iff_norm_sub_tendsto_zero.2 hn

/-- Semigroup law for the adjoints (uses commutativity of `T(s)`, `T(t)`). -/
theorem adjoint_operator_add (s t : ℝ≥0) :
    (ContinuousLinearMap.adjoint (S.operator (s + t))) = ((ContinuousLinearMap.adjoint (S.operator s))).comp ((ContinuousLinearMap.adjoint (S.operator t))) := by
  rw [add_comm, S.operator_add, ContinuousLinearMap.adjoint_comp]

/-- The adjoint semigroup `T(t)*`; on a Hilbert space it is again a `C₀` contraction semigroup
(strong continuity at `0` follows from `‖T(t)*y - y‖² ≤ 2 Re ⟪y, y - T(t)y⟫`). -/
noncomputable def adjoint : ContractionSemigroup H where
  operator t := (ContinuousLinearMap.adjoint (S.operator t))
  operator_zero := by rw [S.operator_zero]; exact ContinuousLinearMap.adjoint_id
  operator_add := S.adjoint_operator_add
  opNorm_le_one t := by rw [LinearIsometryEquiv.norm_map]; exact S.opNorm_le_one t
  continuous_orbit y := by
    exact continuous_orbit_of_tendsto_zero
      (fun t => ContinuousLinearMap.adjoint (S.operator t))
      S.adjoint_operator_add
      (fun t => by rw [LinearIsometryEquiv.norm_map]; exact S.opNorm_le_one t)
      (fun z => S.tendsto_adjoint_apply_zero z) y

/-- The adjoint semigroup, unfolded. -/
@[simp] theorem adjoint_operator (t : ℝ≥0) :
    S.adjoint.operator t = ContinuousLinearMap.adjoint (S.operator t) := rfl

/-- `R(λ)* = R_{T*}(λ̄)`. -/
theorem inner_resolvent_left {lam : ℂ} (h : 0 < lam.re) (z y : H) :
    ⟪S.resolvent lam z, y⟫_ℂ = ⟪z, S.adjoint.resolvent (conj lam) y⟫_ℂ := by
  have h' : 0 < (conj lam).re := by simpa using h
  rw [S.resolvent_apply h, S.adjoint.resolvent_apply h',
    ← integral_inner (S.adjoint.integrableOn_integrand h' y) z,
    ← inner_conj_symm, ← integral_inner (S.integrableOn_integrand h z) y, ← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only [integrand, adjoint_operator, inner_smul_right, inner_conj_symm,
    ContinuousLinearMap.adjoint_inner_right, map_mul, ← Complex.exp_conj, map_neg,
    Complex.conj_ofReal]


/-- `conj (α + iβ) = α + i(-β)`. -/
theorem conj_line (α β : ℝ) :
    conj ((α : ℂ) + β * Complex.I) = α + ((-β : ℝ) : ℂ) * Complex.I := by
  apply Complex.ext <;> simp

/-- **Plancherel-type quadratic resolvent estimate** (Batty–Gomilko–Tomilov, `1810.11799`,
§4, Hilbert-space example after (4.1)–(4.2), with `K_A = 1`). -/
theorem integral_norm_inner_resolvent_sq_le {α : ℝ} (hα : 0 < α) (x y : H) :
    Integrable (fun β : ℝ =>
      ‖⟪S.resolvent (α + β * Complex.I) (S.resolvent (α + β * Complex.I) x), y⟫_ℂ‖) ∧
    ∫ β : ℝ, ‖⟪S.resolvent (α + β * Complex.I) (S.resolvent (α + β * Complex.I) x), y⟫_ℂ‖
      ≤ Real.pi / α * ‖x‖ * ‖y‖ := by
  set a : ℝ → ℝ := fun β => ‖S.resolvent (α + β * Complex.I) x‖ with ha_def
  set b : ℝ → ℝ := fun β => ‖S.adjoint.resolvent (α + β * Complex.I) y‖ with hb_def
  set b' : ℝ → ℝ := fun β => b (-β) with hb'_def
  have hre : ∀ β : ℝ, 0 < ((α : ℂ) + β * Complex.I).re := fun β => by simpa using hα
  have heq : ∀ β : ℝ,
      ⟪S.resolvent (α + β * Complex.I) (S.resolvent (α + β * Complex.I) x), y⟫_ℂ =
      ⟪S.resolvent (α + β * Complex.I) x,
        S.adjoint.resolvent (α + ((-β : ℝ) : ℂ) * Complex.I) y⟫_ℂ := by
    intro β; rw [S.inner_resolvent_left (hre β), conj_line]
  have hpt : ∀ β : ℝ,
      ‖⟪S.resolvent (α + β * Complex.I) (S.resolvent (α + β * Complex.I) x), y⟫_ℂ‖ ≤
      a β * b' β := by
    intro β; rw [heq]; exact norm_inner_le_norm _ _
  have ha2 := (S.integral_sq_norm_resolvent_eq hα x).1
  have hb2 := (S.adjoint.integral_sq_norm_resolvent_eq hα y).1
  have hb'2 : Integrable fun β => b' β ^ 2 := hb2.comp_neg
  have ha_le := S.integral_sq_norm_resolvent_le hα x
  have hb'_le : ∫ β, b' β ^ 2 ≤ Real.pi / α * ‖y‖ ^ 2 := by
    rw [integral_neg_eq_self (fun β => b β ^ 2)]
    exact S.adjoint.integral_sq_norm_resolvent_le hα y
  have hca : Continuous a := (S.continuous_resolvent_line hα x).norm
  have hcb' : Continuous b' := by
    have := (S.adjoint.continuous_resolvent_line hα y).comp continuous_neg
    exact this.norm
  have hcont : Continuous fun β : ℝ =>
      ‖⟪S.resolvent (α + β * Complex.I) (S.resolvent (α + β * Complex.I) x), y⟫_ℂ‖ := by
    simp_rw [heq]
    have h2 := (S.adjoint.continuous_resolvent_line hα y).comp continuous_neg
    exact ((S.continuous_resolvent_line hα x).inner h2).norm
  have hab : Integrable fun β => a β * b' β := by
    refine Integrable.mono' ((ha2.add hb'2).div_const 2) (hca.mul hcb').aestronglyMeasurable
      (ae_of_all _ fun β => ?_)
    have h0 : 0 ≤ a β * b' β := mul_nonneg (norm_nonneg _) (norm_nonneg _)
    rw [Real.norm_of_nonneg h0]
    simp only [Pi.add_apply]
    nlinarith [two_mul_le_add_sq (a β) (b' β)]
  have hI := hab.mono' hcont.aestronglyMeasurable
    (ae_of_all _ fun β => by rw [norm_norm]; exact hpt β)
  refine ⟨hI, ?_⟩
  have hmemA : MemLp a (ENNReal.ofReal 2) := by
    rw [show ENNReal.ofReal 2 = 2 by simp]
    refine (memLp_two_iff_integrable_sq_norm hca.aestronglyMeasurable).2 ?_
    simpa [Real.norm_eq_abs, sq_abs] using ha2
  have hmemB : MemLp b' (ENNReal.ofReal 2) := by
    rw [show ENNReal.ofReal 2 = 2 by simp]
    refine (memLp_two_iff_integrable_sq_norm hcb'.aestronglyMeasurable).2 ?_
    simpa [Real.norm_eq_abs, sq_abs] using hb'2
  have hH := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_of_all _ fun β => norm_nonneg _) (ae_of_all _ fun β => norm_nonneg _) hmemA hmemB
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at hH
  have hK : 0 ≤ Real.pi / α := by positivity
  calc ∫ β : ℝ, ‖⟪S.resolvent (α + β * Complex.I) (S.resolvent (α + β * Complex.I) x), y⟫_ℂ‖
      ≤ ∫ β, a β * b' β := integral_mono hI hab hpt
    _ ≤ Real.sqrt (∫ β, a β ^ 2) * Real.sqrt (∫ β, b' β ^ 2) := hH
    _ ≤ Real.sqrt (Real.pi / α * ‖x‖ ^ 2) * Real.sqrt (Real.pi / α * ‖y‖ ^ 2) := by
        gcongr
    _ = Real.pi / α * ‖x‖ * ‖y‖ := by
        rw [Real.sqrt_mul hK, Real.sqrt_mul hK, Real.sqrt_sq (norm_nonneg _),
          Real.sqrt_sq (norm_nonneg _)]
        have := Real.mul_self_sqrt hK
        calc √(Real.pi / α) * ‖x‖ * (√(Real.pi / α) * ‖y‖)
            = (√(Real.pi / α) * √(Real.pi / α)) * ‖x‖ * ‖y‖ := by ring
          _ = _ := by rw [this]


/-! ### `R(λ)` is the resolvent of the generator -/

/-- The domain `D(A)` of the generator: vectors whose difference quotients converge. -/
def generatorDomain : Set H :=
  {x | ∃ v : H, Tendsto (fun t : ℝ≥0 => (t : ℝ)⁻¹ • (S.operator t x - x)) (𝓝[>] 0) (𝓝 v)}

/-- The generator `A x = lim_{t → 0⁺} t⁻¹ (T(t) x - x)` (meaningful for `x ∈ D(A)`). -/
noncomputable def generator (x : H) : H :=
  limUnder (𝓝[>] (0 : ℝ≥0)) (fun t : ℝ≥0 => (t : ℝ)⁻¹ • (S.operator t x - x))

omit [CompleteSpace H] in
/-- Difference quotients of `x ∈ D(A)` converge to `A x`. -/
theorem tendsto_generator {x : H} (hx : x ∈ S.generatorDomain) :
    Tendsto (fun t : ℝ≥0 => (t : ℝ)⁻¹ • (S.operator t x - x)) (𝓝[>] 0) (𝓝 (S.generator x)) :=
  tendsto_nhds_limUnder hx

omit [CompleteSpace H] in
/-- Uniqueness of the generator limit. -/
theorem generator_eq_of_tendsto {x v : H}
    (h : Tendsto (fun t : ℝ≥0 => (t : ℝ)⁻¹ • (S.operator t x - x)) (𝓝[>] 0) (𝓝 v)) :
    S.generator x = v :=
  tendsto_nhds_unique (S.tendsto_generator ⟨v, h⟩) h

omit [CompleteSpace H] in
/-- `T(s)` and `T(t)` commute. -/
theorem operator_comm_apply (s t : ℝ≥0) (x : H) :
    S.operator s (S.operator t x) = S.operator t (S.operator s x) := by
  rw [← ContinuousLinearMap.comp_apply, ← S.operator_add, add_comm, S.operator_add,
    ContinuousLinearMap.comp_apply]

/-- `T(s)` commutes with `R(λ)`. -/
theorem operator_resolvent_comm {lam : ℂ} (h : 0 < lam.re) (s : ℝ≥0) (x : H) :
    S.operator s (S.resolvent lam x) = S.resolvent lam (S.operator s x) := by
  rw [S.resolvent_apply h, S.resolvent_apply h,
    ← (S.operator s).integral_comp_comm (S.integrableOn_integrand h x)]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only [integrand, map_smul, S.operator_comm_apply]

omit [CompleteSpace H] in
/-- Shift of the Laplace integrand under `T(s)`. -/
theorem integrand_add_shift (lam : ℂ) (x : H) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    S.operator s.toNNReal (S.integrand lam x t)
      = Complex.exp (lam * s) • S.integrand lam x (t + s) := by
  simp only [integrand, map_smul, smul_smul]
  rw [← Complex.exp_add, Real.toNNReal_add ht hs, add_comm t.toNNReal, S.operator_add]
  congr 2
  push_cast; ring

/-- Shift identity `T(s) R(λ) x = e^{λs} (R(λ) x - ∫₀ˢ e^{-λt} T(t) x dt)`. -/
theorem operator_resolvent {lam : ℂ} (h : 0 < lam.re) (x : H) {s : ℝ} (hs : 0 ≤ s) :
    S.operator s.toNNReal (S.resolvent lam x) = Complex.exp (lam * s) •
      (S.resolvent lam x - ∫ t in Ioc 0 s, S.integrand lam x t) := by
  have hI := S.integrableOn_integrand h x
  rw [S.resolvent_apply h, ← (S.operator s.toNNReal).integral_comp_comm hI]
  rw [setIntegral_congr_fun measurableSet_Ioi
    (fun t ht => S.integrand_add_shift lam x (le_of_lt (mem_Ioi.1 ht)) hs), integral_smul]
  congr 1
  have hsplit : ∫ t in Ioi 0, S.integrand lam x t =
      (∫ t in Ioc 0 s, S.integrand lam x t) + ∫ t in Ioi s, S.integrand lam x t := by
    rw [← setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hI.mono_set Ioc_subset_Ioi_self) (hI.mono_set (Ioi_subset_Ioi hs)),
      Ioc_union_Ioi_eq_Ioi hs]
  rw [hsplit, add_sub_cancel_left, ← integral_indicator measurableSet_Ioi,
    ← integral_indicator measurableSet_Ioi,
    ← integral_add_right_eq_self (μ := volume) (fun t => (Ioi s).indicator (S.integrand lam x) t) s]
  congr 1
  ext t
  by_cases ht : 0 < t
  · rw [indicator_of_mem (show t ∈ Ioi 0 from ht),
      indicator_of_mem (show t + s ∈ Ioi s by simp [ht])]
  · rw [indicator_of_notMem (show t ∉ Ioi 0 from ht),
      indicator_of_notMem (show t + s ∉ Ioi s by simpa using ht)]

/-- Difference quotients of `R(λ) x` converge to `λ R(λ) x - x` (right inverse property). -/
theorem tendsto_differenceQuotient_resolvent {lam : ℂ} (h : 0 < lam.re) (x : H) :
    Tendsto (fun t : ℝ≥0 => (t : ℝ)⁻¹ • (S.operator t (S.resolvent lam x) - S.resolvent lam x))
      (𝓝[>] 0) (𝓝 (lam • S.resolvent lam x - x)) := by
  set g : ℝ → H := S.integrand lam x
  have hg : Continuous g := S.continuous_integrand lam x
  -- slopes on the real line
  have h1 : Tendsto (fun r : ℝ => r⁻¹ • (Complex.exp (lam * r) - 1)) (𝓝[>] 0) (𝓝 lam) := by
    have hd : HasDerivAt (fun r : ℝ => Complex.exp (lam * r)) lam 0 := by
      have := (((hasDerivAt_id (0 : ℝ)).ofReal_comp).const_mul lam).cexp
      simpa using this
    have := hd.tendsto_slope.mono_left (nhdsWithin_mono (0 : ℝ) (show Ioi (0 : ℝ) ⊆ {0}ᶜ from fun r (hr : (0 : ℝ) < r) => ne_of_gt hr))
    refine this.congr' (Eventually.of_forall fun r => ?_)
    simp [slope_def_module]
  have h2 : Tendsto (fun r : ℝ => r⁻¹ • ∫ t in (0 : ℝ)..r, g t) (𝓝[>] 0) (𝓝 x) := by
    have hd := (hg.integral_hasStrictDerivAt 0 0).hasDerivAt
    have := hd.tendsto_slope.mono_left (nhdsWithin_mono (0 : ℝ) (show Ioi (0 : ℝ) ⊆ {0}ᶜ from fun r (hr : (0 : ℝ) < r) => ne_of_gt hr))
    have hg0 : g 0 = x := by simp [g, integrand, S.operator_zero]
    rw [hg0] at this
    refine this.congr' (Eventually.of_forall fun r => ?_)
    simp [slope_def_module]
  have h3 : Tendsto (fun r : ℝ => Complex.exp (lam * r)) (𝓝[>] 0) (𝓝 1) := by
    have : Continuous fun r : ℝ => Complex.exp (lam * r) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have hreal : Tendsto (fun r : ℝ => (r⁻¹ • (Complex.exp (lam * r) - 1)) • S.resolvent lam x
      - Complex.exp (lam * r) • (r⁻¹ • ∫ t in (0 : ℝ)..r, g t)) (𝓝[>] 0)
      (𝓝 (lam • S.resolvent lam x - x)) := by
    simpa using (h1.smul_const (S.resolvent lam x)).sub (h3.smul h2)
  have hcoe : Tendsto (fun t : ℝ≥0 => (t : ℝ)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · exact (NNReal.continuous_coe.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      exact NNReal.coe_pos.2 ht
  refine (hreal.comp hcoe).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have ht' : (0 : ℝ) ≤ t := t.2
  simp only [Function.comp_apply]
  have hop := S.operator_resolvent h x ht'
  rw [Real.toNNReal_coe] at hop
  rw [hop, intervalIntegral.integral_of_le ht']
  simp only [g, smul_sub, sub_smul, smul_assoc, one_smul]
  rw [smul_comm (Complex.exp (lam * ((t : ℝ) : ℂ))) ((t : ℝ)⁻¹)]
  abel

/-- `R(λ) x ∈ D(A)` for `Re λ > 0`. -/
theorem resolvent_mem_generatorDomain {lam : ℂ} (h : 0 < lam.re) (x : H) :
    S.resolvent lam x ∈ S.generatorDomain :=
  ⟨_, S.tendsto_differenceQuotient_resolvent h x⟩

/-- `A R(λ) x = λ R(λ) x - x` for `Re λ > 0`. -/
theorem generator_resolvent {lam : ℂ} (h : 0 < lam.re) (x : H) :
    S.generator (S.resolvent lam x) = lam • S.resolvent lam x - x :=
  S.generator_eq_of_tendsto (S.tendsto_differenceQuotient_resolvent h x)

/-- Left inverse: `R(λ)(λ f - A f) = f` for `f ∈ D(A)`.  (Proof: `R(λ)` commutes with the
difference quotients, which converge to `A f` on the one side and, by the right inverse
property, to `λ R(λ) f - f` on the other.) -/
theorem resolvent_smul_sub_generator {lam : ℂ} (h : 0 < lam.re) {f : H}
    (hf : f ∈ S.generatorDomain) :
    S.resolvent lam (lam • f - S.generator f) = f := by
  have h1 := ((S.resolvent lam).continuous.tendsto _).comp (S.tendsto_generator hf)
  have h2 := S.tendsto_differenceQuotient_resolvent h f
  have heq : (S.resolvent lam) ∘
      (fun t : ℝ≥0 => (t : ℝ)⁻¹ • (S.operator t f - f)) =
      fun t : ℝ≥0 => (t : ℝ)⁻¹ • (S.operator t (S.resolvent lam f) - S.resolvent lam f) := by
    funext t
    simp only [Function.comp_apply, ContinuousLinearMap.map_smul_of_tower, map_sub,
      S.operator_resolvent_comm h]
  rw [heq] at h1
  have hA : S.resolvent lam (S.generator f) = lam • S.resolvent lam f - f :=
    tendsto_nhds_unique h1 h2
  rw [map_sub, map_smul, hA]
  abel

/-- Normalised form of the estimate: `(2/π) α ∫_ℝ |⟪R(α+iβ)² x, y⟫| dβ ≤ 2 ‖x‖ ‖y‖`, i.e. the
constant `γ_A` of `1810.11799` §4 satisfies `γ_A ≤ 2 = 2 K_A²` for contraction semigroups. -/
theorem two_div_pi_mul_integral_le {α : ℝ} (hα : 0 < α) (x y : H) :
    2 / Real.pi * α *
      ∫ β : ℝ, ‖⟪S.resolvent (α + β * Complex.I) (S.resolvent (α + β * Complex.I) x), y⟫_ℂ‖
      ≤ 2 * ‖x‖ * ‖y‖ := by
  have h := (S.integral_norm_inner_resolvent_sq_le hα x y).2
  have hc : 0 ≤ 2 / Real.pi * α := by positivity
  calc 2 / Real.pi * α * _ ≤ 2 / Real.pi * α * (Real.pi / α * ‖x‖ * ‖y‖) :=
        mul_le_mul_of_nonneg_left h hc
    _ = 2 * ‖x‖ * ‖y‖ := by field_simp

end ContractionSemigroup

/-! ### Sharpness: the trivial semigroup -/

/-- The trivial semigroup `T(t) = I`. -/
noncomputable def trivialSemigroup : ContractionSemigroup H where
  operator _ := ContinuousLinearMap.id ℂ H
  operator_zero := rfl
  operator_add _ _ := rfl
  opNorm_le_one _ := ContinuousLinearMap.norm_id_le
  continuous_orbit _ := continuous_const

/-- For `T(t) = I`, `R(λ) = λ⁻¹`. -/
theorem trivialSemigroup_resolvent {lam : ℂ} (h : 0 < lam.re) (x : H) :
    (trivialSemigroup (H := H)).resolvent lam x = lam⁻¹ • x := by
  rw [ContractionSemigroup.resolvent_apply _ h]
  simp only [ContractionSemigroup.integrand, trivialSemigroup, ContinuousLinearMap.id_apply]
  rw [integral_smul_const]
  congr 1
  have hlam : lam ≠ 0 := fun h0 => by simp [h0] at h
  have := integral_exp_mul_complex_Ioi (a := -lam) (by simpa using h) 0
  simp only [neg_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero] at this
  rw [this]
  field_simp

/-- The constant `π/α` is attained: for `T(t) = I` on `ℂ`,
`∫_ℝ |⟪R(α+iβ)² 1, 1⟫| dβ = ∫_ℝ dβ / (α² + β²) = π/α`. -/
theorem integral_norm_inner_resolvent_sq_trivial {α : ℝ} (hα : 0 < α) :
    ∫ β : ℝ, ‖⟪(trivialSemigroup (H := ℂ)).resolvent (α + β * Complex.I)
      ((trivialSemigroup (H := ℂ)).resolvent (α + β * Complex.I) 1), 1⟫_ℂ‖ = Real.pi / α := by
  have hre : ∀ β : ℝ, 0 < ((α : ℂ) + β * Complex.I).re := fun β => by simpa using hα
  have hpt : ∀ β : ℝ, ‖⟪(trivialSemigroup (H := ℂ)).resolvent (α + β * Complex.I)
      ((trivialSemigroup (H := ℂ)).resolvent (α + β * Complex.I) 1), 1⟫_ℂ‖
      = (α ^ 2)⁻¹ * (1 + (β / α) ^ 2)⁻¹ := by
    intro β
    rw [trivialSemigroup_resolvent (hre β), trivialSemigroup_resolvent (hre β)]
    have hnorm : ‖(α : ℂ) + β * Complex.I‖ ^ 2 = α ^ 2 + β ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
    simp only [smul_eq_mul, mul_one]
    simp only [RCLike.inner_apply, norm_mul, norm_inv, one_mul, Complex.norm_conj] at *
    rw [← pow_two, ← inv_pow, inv_pow, hnorm]
    have hα2 : α ^ 2 ≠ 0 := by positivity
    field_simp
  simp_rw [hpt]
  rw [integral_const_mul, Measure.integral_comp_div (fun t => (1 + t ^ 2)⁻¹) α,
    integral_univ_inv_one_add_sq, abs_of_pos hα, smul_eq_mul]
  field_simp

end OperatorTheoryNotes.PlancherelResolventSquareFunction
