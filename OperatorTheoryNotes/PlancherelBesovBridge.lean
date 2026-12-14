import OperatorTheoryNotes.PlancherelResolventSquareFunction
import OperatorTheoryNotes.AnalyticBesovCalculus

/-!
# The Besov calculus of a Hilbert-space contraction semigroup

Let `(T(t))_{t ≥ 0}` be a `C₀` contraction semigroup on a complex Hilbert space `H`, with
generator `A` (`T(t) = e^{tA}`) and resolvent `R(λ) = (λ - A)⁻¹`, `Re λ > 0`, as in
`PlancherelResolventSquareFunction`. Write `B = -A` (the accretive operator of
Batty–Gomilko–Tomilov, Math. Ann. 379 (2021) 23–93, arXiv:1810.11799; numbering as in arXiv v3), so that `(z + B)⁻¹ = R(z)`.

For a symbol `f` in the analytic Besov algebra (`MemBesov f`) we define the sesquilinear form of
1810.11799, §4 (formula (4.10), the operator version of the reproducing formula of §2),
`B_f(x, y) = conj f(∞) ⟪x, y⟫ - (2/π) ∫_{α>0} ∫_ℝ α conj f'(α - iβ) ⟪R(α+iβ)² x, y⟫ dβ dα`,
which is the formula `⟪f(B) x, y⟫` with
`f(B) = f(∞) - (2/π) ∫_{α>0} ∫_ℝ α f'(α+iβ) R(α-iβ)² dβ dα` after the substitution `β ↦ -β`.
The double integral is a Lebesgue integral on `(0, ∞) × ℝ`; its integrand is continuous there
(the resolvent is norm-continuous on the right half-plane by the resolvent identity) and is
absolutely integrable by the Plancherel square-function estimate
`∫_ℝ |⟪R(α+iβ)² x, y⟫| dβ ≤ (π/α) ‖x‖ ‖y‖` together with
`|f'(α - iβ)| ≤ colSup f α` and `∫ colSup f < ∞`. The limit `f(∞) = lim_{t → +∞} f(t)` exists for
every Besov symbol (`tendsto_valueAtInfinity`).

Main results:

* `resolvent_sub_apply`, `norm_resolvent_sub_le`, `continuousAt_resolvent`: the resolvent
  identity and norm continuity of `R` on `{Re λ > 0}`;
* `tendsto_valueAtInfinity`, `norm_valueAtInfinity_le`: existence and bound of `f(∞)`;
* `integrable_besovIntegrand`, `norm_besovPairing_le`: absolute convergence of the double
  integral and the bound `|∫∫| ≤ π ‖f‖_{B₀} ‖x‖ ‖y‖`;
* `besovGenerator S`: a `HilbertBesovGenerator H` with constant `C_A = 2`, whose form is the
  above form for every Besov symbol (`besovGenerator_form_of_memBesov`), with `form_bound`
  proved (no hypothesis);
* `inner_bCalculus_besovGenerator`, `inner_bCalculus_besovGenerator'`: the explicit formula for
  `⟪f(B) x, y⟫` as an iterated integral (in both normalisations);
* `norm_bCalculus_besovGenerator_le`: `‖f(B)‖ ≤ ‖f‖_∞ + 2 ‖f‖_{B₀} ≤ 2 ‖f‖_B`;
* `bCalculus_besovGenerator_const`: constants are mapped to scalar operators.

For symbols outside the Besov class the form is set to `0` (the structure is indexed by all
functions `ℂ → ℂ`).

Not formalized here: that `bCalculus` is an algebra homomorphism and that it maps
`z ↦ (z + μ)⁻¹` to `R(μ)` (this requires the scalar reproducing formula of 1810.11799, §2).
-/

namespace OperatorTheoryNotes.PlancherelBesovBridge

open MeasureTheory Set Filter Topology ComplexConjugate
open scoped InnerProductSpace ComplexInnerProductSpace NNReal
open OperatorTheoryNotes.PlancherelResolventSquareFunction
open OperatorTheoryNotes.AnalyticBesovCalculus

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### The resolvent identity and norm continuity of the resolvent -/

section Resolvent

variable (S : ContractionSemigroup H)

/-- The resolvent identity `R(λ) x - R(μ) x = (μ - λ) R(λ) R(μ) x` for `Re λ, Re μ > 0`. -/
theorem resolvent_sub_apply {l m : ℂ} (hl : 0 < l.re) (hm : 0 < m.re) (x : H) :
    S.resolvent l x - S.resolvent m x = (m - l) • S.resolvent l (S.resolvent m x) := by
  have h1 := S.resolvent_smul_sub_generator hl (S.resolvent_mem_generatorDomain hm x)
  rw [S.generator_resolvent hm x] at h1
  have e : l • S.resolvent m x - (m • S.resolvent m x - x) = (l - m) • S.resolvent m x + x := by
    rw [sub_smul]; abel
  rw [e, map_add, map_smul] at h1
  set u := S.resolvent m x
  set v := S.resolvent l u
  rw [← h1, sub_smul, sub_smul]
  abel

/-- `‖R(λ) - R(μ)‖ ≤ |μ - λ| / (Re λ · Re μ)`. -/
theorem norm_resolvent_sub_le {l m : ℂ} (hl : 0 < l.re) (hm : 0 < m.re) :
    ‖S.resolvent l - S.resolvent m‖ ≤ ‖m - l‖ * (l.re⁻¹ * m.re⁻¹) := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (norm_nonneg _) (mul_nonneg (inv_nonneg.2 hl.le) (inv_nonneg.2 hm.le)))
    fun x => ?_
  rw [FunLike.coe_sub, Pi.sub_apply, resolvent_sub_apply S hl hm, norm_smul]
  have h1 := S.norm_resolvent_apply_le hl (S.resolvent m x)
  have h2 := S.norm_resolvent_apply_le hm x
  have h3 : ‖S.resolvent l (S.resolvent m x)‖ ≤ l.re⁻¹ * (m.re⁻¹ * ‖x‖) :=
    h1.trans (mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hl.le))
  calc ‖m - l‖ * ‖S.resolvent l (S.resolvent m x)‖
      ≤ ‖m - l‖ * (l.re⁻¹ * (m.re⁻¹ * ‖x‖)) := mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
    _ = ‖m - l‖ * (l.re⁻¹ * m.re⁻¹) * ‖x‖ := by ring

/-- The resolvent is norm-continuous on the open right half-plane. -/
theorem continuousAt_resolvent {m : ℂ} (hm : 0 < m.re) : ContinuousAt S.resolvent m := by
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hev : ∀ᶠ l in 𝓝 m, m.re / 2 < l.re :=
    (Complex.continuous_re.tendsto m).eventually (lt_mem_nhds (by linarith))
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (g := fun l => ‖m - l‖ * ((m.re / 2)⁻¹ * m.re⁻¹)) ?_
  · filter_upwards [hev] with l hl
    have hl0 : 0 < l.re := by linarith
    refine (norm_resolvent_sub_le S hl0 hm).trans ?_
    gcongr
  · have : Tendsto (fun l => ‖m - l‖) (𝓝 m) (𝓝 0) := by
      simpa using (continuous_sub_left m).norm.tendsto m
    simpa using this.mul_const ((m.re / 2)⁻¹ * m.re⁻¹)

end Resolvent

/-! ### Besov symbols: derivative and value at infinity -/

section Symbol

variable {f : ℂ → ℂ}

theorem ofReal_mem_Cplus {t : ℝ} (ht : 0 < t) : (t : ℂ) ∈ Cplus := by
  simpa [Cplus] using ht

/-- The derivative of a Besov symbol is continuous on the right half-plane. -/
theorem continuousOn_deriv (hf : MemBesov f) : ContinuousOn (deriv f) Cplus :=
  ((hf.diff.analyticOnNhd isOpen_Cplus).deriv).continuousOn

/-- `|f'(α + iβ)| ≤ colSup f α`. -/
theorem norm_deriv_le_colSup (hf : MemBesov f) {α : ℝ} (hα : 0 < α) (β : ℝ) :
    ‖deriv f ((α : ℂ) + (β : ℂ) * Complex.I)‖ ≤ colSup f α :=
  le_ciSup (hf.bddCol α hα) β

theorem norm_deriv_ofReal_le (hf : MemBesov f) {t : ℝ} (ht : 0 < t) :
    ‖deriv f (t : ℂ)‖ ≤ colSup f t := by
  simpa using norm_deriv_le_colSup hf ht 0

/-- The value at infinity `f(∞) = lim_{t → +∞} f(t)` (along the real axis). -/
noncomputable def valueAtInfinity (f : ℂ → ℂ) : ℂ := limUnder atTop (fun t : ℝ => f t)

/-- For a Besov symbol, `f(t)` converges as `t → +∞`: `f(t) - f(1) = ∫_1^t f'` and
`|f'(u)| ≤ colSup f u` is integrable. -/
theorem tendsto_valueAtInfinity (hf : MemBesov f) :
    Tendsto (fun t : ℝ => f t) atTop (𝓝 (valueAtInfinity f)) := by
  set g : ℝ → ℂ := fun u => deriv f u with hg
  have hgc : ContinuousOn g (Ioi 0) :=
    (continuousOn_deriv hf).comp Complex.continuous_ofReal.continuousOn
      (fun u hu => ofReal_mem_Cplus hu)
  have hgi : IntegrableOn g (Ioi 1) := by
    refine Integrable.mono' (hf.integ.mono_set (Ioi_subset_Ioi zero_le_one))
      ((hgc.mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact norm_deriv_ofReal_le hf (lt_trans zero_lt_one hu)
  have hderiv : ∀ t : ℝ, 0 < t → HasDerivAt (fun s : ℝ => f s) (g t) t := fun t ht =>
    ((hf.diff.differentiableAt (isOpen_Cplus.mem_nhds (ofReal_mem_Cplus ht))).hasDerivAt).comp_ofReal
  have hT := intervalIntegral_tendsto_integral_Ioi 1 hgi tendsto_id
  have hlim : Tendsto (fun t : ℝ => f t) atTop (𝓝 (f (1 : ℝ) + ∫ u in Ioi (1 : ℝ), g u)) := by
    refine (tendsto_const_nhds.add hT).congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have hsub : uIcc (1 : ℝ) t ⊆ Ioi 0 := by
      intro s hs
      rw [uIcc_of_le ht] at hs
      exact lt_of_lt_of_le zero_lt_one hs.1
    rw [id, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs => hderiv s (hsub hs))
      ((hgc.mono hsub).intervalIntegrable)]
    ring
  rw [valueAtInfinity, hlim.limUnder_eq]
  exact hlim

/-- `|f(∞)| ≤ ‖f‖_∞`. -/
theorem norm_valueAtInfinity_le (hf : MemBesov f) : ‖valueAtInfinity f‖ ≤ supNorm f := by
  refine le_of_tendsto (tendsto_valueAtInfinity hf).norm ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  exact norm_le_supNorm hf.bddSup ⟨t, ofReal_mem_Cplus ht⟩

theorem valueAtInfinity_const (c : ℂ) : valueAtInfinity (fun _ => c) = c :=
  tendsto_const_nhds.limUnder_eq

end Symbol

/-! ### The Besov double integral -/

section Pairing

variable (S : ContractionSemigroup H) (f : ℂ → ℂ) (x y : H)

/-- The integrand `α · conj f'(α - iβ) · ⟪R(α+iβ)² x, y⟫` on `(α, β) ∈ ℝ × ℝ`. -/
noncomputable def besovIntegrand (p : ℝ × ℝ) : ℂ :=
  (p.1 : ℂ) * conj (deriv f ((p.1 : ℂ) + ((-p.2 : ℝ) : ℂ) * Complex.I)) *
    ⟪S.resolvent ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)
      (S.resolvent ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) x), y⟫_ℂ

/-- The measure `dα dβ` on `(0, ∞) × ℝ`. -/
noncomputable def besovMeasure : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure ℝ)

/-- The Besov double integral `∫_{α>0} ∫_ℝ α conj f'(α - iβ) ⟪R(α+iβ)² x, y⟫ dβ dα`. -/
noncomputable def besovPairing : ℂ := ∫ p, besovIntegrand S f x y p ∂besovMeasure

variable {f}

theorem continuousAt_besovIntegrand (hf : MemBesov f) {p : ℝ × ℝ} (hp : 0 < p.1) :
    ContinuousAt (besovIntegrand S f x y) p := by
  have hl : ContinuousAt (fun q : ℝ × ℝ => (q.1 : ℂ) + (q.2 : ℂ) * Complex.I) p := by fun_prop
  have hR : ContinuousAt (fun q : ℝ × ℝ => S.resolvent ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I)) p :=
    ContinuousAt.comp (g := S.resolvent) (continuousAt_resolvent S (by simpa using hp)) hl
  have hRR : ContinuousAt (fun q : ℝ × ℝ => S.resolvent ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I)
      (S.resolvent ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I) x)) p :=
    hR.clm_apply (hR.clm_apply continuousAt_const)
  have hl' : ContinuousAt (fun q : ℝ × ℝ => (q.1 : ℂ) + ((-q.2 : ℝ) : ℂ) * Complex.I) p := by
    fun_prop
  have hD : ContinuousAt (fun q : ℝ × ℝ => deriv f ((q.1 : ℂ) + ((-q.2 : ℝ) : ℂ) * Complex.I)) p :=
    ContinuousAt.comp (g := deriv f)
      ((continuousOn_deriv hf).continuousAt (isOpen_Cplus.mem_nhds (mem_Cplus_of_pos hp))) hl'
  have hcD : ContinuousAt
      (fun q : ℝ × ℝ => conj (deriv f ((q.1 : ℂ) + ((-q.2 : ℝ) : ℂ) * Complex.I))) p :=
    ContinuousAt.comp (g := fun z : ℂ => conj z) Complex.continuous_conj.continuousAt hD
  have h1 : ContinuousAt (fun q : ℝ × ℝ => (q.1 : ℂ)) p := by fun_prop
  exact (h1.mul hcD).mul (hRR.inner continuousAt_const)

theorem continuous_besovIntegrand_section (hf : MemBesov f) {α : ℝ} (hα : 0 < α) :
    Continuous fun β : ℝ => besovIntegrand S f x y (α, β) :=
  continuous_iff_continuousAt.2 fun β =>
    ContinuousAt.comp (g := besovIntegrand S f x y)
      (continuousAt_besovIntegrand S x y hf (p := (α, β)) hα) (by fun_prop)

omit [CompleteSpace H] in
theorem norm_besovIntegrand_le (hf : MemBesov f) {α : ℝ} (hα : 0 < α) (β : ℝ) :
    ‖besovIntegrand S f x y (α, β)‖ ≤ α * colSup f α *
      ‖⟪S.resolvent ((α : ℂ) + (β : ℂ) * Complex.I)
        (S.resolvent ((α : ℂ) + (β : ℂ) * Complex.I) x), y⟫_ℂ‖ := by
  simp only [besovIntegrand, norm_mul, Complex.norm_conj, Complex.norm_real,
    Real.norm_of_nonneg hα.le]
  gcongr
  exact norm_deriv_le_colSup hf hα (-β)

theorem integrable_besovIntegrand_section (hf : MemBesov f) {α : ℝ} (hα : 0 < α) :
    Integrable fun β : ℝ => besovIntegrand S f x y (α, β) :=
  Integrable.mono' ((S.integral_norm_inner_resolvent_sq_le hα x y).1.const_mul (α * colSup f α))
    (continuous_besovIntegrand_section S x y hf hα).aestronglyMeasurable
    (ae_of_all _ fun β => norm_besovIntegrand_le S x y hf hα β)

/-- Inner integral bound: `∫_ℝ |integrand(α, β)| dβ ≤ π ‖x‖ ‖y‖ colSup f α` (Plancherel). -/
theorem integral_norm_besovIntegrand_le (hf : MemBesov f) {α : ℝ} (hα : 0 < α) :
    ∫ β : ℝ, ‖besovIntegrand S f x y (α, β)‖ ≤ Real.pi * ‖x‖ * ‖y‖ * colSup f α := by
  have hP := S.integral_norm_inner_resolvent_sq_le hα x y
  have hc : 0 ≤ α * colSup f α := mul_nonneg hα.le (colSup_nonneg f α)
  calc ∫ β : ℝ, ‖besovIntegrand S f x y (α, β)‖
      ≤ ∫ β : ℝ, α * colSup f α * ‖⟪S.resolvent ((α : ℂ) + (β : ℂ) * Complex.I)
          (S.resolvent ((α : ℂ) + (β : ℂ) * Complex.I) x), y⟫_ℂ‖ :=
        integral_mono (integrable_besovIntegrand_section S x y hf hα).norm
          (hP.1.const_mul _) (fun β => norm_besovIntegrand_le S x y hf hα β)
    _ = α * colSup f α * ∫ β : ℝ, ‖⟪S.resolvent ((α : ℂ) + (β : ℂ) * Complex.I)
          (S.resolvent ((α : ℂ) + (β : ℂ) * Complex.I) x), y⟫_ℂ‖ := integral_const_mul _ _
    _ ≤ α * colSup f α * (Real.pi / α * ‖x‖ * ‖y‖) := mul_le_mul_of_nonneg_left hP.2 hc
    _ = Real.pi * ‖x‖ * ‖y‖ * colSup f α := by field_simp

theorem besovMeasure_eq :
    besovMeasure = (volume : Measure (ℝ × ℝ)).restrict (Ioi (0 : ℝ) ×ˢ univ) := by
  rw [besovMeasure, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]

theorem aestronglyMeasurable_besovIntegrand (hf : MemBesov f) :
    AEStronglyMeasurable (besovIntegrand S f x y) besovMeasure := by
  rw [besovMeasure_eq]
  refine ContinuousOn.aestronglyMeasurable (fun p hp => ?_)
    (measurableSet_Ioi.prod MeasurableSet.univ)
  exact (continuousAt_besovIntegrand S x y hf (mem_prod.1 hp).1).continuousWithinAt

/-- **Absolute convergence** of the Besov double integral on `(0, ∞) × ℝ`. -/
theorem integrable_besovIntegrand (hf : MemBesov f) :
    Integrable (besovIntegrand S f x y) besovMeasure := by
  have hm := aestronglyMeasurable_besovIntegrand S x y hf
  rw [besovMeasure] at hm ⊢
  rw [integrable_prod_iff hm]
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with α hα
    exact integrable_besovIntegrand_section S x y hf hα
  · refine Integrable.mono' (hf.integ.const_mul (Real.pi * ‖x‖ * ‖y‖))
      hm.norm.integral_prod_right' ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with α hα
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact integral_norm_besovIntegrand_le S x y hf hα

/-- Fubini: the double integral is the iterated integral. -/
theorem besovPairing_eq_iterated (hf : MemBesov f) :
    besovPairing S f x y =
      ∫ α in Ioi (0 : ℝ), ∫ β : ℝ, (α : ℂ) *
        conj (deriv f ((α : ℂ) + ((-β : ℝ) : ℂ) * Complex.I)) *
        ⟪S.resolvent ((α : ℂ) + (β : ℂ) * Complex.I)
          (S.resolvent ((α : ℂ) + (β : ℂ) * Complex.I) x), y⟫_ℂ :=
  integral_prod _ (integrable_besovIntegrand S x y hf)

/-- **Main estimate**: `|∫∫| ≤ π ‖f‖_{B₀} ‖x‖ ‖y‖`. -/
theorem norm_besovPairing_le (hf : MemBesov f) :
    ‖besovPairing S f x y‖ ≤ Real.pi * b0Seminorm f * ‖x‖ * ‖y‖ := by
  have hI := integrable_besovIntegrand S x y hf
  rw [besovMeasure] at hI
  calc ‖besovPairing S f x y‖
      ≤ ∫ p, ‖besovIntegrand S f x y p‖ ∂besovMeasure := norm_integral_le_integral_norm _
    _ = ∫ α in Ioi (0 : ℝ), ∫ β : ℝ, ‖besovIntegrand S f x y (α, β)‖ :=
        integral_prod _ hI.norm
    _ ≤ ∫ α in Ioi (0 : ℝ), Real.pi * ‖x‖ * ‖y‖ * colSup f α := by
        refine integral_mono_ae hI.norm.integral_prod_left
          (hf.integ.const_mul (Real.pi * ‖x‖ * ‖y‖)) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with α hα
        exact integral_norm_besovIntegrand_le S x y hf hα
    _ = Real.pi * b0Seminorm f * ‖x‖ * ‖y‖ := by
        rw [integral_const_mul, b0Seminorm]; ring

/-! Sesquilinearity of the double integral. -/

variable (f)

omit [CompleteSpace H] in
theorem besovIntegrand_add_left (x' : H) (p : ℝ × ℝ) :
    besovIntegrand S f (x + x') y p = besovIntegrand S f x y p + besovIntegrand S f x' y p := by
  simp only [besovIntegrand, map_add, inner_add_left]; ring

omit [CompleteSpace H] in
theorem besovIntegrand_smul_left (c : ℂ) (p : ℝ × ℝ) :
    besovIntegrand S f (c • x) y p = conj c * besovIntegrand S f x y p := by
  simp only [besovIntegrand, map_smul, inner_smul_left]; ring

omit [CompleteSpace H] in
theorem besovIntegrand_add_right (y' : H) (p : ℝ × ℝ) :
    besovIntegrand S f x (y + y') p = besovIntegrand S f x y p + besovIntegrand S f x y' p := by
  simp only [besovIntegrand, inner_add_right]; ring

omit [CompleteSpace H] in
theorem besovIntegrand_smul_right (c : ℂ) (p : ℝ × ℝ) :
    besovIntegrand S f x (c • y) p = c * besovIntegrand S f x y p := by
  simp only [besovIntegrand, inner_smul_right]; ring

end Pairing

/-! ### The Besov form and the `HilbertBesovGenerator` instance -/

section Form

variable (S : ContractionSemigroup H) {f : ℂ → ℂ}

/-- The scalar form `conj f(∞) ⟪x, y⟫ - (2/π) ∫∫ α conj f'(α - iβ) ⟪R(α+iβ)² x, y⟫`. -/
noncomputable def besovFormFun (f : ℂ → ℂ) (x y : H) : ℂ :=
  conj (valueAtInfinity f) * ⟪x, y⟫_ℂ - ((2 / Real.pi : ℝ) : ℂ) * besovPairing S f x y

theorem norm_besovFormFun_le (hf : MemBesov f) (x y : H) :
    ‖besovFormFun S f x y‖ ≤ (supNorm f + 2 * b0Seminorm f) * ‖x‖ * ‖y‖ := by
  have h1 : ‖conj (valueAtInfinity f) * ⟪x, y⟫_ℂ‖ ≤ supNorm f * ‖x‖ * ‖y‖ := by
    rw [norm_mul, Complex.norm_conj, mul_assoc]
    exact mul_le_mul (norm_valueAtInfinity_le hf) (norm_inner_le_norm x y)
      (norm_nonneg _) (supNorm_nonneg f)
  have h2 : ‖((2 / Real.pi : ℝ) : ℂ) * besovPairing S f x y‖ ≤ 2 * b0Seminorm f * ‖x‖ * ‖y‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    calc 2 / Real.pi * ‖besovPairing S f x y‖
        ≤ 2 / Real.pi * (Real.pi * b0Seminorm f * ‖x‖ * ‖y‖) :=
          mul_le_mul_of_nonneg_left (norm_besovPairing_le S x y hf) (by positivity)
      _ = 2 * b0Seminorm f * ‖x‖ * ‖y‖ := by field_simp
  calc ‖besovFormFun S f x y‖ ≤ supNorm f * ‖x‖ * ‖y‖ + 2 * b0Seminorm f * ‖x‖ * ‖y‖ :=
        (norm_sub_le _ _).trans (add_le_add h1 h2)
    _ = (supNorm f + 2 * b0Seminorm f) * ‖x‖ * ‖y‖ := by ring

/-- The Besov form of a Besov symbol as a bounded sesquilinear form. -/
noncomputable def besovForm (hf : MemBesov f) : H →L⋆[ℂ] H →L[ℂ] ℂ :=
  (LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) (besovFormFun S f)
    (fun x x' y => by
      simp only [besovFormFun, besovPairing, besovIntegrand_add_left, inner_add_left]
      rw [integral_add (integrable_besovIntegrand S x y hf) (integrable_besovIntegrand S x' y hf)]
      ring)
    (fun c x y => by
      simp only [besovFormFun, besovPairing, besovIntegrand_smul_left, inner_smul_left,
        integral_const_mul, smul_eq_mul]
      ring)
    (fun x y y' => by
      simp only [besovFormFun, besovPairing, besovIntegrand_add_right, inner_add_right]
      rw [integral_add (integrable_besovIntegrand S x y hf) (integrable_besovIntegrand S x y' hf)]
      ring)
    (fun c x y => by
      simp only [besovFormFun, besovPairing, besovIntegrand_smul_right, inner_smul_right,
        integral_const_mul, smul_eq_mul, RingHom.id_apply]
      ring)).mkContinuous₂ (supNorm f + 2 * b0Seminorm f) (norm_besovFormFun_le S hf)

theorem besovForm_apply (hf : MemBesov f) (x y : H) :
    besovForm S hf x y = besovFormFun S f x y := rfl

theorem norm_besovForm_le (hf : MemBesov f) :
    ‖besovForm S hf‖ ≤ supNorm f + 2 * b0Seminorm f :=
  LinearMap.mkContinuous₂_norm_le _
    (add_nonneg (supNorm_nonneg f) (mul_nonneg zero_le_two (b0Seminorm_nonneg f))) _

theorem supNorm_add_two_b0_le (f : ℂ → ℂ) : supNorm f + 2 * b0Seminorm f ≤ 2 * bNorm f := by
  have := supNorm_nonneg f
  rw [bNorm]; linarith

open Classical in
/-- **The Besov generator of a `C₀` contraction semigroup on a Hilbert space.**  Its form is the
Batty–Gomilko–Tomilov form built from the resolvent of the semigroup (`besovForm`) on Besov
symbols and `0` otherwise; `C_A = 2`, and `form_bound` is proved from the Plancherel estimate. -/
noncomputable def besovGenerator (S : ContractionSemigroup H) : HilbertBesovGenerator H where
  C_A := 2
  C_A_nonneg := zero_le_two
  form f := if hf : MemBesov f then besovForm S hf else 0
  form_bound f := by
    by_cases hf : MemBesov f
    · simp only [hf, dite_true]
      exact (norm_besovForm_le S hf).trans (supNorm_add_two_b0_le f)
    · simp only [hf, dite_false]
      have h2 : (0 : ℝ) ≤ 2 * bNorm f := mul_nonneg zero_le_two (bNorm_nonneg f)
      exact (ContinuousLinearMap.opNorm_zero).le.trans h2

theorem besovGenerator_form_of_memBesov (hf : MemBesov f) :
    (besovGenerator S).form f = besovForm S hf := by
  simp only [besovGenerator, hf, dite_true]

/-- `⟪f(B) x, y⟫ = conj f(∞) ⟪x, y⟫ - (2/π) ∫_{α>0} ∫_ℝ α conj f'(α - iβ) ⟪R(α+iβ)² x, y⟫ dβ dα`
for every Besov symbol. -/
theorem inner_bCalculus_besovGenerator (hf : MemBesov f) (x y : H) :
    ⟪(besovGenerator S).bCalculus f x, y⟫_ℂ =
      conj (valueAtInfinity f) * ⟪x, y⟫_ℂ - ((2 / Real.pi : ℝ) : ℂ) *
        ∫ α in Ioi (0 : ℝ), ∫ β : ℝ, (α : ℂ) *
          conj (deriv f ((α : ℂ) + ((-β : ℝ) : ℂ) * Complex.I)) *
          ⟪S.resolvent ((α : ℂ) + (β : ℂ) * Complex.I)
            (S.resolvent ((α : ℂ) + (β : ℂ) * Complex.I) x), y⟫_ℂ := by
  rw [HilbertBesovGenerator.bCalculus_inner, besovGenerator_form_of_memBesov S hf,
    besovForm_apply, besovFormFun, besovPairing_eq_iterated S x y hf]

/-- The same identity in the normalisation of 1810.11799, (4.10) (substitute `β ↦ -β`):
`⟪f(B) x, y⟫ = conj f(∞) ⟪x, y⟫ - (2/π) ∫_{α>0} ∫_ℝ α conj f'(α + iβ) ⟪R(α - iβ)² x, y⟫ dβ dα`. -/
theorem inner_bCalculus_besovGenerator' (hf : MemBesov f) (x y : H) :
    ⟪(besovGenerator S).bCalculus f x, y⟫_ℂ =
      conj (valueAtInfinity f) * ⟪x, y⟫_ℂ - ((2 / Real.pi : ℝ) : ℂ) *
        ∫ α in Ioi (0 : ℝ), ∫ β : ℝ, (α : ℂ) *
          conj (deriv f ((α : ℂ) + (β : ℂ) * Complex.I)) *
          ⟪S.resolvent ((α : ℂ) - (β : ℂ) * Complex.I)
            (S.resolvent ((α : ℂ) - (β : ℂ) * Complex.I) x), y⟫_ℂ := by
  have key : ∀ α : ℝ, (∫ β : ℝ, (α : ℂ) *
        conj (deriv f ((α : ℂ) + ((-β : ℝ) : ℂ) * Complex.I)) *
        ⟪S.resolvent ((α : ℂ) + (β : ℂ) * Complex.I)
          (S.resolvent ((α : ℂ) + (β : ℂ) * Complex.I) x), y⟫_ℂ) =
      ∫ β : ℝ, (α : ℂ) * conj (deriv f ((α : ℂ) + (β : ℂ) * Complex.I)) *
        ⟪S.resolvent ((α : ℂ) - (β : ℂ) * Complex.I)
          (S.resolvent ((α : ℂ) - (β : ℂ) * Complex.I) x), y⟫_ℂ := by
    intro α
    rw [← integral_neg_eq_self]
    refine integral_congr_ae (ae_of_all _ fun β => ?_)
    simp only [neg_neg, Complex.ofReal_neg, neg_mul, sub_eq_add_neg]
  rw [inner_bCalculus_besovGenerator S hf]
  simp only [key]

/-- `‖f(B)‖ ≤ ‖f‖_∞ + 2 ‖f‖_{B₀}` for every Besov symbol and every `C₀` contraction semigroup. -/
theorem norm_bCalculus_besovGenerator_le (hf : MemBesov f) :
    ‖(besovGenerator S).bCalculus f‖ ≤ supNorm f + 2 * b0Seminorm f := by
  refine (norm_continuousLinearMapOfBilin_le _).trans ?_
  rw [besovGenerator_form_of_memBesov S hf]
  exact norm_besovForm_le S hf

/-- `‖f(B)‖ ≤ 2 ‖f‖_B` (the `C_A = 2` bound of `HilbertBesovGenerator`). -/
theorem norm_bCalculus_besovGenerator_le_two_mul (f : ℂ → ℂ) :
    ‖(besovGenerator S).bCalculus f‖ ≤ 2 * bNorm f :=
  HilbertBesovGenerator.norm_bCalculus_le _ f

/-- Constants: `bCalculus (fun _ => c) = c • I`. -/
theorem bCalculus_besovGenerator_const (c : ℂ) (x : H) :
    (besovGenerator S).bCalculus (fun _ => c) x = c • x := by
  refine ext_inner_right ℂ fun y => ?_
  have hpair : besovPairing S (fun _ => c) x y = 0 := by
    simp [besovPairing, besovIntegrand]
  rw [HilbertBesovGenerator.bCalculus_inner,
    besovGenerator_form_of_memBesov S (MemBesov_const c), besovForm_apply, besovFormFun, hpair,
    valueAtInfinity_const, inner_smul_left]
  ring

end Form


end OperatorTheoryNotes.PlancherelBesovBridge
