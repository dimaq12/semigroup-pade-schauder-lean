import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.longLine false

/-!
# The analytic Besov algebra and a Hilbert-space Besov calculus

For holomorphic `f` on the right half-plane we define, after C. J. K. Batty, A. Gomilko and
Y. Tomilov (arXiv:1810.11799; Math. Ann. 379 (2021), 23–93; equations (1.5) and (2.3) of the arXiv
version) and A. Gomilko and Y. Tomilov (J. Funct. Anal. 287(1) (2024) 110426, arXiv:2403.14411, §3.1), the quantities `supNorm`,
`colSup`, `b0Seminorm` and `bNorm = supNorm + b0Seminorm`, and prove

* closure of the class `MemBesov` under products (`MemBesov.mul`) and dilations
  (`MemBesov.dilation`); the integrability of the column supremum of a product is derived, via
  the measurability lemma `aestronglyMeasurable_colSup_Ioi`, and is not assumed;
* submultiplicativity `bNorm (f g) ≤ bNorm f · bNorm g` for `MemBesov f`, `MemBesov g`
  (`bNorm_mul_le`) and its ingredients;
* dilation invariance `supNorm (f ∘ (t •)) = supNorm f` (`supNorm_dilation`, for every `f`) and
  `bNorm (f ∘ (t •)) = bNorm f` for `MemBesov f`, `t > 0` (`bNorm_dilation`);
* non-degeneracy on constants.

Operator part: the structure `HilbertBesovGenerator H` carries a reproducing sesquilinear form
for each symbol together with the bilinear estimate `‖form f‖ ≤ C_A · bNorm f`
(arXiv:1810.11799, (4.10)–(4.11), derived there from the quadratic resolvent condition (4.1)) as a
hypothesis; `bCalculus A f` is the bounded operator obtained by Riesz representation, with
`‖bCalculus A f‖ ≤ C_A · bNorm f`. The hypothesis is verified for diagonal operators on
`ℓ²(ℕ; ℂ)` with `C_A = 1`, using only `supNorm f ≤ bNorm f` (`ofInfiniteDimDiagonalLp`); for
accretive diagonal multipliers the resulting operator is exactly `x ↦ (f(1 + λ_k) x_k)_k`
(`bCalculus_diagonal_apply_of_accretive`). The derivation of the estimate for a general accretive
(non-normal) generator is not formalized.
-/

namespace OperatorTheoryNotes.AnalyticBesovCalculus

open MeasureTheory Set Complex
open scoped Topology

/-- The open right half-plane `ℂ₊ = {z : 0 < Re z}`. -/
def Cplus : Set ℂ := {z : ℂ | 0 < z.re}

theorem isOpen_Cplus : IsOpen Cplus :=
  isOpen_lt continuous_const Complex.continuous_re

instance : Nonempty (Cplus) := ⟨⟨(1 : ℂ), by simp [Cplus]⟩⟩

/-- Point `α + iβ` of the half-plane lies in `ℂ₊` whenever `α > 0`. -/
theorem mem_Cplus_of_pos {α β : ℝ} (hα : 0 < α) :
    ((α : ℂ) + (β : ℂ) * Complex.I) ∈ Cplus := by
  simp only [Cplus, Set.mem_setOf_eq, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  simpa using hα

/-! ## Besov norm pieces -/

/-- `supNorm f = ⨆_{z ∈ ℂ₊} ‖f z‖`, the sup-norm of `f` on the half-plane. -/
noncomputable def supNorm (f : ℂ → ℂ) : ℝ := ⨆ z : Cplus, ‖f z‖

/-- `colSup f α = ⨆_{β ∈ ℝ} ‖f'(α + iβ)‖`: the column supremum of `f'` on the line `Re = α`. -/
noncomputable def colSup (f : ℂ → ℂ) (α : ℝ) : ℝ :=
  ⨆ β : ℝ, ‖deriv f ((α : ℂ) + (β : ℂ) * Complex.I)‖

/-- The Besov `B₀`-seminorm `‖f‖_{B₀} = ∫_{α>0} colSup f α dα`. -/
noncomputable def b0Seminorm (f : ℂ → ℂ) : ℝ := ∫ α in Set.Ioi (0 : ℝ), colSup f α

/-- The Besov norm `‖f‖_B = ‖f‖_∞ + ‖f‖_{B₀}`. -/
noncomputable def bNorm (f : ℂ → ℂ) : ℝ := supNorm f + b0Seminorm f

/-- Membership predicate for the Besov algebra: holomorphy and the finiteness/boundedness
conditions making every piece of `bNorm` well-defined and (no degenerate `⊔ = 0`). -/
structure MemBesov (f : ℂ → ℂ) : Prop where
  diff    : DifferentiableOn ℂ f Cplus
  bddSup  : BddAbove (Set.range fun z : Cplus => ‖f z‖)
  bddCol  : ∀ α : ℝ, 0 < α →
              BddAbove (Set.range fun β : ℝ => ‖deriv f ((α : ℂ) + (β : ℂ) * Complex.I)‖)
  integ   : IntegrableOn (colSup f) (Set.Ioi 0)

/-! ## Non-negativity -/

theorem colSup_nonneg (f : ℂ → ℂ) (α : ℝ) : 0 ≤ colSup f α :=
  Real.iSup_nonneg fun _ => norm_nonneg _

theorem supNorm_nonneg (f : ℂ → ℂ) : 0 ≤ supNorm f :=
  Real.iSup_nonneg fun _ => norm_nonneg _

theorem b0Seminorm_nonneg (f : ℂ → ℂ) : 0 ≤ b0Seminorm f :=
  setIntegral_nonneg measurableSet_Ioi fun α _ => colSup_nonneg f α

theorem bNorm_nonneg (f : ℂ → ℂ) : 0 ≤ bNorm f :=
  add_nonneg (supNorm_nonneg f) (b0Seminorm_nonneg f)

/-- Pointwise bound: `‖f z‖ ≤ supNorm f` for `z ∈ ℂ₊` (when `f` is bounded on `ℂ₊`). -/
theorem norm_le_supNorm {f : ℂ → ℂ} (hf : BddAbove (Set.range fun z : Cplus => ‖f z‖))
    (z : Cplus) : ‖f z‖ ≤ supNorm f :=
  le_ciSup hf z

/-! ## Measurability of the column supremum -/

/-- On the line `Re z = α > 0` the column supremum of a function holomorphic on `ℂ₊` may be
computed over rational ordinates (the derivative is continuous there). -/
theorem colSup_eq_iSup_ratOrdinate {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f Cplus)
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

/-- The column supremum of a function holomorphic on `ℂ₊` with bounded columns is a.e. strongly
measurable on `(0, ∞)`. -/
theorem aestronglyMeasurable_colSup_Ioi {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f Cplus)
    (hb : ∀ α : ℝ, 0 < α →
      BddAbove (Set.range fun β : ℝ => ‖deriv f ((α : ℂ) + (β : ℂ) * Complex.I)‖)) :
    AEStronglyMeasurable (colSup f) (volume.restrict (Ioi (0 : ℝ))) := by
  have hm : Measurable fun α : ℝ => ⨆ q : ℚ, ‖deriv f ((α : ℂ) + ((q : ℝ) : ℂ) * Complex.I)‖ :=
    Measurable.iSup fun q =>
      ((measurable_deriv f).comp (by fun_prop : Measurable fun α : ℝ =>
        (α : ℂ) + ((q : ℝ) : ℂ) * Complex.I)).norm
  refine hm.aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with α hα
  exact (colSup_eq_iSup_ratOrdinate hd hb hα).symm

/-! ## 1. Submultiplicativity of the sup-norm -/

/-- **`supNorm` is submultiplicative** on bounded holomorphic functions:
`supNorm (f·g) ≤ supNorm f · supNorm g`. -/
theorem supNorm_mul_le {f g : ℂ → ℂ}
    (hf : BddAbove (Set.range fun z : Cplus => ‖f z‖))
    (hg : BddAbove (Set.range fun z : Cplus => ‖g z‖)) :
    supNorm (fun z => f z * g z) ≤ supNorm f * supNorm g := by
  refine ciSup_le (fun z => ?_)
  calc ‖f z * g z‖ = ‖f z‖ * ‖g z‖ := by rw [norm_mul]
    _ ≤ supNorm f * supNorm g :=
        mul_le_mul (norm_le_supNorm hf z) (norm_le_supNorm hg z) (norm_nonneg _)
          (supNorm_nonneg f)

/-! ## 2. Pointwise Leibniz column bound -/

/-- **Pointwise Leibniz bound.** For `α > 0` and `β ∈ ℝ`,
`‖(f·g)'(α + iβ)‖ ≤ supNorm g · colSup f α + supNorm f · colSup g α`. -/
theorem norm_deriv_mul_le {f g : ℂ → ℂ} (hf : MemBesov f) (hg : MemBesov g)
    {α : ℝ} (hα : 0 < α) (β : ℝ) :
    ‖deriv (fun z => f z * g z) ((α : ℂ) + (β : ℂ) * Complex.I)‖
      ≤ supNorm g * colSup f α + supNorm f * colSup g α := by
  set z : ℂ := (α : ℂ) + (β : ℂ) * Complex.I with hz
  have hzmem : z ∈ Cplus := mem_Cplus_of_pos hα
  have hfz : DifferentiableAt ℂ f z := hf.diff.differentiableAt (isOpen_Cplus.mem_nhds hzmem)
  have hgz : DifferentiableAt ℂ g z := hg.diff.differentiableAt (isOpen_Cplus.mem_nhds hzmem)
  have hderiv : deriv (fun z => f z * g z) z = deriv f z * g z + f z * deriv g z :=
    deriv_mul hfz hgz
  have hstep : ‖deriv (fun z => f z * g z) z‖
      ≤ ‖deriv f z‖ * supNorm g + supNorm f * ‖deriv g z‖ := by
    rw [hderiv]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    gcongr
    · exact norm_le_supNorm hg.bddSup ⟨z, hzmem⟩
    · exact norm_le_supNorm hf.bddSup ⟨z, hzmem⟩
  have hcf : ‖deriv f z‖ ≤ colSup f α := le_ciSup (hf.bddCol α hα) β
  have hcg : ‖deriv g z‖ ≤ colSup g α := le_ciSup (hg.bddCol α hα) β
  calc ‖deriv (fun z => f z * g z) z‖
      ≤ ‖deriv f z‖ * supNorm g + supNorm f * ‖deriv g z‖ := hstep
    _ ≤ colSup f α * supNorm g + supNorm f * colSup g α := by
        gcongr <;> [exact supNorm_nonneg g; exact supNorm_nonneg f]
    _ = supNorm g * colSup f α + supNorm f * colSup g α := by ring

/-- **Leibniz column bound.** For `α > 0`,
`colSup (f·g) α ≤ supNorm g · colSup f α + supNorm f · colSup g α`.
This is the pointwise heart of BGT submultiplicativity: differentiate `f·g` by the product
rule, bound the two factors by the respective sup-norms, and take the column supremum. -/
theorem colSup_mul_le {f g : ℂ → ℂ} (hf : MemBesov f) (hg : MemBesov g)
    {α : ℝ} (hα : 0 < α) :
    colSup (fun z => f z * g z) α ≤ supNorm g * colSup f α + supNorm f * colSup g α :=
  ciSup_le (norm_deriv_mul_le hf hg hα)

/-- **The analytic Besov class is closed under multiplication.** The integrability of the column
supremum of the product is derived here (measurability from `aestronglyMeasurable_colSup_Ioi`,
domination from `colSup_mul_le`). -/
theorem MemBesov.mul {f g : ℂ → ℂ} (hf : MemBesov f) (hg : MemBesov g) :
    MemBesov (fun z => f z * g z) := by
  have hbc : ∀ α : ℝ, 0 < α → BddAbove (Set.range fun β : ℝ =>
      ‖deriv (fun w => f w * g w) ((α : ℂ) + (β : ℂ) * Complex.I)‖) := fun α hα =>
    ⟨_, by rintro _ ⟨β, rfl⟩; exact norm_deriv_mul_le hf hg hα β⟩
  have hd : DifferentiableOn ℂ (fun z => f z * g z) Cplus := hf.diff.mul hg.diff
  refine ⟨hd, ?_, hbc, ?_⟩
  · refine ⟨supNorm f * supNorm g, ?_⟩
    rintro _ ⟨z, rfl⟩
    show ‖f z * g z‖ ≤ supNorm f * supNorm g
    rw [norm_mul]
    exact mul_le_mul (norm_le_supNorm hf.bddSup z) (norm_le_supNorm hg.bddSup z) (norm_nonneg _)
      (supNorm_nonneg f)
  · refine Integrable.mono' ((hf.integ.const_mul (supNorm g)).add (hg.integ.const_mul (supNorm f)))
      (aestronglyMeasurable_colSup_Ioi hd hbc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with α hα
    rw [Real.norm_of_nonneg (colSup_nonneg _ _)]
    exact colSup_mul_le hf hg hα

/-! ## 3. Integrated `B₀`-submultiplicativity -/

/-- **BGT `B₀`-seminorm submultiplicativity.**
`b0Seminorm (f·g) ≤ supNorm g · b0Seminorm f + supNorm f · b0Seminorm g`.
Integrates `colSup_mul_le` over `(0,∞)`; the integrability of `colSup (f·g)` comes from
`MemBesov.mul`. -/
theorem b0Seminorm_mul_le {f g : ℂ → ℂ} (hf : MemBesov f) (hg : MemBesov g) :
    b0Seminorm (fun z => f z * g z)
      ≤ supNorm g * b0Seminorm f + supNorm f * b0Seminorm g := by
  -- the dominating integrand
  set F : ℝ → ℝ := fun α => supNorm g * colSup f α + supNorm f * colSup g α with hF
  have hintF : IntegrableOn F (Set.Ioi 0) :=
    (hf.integ.const_mul (supNorm g)).add (hg.integ.const_mul (supNorm f))
  -- monotonicity of the (set) integral, using the pointwise bound on `Ioi 0`
  have hmono : b0Seminorm (fun z => f z * g z) ≤ ∫ α in Set.Ioi 0, F α := by
    refine setIntegral_mono_on (hf.mul hg).integ hintF measurableSet_Ioi ?_
    intro α hα
    exact colSup_mul_le hf hg (by simpa using hα)
  -- evaluate the dominating integral by linearity
  have hlin : (∫ α in Set.Ioi 0, F α)
      = supNorm g * b0Seminorm f + supNorm f * b0Seminorm g := by
    rw [hF]
    rw [MeasureTheory.integral_add (hf.integ.const_mul (supNorm g)) (hg.integ.const_mul (supNorm f))]
    rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
    rfl
  exact hmono.trans_eq hlin

/-! ## 4. The full Banach-algebra estimate -/

/-- Pure algebra reduction: given sup-norm submultiplicativity and `B₀` submultiplicativity,
the full Besov norm is submultiplicative. The slack is exactly `b0Seminorm f · b0Seminorm g ≥ 0`. -/
theorem bNorm_mul_le_of {f g : ℂ → ℂ}
    (hsup : supNorm (fun z => f z * g z) ≤ supNorm f * supNorm g)
    (hb0 : b0Seminorm (fun z => f z * g z)
            ≤ supNorm g * b0Seminorm f + supNorm f * b0Seminorm g) :
    bNorm (fun z => f z * g z) ≤ bNorm f * bNorm g := by
  have hsf := supNorm_nonneg f
  have hsg := supNorm_nonneg g
  have hbf := b0Seminorm_nonneg f
  have hbg := b0Seminorm_nonneg g
  simp only [bNorm]
  nlinarith [hsup, hb0, mul_nonneg hbf hbg]

/-- **Besov Banach-algebra estimate** `‖f·g‖_B ≤ ‖f‖_B · ‖g‖_B`.
This is the submultiplicativity making `(BesovB, ‖·‖_B)` a normed algebra. -/
theorem bNorm_mul_le {f g : ℂ → ℂ} (hf : MemBesov f) (hg : MemBesov g) :
    bNorm (fun z => f z * g z) ≤ bNorm f * bNorm g :=
  bNorm_mul_le_of (supNorm_mul_le hf.bddSup hg.bddSup) (b0Seminorm_mul_le hf hg)

/-! ## 5. Non-vacuous instance: constant functions -/

/-- For a constant function, `colSup (fun _ => c) α = 0` (its derivative vanishes). -/
theorem colSup_const (c : ℂ) (α : ℝ) : colSup (fun _ => c) α = 0 := by
  simp only [colSup, deriv_const', norm_zero, ciSup_const]

/-- For a constant function, `b0Seminorm (fun _ => c) = 0`. -/
theorem b0Seminorm_const (c : ℂ) : b0Seminorm (fun _ => c) = 0 := by
  simp only [b0Seminorm, colSup_const, MeasureTheory.integral_zero]

/-- For a constant function, `supNorm (fun _ => c) = ‖c‖`. -/
theorem supNorm_const (c : ℂ) : supNorm (fun _ => c) = ‖c‖ := by
  simp only [supNorm, ciSup_const]

/-- **Non-vacuous Besov norm of a constant:** `bNorm (fun _ => c) = ‖c‖`.
This witnesses that `bNorm` evaluates (the integral is really `0`, the sups really
collapse), so the definitions are not degenerate. -/
theorem bNorm_const (c : ℂ) : bNorm (fun _ => c) = ‖c‖ := by
  simp only [bNorm, supNorm_const, b0Seminorm_const, add_zero]

/-- Constants are members of the Besov algebra. -/
theorem MemBesov_const (c : ℂ) : MemBesov (fun _ => c) where
  diff := differentiableOn_const c
  bddSup := by
    apply bddAbove_def.2
    exact ⟨‖c‖, by rintro _ ⟨z, rfl⟩; simp⟩
  bddCol := fun α _ => by
    simp only [deriv_const']
    exact ⟨0, by rintro _ ⟨β, rfl⟩; simp⟩
  integ := by
    have : colSup (fun _ => c) = fun _ => (0 : ℝ) := by
      funext α; exact colSup_const c α
    rw [this]
    exact integrableOn_zero

/-! ## 6. Dilation invariance -/

theorem mul_mem_Cplus {t : ℝ} (ht : 0 < t) {z : ℂ} (hz : z ∈ Cplus) : (t : ℂ) * z ∈ Cplus := by
  show 0 < ((t : ℂ) * z).re
  rw [Complex.re_ofReal_mul]
  exact mul_pos ht hz

/-- The dilation `z ↦ t z` (`t > 0`) as a bijection of `ℂ₊` onto itself. -/
noncomputable def cplusDilation {t : ℝ} (ht : 0 < t) : Cplus ≃ Cplus where
  toFun z := ⟨(t : ℂ) * z, mul_mem_Cplus ht z.2⟩
  invFun z := ⟨((t⁻¹ : ℝ) : ℂ) * z, mul_mem_Cplus (inv_pos.mpr ht) z.2⟩
  left_inv z := by
    have h : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    apply Subtype.ext
    simp only [Complex.ofReal_inv]
    rw [← mul_assoc, inv_mul_cancel₀ h, one_mul]
  right_inv z := by
    have h : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    apply Subtype.ext
    simp only [Complex.ofReal_inv]
    rw [← mul_assoc, mul_inv_cancel₀ h, one_mul]

/-- **Dilation invariance of the sup-norm**: `supNorm (fun z => f (t z)) = supNorm f` for every
`f` and `t > 0`, because `z ↦ t z` maps `ℂ₊` bijectively onto itself. -/
theorem supNorm_dilation (f : ℂ → ℂ) {t : ℝ} (ht : 0 < t) :
    supNorm (fun z => f ((t : ℂ) * z)) = supNorm f :=
  (cplusDilation ht).iSup_comp (g := fun w : Cplus => ‖f w‖)

/-- Chain rule for a dilation: `(f ∘ (t •))'(z) = t · f'(t z)` for `z ∈ ℂ₊`. -/
theorem deriv_dilation {f : ℂ → ℂ} (hf : MemBesov f) {t : ℝ} (ht : 0 < t) {z : ℂ}
    (hz : z ∈ Cplus) :
    deriv (fun w => f ((t : ℂ) * w)) z = (t : ℂ) * deriv f ((t : ℂ) * z) := by
  have hfd : DifferentiableAt ℂ f ((t : ℂ) * z) :=
    hf.diff.differentiableAt (isOpen_Cplus.mem_nhds (mul_mem_Cplus ht hz))
  have h1 : HasDerivAt (fun z : ℂ => (t : ℂ) * z) (t : ℂ) z := by
    simpa using (hasDerivAt_id z).const_mul (t : ℂ)
  have h2 : HasDerivAt (fun w => f ((t : ℂ) * w)) (deriv f ((t : ℂ) * z) * (t : ℂ)) z :=
    (hfd.hasDerivAt).comp z h1
  rw [h2.deriv, mul_comm]

/-- Column sup transforms covariantly under dilation `f_t(z) = f(t z)`, `t > 0`:
`colSup (fun z => f (t•z)) α = t · colSup f (t·α)`. -/
theorem colSup_dilation {f : ℂ → ℂ} (hf : MemBesov f) {t : ℝ} (ht : 0 < t) {α : ℝ}
    (hα : 0 < α) :
    colSup (fun z => f ((t : ℂ) * z)) α = t * colSup f (t * α) := by
  have hreindex :
      (⨆ β : ℝ, ‖deriv f ((t : ℂ) * ((α : ℂ) + (β : ℂ) * Complex.I))‖)
        = ⨆ γ : ℝ, ‖deriv f ((↑(t * α) : ℂ) + (γ : ℂ) * Complex.I)‖ := by
    -- reindex β ↦ t·β (bijection since t ≠ 0)
    rw [← Equiv.iSup_comp (g := fun γ : ℝ => ‖deriv f ((↑(t * α) : ℂ) + (γ : ℂ) * Complex.I)‖)
        (Equiv.mulLeft₀ t ht.ne')]
    congr 1
    funext β
    simp only [Equiv.mulLeft₀_apply]
    congr 2
    push_cast
    ring
  -- chain rule: deriv (f ∘ (t•)) z = t · deriv f (t z)
  have hderiv : ∀ β : ℝ,
      deriv (fun z => f ((t : ℂ) * z)) ((α : ℂ) + (β : ℂ) * Complex.I)
        = (t : ℂ) * deriv f ((t : ℂ) * ((α : ℂ) + (β : ℂ) * Complex.I)) := fun β =>
    deriv_dilation hf ht (mem_Cplus_of_pos hα)
  calc colSup (fun z => f ((t : ℂ) * z)) α
      = ⨆ β : ℝ, ‖(t : ℂ) * deriv f ((t : ℂ) * ((α : ℂ) + (β : ℂ) * Complex.I))‖ := by
        simp only [colSup, hderiv]
    _ = ⨆ β : ℝ, t * ‖deriv f ((t : ℂ) * ((α : ℂ) + (β : ℂ) * Complex.I))‖ := by
        simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le]
    _ = t * ⨆ β : ℝ, ‖deriv f ((t : ℂ) * ((α : ℂ) + (β : ℂ) * Complex.I))‖ := by
        rw [Real.mul_iSup_of_nonneg ht.le]
    _ = t * ⨆ γ : ℝ, ‖deriv f ((↑(t * α) : ℂ) + (γ : ℂ) * Complex.I)‖ := by rw [hreindex]
    _ = t * colSup f (t * α) := rfl

/-- **Dilation neutrality of the `B₀`-seminorm:** `b0Seminorm (fun z => f (t z)) = b0Seminorm f`
for `t > 0` (change of variable `u = t α`). -/
theorem b0Seminorm_dilation {f : ℂ → ℂ} (hf : MemBesov f) {t : ℝ} (ht : 0 < t) :
    b0Seminorm (fun z => f ((t : ℂ) * z)) = b0Seminorm f := by
  have hcol : ∀ α ∈ Set.Ioi (0 : ℝ),
      colSup (fun z => f ((t : ℂ) * z)) α = t * colSup f (t * α) := by
    intro α hα
    exact colSup_dilation hf ht (mem_Ioi.mp hα)
  rw [b0Seminorm, setIntegral_congr_fun measurableSet_Ioi hcol]
  -- ∫_{Ioi 0} t · colSup f (t α) dα = ∫_{Ioi 0} colSup f  via substitution u = t α
  have hsub : (∫ α in Set.Ioi (0 : ℝ), colSup f (t * α))
      = t⁻¹ • ∫ u in Set.Ioi (0 : ℝ), colSup f u := by
    have := integral_comp_mul_left_Ioi (fun u => colSup f u) 0 ht
    simpa using this
  calc (∫ α in Set.Ioi (0 : ℝ), t * colSup f (t * α))
      = t * ∫ α in Set.Ioi (0 : ℝ), colSup f (t * α) := by
        rw [MeasureTheory.integral_const_mul]
    _ = t * (t⁻¹ • ∫ u in Set.Ioi (0 : ℝ), colSup f u) := by rw [hsub]
    _ = b0Seminorm f := by
        rw [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul, b0Seminorm]

/-- **The analytic Besov class is invariant under dilations** `z ↦ t z`, `t > 0`. -/
theorem MemBesov.dilation {f : ℂ → ℂ} (hf : MemBesov f) {t : ℝ} (ht : 0 < t) :
    MemBesov (fun z => f ((t : ℂ) * z)) := by
  have hd : DifferentiableOn ℂ (fun z => f ((t : ℂ) * z)) Cplus :=
    hf.diff.comp (by fun_prop : DifferentiableOn ℂ (fun z : ℂ => (t : ℂ) * z) Cplus)
      (fun z hz => mul_mem_Cplus ht hz)
  have hpt : ∀ α : ℝ, 0 < α → ∀ β : ℝ,
      ‖deriv (fun z => f ((t : ℂ) * z)) ((α : ℂ) + (β : ℂ) * Complex.I)‖
        ≤ t * colSup f (t * α) := by
    intro α hα β
    rw [deriv_dilation hf ht (mem_Cplus_of_pos hα), norm_mul, Complex.norm_real,
      Real.norm_of_nonneg ht.le]
    have heq : (t : ℂ) * ((α : ℂ) + (β : ℂ) * Complex.I)
        = ((t * α : ℝ) : ℂ) + ((t * β : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left (le_ciSup (hf.bddCol (t * α) (mul_pos ht hα)) (t * β)) ht.le
  refine ⟨hd, ?_, fun α hα => ⟨_, by rintro _ ⟨β, rfl⟩; exact hpt α hα β⟩, ?_⟩
  · obtain ⟨A, hA⟩ := hf.bddSup
    refine ⟨A, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact hA ⟨cplusDilation ht z, rfl⟩
  · have h1 : IntegrableOn (fun α => colSup f (t * α)) (Set.Ioi 0) :=
      (integrableOn_Ioi_comp_mul_left_iff (colSup f) 0 ht).2 (by simpa using hf.integ)
    have h2 : IntegrableOn (fun α => t * colSup f (t * α)) (Set.Ioi 0) := h1.const_mul t
    refine h2.congr_fun (fun α hα => ?_) measurableSet_Ioi
    exact (colSup_dilation hf ht (mem_Ioi.mp hα)).symm

/-- **Dilation neutrality of the full Besov norm**: `bNorm (fun z => f (t z)) = bNorm f` for
`MemBesov f` and `t > 0`. -/
theorem bNorm_dilation {f : ℂ → ℂ} (hf : MemBesov f) {t : ℝ} (ht : 0 < t) :
    bNorm (fun z => f ((t : ℂ) * z)) = bNorm f := by
  rw [bNorm, bNorm, supNorm_dilation f ht, b0Seminorm_dilation hf ht]

/-!
## 7. The operator `B`-calculus on a Hilbert space 

The infinite-dimensional Hilbert `B`-calculus `bCalculus A f : H →L[ℂ] H` of
Batty–Gomilko–Tomilov (`1810.11799` Thm. 4.4) and Gomilko–Tomilov (`2403.14411` §3.1), built here by **Riesz
representation** (`InnerProductSpace.continuousLinearMapOfBilin`, i.e. `toDual`) of the Gomilko
reproducing sesquilinear form, which the generator structure carries as data together with the
bilinear estimate `‖form f‖ ≤ C_A · bNorm f` (as a hypothesis). The estimate is *discharged*, with
`C_A = 1`, by the `ℓ²` diagonal instance below.
-/

open scoped InnerProductSpace

section Operator

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Gomilko–Hilbert Besov generator** on a complex Hilbert space `H`.  Encodes an accretive
generator by the family of its *Gomilko reproducing sesquilinear forms* `form f` (one per Besov
symbol `f`), together with the bilinear estimate of `1810.11799`, (4.10)–(4.11) (a consequence
of the quadratic resolvent condition (4.1) there), carried as the operator bound `‖form f‖ ≤ C_A · ‖f‖_B`; this estimate is a hypothesis of the
structure. -/
structure HilbertBesovGenerator (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] where
  /-- The Gomilko resolvent/square-function constant. -/
  C_A : ℝ
  /-- `0 ≤ C_A`. -/
  C_A_nonneg : 0 ≤ C_A
  /-- The Gomilko reproducing sesquilinear form `B_f` of each symbol `f`. -/
  form : (ℂ → ℂ) → (H →L⋆[ℂ] H →L[ℂ] ℂ)
  /-- Assumed calculus bound `‖B_f‖ ≤ C_A · ‖f‖_B` (BGT 1810.11799v3, (4.11)); derived from (4.1)
  only in `PlancherelBesovBridge` for contraction semigroups. -/
  form_bound : ∀ f : ℂ → ℂ, ‖form f‖ ≤ C_A * bNorm f

/-- **Riesz norm bound.** The operator produced by Riesz representation of a bounded sesquilinear
form has operator norm bounded by the form's norm: `‖B♯‖ ≤ ‖B‖`.  (The representation factors
through the isometry `(toDual ℂ H).symm`.) -/
theorem norm_continuousLinearMapOfBilin_le (B : H →L⋆[ℂ] H →L[ℂ] ℂ) :
    ‖InnerProductSpace.continuousLinearMapOfBilin B‖ ≤ ‖B‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg B) (fun x => ?_)
  have hx : InnerProductSpace.continuousLinearMapOfBilin B x
              = (InnerProductSpace.toDual ℂ H).symm (B x) := rfl
  rw [hx, LinearIsometryEquiv.norm_map]
  exact B.le_opNorm x

namespace HilbertBesovGenerator

variable (A : HilbertBesovGenerator H)

/-- The **Besov operator calculus** `bCalculus A f : H →L[ℂ] H`, built by Riesz representation
(`InnerProductSpace.continuousLinearMapOfBilin`) of the Gomilko form `A.form f`. -/
noncomputable def bCalculus (f : ℂ → ℂ) : H →L[ℂ] H :=
  InnerProductSpace.continuousLinearMapOfBilin (A.form f)

/-- The defining Riesz identity `⟪bCalculus A f x, y⟫ = B_f(x, y)`. -/
theorem bCalculus_inner (f : ℂ → ℂ) (x y : H) :
    ⟪bCalculus A f x, y⟫_ℂ = A.form f x y :=
  InnerProductSpace.continuousLinearMapOfBilin_apply (A.form f) x y

/-- **Headline operator bound** `‖bCalculus A f‖ ≤ C_A · ‖f‖_B`. -/
theorem norm_bCalculus_le (f : ℂ → ℂ) : ‖bCalculus A f‖ ≤ A.C_A * bNorm f :=
  (norm_continuousLinearMapOfBilin_le (A.form f)).trans (A.form_bound f)

/-- **Uniform operator bound.** If a family of symbols has uniformly bounded Besov norm
`bNorm (r n) ≤ B_max`, then `‖bCalculus A (r n)‖ ≤ C_A · B_max` uniformly in `n`. -/
theorem norm_bCalculus_uniform {r : ℕ → (ℂ → ℂ)} {Bmax : ℝ}
    (hr : ∀ n, bNorm (r n) ≤ Bmax) (n : ℕ) :
    ‖bCalculus A (r n)‖ ≤ A.C_A * Bmax :=
  (norm_bCalculus_le A (r n)).trans (mul_le_mul_of_nonneg_left (hr n) A.C_A_nonneg)

/-- **`log(2n+1)`-free uniform dilation bound.**  Combining `norm_bCalculus_le` with the dilation
neutrality `bNorm_dilation`, the operator norm of the dilated symbols `z ↦ r n (t z)` is bounded
uniformly in both `n` and `t > 0` by `C_A · B_max`, with **no** `log(2n+1)` factor. -/
theorem norm_bCalculus_dilation_uniform {r : ℕ → (ℂ → ℂ)} {Bmax : ℝ}
    (hmem : ∀ n, MemBesov (r n)) (hr : ∀ n, bNorm (r n) ≤ Bmax)
    {t : ℝ} (ht : 0 < t) (n : ℕ) :
    ‖bCalculus A (fun z => r n ((t : ℂ) * z))‖ ≤ A.C_A * Bmax := by
  refine (norm_bCalculus_le A _).trans ?_
  rw [bNorm_dilation (hmem n) ht]
  exact mul_le_mul_of_nonneg_left (hr n) A.C_A_nonneg

end HilbertBesovGenerator

end Operator

/-! ## 8. Non-vacuous infinite-dimensional `ℓ²(ℕ;ℂ)` instance (diagonal calculus) -/

section DiagonalLp

/-- The Poisson integral `∫_ℝ (1+s²)⁻¹ = π` (a classical normalisation; it is not used by the
diagonal instance below). -/
theorem integral_inv_one_add_sq_eq_pi : ∫ s : ℝ, (1 + s ^ 2)⁻¹ = Real.pi :=
  integral_univ_inv_one_add_sq

/-- The diagonal multiplier `fun k => m k * x k` of a bounded multiplier `m` stays in `ℓ²`. -/
theorem diag_memℓp (m : ℕ → ℂ) (C : ℝ) (hC : ∀ k, ‖m k‖ ≤ C)
    (x : lp (fun _ : ℕ => ℂ) 2) : Memℓp (fun k => m k * x k) 2 := by
  refine Memℓp.mono (g := (C : ℝ) • fun k => ‖x k‖) ((lp.memℓp x).norm.const_smul C) (fun k => ?_)
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul]
  exact mul_le_mul_of_nonneg_right (hC k) (norm_nonneg _)

/-- The diagonal multiplication **linear** map `x ↦ (m k · x k)_k` on `ℓ²(ℕ;ℂ)`. -/
noncomputable def lpDiagLM (m : ℕ → ℂ) (C : ℝ) (hC : ∀ k, ‖m k‖ ≤ C) :
    lp (fun _ : ℕ => ℂ) 2 →ₗ[ℂ] lp (fun _ : ℕ => ℂ) 2 where
  toFun x := ⟨fun k => m k * x k, diag_memℓp m C hC x⟩
  map_add' x y := by
    refine lp.ext (funext fun k => ?_)
    simp only [lp.coeFn_add, Pi.add_apply, mul_add]
  map_smul' c x := by
    refine lp.ext (funext fun k => ?_)
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- The bounded diagonal multiplication **operator** on `ℓ²(ℕ;ℂ)` for a multiplier `m` with
`‖m k‖ ≤ C`. -/
noncomputable def lpDiag (m : ℕ → ℂ) (C : ℝ) (hC0 : 0 ≤ C) (hC : ∀ k, ‖m k‖ ≤ C) :
    lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2 :=
  (lpDiagLM m C hC).mkContinuous C (fun x => by
    have hmono : ‖(lpDiagLM m C hC) x‖ ≤ ‖(C : ℂ) • x‖ := by
      refine lp.norm_mono (p := 2) (by norm_num) (fun k => ?_)
      have hlhs : ‖(lpDiagLM m C hC) x k‖ = ‖m k‖ * ‖x k‖ := by
        simp only [lpDiagLM, LinearMap.coe_mk, AddHom.coe_mk, norm_mul]
      have hrhs : ‖((C : ℂ) • x) k‖ = C * ‖x k‖ := by
        rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hC0]
      rw [hlhs, hrhs]
      exact mul_le_mul_of_nonneg_right (hC k) (norm_nonneg _)
    calc ‖(lpDiagLM m C hC) x‖ ≤ ‖(C : ℂ) • x‖ := hmono
      _ = C * ‖x‖ := by
          rw [lp.norm_const_smul (by norm_num), Complex.norm_real, Real.norm_of_nonneg hC0])

/-- `‖lpDiag m C ..‖ ≤ C`. -/
theorem lpDiag_norm_le (m : ℕ → ℂ) (C : ℝ) (hC0 : 0 ≤ C) (hC : ∀ k, ‖m k‖ ≤ C) :
    ‖lpDiag m C hC0 hC‖ ≤ C :=
  LinearMap.mkContinuous_norm_le _ hC0 _

/-- Coordinate action of `lpDiag`. -/
@[simp] theorem lpDiag_apply (m : ℕ → ℂ) (C : ℝ) (hC0 : 0 ≤ C) (hC : ∀ k, ‖m k‖ ≤ C)
    (x : lp (fun _ : ℕ => ℂ) 2) (k : ℕ) : (lpDiag m C hC0 hC x) k = m k * x k := rfl

/-- The clamped diagonal multiplier of a symbol `f` at the shifted resolvent points
`1 + λ k ∈ ℂ₊`.  The clamp `if ‖f(1+λk)‖ ≤ supNorm f` is a totality device that is **inactive**
for every Besov symbol (`MemBesov f`), where `‖f(1+λk)‖ ≤ supNorm f` holds automatically
because `1 + λ k ∈ ℂ₊`.  It guarantees `‖diagMult λ f k‖ ≤ supNorm f` for *all* `f`, so the
diagonal operator (and hence the form) is always well-defined and bounded. -/
noncomputable def diagMult (lam : ℕ → ℂ) (f : ℂ → ℂ) (k : ℕ) : ℂ :=
  if ‖f (1 + lam k)‖ ≤ supNorm f then f (1 + lam k) else 0

theorem norm_diagMult_le (lam : ℕ → ℂ) (f : ℂ → ℂ) (k : ℕ) :
    ‖diagMult lam f k‖ ≤ supNorm f := by
  unfold diagMult
  split
  · assumption
  · simpa using supNorm_nonneg f

/-- **Non-vacuous infinite-dimensional `ℓ²(ℕ;ℂ)` instance.**  For any accretive diagonal
generator `lam : ℕ → ℂ`, the diagonal functional calculus `f ↦ diag(f(1+λ_k))` is a Hilbert
Besov generator on `ℓ²(ℕ;ℂ)` with constant `C_A = 1`: the form bound is just
`‖form f‖ ≤ supNorm f ≤ bNorm f`, valid because the operator is normal and diagonal.  (No
Poisson-integral argument and no non-normal quadratic estimate are involved.)  For accretive
`lam` (`0 ≤ (lam k).re`) the clamp in `diagMult` is inactive on bounded symbols, see
`diagMult_eq_of_accretive` and `bCalculus_diagonal_apply_of_accretive`.  The form is
`(innerSL ℂ).comp (diagonal operator)`, hence nonzero (see `bCalculus_diagonal_const_apply`). -/
noncomputable def ofInfiniteDimDiagonalLp (lam : ℕ → ℂ) :
    HilbertBesovGenerator (lp (fun _ : ℕ => ℂ) 2) where
  C_A := 1
  C_A_nonneg := zero_le_one
  form := fun f =>
    (innerSL ℂ).comp (lpDiag (diagMult lam f) (supNorm f) (supNorm_nonneg f)
      (norm_diagMult_le lam f))
  form_bound := fun f => by
    have h1 : ‖(innerSL ℂ : lp (fun _ : ℕ => ℂ) 2 →L⋆[ℂ] lp (fun _ : ℕ => ℂ) 2 →L[ℂ] ℂ)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one
        (fun x => by rw [one_mul]; exact le_of_eq (innerSL_apply_norm ℂ x))
    have h2 : ‖lpDiag (diagMult lam f) (supNorm f) (supNorm_nonneg f) (norm_diagMult_le lam f)‖
                ≤ supNorm f :=
      lpDiag_norm_le _ _ _ _
    have hcomp :
        ‖(innerSL ℂ).comp (lpDiag (diagMult lam f) (supNorm f) (supNorm_nonneg f)
            (norm_diagMult_le lam f))‖ ≤ supNorm f := by
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      calc ‖(innerSL ℂ : lp (fun _ : ℕ => ℂ) 2 →L⋆[ℂ] lp (fun _ : ℕ => ℂ) 2 →L[ℂ] ℂ)‖
              * ‖lpDiag (diagMult lam f) (supNorm f) (supNorm_nonneg f) (norm_diagMult_le lam f)‖
            ≤ 1 * supNorm f :=
              mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
        _ = supNorm f := one_mul _
    refine hcomp.trans ?_
    have hsb : supNorm f ≤ bNorm f := by
      rw [bNorm]; exact le_add_of_nonneg_right (b0Seminorm_nonneg f)
    calc supNorm f ≤ bNorm f := hsb
      _ = 1 * bNorm f := (one_mul _).symm

namespace HilbertBesovGenerator

/-- The operator `bCalculus` of the `ℓ²` instance **is** the diagonal functional
calculus: `bCalculus (ofInfiniteDimDiagonalLp lam) f x = diag(diagMult λ f) x`. -/
theorem bCalculus_eq_lpDiag (lam : ℕ → ℂ) (f : ℂ → ℂ) (x : lp (fun _ : ℕ => ℂ) 2) :
    bCalculus (ofInfiniteDimDiagonalLp lam) f x
      = lpDiag (diagMult lam f) (supNorm f) (supNorm_nonneg f) (norm_diagMult_le lam f) x := by
  refine ext_inner_right ℂ (fun w => ?_)
  rw [bCalculus_inner]
  simp only [ofInfiniteDimDiagonalLp, ContinuousLinearMap.comp_apply, innerSL_apply_apply]

/-- Coordinatewise, the `ℓ²` operator acts as `(bCalculus A f x) k = diagMult λ f k · x k`. -/
theorem bCalculus_diagonal_apply (lam : ℕ → ℂ) (f : ℂ → ℂ) (x : lp (fun _ : ℕ => ℂ) 2) (k : ℕ) :
    (bCalculus (ofInfiniteDimDiagonalLp lam) f x) k = diagMult lam f k * x k := by
  rw [bCalculus_eq_lpDiag, lpDiag_apply]

/-- **Non-vacuity.** For a constant symbol `f ≡ c`, the `ℓ²` operator is `c • id`
coordinatewise: `(bCalculus A (fun _ => c) x) k = c · x k`.  Hence the form/operator is not the
degenerate `0`: the instance is genuinely non-trivial. -/
theorem bCalculus_diagonal_const_apply (lam : ℕ → ℂ) (c : ℂ) (x : lp (fun _ : ℕ => ℂ) 2)
    (k : ℕ) : (bCalculus (ofInfiniteDimDiagonalLp lam) (fun _ => c) x) k = c * x k := by
  rw [bCalculus_diagonal_apply]
  simp [diagMult, supNorm_const]

/-- **The clamp is inactive for accretive multipliers.**  If `0 ≤ (lam k).re` for all `k` and the
symbol `f` is bounded on `ℂ₊` (e.g. `MemBesov f`), then `1 + lam k ∈ ℂ₊`, so
`‖f (1 + lam k)‖ ≤ supNorm f` and `diagMult lam f k = f (1 + lam k)`. -/
theorem diagMult_eq_of_accretive {lam : ℕ → ℂ} (hacc : ∀ k, 0 ≤ (lam k).re) {f : ℂ → ℂ}
    (hf : BddAbove (Set.range fun z : Cplus => ‖f z‖)) (k : ℕ) :
    diagMult lam f k = f (1 + lam k) := by
  have hmem : (1 + lam k) ∈ Cplus := by
    simp only [Cplus, Set.mem_setOf_eq, Complex.add_re, Complex.one_re]
    linarith [hacc k]
  have hle : ‖f (1 + lam k)‖ ≤ supNorm f := norm_le_supNorm hf ⟨1 + lam k, hmem⟩
  simp [diagMult, hle]

/-- **Un-clamped coordinate action.**  For an accretive diagonal generator and a bounded symbol
`f`, `(bCalculus (ofInfiniteDimDiagonalLp lam) f x) k = f (1 + lam k) * x k`. -/
theorem bCalculus_diagonal_apply_of_accretive {lam : ℕ → ℂ} (hacc : ∀ k, 0 ≤ (lam k).re)
    {f : ℂ → ℂ} (hf : BddAbove (Set.range fun z : Cplus => ‖f z‖))
    (x : lp (fun _ : ℕ => ℂ) 2) (k : ℕ) :
    (bCalculus (ofInfiniteDimDiagonalLp lam) f x) k = f (1 + lam k) * x k := by
  rw [bCalculus_diagonal_apply, diagMult_eq_of_accretive hacc hf]

end HilbertBesovGenerator

end DiagonalLp

/-! ## Axiom audit -/


end OperatorTheoryNotes.AnalyticBesovCalculus
