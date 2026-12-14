import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.longLine false

/-!
# The analytic Besov algebra and a Hilbert-space Besov calculus

For holomorphic `f` on the right half-plane we define, after C. J. K. Batty, A. Gomilko and
Y. Tomilov (arXiv:1810.11799; Math. Ann. 379 (2021), 23–93; equations (1.5) and (2.3) of the arXiv
version) and A. Gomilko and Y. Tomilov (J. Funct. Anal. 287(1) (2024) 110426, arXiv:2403.14411, §3.1), the quantities `supNorm`,
`colSup`, `b0Seminorm` and `bNorm = supNorm + b0Seminorm`, and prove

* submultiplicativity `bNorm (f g) ≤ bNorm f · bNorm g` and its ingredients;
* dilation invariance `bNorm (f ∘ (t •)) = bNorm f` for `t > 0`;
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

/-- **Leibniz column bound.** For `α > 0`,
`colSup (f·g) α ≤ supNorm g · colSup f α + supNorm f · colSup g α`.
This is the pointwise heart of BGT submultiplicativity: differentiate `f·g` by the product
rule, bound the two factors by the respective sup-norms, and take the column supremum. -/
theorem colSup_mul_le {f g : ℂ → ℂ} (hf : MemBesov f) (hg : MemBesov g)
    {α : ℝ} (hα : 0 < α) :
    colSup (fun z => f z * g z) α ≤ supNorm g * colSup f α + supNorm f * colSup g α := by
  have hopen := isOpen_Cplus
  -- column sup of each factor is finite (bounded)
  have hbf := hf.bddCol α hα
  have hbg := hg.bddCol α hα
  -- pointwise differentiability at every `z = α + iβ ∈ ℂ₊`
  refine ciSup_le (fun β => ?_)
  set z : ℂ := (α : ℂ) + (β : ℂ) * Complex.I with hz
  have hzmem : z ∈ Cplus := mem_Cplus_of_pos hα
  have hfz : DifferentiableAt ℂ f z :=
    hf.diff.differentiableAt (hopen.mem_nhds hzmem)
  have hgz : DifferentiableAt ℂ g z :=
    hg.diff.differentiableAt (hopen.mem_nhds hzmem)
  -- product rule for `deriv`
  have hderiv : deriv (fun z => f z * g z) z = deriv f z * g z + f z * deriv g z :=
    deriv_mul hfz hgz
  -- triangle + submultiplicativity of the norm, then bound factors by sup-norms
  have hstep : ‖deriv (fun z => f z * g z) z‖
      ≤ ‖deriv f z‖ * supNorm g + supNorm f * ‖deriv g z‖ := by
    rw [hderiv]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    gcongr
    · exact norm_le_supNorm hg.bddSup ⟨z, hzmem⟩
    · exact norm_le_supNorm hf.bddSup ⟨z, hzmem⟩
  -- each column entry of `f`, `g` bounded by its column sup
  have hcf : ‖deriv f z‖ ≤ colSup f α := le_ciSup hbf β
  have hcg : ‖deriv g z‖ ≤ colSup g α := le_ciSup hbg β
  calc ‖deriv (fun z => f z * g z) z‖
      ≤ ‖deriv f z‖ * supNorm g + supNorm f * ‖deriv g z‖ := hstep
    _ ≤ colSup f α * supNorm g + supNorm f * colSup g α := by
        gcongr <;> [exact supNorm_nonneg g; exact supNorm_nonneg f]
    _ = supNorm g * colSup f α + supNorm f * colSup g α := by ring

/-! ## 3. Integrated `B₀`-submultiplicativity -/

/-- **BGT `B₀`-seminorm submultiplicativity.**
`b0Seminorm (f·g) ≤ supNorm g · b0Seminorm f + supNorm f · b0Seminorm g`.
Integrates `colSup_mul_le` over `(0,∞)`. The integrability of `colSup (f·g)` (the product's
column-sup; its measurability is standard but technically heavy) is taken as an explicit
hypothesis `hfg`. -/
theorem b0Seminorm_mul_le {f g : ℂ → ℂ} (hf : MemBesov f) (hg : MemBesov g)
    (hfg : IntegrableOn (colSup (fun z => f z * g z)) (Set.Ioi 0)) :
    b0Seminorm (fun z => f z * g z)
      ≤ supNorm g * b0Seminorm f + supNorm f * b0Seminorm g := by
  -- the dominating integrand
  set F : ℝ → ℝ := fun α => supNorm g * colSup f α + supNorm f * colSup g α with hF
  have hintF : IntegrableOn F (Set.Ioi 0) :=
    (hf.integ.const_mul (supNorm g)).add (hg.integ.const_mul (supNorm f))
  -- monotonicity of the (set) integral, using the pointwise bound on `Ioi 0`
  have hmono : b0Seminorm (fun z => f z * g z) ≤ ∫ α in Set.Ioi 0, F α := by
    refine setIntegral_mono_on hfg hintF measurableSet_Ioi ?_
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
theorem bNorm_mul_le {f g : ℂ → ℂ} (hf : MemBesov f) (hg : MemBesov g)
    (hfg : IntegrableOn (colSup (fun z => f z * g z)) (Set.Ioi 0)) :
    bNorm (fun z => f z * g z) ≤ bNorm f * bNorm g :=
  bNorm_mul_le_of (supNorm_mul_le hf.bddSup hg.bddSup) (b0Seminorm_mul_le hf hg hfg)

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
        = (t : ℂ) * deriv f ((t : ℂ) * ((α : ℂ) + (β : ℂ) * Complex.I)) := by
    intro β
    set z : ℂ := (α : ℂ) + (β : ℂ) * Complex.I with hz
    have hzmem : z ∈ Cplus := mem_Cplus_of_pos hα
    have htz : ((t : ℂ) * z) ∈ Cplus := by
      simp only [Cplus, Set.mem_setOf_eq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      have hzre : 0 < z.re := hzmem
      exact mul_pos ht hzre
    have hfd : DifferentiableAt ℂ f ((t : ℂ) * z) :=
      hf.diff.differentiableAt (isOpen_Cplus.mem_nhds htz)
    have h1 : HasDerivAt (fun z : ℂ => (t : ℂ) * z) (t : ℂ) z := by
      simpa using (hasDerivAt_id z).const_mul (t : ℂ)
    have h2 : HasDerivAt (fun z => f ((t : ℂ) * z)) (deriv f ((t : ℂ) * z) * (t : ℂ)) z :=
      (hfd.hasDerivAt).comp z h1
    rw [h2.deriv, mul_comm]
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

/-- **Dilation neutrality of the full Besov norm.** Requires that `f` and its dilate share the
same sup-norm (true on `ℂ₊`, since `z ↦ t z` maps `ℂ₊` onto itself for `t>0`); this sup-norm
equality is supplied as `hsup`. -/
theorem bNorm_dilation {f : ℂ → ℂ} (hf : MemBesov f) {t : ℝ} (ht : 0 < t)
    (hsup : supNorm (fun z => f ((t : ℂ) * z)) = supNorm f) :
    bNorm (fun z => f ((t : ℂ) * z)) = bNorm f := by
  rw [bNorm, bNorm, hsup, b0Seminorm_dilation hf ht]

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
    {t : ℝ} (ht : 0 < t)
    (hsup : ∀ n, supNorm (fun z => r n ((t : ℂ) * z)) = supNorm (r n)) (n : ℕ) :
    ‖bCalculus A (fun z => r n ((t : ℂ) * z))‖ ≤ A.C_A * Bmax := by
  refine (norm_bCalculus_le A _).trans ?_
  rw [bNorm_dilation (hmem n) ht (hsup n)]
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
