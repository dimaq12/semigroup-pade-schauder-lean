import Mathlib

/-!
# Scalar lemmas for the dichotomy `|r(∞)| < 1` vs `|r(∞)| = 1` in rational semigroup approximation

Scalar lemmas illustrating the dichotomy `|r(∞)| < 1` vs `|r(∞)| = 1` in Gomilko–Tomilov,
J. Funct. Anal. 287 (2024) 110426, Theorems 1.3–1.4 (Hilbert spaces), and Batty–Gomilko–Tomilov,
J. Lond. Math. Soc. (2) 111 (2025) e70066, Theorem 1.1 (holomorphic semigroups); Ehle band:
Ehle (SIAM J. Math. Anal. 4 (1973) 671–680), Wanner–Hairer–Nørsett (BIT 18 (1978) 475–489).
No operator statement is formalized.

Companion numerical experiments indicate:

* for the Padé approximant `r_{[p,q]}`: `r(∞) = 0` if `p < q` and `|r(∞)| = 1` if `p = q`
  (`|r(z)| → ∞` as `z → ∞` if `p > q`);
* the Ehle band `ψ_max(p,q) = π/2 ⇔ q-2 ≤ p ≤ q` (via the imaginary-axis polynomial
  `E(s) = |Q(it)|² - |P(it)|²`, with witness `E_{[0,3]}(1) = -1/18 < 0`);
* the Gomilko–Tomilov half-plane Besov norm `‖r_{[n,n+k]}‖_B` grows like `ln n` for the
  diagonal (`|r(∞)|=1`) and stays **bounded** for the subdiagonals `k = 1,2` (`|r(∞)|=0`),
  i.e. the `log(2n+1)` of 2403.14411 is removed exactly when `|r(∞)| < 1`.

This module formalises the *mechanism* of the dichotomy in `Lean 4 + Mathlib`:

1. Strict dissipativity at infinity (`c = |r(∞)| < 1`) forces geometric decay of the
   iterates `c^n → 0` and a **finite** total `∑ c^n = (1-c)⁻¹` — the summable majorant
   behind the log-free bound.
2. On the critical boundary `c = 1` the same series **diverges** — the exact source of
   the logarithmic loss.
3. The arccot sectorial calculus lives on angles strictly inside `(0, π/2)`.
4. The A(ψ) wedges are nested in `ψ`.
5. The Ehle imaginary-axis certificate: a positive monomial `E` is `≥ 0` (A-stability),
   while the `q-p ≥ 3` witness `E_{[0,3]}(1) = -1/18 < 0` (A-stability lost).
6. Tail dichotomy mirroring the sectorial kernel `∫ sup|r'| ds`: the dissipative tail
   `∑ n^{-2}` is summable (log-free), the critical tail `∑ n^{-1}` is not (log).

Every theorem is `0 sorry`, `0 custom axiom`; the per-theorem `#print axioms` trio is
`[propext, Classical.choice, Quot.sound]`.
-/

namespace OperatorTheoryNotes.SectorialRationalAtlas

open Filter Topology

/-! ## 1. Strict dissipativity at infinity ⇒ geometric decay (log-free engine). -/

/-- `|r(∞)| = c < 1` forces the iterates `c^n → 0`: strict contraction at infinity. -/
theorem dissipative_tendsto_zero {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    Tendsto (fun n : ℕ => c ^ n) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1

/-- The geometric majorant `∑ c^n` is **summable** when `|r(∞)| = c < 1`:
the finite total variation behind the *log-free* Besov bound. -/
theorem dissipative_summable {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    Summable (fun n : ℕ => c ^ n) :=
  summable_geometric_of_lt_one hc0 hc1

/-- Its exact value `∑ c^n = (1-c)⁻¹`: a *finite* bound uniform in the iterate count. -/
theorem dissipative_tsum {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    ∑' n : ℕ, c ^ n = (1 - c)⁻¹ :=
  tsum_geometric_of_lt_one hc0 hc1

/-! ## 2. Critical boundary `|r(∞)| = 1` ⇒ divergence (source of the log loss). -/

/-- On the critical boundary `c = 1` the geometric series **diverges**: the exact
reason the half-plane Besov norm of the diagonal Padé table grows like `ln n`. -/
theorem critical_not_summable : ¬ Summable (fun n : ℕ => (1 : ℝ) ^ n) := by
  simp only [one_pow]
  intro h
  have h0 : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 0) := h.tendsto_atTop_zero
  have h1 : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have : (0 : ℝ) = 1 := tendsto_nhds_unique h0 h1
  norm_num at this

/-! ## 3. The arccot sectorial calculus lives on angles strictly in `(0, π/2)`. -/

/-- Every angle produced by the arccot/arctan sectorial reproducing calculus lies
**strictly** inside `(-π/2, π/2)`; hence all sectorial angles `θ ∈ (0, π/2)` are
genuine and the closed boundary `π/2` is never attained by `arctan`. -/
theorem sectorial_arctan_mem :
    ∀ x : ℝ, Real.arctan x ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
  fun x => Real.arctan_mem_Ioo x

/-- Consequence: the sectorial wedge half-angle is bounded away from the straight line. -/
theorem sectorial_arctan_lt : ∀ x : ℝ, Real.arctan x < Real.pi / 2 :=
  fun x => Real.arctan_lt_pi_div_two x

/-! ## 4. The A(ψ) wedges are nested in ψ. -/

/-- A(ψ)-stability wedge `{θ : |θ| ≤ ψ}`.  Larger `ψ` ⇒ larger wedge:
the atlas is monotone in the sectoriality angle. -/
theorem Awedge_nested {ψ₁ ψ₂ : ℝ} (h : ψ₁ ≤ ψ₂) :
    {θ : ℝ | |θ| ≤ ψ₁} ⊆ {θ : ℝ | |θ| ≤ ψ₂} := by
  intro θ hθ
  exact le_trans hθ h

/-! ## 5. Ehle imaginary-axis certificate (A-stability via the E-polynomial). -/

/-- A-acceptable subdiagonal (`q-p ∈ {1,2}`): the imaginary-axis polynomial
`E(s) = |Q(it)|² - |P(it)|²` is a single **positive monomial**, hence `≥ 0`
for all `s ≥ 0`, i.e. `|r(it)| ≤ 1` (A(π/2)-stability). -/
theorem E_positive_monomial_nonneg {c s : ℚ} (hc : 0 ≤ c) (hs : 0 ≤ s) (m : ℕ) :
    0 ≤ c * s ^ m :=
  mul_nonneg hc (pow_nonneg hs m)

/-- The `q-p = 3` witness: `E_{[0,3]}(s) = -s²/12 + s³/36` satisfies `E_{[0,3]}(1) = -1/18 < 0`,
so `|r(it)| > 1` and A-stability is **lost** for every co-diagonal `q-p ≥ 3`;
the corresponding wedge angle is `ψ_max < π/2`. -/
theorem pade_k3_witness_neg :
    ((-1 : ℚ) / 12) * (1 : ℚ) ^ 2 + (1 / 36) * (1 : ℚ) ^ 3 = -1 / 18 ∧ (-1 / 18 : ℚ) < 0 := by
  refine ⟨by norm_num, by norm_num⟩

/-! ## 6. Tail dichotomy mirroring the sectorial kernel `∫ sup|r'| ds`. -/

/-- Log-free tail: for a strictly dissipative-at-infinity scheme (`p < q`) the
sectorial kernel integrand decays like `s^{-2}`, whose discrete model `∑ n^{-2}`
is **summable** — the integrable (log-free) side of the dichotomy. -/
theorem logfree_tail_summable : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
  Real.summable_one_div_nat_pow.mpr (by norm_num)

/-- Critical tail: on the boundary `|r(∞)| = 1` the kernel decays only like `s^{-1}`,
whose discrete model is the harmonic series `∑ n^{-1}`, which is **not summable** —
the logarithmic side of the dichotomy. -/
theorem critical_tail_not_summable : ¬ Summable (fun n : ℕ => 1 / (n : ℝ)) := by
  have h := Real.summable_one_div_nat_pow (p := 1)
  simp only [pow_one] at h
  rw [h]
  norm_num

end OperatorTheoryNotes.SectorialRationalAtlas

/-! ## Axiom audit (per-theorem trio = `[propext, Classical.choice, Quot.sound]`). -/

#print axioms OperatorTheoryNotes.SectorialRationalAtlas.dissipative_tendsto_zero
#print axioms OperatorTheoryNotes.SectorialRationalAtlas.dissipative_summable
#print axioms OperatorTheoryNotes.SectorialRationalAtlas.dissipative_tsum
#print axioms OperatorTheoryNotes.SectorialRationalAtlas.critical_not_summable
#print axioms OperatorTheoryNotes.SectorialRationalAtlas.sectorial_arctan_mem
#print axioms OperatorTheoryNotes.SectorialRationalAtlas.sectorial_arctan_lt
#print axioms OperatorTheoryNotes.SectorialRationalAtlas.Awedge_nested
#print axioms OperatorTheoryNotes.SectorialRationalAtlas.E_positive_monomial_nonneg
#print axioms OperatorTheoryNotes.SectorialRationalAtlas.pade_k3_witness_neg
#print axioms OperatorTheoryNotes.SectorialRationalAtlas.logfree_tail_summable
#print axioms OperatorTheoryNotes.SectorialRationalAtlas.critical_tail_not_summable
