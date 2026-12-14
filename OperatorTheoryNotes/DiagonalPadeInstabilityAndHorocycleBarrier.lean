import Mathlib
import OperatorTheoryNotes.ToeplitzBasisConstruction
import OperatorTheoryNotes.CogeneratorAndDiagonalPade
import OperatorTheoryNotes.SmallKreissAndSimilarity
import OperatorTheoryNotes.ArnoldLeMerdyAndRenewalClosure

/-!
# Instability of diagonal Padé schemes on Hilbert space block families

Lorist, Meyries and Veraar (arXiv:2608.06272v3) prove that the Crank–Nicolson scheme
`r_{[1,1]}(z) = (1 + z/2)/(1 - z/2)` is unstable in operator norm on Hilbert space (their
Theorem 1.4 and Corollary 1.5). Their argument covers only `p = 1`; it uses the scaling
`hq = 4m/π` and the expansion `-r_{[1,1]}(z) = 1 + 4/z + O(z^{-2})`. This module carries the
argument over to every diagonal Padé scheme `r_{[p,p]}`, `p ≥ 1`. The constant `4` becomes the
residue `2p(p+1)` of `(-1)^p r_{[p,p]}` at infinity (`hasDerivAt_padeR`).

Machine-checked (pure Mathlib on top of `ToeplitzBasisConstruction`, `CogeneratorAndDiagonalPade`,
`SmallKreissAndSimilarity`, `ArnoldLeMerdyAndRenewalClosure`):

* `padeR_pow_tendsto_exp`: `R_p(πμ/(2p(p+1)m))^m → e^{πμ}` for every `p ≥ 1` and `μ ∈ ℂ`;
* rational calculus on the Toeplitz basis (`padeNumOp`, `padeOp`, `padeOp_mult`,
  `inverse_mult`, `norm_mult_sub_le`): `r_{[p,p]}(Δ_ξ) = Δ_{r_{[p,p]}(ξ)}`, where
  `padeOp p T = P_p(T) · Ring.inverse (P_p(-T))`;
* tower generators `A_n = Δ_λ`, `λ_j = 1/(-1 + i y_j)`, `y_0 = 2`, `y_{j+1} = y_j² + 1`
  (`towerGen`). Here `‖e^{tA_n}‖ ≤ 1 + 5α/(1-α)·39` for all `t ≥ 0`, uniformly in `n`
  (`norm_exp_towerGen_le`). The proof is unconditional: the points `-(2λ_j + 1)` are unimodular
  and super-lacunary, so `variation_le_of_superlacunary` gives the variation bound `39`
  (`towerLam_variation_le`);
* `padeOp_towerGen_pow_eventually_ge`: for every `p ≥ 1`,
  `‖r_{[p,p]}(τ_m A_n)^m‖ ≥ e^{-π} n^α/4` for all large `m`, where `τ_m = 2p(p+1)m/π`;
* `diagonal_pade_unbounded_all_orders_hilbert`: fix `p ≥ 1`, `0 < α < 1` and a step `h > 0`.
  The Hilbert-space (Euclidean) block family `G_i = blockGen p α h i` has uniformly bounded
  semigroups, but `sup_i ‖r_{[p,p]}(hG_i)^{m_i}‖ = ∞`;
* direct sums on `lp _ 2`: `blockSemigroup` (norm `≤ 1 + 195α/(1-α)`, `blockSemigroup_add`).
  `blockPade_directSum_not_powerBounded`: the direct sum of the one-step operators is not power
  bounded, *assuming* that they are uniformly bounded;
* `not_bddAbove_norm_pow_of_uniform_calculus`: no normed algebra carrying ring homomorphisms
  `Φ_i` with `‖Φ_i x‖ ≤ C‖x‖` and `Φ_i v = r_{[p,p]}(hG_i)` has `sup_m ‖v^m‖ < ∞`. This is the
  mechanism of `ArnoldLeMerdyAndRenewalClosure.norm_pow_map_le`;
* geometric frequencies (`geomGen`, `three_pow_phase_lock_block_lower`,
  `three_pow_phase_lock_not_uniformly_bounded`): with `y_k = 3^k`, the phase locking
  `e^{-i(π/2)3^j} = -i(-1)^j` gives `‖e^{t_n A_n^{geo}}‖ ≥ n^α/4` at `t_n = (π/2)3^{4n+2}`,
  although every eigenvalue has negative real part. So the geometric blocks admit no uniform
  semigroup bound, in contrast with the tower blocks;
* `tower_one_doubleLog_bounds`: `2^{2^k} ≤ y_k` and `y_k + 1 ≤ 2^{2^{k+1}}`.

Convention: as in `CogeneratorAndDiagonalPade`, `r_{[p,p]}(z) = P_{p,p}(z)/P_{p,p}(-z)` is the
diagonal Padé approximant of `e^{z}` and semigroups are written `e^{tA}`; in the `e^{-z}`,
`e^{-tA}` convention one replaces `z` by `-z` and `A` by `-A` throughout (the poles then lie in
the open left half-plane).

Paper level, not formalized here:

* the unbounded generator `A = ⊕ G_i` (closedness, the identity `e^{tA} = ⊕ e^{tG_i}` as a
  `C₀`-semigroup, and `r_{[p,p]}(hA) = ⊕ r_{[p,p]}(hG_i)`);
* the uniform bound `sup_i ‖r_{[p,p]}(hG_i)‖ < ∞`. It follows from the resolvent bound of a
  bounded semigroup together with the location of the poles of `r_{[p,p]}` in the open right
  half-plane, neither of which is formalized. NUMERICAL: the bound is about
  `1.4` for `p ≤ 4`, `n ≤ 3`;
* quantitative rates of the type `(log log m)^α`.

Remarks on Problem 1.3 of arXiv:2608.06272 (the optimal growth of `e^{tA^{-1}}` for an
exponentially stable `A` on Hilbert space). The known bounds are `≳ (log log t)^α` for every
`α < 1` (LMV) and `≲ log t` (Zwart). Nothing here settles Problem 1.3, and the module proves no
general "double-logarithmic ceiling". What it does prove are two facts about the mechanism.
First, the frequencies of a multiplier construction on these bases cannot be geometric without
losing the semigroup bound (`three_pow_phase_lock_not_uniformly_bounded`). Second, the tower that
keeps the bound has double-exponential scale (`tower_one_doubleLog_bounds`). The problem remains
OPEN.
-/

namespace OperatorTheoryNotes.DiagonalPadeInstabilityAndHorocycleBarrier

open Complex Real Finset Filter Topology
open OperatorTheoryNotes.ToeplitzBasisConstruction
open OperatorTheoryNotes.CogeneratorAndDiagonalPade (padeCoeff padeCoeff_pos padeNum padeRev padeR
  padeR_zero hasDerivAt_padeR hasDerivAt_padeRev padeRev_zero padeNum_eq_rev padeNum_ratio_eq
  tower tower_parity tower_lower lam exp_pi_mu lam3 phase_lock_estimate diagLp norm_diagLp_le
  diagLp_mul diagLp_not_powerBounded diagLp_apply)
open OperatorTheoryNotes.SmallKreissAndSimilarity (multD_mul mult_pow mult_congr mult_smul
  exp_smul_mult variation_le_of_superlacunary)

/-! ### The scalar limit `R_p(πμ/(2p(p+1)m))^m → e^{πμ}` -/

section Scalar

/-- **Scalar engine.** For every order `p ≥ 1` and every `μ ∈ ℂ`,
`R_p(πμ/(2p(p+1)m))^m → e^{πμ}` as `m → ∞`, where `R_p(w) = (-1)^p r_{[p,p]}(1/w)` and
`r_{[p,p]}` approximates `e^{z}` (for the `e^{-z}` approximant: `R_p(w) = (-1)^p r(-1/w)`).
The scaling constant is the residue `2p(p+1)` of `hasDerivAt_padeR`; for `p = 1` it is the
factor `4m/π` used by Lorist, Meyries and Veraar for the Crank–Nicolson scheme. -/
theorem padeR_pow_tendsto_exp (p : ℕ) (hp : 1 ≤ p) (μ : ℂ) :
    Tendsto (fun m : ℕ => padeR p (π * μ / (2 * p * (p + 1) * m)) ^ m) atTop
      (𝓝 (Complex.exp (π * μ))) := by
  have hK : (2 * (p : ℂ) * (p + 1)) ≠ 0 := by
    have : (0 : ℝ) < 2 * p * (p + 1) := by
      have : (1 : ℝ) ≤ p := by exact_mod_cast hp
      positivity
    exact_mod_cast this.ne'
  set c : ℂ := π * μ / (2 * p * (p + 1)) with hc
  have harg : ∀ m : ℕ, π * μ / (2 * p * (p + 1) * m) = c / m := by
    intro m; rw [hc, div_div]
  simp_rw [harg]
  by_cases hc0 : c = 0
  · have hμ : π * μ = 0 := by
      rw [hc, div_eq_zero_iff] at hc0
      exact hc0.resolve_right hK
    rw [hc0, hμ]
    simp [padeR_zero]
  · have hslope := (hasDerivAt_iff_tendsto_slope.1 (hasDerivAt_padeR p hp))
    have hw : Tendsto (fun m : ℕ => c / (m : ℂ)) atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨tendsto_const_div_atTop_nhds_zero_nat c, ?_⟩
      filter_upwards [eventually_ne_atTop 0] with m hm
      exact div_ne_zero hc0 (by exact_mod_cast hm)
    have hlim : Tendsto (fun m : ℕ => (m : ℂ) * (padeR p (c / m) - 1)) atTop
        (𝓝 (c * (2 * p * (p + 1)))) := by
      refine ((hslope.comp hw).const_mul c).congr' ?_
      filter_upwards [eventually_ne_atTop 0] with m hm
      have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm
      simp only [Function.comp, slope_def_field, padeR_zero, sub_zero]
      field_simp
    have hct : c * (2 * p * (p + 1)) = π * μ := by
      rw [hc, div_mul_cancel₀ _ hK]
    rw [hct] at hlim
    refine (Complex.tendsto_one_add_pow_exp_of_tendsto hlim).congr ?_
    intro m; ring_nf

end Scalar

/-! ### Multipliers of the Toeplitz basis: algebra and rational calculus -/

section MultAlgebra

variable (n : ℕ) (α : ℝ)

theorem mult_add (ξ η : ℕ → ℂ) :
    mult n α (fun p => ξ p + η p) = mult n α ξ + mult n α η := by
  simp only [mult]
  rw [← opE_add, ← multD_add]
  rfl

theorem mult_mul (ξ η : ℕ → ℂ) :
    mult n α ξ * mult n α η = mult n α (fun p => ξ p * η p) := by
  simp only [mult]
  rw [← opE_mul, multD_mul]
  rfl

theorem mult_const_one : mult n α (fun _ => 1) = 1 := by
  simp only [mult]
  rw [show (fun _ : Fin n ⊕ Fin n => (1 : ℂ)) = fun _ => 1 from rfl, multD_one, opE_one]

theorem mult_neg (ξ : ℕ → ℂ) : mult n α (fun p => -ξ p) = -mult n α ξ := by
  rw [show (fun p => -ξ p) = fun p => (-1 : ℂ) * ξ p by funext p; ring, mult_smul]
  ext x; simp

theorem mult_sub (ξ η : ℕ → ℂ) :
    mult n α (fun p => ξ p - η p) = mult n α ξ - mult n α η := by
  rw [show (fun p => ξ p - η p) = fun p => ξ p + -η p by funext p; ring, mult_add, mult_neg,
    sub_eq_add_neg]

/-- `ξ ↦ Δ_ξ` as a `ℂ`-linear map. -/
noncomputable def multLin :
    (ℕ → ℂ) →ₗ[ℂ] (EuclideanSpace ℂ (Fin n ⊕ Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n ⊕ Fin n)) where
  toFun ξ := mult n α ξ
  map_add' ξ η := mult_add n α ξ η
  map_smul' c ξ := mult_smul n α c ξ

/-- Two multipliers whose symbols are `M`-close on the first `2n` indices are `4n^α M`-close. -/
theorem norm_mult_sub_le (hn : 1 ≤ n) (h0 : 0 ≤ α) (h1 : α < 1) (ξ η : ℕ → ℂ) {M : ℝ}
    (h : ∀ p < 2 * n, ‖ξ p - η p‖ ≤ M) :
    ‖mult n α ξ - mult n α η‖ ≤ 4 * (n : ℝ) ^ α * M := by
  rw [← mult_sub]
  exact norm_mult_le_max n hn h0 h1 _ h

end MultAlgebra

section RationalCalculus

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℂ 𝔸]

/-- The diagonal Padé numerator `P_p(T) = ∑_{k ≤ p} c_k T^k` evaluated in a `ℂ`-algebra. -/
noncomputable def padeNumOp (p : ℕ) (T : 𝔸) : 𝔸 :=
  ∑ k ∈ range (p + 1), ((padeCoeff p k : ℚ) : ℂ) • T ^ k

/-- The diagonal Padé scheme `r_{[p,p]}(T) = P_p(T) P_p(-T)^{-1}` (with `Ring.inverse`, so it
is the genuine rational function of `T` whenever `P_p(-T)` is invertible). -/
noncomputable def padeOp (p : ℕ) (T : 𝔸) : 𝔸 :=
  padeNumOp p T * Ring.inverse (padeNumOp p (-T))

end RationalCalculus

section MultCalculus

variable (n : ℕ) (α : ℝ)

theorem padeNumOp_mult (p : ℕ) (ξ : ℕ → ℂ) :
    padeNumOp p (mult n α ξ) = mult n α (fun j => padeNum p (ξ j)) := by
  have hf : (fun j => padeNum p (ξ j)) =
      ∑ k ∈ range (p + 1), ((padeCoeff p k : ℚ) : ℂ) • (fun j => ξ j ^ k) := by
    funext j
    simp only [padeNum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [hf, show mult n α (∑ k ∈ range (p + 1), ((padeCoeff p k : ℚ) : ℂ) • (fun j => ξ j ^ k))
      = multLin n α (∑ k ∈ range (p + 1), ((padeCoeff p k : ℚ) : ℂ) • (fun j => ξ j ^ k)) from rfl,
    map_sum, padeNumOp]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, mult_pow]
  rfl

theorem inverse_mult (d : ℕ → ℂ) (hd : ∀ j < 2 * n, d j ≠ 0) :
    Ring.inverse (mult n α d) = mult n α (fun j => (d j)⁻¹) := by
  have h1 : mult n α d * mult n α (fun j => (d j)⁻¹) = 1 := by
    rw [mult_mul, ← mult_const_one n α]
    exact mult_congr n α fun j hj => mul_inv_cancel₀ (hd j hj)
  have h2 : mult n α (fun j => (d j)⁻¹) * mult n α d = 1 := by
    rw [mult_mul, ← mult_const_one n α]
    exact mult_congr n α fun j hj => inv_mul_cancel₀ (hd j hj)
  let u : (EuclideanSpace ℂ (Fin n ⊕ Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n ⊕ Fin n))ˣ :=
    ⟨mult n α d, mult n α (fun j => (d j)⁻¹), h1, h2⟩
  exact Ring.inverse_unit u

/-- On the Toeplitz basis the Padé scheme acts on symbols:
`r_{[p,p]}(Δ_ξ) = Δ_{P_p(ξ)/P_p(-ξ)}` when `P_p(-ξ_j) ≠ 0` for `j < 2n`. -/
theorem padeOp_mult (p : ℕ) (ξ : ℕ → ℂ) (hd : ∀ j < 2 * n, padeNum p (-ξ j) ≠ 0) :
    padeOp p (mult n α ξ) = mult n α (fun j => padeNum p (ξ j) / padeNum p (-ξ j)) := by
  rw [padeOp, ← mult_neg, padeNumOp_mult, padeNumOp_mult, inverse_mult n α _ hd, mult_mul]
  rfl

end MultCalculus

/-! ### The tower generator: uniformly bounded semigroups on `ℂ^{2n}` -/

section TowerGenerator

/-- Eigenvalues `λ_j = 1/(-1 + i y_j)` with the tower `y_0 = 2`, `y_{j+1} = y_j² + 1`
(the sequence of Lorist–Meyries–Veraar, indexed from `0`). -/
noncomputable def towerLam (j : ℕ) : ℂ := lam (tower 1 j)

/-- The points `μ_j = -1 + i y_j = 1/λ_j` on the line `Re μ = -1`. -/
noncomputable def towerMu (j : ℕ) : ℂ := -1 + ((tower 1 j : ℕ) : ℂ) * I

/-- The generator block `A_n = Δ_λ` on `ℂ^{2n}` (Euclidean norm): `A_n z_j = λ_j z_j`. -/
noncomputable def towerGen (n : ℕ) (α : ℝ) :
    EuclideanSpace ℂ (Fin n ⊕ Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n ⊕ Fin n) :=
  mult n α towerLam

theorem towerMu_ne_zero (j : ℕ) : towerMu j ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp [towerMu] at this

theorem towerLam_eq (j : ℕ) : towerLam j = 1 / towerMu j := by
  simp [towerLam, lam, towerMu]

theorem towerLam_ne_zero (j : ℕ) : towerLam j ≠ 0 := by
  rw [towerLam_eq]; exact one_div_ne_zero (towerMu_ne_zero j)

theorem sq_norm_neg_one_add (y : ℝ) : ‖(-1 + (y : ℂ) * I)‖ ^ 2 = 1 + y ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring

theorem sq_norm_one_add (y : ℝ) : ‖(1 + (y : ℂ) * I)‖ ^ 2 = 1 + y ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring

theorem sq_norm_lam (y : ℝ) : ‖lam y‖ ^ 2 = 1 / (1 + y ^ 2) := by
  rw [lam, norm_div, norm_one, div_pow, one_pow, sq_norm_neg_one_add]

theorem neg_one_add_ne_zero (y : ℝ) : (-1 + (y : ℂ) * I) ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this

/-- `2λ + 1 = (1 + iy)/(-1 + iy)` is unimodular: `λ` lies on the circle `|λ + 1/2| = 1/2`. -/
theorem norm_two_lam_add_one (y : ℝ) : ‖2 * lam y + 1‖ = 1 := by
  have hne := neg_one_add_ne_zero y
  have he : 2 * lam y + 1 = (1 + (y : ℂ) * I) / (-1 + (y : ℂ) * I) := by
    rw [lam]; field_simp; ring
  have hn : ‖(1 + (y : ℂ) * I)‖ = ‖(-1 + (y : ℂ) * I)‖ := by
    rw [← Real.sqrt_sq (norm_nonneg (1 + (y : ℂ) * I)),
      ← Real.sqrt_sq (norm_nonneg (-1 + (y : ℂ) * I)), sq_norm_one_add, sq_norm_neg_one_add]
  rw [he, norm_div, hn, div_self (norm_ne_zero_iff.2 hne)]

theorem tower_one_succ_cast (k : ℕ) :
    ((tower 1 (k + 1) : ℕ) : ℝ) = ((tower 1 k : ℕ) : ℝ) ^ 2 + 1 := by
  rw [OperatorTheoryNotes.CogeneratorAndDiagonalPade.tower_succ]; push_cast; ring

theorem tower_one_ge_two (k : ℕ) : (2 : ℝ) ≤ ((tower 1 k : ℕ) : ℝ) := by
  exact_mod_cast OperatorTheoryNotes.CogeneratorAndDiagonalPade.tower_pos 1 le_rfl k

/-- Chord ratios of the tower: `|λ_{k+1}| ≤ |λ_k|/2` and `|λ_{k+1}| ≤ 4|λ_k|²`. -/
theorem towerLam_chord (k : ℕ) :
    ‖towerLam (k + 1)‖ ≤ ‖towerLam k‖ / 2 ∧ ‖towerLam (k + 1)‖ ≤ 4 * ‖towerLam k‖ ^ 2 := by
  set y : ℝ := ((tower 1 k : ℕ) : ℝ) with hy
  have hy2 : 2 ≤ y := tower_one_ge_two k
  have h1 : ‖towerLam (k + 1)‖ ^ 2 = 1 / (1 + (y ^ 2 + 1) ^ 2) := by
    rw [towerLam, sq_norm_lam, tower_one_succ_cast]
  have h0 : ‖towerLam k‖ ^ 2 = 1 / (1 + y ^ 2) := by rw [towerLam, sq_norm_lam]
  constructor
  · rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero, div_pow, h1, h0]
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have hy4 : 4 ≤ y ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hy4 (sq_nonneg y)]
  · rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero, mul_pow,
      ← pow_mul, show 2 * 2 = 2 * 2 from rfl, pow_mul, h1, h0]
    rw [div_pow, one_pow, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith

/-- **Uniform variation bound for the tower semigroup symbols** (from the super-lacunary bound
`variation_le_of_superlacunary`): `∑_{k<M} |e^{tλ_k} - e^{tλ_{k+1}}| ≤ 39` for all `t ≥ 0`
and all `M`. -/
theorem towerLam_variation_le (t : ℝ) (ht : 0 ≤ t) (M : ℕ) :
    ∑ k ∈ range M, ‖Complex.exp (t * towerLam k) - Complex.exp (t * towerLam (k + 1))‖ ≤ 39 := by
  set ζ : ℕ → ℂ := fun k => -(2 * towerLam k + 1) with hζ
  have hζn : ∀ k, ‖ζ k‖ = 1 := fun k => by
    simp only [hζ, norm_neg, towerLam]; exact norm_two_lam_add_one _
  have hζ1 : ∀ k, ζ k + 1 = -2 * towerLam k := fun k => by simp only [hζ]; ring
  have hchord : ∀ k, ‖ζ k + 1‖ = 2 * ‖towerLam k‖ := fun k => by
    rw [hζ1, norm_mul, norm_neg]; norm_num
  have hpos : ∀ k, 0 < ‖ζ k + 1‖ := fun k => by
    rw [hchord]; exact mul_pos two_pos (norm_pos_iff.2 (towerLam_ne_zero k))
  have hhalf : ∀ k, ‖ζ (k + 1) + 1‖ ≤ ‖ζ k + 1‖ / 2 := fun k => by
    rw [hchord, hchord]; have := (towerLam_chord k).1; linarith
  have hsq : ∀ k, ‖ζ (k + 1) + 1‖ ≤ 2 * ‖ζ k + 1‖ ^ 2 := fun k => by
    rw [hchord, hchord]; have := (towerLam_chord k).2; nlinarith
  have h := variation_le_of_superlacunary ζ hζn hpos hhalf hsq (((-(t / 2)) : ℝ) : ℂ) M
  have hz : ‖((((-(t / 2)) : ℝ)) : ℂ)‖ = t / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by linarith)]
  have harg : ∀ k, (((-(t / 2)) : ℝ) : ℂ) * ζ k - ‖((((-(t / 2)) : ℝ)) : ℂ)‖ = t * towerLam k :=
    fun k => by rw [hz]; simp only [hζ]; push_cast; ring
  simp only [harg] at h
  exact h

theorem norm_exp_mul_towerLam_le (t : ℝ) (ht : 0 ≤ t) (j : ℕ) :
    ‖Complex.exp (t * towerLam j)‖ ≤ 1 := by
  rw [Complex.norm_exp, Real.exp_le_one_iff, Complex.re_ofReal_mul, towerLam,
    OperatorTheoryNotes.CogeneratorAndDiagonalPade.lam_re]
  exact mul_nonpos_of_nonneg_of_nonpos ht (div_nonpos_of_nonpos_of_nonneg (by norm_num)
    (by positivity))

/-- **Uniformly bounded semigroups.** For `0 ≤ α < 1`, every `n ≥ 1` and every `t ≥ 0`,
`‖e^{tA_n}‖ ≤ 1 + 5α/(1-α) · 39`, independently of `n`. -/
theorem norm_exp_towerGen_le (n : ℕ) (hn : 1 ≤ n) {α : ℝ} (h0 : 0 ≤ α) (h1 : α < 1)
    (t : ℝ) (ht : 0 ≤ t) :
    ‖NormedSpace.exp ((t : ℂ) • towerGen n α)‖ ≤ 1 + 5 * α / (1 - α) * 39 := by
  rw [towerGen, exp_smul_mult]
  refine (norm_mult_le_variation n hn h0 h1 _ (M := 1)
    (fun j _ => norm_exp_mul_towerLam_le t ht j)).trans ?_
  have hc : 0 ≤ 5 * α / (1 - α) := div_nonneg (by linarith) (by linarith)
  gcongr
  exact towerLam_variation_le t ht _

/-- The same bound for the rescaled generators `s A_n`, `s ≥ 0`. -/
theorem norm_exp_smul_towerGen_le (n : ℕ) (hn : 1 ≤ n) {α : ℝ} (h0 : 0 ≤ α) (h1 : α < 1)
    (s : ℝ) (hs : 0 ≤ s) (t : ℝ) (ht : 0 ≤ t) :
    ‖NormedSpace.exp ((t : ℂ) • ((s : ℂ) • towerGen n α))‖ ≤ 1 + 5 * α / (1 - α) * 39 := by
  rw [smul_smul, show (t : ℂ) * s = ((t * s : ℝ) : ℂ) by push_cast; ring]
  exact norm_exp_towerGen_le n hn h0 h1 _ (mul_nonneg ht hs)

end TowerGenerator

/-! ### Power lower bounds for every diagonal Padé scheme -/

section PadeLowerBound

theorem neg_one_pow_tower (j : ℕ) : (-1 : ℂ) ^ (tower 1 j) = (-1) ^ j := by
  rw [neg_one_pow_eq_pow_mod_two, tower_parity, ← neg_one_pow_eq_pow_mod_two]

theorem exp_pi_towerMu (j : ℕ) :
    Complex.exp (π * towerMu j) = (-(Real.exp (-π) : ℂ)) * (-(-1 : ℂ) ^ j) := by
  rw [towerMu, exp_pi_mu, neg_one_pow_tower]; ring

/-- `‖e^{πA_n^{-1}}‖ ≥ e^{-π} n^α/2`, written on symbols: `‖Δ_{e^{πμ}}‖ ≥ e^{-π} n^α / 2`. -/
theorem norm_mult_exp_pi_towerMu_ge (n : ℕ) (hn : 1 ≤ n) {α : ℝ} (h0 : 0 ≤ α) (h1 : α < 1) :
    Real.exp (-π) * (n : ℝ) ^ α / 2 ≤ ‖mult n α (fun j => Complex.exp (π * towerMu j))‖ := by
  simp_rw [exp_pi_towerMu]
  rw [mult_smul, norm_smul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (norm_mult_alt n hn h0 h1).1 (Real.exp_pos _).le

theorem one_div_scale_mul_towerLam (p : ℕ) (hp : 1 ≤ p) (m : ℕ) (hm : 1 ≤ m) (j : ℕ) :
    1 / (((2 * p * (p + 1) * m / π : ℝ) : ℂ) * towerLam j) =
      π * towerMu j / (2 * p * (p + 1) * m) := by
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hp1 : (p : ℂ) + 1 ≠ 0 := by exact_mod_cast (show p + 1 ≠ 0 by omega)
  rw [towerLam_eq]
  have hμ := towerMu_ne_zero j
  push_cast
  field_simp

theorem tendsto_scaled_arg (p : ℕ) (μ : ℂ) :
    Tendsto (fun m : ℕ => π * μ / (2 * p * (p + 1) * m)) atTop (𝓝 0) := by
  have := tendsto_const_div_atTop_nhds_zero_nat (π * μ / (2 * p * (p + 1)))
  refine this.congr fun m => ?_
  rw [div_div]

/-- **Instability of every diagonal Padé scheme on the tower blocks.** For every order `p ≥ 1`,
`0 ≤ α < 1` and `n ≥ 1`, with the step-size scaling `τ_m = 2p(p+1)m/π` (the residue of
`hasDerivAt_padeR`), one has `‖r_{[p,p]}(τ_m A_n)^m‖ ≥ e^{-π} n^α / 4` for all large `m`. -/
theorem padeOp_towerGen_pow_eventually_ge (p : ℕ) (hp : 1 ≤ p) (n : ℕ) (hn : 1 ≤ n) {α : ℝ}
    (h0 : 0 ≤ α) (h1 : α < 1) :
    ∀ᶠ m : ℕ in atTop, Real.exp (-π) * (n : ℝ) ^ α / 4 ≤
      ‖padeOp p (((2 * p * (p + 1) * m / π : ℝ) : ℂ) • towerGen n α) ^ m‖ := by
  set ε : ℝ := Real.exp (-π) / 16 with hε
  have hεpos : 0 < ε := by positivity
  have hc0 : padeRev p 0 ≠ 0 := by
    rw [padeRev_zero]; exact_mod_cast (padeCoeff_pos p p).ne'
  -- denominators are eventually invertible
  have hA : ∀ j ∈ range (2 * n), ∀ᶠ m : ℕ in atTop,
      padeRev p (-(π * towerMu j / (2 * p * (p + 1) * m))) ≠ 0 := by
    intro j _
    have hc : ContinuousAt (padeRev p) 0 := (hasDerivAt_padeRev p hp).continuousAt
    have ht := (tendsto_scaled_arg p (towerMu j)).neg
    rw [neg_zero] at ht
    exact (hc.tendsto.comp ht).eventually_ne hc0
  -- the scalar limits
  have hB : ∀ j ∈ range (2 * n), ∀ᶠ m : ℕ in atTop,
      ‖padeR p (π * towerMu j / (2 * p * (p + 1) * m)) ^ m - Complex.exp (π * towerMu j)‖
        < ε := by
    intro j _
    have := (padeR_pow_tendsto_exp p hp (towerMu j)).eventually (Metric.ball_mem_nhds _ hεpos)
    filter_upwards [this] with m hm
    rwa [dist_eq_norm] at hm
  filter_upwards [(eventually_all_finset _).2 hA, (eventually_all_finset _).2 hB,
    eventually_ge_atTop 1] with m hAm hBm hm
  set τ : ℝ := 2 * p * (p + 1) * m / π with hτ
  have hz : ∀ j, ((τ : ℂ) * towerLam j) ≠ 0 := fun j => by
    refine mul_ne_zero ?_ (towerLam_ne_zero j)
    have : (0 : ℝ) < τ := by
      have : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have : (1 : ℝ) ≤ p := by exact_mod_cast hp
      rw [hτ]; positivity
    exact_mod_cast this.ne'
  have hsm : (τ : ℂ) • towerGen n α = mult n α (fun j => (τ : ℂ) * towerLam j) := by
    rw [towerGen, mult_smul]
  have hden : ∀ j < 2 * n, padeNum p (-((τ : ℂ) * towerLam j)) ≠ 0 := by
    intro j hj
    rw [padeNum_eq_rev p (neg_ne_zero.2 (hz j))]
    refine mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 (hz j))) ?_
    rw [show 1 / -((τ : ℂ) * towerLam j) = -(1 / ((τ : ℂ) * towerLam j)) by ring, hτ,
      one_div_scale_mul_towerLam p hp m hm j]
    exact hAm j (mem_range.2 hj)
  have hsym : ∀ j, (padeNum p ((τ : ℂ) * towerLam j) / padeNum p (-((τ : ℂ) * towerLam j))) ^ m
      = (-1 : ℂ) ^ (p * m) * padeR p (π * towerMu j / (2 * p * (p + 1) * m)) ^ m := by
    intro j
    rw [padeNum_ratio_eq p (hz j), hτ, one_div_scale_mul_towerLam p hp m hm j, mul_pow, pow_mul]
  rw [hsm, padeOp_mult n α p _ hden, mult_pow]
  simp_rw [hsym]
  rw [mult_smul, norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  have hdiff := norm_mult_sub_le n α hn h0 h1
    (fun j => padeR p (π * towerMu j / (2 * p * (p + 1) * m)) ^ m)
    (fun j => Complex.exp (π * towerMu j)) (M := ε) (fun j hj => (hBm j (mem_range.2 hj)).le)
  have hlow := norm_mult_exp_pi_towerMu_ge n hn h0 h1
  have htri := norm_sub_norm_le (mult n α (fun j => Complex.exp (π * towerMu j)))
    (mult n α (fun j => padeR p (π * towerMu j / (2 * p * (p + 1) * m)) ^ m))
  rw [norm_sub_rev] at htri
  have hε4 : 4 * (n : ℝ) ^ α * ε = Real.exp (-π) * (n : ℝ) ^ α / 4 := by rw [hε]; ring
  linarith

end PadeLowerBound

/-! ### Hilbert-space block families and direct sums -/

section HilbertFamily

/-- Block `(n, m)`: the generator `s_{m} A_{n+1}` on `ℂ^{2(n+1)}`, with `s_m = 2p(p+1)m/(πh)`, so
that `h · s_m A_{n+1} = τ_m A_{n+1}`. -/
noncomputable def blockGen (p : ℕ) (α h : ℝ) (i : ℕ × ℕ) :
    EuclideanSpace ℂ (Fin (i.1 + 1) ⊕ Fin (i.1 + 1)) →L[ℂ]
      EuclideanSpace ℂ (Fin (i.1 + 1) ⊕ Fin (i.1 + 1)) :=
  ((2 * p * (p + 1) * i.2 / (π * h) : ℝ) : ℂ) • towerGen (i.1 + 1) α

theorem norm_exp_blockGen_le (p : ℕ) {α : ℝ} (h0 : 0 ≤ α) (h1 : α < 1) {h : ℝ} (hh : 0 < h)
    (i : ℕ × ℕ) (t : ℝ) (ht : 0 ≤ t) :
    ‖NormedSpace.exp ((t : ℂ) • blockGen p α h i)‖ ≤ 1 + 5 * α / (1 - α) * 39 :=
  norm_exp_smul_towerGen_le (i.1 + 1) (by omega) h0 h1 _ (by positivity) t ht

theorem smul_blockGen (p : ℕ) (α : ℝ) {h : ℝ} (hh : 0 < h) (i : ℕ × ℕ) :
    (h : ℂ) • blockGen p α h i = ((2 * p * (p + 1) * i.2 / π : ℝ) : ℂ) • towerGen (i.1 + 1) α := by
  rw [blockGen, smul_smul]
  congr 1
  have : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp

/-- **Every diagonal Padé scheme is unstable on a Hilbert-space family with uniformly bounded
semigroups.** Fix `p ≥ 1`, `0 < α < 1` and a step size `h > 0`. The generators
`G_i = blockGen p α h i` on the Euclidean spaces `ℂ^{2(i.1+1)}` satisfy
`sup_{i, t ≥ 0} ‖e^{tG_i}‖ ≤ 1 + 195α/(1-α)`, whereas `sup_i ‖r_{[p,p]}(hG_i)^{i.2}‖ = ∞`. -/
theorem diagonal_pade_unbounded_all_orders_hilbert (p : ℕ) (hp : 1 ≤ p) {α : ℝ} (h0 : 0 < α)
    (h1 : α < 1) {h : ℝ} (hh : 0 < h) :
    (∀ i : ℕ × ℕ, ∀ t : ℝ, 0 ≤ t →
      ‖NormedSpace.exp ((t : ℂ) • blockGen p α h i)‖ ≤ 1 + 5 * α / (1 - α) * 39) ∧
    (∀ C : ℝ, ∃ i : ℕ × ℕ, C < ‖padeOp p ((h : ℂ) • blockGen p α h i) ^ i.2‖) := by
  refine ⟨fun i t ht => norm_exp_blockGen_le p h0.le h1 hh i t ht, fun C => ?_⟩
  have hgrow : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ α) atTop atTop :=
    (tendsto_rpow_atTop h0).comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  obtain ⟨n, hn⟩ := (hgrow.eventually_gt_atTop (4 * Real.exp π * C)).exists
  obtain ⟨m, hm⟩ := (padeOp_towerGen_pow_eventually_ge p hp (n + 1) (by omega) h0.le h1).exists
  refine ⟨(n, m), ?_⟩
  rw [smul_blockGen p α hh]
  refine lt_of_lt_of_le ?_ hm
  have he : Real.exp (-π) * Real.exp π = 1 := by rw [← Real.exp_add]; simp
  have hepos := Real.exp_pos (-π)
  have : C = Real.exp (-π) * (4 * Real.exp π * C) / 4 := by
    rw [show Real.exp (-π) * (4 * Real.exp π * C) / 4 = C * (Real.exp (-π) * Real.exp π) by ring,
      he, mul_one]
  rw [this]
  push_cast at hn ⊢
  gcongr

/-- The direct sum `⊕_i e^{tG_i}` is a bounded operator on the Hilbert direct sum
`lp (fun i => ℂ^{2(i.1+1)}) 2`, with norm at most `1 + 195α/(1-α)` for every `t ≥ 0`. -/
noncomputable def blockSemigroup (p : ℕ) {α : ℝ} (h0 : 0 ≤ α) (h1 : α < 1) {h : ℝ} (hh : 0 < h)
    (t : ℝ) (ht : 0 ≤ t) :
    lp (fun i : ℕ × ℕ => EuclideanSpace ℂ (Fin (i.1 + 1) ⊕ Fin (i.1 + 1))) 2 →L[ℂ]
      lp (fun i : ℕ × ℕ => EuclideanSpace ℂ (Fin (i.1 + 1) ⊕ Fin (i.1 + 1))) 2 :=
  diagLp (fun i => NormedSpace.exp ((t : ℂ) • blockGen p α h i)) (1 + 5 * α / (1 - α) * 39)
    (by have : 0 ≤ 5 * α / (1 - α) := div_nonneg (by linarith) (by linarith); positivity)
    (fun i => norm_exp_blockGen_le p h0 h1 hh i t ht)

theorem norm_blockSemigroup_le (p : ℕ) {α : ℝ} (h0 : 0 ≤ α) (h1 : α < 1) {h : ℝ} (hh : 0 < h)
    (t : ℝ) (ht : 0 ≤ t) :
    ‖blockSemigroup p h0 h1 hh t ht‖ ≤ 1 + 5 * α / (1 - α) * 39 :=
  norm_diagLp_le _ _ _ _

theorem exp_smul_blockGen (p : ℕ) (α h : ℝ) (i : ℕ × ℕ) (t : ℝ) :
    NormedSpace.exp ((t : ℂ) • blockGen p α h i) = mult (i.1 + 1) α
      (fun j => Complex.exp (t * (((2 * p * (p + 1) * i.2 / (π * h) : ℝ) : ℂ) * towerLam j))) := by
  rw [blockGen, towerGen, ← mult_smul, exp_smul_mult]

/-- The semigroup law on the direct sum: `S(t + s) = S(t) S(s)`. -/
theorem blockSemigroup_add (p : ℕ) {α : ℝ} (h0 : 0 ≤ α) (h1 : α < 1) {h : ℝ} (hh : 0 < h)
    (t s : ℝ) (ht : 0 ≤ t) (hs : 0 ≤ s) :
    blockSemigroup p h0 h1 hh (t + s) (add_nonneg ht hs) =
      blockSemigroup p h0 h1 hh t ht * blockSemigroup p h0 h1 hh s hs := by
  refine ContinuousLinearMap.ext fun x => lp.ext (funext fun i => ?_)
  rw [mul_apply_eq_comp]
  simp only [blockSemigroup, diagLp_apply]
  rw [exp_smul_blockGen, exp_smul_blockGen, exp_smul_blockGen, ← mul_apply_eq_comp,
    mult_mul]
  congr 3
  funext j
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- If the one-step operators `r_{[p,p]}(hG_i)` are uniformly bounded (so that their direct sum
`⊕_i r_{[p,p]}(hG_i)` is a bounded operator on the Hilbert direct sum), then this direct sum is
not power bounded. The uniform bound is not proved here (see the module docstring). -/
theorem blockPade_directSum_not_powerBounded (p : ℕ) (hp : 1 ≤ p) {α : ℝ} (h0 : 0 < α)
    (h1 : α < 1) {h : ℝ} (hh : 0 < h) (L : ℝ) (hL : 0 ≤ L)
    (hR : ∀ i, ‖padeOp p ((h : ℂ) • blockGen p α h i)‖ ≤ L) :
    ¬ ∃ K : ℝ, ∀ k : ℕ, ‖diagLp (E := fun i : ℕ × ℕ =>
      EuclideanSpace ℂ (Fin (i.1 + 1) ⊕ Fin (i.1 + 1)))
      (fun i => padeOp p ((h : ℂ) • blockGen p α h i)) L hL hR ^ k‖ ≤ K :=
  diagLp_not_powerBounded _ L hL hR (fun i => i.2)
    (fun i => ‖padeOp p ((h : ℂ) • blockGen p α h i) ^ i.2‖) (fun _ => le_rfl)
    (diagonal_pade_unbounded_all_orders_hilbert p hp h0 h1 hh).2

/-- **No uniformly bounded functional calculus captures the Padé powers.** Let `𝒜` be a normed
ring containing an element `v`, and let `Φ_i : 𝒜 → L(ℂ^{2(i.1+1)})` be ring homomorphisms with
`‖Φ_i x‖ ≤ C ‖x‖` for all `i` and `Φ_i v = r_{[p,p]}(hG_i)`. Then `sup_m ‖v^m‖ = ∞`. This is the
mechanism of `norm_pow_map_le` (Arnold–Le Merdy), applied to the families above. -/
theorem not_bddAbove_norm_pow_of_uniform_calculus (p : ℕ) (hp : 1 ≤ p) {α : ℝ} (h0 : 0 < α)
    (h1 : α < 1) {h : ℝ} (hh : 0 < h) {𝒜 : Type*} [NormedRing 𝒜] (v : 𝒜)
    (Φ : ∀ i : ℕ × ℕ, 𝒜 →+* (EuclideanSpace ℂ (Fin (i.1 + 1) ⊕ Fin (i.1 + 1)) →L[ℂ]
      EuclideanSpace ℂ (Fin (i.1 + 1) ⊕ Fin (i.1 + 1))))
    (C : ℝ) (hΦ : ∀ i x, ‖Φ i x‖ ≤ C * ‖x‖)
    (hv : ∀ i, Φ i v = padeOp p ((h : ℂ) • blockGen p α h i)) :
    ¬ BddAbove (Set.range fun m : ℕ => ‖v ^ m‖) := by
  rintro ⟨B, hB⟩
  have hBm : ∀ m, ‖v ^ m‖ ≤ B := fun m => hB ⟨m, rfl⟩
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hBm 0)
  obtain ⟨i, hi⟩ := (diagonal_pade_unbounded_all_orders_hilbert p hp h0 h1 hh).2 (|C| * B)
  have h2 := OperatorTheoryNotes.ArnoldLeMerdyAndRenewalClosure.norm_pow_map_le (Φ i) (hΦ i) v i.2
  rw [hv] at h2
  have h3 : C * ‖v ^ i.2‖ ≤ |C| * B :=
    (mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (hBm _) (abs_nonneg C))
  linarith

end HilbertFamily

/-! ### Geometric frequencies: the phase-locked semigroup blow-up -/

section GeometricBarrier

/-- The block with geometric frequencies `y_k = 3^k`, `k = 2n+3, …, 4n+2`:
`A_n^{geo} z_j = λ_{j+2n+3} z_j` with `λ_k = 1/(-1 + i3^k)`. -/
noncomputable def geomGen (n : ℕ) (α : ℝ) :
    EuclideanSpace ℂ (Fin n ⊕ Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n ⊕ Fin n) :=
  mult n α (fun j => lam3 (j + 2 * n + 3))

theorem phase_window_le (n k : ℕ) (hk : 2 * n + 3 ≤ k) :
    2 * (π / 2 * (3 : ℝ) ^ (2 * (2 * n + 1))) / 9 ^ k ≤ π / 81 := by
  have h9 : (9 : ℝ) ^ (2 * n + 3) ≤ 9 ^ k := pow_le_pow_right₀ (by norm_num) hk
  have he : (9 : ℝ) ^ (2 * n + 3) = 81 * 3 ^ (2 * (2 * n + 1)) := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, ← pow_mul, show (81 : ℝ) = 3 ^ 4 by norm_num,
      ← pow_add]
    ring_nf
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  have : 0 ≤ π * 3 ^ (2 * (2 * n + 1)) := by positivity
  nlinarith [Real.pi_pos]

/-- **Phase-locked blow-up for geometric frequencies.** At `t_n = (π/2) 3^{4n+2}` the semigroup
of the geometric block satisfies `‖e^{t_n A_n^{geo}}‖ ≥ n^α/4`, although all eigenvalues lie
in `Re λ < 0`. -/
theorem three_pow_phase_lock_block_lower (n : ℕ) (hn : 1 ≤ n) {α : ℝ} (h0 : 0 ≤ α)
    (h1 : α < 1) :
    (n : ℝ) ^ α / 4 ≤
      ‖NormedSpace.exp (((π / 2 * (3 : ℝ) ^ (2 * (2 * n + 1)) : ℝ) : ℂ) • geomGen n α)‖ := by
  rw [geomGen, exp_smul_mult]
  set T : ℝ := π / 2 * (3 : ℝ) ^ (2 * (2 * n + 1))
  have hclose : ∀ j < 2 * n, ‖Complex.exp (T * lam3 (j + 2 * n + 3)) -
      (-I) * (-(-1 : ℂ) ^ j)‖ ≤ π / 81 := by
    intro j hj
    have hk : j + 2 * n + 3 ≤ 2 * (2 * n + 1) := by omega
    have hsign : (-1 : ℂ) ^ (j + 2 * n + 3) = -(-1) ^ j := by
      rw [pow_add, pow_add, show 2 * n = 2 * n from rfl, pow_mul]; norm_num
    have := phase_lock_estimate (2 * n + 1) (j + 2 * n + 3) hk
    rw [hsign] at this
    exact this.trans (phase_window_le n _ (by omega))
  have hdiff := norm_mult_sub_le n α hn h0 h1 (fun j => Complex.exp (T * lam3 (j + 2 * n + 3)))
    (fun j => (-I) * (-(-1 : ℂ) ^ j)) hclose
  have halt : ‖mult n α (fun j => (-I) * (-(-1 : ℂ) ^ j))‖ =
      ‖mult n α (fun p => -(-1 : ℂ) ^ p)‖ := by
    rw [mult_smul, norm_smul, norm_neg, Complex.norm_I, one_mul]
  have hlow := (norm_mult_alt n hn h0 h1).1
  have htri := norm_sub_norm_le (mult n α (fun j => (-I) * (-(-1 : ℂ) ^ j)))
    (mult n α (fun j => Complex.exp (T * lam3 (j + 2 * n + 3))))
  rw [norm_sub_rev] at htri
  have hpi : π ≤ 4 := Real.pi_le_four
  have hnα : 0 ≤ (n : ℝ) ^ α := by positivity
  nlinarith

/-- Consequently the geometric blocks admit no uniform semigroup bound when `α > 0`, in contrast
with `norm_exp_towerGen_le` for the tower frequencies. -/
theorem three_pow_phase_lock_not_uniformly_bounded {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    ¬ ∃ K : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ t : ℝ, 0 ≤ t →
      ‖NormedSpace.exp ((t : ℂ) • geomGen n α)‖ ≤ K := by
  rintro ⟨K, hK⟩
  have hgrow : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ α) atTop atTop :=
    (tendsto_rpow_atTop h0).comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  obtain ⟨n, hn⟩ := (hgrow.eventually_gt_atTop (4 * K)).exists
  have h1' := three_pow_phase_lock_block_lower (n + 1) (by omega) h0.le h1
  have h2 := hK (n + 1) (by omega) (π / 2 * (3 : ℝ) ^ (2 * (2 * (n + 1) + 1))) (by positivity)
  linarith

/-- Double-exponential scale of the tower: `2^{2^k} ≤ y_k` and `y_k + 1 ≤ 2^{2^{k+1}}`, so that
`log₂ log₂ y_k ∈ [k, k+1]`. -/
theorem tower_one_doubleLog_bounds (k : ℕ) :
    2 ^ 2 ^ k ≤ tower 1 k ∧ tower 1 k + 1 ≤ 2 ^ 2 ^ (k + 1) := by
  refine ⟨by simpa using tower_lower 1 k, ?_⟩
  induction k with
  | zero => simp [tower]
  | succ k ih =>
    rw [OperatorTheoryNotes.CogeneratorAndDiagonalPade.tower_succ, pow_succ 2 (k + 1), pow_mul]
    have h2 := OperatorTheoryNotes.CogeneratorAndDiagonalPade.tower_pos 1 le_rfl k
    calc tower 1 k ^ 2 + 1 + 1 ≤ (tower 1 k + 1) ^ 2 := by nlinarith
      _ ≤ (2 ^ 2 ^ (k + 1)) ^ 2 := Nat.pow_le_pow_left ih 2

end GeometricBarrier

end OperatorTheoryNotes.DiagonalPadeInstabilityAndHorocycleBarrier
