import Mathlib
import OperatorTheoryNotes.ToeplitzBasisConstruction

/-!
# Cogenerators, direct sums and diagonal Padé schemes

Companion results to the work of Lorist, Meyries and Veraar (arXiv:2608.06272v3) on Cayley
transforms (cogenerators) and inverse generators on Hilbert space, and to Question 3 of
Chalmoukis, Tsikalas and Yakubovich (J. Anal. Math. (2026), doi:10.1007/s11854-026-0466-8;
arXiv:2512.10025; question numbers as in arXiv v2).

Machine-checked:

* direct sums (`diagLp`, `norm_diagLp_le`, `norm_block_le_norm_diagLp`, `diagLp_pow`,
  `diagLp_mul`, `diagLp_one`, `diagLp_resolvent`, `diagLp_not_powerBounded`): the
  block-diagonal operator on the Hilbert direct sum `lp E 2` and the transfer of resolvent
  bounds and of unbounded powers from blocks to the sum; `cayley_resolvent_identity`,
  `cayley_kreiss_bound` (the Kreiss identity and estimate of the cited paper);
* even tower starts (`tower_parity`, `tower_even_odd`, `tower_lower`, `tower_ratio`,
  `tower_recip_sum_le`, `lam_re_tower`, `exp_pi_mu`, `norm_exp_sub_exp_le`,
  `norm_polar_sub_le`): scalar ingredients of a variation bound;
* phase locking for `y_k = 3^k` (`three_pow_modEq_four`, `exp_phase_lock`,
  `phase_lock_estimate`, `alternating_block_identity`);
* diagonal Padé approximants, with coefficients given by the explicit factorial formula
  `c_k = (2p−k)! p! / ((2p)! k! (p−k)!)` (`padeCoeff`), and (`padeCoeff_ratio`,
  `hasDerivAt_padeR`, `padeR_zero`, `padeNum_ratio_eq`, `norm_pade_imag`): `c_{p−1} = p(p+1)c_p` and the exact residue
  `2p(p+1)` at infinity of `(−1)^p r_{[p,p]}`, together with `|r_{[p,p]}(iη)| = 1`;
* radial damping (`kreiss_radial_damping`, `kreiss_excess_vanishes`, `one_sub_inv_pow_ge`,
  `shifted_power_sign`, `circle_resolvent_scalar`).

* the finite-dimensional input, Proposition 2.1 of arXiv:2608.06272, is formalized in
  `OperatorTheoryNotes.ToeplitzBasisConstruction`; its blocks are assembled here into direct
  sums (`toeplitzPsp_diagLp_norm_le`, `toeplitzMult_diagLp_norm_le`,
  `toeplitzAlt_le_norm_diagLp`, `toeplitzAlt_not_uniformly_bounded`): uniformly bounded
  partial-sum projections and bounded-variation multipliers give bounded direct sums, whereas
  the alternating sign multipliers admit no uniform bound when `α > 0` and `n_i → ∞`.

Paper-level only (building on Proposition 2.1, formalized as described above):
the full infinite-dimensional Theorems 1.2, 1.4 and Corollary 1.5 (Theorem 1.1 and the
Hille–Yosida step are not formalized); the bound `C < 5π` for the semigroup variation
constant (only its scalar pieces are checked); the single-generator (direct-sum) instability of
every diagonal Padé scheme (the block-family version is
`DiagonalPadeInstabilityAndHorocycleBarrier.diagonal_pade_unbounded_all_orders_hilbert`);
and the construction of a power-unbounded operator with `σ(T) ∩ 𝕋 = {1}` and vanishing Kreiss
excess, whose excess decays only extremely slowly. Problem 1.3 of arXiv:2608.06272
is not settled here (claimed solved in jinshanmu/OpenProblemsInNLA MF-17, unrefereed; not
checked by us).
-/

namespace OperatorTheoryNotes.CogeneratorAndDiagonalPade

section DirectSum

open scoped ENNReal

variable {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℂ (E i)]

/-- Underlying linear map of the block-diagonal operator on the Hilbert direct sum `lp E 2`. -/
noncomputable def diagLpLinear (T : ∀ i, E i →L[ℂ] E i) (M : ℝ) (hT : ∀ i, ‖T i‖ ≤ M) :
    lp E 2 →ₗ[ℂ] lp E 2 where
  toFun x := ⟨fun i => T i (x i), by
    refine Memℓp.mono (((lp.memℓp x).norm).const_mul M) fun i => ?_
    exact ((T i).le_opNorm (x i)).trans (mul_le_mul_of_nonneg_right (hT i) (norm_nonneg _))⟩
  map_add' x y := by
    ext i
    simp only [lp.coeFn_add, Pi.add_apply, map_add]
  map_smul' c x := by
    ext i
    simp only [lp.coeFn_smul, Pi.smul_apply, map_smul, RingHom.id_apply]

theorem diagLpLinear_apply (T : ∀ i, E i →L[ℂ] E i) (M : ℝ) (hT : ∀ i, ‖T i‖ ≤ M)
    (x : lp E 2) (i : ι) : diagLpLinear T M hT x i = T i (x i) := rfl

theorem norm_diagLpLinear_le (T : ∀ i, E i →L[ℂ] E i) (M : ℝ) (hM : 0 ≤ M)
    (hT : ∀ i, ‖T i‖ ≤ M) (x : lp E 2) : ‖diagLpLinear T M hT x‖ ≤ M * ‖x‖ := by
  have h2 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  calc ‖diagLpLinear T M hT x‖ ≤ ‖(M : ℂ) • x‖ := by
        refine lp.norm_mono h2 fun i => ?_
        rw [diagLpLinear_apply]
        have : ‖((M : ℂ) • x) i‖ = M * ‖x i‖ := by
          rw [show ((M : ℂ) • x) i = (M : ℂ) • x i from rfl, norm_smul]
          simp [abs_of_nonneg hM]
        rw [this]
        exact ((T i).le_opNorm (x i)).trans (mul_le_mul_of_nonneg_right (hT i) (norm_nonneg _))
    _ ≤ ‖(M : ℂ)‖ * ‖x‖ := lp.norm_const_smul_le h2 _ _
    _ = M * ‖x‖ := by simp [abs_of_nonneg hM]

/-- The block-diagonal operator `⨁ T i` on the Hilbert direct sum `lp E 2`. -/
noncomputable def diagLp (T : ∀ i, E i →L[ℂ] E i) (M : ℝ) (hM : 0 ≤ M)
    (hT : ∀ i, ‖T i‖ ≤ M) : lp E 2 →L[ℂ] lp E 2 :=
  (diagLpLinear T M hT).mkContinuous M (norm_diagLpLinear_le T M hM hT)

theorem diagLp_apply (T : ∀ i, E i →L[ℂ] E i) (M : ℝ) (hM : 0 ≤ M) (hT : ∀ i, ‖T i‖ ≤ M)
    (x : lp E 2) (i : ι) : diagLp T M hM hT x i = T i (x i) := rfl

/-- Norm preservation: `‖⨁ T i‖ ≤ M`. -/
theorem norm_diagLp_le (T : ∀ i, E i →L[ℂ] E i) (M : ℝ) (hM : 0 ≤ M)
    (hT : ∀ i, ‖T i‖ ≤ M) : ‖diagLp T M hM hT‖ ≤ M :=
  LinearMap.mkContinuous_norm_le _ hM _

theorem diagLp_single [DecidableEq ι] (T : ∀ i, E i →L[ℂ] E i) (M : ℝ) (hM : 0 ≤ M)
    (hT : ∀ i, ‖T i‖ ≤ M) (i : ι) (v : E i) :
    diagLp T M hM hT (lp.single 2 i v) = lp.single 2 i (T i v) := by
  ext j
  rw [diagLp_apply, lp.single_apply, lp.single_apply]
  by_cases h : j = i
  · subst h; simp
  · simp [Pi.single_eq_of_ne h]

/-- Every block is dominated by the direct sum: `‖T i‖ ≤ ‖⨁ T j‖`. -/
theorem norm_block_le_norm_diagLp (T : ∀ i, E i →L[ℂ] E i) (M : ℝ) (hM : 0 ≤ M)
    (hT : ∀ i, ‖T i‖ ≤ M) (i : ι) : ‖T i‖ ≤ ‖diagLp T M hM hT‖ := by
  classical
  refine (T i).opNorm_le_bound (norm_nonneg _) fun v => ?_
  have hp : (0 : ℝ≥0∞) < 2 := by norm_num
  calc ‖T i v‖ = ‖lp.single 2 i (T i v)‖ := (lp.norm_single hp i _).symm
    _ = ‖diagLp T M hM hT (lp.single 2 i v)‖ := by rw [diagLp_single]
    _ ≤ ‖diagLp T M hM hT‖ * ‖lp.single 2 i v‖ := (diagLp T M hM hT).le_opNorm _
    _ = ‖diagLp T M hM hT‖ * ‖v‖ := by rw [lp.norm_single hp]

theorem pow_norm_le (T : ∀ i, E i →L[ℂ] E i) (M : ℝ) (hM : 0 ≤ M)
    (hT : ∀ i, ‖T i‖ ≤ M) (m : ℕ) (i : ι) : ‖T i ^ m‖ ≤ M ^ m := by
  induction m with
  | zero =>
    simp only [pow_zero]
    exact ContinuousLinearMap.norm_id_le
  | succ m ih =>
    rw [pow_succ, pow_succ]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul ih (hT i) (norm_nonneg _) (pow_nonneg hM _))

/-- Powers of the direct sum are the direct sums of the powers. -/
theorem diagLp_pow (T : ∀ i, E i →L[ℂ] E i) (M : ℝ) (hM : 0 ≤ M)
    (hT : ∀ i, ‖T i‖ ≤ M) (m : ℕ) :
    diagLp T M hM hT ^ m = diagLp (fun i => T i ^ m) (M ^ m) (pow_nonneg hM m)
      (pow_norm_le T M hM hT m) := by
  induction m with
  | zero =>
    ext x i
    simp [diagLp_apply]
  | succ m ih =>
    ext x i
    rw [pow_succ, mul_apply_eq_comp, ih, diagLp_apply,
      diagLp_apply, diagLp_apply, pow_succ, mul_apply_eq_comp]

/-- `‖T i ^ m‖ ≤ ‖(⨁ T)^m‖` for every block. -/
theorem norm_block_pow_le (T : ∀ i, E i →L[ℂ] E i) (M : ℝ) (hM : 0 ≤ M)
    (hT : ∀ i, ‖T i‖ ≤ M) (m : ℕ) (i : ι) : ‖T i ^ m‖ ≤ ‖diagLp T M hM hT ^ m‖ := by
  rw [diagLp_pow T M hM hT m]
  exact norm_block_le_norm_diagLp (fun j => T j ^ m) (M ^ m) (pow_nonneg hM m)
    (pow_norm_le T M hM hT m) i

/-- Infinite-dimensional amplification: if some power of the blocks grows without bound, the
direct sum is not power bounded (abstract core of LMV Theorem 1.4(ii) / Corollary 1.5). -/
theorem diagLp_not_powerBounded (T : ∀ i, E i →L[ℂ] E i) (M : ℝ) (hM : 0 ≤ M)
    (hT : ∀ i, ‖T i‖ ≤ M) (m : ι → ℕ) (g : ι → ℝ) (hg : ∀ i, g i ≤ ‖T i ^ m i‖)
    (hunb : ∀ K : ℝ, ∃ i, K < g i) : ¬ ∃ K : ℝ, ∀ k : ℕ, ‖diagLp T M hM hT ^ k‖ ≤ K := by
  rintro ⟨K, hK⟩
  obtain ⟨i, hi⟩ := hunb K
  exact absurd ((hg i).trans ((norm_block_pow_le T M hM hT (m i) i).trans (hK (m i)))) (not_le.2 hi)

theorem diagLp_mul (A B : ∀ i, E i →L[ℂ] E i) (M N : ℝ) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hA : ∀ i, ‖A i‖ ≤ M) (hB : ∀ i, ‖B i‖ ≤ N) (hAB : ∀ i, ‖A i * B i‖ ≤ M * N) :
    diagLp A M hM hA * diagLp B N hN hB = diagLp (fun i => A i * B i) (M * N)
      (mul_nonneg hM hN) hAB := by
  ext x i
  rw [mul_apply_eq_comp, diagLp_apply, diagLp_apply, diagLp_apply,
    mul_apply_eq_comp]

theorem diagLp_one (hT : ∀ i, ‖(1 : E i →L[ℂ] E i)‖ ≤ 1) :
    diagLp (fun i => (1 : E i →L[ℂ] E i)) 1 zero_le_one hT = 1 := by
  ext x i
  rw [diagLp_apply, one_apply_eq_self, one_apply_eq_self]

/-- Resolvent transfer: blockwise two-sided inverses of `z - T i` bounded by `K` assemble into a
two-sided inverse of `z - ⨁ T i` of norm at most `K`.  With `K = C/(|z|-1)` this transfers the
(ordinary) Kreiss resolvent condition from the blocks to the infinite direct sum. -/
theorem diagLp_resolvent (T : ∀ i, E i →L[ℂ] E i) (M : ℝ) (hM : 0 ≤ M)
    (hT : ∀ i, ‖T i‖ ≤ M) (z : ℂ) (R : ∀ i, E i →L[ℂ] E i) (K : ℝ) (hK : 0 ≤ K)
    (hR : ∀ i, ‖R i‖ ≤ K) (hleft : ∀ i, R i * (z • 1 - T i) = 1)
    (hright : ∀ i, (z • 1 - T i) * R i = 1) :
    diagLp R K hK hR * (z • 1 - diagLp T M hM hT) = 1 ∧
      (z • 1 - diagLp T M hM hT) * diagLp R K hK hR = 1 ∧ ‖diagLp R K hK hR‖ ≤ K := by
  refine ⟨?_, ?_, norm_diagLp_le _ _ _ _⟩
  · ext x i
    have := congrArg (fun S : E i →L[ℂ] E i => S (x i)) (hleft i)
    simp only [mul_apply_eq_comp, sub_apply,
      smul_apply, one_apply_eq_self] at this
    simp only [mul_apply_eq_comp, sub_apply,
      smul_apply, one_apply_eq_self, diagLp_apply, lp.coeFn_sub,
      lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply]
    exact this
  · ext x i
    have := congrArg (fun S : E i →L[ℂ] E i => S (x i)) (hright i)
    simp only [mul_apply_eq_comp, sub_apply,
      smul_apply, one_apply_eq_self] at this
    simp only [mul_apply_eq_comp, sub_apply,
      smul_apply, one_apply_eq_self, diagLp_apply, lp.coeFn_sub,
      lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply]
    exact this

end DirectSum

section Tower

open Complex Real

/-- The even-start tower `y₁ = 2B`, `y_{k+1} = y_k² + 1` (indexed from `0`, so
`tower B 0 = y₁`). LMV's tower is `B = 1`. -/
def tower (B : ℕ) : ℕ → ℕ
  | 0 => 2 * B
  | k + 1 => tower B k ^ 2 + 1

theorem tower_succ (B k : ℕ) : tower B (k + 1) = tower B k ^ 2 + 1 := rfl

/-- Strict parity alternation for every even start: `y_{2m+1}` even, `y_{2m+2}` odd. -/
theorem tower_parity (B k : ℕ) : tower B k % 2 = k % 2 := by
  induction k with
  | zero => simp [tower]
  | succ k ih =>
    rw [tower_succ, Nat.add_mod, Nat.pow_mod, ih]
    rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp [h, Nat.add_mod]

theorem tower_even_odd (B m : ℕ) : Even (tower B (2 * m)) ∧ Odd (tower B (2 * m + 1)) := by
  constructor
  · rw [Nat.even_iff, tower_parity]; omega
  · rw [Nat.odd_iff, tower_parity]; omega

theorem tower_pos (B : ℕ) (hB : 1 ≤ B) (k : ℕ) : 2 ≤ tower B k := by
  induction k with
  | zero => simp [tower]; omega
  | succ k ih => rw [tower_succ]; nlinarith

/-- Doubly exponential growth: `(2B)^(2^k) ≤ y_{k+1}`. -/
theorem tower_lower (B k : ℕ) : (2 * B) ^ (2 ^ k) ≤ tower B k := by
  induction k with
  | zero => simp [tower]
  | succ k ih =>
    rw [tower_succ, pow_succ, pow_mul]
    have := Nat.pow_le_pow_left ih 2
    omega

/-- Geometric separation: `2B · y_k ≤ y_{k+1}`. -/
theorem tower_ratio (B k : ℕ) : 2 * B * tower B k ≤ tower B (k + 1) := by
  rw [tower_succ]
  have h : 2 * B ≤ tower B k := by
    have := tower_lower B k
    have h1 : 2 * B ≤ (2 * B) ^ (2 ^ k) := by
      rcases Nat.eq_zero_or_pos B with hB | hB
      · simp [hB]
      · exact Nat.le_self_pow (pow_pos (by norm_num : 0 < 2) k).ne' _
    omega
  nlinarith

/-- Tail of the reciprocal sum: `∑_{k<N} 1/y_{j+k} ≤ (1/y_j)·(2B/(2B-1))`, so the frozen tail of
the variation is at most `t / y_{a+2}` up to the factor `2B/(2B-1)`. -/
theorem tower_recip_sum_le (B : ℕ) (hB : 1 ≤ B) (j N : ℕ) :
    ∑ k ∈ Finset.range N, (1 : ℝ) / tower B (j + k) ≤
      (1 / (tower B j : ℝ)) * ((2 * B : ℝ) / (2 * B - 1)) := by
  have hq : (0 : ℝ) < 1 / (2 * B) := by positivity
  have hq1 : 1 / (2 * (B : ℝ)) < 1 := by
    rw [div_lt_one (by positivity)]; have : (1 : ℝ) ≤ B := by exact_mod_cast hB
    linarith
  have hterm : ∀ k, (1 : ℝ) / tower B (j + k) ≤
      (1 / (tower B j : ℝ)) * (1 / (2 * (B : ℝ))) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hpos : (0 : ℝ) < tower B (j + k) := by
        exact_mod_cast (lt_of_lt_of_le (by norm_num) (tower_pos B hB (j + k)))
      have hr : (2 * B : ℝ) * tower B (j + k) ≤ tower B (j + k + 1) := by
        exact_mod_cast tower_ratio B (j + k)
      have hB' : (0 : ℝ) < 2 * B := by positivity
      have : (1 : ℝ) / tower B (j + (k + 1)) ≤ (1 / tower B (j + k)) * (1 / (2 * B)) := by
        rw [← add_assoc, div_mul_div_comm, one_mul]
        apply one_div_le_one_div_of_le (by positivity)
        linarith [mul_comm (2 * (B : ℝ)) (tower B (j + k) : ℝ)]
      calc (1 : ℝ) / tower B (j + (k + 1)) ≤ (1 / tower B (j + k)) * (1 / (2 * B)) := this
        _ ≤ (1 / tower B j) * (1 / (2 * B)) ^ k * (1 / (2 * B)) :=
          mul_le_mul_of_nonneg_right ih hq.le
        _ = (1 / tower B j) * (1 / (2 * B)) ^ (k + 1) := by rw [pow_succ]; ring
  calc ∑ k ∈ Finset.range N, (1 : ℝ) / tower B (j + k)
      ≤ ∑ k ∈ Finset.range N, (1 / (tower B j : ℝ)) * (1 / (2 * (B : ℝ))) ^ k :=
        Finset.sum_le_sum fun k _ => hterm k
    _ = (1 / (tower B j : ℝ)) * ∑ k ∈ Finset.range N, (1 / (2 * (B : ℝ))) ^ k := by
        rw [Finset.mul_sum]
    _ ≤ (1 / (tower B j : ℝ)) * (1 - 1 / (2 * (B : ℝ)))⁻¹ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [← tsum_geometric_of_lt_one hq.le hq1]
        exact (summable_geometric_of_lt_one hq.le hq1).sum_le_tsum (Finset.range N)
          (fun i _ => by positivity)
    _ = (1 / (tower B j : ℝ)) * ((2 * B : ℝ) / (2 * B - 1)) := by
        congr 1
        have : (2 * (B : ℝ)) - 1 ≠ 0 := by
          have : (1 : ℝ) ≤ B := by exact_mod_cast hB
          linarith
        field_simp

/-- Horocycle eigenvalue `λ = 1/(-1 + i y)`. -/
noncomputable def lam (y : ℝ) : ℂ := 1 / (-1 + y * I)

theorem lam_re (y : ℝ) : (lam y).re = -1 / (1 + y ^ 2) := by
  simp only [lam, one_div, inv_re, add_re, neg_re, one_re, mul_re, ofReal_re, I_re, mul_zero,
    ofReal_im, I_im, mul_one, sub_zero, normSq_apply, add_im, neg_im, one_im, mul_im,
    add_zero, neg_zero, zero_add]
  ring

/-- `Re λ_k = -1/y_{k+1}` exactly, for the tower recursion. -/
theorem lam_re_tower (B k : ℕ) : (lam (tower B k)).re = -1 / (tower B (k + 1) : ℝ) := by
  rw [lam_re, tower_succ]; push_cast; ring

/-- Parity locking at `t = π`: `e^{π μ_k} = e^{-π} (-1)^{y_k}` for integer `y_k`. -/
theorem exp_pi_mu (y : ℕ) : Complex.exp (π * (-1 + y * I)) = Real.exp (-π) * (-1) ^ y := by
  rw [mul_add, Complex.exp_add]
  have h1 : Complex.exp (π * (-1)) = Real.exp (-π) := by push_cast; ring_nf
  have h2 : Complex.exp (π * (y * I)) = (-1) ^ y := by
    rw [show (π : ℂ) * (y * I) = y * (π * I) by ring, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
  rw [h1, h2]

/-- Mean value estimate on the closed left half-plane: `|e^a - e^b| ≤ |a - b|`. -/
theorem norm_exp_sub_exp_le {a b : ℂ} (ha : a.re ≤ 0) (hb : b.re ≤ 0) :
    ‖Complex.exp a - Complex.exp b‖ ≤ ‖a - b‖ := by
  have hs : Convex ℝ {z : ℂ | z.re ≤ 0} := convex_halfSpace_re_le 0
  have := hs.norm_image_sub_le_of_norm_deriv_le (f := Complex.exp) (C := 1)
    (fun z _ => Complex.differentiableAt_exp)
    (fun z hz => by
      rw [Complex.deriv_exp, Complex.norm_exp]
      exact Real.exp_le_one_iff.2 hz) hb ha
  simpa using this

/-- Elementary polar splitting used for the transition pair. -/
theorem norm_polar_sub_le (r s : ℝ) (hs0 : 0 ≤ s) (hs : s ≤ 1) (α β : ℝ) :
    ‖(r : ℂ) * Complex.exp (α * I) - s * Complex.exp (β * I)‖ ≤
      |r - s| + ‖Complex.exp (α * I) - Complex.exp (β * I)‖ := by
  have : (r : ℂ) * Complex.exp (α * I) - s * Complex.exp (β * I) =
      ((r - s : ℝ) : ℂ) * Complex.exp (α * I) + s * (Complex.exp (α * I) - Complex.exp (β * I)) := by
    push_cast; ring
  rw [this]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs0]
    exact mul_le_of_le_one_left (norm_nonneg _) hs

end Tower

section PhaseLock

open Complex Real

/-- `3^j ≡ (-1)^j (mod 4)`. -/
theorem three_pow_modEq_four (j : ℕ) : (3 : ℤ) ^ j ≡ (-1) ^ j [ZMOD 4] :=
  Int.ModEq.pow j (by decide)

/-- Phase locking of the exponential tower: `exp(-i (π/2) 3^j) = -i (-1)^j`. -/
theorem exp_phase_lock (j : ℕ) :
    Complex.exp (-((π / 2 : ℝ) * (3 : ℂ) ^ j) * I) = -I * (-1) ^ j := by
  induction j with
  | zero =>
    simp only [pow_zero, mul_one]
    rw [show -(((π / 2 : ℝ) : ℂ)) * I = -(π / 2 * I) by push_cast; ring, Complex.exp_neg,
      show (π : ℂ) / 2 * I = ((π / 2 : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I]
    simp
  | succ j ih =>
    have h3 : -(((π / 2 : ℝ) : ℂ) * (3 : ℂ) ^ (j + 1)) * I =
        (3 : ℕ) * (-(((π / 2 : ℝ) : ℂ) * (3 : ℂ) ^ j) * I) := by push_cast; ring
    rw [h3, Complex.exp_nat_mul, ih]
    have hI3 : I ^ 3 = -I := by rw [pow_succ, I_sq]; ring
    have hs : (-1 : ℂ) ^ (j * 3) = (-1) ^ j := by
      rw [mul_comm, pow_mul]; norm_num
    ring_nf
    rw [hI3, hs]
    ring

/-- Exponential-tower eigenvalue `λ_k = 1/(-1 + i 3^k)`. -/
noncomputable def lam3 (k : ℕ) : ℂ := 1 / (-1 + ((3 : ℝ) ^ k : ℝ) * I)

theorem lam3_re (k : ℕ) : (lam3 k).re = -1 / (1 + (9 : ℝ) ^ k) := by
  simp only [lam3, one_div, inv_re, add_re, neg_re, one_re, mul_re, ofReal_re, I_re, mul_zero,
    ofReal_im, I_im, mul_one, sub_zero, normSq_apply, add_im, neg_im, one_im, mul_im,
    add_zero, neg_zero, zero_add]
  rw [show (9 : ℝ) ^ k = ((3 : ℝ) ^ k) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
  ring

theorem lam3_re_nonpos (k : ℕ) : (lam3 k).re ≤ 0 := by
  rw [lam3_re]; apply div_nonpos_of_nonpos_of_nonneg (by norm_num); positivity

/-- Weak damping of the upper modes at `t* = (π/2) 3^{2n}`:
`t* |Re λ_k| ≤ (π/2) 3^{2n} / 9^k`. -/
theorem phase_lock_damping (n k : ℕ) :
    |(π / 2 * (3 : ℝ) ^ (2 * n)) * (lam3 k).re| ≤ π / 2 * (3 : ℝ) ^ (2 * n) / 9 ^ k := by
  rw [lam3_re, abs_mul, abs_of_nonneg (by positivity), abs_div, abs_neg, abs_one,
    abs_of_pos (by positivity)]
  rw [mul_one_div]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  linarith

/-- Defect of the phase-locked approximation: for `a ≥ 1`, `T ≥ 0`,
`‖T/(-1 + i a) + (T/a) i‖ ≤ 2T/a²`. -/
theorem phase_defect_le (T a : ℝ) (hT : 0 ≤ T) (ha : 1 ≤ a) :
    ‖(T : ℂ) * (1 / (-1 + (a : ℂ) * I)) + ((T / a : ℝ) : ℂ) * I‖ ≤ 2 * T / a ^ 2 := by
  have ha0 : 0 < a := by linarith
  set z : ℂ := (T : ℂ) * (1 / (-1 + (a : ℂ) * I)) + ((T / a : ℝ) : ℂ) * I with hz
  have hre : z.re = -T / (1 + a ^ 2) := by
    simp only [hz, one_div, add_re, mul_re, ofReal_re, ofReal_im, inv_re, inv_im, add_im, neg_re,
      neg_im, one_re, one_im, I_re, I_im, mul_im, normSq_apply]
    field_simp
    ring
  have him : z.im = T / (a * (1 + a ^ 2)) := by
    simp only [hz, one_div, add_im, mul_im, ofReal_re, ofReal_im, inv_re, inv_im, add_re, neg_re,
      neg_im, one_re, one_im, I_re, I_im, mul_re, normSq_apply]
    field_simp
    ring
  have h1 : |z.re| ≤ T / a ^ 2 := by
    rw [hre, abs_div, abs_neg, abs_of_nonneg hT, abs_of_pos (by positivity)]
    exact div_le_div_of_nonneg_left hT (by positivity) (by linarith)
  have h2 : |z.im| ≤ T / a ^ 2 := by
    rw [him, abs_of_nonneg (by positivity)]
    apply div_le_div_of_nonneg_left hT (by positivity)
    nlinarith
  calc ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
    _ ≤ T / a ^ 2 + T / a ^ 2 := add_le_add h1 h2
    _ = 2 * T / a ^ 2 := by ring

/-- **Phase-locking estimate.** For the exponential tower `y_k = 3^k` and `t* = (π/2) 3^{2n}`,
every mode `k ≤ 2n` satisfies `‖e^{t* λ_k} - (-i)(-1)^k‖ ≤ 2 t* / 9^k`; for the upper half
`k ≥ n+1` the right side is `≤ π 9^{-(k-n)}`, so the direct semigroup is phase-locked onto the
alternating sign pattern on the upper modes. -/
theorem phase_lock_estimate (n k : ℕ) (hk : k ≤ 2 * n) :
    ‖Complex.exp (((π / 2 * (3 : ℝ) ^ (2 * n) : ℝ) : ℂ) * lam3 k) - (-I) * (-1) ^ k‖ ≤
      2 * (π / 2 * (3 : ℝ) ^ (2 * n)) / 9 ^ k := by
  set T : ℝ := π / 2 * (3 : ℝ) ^ (2 * n) with hT
  have hT0 : 0 ≤ T := by positivity
  have hpow : ((3 : ℝ) ^ k) ^ 2 = 9 ^ k := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hw : ((T / (3 : ℝ) ^ k : ℝ) : ℂ) = ((π / 2 : ℝ) : ℂ) * (3 : ℂ) ^ (2 * n - k) := by
    have : (3 : ℝ) ^ (2 * n) = (3 : ℝ) ^ (2 * n - k) * 3 ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hk]
    rw [hT, this]
    push_cast
    field_simp
  have hsign : (-1 : ℂ) ^ (2 * n - k) = (-1) ^ k := by
    rw [neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (n := k)]
    congr 1
    omega
  have hexp : Complex.exp (-(((π / 2 : ℝ) : ℂ) * (3 : ℂ) ^ (2 * n - k)) * I) = -I * (-1) ^ k := by
    rw [exp_phase_lock, hsign]
  have hre1 : ((T : ℂ) * lam3 k).re ≤ 0 := by
    rw [Complex.re_ofReal_mul]
    exact mul_nonpos_of_nonneg_of_nonpos hT0 (lam3_re_nonpos k)
  have hre2 : (-(((π / 2 : ℝ) : ℂ) * (3 : ℂ) ^ (2 * n - k)) * I).re ≤ 0 := by
    have h3 : ((3 : ℂ) ^ (2 * n - k)).im = 0 := by
      rw [show (3 : ℂ) = ((3 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_pow,
        Complex.ofReal_im]
    simp [Complex.mul_re, h3]
  calc ‖Complex.exp ((T : ℂ) * lam3 k) - (-I) * (-1) ^ k‖
      = ‖Complex.exp ((T : ℂ) * lam3 k) -
          Complex.exp (-(((π / 2 : ℝ) : ℂ) * (3 : ℂ) ^ (2 * n - k)) * I)‖ := by
        rw [hexp]
    _ ≤ ‖(T : ℂ) * lam3 k - (-(((π / 2 : ℝ) : ℂ) * (3 : ℂ) ^ (2 * n - k)) * I)‖ :=
        norm_exp_sub_exp_le hre1 hre2
    _ = ‖(T : ℂ) * (1 / (-1 + (((3 : ℝ) ^ k : ℝ) : ℂ) * I)) +
          ((T / (3 : ℝ) ^ k : ℝ) : ℂ) * I‖ := by
        rw [hw, lam3]; congr 1; ring
    _ ≤ 2 * T / ((3 : ℝ) ^ k) ^ 2 :=
        phase_defect_le T _ hT0 (one_le_pow₀ (by norm_num))
    _ = 2 * T / 9 ^ k := by rw [hpow]

/-- Block identity behind the lower bound: in any `ℂ`-algebra, with
`S = (1/√2)[[P,P],[Q,-Q]]` and `S⁻¹ = (1/√2)[[Q,P],[Q,-P]]`, the multiplier that equals
`+c` on the odd and `-c` on the even members of the pairs selected by `Π` is
`c·[[0, PΠP],[QΠQ, 0]]`; hence its norm is `|c|·max(‖PΠP‖,‖QΠQ‖)`.  With
`P = T_n(α/2)`, `Q = T_n(-α/2)` and `Π` a tail projection, `PΠP` compresses to
`T_{n/2}(α)`. -/
theorem alternating_block_identity {R : Type*} [Ring R] [Algebra ℂ R] (P Q E : R) :
    ((1 / 2 : ℂ) • !![P, P; Q, -Q]) * !![E, 0; 0, -E] * !![Q, P; Q, -P] =
      !![0, P * E * P; Q * E * Q, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, ← two_smul ℂ, smul_smul, mul_assoc]

end PhaseLock

section Pade

open Complex Real ComplexConjugate

/-- Coefficients of the diagonal Padé numerator
`P_{p,p}(z) = ∑_{k=0}^p (2p-k)! p! / ((2p)! k! (p-k)!) z^k`. -/
def padeCoeff (p k : ℕ) : ℚ :=
  ((2 * p - k).factorial * p.factorial : ℚ) / ((2 * p).factorial * k.factorial * (p - k).factorial)

theorem padeCoeff_pos (p k : ℕ) : 0 < padeCoeff p k := by
  unfold padeCoeff; positivity

/-- The correct coefficient ratio: `c_{p-1} = p(p+1) · c_p` (not `p²`). -/
theorem padeCoeff_ratio (p : ℕ) (hp : 1 ≤ p) :
    padeCoeff p (p - 1) = ((p : ℚ) * (p + 1)) * padeCoeff p p := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  unfold padeCoeff
  have e1 : 2 * (q + 1) - (q + 1 - 1) = q + 2 := by omega
  have e2 : q + 1 - (q + 1 - 1) = 1 := by omega
  have e3 : 2 * (q + 1) - (q + 1) = q + 1 := by omega
  have e4 : q + 1 - 1 = q := by omega
  rw [e1, e2, e3, Nat.sub_self, e4]
  simp only [Nat.factorial_succ, Nat.factorial_zero]
  push_cast
  have h1 : (0 : ℚ) < (2 * (q + 1)).factorial := by exact_mod_cast Nat.factorial_pos _
  have h2 : (0 : ℚ) < q.factorial := by exact_mod_cast Nat.factorial_pos _
  field_simp

/-- Numerator `P_{p,p}(z)` over `ℂ`. -/
noncomputable def padeNum (p : ℕ) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (p + 1), ((padeCoeff p k : ℚ) : ℂ) * z ^ k

/-- Reversed numerator `q_p(w) = w^p P_{p,p}(1/w) = ∑ c_k w^{p-k}`. -/
noncomputable def padeRev (p : ℕ) (w : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (p + 1), ((padeCoeff p k : ℚ) : ℂ) * w ^ (p - k)

theorem padeNum_eq_rev (p : ℕ) {z : ℂ} (hz : z ≠ 0) : padeNum p z = z ^ p * padeRev p (1 / z) := by
  unfold padeNum padeRev
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ p := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  have : z ^ p = z ^ k * z ^ (p - k) := by rw [← pow_add, Nat.add_sub_cancel' hk']
  rw [this, one_div, inv_pow]
  field_simp

theorem padeRev_zero (p : ℕ) : padeRev p 0 = ((padeCoeff p p : ℚ) : ℂ) := by
  unfold padeRev
  rw [Finset.sum_eq_single p]
  · simp
  · intro k hk hkp
    have : 0 < p - k := by
      have := Finset.mem_range.1 hk; omega
    simp [zero_pow this.ne']
  · intro h; exact absurd (Finset.mem_range.2 (Nat.lt_succ_self p)) h

theorem hasDerivAt_padeRev (p : ℕ) (hp : 1 ≤ p) :
    HasDerivAt (padeRev p) ((padeCoeff p (p - 1) : ℚ) : ℂ) 0 := by
  have h := HasDerivAt.sum (u := Finset.range (p + 1))
    (A := fun k (w : ℂ) => ((padeCoeff p k : ℚ) : ℂ) * w ^ (p - k))
    (A' := fun k => ((padeCoeff p k : ℚ) : ℂ) * ((p - k : ℕ) * (0 : ℂ) ^ (p - k - 1)))
    (x := 0) (fun k _ => (hasDerivAt_pow (p - k) (0 : ℂ)).const_mul _)
  have hfun : (∑ i ∈ Finset.range (p + 1), fun w : ℂ => ((padeCoeff p i : ℚ) : ℂ) * w ^ (p - i)) =
      padeRev p := by
    funext w; rw [Finset.sum_apply]; rfl
  rw [hfun] at h
  convert h using 1
  rw [Finset.sum_eq_single (p - 1)]
  · have : p - (p - 1) = 1 := by omega
    simp [this]
  · intro k hk hkp
    have hk' := Finset.mem_range.1 hk
    rcases Nat.lt_or_ge k (p - 1) with h1 | h1
    · have : 0 < p - k - 1 := by omega
      simp [zero_pow this.ne']
    · have : k = p := by omega
      subst this; simp
  · intro h; exact absurd (Finset.mem_range.2 (by omega)) h

/-- `R_p(w) = q_p(w)/q_p(-w)`, so that `r_{[p,p]}(z) = (-1)^p R_p(1/z)`. -/
noncomputable def padeR (p : ℕ) (w : ℂ) : ℂ := padeRev p w / padeRev p (-w)

/-- **Residue at infinity of every diagonal Padé approximant.**  `R_p(0) = 1` and
`R_p'(0) = 2 p (p+1)`, i.e. `(-1)^p r_{[p,p]}(z) = 1 + 2p(p+1)/z + o(1/z)` as `z → ∞`.
(`p = 1`: `2·1·2 = 4`, matching `(1+z/2)/(1-z/2) = -(1 + 4/z + …)`.)
Convention: in this file `r_{[p,p]}(z) = P_{p,p}(z)/P_{p,p}(-z)` is the Padé approximant of
`e^{z}` (semigroups `e^{tA}`, as in Lorist–Meyries–Veraar).  For the approximant of `e^{-z}`
(semigroups `e^{-tA}`), which is `z ↦ r_{[p,p]}(-z)`, the expansion reads
`1 - 2p(p+1)/z + o(1/z)`. -/
theorem padeR_zero (p : ℕ) : padeR p 0 = 1 := by
  unfold padeR
  rw [neg_zero, div_self]
  rw [padeRev_zero]
  exact_mod_cast (padeCoeff_pos p p).ne'

theorem hasDerivAt_padeR (p : ℕ) (hp : 1 ≤ p) :
    HasDerivAt (padeR p) (2 * (p : ℂ) * (p + 1)) 0 := by
  have hc : ((padeCoeff p p : ℚ) : ℂ) ≠ 0 := by exact_mod_cast (padeCoeff_pos p p).ne'
  have hf := hasDerivAt_padeRev p hp
  have hf0 : HasDerivAt (padeRev p) ((padeCoeff p (p - 1) : ℚ) : ℂ) (-(0 : ℂ)) := by
    rw [neg_zero]; exact hf
  have hg : HasDerivAt (fun w => padeRev p (-w)) (-((padeCoeff p (p - 1) : ℚ) : ℂ)) 0 :=
    (hf0.comp (0 : ℂ) (hasDerivAt_neg (0 : ℂ))).congr_deriv (by ring)
  have hg0 : padeRev p (-0) ≠ 0 := by rw [neg_zero, padeRev_zero]; exact hc
  refine (hf.div hg hg0).congr_deriv ?_
  rw [neg_zero, padeRev_zero, padeCoeff_ratio p hp]
  push_cast
  field_simp
  ring

/-- `r_{[p,p]}(z) = (-1)^p R_p(1/z)` for `z ≠ 0`. -/
theorem padeNum_ratio_eq (p : ℕ) {z : ℂ} (hz : z ≠ 0) :
    padeNum p z / padeNum p (-z) = (-1) ^ p * padeR p (1 / z) := by
  rw [padeNum_eq_rev p hz, padeNum_eq_rev p (neg_ne_zero.2 hz), padeR,
    show 1 / -z = -(1 / z) by ring, neg_pow]
  by_cases h : padeRev p (-(1 / z)) = 0
  · rw [h]; simp
  · have hzp : z ^ p ≠ 0 := pow_ne_zero _ hz
    have hm : ((-1 : ℂ) ^ p) ≠ 0 := pow_ne_zero _ (by norm_num)
    have h2 : ((-1 : ℂ) ^ p) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    field_simp
    rw [h2, mul_one]

theorem padeNum_conj (p : ℕ) (z : ℂ) : (starRingEnd ℂ) (padeNum p z) = padeNum p (conj z) := by
  unfold padeNum
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, map_pow]
  congr 1

/-- A-stability boundary identity: `|r_{[p,p]}(iη)| = 1` on the imaginary axis. -/
theorem norm_pade_imag (p : ℕ) (η : ℝ) (h : padeNum p (-(η * I)) ≠ 0) :
    ‖padeNum p (η * I) / padeNum p (-(η * I))‖ = 1 := by
  have hc : padeNum p (-(η * I)) = (starRingEnd ℂ) (padeNum p (η * I)) := by
    rw [padeNum_conj]; congr 1; simp [Complex.conj_ofReal]
  rw [norm_div, hc, Complex.norm_conj, div_self]
  rw [hc] at h
  exact norm_ne_zero_iff.2 (fun h0 => h (by rw [h0, map_zero]))

end Pade

section CayleyKreiss

open Complex

/-- **LMV `eq:Kreissalg`, the Kreiss algebraic identity for Cayley transforms**, in any `ℂ`-algebra:
if `U' = (1 - (h/2)A)⁻¹` and `R_A = (w - A)⁻¹` with `w = (2/h)(z-1)/(z+1)`, then
`(z - C_h(A))⁻¹ = (z+1)⁻¹ + 4/(h(z+1)²) R_A`, where `C_h(A) = (1 + (h/2)A)U'`. -/
theorem cayley_resolvent_identity {𝔸 : Type*} [Ring 𝔸] [Algebra ℂ 𝔸] (A U' RA : 𝔸) (h z : ℂ)
    (hh : h ≠ 0) (hz : z + 1 ≠ 0)
    (hU1 : U' * (1 - (h / 2) • A) = 1) (hU2 : (1 - (h / 2) • A) * U' = 1)
    (hR1 : RA * ((2 / h * ((z - 1) / (z + 1))) • 1 - A) = 1)
    (hR2 : ((2 / h * ((z - 1) / (z + 1))) • 1 - A) * RA = 1) :
    ((z + 1)⁻¹ • (1 : 𝔸) + (4 / (h * (z + 1) ^ 2)) • RA) * (z • 1 - (1 + (h / 2) • A) * U') = 1 ∧
      (z • 1 - (1 + (h / 2) • A) * U') * ((z + 1)⁻¹ • (1 : 𝔸) + (4 / (h * (z + 1) ^ 2)) • RA) =
        1 := by
  set w : ℂ := 2 / h * ((z - 1) / (z + 1)) with hw
  set U : 𝔸 := 1 - (h / 2) • A with hU
  set c : ℂ := h / 2 * (z + 1) with hc
  set k : ℂ := 2 / (h * (z + 1)) with hk
  have hkc : k * c = 1 := by rw [hk, hc]; field_simp
  have hck : c * k = 1 := by rw [mul_comm]; exact hkc
  have hcw : c * w = z - 1 := by rw [hc, hw]; field_simp
  have s1 : k * (h / 2) = (z + 1)⁻¹ := by rw [hk]; field_simp
  have s2 : k - k * (h / 2) * w = 4 / (h * (z + 1) ^ 2) := by rw [hk, hw]; field_simp; ring
  have hU2' : U' - (h / 2) • (A * U') = 1 := by
    rw [hU, sub_mul, one_mul, smul_mul_assoc] at hU2; exact hU2
  have hR2' : w • RA - A * RA = 1 := by
    rw [sub_mul, smul_mul_assoc, one_mul] at hR2; exact hR2
  -- `z - C = c • ((w - A) U')`
  have hA : z • (1 : 𝔸) - (1 + (h / 2) • A) * U' = c • ((w • 1 - A) * U') := by
    rw [sub_mul, smul_mul_assoc, one_mul, smul_sub, smul_smul, hcw, add_mul, one_mul,
      smul_mul_assoc, hc]
    linear_combination (norm := module) (-z) • hU2'
  -- `X = k • (U R_A)`
  have hX : (z + 1)⁻¹ • (1 : 𝔸) + (4 / (h * (z + 1) ^ 2)) • RA = k • (U * RA) := by
    have hAR : A * RA = w • RA - 1 := by rw [← hR2']; abel
    rw [hU, sub_mul, one_mul, smul_mul_assoc, hAR, smul_sub, smul_sub, smul_smul, smul_sub,
      smul_smul, smul_smul, ← s2, s1.symm]
    module
  rw [hA, hX]
  constructor
  · rw [smul_mul_smul_comm, hkc, one_smul, mul_assoc, ← mul_assoc RA, hR1, one_mul, hU2]
  · rw [smul_mul_smul_comm, hck, one_smul, mul_assoc, ← mul_assoc U', hU1, one_mul, hR2]

/-- **LMV `eq:Kreissest`**: with the Hille–Yosida bound `‖R(w,A)‖ ≤ M / Re w`, the resolvent formula of
`cayley_resolvent_identity` gives `(|z|-1)‖(z - C_h(A))⁻¹‖ ≤ 1 + M` for all `|z| > 1`. -/
theorem cayley_kreiss_bound {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [NormOneClass 𝔸]
    (RA : 𝔸) (h M : ℝ) (hh : 0 < h) (hM : 0 ≤ M) (z : ℂ) (hz : 1 < ‖z‖)
    (hRA : ‖RA‖ ≤ M / (2 / (h : ℂ) * ((z - 1) / (z + 1))).re) :
    (‖z‖ - 1) * ‖(z + 1)⁻¹ • (1 : 𝔸) + (4 / ((h : ℂ) * (z + 1) ^ 2)) • RA‖ ≤ 1 + M := by
  have hz1 : ‖z‖ - 1 ≤ ‖z + 1‖ := by
    have := norm_sub_norm_le z (-1); rw [sub_neg_eq_add, norm_neg, norm_one] at this; linarith
  have hzp : 0 < ‖z + 1‖ := by linarith
  have hnsq : Complex.normSq (z + 1) = ‖z + 1‖ ^ 2 := by rw [Complex.sq_norm]
  have hre : (2 / (h : ℂ) * ((z - 1) / (z + 1))).re = 2 / h * ((‖z‖ ^ 2 - 1) / ‖z + 1‖ ^ 2) := by
    have h2 : (2 / (h : ℂ)) = ((2 / h : ℝ) : ℂ) := by push_cast; ring
    rw [h2, Complex.re_ofReal_mul, Complex.div_re, ← hnsq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.sub_im, Complex.add_im,
      Complex.one_im, sub_zero, add_zero, Complex.normSq_apply]
    ring
  have hzsq : 0 < ‖z‖ ^ 2 - 1 := by nlinarith
  rw [hre] at hRA
  have hRA' : ‖RA‖ ≤ M * h * ‖z + 1‖ ^ 2 / (2 * (‖z‖ ^ 2 - 1)) := by
    calc ‖RA‖ ≤ M / (2 / h * ((‖z‖ ^ 2 - 1) / ‖z + 1‖ ^ 2)) := hRA
      _ = M * h * ‖z + 1‖ ^ 2 / (2 * (‖z‖ ^ 2 - 1)) := by field_simp
  have hn1 : ‖(z + 1)⁻¹ • (1 : 𝔸)‖ = ‖z + 1‖⁻¹ := by rw [norm_smul, norm_one, mul_one, norm_inv]
  have hn2 : ‖(4 / ((h : ℂ) * (z + 1) ^ 2))‖ = 4 / (h * ‖z + 1‖ ^ 2) := by
    rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh]
    norm_num
  calc (‖z‖ - 1) * ‖(z + 1)⁻¹ • (1 : 𝔸) + (4 / ((h : ℂ) * (z + 1) ^ 2)) • RA‖
      ≤ (‖z‖ - 1) * (‖z + 1‖⁻¹ + 4 / (h * ‖z + 1‖ ^ 2) * ‖RA‖) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        refine (norm_add_le _ _).trans ?_
        rw [hn1, norm_smul, hn2]
    _ ≤ (‖z‖ - 1) * (‖z + 1‖⁻¹ + 4 / (h * ‖z + 1‖ ^ 2) *
          (M * h * ‖z + 1‖ ^ 2 / (2 * (‖z‖ ^ 2 - 1)))) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        gcongr
    _ = (‖z‖ - 1) / ‖z + 1‖ + M * (2 / (‖z‖ + 1)) := by
        have : ‖z‖ ^ 2 - 1 = (‖z‖ - 1) * (‖z‖ + 1) := by ring
        rw [this]
        field_simp
        ring
    _ ≤ 1 + M := by
        have h1 : (‖z‖ - 1) / ‖z + 1‖ ≤ 1 := by rw [div_le_one hzp]; exact hz1
        have h2 : 2 / (‖z‖ + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
        nlinarith [mul_le_mul_of_nonneg_left h2 hM]

end CayleyKreiss

section SinglePoint

open Complex Real Filter Topology

/-- **Radial damping of a Kreiss-bounded operator.** If `(|w|-1)‖R(w,T)‖ ≤ K` for all
`|w| > 1`, then for `0 < r ≤ 1` and `|z| > 1`,
`(|z|-1)‖R(z, rT)‖ ≤ K (|z|-1)/(|z|-r)`, i.e. `K·x/(x + (1-r))` with `x = |z|-1`. -/
theorem kreiss_radial_damping {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]
    (T : 𝔸) (K r : ℝ) (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hK : ∀ w : ℂ, 1 < ‖w‖ →
      ∃ R : 𝔸, R * (w • 1 - T) = 1 ∧ (w • 1 - T) * R = 1 ∧ (‖w‖ - 1) * ‖R‖ ≤ K)
    (z : ℂ) (hz : 1 < ‖z‖) :
    ∃ R : 𝔸, R * (z • 1 - (r : ℂ) • T) = 1 ∧ (z • 1 - (r : ℂ) • T) * R = 1 ∧
      (‖z‖ - 1) * ‖R‖ ≤ K * ((‖z‖ - 1) / (‖z‖ - r)) := by
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  have hnr : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
  set w : ℂ := z / r with hw
  have hwn : ‖w‖ = ‖z‖ / r := by rw [hw, norm_div, hnr]
  have hw1 : 1 < ‖w‖ := by
    rw [hwn, lt_div_iff₀ hr0]; linarith
  obtain ⟨R, hl, hrt, hb⟩ := hK w hw1
  have hzr : z • (1 : 𝔸) - (r : ℂ) • T = (r : ℂ) • (w • 1 - T) := by
    rw [smul_sub, smul_smul, hw, mul_div_cancel₀ _ hrC]
  refine ⟨(r : ℂ)⁻¹ • R, ?_, ?_, ?_⟩
  · rw [hzr, smul_mul_smul_comm, inv_mul_cancel₀ hrC, one_smul, hl]
  · rw [hzr, smul_mul_smul_comm, mul_inv_cancel₀ hrC, one_smul, hrt]
  · have hpos : 0 < ‖w‖ - 1 := by linarith
    have hRle : ‖R‖ ≤ K / (‖w‖ - 1) := by rw [le_div_iff₀ hpos]; linarith
    have hden : ‖w‖ - 1 = (‖z‖ - r) / r := by rw [hwn]; field_simp
    have hzr' : 0 < ‖z‖ - r := by linarith
    rw [norm_smul, norm_inv, hnr]
    calc (‖z‖ - 1) * (r⁻¹ * ‖R‖) ≤ (‖z‖ - 1) * (r⁻¹ * (K / (‖w‖ - 1))) := by
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          exact mul_le_mul_of_nonneg_left hRle (by positivity)
      _ = K * ((‖z‖ - 1) / (‖z‖ - r)) := by
          rw [hden]; field_simp

/-- **Vanishing Kreiss excess.** For damping parameters `δ_m > 0` and block Kreiss excesses
`c_m ≥ 0` with `c_m → 0`, the function
`ε(x) = sup_m max(0, (1 + c_m)·x/(x + δ_m) - 1)` tends to `0` as `x ↓ 0`: for every `η > 0`
there is `x₀ > 0` with `(1 + c_m)·x/(x+δ_m) - 1 ≤ η` for all `m` and all `0 < x < x₀`. -/
theorem kreiss_excess_vanishes (δ c : ℕ → ℝ) (hδ : ∀ m, 0 < δ m) (hc : ∀ m, 0 ≤ c m)
    (hlim : Tendsto c atTop (𝓝 0)) (η : ℝ) (hη : 0 < η) :
    ∃ x₀ > 0, ∀ x : ℝ, 0 < x → x < x₀ → ∀ m, (1 + c m) * (x / (x + δ m)) - 1 ≤ η := by
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.1 hlim) η hη
  have hfin : ∀ N : ℕ, ∃ x₀ > 0, ∀ m < N, x₀ ≤ δ m / (1 + c m) := by
    intro N
    induction N with
    | zero => exact ⟨1, one_pos, fun m hm => absurd hm (Nat.not_lt_zero _)⟩
    | succ N ih =>
      obtain ⟨x₀, hx₀, h⟩ := ih
      refine ⟨min x₀ (δ N / (1 + c N)), lt_min hx₀ (div_pos (hδ N) (by linarith [hc N])),
        fun m hm => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hm with h1 | h1
      · exact (min_le_left _ _).trans (h m h1)
      · rw [h1]; exact min_le_right _ _
  obtain ⟨x₀, hx₀, hx⟩ := hfin M
  refine ⟨x₀, hx₀, fun x hx0 hxx m => ?_⟩
  have hd := hδ m
  have hfrac : x / (x + δ m) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  rcases lt_or_ge m M with h | h
  · have hle : (1 + c m) * x ≤ δ m := by
      have := (lt_of_lt_of_le hxx (hx m h))
      rw [lt_div_iff₀ (by linarith [hc m])] at this
      linarith
    have : (1 + c m) * (x / (x + δ m)) ≤ 1 := by
      rw [← mul_div_assoc, div_le_one (by linarith)]; linarith
    linarith
  · have hcm : c m < η := by
      have := hM m h; rw [Real.dist_eq, sub_zero, abs_of_nonneg (hc m)] at this; exact this
    have : (1 + c m) * (x / (x + δ m)) ≤ 1 + c m :=
      mul_le_of_le_one_right (by linarith [hc m]) hfrac
    linarith

/-- Uniform lower bound for the damping factor at the critical power: `(1 - 1/N)^N ≥ e^{-2}`
for `N ≥ 2`. -/
theorem one_sub_inv_pow_ge (N : ℕ) (hN : 2 ≤ N) : Real.exp (-2) ≤ (1 - 1 / (N : ℝ)) ^ N := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hpos : 0 < 1 - 1 / (N : ℝ) := by
    rw [sub_pos, div_lt_one (by linarith)]; linarith
  rw [← Real.exp_log (pow_pos hpos N), Real.log_pow]
  apply Real.exp_le_exp.2
  have hlog := Real.one_sub_inv_le_log_of_pos hpos
  have hinv : (1 - 1 / (N : ℝ))⁻¹ = N / (N - 1) := by
    field_simp
  rw [hinv] at hlog
  have hN1 : (N : ℝ) - 1 ≠ 0 := by linarith
  have : (N : ℝ) * (1 - N / (N - 1)) = -(N / (N - 1)) := by
    field_simp
    ring
  have h2 : (N : ℝ) / (N - 1) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  nlinarith [mul_le_mul_of_nonneg_left hlog (by linarith : (0 : ℝ) ≤ N)]

/-- LMV's angles `θ_j = π 3^{-2^{j+1}}` (`j` odd), `2π 3^{-2^{j+1}}` (`j` even). -/
noncomputable def thetaLMV (j : ℕ) : ℝ := (if Odd j then π else 2 * π) / (3 : ℝ) ^ (2 ^ (j + 1))

/-- **Parity-preserving even shift.** With `θ̃_{m,j} = θ_{2m+j}` and
`N_m = 3^{2^{2m+2n+1}}`, one has `exp(-i N_m θ̃_{m,j}) = (-1)^j` for `1 ≤ j ≤ 2n`, so
`ζ̃_{m,j} = e^{-iθ̃_{m,j}}` satisfies `ζ̃^{N_m} = (-1)^j` and `T^{N_m}` is the alternating-sign
multiplier. -/
theorem shifted_power_sign (m n j : ℕ) (hj2 : j ≤ 2 * n) :
    Complex.exp (-((((3 : ℝ) ^ (2 ^ (2 * m + 2 * n + 1)) * thetaLMV (2 * m + j) : ℝ)) : ℂ) * I) =
      (-1) ^ j := by
  set A := 2 * m + 2 * n + 1
  set a := 2 * m + j
  have hle : 2 ^ (a + 1) ≤ 2 ^ A := Nat.pow_le_pow_right (by norm_num) (by omega)
  set e := 2 ^ A - 2 ^ (a + 1) with he
  have hsplit : (3 : ℝ) ^ (2 ^ A) = 3 ^ e * 3 ^ (2 ^ (a + 1)) := by
    rw [← pow_add, he, Nat.sub_add_cancel hle]
  obtain ⟨q, hq⟩ : Odd (3 ^ e) := Odd.pow (by decide)
  have hqR : (3 : ℝ) ^ e = 2 * q + 1 := by exact_mod_cast hq
  have hpar : Odd a ↔ Odd j := by
    show Odd (2 * m + j) ↔ Odd j
    simp only [Nat.odd_iff]; omega
  have hprod : (3 : ℝ) ^ (2 ^ A) * thetaLMV a = (if Odd a then π else 2 * π) * (2 * q + 1) := by
    rw [thetaLMV, hsplit, ← hqR]
    field_simp
  rw [hprod]
  by_cases ho : Odd j
  · simp only [show Odd a from hpar.2 ho, ↓reduceIte]
    rw [ho.neg_one_pow]
    have : -(((π * (2 * q + 1) : ℝ)) : ℂ) * I = ((-q : ℤ) : ℂ) * (2 * π * I) + (-(π * I)) := by
      push_cast; ring
    rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul, Complex.exp_neg,
      Complex.exp_pi_mul_I]
    norm_num
  · simp only [show ¬ Odd a from fun h => ho (hpar.1 h), ↓reduceIte]
    rw [(Nat.not_odd_iff_even.1 ho).neg_one_pow]
    have : -(((2 * π * (2 * q + 1) : ℝ)) : ℂ) * I = ((-(2 * q + 1) : ℤ) : ℂ) * (2 * π * I) := by
      push_cast; ring
    rw [this, Complex.exp_int_mul_two_pi_mul_I]

/-- Scalar resolvent bounds used for the uniform estimate of `(λ - B_m)^{-1}` on the circle away
from `1`: if `|λ - 1| = δ > 0` and `|a - 1|, |b - 1| ≤ δ/2`, then `|1/(λ-a)| ≤ 2/δ` and
`|1/(λ-a) - 1/(λ-b)| ≤ (4/δ²)|a - b|`. -/
theorem circle_resolvent_scalar (lam a b : ℂ) (δ : ℝ) (hδ : 0 < δ) (hl : ‖lam - 1‖ = δ)
    (ha : ‖a - 1‖ ≤ δ / 2) (hb : ‖b - 1‖ ≤ δ / 2) :
    ‖1 / (lam - a)‖ ≤ 2 / δ ∧ ‖1 / (lam - a) - 1 / (lam - b)‖ ≤ 4 / δ ^ 2 * ‖a - b‖ := by
  have hla : δ / 2 ≤ ‖lam - a‖ := by
    have := norm_sub_norm_le (lam - 1) (a - 1)
    rw [show lam - 1 - (a - 1) = lam - a by ring, hl] at this; linarith
  have hlb : δ / 2 ≤ ‖lam - b‖ := by
    have := norm_sub_norm_le (lam - 1) (b - 1)
    rw [show lam - 1 - (b - 1) = lam - b by ring, hl] at this; linarith
  have hna : lam - a ≠ 0 := norm_pos_iff.1 (by linarith)
  have hnb : lam - b ≠ 0 := norm_pos_iff.1 (by linarith)
  constructor
  · rw [norm_div, norm_one, div_le_div_iff₀ (by linarith) hδ]; linarith
  · have : 1 / (lam - a) - 1 / (lam - b) = (a - b) / ((lam - a) * (lam - b)) := by
      field_simp; ring
    rw [this, norm_div, norm_mul, div_le_iff₀ (by positivity)]
    have h4 : δ ^ 2 / 4 ≤ ‖lam - a‖ * ‖lam - b‖ := by nlinarith
    calc ‖a - b‖ = 4 / δ ^ 2 * ‖a - b‖ * (δ ^ 2 / 4) := by field_simp
      _ ≤ 4 / δ ^ 2 * ‖a - b‖ * (‖lam - a‖ * ‖lam - b‖) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)

end SinglePoint

section ToeplitzDirectSum

/-! ### Direct sums of the bases of Proposition 2.1

For dimensions `n : ι → ℕ` the blocks act on `ℂ^{n_i} ⊕ ℂ^{n_i}`; the operators `psp`, `mult`
and the bounds are those of `OperatorTheoryNotes.ToeplitzBasisConstruction`. -/

open OperatorTheoryNotes.ToeplitzBasisConstruction (psp mult norm_psp_le' norm_mult_le_variation
  norm_mult_alt)

variable {ι : Type*} (n : ι → ℕ)

/-- The direct sum `⨁ P_{n_i,k_i}` of partial-sum projections of the bases of Proposition 2.1
is bounded by `5/(1-α)`, uniformly in the dimensions and in the cut-offs `k_i`. -/
theorem toeplitzPsp_diagLp_norm_le {α : ℝ} (h0 : 0 ≤ α) (h1 : α < 1) (k : ι → ℕ) :
    ‖diagLp (E := fun i => EuclideanSpace ℂ (Fin (n i) ⊕ Fin (n i)))
      (fun i => psp (n i) α (k i)) (5 / (1 - α)) (div_nonneg (by norm_num) (by linarith))
      (fun i => norm_psp_le' (n i) (k i) h0 h1)‖ ≤ 5 / (1 - α) :=
  norm_diagLp_le _ _ _ _

/-- Multipliers of uniformly bounded size and variation assemble into a bounded direct sum:
if `|ξ_{i,p}| ≤ M` and `∑_p |ξ_{i,p} - ξ_{i,p+1}| ≤ V` for all `i`, then
`‖⨁ Δ_{ξ_i}‖ ≤ M + 5α/(1-α) V`. -/
theorem toeplitzMult_diagLp_norm_le (hn : ∀ i, 1 ≤ n i) {α : ℝ} (h0 : 0 ≤ α) (h1 : α < 1)
    (ξ : ι → ℕ → ℂ) {M V : ℝ} (hM : 0 ≤ M) (hV : 0 ≤ V)
    (hξ : ∀ i, ∀ p < 2 * n i, ‖ξ i p‖ ≤ M)
    (hvar : ∀ i, ∑ p ∈ Finset.range (2 * n i - 1), ‖ξ i p - ξ i (p + 1)‖ ≤ V) :
    ∃ hT : ∀ i, ‖mult (n i) α (ξ i)‖ ≤ M + 5 * α / (1 - α) * V,
      ‖diagLp (E := fun i => EuclideanSpace ℂ (Fin (n i) ⊕ Fin (n i)))
        (fun i => mult (n i) α (ξ i)) (M + 5 * α / (1 - α) * V)
        (add_nonneg hM (mul_nonneg (div_nonneg (by linarith) (by linarith)) hV)) hT‖
        ≤ M + 5 * α / (1 - α) * V := by
  have hc : 0 ≤ 5 * α / (1 - α) := div_nonneg (by linarith) (by linarith)
  have hT : ∀ i, ‖mult (n i) α (ξ i)‖ ≤ M + 5 * α / (1 - α) * V := fun i =>
    (norm_mult_le_variation (n i) (hn i) h0 h1 (ξ i) (hξ i)).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hvar i) hc))
  exact ⟨hT, norm_diagLp_le _ _ _ _⟩

/-- Every bounded direct sum containing the alternating sign multipliers `Δ_±` of
Proposition 2.1 as blocks has norm at least `n_i^α/2` for every `i`. -/
theorem toeplitzAlt_le_norm_diagLp (hn : ∀ i, 1 ≤ n i) {α : ℝ} (h0 : 0 ≤ α) (h1 : α < 1)
    (M : ℝ) (hM : 0 ≤ M) (hT : ∀ i, ‖mult (n i) α (fun p => -(-1 : ℂ) ^ p)‖ ≤ M) (i : ι) :
    (n i : ℝ) ^ α / 2 ≤ ‖diagLp (E := fun i => EuclideanSpace ℂ (Fin (n i) ⊕ Fin (n i)))
      (fun i => mult (n i) α (fun p => -(-1 : ℂ) ^ p)) M hM hT‖ :=
  (norm_mult_alt (n i) (hn i) h0 h1).1.trans (norm_block_le_norm_diagLp _ _ _ _ i)

/-- For `α > 0` and unbounded dimensions the alternating sign multipliers have no uniform bound,
so they do not assemble into a bounded operator on the direct sum. -/
theorem toeplitzAlt_not_uniformly_bounded (hn : ∀ i, 1 ≤ n i) {α : ℝ} (h0 : 0 < α) (h1 : α < 1)
    (hunb : ∀ N : ℕ, ∃ i, N ≤ n i) :
    ¬ ∃ M : ℝ, ∀ i, ‖mult (n i) α (fun p => -(-1 : ℂ) ^ p)‖ ≤ M := by
  rintro ⟨M, hM⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (((tendsto_rpow_atTop h0).comp tendsto_natCast_atTop_atTop).eventually_gt_atTop (2 * M))
  obtain ⟨i, hi⟩ := hunb N
  have h2 : 2 * M < (n i : ℝ) ^ α := hN (n i) hi
  have h3 := (norm_mult_alt (n i) (hn i) h0.le h1).1
  have h4 := hM i
  linarith

end ToeplitzDirectSum

end OperatorTheoryNotes.CogeneratorAndDiagonalPade
