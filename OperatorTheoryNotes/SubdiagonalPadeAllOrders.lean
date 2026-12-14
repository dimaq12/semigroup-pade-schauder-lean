import Mathlib
import OperatorTheoryNotes.SubdiagonalPadeWronskian

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.multiGoal false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

/-!
# Subdiagonal Padé approximants of `e^{-z}`: imaginary-axis identities for all orders

Let `P = P_{p,q}`, `Q = Q_{p,q}` be the normalized Padé numerator and denominator of `e^{-z}`
(`padeP`, `padeQ` from `SubdiagonalPadeWronskian`):
`P_{p,q}(z) = Σ_{j≤p} (p+q-j)! p! / ((p+q)! j! (p-j)!) (-z)^j`, `Q_{p,q}(z) = P_{q,p}(-z)`,
`P(0) = Q(0) = 1`.

Consider the even polynomial (the *defect*)
`F_{p,q}(z) = Q(z) Q(-z) - P(z) P(-z)`, so that `F(it) = |Q(it)|² - |P(it)|²` for real `t`.

Main results (all `n : ℕ`, all `t : ℝ`):

* `defect_dvd`: `z^{p+q+1} ∣ F_{p,q}` for all `p q`. The proof uses only the Padé–Wronskian
  identity `P'Q - PQ' + PQ = c z^{p+q}`: it gives `F'H - FH' = z^{p+q} T` with `H = Q(z)Q(-z)`,
  `H(0) = 1`, and an elementary divisibility lemma (`X_pow_succ_dvd_of_wronskian`).
* `imag_axis_first_subdiag`: `|Q_{n,n+1}(it)|² - |P_{n,n+1}(it)|² = (n!/(2n+1)!)² t^{2n+2}`;
* `imag_axis_second_subdiag`: `|Q_{n,n+2}(it)|² - |P_{n,n+2}(it)|² = (n!/(2n+2)!)² t^{2n+4}`;
* `imag_axis_third_subdiag`:
  `|Q_{n,n+3}(it)|² - |P_{n,n+3}(it)|² = (n!/(2n+3)!)² t^{2n+4} (t² - (n+1)(n+3))`.

Consequences: `|r_{[n,n+1]}(it)| ≤ 1`, `|r_{[n,n+2]}(it)| ≤ 1` with nonvanishing denominators
on the imaginary axis; on the third subdiagonal `|Q(it)| < |P(it)|` for `0 < t² < (n+1)(n+3)`,
so `r_{[n,n+3]}` is not bounded by `1` on the imaginary axis (in particular at `t = 1`).
-/

namespace OperatorTheoryNotes.SubdiagonalPadeAllOrders

open Polynomial Complex
open OperatorTheoryNotes.SubdiagonalPadeWronskian.SubPadeComplete

/-! ## Generic polynomial lemmas -/

/-- Coefficients of `p(-z)`. -/
theorem coeff_comp_neg_X (p : ℝ[X]) (k : ℕ) :
    (p.comp (-X)).coeff k = (-1) ^ k * p.coeff k := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [add_comp, hp, hq, mul_add]
  | monomial n a =>
    have h : (-X : ℝ[X]) ^ n = C ((-1 : ℝ) ^ n) * X ^ n := by
      rw [neg_pow, C_pow, C_neg, C_1]
    rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp, h, ← mul_assoc,
      ← C_mul, coeff_C_mul_X_pow, coeff_C_mul_X_pow]
    split_ifs with hk
    · subst hk; ring
    · simp

theorem natDegree_comp_neg_X_le {p : ℝ[X]} {n : ℕ} (h : p.natDegree ≤ n) :
    (p.comp (-X)).natDegree ≤ n := by
  rw [natDegree_le_iff_coeff_eq_zero] at h ⊢
  intro N hN
  rw [coeff_comp_neg_X, h N hN, mul_zero]

/-- If `R(0) = 0`, `H(0) ≠ 0` and `R'H - RH'` is divisible by `z^N`, then `z^{N+1} ∣ R`. -/
theorem X_pow_succ_dvd_of_wronskian {R H T : ℝ[X]} {N : ℕ} (hH : H.coeff 0 ≠ 0)
    (hR : R.coeff 0 = 0) (hW : derivative R * H - R * derivative H = X ^ N * T) :
    X ^ (N + 1) ∣ R := by
  have key : ∀ m, m ≤ N + 1 → X ^ m ∣ R := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      obtain ⟨S, hS⟩ := ih (by omega)
      subst hS
      rcases Nat.eq_zero_or_pos m with h0 | hpos
      · subst h0
        simp only [pow_zero, one_mul, zero_add, pow_one] at hR ⊢
        exact X_dvd_iff.mpr hR
      · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
        have hd : derivative (X ^ (k + 1) * S) * H - X ^ (k + 1) * S * derivative H
            = X ^ k * (C ((k : ℝ) + 1) * S * H
                + X * (derivative S * H - S * derivative H)) := by
          rw [derivative_mul, derivative_X_pow]
          simp only [Nat.add_sub_cancel]
          push_cast
          ring
        rw [hd] at hW
        have h1 : X ^ (k + 1) ∣ X ^ k * (C ((k : ℝ) + 1) * S * H
            + X * (derivative S * H - S * derivative H)) := by
          rw [hW]; exact (pow_dvd_pow X (by omega)).mul_right T
        rw [pow_succ, mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)] at h1
        have h2 : X ∣ C ((k : ℝ) + 1) * S * H :=
          (dvd_add_left (dvd_mul_right X _)).mp h1
        rw [X_dvd_iff, mul_coeff_zero, mul_coeff_zero, coeff_C_zero] at h2
        have hk : (k : ℝ) + 1 ≠ 0 := by positivity
        have hS0 : S.coeff 0 = 0 := by
          rcases mul_eq_zero.mp h2 with h | h
          · rcases mul_eq_zero.mp h with h | h
            · exact absurd h hk
            · exact h
          · exact absurd h hH
        obtain ⟨S', rfl⟩ := X_dvd_iff.mpr hS0
        exact ⟨S', by ring⟩
  exact key (N + 1) le_rfl

/-! ## Basic coefficients of the normalized Padé polynomials -/

theorem padeP_coeff (p q k : ℕ) :
    (padeP p q).coeff k = ((Nat.factorial (p + q) : ℝ))⁻¹ * (if k ≤ p then pc p q k else 0) := by
  unfold padeP; rw [coeff_C_mul, Ppade_coeff]

theorem padeP_coeff_zero (p q : ℕ) : (padeP p q).coeff 0 = 1 := by
  rw [padeP_coeff, if_pos (Nat.zero_le _)]
  unfold pc
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
  exact inv_mul_cancel₀ (by positivity)

theorem padeQ_coeff (p q k : ℕ) : (padeQ p q).coeff k = (-1) ^ k * (padeP q p).coeff k := by
  rw [padeQ_eq_comp, coeff_comp_neg_X]

theorem padeQ_coeff_zero (p q : ℕ) : (padeQ p q).coeff 0 = 1 := by
  rw [padeQ_coeff, padeP_coeff_zero]; simp

theorem padeP_natDegree_le (p q : ℕ) : (padeP p q).natDegree ≤ p := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rw [padeP_coeff, if_neg (by omega), mul_zero]

theorem padeQ_natDegree_le (p q : ℕ) : (padeQ p q).natDegree ≤ q := by
  rw [padeQ_eq_comp]; exact natDegree_comp_neg_X_le (padeP_natDegree_le q p)

/-- Leading coefficient of the denominator: `Q_{p,q}(z) = 1 + ... + p!/(p+q)! z^q`. -/
theorem padeQ_coeff_top (p q : ℕ) :
    (padeQ p q).coeff q = (Nat.factorial p : ℝ) / Nat.factorial (p + q) := by
  rw [padeQ_coeff, padeP_coeff, if_pos le_rfl]
  unfold pc
  rw [Nat.choose_self, Nat.add_sub_cancel_left, Nat.add_comm q p]
  rw [div_eq_inv_mul]
  have : ((-1 : ℝ) ^ q) * (-1) ^ q = 1 := by rw [← mul_pow]; simp
  push_cast
  linear_combination ((Nat.factorial (p + q) : ℝ))⁻¹ * (Nat.factorial p : ℝ) * this

/-! ## The defect polynomial `F(z) = Q(z)Q(-z) - P(z)P(-z)` -/

/-- The imaginary-axis defect `F_{p,q}(z) = Q(z)Q(-z) - P(z)P(-z)`. -/
noncomputable def padeDefect (p q : ℕ) : ℝ[X] :=
  padeQ p q * (padeQ p q).comp (-X) - padeP p q * (padeP p q).comp (-X)

/-- The Padé–Wronskian constant `c_{p,q} = (-1)^p p! q! / ((p+q)!)²`. -/
noncomputable def wronskConst (p q : ℕ) : ℝ :=
  (-1 : ℝ) ^ p * Nat.factorial p * Nat.factorial q / (Nat.factorial (p + q)) ^ 2

theorem padeDefect_comp_neg (p q : ℕ) : (padeDefect p q).comp (-X) = padeDefect p q := by
  unfold padeDefect
  simp only [sub_comp, mul_comp, comp_neg_X_comp_neg_X]
  ring

theorem padeDefect_coeff_odd (p q j : ℕ) (hj : Odd j) : (padeDefect p q).coeff j = 0 := by
  have h := congrArg (fun r : ℝ[X] => r.coeff j) (padeDefect_comp_neg p q)
  simp only [coeff_comp_neg_X, hj.neg_one_pow] at h
  linarith

theorem padeDefect_coeff_zero (p q : ℕ) : (padeDefect p q).coeff 0 = 0 := by
  unfold padeDefect
  simp [mul_coeff_zero, coeff_comp_neg_X, padeP_coeff_zero, padeQ_coeff_zero]

/-- The Wronskian identity for `P(-z)`, `Q(-z)`. -/
theorem wronskian_comp_neg (p q : ℕ) :
    derivative ((padeP p q).comp (-X)) * (padeQ p q).comp (-X)
      - (padeP p q).comp (-X) * derivative ((padeQ p q).comp (-X))
      - (padeP p q).comp (-X) * (padeQ p q).comp (-X)
      = -(C (wronskConst p q) * (-X) ^ (p + q)) := by
  have h := congrArg (fun r : ℝ[X] => r.comp (-X)) (pade_wronskian_normalized p q)
  simp only [add_comp, sub_comp, mul_comp, C_comp, pow_comp, X_comp] at h
  rw [derivative_comp, derivative_comp]
  simp only [derivative_neg, derivative_X]
  unfold wronskConst
  linear_combination (-1 : ℝ[X]) * h

/-- Differential identity for the defect: `F'H - FH' = z^{p+q} T` with `H = Q(z)Q(-z)`. -/
theorem padeDefect_wronskian (p q : ℕ) :
    derivative (padeDefect p q) * (padeQ p q * (padeQ p q).comp (-X))
      - padeDefect p q * derivative (padeQ p q * (padeQ p q).comp (-X))
      = X ^ (p + q) * (C (wronskConst p q) * ((-1) ^ (p + q) * (padeP p q * padeQ p q)
          - (padeP p q).comp (-X) * (padeQ p q).comp (-X))) := by
  have hW := pade_wronskian_normalized p q
  have hW' := wronskian_comp_neg p q
  unfold wronskConst at hW' ⊢
  unfold padeDefect
  simp only [derivative_mul, derivative_sub]
  rw [neg_pow (X : ℝ[X])] at hW'
  linear_combination (-((padeP p q).comp (-X) * (padeQ p q).comp (-X))) * hW
    + (-(padeP p q * padeQ p q)) * hW'

/-- **Padé order of the defect.** `z^{p+q+1}` divides `Q(z)Q(-z) - P(z)P(-z)` for all `p q`. -/
theorem defect_dvd (p q : ℕ) : X ^ (p + q + 1) ∣ padeDefect p q := by
  refine X_pow_succ_dvd_of_wronskian (H := padeQ p q * (padeQ p q).comp (-X)) ?_
    (padeDefect_coeff_zero p q) (padeDefect_wronskian p q)
  rw [mul_coeff_zero, coeff_comp_neg_X, padeQ_coeff_zero]; norm_num

theorem padeDefect_coeff_le (p q j : ℕ) (hj : j ≤ p + q) : (padeDefect p q).coeff j = 0 := by
  obtain ⟨S, hS⟩ := defect_dvd p q
  rw [hS, coeff_X_pow_mul', if_neg (by omega)]

theorem padeDefect_natDegree_le (p q : ℕ) (h : p ≤ q) : (padeDefect p q).natDegree ≤ 2 * q := by
  unfold padeDefect
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · refine (natDegree_mul_le).trans ?_
    have := padeQ_natDegree_le p q
    have := natDegree_comp_neg_X_le (padeQ_natDegree_le p q)
    omega
  · refine (natDegree_mul_le).trans ?_
    have := padeP_natDegree_le p q
    have := natDegree_comp_neg_X_le (padeP_natDegree_le p q)
    omega

theorem padeDefect_coeff_gt (p q j : ℕ) (h : p ≤ q) (hj : 2 * q < j) :
    (padeDefect p q).coeff j = 0 :=
  coeff_eq_zero_of_natDegree_lt ((padeDefect_natDegree_le p q h).trans_lt hj)

/-- Top coefficient: for `p < q`, `F_{2q} = (-1)^q (p!/(p+q)!)²`. -/
theorem padeDefect_coeff_top (p q : ℕ) (h : p < q) :
    (padeDefect p q).coeff (2 * q) =
      (-1) ^ q * ((Nat.factorial p : ℝ) / Nat.factorial (p + q)) ^ 2 := by
  unfold padeDefect
  rw [coeff_sub, two_mul, coeff_mul_add_eq_of_natDegree_le (padeQ_natDegree_le p q)
    (natDegree_comp_neg_X_le (padeQ_natDegree_le p q)), coeff_comp_neg_X, padeQ_coeff_top]
  have hPP : (padeP p q * (padeP p q).comp (-X)).coeff (q + q) = 0 := by
    apply coeff_eq_zero_of_natDegree_lt
    refine (natDegree_mul_le).trans_lt ?_
    have := padeP_natDegree_le p q
    have := natDegree_comp_neg_X_le (padeP_natDegree_le p q)
    omega
  rw [hPP]; ring

/-- The first coefficient past the Padé order: `(p+q+1) F_{p+q+1} = c_{p,q} ((-1)^{p+q} - 1)`. -/
theorem padeDefect_coeff_succ (p q : ℕ) :
    ((p + q + 1 : ℕ) : ℝ) * (padeDefect p q).coeff (p + q + 1)
      = wronskConst p q * ((-1) ^ (p + q) - 1) := by
  obtain ⟨S, hS⟩ := defect_dvd p q
  have hW := padeDefect_wronskian p q
  set H := padeQ p q * (padeQ p q).comp (-X) with hH
  have hd : derivative (X ^ (p + q + 1) * S) * H - X ^ (p + q + 1) * S * derivative H
      = X ^ (p + q) * (C (((p + q + 1 : ℕ) : ℝ)) * S * H
          + X * (derivative S * H - S * derivative H)) := by
    rw [derivative_mul, derivative_X_pow]
    simp only [Nat.add_sub_cancel]
    ring
  rw [hS, hd] at hW
  have hc := mul_left_cancel₀ (pow_ne_zero (p + q) (X_ne_zero (R := ℝ))) hW
  have h0 := congrArg (fun r : ℝ[X] => r.coeff 0) hc
  simp only [coeff_add, mul_coeff_zero, coeff_C_zero, coeff_X_zero, zero_mul, add_zero,
    coeff_sub, coeff_comp_neg_X, padeP_coeff_zero, padeQ_coeff_zero, hH] at h0
  have hcoef : (padeDefect p q).coeff (p + q + 1) = S.coeff 0 := by
    rw [hS, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self]
  rw [hcoef]
  have hpow : ((-1 : ℝ[X]) ^ (p + q)).coeff 0 = (-1 : ℝ) ^ (p + q) := by
    rw [← C_1, ← C_neg, ← C_pow, coeff_C_zero]
  rw [hpow] at h0
  simpa using h0

/-! ## Closed forms of the defect on the first three subdiagonals -/

theorem padeDefect_first (n : ℕ) :
    padeDefect n (n + 1) =
      C ((-1) ^ (n + 1) * ((Nat.factorial n : ℝ) / Nat.factorial (2 * n + 1)) ^ 2)
        * X ^ (2 * n + 2) := by
  ext j
  rw [coeff_C_mul_X_pow]
  split_ifs with hj
  · subst hj
    rw [show 2 * n + 2 = 2 * (n + 1) by ring, padeDefect_coeff_top n (n + 1) (by omega),
      show n + (n + 1) = 2 * n + 1 by ring]
  · rcases Nat.lt_or_gt_of_ne hj with h | h
    · exact padeDefect_coeff_le _ _ _ (by omega)
    · exact padeDefect_coeff_gt _ _ _ (by omega) (by omega)

theorem padeDefect_second (n : ℕ) :
    padeDefect n (n + 2) =
      C ((-1) ^ n * ((Nat.factorial n : ℝ) / Nat.factorial (2 * n + 2)) ^ 2)
        * X ^ (2 * n + 4) := by
  ext j
  rw [coeff_C_mul_X_pow]
  split_ifs with hj
  · subst hj
    rw [show 2 * n + 4 = 2 * (n + 2) by ring, padeDefect_coeff_top n (n + 2) (by omega),
      show n + (n + 2) = 2 * n + 2 by ring, pow_add]
    norm_num
  · rcases Nat.lt_or_gt_of_ne hj with h | h
    · by_cases h3 : j = 2 * n + 3
      · subst h3; exact padeDefect_coeff_odd _ _ _ ⟨n + 1, by ring⟩
      · exact padeDefect_coeff_le _ _ _ (by omega)
    · exact padeDefect_coeff_gt _ _ _ (by omega) (by omega)

theorem padeDefect_third (n : ℕ) :
    padeDefect n (n + 3) =
      C ((-1) ^ (n + 1) * ((Nat.factorial n : ℝ) / Nat.factorial (2 * n + 3)) ^ 2)
        * X ^ (2 * n + 6)
      + C ((-1) ^ (n + 1) * ((n : ℝ) + 1) * ((n : ℝ) + 3)
          * ((Nat.factorial n : ℝ) / Nat.factorial (2 * n + 3)) ^ 2) * X ^ (2 * n + 4) := by
  ext j
  rw [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X_pow]
  by_cases h6 : j = 2 * n + 6
  · subst h6
    rw [if_pos rfl, if_neg (by omega), add_zero,
      show 2 * n + 6 = 2 * (n + 3) by ring, padeDefect_coeff_top n (n + 3) (by omega),
      show n + (n + 3) = 2 * n + 3 by ring]
    ring
  · rw [if_neg h6, zero_add]
    by_cases h4 : j = 2 * n + 4
    · subst h4
      rw [if_pos rfl]
      have hs := padeDefect_coeff_succ n (n + 3)
      rw [show n + (n + 3) + 1 = 2 * n + 4 by ring, show n + (n + 3) = 2 * n + 3 by ring] at hs
      have hodd : ((-1 : ℝ) ^ (2 * n + 3)) = -1 := Odd.neg_one_pow ⟨n + 1, by ring⟩
      rw [hodd] at hs
      unfold wronskConst at hs
      rw [show n + (n + 3) = 2 * n + 3 by ring] at hs
      have f3 : (Nat.factorial (n + 3) : ℝ) = (n + 3) * (n + 2) * (n + 1) * Nat.factorial n := by
        push_cast [Nat.factorial_succ]; ring
      rw [f3] at hs
      have hF : (Nat.factorial (2 * n + 3) : ℝ) ≠ 0 := by positivity
      push_cast at hs
      apply mul_left_cancel₀ (show (2 * (n : ℝ) + 4) ≠ 0 by positivity)
      rw [hs]
      field_simp
      ring
    · rw [if_neg h4]
      by_cases h5 : j = 2 * n + 5
      · subst h5; exact padeDefect_coeff_odd _ _ _ ⟨n + 2, by ring⟩
      · rcases Nat.lt_or_gt_of_ne h4 with h | h
        · exact padeDefect_coeff_le _ _ _ (by omega)
        · exact padeDefect_coeff_gt _ _ _ (by omega) (by omega)

/-! ## Evaluation on the imaginary axis -/

/-- `|Q(it)|² - |P(it)|² = F(it)`. -/
theorem norm_sq_sub_eq_aeval_defect (p q : ℕ) (t : ℝ) :
    (((‖aeval (I * t) (padeQ p q)‖ ^ 2 - ‖aeval (I * t) (padeP p q)‖ ^ 2 : ℝ)) : ℂ)
      = aeval (I * t) (padeDefect p q) := by
  have hc : (starRingEnd ℂ) (I * t) = -(I * t) := by
    simp [map_mul, conj_I, conj_ofReal]
  push_cast
  rw [← Complex.mul_conj', ← Complex.mul_conj', ← aeval_conj, ← aeval_conj, hc]
  unfold padeDefect
  simp [aeval_comp]

theorem aeval_I_mul_pow_even (t : ℝ) (m : ℕ) :
    (I * (t : ℂ)) ^ (2 * m) = (-1) ^ m * ((t ^ (2 * m) : ℝ) : ℂ) := by
  rw [mul_pow, pow_mul, I_sq]; push_cast; ring

/-- **First subdiagonal, all `n`.** `|Q_{n,n+1}(it)|² - |P_{n,n+1}(it)|² = (n!/(2n+1)!)² t^{2n+2}`. -/
theorem imag_axis_first_subdiag (n : ℕ) (t : ℝ) :
    ‖aeval (I * t) (padeQ n (n + 1))‖ ^ 2 - ‖aeval (I * t) (padeP n (n + 1))‖ ^ 2
      = ((Nat.factorial n : ℝ) / Nat.factorial (2 * n + 1)) ^ 2 * t ^ (2 * n + 2) := by
  apply Complex.ofReal_injective
  rw [norm_sq_sub_eq_aeval_defect, padeDefect_first]
  simp only [map_mul, aeval_C, aeval_X_pow, Complex.coe_algebraMap]
  rw [show 2 * n + 2 = 2 * (n + 1) by ring, aeval_I_mul_pow_even]
  push_cast
  have h : ((-1 : ℂ) ^ n) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  linear_combination (((Nat.factorial n : ℂ) / (Nat.factorial (2 * n + 1) : ℂ)) ^ 2
    * (t : ℂ) ^ (2 * (n + 1))) * h

/-- **Second subdiagonal, all `n`.** `|Q_{n,n+2}(it)|² - |P_{n,n+2}(it)|² = (n!/(2n+2)!)² t^{2n+4}`. -/
theorem imag_axis_second_subdiag (n : ℕ) (t : ℝ) :
    ‖aeval (I * t) (padeQ n (n + 2))‖ ^ 2 - ‖aeval (I * t) (padeP n (n + 2))‖ ^ 2
      = ((Nat.factorial n : ℝ) / Nat.factorial (2 * n + 2)) ^ 2 * t ^ (2 * n + 4) := by
  apply Complex.ofReal_injective
  rw [norm_sq_sub_eq_aeval_defect, padeDefect_second]
  simp only [map_mul, aeval_C, aeval_X_pow, Complex.coe_algebraMap]
  rw [show 2 * n + 4 = 2 * (n + 2) by ring, aeval_I_mul_pow_even]
  push_cast
  have h : ((-1 : ℂ) ^ n) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  linear_combination (((Nat.factorial n : ℂ) / (Nat.factorial (2 * n + 2) : ℂ)) ^ 2
    * (t : ℂ) ^ (2 * (n + 2))) * h

/-- **Third subdiagonal, all `n`.**
`|Q_{n,n+3}(it)|² - |P_{n,n+3}(it)|² = (n!/(2n+3)!)² t^{2n+4} (t² - (n+1)(n+3))`. -/
theorem imag_axis_third_subdiag (n : ℕ) (t : ℝ) :
    ‖aeval (I * t) (padeQ n (n + 3))‖ ^ 2 - ‖aeval (I * t) (padeP n (n + 3))‖ ^ 2
      = ((Nat.factorial n : ℝ) / Nat.factorial (2 * n + 3)) ^ 2 * t ^ (2 * n + 4)
          * (t ^ 2 - ((n : ℝ) + 1) * ((n : ℝ) + 3)) := by
  apply Complex.ofReal_injective
  rw [norm_sq_sub_eq_aeval_defect, padeDefect_third]
  simp only [map_add, map_mul, aeval_C, aeval_X_pow, Complex.coe_algebraMap]
  rw [show 2 * n + 6 = 2 * (n + 3) by ring, show 2 * n + 4 = 2 * (n + 2) by ring,
    aeval_I_mul_pow_even, aeval_I_mul_pow_even]
  push_cast
  have h : ((-1 : ℂ) ^ n) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  linear_combination (((Nat.factorial n : ℂ) / (Nat.factorial (2 * n + 3) : ℂ)) ^ 2
    * ((t : ℂ) ^ (2 * (n + 3)) - ((n : ℂ) + 1) * ((n : ℂ) + 3) * (t : ℂ) ^ (2 * (n + 2)))) * h

/-! ## Consequences: imaginary-axis bounds -/

theorem ratio_norm_le_one_of {Pv Qv : ℂ} (h : ‖Pv‖ ^ 2 ≤ ‖Qv‖ ^ 2) : ‖Pv / Qv‖ ≤ 1 := by
  rw [norm_div]
  rcases eq_or_lt_of_le (norm_nonneg Qv) with h0 | hpos
  · rw [← h0, div_zero]; exact zero_le_one
  · rw [div_le_one hpos]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

theorem aeval_zero_padeQ (p q : ℕ) : aeval (I * ((0 : ℝ) : ℂ)) (padeQ p q) = 1 := by
  simp [aeval_def, eval₂_at_zero, padeQ_coeff_zero]

theorem padeQ_ne_zero_of_gap {p q : ℕ} {t : ℝ}
    (h : ∀ s : ℝ, s ≠ 0 → ‖aeval (I * s) (padeP p q)‖ ^ 2 < ‖aeval (I * s) (padeQ p q)‖ ^ 2) :
    aeval (I * t) (padeQ p q) ≠ 0 := by
  by_cases ht : t = 0
  · subst ht; rw [aeval_zero_padeQ]; exact one_ne_zero
  · intro h0
    have := h t ht
    rw [h0, norm_zero] at this
    nlinarith [sq_nonneg ‖aeval (I * t) (padeP p q)‖]

/-- `Q_{n,n+1}` has no zeros on the imaginary axis. -/
theorem padeQ_first_ne_zero (n : ℕ) (t : ℝ) : aeval (I * t) (padeQ n (n + 1)) ≠ 0 := by
  refine padeQ_ne_zero_of_gap (fun s hs => ?_)
  have := imag_axis_first_subdiag n s
  have : 0 < ((Nat.factorial n : ℝ) / Nat.factorial (2 * n + 1)) ^ 2 * s ^ (2 * n + 2) := by
    apply mul_pos (by positivity)
    rw [show 2 * n + 2 = 2 * (n + 1) by ring, pow_mul]; positivity
  linarith

/-- `Q_{n,n+2}` has no zeros on the imaginary axis. -/
theorem padeQ_second_ne_zero (n : ℕ) (t : ℝ) : aeval (I * t) (padeQ n (n + 2)) ≠ 0 := by
  refine padeQ_ne_zero_of_gap (fun s hs => ?_)
  have := imag_axis_second_subdiag n s
  have : 0 < ((Nat.factorial n : ℝ) / Nat.factorial (2 * n + 2)) ^ 2 * s ^ (2 * n + 4) := by
    apply mul_pos (by positivity)
    rw [show 2 * n + 4 = 2 * (n + 2) by ring, pow_mul]; positivity
  linarith

/-- `|r_{[n,n+1]}(it)| ≤ 1` for all `n` and all real `t`. -/
theorem first_subdiag_imag_axis_bound (n : ℕ) (t : ℝ) :
    ‖aeval (I * t) (padeP n (n + 1)) / aeval (I * t) (padeQ n (n + 1))‖ ≤ 1 := by
  apply ratio_norm_le_one_of
  have := imag_axis_first_subdiag n t
  have : 0 ≤ ((Nat.factorial n : ℝ) / Nat.factorial (2 * n + 1)) ^ 2 * t ^ (2 * n + 2) := by
    apply mul_nonneg (by positivity)
    rw [show 2 * n + 2 = 2 * (n + 1) by ring, pow_mul]; positivity
  linarith

/-- `|r_{[n,n+2]}(it)| ≤ 1` for all `n` and all real `t`. -/
theorem second_subdiag_imag_axis_bound (n : ℕ) (t : ℝ) :
    ‖aeval (I * t) (padeP n (n + 2)) / aeval (I * t) (padeQ n (n + 2))‖ ≤ 1 := by
  apply ratio_norm_le_one_of
  have := imag_axis_second_subdiag n t
  have : 0 ≤ ((Nat.factorial n : ℝ) / Nat.factorial (2 * n + 2)) ^ 2 * t ^ (2 * n + 4) := by
    apply mul_nonneg (by positivity)
    rw [show 2 * n + 4 = 2 * (n + 2) by ring, pow_mul]; positivity
  linarith

/-- Third subdiagonal: `|Q(it)| < |P(it)|` for `0 < t² < (n+1)(n+3)`. -/
theorem third_subdiag_norm_lt (n : ℕ) (t : ℝ) (ht : t ≠ 0)
    (hlt : t ^ 2 < ((n : ℝ) + 1) * ((n : ℝ) + 3)) :
    ‖aeval (I * t) (padeQ n (n + 3))‖ < ‖aeval (I * t) (padeP n (n + 3))‖ := by
  have h := imag_axis_third_subdiag n t
  have hpos : 0 < ((Nat.factorial n : ℝ) / Nat.factorial (2 * n + 3)) ^ 2 * t ^ (2 * n + 4) := by
    apply mul_pos (by positivity)
    rw [show 2 * n + 4 = 2 * (n + 2) by ring, pow_mul]; positivity
  have hneg : ‖aeval (I * t) (padeQ n (n + 3))‖ ^ 2 < ‖aeval (I * t) (padeP n (n + 3))‖ ^ 2 := by
    nlinarith [mul_neg_of_pos_of_neg hpos (sub_neg.mpr hlt)]
  exact (pow_lt_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hneg

/-- Third subdiagonal: `|r_{[n,n+3]}(it)| > 1` for `0 < t² < (n+1)(n+3)` (where `Q(it) ≠ 0`). -/
theorem third_subdiag_ratio_gt_one (n : ℕ) (t : ℝ) (ht : t ≠ 0)
    (hlt : t ^ 2 < ((n : ℝ) + 1) * ((n : ℝ) + 3)) (hQ : aeval (I * t) (padeQ n (n + 3)) ≠ 0) :
    1 < ‖aeval (I * t) (padeP n (n + 3)) / aeval (I * t) (padeQ n (n + 3))‖ := by
  rw [norm_div, one_lt_div (norm_pos_iff.mpr hQ)]
  exact third_subdiag_norm_lt n t ht hlt

/-- Third subdiagonal: `|Q(it)| = |P(it)|` exactly at `t² = (n+1)(n+3)`. -/
theorem third_subdiag_norm_eq (n : ℕ) (t : ℝ) (heq : t ^ 2 = ((n : ℝ) + 1) * ((n : ℝ) + 3)) :
    ‖aeval (I * t) (padeQ n (n + 3))‖ = ‖aeval (I * t) (padeP n (n + 3))‖ := by
  have h := imag_axis_third_subdiag n t
  rw [heq, sub_self, mul_zero, sub_eq_zero] at h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

/-- Third subdiagonal: `|r_{[n,n+3]}(it)| < 1` for `t² > (n+1)(n+3)`. -/
theorem third_subdiag_ratio_lt_one (n : ℕ) (t : ℝ)
    (hgt : ((n : ℝ) + 1) * ((n : ℝ) + 3) < t ^ 2) :
    aeval (I * t) (padeQ n (n + 3)) ≠ 0 ∧
      ‖aeval (I * t) (padeP n (n + 3)) / aeval (I * t) (padeQ n (n + 3))‖ < 1 := by
  have h := imag_axis_third_subdiag n t
  have ht : t ≠ 0 := by
    rintro rfl; nlinarith
  have hpos : 0 < ((Nat.factorial n : ℝ) / Nat.factorial (2 * n + 3)) ^ 2 * t ^ (2 * n + 4) := by
    apply mul_pos (by positivity)
    rw [show 2 * n + 4 = 2 * (n + 2) by ring, pow_mul]; positivity
  have hlt : ‖aeval (I * t) (padeP n (n + 3))‖ ^ 2 < ‖aeval (I * t) (padeQ n (n + 3))‖ ^ 2 := by
    nlinarith [mul_pos hpos (sub_pos.mpr hgt)]
  have hlt' := (pow_lt_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hlt
  have hQ : aeval (I * t) (padeQ n (n + 3)) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hlt'; exact absurd hlt' (not_lt.mpr (norm_nonneg _))
  refine ⟨hQ, ?_⟩
  rw [norm_div, div_lt_one (norm_pos_iff.mpr hQ)]
  exact hlt'

/-- **Failure of imaginary-axis contractivity on the third subdiagonal, all `n`**: at `t = 1`
the approximant `r_{[n,n+3]} = P/Q` either has a pole or satisfies `|r(i)| > 1`. -/
theorem third_subdiag_not_contractive (n : ℕ) :
    ¬ (aeval (I * ((1 : ℝ) : ℂ)) (padeQ n (n + 3)) ≠ 0 ∧
        ‖aeval (I * ((1 : ℝ) : ℂ)) (padeP n (n + 3))
          / aeval (I * ((1 : ℝ) : ℂ)) (padeQ n (n + 3))‖ ≤ 1) := by
  rintro ⟨hQ, hle⟩
  have hlt : (1 : ℝ) ^ 2 < ((n : ℝ) + 1) * ((n : ℝ) + 3) := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  exact absurd hle (not_le.mpr (third_subdiag_ratio_gt_one n 1 one_ne_zero hlt hQ))

end OperatorTheoryNotes.SubdiagonalPadeAllOrders
