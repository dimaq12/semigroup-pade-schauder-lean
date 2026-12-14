import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.multiGoal false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedVariables false

namespace OperatorTheoryNotes.SubdiagonalPadeWronskian

open Complex

/-!
# Subdiagonal Padé approximants: Wronskian identities and A-stability

Exact algebraic facts about the Padé approximants `r_{[n,n+k]} = P_n / Q_{n+k}` of `e^{−z}`,
in the setting of Gomilko and Tomilov (J. Funct. Anal. 287(1) (2024) 110426; arXiv:2403.14411) and of
Batty–Gomilko–Tomilov (J. Lond. Math. Soc. (2) 111(1) (2025) e70066; arXiv:2403.15894).

* the Padé polynomials are given by the explicit factorial formula
  `P_{p,q}(z) = ∑_{j≤p} (−1)^j C(p,j) (p+q−j)! z^j` (`Ppade`, `Qpade`), up to normalisation;
* the Padé–Wronskian identity for `r_{[1,3]}` and its general form for all `(p, q)` via the
  Frobenius recurrences;
* the imaginary-axis inequality `|Q(it)|² − |P(it)|² ≥ 0` (a single nonnegative monomial) is
  verified for the two specific approximants `r_{[1,2]}` and `r_{[1,3]}`, and it fails for
  `r_{[0,3]}`, whose real pole lies in the left half-plane. This is not a proof of A-stability
  for all `n`.

The ridge constants `C_k = 2((k+2)/4)^{(k+2)/2} e^{−(k+2)/2}` are recorded as data; the
corresponding limit (a saddle-point asymptotic) is not formalized.
-/

/-! ## Padé polynomials (exact rational coefficients) -/

noncomputable def P12r (z : ℝ) : ℝ := 1 - (1/3) * z
noncomputable def Q12r (z : ℝ) : ℝ := 1 + (2/3) * z + (1/6) * z^2
noncomputable def P13r (z : ℝ) : ℝ := 1 - (1/4) * z
noncomputable def Q13r (z : ℝ) : ℝ := 1 + (3/4) * z + (1/4) * z^2 + (1/24) * z^3
noncomputable def Q03r (z : ℝ) : ℝ := 1 + z + (1/2) * z^2 + (1/6) * z^3

/-! ## (W) Exact Padé–Wronskian for `k=2, n=1`, via the real derivative -/

theorem hasDerivAt_P13r (x : ℝ) : HasDerivAt P13r (-(1/4)) x := by
  unfold P13r
  have h := (hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id x).const_mul (1/4))
  have e : (-(1/4) : ℝ) = 0 - (1/4) * 1 := by norm_num
  rw [e]; exact h

theorem hasDerivAt_Q13r (x : ℝ) :
    HasDerivAt Q13r (3/4 + (1/2) * x + (1/8) * x^2) x := by
  have e : (3/4 + (1/2) * x + (1/8) * x^2 : ℝ)
      = 0 + (3/4) * 1 + (1/4) * ((2 : ℕ) * x ^ (2 - 1)) + (1/24) * ((3 : ℕ) * x ^ (3 - 1)) := by
    push_cast; ring
  rw [e]
  unfold Q13r
  exact (((hasDerivAt_const x (1 : ℝ)).add ((hasDerivAt_id x).const_mul (3/4))).add
    ((hasDerivAt_pow 2 x).const_mul (1/4))).add ((hasDerivAt_pow 3 x).const_mul (1/24))

/-- **(W)** Exact Padé–Wronskian for the second subdiagonal `r_{[1,3]}`:
`P₁' Q₃ - P₁ Q₃' + P₁ Q₃ = -(1/96) z⁴`, with the derivatives taken as `deriv`.
The constant `-1/96 = (-1)¹·1!·3!/(4!)²` matches `c_{n,k}` for `n=1,k=2`. -/
theorem pade_wronskian_k2_n1 (x : ℝ) :
    deriv P13r x * Q13r x - P13r x * deriv Q13r x + P13r x * Q13r x
      = -(1/96) * x^4 := by
  rw [(hasDerivAt_P13r x).deriv, (hasDerivAt_Q13r x).deriv]
  simp only [P13r, Q13r]
  ring

/-! ## Complex evaluation on the imaginary axis -/

noncomputable def P12c (z : ℂ) : ℂ := 1 - ((1/3 : ℝ) : ℂ) * z
noncomputable def Q12c (z : ℂ) : ℂ := 1 + ((2/3 : ℝ) : ℂ) * z + ((1/6 : ℝ) : ℂ) * z^2
noncomputable def P13c (z : ℂ) : ℂ := 1 - ((1/4 : ℝ) : ℂ) * z
noncomputable def Q13c (z : ℂ) : ℂ :=
  1 + ((3/4 : ℝ) : ℂ) * z + ((1/4 : ℝ) : ℂ) * z^2 + ((1/24 : ℝ) : ℂ) * z^3
noncomputable def P03c (_ : ℂ) : ℂ := 1
noncomputable def Q03c (z : ℂ) : ℂ := 1 + z + ((1/2 : ℝ) : ℂ) * z^2 + ((1/6 : ℝ) : ℂ) * z^3

/-! ## (D₊) A-stability monomials for `k=1` and `k=2` -/

/-- **(D₊) `k=1`** first subdiagonal (`r_{[1,2]}`): `E(t)=|Q(it)|²-|P(it)|²=(1/36)t⁴`, a single
positive monomial, hence `≥0`, hence `|r(it)|≤1`. -/
theorem pade_k1_n1_Astable_monomial (t : ℝ) :
    Complex.normSq (Q12c (Complex.I * t)) - Complex.normSq (P12c (Complex.I * t))
      = (1/36) * t^4 := by
  simp only [Q12c, P12c, Complex.normSq_apply, pow_two, pow_three, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

theorem pade_k1_n1_Astable_nonneg (t : ℝ) :
    Complex.normSq (P12c (Complex.I * t)) ≤ Complex.normSq (Q12c (Complex.I * t)) := by
  have h := pade_k1_n1_Astable_monomial t
  nlinarith [sq_nonneg (t^2), h]

/-- **(D₊) `k=2`** second subdiagonal (`r_{[1,3]}`): `E(t)=(1/576)t⁶`, a single positive monomial,
hence `≥0`, hence `|r(it)|≤1` (A-stability; with `r(∞)=0`, L-stability). -/
theorem pade_k2_n1_Astable_monomial (t : ℝ) :
    Complex.normSq (Q13c (Complex.I * t)) - Complex.normSq (P13c (Complex.I * t))
      = (1/576) * t^6 := by
  simp only [Q13c, P13c, Complex.normSq_apply, pow_two, pow_three, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

theorem pade_k2_n1_Astable_nonneg (t : ℝ) :
    Complex.normSq (P13c (Complex.I * t)) ≤ Complex.normSq (Q13c (Complex.I * t)) := by
  have h := pade_k2_n1_Astable_monomial t
  nlinarith [sq_nonneg (t^3), h]

/-! ## (D₋) A-stability FAILS for `k=3` -/

/-- **(D₋) `k=3`** (`r_{[0,3]}`): `E(t) = -(1/12)t⁴ + (1/36)t⁶`, negative for small `t` — the exact
signature of A-instability (`Ehle`/`Wanner`: subdiagonals A-stable iff `k ≤ 2`). -/
theorem pade_k3_n0_defect (t : ℝ) :
    Complex.normSq (Q03c (Complex.I * t)) - Complex.normSq (P03c (Complex.I * t))
      = -(1/12) * t^4 + (1/36) * t^6 := by
  simp only [Q03c, P03c, Complex.normSq_apply, pow_two, pow_three, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

/-- **(D₋)** Exact rational witness of A-instability for `k=3`: at `t=1`,
`|Q_{[0,3]}(i)|² - |P_{[0,3]}(i)|² = -1/18 < 0`, hence `|r_{[0,3]}(i)| > 1`. -/
theorem pade_k3_n0_not_Astable :
    Complex.normSq (Q03c (Complex.I * (1 : ℝ))) < Complex.normSq (P03c (Complex.I * (1 : ℝ))) := by
  have h := pade_k3_n0_defect 1
  have : Complex.normSq (Q03c (Complex.I * (1:ℝ))) - Complex.normSq (P03c (Complex.I * (1:ℝ)))
      = -(1/18) := by rw [h]; norm_num
  linarith [this]

/-! ## (P) pole location for `k=3`: real root in `(-2,-1) ⊂ {Re < 0}` -/

theorem Q03r_continuous : Continuous Q03r := by unfold Q03r; fun_prop

/-- **(P)** The denominator `Q_{[0,3]}` of `r_{[0,3]}` has a real root in `(-2,-1)`, i.e. a pole
strictly in the **left** half-plane `{Re z < 0}`. Hence the `k=3` A-instability above is **not**
produced by a right-half-plane pole (contrary to what one might expect): it is produced by `|r(it)|>1`. -/
theorem Q03_pole_in_left_halfplane :
    ∃ z : ℝ, z ∈ Set.Ioo (-2 : ℝ) (-1) ∧ Q03r z = 0 := by
  have hle : (-2 : ℝ) ≤ -1 := by norm_num
  have hcont : ContinuousOn Q03r (Set.Icc (-2 : ℝ) (-1)) := Q03r_continuous.continuousOn
  have h2 : Q03r (-2) ≤ 0 := by norm_num [Q03r]
  have h1 : (0 : ℝ) ≤ Q03r (-1) := by norm_num [Q03r]
  have hmem : (0 : ℝ) ∈ Set.Icc (Q03r (-2)) (Q03r (-1)) := Set.mem_Icc.mpr ⟨h2, h1⟩
  obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc hle hcont hmem
  refine ⟨z, ⟨?_, ?_⟩, hz0⟩
  · rcases eq_or_lt_of_le hz.1 with h | h
    · exfalso; rw [← h] at hz0; norm_num [Q03r] at hz0
    · exact h
  · rcases eq_or_lt_of_le hz.2 with h | h
    · exfalso; rw [h] at hz0; norm_num [Q03r] at hz0
    · exact h

/-! ## Ridge-law constants (data; the limit is not formalized) -/

/-- Ridge exponent `γ_k = (k+2)/2`. -/
noncomputable def gammaRidge (k : ℕ) : ℝ := (k + 2) / 2
/-- Ridge constant `C_k = 2 ((k+2)/4)^{(k+2)/2} e^{-(k+2)/2}`. -/
noncomputable def CRidge (k : ℕ) : ℝ :=
  2 * ((k + 2) / 4 : ℝ) ^ (((k : ℝ) + 2) / 2) * Real.exp (-(((k : ℝ) + 2) / 2))

theorem gammaRidge_vals : gammaRidge 1 = 3/2 ∧ gammaRidge 2 = 2 := by
  refine ⟨?_, ?_⟩ <;> (unfold gammaRidge; norm_num)

-- Remark (not formalized): the ridge limit
--   `Tendsto (fun x => x ^ gammaRidge k * ⨆ y, ‖deriv r_{[n,n+k]} (x+iy)‖) atTop (𝓝 (CRidge k))`
-- requires the Saff–Varga saddle asymptotics of `Q_{n+k}`; only the exact polynomial engine (W)
-- and the A-stability dichotomy (D±) driving it are formalized above. The values
-- `CRidge 1 = 3√3/(4 e^{3/2}) ≈ 0.289855`, `CRidge 2 = 2 e^{-2} ≈ 0.270671` are verified
-- numerically (Richardson-extrapolated exact evaluation) in the accompanying computations.

/-! ## General Padé–Wronskian identity for ALL `(p,q)` via the Frobenius recurrence

The section above records exact small-`(n,k)` instances. Here we prove the
general theorem `∀ p q : ℕ` (no hardcoding): defining the scaled Padé polynomials
`P̃_{p,q}(X) = Σ_{j≤p} C(p,j)(p+q-j)! (-X)^j` and `Q̃_{p,q}(X) = P̃_{q,p}(-X)`, we
establish the five Frobenius–Padé relations (the two term-by-term derivative laws
`P̃' = -p·P̃_{p-1,q}`, `Q̃' = q·Q̃_{p,q-1}`, the two mixing recurrences
`P̃_{p,q} = q P̃_{p,q-1} + p P̃_{p-1,q}` and `P̃_{p,q-1} - P̃_{p-1,q} = -X P̃_{p-1,q-1}`),
and run the Wronskian induction `W̃_{p,q} = -p·X·W̃_{p-1,q}` down to the two telescoping
base cases. Normalizing by `1/(p+q)!` gives the classical identity
`P'Q - PQ' + PQ = (-1)^p p! q!/((p+q)!)^2 · z^{p+q}` for ALL `p q : ℕ`.
-/

namespace SubPadeComplete

open Polynomial Finset

noncomputable def pc (p q j : ℕ) : ℝ := (-1)^j * (p.choose j) * ((p + q - j).factorial)
noncomputable def Ppade (p q : ℕ) : ℝ[X] := ∑ j ∈ Finset.range (p+1), C (pc p q j) * X ^ j

theorem Ppade_coeff (p q k : ℕ) : (Ppade p q).coeff k = if k ≤ p then pc p q k else 0 := by
  unfold Ppade
  rw [← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite,
    mul_one, mul_zero]
  rw [Finset.sum_ite_eq (Finset.range (p+1)) k (fun j => pc p q j)]
  simp only [Finset.mem_range, Nat.lt_succ_iff]

/-- Nat core for (A): `C(p,k+1)*(k+1) = p*C(p-1,k)`. -/
theorem chooseA_nat (p k : ℕ) (hp : 1 ≤ p) :
    p.choose (k+1) * (k+1) = p * (p-1).choose k := by
  have h := Nat.add_one_mul_choose_eq (p-1) k
  rw [Nat.sub_add_cancel hp] at h
  omega

/-- Nat core for (C): `C(p,k)*(p+q-k) = q*C(p,k) + p*C(p-1,k)`. -/
theorem pcC_nat (p q k : ℕ) (hp : 1 ≤ p) (hk : k ≤ p) :
    p.choose k * (p + q - k) = q * p.choose k + p * (p-1).choose k := by
  have h1 : p.choose (k+1) * (k+1) = p.choose k * (p - k) := Nat.choose_succ_right_eq p k
  have h2 := chooseA_nat p k hp
  have h3 : p.choose k * (p - k) = p * (p-1).choose k := by omega
  have e : p + q - k = (p - k) + q := by omega
  rw [e, Nat.mul_add, h3]; ring

/-- Nat core for (D): Pascal `C(p,j+1) = C(p-1,j) + C(p-1,j+1)`. -/
theorem pcD_nat (p j : ℕ) (hp : 1 ≤ p) :
    p.choose (j+1) = (p-1).choose j + (p-1).choose (j+1) := by
  have h := Nat.choose_succ_succ' (p-1) j
  rw [Nat.sub_add_cancel hp] at h
  exact h

/-- **(A)** derivative relation: `P'_{p,q} = -p · P_{p-1,q}`. -/
theorem derivA_pos (p q : ℕ) (hp : 1 ≤ p) :
    derivative (Ppade p q) = C (-(p:ℝ)) * Ppade (p-1) q := by
  ext k
  rw [Polynomial.coeff_derivative, Ppade_coeff, Polynomial.coeff_C_mul, Ppade_coeff]
  by_cases h : k + 1 ≤ p
  · have hk : k ≤ p - 1 := by omega
    rw [if_pos h, if_pos hk]
    have hfac : (p + q - (k+1)).factorial = ((p-1) + q - k).factorial := by
      congr 1; omega
    have hnatR : (p.choose (k+1) : ℝ) * ((k:ℝ)+1) = (p:ℝ) * ((p-1).choose k : ℝ) := by
      exact_mod_cast chooseA_nat p k hp
    unfold pc
    rw [hfac]
    push_cast [pow_succ]
    linear_combination (-((-1:ℝ))^k * (((p-1)+q-k).factorial : ℝ)) * hnatR
  · have hk : ¬ k ≤ p - 1 := by omega
    rw [if_neg h, if_neg hk]; ring

/-- **(C)** Frobenius recurrence: `P_{p,q} = q·P_{p,q-1} + p·P_{p-1,q}`. -/
theorem recurC_pos (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    Ppade p q = C (q:ℝ) * Ppade p (q-1) + C (p:ℝ) * Ppade (p-1) q := by
  ext k
  rw [Polynomial.coeff_add, Ppade_coeff, Polynomial.coeff_C_mul, Ppade_coeff,
    Polynomial.coeff_C_mul, Ppade_coeff]
  by_cases hkp : k ≤ p
  · rw [if_pos hkp, if_pos hkp]
    have hcore : pc p q k = (q:ℝ) * pc p (q-1) k + (p:ℝ) * pc (p-1) q k := by
      have hf2 : p + (q-1) - k = p + q - 1 - k := by omega
      have hf3 : (p-1) + q - k = p + q - 1 - k := by omega
      have hfac : (p+q-k).factorial = (p+q-k) * (p+q-1-k).factorial := by
        have he : p+q-k = (p+q-1-k)+1 := by omega
        rw [he, Nat.factorial_succ]
      have hnatR : (p.choose k : ℝ) * ((p+q-k : ℕ) : ℝ)
          = (q:ℝ) * (p.choose k : ℝ) + (p:ℝ) * ((p-1).choose k : ℝ) := by
        exact_mod_cast pcC_nat p q k hp hkp
      unfold pc
      rw [hf2, hf3, hfac]
      push_cast
      linear_combination (((-1:ℝ))^k * ((p+q-1-k).factorial : ℝ)) * hnatR
    by_cases hkp1 : k ≤ p - 1
    · rw [if_pos hkp1]; rw [hcore]
    · rw [if_neg hkp1]
      have hpk : k = p := by omega
      have : pc (p-1) q k = 0 := by
        unfold pc
        have : (p-1).choose k = 0 := by
          apply Nat.choose_eq_zero_of_lt; omega
        rw [this]; push_cast; ring
      rw [hcore, this]
  · rw [if_neg hkp, if_neg hkp]
    have hk1 : ¬ k ≤ p - 1 := by omega
    rw [if_neg hk1]; ring

/-- **(D)** Frobenius recurrence: `P_{p,q-1} - P_{p-1,q} = -X·P_{p-1,q-1}`. -/
theorem recurD (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    Ppade p (q-1) - Ppade (p-1) q = -X * Ppade (p-1) (q-1) := by
  ext k
  rw [Polynomial.coeff_sub, Ppade_coeff, Ppade_coeff, neg_mul, Polynomial.coeff_neg]
  cases k with
  | zero =>
    simp only [Polynomial.coeff_X_mul_zero, neg_zero]
    rw [if_pos (Nat.zero_le p), if_pos (by omega : 0 ≤ p - 1)]
    unfold pc
    have ha : p + (q-1) - 0 = p + q - 1 := by omega
    have hb : (p-1) + q - 0 = p + q - 1 := by omega
    rw [ha, hb]
    simp only [Nat.choose_zero_right, Nat.cast_one]; ring
  | succ k =>
    rw [Polynomial.coeff_X_mul, Ppade_coeff]
    have hcore : pc p (q-1) (k+1) - pc (p-1) q (k+1) = - pc (p-1) (q-1) k := by
      have hf1 : p + (q-1) - (k+1) = p + q - 2 - k := by omega
      have hf2 : (p-1) + q - (k+1) = p + q - 2 - k := by omega
      have hf3 : (p-1) + (q-1) - k = p + q - 2 - k := by omega
      have hnatR : (p.choose (k+1) : ℝ)
          = ((p-1).choose k : ℝ) + ((p-1).choose (k+1) : ℝ) := by
        exact_mod_cast pcD_nat p k hp
      unfold pc
      rw [hf1, hf2, hf3]
      push_cast [pow_succ]
      linear_combination (-((-1:ℝ))^k * ((p+q-2-k).factorial : ℝ)) * hnatR
    by_cases h1 : k + 1 ≤ p
    · rw [if_pos h1]
      by_cases h2 : k + 1 ≤ p - 1
      · rw [if_pos h2, if_pos (by omega : k ≤ p - 1)]
        linear_combination hcore
      · rw [if_neg h2, if_pos (by omega : k ≤ p - 1)]
        have : pc (p-1) q (k+1) = 0 := by
          unfold pc
          have : (p-1).choose (k+1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
          rw [this]; push_cast; ring
        rw [this] at hcore; linear_combination hcore
    · rw [if_neg h1]
      have h2 : ¬ k + 1 ≤ p - 1 := by omega
      rw [if_neg h2]
      by_cases h3 : k ≤ p - 1
      · rw [if_pos h3]
        have : pc (p-1) (q-1) k = 0 := by
          unfold pc
          have : (p-1).choose k = 0 := Nat.choose_eq_zero_of_lt (by omega)
          rw [this]; push_cast; ring
        rw [this]; ring
      · rw [if_neg h3]; ring

/-! ## Boundary evaluation and generalized wrappers -/

theorem Ppade_zero (q : ℕ) : Ppade 0 q = C ((Nat.factorial q : ℝ)) := by
  simp only [Ppade, Finset.sum_range_one, pow_zero, mul_one, pc, Nat.choose_zero_right,
    Nat.cast_one, Nat.sub_zero, Nat.zero_add, one_mul]

/-- **(A)** derivative relation for all `p` (zero case trivial). -/
theorem derivA (p q : ℕ) : derivative (Ppade p q) = C (-(p:ℝ)) * Ppade (p-1) q := by
  cases p with
  | zero =>
    rw [Ppade_zero q, Polynomial.derivative_C]
    simp
  | succ n => exact derivA_pos (n+1) q (by omega)

/-- **(C)** Frobenius recurrence for all `p`. -/
theorem recurC (p q : ℕ) (hq : 1 ≤ q) :
    Ppade p q = C (q:ℝ) * Ppade p (q-1) + C (p:ℝ) * Ppade (p-1) q := by
  cases p with
  | zero =>
    rw [Ppade_zero q, Ppade_zero (q-1)]
    simp only [Nat.cast_zero, map_zero, zero_mul, add_zero, ← Polynomial.C_mul]
    congr 1
    rw [← Nat.cast_mul]
    congr 1
    exact (Nat.mul_factorial_pred (by omega)).symm
  | succ n => exact recurC_pos (n+1) q (by omega) hq

/-! ## Q-polynomials via composition `Q_{p,q}(X) = P_{q,p}(-X)` -/

noncomputable def Qpade (p q : ℕ) : ℝ[X] := (Ppade q p).comp (-X)

/-- **(B)** derivative relation for Q: `Q'_{p,q} = q · Q_{p,q-1}`. -/
theorem derivB (p q : ℕ) (hq : 1 ≤ q) :
    derivative (Qpade p q) = C (q:ℝ) * Qpade p (q-1) := by
  unfold Qpade
  rw [Polynomial.derivative_comp, derivA q p]
  simp only [Polynomial.derivative_neg, Polynomial.derivative_X, Polynomial.mul_comp,
    Polynomial.C_comp]
  simp only [map_neg]
  ring

/-- **(C')** Frobenius recurrence for Q. -/
theorem recurC' (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    Qpade p q = C (p:ℝ) * Qpade (p-1) q + C (q:ℝ) * Qpade p (q-1) := by
  unfold Qpade
  rw [recurC q p hp]
  simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp]

/-- **(D')** Frobenius recurrence for Q. -/
theorem recurD' (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    Qpade (p-1) q - Qpade p (q-1) = X * Qpade (p-1) (q-1) := by
  unfold Qpade
  have h := congrArg (fun r : ℝ[X] => r.comp (-X)) (recurD q p hq hp)
  simp only [Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.neg_comp, Polynomial.X_comp,
    neg_neg] at h
  exact h

theorem Qpade_p_zero (p : ℕ) : Qpade p 0 = C ((Nat.factorial p : ℝ)) := by
  unfold Qpade
  rw [Ppade_zero p, Polynomial.C_comp]

/-! ## Telescoping base identity `P'_{p,0} + P_{p,0} = (-1)^p X^p` -/

theorem tele (p : ℕ) : derivative (Ppade p 0) + Ppade p 0 = C ((-1:ℝ)^p) * X^p := by
  ext k
  rw [Polynomial.coeff_add, Polynomial.coeff_derivative, Ppade_coeff, Ppade_coeff,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases hk : k < p
  · rw [if_pos (by omega : k + 1 ≤ p), if_pos (by omega : k ≤ p), if_neg (by omega : ¬ k = p)]
    have hfac : (p - k).factorial = (p - k) * (p - 1 - k).factorial := by
      have he : p - k = (p - 1 - k) + 1 := by omega
      rw [he, Nat.factorial_succ]
    have hnatR : (p.choose (k+1) : ℝ) * ((k:ℝ)+1) = (p.choose k : ℝ) * ((p - k : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq p k
    have ha1 : p + 0 - (k+1) = p - 1 - k := by omega
    have ha2 : p + 0 - k = p - k := by omega
    unfold pc
    rw [ha1, ha2, hfac]
    push_cast [pow_succ]
    linear_combination (-((-1:ℝ))^k * ((p - 1 - k).factorial : ℝ)) * hnatR
  · by_cases hkp : k = p
    · subst hkp
      rw [if_neg (by omega : ¬ k + 1 ≤ k), if_pos (le_refl k), if_pos rfl]
      unfold pc
      simp only [Nat.choose_self, Nat.cast_one, Nat.add_zero, Nat.sub_self, Nat.factorial_zero]
      ring
    · rw [if_neg (by omega : ¬ k + 1 ≤ p), if_neg (by omega : ¬ k ≤ p),
        if_neg (by omega : ¬ k = p)]
      ring

/-! ## The Wronskian object and its recurrence -/

noncomputable def Wt (p q : ℕ) : ℝ[X] :=
  derivative (Ppade p q) * Qpade p q - Ppade p q * derivative (Qpade p q)
    + Ppade p q * Qpade p q

/-- **(I)** first reduction of the Wronskian. -/
theorem WtI (p q : ℕ) (hq : 1 ≤ q) :
    Wt p q = C (q:ℝ) * (Ppade p (q-1) * Qpade p q - Ppade p q * Qpade p (q-1)) := by
  unfold Wt
  rw [derivA p q, derivB p q hq]
  simp only [map_neg]
  linear_combination (Qpade p q) * (recurC p q hq)

/-- **(II)** second reduction of the Wronskian. -/
theorem WtII (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    Wt p q = C ((p:ℝ) * (q:ℝ))
      * (Ppade p (q-1) * Qpade (p-1) q - Ppade (p-1) q * Qpade p (q-1)) := by
  rw [WtI p q hq, recurC' p q hp hq, recurC p q hq, Polynomial.C_mul]
  ring

/-- **Wronskian recurrence**: `W_{p,q} = -p·z·W_{p-1,q}`. -/
theorem WtRec (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    Wt p q = C (-(p:ℝ)) * X * Wt (p-1) q := by
  rw [WtII p q hp hq, WtI (p-1) q hq, Polynomial.C_mul]
  simp only [map_neg]
  have hD := recurD p q hp hq
  have hD' := recurD' p q hp hq
  linear_combination (C (p:ℝ) * C (q:ℝ) * Qpade (p-1) q) * hD
    + (C (p:ℝ) * C (q:ℝ) * Ppade (p-1) q) * hD'

/-! ## Telescoping base cases -/

theorem WtZeroQ (p : ℕ) : Wt p 0 = C ((-1:ℝ)^p * Nat.factorial p) * X^p := by
  unfold Wt
  rw [Qpade_p_zero p, Polynomial.derivative_C]
  have e : derivative (Ppade p 0) * C ((Nat.factorial p : ℝ)) - Ppade p 0 * 0
      + Ppade p 0 * C ((Nat.factorial p : ℝ))
      = (derivative (Ppade p 0) + Ppade p 0) * C ((Nat.factorial p : ℝ)) := by ring
  rw [e, tele p, mul_right_comm, ← Polynomial.C_mul]

theorem key (q : ℕ) : (C ((-1:ℝ)^q) * X^q).comp (-X) = X^q := by
  rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]
  have hn : ((-X : ℝ[X]))^q = C ((-1:ℝ)^q) * X^q := by
    rw [show (-X:ℝ[X]) = C (-1:ℝ) * X by rw [map_neg, map_one]; ring, mul_pow, ← Polynomial.C_pow]
  rw [hn, ← mul_assoc, ← Polynomial.C_mul, ← mul_pow]
  simp only [neg_mul_neg, one_mul, one_pow, map_one]

theorem WtZeroP (q : ℕ) : Wt 0 q = C ((Nat.factorial q : ℝ)) * X^q := by
  unfold Wt
  rw [Ppade_zero q, Polynomial.derivative_C]
  have hQtele : Qpade 0 q - derivative (Qpade 0 q) = X^q := by
    unfold Qpade
    rw [Polynomial.derivative_comp]
    simp only [Polynomial.derivative_neg, Polynomial.derivative_X, neg_one_mul, sub_neg_eq_add]
    rw [← Polynomial.add_comp, add_comm (Ppade q 0) (derivative (Ppade q 0)), tele q, key q]
  have e : (0 : ℝ[X]) * Qpade 0 q - C ((Nat.factorial q : ℝ)) * derivative (Qpade 0 q)
      + C ((Nat.factorial q : ℝ)) * Qpade 0 q
      = C ((Nat.factorial q : ℝ)) * (Qpade 0 q - derivative (Qpade 0 q)) := by ring
  rw [e, hQtele]

/-! ## Main theorem (scaled polynomials, all `p q`) -/

theorem pade_wronskian_scaled (p q : ℕ) :
    Wt p q = C ((-1:ℝ)^p * Nat.factorial p * Nat.factorial q) * X^(p+q) := by
  rcases Nat.eq_zero_or_pos q with hq0 | hq
  · subst hq0
    simpa [Nat.factorial_zero] using WtZeroQ p
  · induction p with
    | zero => simpa [Nat.factorial_zero] using WtZeroP q
    | succ n ih =>
      rw [WtRec (n+1) q (by omega) hq, Nat.add_sub_cancel, ih,
        mul_mul_mul_comm, ← Polynomial.C_mul, ← pow_succ']
      congr 1
      · push_cast [Nat.factorial_succ, pow_succ]; ring
      · congr 1; omega

/-! ## Normalized Padé polynomials in classical normalisation -/

/-- Normalized subdiagonal Padé numerator `P_{p,q}(z) = Σ_{j≤p} (p+q-j)!p!/((p+q)!j!(p-j)!)(-z)^j`. -/
noncomputable def padeP (p q : ℕ) : ℝ[X] := C ((Nat.factorial (p+q):ℝ)⁻¹) * Ppade p q
/-- Normalized Padé denominator `Q_{p,q}(z) = P_{q,p}(-z)`. -/
noncomputable def padeQ (p q : ℕ) : ℝ[X] := C ((Nat.factorial (p+q):ℝ)⁻¹) * Qpade p q

/-- The reciprocity `Q_{p,q}(z) = P_{q,p}(-z)` holds by construction. -/
theorem padeQ_eq_comp (p q : ℕ) : padeQ p q = (padeP q p).comp (-X) := by
  unfold padeQ padeP Qpade
  rw [Polynomial.mul_comp, Polynomial.C_comp, Nat.add_comm q p]

/-- **Padé–Wronskian identity for ALL `p q : ℕ`** (polynomial form):
`P'_{p,q} Q_{p,q} - P_{p,q} Q'_{p,q} + P_{p,q} Q_{p,q} = (-1)^p p! q!/((p+q)!)^2 · z^{p+q}`. -/
theorem pade_wronskian_normalized (p q : ℕ) :
    derivative (padeP p q) * padeQ p q - padeP p q * derivative (padeQ p q)
      + padeP p q * padeQ p q
      = C ((-1:ℝ)^p * Nat.factorial p * Nat.factorial q
          / (Nat.factorial (p+q))^2) * X^(p+q) := by
  unfold padeP padeQ
  rw [Polynomial.derivative_C_mul, Polynomial.derivative_C_mul]
  have expand : ∀ c : ℝ, ∀ DP DQ P Q : ℝ[X],
      (C c * DP) * (C c * Q) - (C c * P) * (C c * DQ) + (C c * P) * (C c * Q)
        = C (c*c) * (DP * Q - P * DQ + P * Q) := by
    intro c DP DQ P Q; rw [Polynomial.C_mul]; ring
  rw [expand]
  rw [show (derivative (Ppade p q) * Qpade p q - Ppade p q * derivative (Qpade p q)
      + Ppade p q * Qpade p q) = Wt p q from rfl, pade_wronskian_scaled p q,
    ← mul_assoc, ← Polynomial.C_mul]
  congr 1
  congr 1
  ring

/-- **Padé–Wronskian identity for ALL `p q : ℕ`** in the classical `deriv`/evaluation form. -/
theorem pade_wronskian_deriv_eval (p q : ℕ) (z : ℝ) :
    deriv (fun z => (padeP p q).eval z) z * (padeQ p q).eval z
      - (padeP p q).eval z * deriv (fun z => (padeQ p q).eval z) z
      + (padeP p q).eval z * (padeQ p q).eval z
      = (-1:ℝ)^p * Nat.factorial p * Nat.factorial q / (Nat.factorial (p+q))^2
          * z^(p+q) := by
  have h := congrArg (fun r : ℝ[X] => r.eval z) (pade_wronskian_normalized p q)
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X] at h
  rw [Polynomial.deriv (padeP p q), Polynomial.deriv (padeQ p q)]
  exact h

end SubPadeComplete

/-! ## Axiom audit for the general (all-`p q`) Padé–Wronskian theorems -/


/-! ## Axiom audit (each must print exactly `[propext, Classical.choice, Quot.sound]`) -/


end OperatorTheoryNotes.SubdiagonalPadeWronskian
