import Mathlib

/-!
# A Toeplitz basis with bounded partial sums and large unconditionality constants

A formalization of Appendix A and Proposition 2.1 of E. Lorist, M. Meyries and M. Veraar,
arXiv:2608.06272v3.

The authors' own Lean 4 repository https://github.com/zoowirt/inverse-generator-lean
(E. Lorist, M. Meyries and M. Veraar; built against Lean/Mathlib v4.33), cited in their paper as
the formalization of Theorem 1.1, already formalizes the finite-dimensional Theorem 1.1 together
with its ingredients Appendix A (Lemmas A.1–A.4), Proposition 2.1 and Lemma 2.2. The present
module is an independent formalization against Mathlib v4.36: it is written to interface with
the Hilbert direct sums `lp E 2` of `CogeneratorAndDiagonalPade` and with `circOp_theorem` in
`SmallKreissAndSimilarity`, and it adds the critical-parameter theorems
`toeplitz_critical_half_lower` and `toeplitz_critical_half_divergence` (the lower bound
`≥ H_k/16` at `θ = 1/2`, i.e. `α = 1`), which are not in the authors' repository.

Throughout, `a_r(θ) = θ(θ+1)⋯(θ+r-1)/r!` (`gb r θ`) and
`T_n(θ) = (I - R_n)^{-θ}` is the lower-triangular Toeplitz matrix with entries `a_{i-j}(θ)`
(`toepR`, `toepM`, `toep`).

Machine-checked:

* **Lemma A.1** (`gb_conv`, `gb_partial_sum`, `gb_partial_conv`): the convolution identity
  `∑_{s≤r} a_s(θ) a_{r-s}(η) = a_r(θ+η)`, the partial sums `∑_{s≤r} a_s(θ) = a_r(θ+1)` and the
  partial convolution `∑_{s≤q} a_{p+q-s}(θ) a_s(-θ) = p/(p+q) a_p(θ) a_q(1-θ)`.
* **Lemma A.2** (`gb_estimates`, with `rpow_le_gb`, `gb_le_three_halves`, `neg_gb_le`,
  `gb_nonpos`, `rpow_le_gb_of_one_le`, `gb_le_mul_rpow_of_one_le`): the two-sided bounds for
  `-1 < θ ≤ 0`, `0 < θ ≤ 1` (including the constant `3/2`) and `1 < θ < 2`.
* **Lemma A.3** (`norm_toep_le`, `norm_toep_neg_le`, `norm_toep_ge`): for `0 ≤ θ < 1`,
  `n^θ/2 ≤ ‖T_n(θ)‖ ≤ 2n^θ` and `‖T_n(-θ)‖ ≤ 2`; also `T_n(θ)T_n(η) = T_n(θ+η)` (`toep_mul`).
* **Lemma A.4** (`norm_toep_proj_toep_sub_le`): for `|θ| < 1/2`,
  `‖T_n(θ) Π_{n,k} T_n(-θ) - Π_{n,k}‖ ≤ 6|θ|/(1-4θ²)`, proved by a weighted Schur test
  (`schur_test`, `sum_split_bound`).
* **Proposition 2.1** (`toeplitz_basis`, collecting `norm_psp_le`, `norm_psp_le'`,
  `norm_mult_le_max`, `norm_mult_le_variation`, `norm_mult_alt`, `multD_mulVec_basisVec`):
  for `0 ≤ α < 1` and `n ≥ 1` the columns of
  `Smat n α = [[T(α/2), T(α/2)], [T(-α/2), -T(-α/2)]]` form a basis of `ℂ^{2n}` with
  `sup_k ‖P_{n,k}‖ ≤ 1 + 5α/(1-α) ≤ 5/(1-α)`,
  `‖Δ_ξ‖ ≤ min(4n^α max|ξ_j|, max|ξ_j| + 5α/(1-α) ∑|ξ_j - ξ_{j+1}|)` and
  `n^α/2 ≤ ‖Δ_±‖ ≤ 2n^α`. Along the way: `‖P_{n,k} - Q_{n,k}‖ ≤ 5α/(1-α)`
  (`norm_psp_sub_le`), where `Q_{n,k}` are the orthogonal projections of the case `α = 0`
  (`basisVec_zero`).
* **The critical parameter `θ = 1/2`** (`toeplitz_critical_half_lower`,
  `toeplitz_critical_half_divergence`): Lemma A.4 fails at `θ = 1/2`, i.e. at `α = 1` in
  Proposition 2.1. Not only does the bound `6|θ|/(1-4θ²)` blow up; the norms themselves are
  unbounded:
  `‖T_{2k}(1/2) Π_{2k,k} T_{2k}(-1/2) - Π_{2k,k}‖ ≥ H_k/16`, where `H_k` is the `k`-th harmonic
  number (so the growth is at least `(log k)/16`).

Conventions: basis vectors are indexed by `Fin n ⊕ Fin n`, with `Sum.inl j` and `Sum.inr j` in
positions `2j` and `2j+1` of the ordering (counted from `0`, function `pos`), so the paper's
`z_{2j-1}, z_{2j}` correspond to `Sum.inl j, Sum.inr j` and `ξ_j` to `ξ (j-1)`. The matrix
`Smat` is `√2` times the paper's `S_n`; the projections and multipliers do not depend on this
normalization. All constants agree with the paper.
-/

open Finset Real

namespace OperatorTheoryNotes.ToeplitzBasisConstruction

/-! ## Generalized binomial coefficients -/

/-- The generalized binomial coefficient `a_r(θ) = θ(θ+1)⋯(θ+r-1)/r!`. -/
noncomputable def gb : ℕ → ℝ → ℝ
  | 0, _ => 1
  | r + 1, θ => gb r θ * (θ + r) / (r + 1)

@[simp] theorem gb_zero (θ : ℝ) : gb 0 θ = 1 := rfl

theorem gb_succ (r : ℕ) (θ : ℝ) : gb (r + 1) θ = gb r θ * (θ + r) / (r + 1) := rfl

theorem gb_succ_mul (r : ℕ) (θ : ℝ) : ((r : ℝ) + 1) * gb (r + 1) θ = (θ + r) * gb r θ := by
  rw [gb_succ]; field_simp

theorem gb_one_param (r : ℕ) : gb r 1 = 1 := by
  induction r with
  | zero => rfl
  | succ r ih => rw [gb_succ, ih]; field_simp; ring

theorem gb_zero_param (r : ℕ) : gb (r + 1) 0 = 0 := by
  induction r with
  | zero => simp [gb_succ]
  | succ r ih => rw [gb_succ, ih]; simp

/-- Convolution identity (antidiagonal form). -/
theorem gb_conv_antidiagonal (θ η : ℝ) (r : ℕ) :
    ∑ p ∈ antidiagonal r, gb p.1 θ * gb p.2 η = gb r (θ + η) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have key : ((r : ℝ) + 1) * ∑ p ∈ antidiagonal (r + 1), gb p.1 θ * gb p.2 η
        = (θ + η + r) * ∑ p ∈ antidiagonal r, gb p.1 θ * gb p.2 η := by
      have hsplit : ∀ p ∈ antidiagonal (r + 1),
          ((r : ℝ) + 1) * (gb p.1 θ * gb p.2 η)
            = (p.1 : ℝ) * gb p.1 θ * gb p.2 η + gb p.1 θ * ((p.2 : ℝ) * gb p.2 η) := by
        intro p hp
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
        have : (p.1 : ℝ) + p.2 = r + 1 := by exact_mod_cast hp
        linear_combination (gb p.1 θ * gb p.2 η) * this.symm
      rw [mul_sum, sum_congr rfl hsplit, sum_add_distrib]
      rw [Nat.sum_antidiagonal_succ (f := fun p => (p.1 : ℝ) * gb p.1 θ * gb p.2 η),
        Nat.sum_antidiagonal_succ' (f := fun p => gb p.1 θ * ((p.2 : ℝ) * gb p.2 η))]
      simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add]
      have h1 : ∀ p ∈ antidiagonal r, ((p.1 + 1 : ℕ) : ℝ) * gb (p.1 + 1) θ * gb p.2 η
          = (θ + p.1) * gb p.1 θ * gb p.2 η := by
        intro p _; push_cast; rw [gb_succ_mul]
      have h2 : ∀ p ∈ antidiagonal r, gb p.1 θ * (((p.2 + 1 : ℕ) : ℝ) * gb (p.2 + 1) η)
          = gb p.1 θ * ((η + p.2) * gb p.2 η) := by
        intro p _; push_cast; rw [gb_succ_mul]
      rw [sum_congr rfl h1, sum_congr rfl h2, ← sum_add_distrib, mul_sum]
      refine sum_congr rfl fun p hp => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      have : (p.1 : ℝ) + p.2 = r := by exact_mod_cast hp
      linear_combination (gb p.1 θ * gb p.2 η) * this
    rw [ih] at key
    have hr : ((r : ℝ) + 1) ≠ 0 := by positivity
    rw [gb_succ]
    field_simp
    linear_combination key

/-- Convolution identity `∑_{s ≤ r} a_s(θ) a_{r-s}(η) = a_r(θ+η)` (Lemma A.1). -/
theorem gb_conv (θ η : ℝ) (r : ℕ) :
    ∑ s ∈ range (r + 1), gb s θ * gb (r - s) η = gb r (θ + η) := by
  rw [← gb_conv_antidiagonal, Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => gb i θ * gb j η)]

/-- Partial sums: `∑_{s ≤ r} a_s(θ) = a_r(θ+1)`. -/
theorem gb_partial_sum (θ : ℝ) (r : ℕ) : ∑ s ∈ range (r + 1), gb s θ = gb r (θ + 1) := by
  rw [← gb_conv θ 1 r]; simp [gb_one_param]

theorem gb_neg_succ (θ : ℝ) (q : ℕ) :
    ((q : ℝ) + 1) * gb (q + 1) (-θ) = -θ * gb q (1 - θ) := by
  induction q with
  | zero => simp [gb_succ]
  | succ q ih =>
    have h1 := gb_succ_mul (q + 1) (-θ)
    have h2 : ((q : ℝ) + 1) * gb (q + 1) (1 - θ) = (1 - θ + q) * gb q (1 - θ) := gb_succ_mul q _
    push_cast at h1 ⊢
    have hq : ((q : ℝ) + 1) ≠ 0 := by positivity
    have e1 : gb (q + 1) (-θ) = -θ * gb q (1 - θ) / (q + 1) := by
      field_simp; linear_combination ih
    have e2 : gb (q + 1) (1 - θ) = (1 - θ + q) * gb q (1 - θ) / (q + 1) := by
      field_simp; linear_combination h2
    rw [h1, e1, e2]; field_simp; ring

/-- Partial convolution identity (Lemma A.1). -/
theorem gb_partial_conv (θ : ℝ) (q : ℕ) : ∀ p : ℕ, 1 ≤ p →
    ∑ s ∈ range (q + 1), gb (p + q - s) θ * gb s (-θ)
      = (p : ℝ) / (p + q) * gb p θ * gb q (1 - θ) := by
  induction q with
  | zero =>
    intro p hp
    have : (p : ℝ) ≠ 0 := by positivity
    simp [this]
  | succ q ih =>
    intro p hp
    rw [sum_range_succ]
    have hre : ∑ s ∈ range (q + 1), gb (p + (q + 1) - s) θ * gb s (-θ)
        = ∑ s ∈ range (q + 1), gb ((p + 1) + q - s) θ * gb s (-θ) := by
      refine sum_congr rfl fun s _ => ?_
      congr 2; omega
    rw [hre, ih (p + 1) (by omega)]
    have hpq : p + (q + 1) - (q + 1) = p := by omega
    rw [hpq]
    have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
    have hq1 : ((q : ℝ) + 1) ≠ 0 := by positivity
    have hpq0 : (p : ℝ) + q + 1 ≠ 0 := by positivity
    have e1 : gb (q + 1) (-θ) = -θ * gb q (1 - θ) / (q + 1) := by
      field_simp; linear_combination gb_neg_succ θ q
    have e2 : gb (q + 1) (1 - θ) = (1 - θ + q) * gb q (1 - θ) / (q + 1) := by
      have := gb_succ_mul q (1 - θ); field_simp; linear_combination this
    have e3 : gb (p + 1) θ = (θ + p) * gb p θ / (p + 1) := by
      have := gb_succ_mul p θ; field_simp; linear_combination this
    rw [e1, e2, e3]
    push_cast
    field_simp
    ring

/-! ## Elementary inequalities -/

theorem bern_neg {s β : ℝ} (hs : -1 < s) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    1 - β * s ≤ (1 + s) ^ (-β) := by
  have hpos : 0 < 1 + s := by linarith
  have h1 : (1 + s) ^ β ≤ 1 + β * s := rpow_one_add_le_one_add_mul_self hs.le hβ0 hβ1
  have h2 : 0 < (1 + s) ^ β := rpow_pos_of_pos hpos _
  rw [rpow_neg hpos.le, ← one_div, le_div_iff₀ h2]
  rcases le_or_gt (1 - β * s) 0 with h | h
  · nlinarith
  · nlinarith [sq_nonneg (β * s)]

theorem split_rpow {c d : ℝ} (hc : 0 < c) (hd : 0 < d) (t : ℝ) : d ^ t = c ^ t * (d / c) ^ t := by
  rw [div_rpow hd.le hc.le]
  have : 0 < c ^ t := rpow_pos_of_pos hc t
  field_simp

theorem div_rpow_flip {c d : ℝ} (hc : 0 < c) (hd : 0 < d) (t : ℝ) : (d / c) ^ t = (c / d) ^ (-t) := by
  rw [rpow_neg (div_pos hc hd).le, ← inv_rpow (div_pos hc hd).le, inv_div]

theorem log_one_sub_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) : log (1 - x) ≤ -x - x ^ 2 / 2 := by
  have hs := hasSum_pow_div_log_of_abs_lt_one (x := x) (by rw [abs_of_nonneg h0]; exact h1)
  have := sum_le_hasSum (range 2) (fun i _ => by positivity) hs
  simp [sum_range_succ] at this
  linarith

theorem log_succ_div_le {c : ℝ} (hc : 0 < c) :
    log ((c + 1) / c) ≤ 1 / (2 * c) + 1 / (2 * (c + 1)) := by
  set y : ℝ := 1 / (2 * c + 1) with hy
  have hy0 : 0 < y := by positivity
  have hy1 : y < 1 := by rw [hy, div_lt_one (by positivity)]; linarith
  have hs := hasSum_log_sub_log_of_abs_lt_one (x := y) (by rw [abs_of_pos hy0]; exact hy1)
  have hy2 : y ^ 2 < 1 := by nlinarith
  have hg : HasSum (fun k : ℕ => 2 * y * (y ^ 2) ^ k) (2 * y * (1 - y ^ 2)⁻¹) :=
    (hasSum_geometric_of_lt_one (by positivity) hy2).mul_left (2 * y)
  have hle := hasSum_le (fun k => by
      show (2 : ℝ) * (1 / (2 * k + 1)) * y ^ (2 * k + 1) ≤ 2 * y * (y ^ 2) ^ k
      rw [← pow_mul, pow_succ]
      have hk : (1 : ℝ) / (2 * k + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; have : (0 : ℝ) ≤ k := k.cast_nonneg; linarith
      have : 0 ≤ y ^ (2 * k) * y := by positivity
      nlinarith) hs hg
  have hratio : (1 + y) / (1 - y) = (c + 1) / c := by
    rw [hy]; field_simp; ring
  rw [← log_div (by linarith) (by linarith), hratio] at hle
  calc log ((c + 1) / c) ≤ 2 * y * (1 - y ^ 2)⁻¹ := hle
    _ = 1 / (2 * c) + 1 / (2 * (c + 1)) := by
      have h1 : 1 - y ^ 2 = 4 * c * (c + 1) / (2 * c + 1) ^ 2 := by
        rw [hy]; field_simp; ring
      rw [h1, hy]
      have hc1 : (0 : ℝ) < c + 1 := by linarith
      field_simp
      ring

theorem one_add_mul_div_le_rpow {x t : ℝ} (hx : 0 < x) (ht : 0 ≤ t) :
    1 + t * (x / (1 + x)) ≤ (1 + x) ^ t := by
  rw [rpow_def_of_pos (by linarith)]
  have hl : x / (1 + x) ≤ log (1 + x) := by
    have := one_sub_inv_le_log_of_pos (x := 1 + x) (by linarith)
    have e : 1 - (1 + x)⁻¹ = x / (1 + x) := by field_simp; ring
    linarith
  have := add_one_le_exp (log (1 + x) * t)
  nlinarith

theorem exp_three_eighths_lt : exp (3 / 8) < 3 / 2 := by
  by_contra h
  push Not at h
  have h8 : (3 / 2 : ℝ) ^ 8 ≤ exp (3 / 8) ^ 8 := pow_le_pow_left₀ (by norm_num) h 8
  rw [← exp_nat_mul] at h8
  have h3 : exp ((8 : ℕ) * (3 / 8 : ℝ)) = exp 1 ^ 3 := by
    rw [← exp_nat_mul]; norm_num
  rw [h3] at h8
  have he := exp_one_lt_d9
  have he0 : 0 < exp 1 := exp_pos 1
  have : exp 1 ^ 3 < (2.7182818286 : ℝ) ^ 3 := pow_lt_pow_left₀ he he0.le (by norm_num)
  norm_num at h8 this
  linarith

/-! ## Two-sided estimates for the coefficients (Lemma A.2) -/

theorem gb_pos {θ : ℝ} (hθ : 0 < θ) (r : ℕ) : 0 < gb r θ := by
  induction r with
  | zero => simp
  | succ r ih => rw [gb_succ]; positivity

theorem gb_nonneg {θ : ℝ} (hθ : 0 ≤ θ) (r : ℕ) : 0 ≤ gb r θ := by
  induction r with
  | zero => simp
  | succ r ih => rw [gb_succ]; positivity

private theorem cast_succ_add_one (r : ℕ) : ((r + 1 : ℕ) : ℝ) + 1 = (r : ℝ) + 2 := by
  push_cast; ring

/-- Upper bound `a_r(θ) ≤ (r+1)^{θ-1}` for `0 ≤ θ ≤ 1`. -/
theorem gb_le_rpow {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (r : ℕ) :
    gb r θ ≤ ((r : ℝ) + 1) ^ (θ - 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hr : (0 : ℝ) < r + 1 := by positivity
    rw [gb_succ, cast_succ_add_one, split_rpow hr (by positivity : (0 : ℝ) < r + 2)]
    have hb : (θ + r) / (r + 1) ≤ (((r : ℝ) + 2) / (r + 1)) ^ (θ - 1) := by
      have e1 : ((r : ℝ) + 2) / (r + 1) = 1 + 1 / (r + 1) := by field_simp; ring
      have e2 : θ - 1 = -(1 - θ) := by ring
      rw [e1, e2]
      have := bern_neg (s := 1 / ((r : ℝ) + 1)) (β := 1 - θ)
        (by have : (0 : ℝ) < 1 / ((r : ℝ) + 1) := by positivity
            linarith) (by linarith)
        (by linarith)
      have e3 : 1 - (1 - θ) * (1 / ((r : ℝ) + 1)) = (θ + r) / (r + 1) := by field_simp; ring
      linarith
    have hq : 0 ≤ (θ + r) / (r + 1) := by positivity
    calc gb r θ * (θ + r) / (r + 1) = gb r θ * ((θ + r) / (r + 1)) := by ring
      _ ≤ ((r : ℝ) + 1) ^ (θ - 1) * ((((r : ℝ) + 2) / (r + 1)) ^ (θ - 1)) :=
        mul_le_mul ih hb hq (rpow_pos_of_pos hr _).le

/-- Lower bound `θ r^{θ-1} ≤ a_r(θ)` for `0 < θ ≤ 1`, `r ≥ 1` (index shifted by one). -/
theorem rpow_le_gb {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1) (r : ℕ) :
    θ * ((r : ℝ) + 1) ^ (θ - 1) ≤ gb (r + 1) θ := by
  induction r with
  | zero => simp [gb_succ]
  | succ r ih =>
    have hr : (0 : ℝ) < r + 1 := by positivity
    rw [gb_succ (r + 1), cast_succ_add_one, split_rpow hr (by positivity : (0 : ℝ) < r + 2)]
    have hb : (((r : ℝ) + 2) / (r + 1)) ^ (θ - 1) ≤ (θ + (r + 1 : ℕ)) / ((r : ℝ) + 2) := by
      rw [div_rpow_flip hr (by positivity)]
      have e1 : ((r : ℝ) + 1) / (r + 2) = 1 + (-(1 / (r + 2))) := by field_simp; ring
      rw [e1, neg_sub]
      have := rpow_one_add_le_one_add_mul_self (s := -(1 / ((r : ℝ) + 2))) (p := 1 - θ)
        (by have : 1 / ((r : ℝ) + 2) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
            linarith) (by linarith) (by linarith)
      have e3 : 1 + (1 - θ) * -(1 / ((r : ℝ) + 2)) = (θ + (r + 1 : ℕ)) / ((r : ℝ) + 2) := by
        push_cast; field_simp; ring
      linarith
    have hpos : 0 ≤ θ * ((r : ℝ) + 1) ^ (θ - 1) := by positivity
    calc θ * (((r : ℝ) + 1) ^ (θ - 1) * (((r : ℝ) + 2) / (r + 1)) ^ (θ - 1))
        = (θ * ((r : ℝ) + 1) ^ (θ - 1)) * (((r : ℝ) + 2) / (r + 1)) ^ (θ - 1) := by ring
      _ ≤ gb (r + 1) θ * ((θ + (r + 1 : ℕ)) / ((r : ℝ) + 2)) :=
        mul_le_mul ih hb (by positivity) (gb_pos h0 _).le
      _ = gb (r + 1) θ * (θ + (r + 1 : ℕ)) / ((r : ℝ) + 2) := by ring

/-- Lower bound `(r+1)^{θ-1} ≤ a_r(θ)` for `1 ≤ θ ≤ 2`. -/
theorem rpow_le_gb_of_one_le {θ : ℝ} (h0 : 1 ≤ θ) (h1 : θ ≤ 2) (r : ℕ) :
    ((r : ℝ) + 1) ^ (θ - 1) ≤ gb r θ := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hr : (0 : ℝ) < r + 1 := by positivity
    rw [gb_succ, cast_succ_add_one, split_rpow hr (by positivity : (0 : ℝ) < r + 2)]
    have hb : (((r : ℝ) + 2) / (r + 1)) ^ (θ - 1) ≤ (θ + r) / (r + 1) := by
      have e1 : ((r : ℝ) + 2) / (r + 1) = 1 + 1 / (r + 1) := by field_simp; ring
      rw [e1]
      have := rpow_one_add_le_one_add_mul_self (s := 1 / ((r : ℝ) + 1)) (p := θ - 1)
        (by have : 0 ≤ 1 / ((r : ℝ) + 1) := by positivity
            linarith) (by linarith) (by linarith)
      have e3 : 1 + (θ - 1) * (1 / ((r : ℝ) + 1)) = (θ + r) / (r + 1) := by field_simp; ring
      linarith
    calc ((r : ℝ) + 1) ^ (θ - 1) * (((r : ℝ) + 2) / (r + 1)) ^ (θ - 1)
        ≤ gb r θ * ((θ + r) / (r + 1)) :=
          mul_le_mul ih hb (by positivity) (gb_nonneg (by linarith) _)
      _ = gb r θ * (θ + r) / (r + 1) := by ring

/-- Upper bound `a_r(θ) ≤ θ r^{θ-1}` for `1 ≤ θ`, `r ≥ 1` (index shifted by one). -/
theorem gb_le_mul_rpow_of_one_le {θ : ℝ} (h0 : 1 ≤ θ) (r : ℕ) :
    gb (r + 1) θ ≤ θ * ((r : ℝ) + 1) ^ (θ - 1) := by
  induction r with
  | zero => simp [gb_succ]
  | succ r ih =>
    have hr : (0 : ℝ) < r + 1 := by positivity
    rw [gb_succ (r + 1), cast_succ_add_one, split_rpow hr (by positivity : (0 : ℝ) < r + 2)]
    have hb : (θ + (r + 1 : ℕ)) / ((r : ℝ) + 2) ≤ (((r : ℝ) + 2) / (r + 1)) ^ (θ - 1) := by
      have e1 : ((r : ℝ) + 2) / (r + 1) = 1 + 1 / (r + 1) := by field_simp; ring
      rw [e1]
      have := one_add_mul_div_le_rpow (x := 1 / ((r : ℝ) + 1)) (t := θ - 1) (by positivity)
        (by linarith)
      have e3 : 1 + (θ - 1) * (1 / ((r : ℝ) + 1) / (1 + 1 / (r + 1)))
          = (θ + (r + 1 : ℕ)) / ((r : ℝ) + 2) := by
        push_cast; field_simp; ring
      linarith
    have hq : 0 ≤ (θ + (r + 1 : ℕ)) / ((r : ℝ) + 2) := by
      have : (0 : ℝ) ≤ θ := by linarith
      positivity
    calc gb (r + 1) θ * (θ + (r + 1 : ℕ)) / ((r : ℝ) + 2)
        = gb (r + 1) θ * ((θ + (r + 1 : ℕ)) / ((r : ℝ) + 2)) := by ring
      _ ≤ (θ * ((r : ℝ) + 1) ^ (θ - 1)) * (((r : ℝ) + 2) / (r + 1)) ^ (θ - 1) :=
        mul_le_mul ih hb hq (by positivity)
      _ = θ * (((r : ℝ) + 1) ^ (θ - 1) * (((r : ℝ) + 2) / (r + 1)) ^ (θ - 1)) := by ring

/-- Sign of `a_r(θ)` for `-1 < θ ≤ 0`, `r ≥ 1` (index shifted by one). -/
theorem gb_nonpos {θ : ℝ} (h0 : -1 < θ) (h1 : θ ≤ 0) (r : ℕ) : gb (r + 1) θ ≤ 0 := by
  induction r with
  | zero => simpa [gb_succ] using h1
  | succ r ih =>
    rw [gb_succ (r + 1)]
    have : 0 ≤ θ + (r + 1 : ℕ) := by push_cast; have := r.cast_nonneg (α := ℝ); linarith
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg ih this) (by positivity)

/-- Bound `-a_r(θ) ≤ |θ| r^{θ-1}` for `-1 < θ ≤ 0`, `r ≥ 1` (index shifted by one). -/
theorem neg_gb_le {θ : ℝ} (h0 : -1 < θ) (h1 : θ ≤ 0) (r : ℕ) :
    -gb (r + 1) θ ≤ -θ * ((r : ℝ) + 1) ^ (θ - 1) := by
  induction r with
  | zero => simp [gb_succ]
  | succ r ih =>
    have hr : (0 : ℝ) < r + 1 := by positivity
    rw [gb_succ (r + 1), cast_succ_add_one, split_rpow hr (by positivity : (0 : ℝ) < r + 2)]
    have hb : (θ + (r + 1 : ℕ)) / ((r : ℝ) + 2) ≤ (((r : ℝ) + 2) / (r + 1)) ^ (θ - 1) := by
      have hd : (0 : ℝ) < ((r : ℝ) + 2) / (r + 1) := by positivity
      rw [rpow_sub hd, rpow_one]
      have e1 : ((r : ℝ) + 2) / (r + 1) = 1 + 1 / (r + 1) := by field_simp; ring
      have hθ : θ = -(-θ) := by ring
      have := bern_neg (s := 1 / ((r : ℝ) + 1)) (β := -θ)
        (by have : (0 : ℝ) < 1 / ((r : ℝ) + 1) := by positivity
            linarith) (by linarith)
        (by linarith)
      rw [← hθ, ← e1] at this
      rw [le_div_iff₀ hd]
      have e3 : (θ + (r + 1 : ℕ)) / ((r : ℝ) + 2) * (((r : ℝ) + 2) / (r + 1))
          = 1 - -θ * (1 / ((r : ℝ) + 1)) := by
        push_cast; field_simp; ring
      linarith
    have hq : 0 ≤ (θ + (r + 1 : ℕ)) / ((r : ℝ) + 2) := by
      have : 0 ≤ θ + (r + 1 : ℕ) := by push_cast; have := r.cast_nonneg (α := ℝ); linarith
      positivity
    calc -(gb (r + 1) θ * (θ + (r + 1 : ℕ)) / ((r : ℝ) + 2))
        = (-gb (r + 1) θ) * ((θ + (r + 1 : ℕ)) / ((r : ℝ) + 2)) := by ring
      _ ≤ (-θ * ((r : ℝ) + 1) ^ (θ - 1)) * (((r : ℝ) + 2) / (r + 1)) ^ (θ - 1) :=
        mul_le_mul ih hb hq (by have : 0 ≤ -θ := by linarith
                                positivity)
      _ = -θ * (((r : ℝ) + 1) ^ (θ - 1) * (((r : ℝ) + 2) / (r + 1)) ^ (θ - 1)) := by ring

/-- The refined upper bound used for `a_r(θ) ≤ (3/2) θ r^{θ-1}`, at index `r + 2`;
here `β = 1 - θ`. -/
theorem gb_le_refined {θ β : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1) (hβ : β = 1 - θ) (r : ℕ) :
    gb (r + 2) θ ≤ θ * ((r : ℝ) + 2) ^ (θ - 1) *
      exp (β / 2 - β ^ 2 / 8 - β / (2 * ((r : ℝ) + 2))) := by
  have hβ0 : 0 ≤ β := by linarith
  have hβ1 : β < 1 := by linarith
  have hθ1 : θ - 1 = -β := by rw [hβ]; ring
  induction r with
  | zero =>
    have hg : gb 2 θ = θ * (1 - β / 2) := by
      rw [gb_succ, gb_succ, hβ]; simp; ring
    rw [hg]
    simp only [Nat.cast_zero, zero_add]
    have h2 : (2 : ℝ) ^ (θ - 1) = exp (-β * log 2) := by
      rw [rpow_def_of_pos (by norm_num), hθ1]; ring_nf
    rw [h2, mul_assoc, ← exp_add]
    have hl := log_one_sub_le (x := β / 2) (by positivity) (by linarith)
    have hlog2 : log 2 < 3 / 4 := by have := log_two_lt_d9; linarith
    have hmono : log (1 - β / 2) ≤ -β * log 2 + (β / 2 - β ^ 2 / 8 - β / (2 * 2)) := by
      nlinarith
    have hpos : 0 < 1 - β / 2 := by linarith
    have := exp_le_exp.mpr hmono
    rw [exp_log hpos] at this
    exact mul_le_mul_of_nonneg_left this h0.le
  | succ r ih =>
    have hr : (0 : ℝ) < r + 2 := by positivity
    have hgs : gb (r + 1 + 2) θ = gb (r + 2) θ * (1 - β / ((r : ℝ) + 3)) := by
      rw [show r + 1 + 2 = (r + 2) + 1 by ring, gb_succ, hβ]; push_cast; field_simp; ring
    rw [hgs]
    have hc : ((r + 1 : ℕ) : ℝ) + 2 = (r : ℝ) + 3 := by push_cast; ring
    rw [hc, split_rpow hr (by positivity : (0 : ℝ) < r + 3)]
    have hstep : 1 - β / ((r : ℝ) + 3) ≤ (((r : ℝ) + 3) / (r + 2)) ^ (θ - 1) *
        exp (β / (2 * ((r : ℝ) + 2)) - β / (2 * ((r : ℝ) + 3))) := by
      have hd : (0 : ℝ) < ((r : ℝ) + 3) / (r + 2) := by positivity
      rw [rpow_def_of_pos hd, ← exp_add, hθ1]
      have hlog := log_succ_div_le (c := (r : ℝ) + 2) hr
      have e : ((r : ℝ) + 2 + 1) = r + 3 := by ring
      rw [e] at hlog
      have hk : log (((r : ℝ) + 3) / (r + 2)) * β ≤
          β * (1 / (2 * ((r : ℝ) + 2)) + 1 / (2 * ((r : ℝ) + 3))) := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left hlog hβ0
      have e4 : β * (1 / (2 * ((r : ℝ) + 2)) + 1 / (2 * ((r : ℝ) + 3)))
          = β / (2 * ((r : ℝ) + 2)) + β / (2 * ((r : ℝ) + 3)) := by ring
      have hb3 : β / ((r : ℝ) + 3) = 2 * (β / (2 * ((r : ℝ) + 3))) := by field_simp
      have h3 : -(β / ((r : ℝ) + 3)) ≤ log (((r : ℝ) + 3) / (r + 2)) * -β
          + (β / (2 * ((r : ℝ) + 2)) - β / (2 * ((r : ℝ) + 3))) := by
        have : log (((r : ℝ) + 3) / (r + 2)) * -β = -(log (((r : ℝ) + 3) / (r + 2)) * β) := by
          ring
        rw [this]; linarith
      have := add_one_le_exp (-(β / ((r : ℝ) + 3)))
      linarith [exp_le_exp.mpr h3]
    have hq : 0 ≤ 1 - β / ((r : ℝ) + 3) := by
      have : β / ((r : ℝ) + 3) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      linarith
    have hexp : exp (β / 2 - β ^ 2 / 8 - β / (2 * ((r : ℝ) + 2))) *
        exp (β / (2 * ((r : ℝ) + 2)) - β / (2 * ((r : ℝ) + 3)))
        = exp (β / 2 - β ^ 2 / 8 - β / (2 * ((r : ℝ) + 3))) := by
      rw [← exp_add]; congr 1; ring
    have hA : 0 ≤ gb (r + 2) θ := gb_nonneg h0.le _
    generalize gb (r + 2) θ = A at ih hA ⊢
    generalize ((r : ℝ) + 2) ^ (θ - 1) = P at ih ⊢
    generalize (((r : ℝ) + 3) / (r + 2)) ^ (θ - 1) = Q at hstep ⊢
    generalize exp (β / 2 - β ^ 2 / 8 - β / (2 * ((r : ℝ) + 2))) = X at ih hexp ⊢
    generalize exp (β / (2 * ((r : ℝ) + 2)) - β / (2 * ((r : ℝ) + 3))) = Y at hstep hexp ⊢
    generalize 1 - β / ((r : ℝ) + 3) = Z at hstep hq ⊢
    rw [← hexp]
    have hY : 0 ≤ Q * Y := le_trans hq hstep
    calc A * Z ≤ (θ * P * X) * (Q * Y) := mul_le_mul ih hstep hq (le_trans hA ih)
      _ = θ * (P * Q) * (X * Y) := by ring

/-- Upper bound `a_r(θ) ≤ (3/2) θ r^{θ-1}` for `0 < θ ≤ 1`, `r ≥ 1` (index shifted by one). -/
theorem gb_le_three_halves {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1) (r : ℕ) :
    gb (r + 1) θ ≤ 3 / 2 * θ * ((r : ℝ) + 1) ^ (θ - 1) := by
  rcases r with _ | r
  · simp [gb_succ]; linarith
  · have h := gb_le_refined h0 h1 rfl r
    have hc : ((r + 1 : ℕ) : ℝ) + 1 = (r : ℝ) + 2 := by push_cast; ring
    rw [hc]
    have hb : exp ((1 - θ) / 2 - (1 - θ) ^ 2 / 8 - (1 - θ) / (2 * ((r : ℝ) + 2))) ≤ 3 / 2 := by
      have : (1 - θ) / 2 - (1 - θ) ^ 2 / 8 - (1 - θ) / (2 * ((r : ℝ) + 2)) ≤ 3 / 8 := by
        have : 0 ≤ (1 - θ) / (2 * ((r : ℝ) + 2)) := by
          have : 0 ≤ 1 - θ := by linarith
          positivity
        nlinarith
      exact (exp_le_exp.mpr this).trans exp_three_eighths_lt.le
    have hp : 0 ≤ θ * ((r : ℝ) + 2) ^ (θ - 1) := by positivity
    calc gb (r + 1 + 1) θ ≤ _ := h
      _ ≤ θ * ((r : ℝ) + 2) ^ (θ - 1) * (3 / 2) := mul_le_mul_of_nonneg_left hb hp
      _ = 3 / 2 * θ * ((r : ℝ) + 2) ^ (θ - 1) := by ring

/-- **Lemma A.2** of Lorist–Meyries–Veraar, in the form used below: for `r ≥ 1`,
* `0 ≤ -a_r(θ) ≤ |θ| r^{θ-1}` when `-1 < θ ≤ 0`;
* `θ r^{θ-1} ≤ a_r(θ) ≤ min{(3/2) θ r^{θ-1}, (r+1)^{θ-1}}` when `0 < θ ≤ 1`;
* `(r+1)^{θ-1} ≤ a_r(θ) ≤ θ r^{θ-1}` when `1 < θ < 2`. -/
theorem gb_estimates (r : ℕ) (hr : 1 ≤ r) (θ : ℝ) :
    ((-1 < θ ∧ θ ≤ 0) → 0 ≤ -gb r θ ∧ -gb r θ ≤ |θ| * (r : ℝ) ^ (θ - 1)) ∧
    ((0 < θ ∧ θ ≤ 1) → θ * (r : ℝ) ^ (θ - 1) ≤ gb r θ ∧
        gb r θ ≤ 3 / 2 * θ * (r : ℝ) ^ (θ - 1) ∧ gb r θ ≤ ((r : ℝ) + 1) ^ (θ - 1)) ∧
    ((1 < θ ∧ θ < 2) → ((r : ℝ) + 1) ^ (θ - 1) ≤ gb r θ ∧ gb r θ ≤ θ * (r : ℝ) ^ (θ - 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  have hc : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
  rw [hc]
  refine ⟨fun ⟨a, b⟩ => ⟨by linarith [gb_nonpos a b m], ?_⟩, fun ⟨a, b⟩ => ⟨rpow_le_gb a b m,
    gb_le_three_halves a b m, ?_⟩, fun ⟨a, b⟩ => ⟨?_, gb_le_mul_rpow_of_one_le a.le m⟩⟩
  · rw [abs_of_nonpos b]; exact neg_gb_le a b m
  · have := gb_le_rpow a.le b (m + 1); rwa [hc] at this
  · have := rpow_le_gb_of_one_le a.le b.le (m + 1); rwa [hc] at this

/-! ## The Schur test -/

section Schur

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Schur test** for a matrix acting on `EuclideanSpace ℂ ι`: positive weights `u, v` with
`∑_j |K_{ij}| v_j ≤ C u_i` and `∑_i |K_{ij}| u_i ≤ C v_j` give `‖K‖ ≤ C`. -/
theorem schur_test (K : Matrix ι ι ℂ) (u v : ι → ℝ) (hv : ∀ j, 0 < v j)
    {C : ℝ} (hC : 0 ≤ C) (hrow : ∀ i, ∑ j, ‖K i j‖ * v j ≤ C * u i)
    (hcol : ∀ j, ∑ i, ‖K i j‖ * u i ≤ C * v j) :
    ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) K‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun x => ?_
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq]
  simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]
  set y : ι → ℝ := fun j => ‖x.ofLp j‖ with hy
  have hrowb : ∀ i, ‖∑ j, K i j * x.ofLp j‖ ^ 2 ≤ C * u i * ∑ j, ‖K i j‖ * y j ^ 2 / v j := by
    intro i
    have h1 : ‖∑ j, K i j * x.ofLp j‖ ≤ ∑ j, ‖K i j‖ * y j :=
      (norm_sum_le _ _).trans (le_of_eq (by simp [hy]))
    have h2 : (∑ j, ‖K i j‖ * y j) ^ 2 ≤ (∑ j, ‖K i j‖ * v j) * ∑ j, ‖K i j‖ * y j ^ 2 / v j := by
      refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun j _ => by
        have := hv j; positivity) (fun j _ => by have := hv j; positivity) (fun j _ => le_of_eq ?_)
      have := (hv j).ne'
      field_simp
    have h3 : 0 ≤ ∑ j, ‖K i j‖ * y j ^ 2 / v j :=
      sum_nonneg fun j _ => by have := hv j; positivity
    calc ‖∑ j, K i j * x.ofLp j‖ ^ 2 ≤ (∑ j, ‖K i j‖ * y j) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ _ := h2
      _ ≤ C * u i * ∑ j, ‖K i j‖ * y j ^ 2 / v j := mul_le_mul_of_nonneg_right (hrow i) h3
  calc ∑ i, ‖∑ j, K i j * x.ofLp j‖ ^ 2
      ≤ ∑ i, C * u i * ∑ j, ‖K i j‖ * y j ^ 2 / v j := sum_le_sum fun i _ => hrowb i
    _ = C * ∑ j, (y j ^ 2 / v j) * ∑ i, ‖K i j‖ * u i := by
      rw [mul_sum]
      simp_rw [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
      ring
    _ ≤ C * ∑ j, (y j ^ 2 / v j) * (C * v j) := by
      gcongr with j
      · have := hv j; positivity
      · exact hcol j
    _ = C ^ 2 * ∑ j, ‖x.ofLp j‖ ^ 2 := by
      have hj : ∀ j, (y j ^ 2 / v j) * (C * v j) = C * ‖x.ofLp j‖ ^ 2 := fun j => by
        have := (hv j).ne'; simp only [hy]; field_simp
      simp_rw [hj, ← mul_sum]; ring

end Schur

/-! ## Reindexing sums over `Fin n` -/

theorem sum_fin_ite {M : Type*} [AddCommMonoid M] (n a b : ℕ) (hb : b < n) (g : ℕ → M) :
    ∑ m : Fin n, (if a ≤ (m : ℕ) ∧ (m : ℕ) ≤ b then g m else 0)
      = ∑ s ∈ range (b + 1 - a), g (a + s) := by
  rw [Fin.sum_univ_eq_sum_range (fun m => if a ≤ m ∧ m ≤ b then g m else 0) n, ← sum_filter]
  have : (range n).filter (fun m => a ≤ m ∧ m ≤ b) = Ico a (b + 1) := by
    ext m; simp only [mem_filter, mem_range, mem_Ico]; omega
  rw [this, sum_Ico_eq_sum_range]

/-! ## The lower-triangular Toeplitz matrices `T_n(θ)` -/

open Matrix

/-- Real lower-triangular Toeplitz matrix with entries `a_{i-j}(θ)` for `j ≤ i`. -/
noncomputable def toepR (n : ℕ) (θ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if (j : ℕ) ≤ i then gb (i - j) θ else 0

/-- The complex matrix `T_n(θ) = (I - R_n)^{-θ}`. -/
noncomputable def toepM (n : ℕ) (θ : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Complex.ofRealHom.mapMatrix (toepR n θ)

/-- `T_n(θ)` as an operator on `EuclideanSpace ℂ (Fin n)`. -/
noncomputable def toep (n : ℕ) (θ : ℝ) :
    EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) :=
  Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (toepM n θ)

theorem toepR_mul (n : ℕ) (θ η : ℝ) : toepR n θ * toepR n η = toepR n (θ + η) := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [toepR]
  have h : ∀ m : Fin n, (if (m : ℕ) ≤ i then gb (i - m) θ else 0) *
      (if (j : ℕ) ≤ m then gb (m - j) η else 0)
      = if (j : ℕ) ≤ m ∧ (m : ℕ) ≤ i then gb (i - m) θ * gb (m - j) η else 0 := by
    intro m
    by_cases h1 : (m : ℕ) ≤ i <;> by_cases h2 : (j : ℕ) ≤ m <;> simp [h1, h2]
  simp_rw [h]
  rw [sum_fin_ite n j i i.isLt (fun m => gb (i - m) θ * gb (m - j) η)]
  split_ifs with hji
  · obtain ⟨r, hr⟩ : ∃ r, (i : ℕ) = j + r := ⟨i - j, by omega⟩
    rw [hr, show j + r + 1 - j = r + 1 by omega, show j + r - j = r by omega]
    have e : ∀ s ∈ range (r + 1), gb (j + r - (j + s)) θ * gb (j + s - j) η
        = gb s η * gb (r - s) θ := by
      intro s hs; rw [mem_range] at hs
      rw [show j + r - (j + s) = r - s by omega, show j + s - j = s by omega]; ring
    rw [sum_congr rfl e, gb_conv η θ r, add_comm]
  · rw [show (i : ℕ) + 1 - j = 0 by omega]; simp

theorem toepR_zero (n : ℕ) : toepR n 0 = 1 := by
  ext i j
  rw [Matrix.one_apply]
  simp only [toepR]
  by_cases h : i = j
  · subst h; simp
  · have hij : (i : ℕ) ≠ j := fun e => h (Fin.ext e)
    by_cases hji : (j : ℕ) ≤ i
    · obtain ⟨r, hr⟩ : ∃ r, (i : ℕ) - j = r + 1 := ⟨i - j - 1, by omega⟩
      simp [hji, hr, gb_zero_param, h]
    · simp [hji, h]

theorem toep_mul (n : ℕ) (θ η : ℝ) : toep n θ * toep n η = toep n (θ + η) := by
  simp only [toep, toepM, ← map_mul, toepR_mul]

theorem toep_zero (n : ℕ) : toep n 0 = 1 := by
  simp only [toep, toepM, toepR_zero, map_one]

theorem toep_mul_neg (n : ℕ) (θ : ℝ) : toep n θ * toep n (-θ) = 1 := by
  rw [toep_mul, add_neg_cancel, toep_zero]

theorem toep_neg_mul (n : ℕ) (θ : ℝ) : toep n (-θ) * toep n θ = 1 := by
  rw [toep_mul, neg_add_cancel, toep_zero]

theorem toepM_apply (n : ℕ) (θ : ℝ) (i j : Fin n) :
    toepM n θ i j = ((toepR n θ i j : ℝ) : ℂ) := rfl

theorem norm_toepM_apply (n : ℕ) (θ : ℝ) (i j : Fin n) :
    ‖toepM n θ i j‖ = if (j : ℕ) ≤ i then |gb (i - j) θ| else 0 := by
  rw [toepM_apply, Complex.norm_real, Real.norm_eq_abs, toepR]
  split_ifs <;> simp

/-- `‖T_n(θ)‖ ≤ ∑_{r<n} |a_r(θ)|`. -/
theorem norm_toep_le_sum (n : ℕ) (θ : ℝ) : ‖toep n θ‖ ≤ ∑ r ∈ range n, |gb r θ| := by
  have hS : 0 ≤ ∑ r ∈ range n, |gb r θ| := sum_nonneg fun _ _ => abs_nonneg _
  refine schur_test _ (fun _ => 1) (fun _ => 1) (fun _ => one_pos) hS
    (fun i => ?_) (fun j => ?_)
  · simp only [mul_one, norm_toepM_apply]
    have h : ∀ j : Fin n, (if (j : ℕ) ≤ i then |gb (i - j) θ| else 0)
        = if 0 ≤ (j : ℕ) ∧ (j : ℕ) ≤ i then |gb (i - j) θ| else 0 := by
      intro j; simp
    simp_rw [h]
    rw [sum_fin_ite n 0 i i.isLt (fun m => |gb (i - m) θ|), Nat.sub_zero]
    calc ∑ s ∈ range (i + 1), |gb (i - (0 + s)) θ| = ∑ s ∈ range (i + 1), |gb s θ| := by
          rw [← sum_range_reflect (fun s => |gb s θ|)]
          refine sum_congr rfl fun s hs => ?_
          rw [mem_range] at hs; congr 2; omega
      _ ≤ ∑ r ∈ range n, |gb r θ| := by
          have := i.isLt
          exact sum_le_sum_of_subset_of_nonneg (fun x hx => by
            simp only [mem_range] at hx ⊢; omega) fun _ _ _ => abs_nonneg _
  · simp only [mul_one, norm_toepM_apply]
    have h : ∀ i : Fin n, (if (j : ℕ) ≤ i then |gb (i - j) θ| else 0)
        = if (j : ℕ) ≤ i ∧ (i : ℕ) ≤ n - 1 then |gb (i - j) θ| else 0 := by
      intro i; have := i.isLt; by_cases h : (j : ℕ) ≤ i <;> simp [h] <;> omega
    simp_rw [h]
    rw [sum_fin_ite n j (n - 1) (by have := j.isLt; omega) (fun m => |gb (m - j) θ|)]
    calc ∑ s ∈ range (n - 1 + 1 - j), |gb (j + s - j) θ| = ∑ s ∈ range (n - 1 + 1 - j), |gb s θ| := by
          refine sum_congr rfl fun s _ => ?_; congr 2; omega
      _ ≤ ∑ r ∈ range n, |gb r θ| := by
          have := j.isLt
          exact sum_le_sum_of_subset_of_nonneg (fun x hx => by
            simp only [mem_range] at hx ⊢; omega) fun _ _ _ => abs_nonneg _

/-- Lower power-sum bound `∑_{i<n} (i+1)^c ≥ n^{c+1}/(c+1)` for `c ≥ 0`. -/
theorem sum_rpow_ge (c : ℝ) (hc : 0 ≤ c) (n : ℕ) :
    (n : ℝ) ^ (c + 1) / (c + 1) ≤ ∑ i ∈ range n, ((i : ℝ) + 1) ^ c := by
  induction n with
  | zero => simp [zero_rpow (by linarith : c + 1 ≠ 0)]
  | succ n ih =>
    rw [sum_range_succ]
    have hstep : ((n + 1 : ℕ) : ℝ) ^ (c + 1) - (n : ℝ) ^ (c + 1) ≤ (c + 1) * ((n : ℝ) + 1) ^ c := by
      push_cast
      have hn1 : (0 : ℝ) < n + 1 := by positivity
      have hpow : ((n : ℝ) + 1) ^ (c + 1) = ((n : ℝ) + 1) ^ c * ((n : ℝ) + 1) := by
        rw [rpow_add hn1, rpow_one]
      rcases Nat.eq_zero_or_pos n with h0 | hpos
      · subst h0; simp [zero_rpow (by linarith : c + 1 ≠ 0)]; nlinarith [rpow_nonneg hn1.le c]
      · have hnp : (0 : ℝ) < n := by exact_mod_cast hpos
        rw [split_rpow hn1 hnp (c + 1)]
        have e : (n : ℝ) / (n + 1) = 1 + (-(1 / ((n : ℝ) + 1))) := by field_simp; ring
        rw [e]
        have hb := one_add_mul_self_le_rpow_one_add (s := -(1 / ((n : ℝ) + 1))) (p := c + 1)
          (by have : 1 / ((n : ℝ) + 1) ≤ 1 := by rw [div_le_one hn1]; linarith
              linarith) (by linarith)
        have hP : 0 ≤ ((n : ℝ) + 1) ^ (c + 1) := rpow_nonneg hn1.le _
        have := mul_le_mul_of_nonneg_left hb hP
        have e2 : ((n : ℝ) + 1) ^ (c + 1) * (1 + (c + 1) * -(1 / ((n : ℝ) + 1)))
            = ((n : ℝ) + 1) ^ (c + 1) - (c + 1) * ((n : ℝ) + 1) ^ c := by
          rw [hpow]; field_simp; ring
        linarith
    have hc1 : (0 : ℝ) < c + 1 := by linarith
    rw [div_le_iff₀ hc1] at ih ⊢
    nlinarith

/-- **Lemma A.3**: for `0 ≤ θ < 1` and `n ≥ 1`, `‖T_n(θ)‖ ≤ 2 n^θ`. -/
theorem norm_toep_le (n : ℕ) (hn : 1 ≤ n) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 1) :
    ‖toep n θ‖ ≤ 2 * (n : ℝ) ^ θ := by
  refine (norm_toep_le_sum n θ).trans ?_
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have habs : ∑ r ∈ range (m + 1), |gb r θ| = gb m (θ + 1) := by
    rw [← gb_partial_sum]; exact sum_congr rfl fun r _ => abs_of_nonneg (gb_nonneg h0 r)
  rw [habs]
  rcases m with _ | m
  · simp
  · have h := gb_le_mul_rpow_of_one_le (θ := θ + 1) (by linarith) m
    rw [add_sub_cancel_right] at h
    have hb : ((m : ℝ) + 1) ^ θ ≤ ((m + 1 + 1 : ℕ) : ℝ) ^ θ :=
      rpow_le_rpow (by positivity) (by push_cast; linarith) h0
    have : 0 ≤ ((m : ℝ) + 1) ^ θ := by positivity
    nlinarith

/-- **Lemma A.3**: for `0 ≤ θ < 1`, `‖T_n(-θ)‖ ≤ 2`. -/
theorem norm_toep_neg_le (n : ℕ) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 1) : ‖toep n (-θ)‖ ≤ 2 := by
  refine (norm_toep_le_sum n (-θ)).trans ?_
  rcases n with _ | m
  · simp
  · rw [sum_range_succ']
    have hneg : ∀ r ∈ range m, |gb (r + 1) (-θ)| = -gb (r + 1) (-θ) := fun r _ =>
      abs_of_nonpos (gb_nonpos (by linarith) (by linarith) r)
    rw [sum_congr rfl hneg, sum_neg_distrib]
    have hps := gb_partial_sum (-θ) m
    rw [sum_range_succ'] at hps
    have hnn : 0 ≤ gb m (-θ + 1) := gb_nonneg (by linarith) m
    simp at hps ⊢ <;> linarith

/-- **Lemma A.3**: for `0 ≤ θ < 1` and `n ≥ 1`, `‖T_n(θ)‖ ≥ n^θ / 2`. -/
theorem norm_toep_ge (n : ℕ) (hn : 1 ≤ n) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 1) :
    (n : ℝ) ^ θ / 2 ≤ ‖toep n θ‖ := by
  set one : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (fun _ => (1 : ℂ)) with hone
  have hval : ∀ i : Fin n, (toep n θ one).ofLp i = ((gb i (θ + 1) : ℝ) : ℂ) := by
    intro i
    simp only [toep, hone, Matrix.toEuclideanCLM_toLp, mulVec, dotProduct, mul_one, toepM_apply,
      toepR]
    rw [← gb_partial_sum]
    push_cast
    have h : ∀ j : Fin n, ((if (j : ℕ) ≤ i then gb (i - j) θ else 0 : ℝ) : ℂ)
        = if 0 ≤ (j : ℕ) ∧ (j : ℕ) ≤ i then ((gb (i - j) θ : ℝ) : ℂ) else 0 := by
      intro j; split_ifs <;> simp_all
    simp_rw [h]
    rw [sum_fin_ite n 0 i i.isLt (fun m => ((gb (i - m) θ : ℝ) : ℂ)), Nat.sub_zero]
    rw [← sum_range_reflect]
    refine sum_congr rfl fun s hs => ?_
    rw [mem_range] at hs; congr 3; omega
  have hnorm1 : ‖one‖ ^ 2 = n := by
    rw [EuclideanSpace.norm_sq_eq]; simp [hone]
  have hnormT : (n : ℝ) ^ (2 * θ + 1) / (2 * θ + 1) ≤ ‖toep n θ one‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp_rw [hval, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    calc (n : ℝ) ^ (2 * θ + 1) / (2 * θ + 1) ≤ ∑ i ∈ range n, ((i : ℝ) + 1) ^ (2 * θ) :=
          sum_rpow_ge (2 * θ) (by linarith) n
      _ ≤ ∑ i ∈ range n, gb i (θ + 1) ^ 2 := by
          refine sum_le_sum fun i _ => ?_
          have h := rpow_le_gb_of_one_le (θ := θ + 1) (by linarith) (by linarith) i
          rw [add_sub_cancel_right] at h
          have e : ((i : ℝ) + 1) ^ (2 * θ) = (((i : ℝ) + 1) ^ θ) ^ 2 := by
            rw [← rpow_natCast, ← rpow_mul (by positivity)]; ring_nf
          rw [e]
          exact pow_le_pow_left₀ (by positivity) h 2
      _ = ∑ i : Fin n, gb i (θ + 1) ^ 2 := (Fin.sum_univ_eq_sum_range (fun i => gb i (θ + 1) ^ 2) n).symm
  have hle : ‖toep n θ one‖ ≤ ‖toep n θ‖ * ‖one‖ := (toep n θ).le_opNorm one
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hsq : ‖toep n θ one‖ ^ 2 ≤ ‖toep n θ‖ ^ 2 * n := by
    rw [← hnorm1, ← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hsplit : (n : ℝ) ^ (2 * θ + 1) = ((n : ℝ) ^ θ) ^ 2 * n := by
    rw [rpow_add hnpos, rpow_one, ← rpow_natCast, ← rpow_mul hnpos.le]; ring_nf
  have hkey : ((n : ℝ) ^ θ) ^ 2 / 3 ≤ ‖toep n θ‖ ^ 2 := by
    have h3 : ((n : ℝ) ^ θ) ^ 2 * n / 3 ≤ ((n : ℝ) ^ θ) ^ 2 * n / (2 * θ + 1) := by
      apply div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
    have := hsplit ▸ hnormT
    have h4 : ((n : ℝ) ^ θ) ^ 2 * n / 3 ≤ ‖toep n θ‖ ^ 2 * n := by linarith
    have : ((n : ℝ) ^ θ) ^ 2 / 3 * n ≤ ‖toep n θ‖ ^ 2 * n := by
      rw [div_mul_eq_mul_div]; linarith
    exact le_of_mul_le_mul_right this hnpos
  have hp : 0 ≤ (n : ℝ) ^ θ := by positivity
  nlinarith [norm_nonneg (toep n θ)]

/-! ## Power sums -/

/-- `∑_{m<N} (m+1)^{-β} ≤ N^{1-β}/(1-β)` for `0 ≤ β < 1`. -/
theorem sum_rpow_neg_le (β : ℝ) (h0 : 0 ≤ β) (h1 : β < 1) (N : ℕ) :
    ∑ m ∈ range N, ((m : ℝ) + 1) ^ (-β) ≤ (N : ℝ) ^ (1 - β) / (1 - β) := by
  have hb : 0 < 1 - β := by linarith
  induction N with
  | zero => simp [zero_rpow hb.ne']
  | succ N ih =>
    rw [sum_range_succ]
    have hN1 : (0 : ℝ) < N + 1 := by positivity
    have hstep : (N : ℝ) ^ (1 - β) ≤ ((N : ℝ) + 1) ^ (1 - β) - (1 - β) * ((N : ℝ) + 1) ^ (-β) := by
      have hpow : ((N : ℝ) + 1) ^ (1 - β) = ((N : ℝ) + 1) ^ (-β) * ((N : ℝ) + 1) := by
        rw [show 1 - β = -β + 1 by ring, rpow_add hN1, rpow_one]
      rcases Nat.eq_zero_or_pos N with hz | hpos
      · subst hz; simp [zero_rpow hb.ne']; linarith
      · have hNp : (0 : ℝ) < N := by exact_mod_cast hpos
        rw [split_rpow hN1 hNp (1 - β)]
        have e : (N : ℝ) / (N + 1) = 1 + (-(1 / ((N : ℝ) + 1))) := by field_simp; ring
        rw [e]
        have hB := rpow_one_add_le_one_add_mul_self (s := -(1 / ((N : ℝ) + 1))) (p := 1 - β)
          (by have : 1 / ((N : ℝ) + 1) ≤ 1 := by rw [div_le_one hN1]; linarith
              linarith) hb.le (by linarith)
        have hP : 0 ≤ ((N : ℝ) + 1) ^ (1 - β) := rpow_nonneg hN1.le _
        have := mul_le_mul_of_nonneg_left hB hP
        have e2 : ((N : ℝ) + 1) ^ (1 - β) * (1 + (1 - β) * -(1 / ((N : ℝ) + 1)))
            = ((N : ℝ) + 1) ^ (1 - β) - (1 - β) * ((N : ℝ) + 1) ^ (-β) := by
          rw [hpow]; field_simp; ring
        linarith
    push_cast
    rw [le_div_iff₀ hb] at ih ⊢
    nlinarith

/-- Telescoping tail bound `∑_{m<L} (c+m+1)^{-1-β} ≤ (c^{-β} - (c+L)^{-β})/β`. -/
theorem sum_rpow_tail_le (β : ℝ) (h0 : 0 < β) (h1 : β ≤ 1) (c : ℕ) (hc : 1 ≤ c) (L : ℕ) :
    ∑ m ∈ range L, (((c + m : ℕ) : ℝ) + 1) ^ (-1 - β)
      ≤ ((c : ℝ) ^ (-β) - ((c + L : ℕ) : ℝ) ^ (-β)) / β := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_range_succ]
    set x : ℝ := ((c + L : ℕ) : ℝ) with hx
    have hx1 : (1 : ℝ) ≤ x := by rw [hx]; exact_mod_cast (by omega : 1 ≤ c + L)
    have hx0 : (0 : ℝ) < x := by linarith
    have hxs : ((c + (L + 1) : ℕ) : ℝ) = x + 1 := by rw [hx]; push_cast; ring
    rw [hxs]
    have hstep : (x + 1) ^ (-1 - β) ≤ (x ^ (-β) - (x + 1) ^ (-β)) / β := by
      rw [le_div_iff₀ h0]
      have hx10 : (0 : ℝ) < x + 1 := by linarith
      rw [split_rpow hx10 hx0 (-β)]
      have e : x / (x + 1) = 1 + (-(1 / (x + 1))) := by field_simp; ring
      rw [e]
      have hB := bern_neg (s := -(1 / (x + 1))) (β := β)
        (by have : 1 / (x + 1) < 1 := by rw [div_lt_one hx10]; linarith
            linarith) h0.le h1
      have hP : 0 ≤ (x + 1) ^ (-β) := rpow_nonneg hx10.le _
      have := mul_le_mul_of_nonneg_left hB hP
      have hpow : (x + 1) ^ (-1 - β) = (x + 1) ^ (-β) / (x + 1) := by
        rw [show -1 - β = -β - 1 by ring, rpow_sub_one hx10.ne']
      rw [hpow]
      have e2 : (x + 1) ^ (-β) * (1 - β * -(1 / (x + 1))) = (x + 1) ^ (-β) + β * ((x + 1) ^ (-β) / (x + 1)) := by
        field_simp; ring
      nlinarith
    have : (((c + L : ℕ) : ℝ) + 1) = x + 1 := by rw [hx]
    rw [this]
    have ih' : ∑ m ∈ range L, (((c + m : ℕ) : ℝ) + 1) ^ (-1 - β) ≤ ((c : ℝ) ^ (-β) - x ^ (-β)) / β := ih
    calc _ ≤ ((c : ℝ) ^ (-β) - x ^ (-β)) / β + (x ^ (-β) - (x + 1) ^ (-β)) / β := add_le_add ih' hstep
      _ = ((c : ℝ) ^ (-β) - (x + 1) ^ (-β)) / β := by field_simp; ring

/-- The two-scale estimate behind the Schur test of Lemma A.4:
`∑_{m<K} (m+1)^{-β}/(c+m) ≤ c^{-β} (1/(1-β) + 1/β)` for `c ≥ 1`, `0 < β < 1`. -/
theorem sum_split_bound (β : ℝ) (h0 : 0 < β) (h1 : β < 1) (c : ℕ) (hc : 1 ≤ c) (K : ℕ) :
    ∑ m ∈ range K, ((m : ℝ) + 1) ^ (-β) / ((c : ℝ) + m) ≤ (c : ℝ) ^ (-β) * (1 / (1 - β) + 1 / β) := by
  have hcpos : (0 : ℝ) < c := by exact_mod_cast hc
  set f : ℕ → ℝ := fun m => if m < c then ((m : ℝ) + 1) ^ (-β) / c else (((m : ℕ) : ℝ) + 1) ^ (-1 - β)
    with hf
  have hf0 : ∀ m, 0 ≤ f m := fun m => by simp only [hf]; split_ifs <;> positivity
  have hterm : ∀ m : ℕ, ((m : ℝ) + 1) ^ (-β) / ((c : ℝ) + m) ≤ f m := by
    intro m
    simp only [hf]
    have hm1 : (0 : ℝ) < m + 1 := by positivity
    have hm0 : (0 : ℝ) ≤ m := m.cast_nonneg
    split_ifs with hmc
    · exact div_le_div_of_nonneg_left (by positivity) hcpos (by linarith)
    · have hpow : ((m : ℝ) + 1) ^ (-1 - β) = ((m : ℝ) + 1) ^ (-β) / (m + 1) := by
        rw [show -1 - β = -β - 1 by ring, rpow_sub_one hm1.ne']
      rw [hpow]
      have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast hc
      exact div_le_div_of_nonneg_left (by positivity) hm1 (by linarith)
  set N := max K c with hN
  calc ∑ m ∈ range K, ((m : ℝ) + 1) ^ (-β) / ((c : ℝ) + m)
      ≤ ∑ m ∈ range K, f m := sum_le_sum fun m _ => hterm m
    _ ≤ ∑ m ∈ range N, f m := sum_le_sum_of_subset_of_nonneg
        (fun x hx => by simp only [mem_range] at hx ⊢; omega) fun m _ _ => hf0 m
    _ = ∑ m ∈ range c, f m + ∑ m ∈ Ico c N, f m := (sum_range_add_sum_Ico f (le_max_right _ _)).symm
    _ ≤ (c : ℝ) ^ (-β) / (1 - β) + (c : ℝ) ^ (-β) / β := by
      apply add_le_add
      · have e : ∑ m ∈ range c, f m = (∑ m ∈ range c, ((m : ℝ) + 1) ^ (-β)) / c := by
          rw [sum_div]
          refine sum_congr rfl fun m hm => ?_
          rw [mem_range] at hm; simp only [hf, if_pos hm]
        rw [e, div_le_iff₀ hcpos]
        have hP := sum_rpow_neg_le β h0.le h1 c
        have e2 : (c : ℝ) ^ (-β) / (1 - β) * c = (c : ℝ) ^ (1 - β) / (1 - β) := by
          rw [show 1 - β = -β + 1 by ring, rpow_add hcpos, rpow_one]; ring
        linarith
      · rw [sum_Ico_eq_sum_range]
        have e : ∑ k ∈ range (N - c), f (c + k)
            = ∑ m ∈ range (N - c), (((c + m : ℕ) : ℝ) + 1) ^ (-1 - β) := by
          refine sum_congr rfl fun m _ => ?_
          simp only [hf]; rw [if_neg (by omega)]
        rw [e]
        refine (sum_rpow_tail_le β h0 h1.le c hc (N - c)).trans ?_
        have : 0 ≤ ((c + (N - c) : ℕ) : ℝ) ^ (-β) := by positivity
        rw [div_le_div_iff_of_pos_right h0]; linarith
    _ = (c : ℝ) ^ (-β) * (1 / (1 - β) + 1 / β) := by ring

/-! ## Uniform perturbation of the prefix projections (Lemma A.4) -/

/-- Real diagonal matrix of the coordinate projection onto `span{e_1, …, e_k}`. -/
noncomputable def projR (n k : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  diagonal fun i => if (i : ℕ) < k then 1 else 0

/-- `Π_{n,k}` as an operator on `EuclideanSpace ℂ (Fin n)`. -/
noncomputable def proj (n k : ℕ) : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) :=
  Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (Complex.ofRealHom.mapMatrix (projR n k))

/-- The kernel `M_{p,j} = p/(p+q) a_p(θ) a_q(1-θ)` with `q = k - j`. -/
noncomputable def kerPQ (θ : ℝ) (p q : ℕ) : ℝ := (p : ℝ) / ((p : ℝ) + q) * gb p θ * gb q (1 - θ)

theorem perturbR_apply (n k : ℕ) (hk : 1 ≤ k) (θ : ℝ) (i j : Fin n) :
    (toepR n θ * projR n k * toepR n (-θ) - projR n k) i j
      = if k ≤ (i : ℕ) ∧ (j : ℕ) < k then kerPQ θ ((i : ℕ) + 1 - k) (k - 1 - j) else 0 := by
  have hmulD : ∀ m, (toepR n θ * projR n k) i m = toepR n θ i m * (if (m : ℕ) < k then 1 else 0) := by
    intro m; simp [projR, mul_diagonal]
  have hP : projR n k i j = if i = j then (if (i : ℕ) < k then 1 else 0) else 0 := by
    simp [projR, diagonal_apply]
  rw [Matrix.sub_apply, Matrix.mul_apply, hP]
  simp_rw [hmulD]
  by_cases hik : (i : ℕ) < k
  · have h1 : ∀ m : Fin n, toepR n θ i m * (if (m : ℕ) < k then 1 else 0) * toepR n (-θ) m j
        = toepR n θ i m * toepR n (-θ) m j := by
      intro m
      by_cases hm : (m : ℕ) < k
      · simp [hm]
      · have : toepR n θ i m = 0 := by simp only [toepR]; rw [if_neg (by omega)]
        simp [this]
    rw [sum_congr rfl fun m _ => h1 m, ← Matrix.mul_apply, toepR_mul, add_neg_cancel, toepR_zero,
      Matrix.one_apply, if_neg (show ¬ (k ≤ (i : ℕ) ∧ (j : ℕ) < k) by omega)]
    by_cases h : i = j
    · subst h; simp [hik]
    · simp [h]
  · push Not at hik
    have h1 : ∀ m : Fin n, toepR n θ i m * (if (m : ℕ) < k then 1 else 0) * toepR n (-θ) m j
        = if (j : ℕ) ≤ m ∧ (m : ℕ) ≤ k - 1 then gb (i - m) θ * gb (m - j) (-θ) else 0 := by
      intro m
      simp only [toepR]
      by_cases hm : (m : ℕ) < k
      · have hmi : (m : ℕ) ≤ i := by omega
        have hmk : (m : ℕ) ≤ k - 1 := by omega
        by_cases hjm : (j : ℕ) ≤ m
        · simp [hm, hmi, hjm, hmk]
        · simp [hm, hmi, hjm]
      · have : ¬ ((m : ℕ) ≤ k - 1) := by omega
        simp [hm, this]
    have hij : (if i = j then (if (i : ℕ) < k then (1 : ℝ) else 0) else 0) = 0 := by
      split_ifs <;> first | rfl | omega
    rw [hij, sub_zero, sum_congr rfl fun m _ => h1 m,
      sum_fin_ite n j (k - 1) (by have := i.isLt; omega) (fun m => gb (i - m) θ * gb (m - j) (-θ))]
    by_cases hjk : (j : ℕ) < k
    · rw [if_pos ⟨hik, hjk⟩]
      set q := k - 1 - (j : ℕ) with hq
      set p := (i : ℕ) + 1 - k with hp
      have hp1 : 1 ≤ p := by omega
      rw [show k - 1 + 1 - (j : ℕ) = q + 1 by omega]
      have e : ∀ s ∈ range (q + 1), gb (i - (j + s)) θ * gb (j + s - j) (-θ)
          = gb (p + q - s) θ * gb s (-θ) := by
        intro s hs; rw [mem_range] at hs
        rw [show (i : ℕ) - (j + s) = p + q - s by omega, show (j : ℕ) + s - j = s by omega]
      rw [sum_congr rfl e, gb_partial_conv θ q p hp1, kerPQ]
    · rw [if_neg (by omega), show k - 1 + 1 - (j : ℕ) = 0 by omega]; simp

/-- Estimate `|a_p(θ)| a_q(1-θ) ≤ (3/2)|θ| p^{θ-1} (q+1)^{-θ}` for `|θ| < 1/2`, `p ≥ 1`. -/
theorem gb_prod_bound {θ : ℝ} (h0 : -1 / 2 < θ) (h1 : θ < 1 / 2) (p q : ℕ) (hp : 1 ≤ p) :
    |gb p θ| * gb q (1 - θ) ≤ 3 / 2 * |θ| * (p : ℝ) ^ (θ - 1) * ((q : ℝ) + 1) ^ (-θ) := by
  obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
  have hcp : ((p' + 1 : ℕ) : ℝ) = (p' : ℝ) + 1 := by push_cast; ring
  rw [hcp]
  have hq0 : 0 ≤ gb q (1 - θ) := gb_nonneg (by linarith) q
  rcases lt_trichotomy θ 0 with hneg | hz | hpos
  · rw [abs_of_nonpos (gb_nonpos (by linarith) hneg.le p'), abs_of_neg hneg]
    have ha := neg_gb_le (by linarith) hneg.le p'
    have hb : gb q (1 - θ) ≤ 3 / 2 * ((q : ℝ) + 1) ^ (-θ) := by
      rcases q with _ | q'
      · simp; have := one_le_rpow (le_refl (1 : ℝ)) (by linarith : 0 ≤ -θ); linarith
      · have h := gb_le_mul_rpow_of_one_le (θ := 1 - θ) (by linarith) q'
        rw [show 1 - θ - 1 = -θ by ring] at h
        have hm : ((q' : ℝ) + 1) ^ (-θ) ≤ (((q' + 1 : ℕ) : ℝ) + 1) ^ (-θ) :=
          rpow_le_rpow (by positivity) (by push_cast; linarith) (by linarith)
        have : 0 ≤ ((q' : ℝ) + 1) ^ (-θ) := by positivity
        nlinarith
    have hA : 0 ≤ -θ * ((p' : ℝ) + 1) ^ (θ - 1) := by
      have : 0 ≤ -θ := by linarith
      positivity
    calc -gb (p' + 1) θ * gb q (1 - θ) ≤ (-θ * ((p' : ℝ) + 1) ^ (θ - 1)) *
          (3 / 2 * ((q : ℝ) + 1) ^ (-θ)) := mul_le_mul ha hb hq0 hA
      _ = 3 / 2 * -θ * ((p' : ℝ) + 1) ^ (θ - 1) * ((q : ℝ) + 1) ^ (-θ) := by ring
  · subst hz; simp [gb_zero_param]
  · rw [abs_of_nonneg (gb_pos hpos _).le, abs_of_pos hpos]
    have ha := gb_le_three_halves hpos (by linarith) p'
    have hb := gb_le_rpow (θ := 1 - θ) (by linarith) (by linarith) q
    rw [show 1 - θ - 1 = -θ by ring] at hb
    calc gb (p' + 1) θ * gb q (1 - θ) ≤ (3 / 2 * θ * ((p' : ℝ) + 1) ^ (θ - 1)) *
          ((q : ℝ) + 1) ^ (-θ) := mul_le_mul ha hb hq0 (by positivity)
      _ = _ := by ring

theorem abs_kerPQ_le {θ : ℝ} (h0 : -1 / 2 < θ) (h1 : θ < 1 / 2) (p q : ℕ) (hp : 1 ≤ p) :
    |kerPQ θ p q| ≤ 3 / 2 * |θ| * (p : ℝ) ^ θ * ((q : ℝ) + 1) ^ (-θ) / ((p : ℝ) + q) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have hpq : (0 : ℝ) < (p : ℝ) + q := by positivity
  have hq0 : 0 ≤ gb q (1 - θ) := gb_nonneg (by linarith) q
  rw [kerPQ, abs_mul, abs_mul, abs_of_nonneg hq0, abs_of_pos (div_pos hp0 hpq)]
  have hb := gb_prod_bound h0 h1 p q hp
  have hpow : (p : ℝ) * (p : ℝ) ^ (θ - 1) = (p : ℝ) ^ θ := by
    rw [rpow_sub_one hp0.ne']; field_simp
  calc (p : ℝ) / ((p : ℝ) + q) * |gb p θ| * gb q (1 - θ)
      = (p : ℝ) / ((p : ℝ) + q) * (|gb p θ| * gb q (1 - θ)) := by ring
    _ ≤ (p : ℝ) / ((p : ℝ) + q) * (3 / 2 * |θ| * (p : ℝ) ^ (θ - 1) * ((q : ℝ) + 1) ^ (-θ)) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
    _ = 3 / 2 * |θ| * ((p : ℝ) * (p : ℝ) ^ (θ - 1)) * ((q : ℝ) + 1) ^ (-θ) / ((p : ℝ) + q) := by
        ring
    _ = _ := by rw [hpow]

/-- **Lemma A.4**: for `-1/2 < θ < 1/2` and every `k`,
`‖T_n(θ) Π_{n,k} T_n(-θ) - Π_{n,k}‖ ≤ 6|θ|/(1-4θ²)`. -/
theorem norm_toep_proj_toep_sub_le (n k : ℕ) {θ : ℝ} (h0 : -1 / 2 < θ) (h1 : θ < 1 / 2) :
    ‖toep n θ * proj n k * toep n (-θ) - proj n k‖ ≤ 6 * |θ| / (1 - 4 * θ ^ 2) := by
  have hden : 0 < 1 - 4 * θ ^ 2 := by nlinarith
  have hC : 0 ≤ 6 * |θ| / (1 - 4 * θ ^ 2) := by positivity
  rcases Nat.eq_zero_or_pos k with hk0 | hkpos
  · subst hk0
    have : proj n 0 = 0 := by
      have hz : projR n 0 = 0 := by ext i j; simp [projR, diagonal_apply]
      simp [proj, hz]
    rw [this]; simpa using hC
  have hmat : toep n θ * proj n k * toep n (-θ) - proj n k
      = Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)
          (Complex.ofRealHom.mapMatrix (toepR n θ * projR n k * toepR n (-θ) - projR n k)) := by
    simp only [toep, toepM, proj, map_mul, map_sub]
  rw [hmat]
  set K := Complex.ofRealHom.mapMatrix (toepR n θ * projR n k * toepR n (-θ) - projR n k) with hK
  have hKn : ∀ i j : Fin n, ‖K i j‖ = if k ≤ (i : ℕ) ∧ (j : ℕ) < k then
      |kerPQ θ ((i : ℕ) + 1 - k) (k - 1 - j)| else 0 := by
    intro i j
    simp only [hK, RingHom.mapMatrix_apply, map_apply, Complex.ofRealHom_eq_coe, Complex.norm_real,
      Real.norm_eq_abs, perturbR_apply n k hkpos θ i j]
    split_ifs <;> simp
  set u : Fin n → ℝ := fun i => if k ≤ (i : ℕ) then (((i : ℕ) + 1 - k : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) else 1
    with hu
  set v : Fin n → ℝ := fun j => if (j : ℕ) < k then ((k - j : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) else 1
    with hv
  have hvpos : ∀ j, 0 < v j := fun j => by
    simp only [hv]; split_ifs with h
    · exact rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < k - (j : ℕ))) _
    · exact one_pos
  have hsum4 : 1 / (1 / 2 - θ) + 1 / (θ + 1 / 2) = 4 / (1 - 4 * θ ^ 2) := by
    have ha : (1 / 2 - θ) ≠ 0 := by linarith
    have hb : (θ + 1 / 2) ≠ 0 := by linarith
    rw [div_add_div _ _ ha hb, div_eq_div_iff (mul_ne_zero ha hb) hden.ne']
    ring
  have hconst : 3 / 2 * |θ| * (1 / (1 - (θ + 1 / 2)) + 1 / (θ + 1 / 2)) = 6 * |θ| / (1 - 4 * θ ^ 2) := by
    rw [show 1 - (θ + 1 / 2) = 1 / 2 - θ by ring, hsum4]; ring
  have hconst' : 3 / 2 * |θ| * (1 / (1 - (1 / 2 - θ)) + 1 / (1 / 2 - θ)) = 6 * |θ| / (1 - 4 * θ ^ 2) := by
    rw [show 1 - (1 / 2 - θ) = θ + 1 / 2 by ring, add_comm, hsum4]; ring
  refine schur_test K u v hvpos hC (fun i => ?_) (fun j => ?_)
  · -- row sums
    by_cases hki : k ≤ (i : ℕ)
    · set p := (i : ℕ) + 1 - k with hp
      have hp1 : 1 ≤ p := by omega
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hp1
      have hrw : ∀ j : Fin n, ‖K i j‖ * v j = if 0 ≤ (j : ℕ) ∧ (j : ℕ) ≤ k - 1 then
          |kerPQ θ p (k - 1 - j)| * ((k - j : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) else 0 := by
        intro j
        rw [hKn]; simp only [hv]
        by_cases hj : (j : ℕ) < k
        · rw [if_pos ⟨hki, hj⟩, if_pos hj, if_pos ⟨Nat.zero_le _, by omega⟩]
        · rw [if_neg (show ¬(k ≤ (i : ℕ) ∧ (j : ℕ) < k) by omega), zero_mul,
            if_neg (show ¬(0 ≤ (j : ℕ) ∧ (j : ℕ) ≤ k - 1) by omega)]
      simp_rw [hrw]
      rw [sum_fin_ite n 0 (k - 1) (by have := i.isLt; omega)
        (fun m => |kerPQ θ p (k - 1 - m)| * ((k - m : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))),
        show k - 1 + 1 - 0 = k by omega]
      rw [← sum_range_reflect]
      have hterm : ∀ s ∈ range k, |kerPQ θ p (k - 1 - (0 + (k - 1 - s)))| *
          ((k - (0 + (k - 1 - s)) : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))
          ≤ 3 / 2 * |θ| * (p : ℝ) ^ θ * (((s : ℝ) + 1) ^ (-(θ + 1 / 2)) / ((p : ℝ) + s)) := by
        intro s hs; rw [mem_range] at hs
        rw [show k - 1 - (0 + (k - 1 - s)) = s by omega, show k - (0 + (k - 1 - s)) = s + 1 by omega]
        have hb := abs_kerPQ_le h0 h1 p s hp1
        have hs1 : (0 : ℝ) < (s : ℝ) + 1 := by positivity
        have hpow : ((s : ℝ) + 1) ^ (-θ) * ((s : ℝ) + 1) ^ (-(1 / 2 : ℝ)) = ((s : ℝ) + 1) ^ (-(θ + 1 / 2)) := by
          rw [← rpow_add hs1]; ring_nf
        have hnn : 0 ≤ (((s + 1 : ℕ) : ℝ)) ^ (-(1 / 2 : ℝ)) := by positivity
        calc |kerPQ θ p s| * (((s + 1 : ℕ) : ℝ)) ^ (-(1 / 2 : ℝ))
            ≤ (3 / 2 * |θ| * (p : ℝ) ^ θ * ((s : ℝ) + 1) ^ (-θ) / ((p : ℝ) + s)) *
              (((s + 1 : ℕ) : ℝ)) ^ (-(1 / 2 : ℝ)) := mul_le_mul_of_nonneg_right hb hnn
          _ = 3 / 2 * |θ| * (p : ℝ) ^ θ * ((((s : ℝ) + 1) ^ (-θ) * ((s : ℝ) + 1) ^ (-(1 / 2 : ℝ))) /
              ((p : ℝ) + s)) := by push_cast; ring
          _ = _ := by rw [hpow]
      calc ∑ s ∈ range k, |kerPQ θ p (k - 1 - (0 + (k - 1 - s)))| *
            ((k - (0 + (k - 1 - s)) : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))
          ≤ ∑ s ∈ range k, 3 / 2 * |θ| * (p : ℝ) ^ θ *
              (((s : ℝ) + 1) ^ (-(θ + 1 / 2)) / ((p : ℝ) + s)) := sum_le_sum hterm
        _ = 3 / 2 * |θ| * (p : ℝ) ^ θ * ∑ s ∈ range k, ((s : ℝ) + 1) ^ (-(θ + 1 / 2)) / ((p : ℝ) + s) := by
            rw [mul_sum]
        _ ≤ 3 / 2 * |θ| * (p : ℝ) ^ θ * ((p : ℝ) ^ (-(θ + 1 / 2)) *
              (1 / (1 - (θ + 1 / 2)) + 1 / (θ + 1 / 2))) :=
            mul_le_mul_of_nonneg_left (sum_split_bound (θ + 1 / 2) (by linarith) (by linarith) p hp1 k)
              (by positivity)
        _ = (3 / 2 * |θ| * (1 / (1 - (θ + 1 / 2)) + 1 / (θ + 1 / 2))) *
              ((p : ℝ) ^ θ * (p : ℝ) ^ (-(θ + 1 / 2))) := by ring
        _ = 6 * |θ| / (1 - 4 * θ ^ 2) * u i := by
            rw [hconst, ← rpow_add hp0]
            simp only [hu, if_pos hki]
            congr 2; ring
    · have hz : ∀ j : Fin n, ‖K i j‖ * v j = 0 := by
        intro j; rw [hKn, if_neg (by omega), zero_mul]
      simp_rw [hz, sum_const_zero]
      simp only [hu, if_neg hki, mul_one]; exact hC
  · -- column sums
    by_cases hjk : (j : ℕ) < k
    · set q := k - 1 - (j : ℕ) with hq
      have hrw : ∀ i : Fin n, ‖K i j‖ * u i = if k ≤ (i : ℕ) ∧ (i : ℕ) ≤ n - 1 then
          |kerPQ θ ((i : ℕ) + 1 - k) q| * (((i : ℕ) + 1 - k : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) else 0 := by
        intro i
        rw [hKn]; simp only [hu]
        have := i.isLt
        by_cases hi : k ≤ (i : ℕ)
        · rw [if_pos ⟨hi, hjk⟩, if_pos hi, if_pos ⟨hi, by omega⟩]
        · rw [if_neg (show ¬(k ≤ (i : ℕ) ∧ (j : ℕ) < k) by omega), zero_mul,
            if_neg (show ¬(k ≤ (i : ℕ) ∧ (i : ℕ) ≤ n - 1) by omega)]
      simp_rw [hrw]
      rw [sum_fin_ite n k (n - 1) (by have := j.isLt; omega)
        (fun m => |kerPQ θ (m + 1 - k) q| * ((m + 1 - k : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)))]
      have hq1 : 1 ≤ q + 1 := by omega
      have hterm : ∀ s ∈ range (n - 1 + 1 - k), |kerPQ θ (k + s + 1 - k) q| *
          ((k + s + 1 - k : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))
          ≤ 3 / 2 * |θ| * ((q : ℝ) + 1) ^ (-θ) *
              (((s : ℝ) + 1) ^ (-(1 / 2 - θ)) / (((q + 1 : ℕ) : ℝ) + s)) := by
        intro s _
        rw [show k + s + 1 - k = s + 1 by omega]
        have hb := abs_kerPQ_le h0 h1 (s + 1) q (by omega)
        have hs1 : (0 : ℝ) < (s : ℝ) + 1 := by positivity
        have hpow : ((s : ℝ) + 1) ^ θ * ((s : ℝ) + 1) ^ (-(1 / 2 : ℝ)) = ((s : ℝ) + 1) ^ (-(1 / 2 - θ)) := by
          rw [← rpow_add hs1]; ring_nf
        have hnn : 0 ≤ (((s + 1 : ℕ) : ℝ)) ^ (-(1 / 2 : ℝ)) := by positivity
        calc |kerPQ θ (s + 1) q| * (((s + 1 : ℕ) : ℝ)) ^ (-(1 / 2 : ℝ))
            ≤ (3 / 2 * |θ| * (((s + 1 : ℕ) : ℝ)) ^ θ * ((q : ℝ) + 1) ^ (-θ) /
                (((s + 1 : ℕ) : ℝ) + q)) * (((s + 1 : ℕ) : ℝ)) ^ (-(1 / 2 : ℝ)) :=
              mul_le_mul_of_nonneg_right hb hnn
          _ = 3 / 2 * |θ| * ((q : ℝ) + 1) ^ (-θ) *
              ((((s : ℝ) + 1) ^ θ * ((s : ℝ) + 1) ^ (-(1 / 2 : ℝ))) / (((q + 1 : ℕ) : ℝ) + s)) := by
              push_cast; ring_nf
          _ = _ := by rw [hpow]
      have hq0 : (0 : ℝ) < ((q + 1 : ℕ) : ℝ) := by positivity
      calc ∑ s ∈ range (n - 1 + 1 - k), |kerPQ θ (k + s + 1 - k) q| *
            ((k + s + 1 - k : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))
          ≤ ∑ s ∈ range (n - 1 + 1 - k), 3 / 2 * |θ| * ((q : ℝ) + 1) ^ (-θ) *
              (((s : ℝ) + 1) ^ (-(1 / 2 - θ)) / (((q + 1 : ℕ) : ℝ) + s)) := sum_le_sum hterm
        _ = 3 / 2 * |θ| * ((q : ℝ) + 1) ^ (-θ) * ∑ s ∈ range (n - 1 + 1 - k),
              ((s : ℝ) + 1) ^ (-(1 / 2 - θ)) / (((q + 1 : ℕ) : ℝ) + s) := by rw [mul_sum]
        _ ≤ 3 / 2 * |θ| * ((q : ℝ) + 1) ^ (-θ) * ((((q + 1 : ℕ) : ℝ)) ^ (-(1 / 2 - θ)) *
              (1 / (1 - (1 / 2 - θ)) + 1 / (1 / 2 - θ))) :=
            mul_le_mul_of_nonneg_left (sum_split_bound (1 / 2 - θ) (by linarith) (by linarith)
              (q + 1) hq1 _) (by positivity)
        _ = (3 / 2 * |θ| * (1 / (1 - (1 / 2 - θ)) + 1 / (1 / 2 - θ))) *
              (((q : ℝ) + 1) ^ (-θ) * ((q : ℝ) + 1) ^ (-(1 / 2 - θ))) := by push_cast; ring
        _ = 6 * |θ| / (1 - 4 * θ ^ 2) * v j := by
            have hq1' : (0 : ℝ) < (q : ℝ) + 1 := by positivity
            rw [hconst', ← rpow_add hq1']
            simp only [hv, if_pos hjk]
            rw [show k - (j : ℕ) = q + 1 by omega]
            push_cast; congr 2; ring
    · have hz : ∀ i : Fin n, ‖K i j‖ * u i = 0 := by
        intro i; rw [hKn, if_neg (by omega), zero_mul]
      simp_rw [hz, sum_const_zero]
      simp only [hv, if_neg hjk, mul_one]; exact hC

/-! ## Operators of complex matrices -/

section OpE

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The operator of a complex square matrix on `EuclideanSpace ℂ ι`. -/
noncomputable def opE (K : Matrix ι ι ℂ) : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι :=
  Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) K

theorem opE_mul (A B : Matrix ι ι ℂ) : opE (A * B) = opE A * opE B := map_mul _ _ _
theorem opE_add (A B : Matrix ι ι ℂ) : opE (A + B) = opE A + opE B := map_add _ _ _
theorem opE_sub (A B : Matrix ι ι ℂ) : opE (A - B) = opE A - opE B := map_sub _ _ _
theorem opE_neg (A : Matrix ι ι ℂ) : opE (-A) = -opE A := map_neg _ _
theorem opE_smul (c : ℂ) (A : Matrix ι ι ℂ) : opE (c • A) = c • opE A := map_smul _ _ _
theorem opE_one : opE (1 : Matrix ι ι ℂ) = 1 := map_one _
theorem opE_zero : opE (0 : Matrix ι ι ℂ) = 0 := map_zero _
theorem opE_sum {κ : Type*} (s : Finset κ) (f : κ → Matrix ι ι ℂ) :
    opE (∑ k ∈ s, f k) = ∑ k ∈ s, opE (f k) := map_sum _ _ _

theorem normSq_toLp (f : ι → ℂ) :
    ‖(WithLp.toLp 2 f : EuclideanSpace ℂ ι)‖ ^ 2 = ∑ i, ‖f i‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]

theorem normSq_opE_apply (K : Matrix ι ι ℂ) (f : ι → ℂ) :
    ‖opE K (WithLp.toLp 2 f)‖ ^ 2 = ∑ i, ‖(K *ᵥ f) i‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [opE, Matrix.toEuclideanCLM_toLp]

theorem sumSq_mulVec_le (K : Matrix ι ι ℂ) {M : ℝ} (hK : ‖opE K‖ ≤ M) (f : ι → ℂ) :
    ∑ i, ‖(K *ᵥ f) i‖ ^ 2 ≤ M ^ 2 * ∑ i, ‖f i‖ ^ 2 := by
  rw [← normSq_opE_apply, ← normSq_toLp, ← mul_pow]
  have h := (opE K).le_opNorm (WithLp.toLp 2 f)
  have h2 := mul_le_mul_of_nonneg_right hK (norm_nonneg (WithLp.toLp 2 f : EuclideanSpace ℂ ι))
  exact pow_le_pow_left₀ (norm_nonneg _) (h.trans h2) 2

theorem norm_opE_le_of (K : Matrix ι ι ℂ) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ f : ι → ℂ, ∑ i, ‖(K *ᵥ f) i‖ ^ 2 ≤ M ^ 2 * ∑ i, ‖f i‖ ^ 2) : ‖opE K‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun x => ?_
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  have hx : x = WithLp.toLp 2 x.ofLp := rfl
  rw [hx, normSq_opE_apply, mul_pow, normSq_toLp]
  exact h _

/-- Rank-one operators: `‖a ⊗ b‖ ≤ ‖a‖ ‖b‖`. -/
theorem norm_opE_vecMulVec_le (a b : ι → ℂ) :
    ‖opE (vecMulVec a b)‖ ≤ ‖(WithLp.toLp 2 a : EuclideanSpace ℂ ι)‖ *
      ‖(WithLp.toLp 2 b : EuclideanSpace ℂ ι)‖ := by
  refine norm_opE_le_of _ (by positivity) fun f => ?_
  rw [mul_pow, normSq_toLp, normSq_toLp]
  have hv : ∀ i, (vecMulVec a b *ᵥ f) i = a i * (b ⬝ᵥ f) := by
    intro i; simp [mulVec, dotProduct, vecMulVec_apply, mul_sum, mul_assoc]
  simp_rw [hv, norm_mul, mul_pow, ← sum_mul]
  have hcs : ‖b ⬝ᵥ f‖ ^ 2 ≤ (∑ i, ‖b i‖ ^ 2) * ∑ i, ‖f i‖ ^ 2 := by
    have h1 : ‖b ⬝ᵥ f‖ ≤ ∑ i, ‖b i‖ * ‖f i‖ := by
      unfold dotProduct; refine (norm_sum_le _ _).trans (le_of_eq ?_); simp [norm_mul]
    calc ‖b ⬝ᵥ f‖ ^ 2 ≤ (∑ i, ‖b i‖ * ‖f i‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ _ := sum_mul_sq_le_sq_mul_sq _ _ _
  have ha : 0 ≤ ∑ i, ‖a i‖ ^ 2 := by positivity
  calc (∑ i, ‖a i‖ ^ 2) * ‖b ⬝ᵥ f‖ ^ 2
      ≤ (∑ i, ‖a i‖ ^ 2) * ((∑ i, ‖b i‖ ^ 2) * ∑ i, ‖f i‖ ^ 2) := mul_le_mul_of_nonneg_left hcs ha
    _ = _ := by ring

theorem half_smul_add_self (P : Matrix ι ι ℂ) : (1 / 2 : ℂ) • (P + P) = P := by
  rw [← two_smul ℂ P, smul_smul]; norm_num

end OpE

/-! ## Block operators on `ℂ^n ⊕ ℂ^n` -/

section Blocks

variable {m : Type*} [Fintype m] [DecidableEq m]

theorem norm_opE_fromBlocks_diag_le (A D : Matrix m m ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hA : ‖opE A‖ ≤ M) (hD : ‖opE D‖ ≤ M) : ‖opE (fromBlocks A 0 0 D)‖ ≤ M := by
  refine norm_opE_le_of _ hM fun f => ?_
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [fromBlocks_mulVec, Sum.elim_inl, Sum.elim_inr, zero_mulVec, add_zero, zero_add]
  have h1 := sumSq_mulVec_le A hA (f ∘ Sum.inl)
  have h2 := sumSq_mulVec_le D hD (f ∘ Sum.inr)
  simp only [Function.comp_apply] at h1 h2
  rw [mul_add]; linarith

theorem norm_opE_fromBlocks_anti_le (B C : Matrix m m ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hB : ‖opE B‖ ≤ M) (hC : ‖opE C‖ ≤ M) : ‖opE (fromBlocks 0 B C 0)‖ ≤ M := by
  refine norm_opE_le_of _ hM fun f => ?_
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [fromBlocks_mulVec, Sum.elim_inl, Sum.elim_inr, zero_mulVec, add_zero, zero_add]
  have h1 := sumSq_mulVec_le B hB (f ∘ Sum.inr)
  have h2 := sumSq_mulVec_le C hC (f ∘ Sum.inl)
  simp only [Function.comp_apply] at h1 h2
  rw [mul_add]; linarith

theorem norm_opE_le_fromBlocks_anti (B C : Matrix m m ℂ) :
    ‖opE B‖ ≤ ‖opE (fromBlocks 0 B C 0)‖ := by
  refine norm_opE_le_of _ (norm_nonneg _) fun f => ?_
  have h := sumSq_mulVec_le (fromBlocks 0 B C 0) le_rfl (Sum.elim 0 f)
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at h
  simp only [fromBlocks_mulVec, Sum.elim_inl, Sum.elim_inr, zero_mulVec, add_zero, zero_add,
    Sum.elim_comp_inl, Sum.elim_comp_inr, mulVec_zero, Pi.zero_apply, norm_zero] at h
  simpa using h

theorem fromBlocks_diag_mul (A D A' D' : Matrix m m ℂ) :
    fromBlocks A 0 0 D * fromBlocks A' 0 0 D' = fromBlocks (A * A') 0 0 (D * D') := by
  rw [fromBlocks_multiply]; simp

theorem fromBlocks_diag_sub (A D A' D' : Matrix m m ℂ) :
    fromBlocks A 0 0 D - fromBlocks A' 0 0 D' = fromBlocks (A - A') 0 0 (D - D') := by
  rw [sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]; simp [sub_eq_add_neg]

end Blocks

/-! ## The basis of Proposition 2.1 -/

theorem toepM_mul (n : ℕ) (θ η : ℝ) : toepM n θ * toepM n η = toepM n (θ + η) := by
  simp only [toepM, ← map_mul, toepR_mul]

theorem toepM_zero (n : ℕ) : toepM n 0 = 1 := by
  simp only [toepM, toepR_zero, map_one]

theorem toep_eq_opE (n : ℕ) (θ : ℝ) : toep n θ = opE (toepM n θ) := rfl

/-- Complex matrix of the coordinate projection `Π_{n,k}`. -/
noncomputable def projM (n k : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Complex.ofRealHom.mapMatrix (projR n k)

theorem proj_eq_opE (n k : ℕ) : proj n k = opE (projM n k) := rfl

theorem projM_eq (n k : ℕ) :
    projM n k = diagonal fun j : Fin n => if (j : ℕ) < k then (1 : ℂ) else 0 := by
  ext i j
  simp only [projM, projR, RingHom.mapMatrix_apply, Matrix.map_apply, diagonal_apply]
  split_ifs <;> simp

/-- The block `U = [[I, I], [I, -I]]`; `U/√2` is unitary. -/
noncomputable def Ublk (n : ℕ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ := fromBlocks 1 1 1 (-1)

theorem Ublk_mul_half (n : ℕ) : Ublk n * ((1 / 2 : ℂ) • Ublk n) = 1 := by
  rw [Matrix.mul_smul, Ublk, fromBlocks_multiply, fromBlocks_smul]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_neg, Matrix.neg_mul, neg_neg,
    add_neg_cancel, smul_zero, half_smul_add_self, fromBlocks_one]

theorem half_mul_Ublk (n : ℕ) : ((1 / 2 : ℂ) • Ublk n) * Ublk n = 1 := by
  rw [Matrix.smul_mul, ← Matrix.mul_smul, Ublk_mul_half]

/-- `S_n(α)` (scaled by `√2`): `[[T(α/2), T(α/2)], [T(-α/2), -T(-α/2)]]`. Its columns form the
basis `(z_j)` of Proposition 2.1, with `z_{2j-1}` the column `inl j` and `z_{2j}` the column
`inr j`. -/
noncomputable def Smat (n : ℕ) (α : ℝ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
  fromBlocks (toepM n (α / 2)) 0 0 (toepM n (-(α / 2))) * Ublk n

/-- The inverse of `Smat`: `½ [[T(-α/2), T(α/2)], [T(-α/2), -T(α/2)]]`. -/
noncomputable def Sinv (n : ℕ) (α : ℝ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
  ((1 / 2 : ℂ) • Ublk n) * fromBlocks (toepM n (-(α / 2))) 0 0 (toepM n (α / 2))

theorem Smat_eq (n : ℕ) (α : ℝ) : Smat n α = fromBlocks (toepM n (α / 2)) (toepM n (α / 2))
    (toepM n (-(α / 2))) (-toepM n (-(α / 2))) := by
  rw [Smat, Ublk, fromBlocks_multiply]; simp

theorem Sinv_eq (n : ℕ) (α : ℝ) : Sinv n α = (1 / 2 : ℂ) • fromBlocks (toepM n (-(α / 2)))
    (toepM n (α / 2)) (toepM n (-(α / 2))) (-toepM n (α / 2)) := by
  rw [Sinv, Matrix.smul_mul, Ublk, fromBlocks_multiply]; simp

theorem Smat_mul_Sinv (n : ℕ) (α : ℝ) : Smat n α * Sinv n α = 1 := by
  rw [Smat, Sinv, show ∀ X U V Y : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ,
    X * U * (V * Y) = X * (U * V) * Y from fun X U V Y => by simp only [mul_assoc],
    Ublk_mul_half, Matrix.mul_one, fromBlocks_diag_mul, toepM_mul, toepM_mul, add_neg_cancel,
    neg_add_cancel, toepM_zero, fromBlocks_one]

theorem Sinv_mul_Smat (n : ℕ) (α : ℝ) : Sinv n α * Smat n α = 1 := by
  rw [Smat, Sinv, show ∀ V Y X U : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ,
    V * Y * (X * U) = V * (Y * X) * U from fun V Y X U => by simp only [mul_assoc],
    fromBlocks_diag_mul, toepM_mul, toepM_mul, add_neg_cancel, neg_add_cancel, toepM_zero,
    fromBlocks_one, Matrix.mul_one, half_mul_Ublk]

/-- Position of a basis index in the ordering `z_1, z_2, …, z_{2n}` (counted from `0`). -/
def pos (n : ℕ) : Fin n ⊕ Fin n → ℕ := Sum.elim (fun j => 2 * (j : ℕ)) (fun j => 2 * (j : ℕ) + 1)

theorem pos_lt (n : ℕ) (x : Fin n ⊕ Fin n) : pos n x < 2 * n := by
  cases x with
  | inl j => simp only [pos, Sum.elim_inl]; have := j.isLt; omega
  | inr j => simp only [pos, Sum.elim_inr]; have := j.isLt; omega

/-- Matrix of the multiplier with diagonal `d` in the basis `(z_j)`. -/
noncomputable def multD (n : ℕ) (α : ℝ) (d : Fin n ⊕ Fin n → ℂ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
  Smat n α * diagonal d * Sinv n α

/-- The multiplier `Δ_ξ`, `Δ_ξ z_j = ξ_j z_j` (indices counted from `0`). -/
noncomputable def mult (n : ℕ) (α : ℝ) (ξ : ℕ → ℂ) :
    EuclideanSpace ℂ (Fin n ⊕ Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n ⊕ Fin n) :=
  opE (multD n α fun x => ξ (pos n x))

/-- Indicator of the first `k` basis vectors. -/
noncomputable def ind (n k : ℕ) : Fin n ⊕ Fin n → ℂ := fun x => if pos n x < k then 1 else 0

/-- The partial-sum projection `P_{n,k}` onto `span{z_1, …, z_k}`. -/
noncomputable def psp (n : ℕ) (α : ℝ) (k : ℕ) :
    EuclideanSpace ℂ (Fin n ⊕ Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n ⊕ Fin n) :=
  opE (multD n α (ind n k))

/-- The basis vector `z_x` (a column of `Smat`). -/
noncomputable def basisVec (n : ℕ) (α : ℝ) (x : Fin n ⊕ Fin n) : Fin n ⊕ Fin n → ℂ :=
  fun y => Smat n α y x

/-- `multD d` acts diagonally on the basis: `multD d z_x = d_x z_x`. -/
theorem multD_mulVec_basisVec (n : ℕ) (α : ℝ) (d : Fin n ⊕ Fin n → ℂ) (x : Fin n ⊕ Fin n) :
    multD n α d *ᵥ basisVec n α x = d x • basisVec n α x := by
  have hz : basisVec n α x = Smat n α *ᵥ Pi.single x 1 := by
    funext y; simp [basisVec, mulVec, dotProduct, Pi.single_apply]
  rw [hz, multD, mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, Sinv_mul_Smat, Matrix.mul_one,
    ← mulVec_mulVec, ← mulVec_smul]
  congr 1
  funext y
  rw [mulVec_diagonal]
  by_cases h : y = x
  · subst h; simp
  · simp [Pi.single_apply, h]

theorem multD_add (n : ℕ) (α : ℝ) (d₁ d₂ : Fin n ⊕ Fin n → ℂ) :
    multD n α (d₁ + d₂) = multD n α d₁ + multD n α d₂ := by
  simp only [multD]
  rw [show diagonal (d₁ + d₂) = diagonal d₁ + diagonal d₂ from (diagonal_add d₁ d₂).symm,
    Matrix.mul_add, Matrix.add_mul]

theorem multD_smul (n : ℕ) (α : ℝ) (c : ℂ) (d : Fin n ⊕ Fin n → ℂ) :
    multD n α (c • d) = c • multD n α d := by
  simp only [multD, diagonal_smul, Matrix.mul_smul, Matrix.smul_mul]

/-- `multD` as a linear map of the diagonal. -/
noncomputable def multL (n : ℕ) (α : ℝ) :
    (Fin n ⊕ Fin n → ℂ) →ₗ[ℂ] Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ where
  toFun := multD n α
  map_add' := multD_add n α
  map_smul' := multD_smul n α

theorem multD_one (n : ℕ) (α : ℝ) : multD n α (fun _ => 1) = 1 := by
  rw [multD, diagonal_one, Matrix.mul_one, Smat_mul_Sinv]

theorem multD_factor (n : ℕ) (α : ℝ) (d : Fin n ⊕ Fin n → ℂ) :
    multD n α d = fromBlocks (toepM n (α / 2)) 0 0 (toepM n (-(α / 2))) *
      (Ublk n * diagonal d * ((1 / 2 : ℂ) • Ublk n)) *
      fromBlocks (toepM n (-(α / 2))) 0 0 (toepM n (α / 2)) := by
  simp only [multD, Smat, Sinv, Matrix.mul_assoc]

theorem sumSq_Ublk (n : ℕ) (g : Fin n ⊕ Fin n → ℂ) :
    ∑ x, ‖(Ublk n *ᵥ g) x‖ ^ 2 = 2 * ∑ x, ‖g x‖ ^ 2 := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Ublk, fromBlocks_mulVec, Sum.elim_inl, Sum.elim_inr, one_mulVec, neg_mulVec,
    Pi.add_apply, Pi.neg_apply, Function.comp_apply, ← sub_eq_add_neg]
  rw [← sum_add_distrib, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  exact parallelogram_law_with_norm ℂ _ _

/-- The orthogonal case: `‖U D U/2‖ ≤ max |d|`. -/
theorem norm_opE_core_le (n : ℕ) (d : Fin n ⊕ Fin n → ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hd : ∀ x, ‖d x‖ ≤ M) : ‖opE (Ublk n * diagonal d * ((1 / 2 : ℂ) • Ublk n))‖ ≤ M := by
  refine norm_opE_le_of _ hM fun f => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, sumSq_Ublk, Matrix.smul_mulVec]
  have hdiag : ∀ g : Fin n ⊕ Fin n → ℂ, ∑ x, ‖(diagonal d *ᵥ g) x‖ ^ 2 ≤ M ^ 2 * ∑ x, ‖g x‖ ^ 2 := by
    intro g
    simp_rw [mulVec_diagonal, norm_mul, mul_pow]
    rw [mul_sum]
    exact sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hd x) 2) (by positivity)
  have hs : ∑ x, ‖((1 / 2 : ℂ) • (Ublk n *ᵥ f)) x‖ ^ 2 = 1 / 4 * (2 * ∑ x, ‖f x‖ ^ 2) := by
    rw [← sumSq_Ublk, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]; norm_num
  have := hdiag ((1 / 2 : ℂ) • (Ublk n *ᵥ f))
  rw [hs] at this
  linarith

theorem Ublk_comm_diag (n : ℕ) (P : Matrix (Fin n) (Fin n) ℂ) :
    Ublk n * fromBlocks P 0 0 P = fromBlocks P 0 0 P * Ublk n := by
  rw [Ublk, fromBlocks_multiply, fromBlocks_multiply]; simp

theorem core_diag (n : ℕ) (P : Matrix (Fin n) (Fin n) ℂ) :
    Ublk n * fromBlocks P 0 0 P * ((1 / 2 : ℂ) • Ublk n) = fromBlocks P 0 0 P := by
  rw [Ublk_comm_diag, Matrix.mul_assoc, Ublk_mul_half, Matrix.mul_one]

theorem ind_even (n m : ℕ) : ind n (2 * m) = Sum.elim (fun j : Fin n => if (j : ℕ) < m then 1 else 0)
    (fun j : Fin n => if (j : ℕ) < m then 1 else 0) := by
  funext x
  cases x with
  | inl j =>
    simp only [ind, pos, Sum.elim_inl]
    simp only [show 2 * (j : ℕ) < 2 * m ↔ (j : ℕ) < m by omega]
  | inr j =>
    simp only [ind, pos, Sum.elim_inr]
    simp only [show 2 * (j : ℕ) + 1 < 2 * m ↔ (j : ℕ) < m by omega]

theorem diagonal_ind_even (n m : ℕ) :
    diagonal (ind n (2 * m)) = fromBlocks (projM n m) 0 0 (projM n m) := by
  rw [ind_even, ← fromBlocks_diagonal, projM_eq]

theorem multD_ind_even (n : ℕ) (α : ℝ) (m : ℕ) :
    multD n α (ind n (2 * m)) = fromBlocks (toepM n (α / 2) * projM n m * toepM n (-(α / 2))) 0 0
      (toepM n (-(α / 2)) * projM n m * toepM n (α / 2)) := by
  rw [multD_factor, diagonal_ind_even, core_diag, fromBlocks_diag_mul, fromBlocks_diag_mul]

theorem multD_zero_ind_even (n m : ℕ) :
    multD n 0 (ind n (2 * m)) = fromBlocks (projM n m) 0 0 (projM n m) := by
  rw [multD_ind_even]; simp [toepM_zero]

theorem six_bound_le {α : ℝ} (h0 : 0 ≤ α) (h1 : α < 1) {θ : ℝ} (hθ : |θ| = α / 2) :
    6 * |θ| / (1 - 4 * θ ^ 2) ≤ 3 * α / (1 - α) := by
  have hsq : θ ^ 2 = (α / 2) ^ 2 := by rw [← sq_abs, hθ]
  rw [hθ, hsq]
  have e : 6 * (α / 2) = 3 * α := by ring
  rw [e]
  apply div_le_div_of_nonneg_left (by linarith) (by linarith) (by nlinarith)

/-- Even partial sums: `‖P_{n,2m} - Q_{n,2m}‖ ≤ 3α/(1-α)` (from Lemma A.4 with `θ = ±α/2`). -/
theorem norm_psp_even_sub_le (n m : ℕ) {α : ℝ} (h0 : 0 ≤ α) (h1 : α < 1) :
    ‖psp n α (2 * m) - psp n 0 (2 * m)‖ ≤ 3 * α / (1 - α) := by
  rw [psp, psp, ← opE_sub, multD_ind_even, multD_zero_ind_even, fromBlocks_diag_sub]
  have hC : 0 ≤ 3 * α / (1 - α) := div_nonneg (by linarith) (by linarith)
  refine norm_opE_fromBlocks_diag_le _ _ hC ?_ ?_
  · have h := norm_toep_proj_toep_sub_le n m (θ := α / 2) (by linarith) (by linarith)
    rw [toep_eq_opE, toep_eq_opE, proj_eq_opE, ← opE_mul, ← opE_mul, ← opE_sub] at h
    exact h.trans (six_bound_le h0 h1 (abs_of_nonneg (by linarith)))
  · have h := norm_toep_proj_toep_sub_le n m (θ := -(α / 2)) (by linarith) (by linarith)
    rw [neg_neg, toep_eq_opE, toep_eq_opE, proj_eq_opE, ← opE_mul, ← opE_mul, ← opE_sub] at h
    exact h.trans (six_bound_le h0 h1 (by rw [abs_neg, abs_of_nonneg (by linarith)]))

/-! ## The odd partial sums -/

theorem sum_fin_ite' {M : Type*} [AddCommMonoid M] (n a b : ℕ) (hb : b ≤ n) (g : ℕ → M) :
    ∑ m : Fin n, (if a ≤ (m : ℕ) ∧ (m : ℕ) < b then g m else 0)
      = ∑ s ∈ range (b - a), g (a + s) := by
  rw [Fin.sum_univ_eq_sum_range (fun m => if a ≤ m ∧ m < b then g m else 0) n, ← sum_filter]
  have : (range n).filter (fun m => a ≤ m ∧ m < b) = Ico a b := by
    ext m; simp only [mem_filter, mem_range, mem_Ico]; omega
  rw [this, sum_Ico_eq_sum_range]

theorem normSq_toepM_sub_one_col (n : ℕ) (θ : ℝ) (j i : Fin n) :
    ‖toepM n θ i j - (1 : Matrix (Fin n) (Fin n) ℂ) i j‖ ^ 2
      = if (j : ℕ) + 1 ≤ i ∧ (i : ℕ) < n then gb (i - j) θ ^ 2 else 0 := by
  simp only [toepM_apply, toepR, Matrix.one_apply]
  rcases lt_trichotomy (i : ℕ) j with h | h | h
  · have h2 : i ≠ j := fun e => by rw [e] at h; exact lt_irrefl _ h
    rw [if_neg (by omega), if_neg h2, if_neg (by omega)]; simp
  · have e : i = j := Fin.ext h
    subst e; simp
  · have h2 : i ≠ j := fun e => by rw [e] at h; exact lt_irrefl _ h
    rw [if_pos h.le, if_neg h2, if_pos ⟨by omega, i.isLt⟩, sub_zero, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]

theorem normSq_toepM_sub_one_row (n : ℕ) (θ : ℝ) (j i : Fin n) :
    ‖toepM n θ j i - (1 : Matrix (Fin n) (Fin n) ℂ) j i‖ ^ 2
      = if 0 ≤ (i : ℕ) ∧ (i : ℕ) < j then gb (j - i) θ ^ 2 else 0 := by
  simp only [toepM_apply, toepR, Matrix.one_apply]
  rcases lt_trichotomy (i : ℕ) j with h | h | h
  · have h2 : j ≠ i := fun e => by rw [e] at h; exact lt_irrefl _ h
    rw [if_pos h.le, if_neg h2, if_pos ⟨Nat.zero_le _, h⟩, sub_zero, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
  · have e : i = j := Fin.ext h
    subst e; simp
  · have h2 : j ≠ i := fun e => by rw [e] at h; exact lt_irrefl _ h
    rw [if_neg (by omega), if_neg h2, if_neg (by omega)]; simp

theorem normSq_toepM_row (n : ℕ) (θ : ℝ) (j i : Fin n) :
    ‖toepM n θ j i‖ ^ 2 = if 0 ≤ (i : ℕ) ∧ (i : ℕ) < j + 1 then gb (j - i) θ ^ 2 else 0 := by
  simp only [toepM_apply, toepR]
  by_cases h : (i : ℕ) ≤ j
  · rw [if_pos h, if_pos ⟨Nat.zero_le _, by omega⟩, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  · rw [if_neg h, if_neg (by omega)]; simp

theorem sum_col (n : ℕ) (θ : ℝ) (j : Fin n) :
    ∑ i : Fin n, ‖toepM n θ i j - (1 : Matrix (Fin n) (Fin n) ℂ) i j‖ ^ 2
      = ∑ s ∈ range (n - (j + 1)), gb (s + 1) θ ^ 2 := by
  simp_rw [normSq_toepM_sub_one_col]
  rw [sum_fin_ite' n ((j : ℕ) + 1) n le_rfl (fun i => gb (i - j) θ ^ 2)]
  refine sum_congr rfl fun s _ => ?_
  congr 2; omega

theorem sum_row_sub (n : ℕ) (θ : ℝ) (j : Fin n) :
    ∑ i : Fin n, ‖toepM n θ j i - (1 : Matrix (Fin n) (Fin n) ℂ) j i‖ ^ 2
      = ∑ s ∈ range j, gb (s + 1) θ ^ 2 := by
  simp_rw [normSq_toepM_sub_one_row]
  rw [sum_fin_ite' n 0 j j.isLt.le (fun i => gb (j - i) θ ^ 2), Nat.sub_zero,
    ← sum_range_reflect (fun s => gb (s + 1) θ ^ 2) j]
  refine sum_congr rfl fun s hs => ?_
  rw [mem_range] at hs
  congr 2; omega

theorem sum_row (n : ℕ) (θ : ℝ) (j : Fin n) :
    ∑ i : Fin n, ‖toepM n θ j i‖ ^ 2 = 1 + ∑ s ∈ range j, gb (s + 1) θ ^ 2 := by
  simp_rw [normSq_toepM_row]
  rw [sum_fin_ite' n 0 (j + 1) (by have := j.isLt; omega) (fun i => gb (j - i) θ ^ 2),
    Nat.sub_zero]
  have e : ∑ s ∈ range ((j : ℕ) + 1), gb ((j : ℕ) - (0 + s)) θ ^ 2
      = ∑ s ∈ range ((j : ℕ) + 1), (fun s => gb s θ ^ 2) ((j : ℕ) + 1 - 1 - s) := by
    refine sum_congr rfl fun s hs => ?_
    rw [mem_range] at hs
    simp only; congr 2; omega
  rw [e, sum_range_reflect (fun s => gb s θ ^ 2) ((j : ℕ) + 1), sum_range_succ']
  simp [add_comm]

/-- `∑_{s<N} (s+1)^{-1-β} ≤ 1 + 1/β` for `0 < β ≤ 1`. -/
theorem sum_rpow_le_one_add (β : ℝ) (h0 : 0 < β) (h1 : β ≤ 1) (N : ℕ) :
    ∑ s ∈ range N, ((s : ℝ) + 1) ^ (-1 - β) ≤ 1 + 1 / β := by
  rcases N with _ | L
  · simp; positivity
  · rw [sum_range_succ']
    have ht := sum_rpow_tail_le β h0 h1 1 le_rfl L
    have e : ∑ m ∈ range L, (((1 + m : ℕ) : ℝ) + 1) ^ (-1 - β)
        = ∑ s ∈ range L, (((s + 1 : ℕ) : ℝ) + 1) ^ (-1 - β) := by
      refine sum_congr rfl fun s _ => ?_; rw [add_comm 1 s]
    rw [e] at ht
    have hnn : 0 ≤ (((1 + L : ℕ) : ℝ)) ^ (-β) := by positivity
    have h1' : ((1 : ℕ) : ℝ) ^ (-β) = 1 := by simp
    rw [h1'] at ht
    have : (1 - (((1 + L : ℕ) : ℝ)) ^ (-β)) / β ≤ 1 / β :=
      div_le_div_of_nonneg_right (by linarith) h0.le
    simp only [Nat.cast_zero, zero_add, one_rpow]
    linarith

theorem sum_sq_gb_le {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 1 / 2) (N : ℕ) :
    ∑ s ∈ range N, gb (s + 1) θ ^ 2 ≤ 9 / 4 * θ ^ 2 * (1 + 1 / (1 - 2 * θ)) := by
  rcases h0.lt_or_eq with hpos | hz
  · have hterm : ∀ s ∈ range N, gb (s + 1) θ ^ 2 ≤
        9 / 4 * θ ^ 2 * ((s : ℝ) + 1) ^ (-1 - (1 - 2 * θ)) := by
      intro s _
      have hb := gb_le_three_halves hpos (by linarith) s
      have hn := (gb_pos hpos (s + 1)).le
      have hs : (0 : ℝ) < (s : ℝ) + 1 := by positivity
      have e : (((s : ℝ) + 1) ^ (θ - 1)) ^ 2 = ((s : ℝ) + 1) ^ (-1 - (1 - 2 * θ)) := by
        rw [← rpow_natCast, ← rpow_mul hs.le]; congr 1; push_cast; ring
      calc gb (s + 1) θ ^ 2 ≤ (3 / 2 * θ * ((s : ℝ) + 1) ^ (θ - 1)) ^ 2 :=
            pow_le_pow_left₀ hn hb 2
        _ = 9 / 4 * θ ^ 2 * (((s : ℝ) + 1) ^ (θ - 1)) ^ 2 := by ring
        _ = _ := by rw [e]
    calc ∑ s ∈ range N, gb (s + 1) θ ^ 2
        ≤ ∑ s ∈ range N, 9 / 4 * θ ^ 2 * ((s : ℝ) + 1) ^ (-1 - (1 - 2 * θ)) := sum_le_sum hterm
      _ = 9 / 4 * θ ^ 2 * ∑ s ∈ range N, ((s : ℝ) + 1) ^ (-1 - (1 - 2 * θ)) := by rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (sum_rpow_le_one_add _ (by linarith) (by linarith) N) (by positivity)
  · subst hz
    simp [gb_zero_param]

theorem sum_sq_gb_neg_le {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 1) (N : ℕ) :
    ∑ s ∈ range N, gb (s + 1) (-θ) ^ 2 ≤ 2 * θ ^ 2 := by
  have hterm : ∀ s ∈ range N, gb (s + 1) (-θ) ^ 2 ≤ θ ^ 2 * ((s : ℝ) + 1) ^ (-1 - (1 : ℝ)) := by
    intro s _
    have hb := neg_gb_le (θ := -θ) (by linarith) (by linarith) s
    have hn := gb_nonpos (θ := -θ) (by linarith) (by linarith) s
    have hs : (1 : ℝ) ≤ (s : ℝ) + 1 := by have := s.cast_nonneg (α := ℝ); linarith
    have hmono : ((s : ℝ) + 1) ^ (-θ - 1) ≤ ((s : ℝ) + 1) ^ (-(1 : ℝ) / 2 - 1 / 2) :=
      rpow_le_rpow_of_exponent_le hs (by linarith)
    have hpos : 0 ≤ ((s : ℝ) + 1) ^ (-θ - 1) := by positivity
    have e : (((s : ℝ) + 1) ^ (-(1 : ℝ) / 2 - 1 / 2)) ^ 2 = ((s : ℝ) + 1) ^ (-1 - (1 : ℝ)) := by
      rw [← rpow_natCast, ← rpow_mul (by linarith)]; congr 1; push_cast; ring
    rw [neg_neg] at hb
    calc gb (s + 1) (-θ) ^ 2 = (-gb (s + 1) (-θ)) ^ 2 := by ring
      _ ≤ (θ * ((s : ℝ) + 1) ^ (-θ - 1)) ^ 2 := pow_le_pow_left₀ (by linarith) hb 2
      _ ≤ (θ * ((s : ℝ) + 1) ^ (-(1 : ℝ) / 2 - 1 / 2)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hmono h0) 2
      _ = _ := by rw [mul_pow, e]
  calc ∑ s ∈ range N, gb (s + 1) (-θ) ^ 2
      ≤ ∑ s ∈ range N, θ ^ 2 * ((s : ℝ) + 1) ^ (-1 - (1 : ℝ)) := sum_le_sum hterm
    _ = θ ^ 2 * ∑ s ∈ range N, ((s : ℝ) + 1) ^ (-1 - (1 : ℝ)) := by rw [mul_sum]
    _ ≤ θ ^ 2 * (1 + 1 / 1) := mul_le_mul_of_nonneg_left
        (sum_rpow_le_one_add 1 one_pos le_rfl N) (by positivity)
    _ = 2 * θ ^ 2 := by ring

theorem sum_sq_gb_half_le {α : ℝ} (h0 : 0 ≤ α) (h1 : α < 1) (N : ℕ) :
    ∑ s ∈ range N, gb (s + 1) (α / 2) ^ 2 ≤ 9 * α ^ 2 / (8 * (1 - α)) := by
  refine (sum_sq_gb_le (θ := α / 2) (by linarith) (by linarith) N).trans ?_
  have ht : 0 < 1 - α := by linarith
  have e : 1 - 2 * (α / 2) = 1 - α := by ring
  rw [e]
  have h1' : 1 ≤ 1 / (1 - α) := by rw [le_div_iff₀ ht]; linarith
  have : 1 + 1 / (1 - α) ≤ 2 / (1 - α) := by
    have : 2 / (1 - α) = 1 / (1 - α) + 1 / (1 - α) := by ring
    linarith
  calc 9 / 4 * (α / 2) ^ 2 * (1 + 1 / (1 - α)) ≤ 9 / 4 * (α / 2) ^ 2 * (2 / (1 - α)) :=
        mul_le_mul_of_nonneg_left this (by positivity)
    _ = 9 * α ^ 2 / (8 * (1 - α)) := by field_simp; ring

theorem sum_sq_gb_neg_half_le {α : ℝ} (h0 : 0 ≤ α) (h1 : α < 1) (N : ℕ) :
    ∑ s ∈ range N, gb (s + 1) (-(α / 2)) ^ 2 ≤ α ^ 2 / 2 := by
  refine (sum_sq_gb_neg_le (θ := α / 2) (by linarith) (by linarith) N).trans (le_of_eq ?_)
  ring

theorem odd_step_numeric {α a₁ b₁ a₂ b₂ : ℝ} (h0 : 0 ≤ α) (h1 : α < 1)
    (ha₁ : 0 ≤ a₁) (hb₁ : 0 ≤ b₁) (ha₂ : 0 ≤ a₂) (hb₂ : 0 ≤ b₂)
    (ha₁' : a₁ ≤ 9 * α ^ 2 / (8 * (1 - α))) (hb₁' : b₁ ≤ α ^ 2 / 2)
    (ha₂' : a₂ ≤ 9 * α ^ 2 / (8 * (1 - α))) (hb₂' : b₂ ≤ α ^ 2 / 2) :
    (a₁ + b₁) * (1 / 4 * (1 + b₂ + (1 + a₂))) ≤ (α / (1 - α)) ^ 2 ∧
      2 * (1 / 4 * (b₂ + a₂)) ≤ (α / (1 - α)) ^ 2 := by
  set t := 1 - α with ht_def
  have ht : 0 < t := by linarith
  have ht1 : t ≤ 1 := by linarith
  have key : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a ≤ 9 * α ^ 2 / (8 * t) → b ≤ α ^ 2 / 2 →
      (a + b) * t ≤ 2 * α ^ 2 := by
    intro a b ha hb ha' hb'
    have h1 : a * t ≤ 9 * α ^ 2 / 8 := by
      have : 9 * α ^ 2 / (8 * t) = (9 * α ^ 2 / 8) / t := by field_simp
      rw [this, le_div_iff₀ ht] at ha'; exact ha'
    have h2 : b * t ≤ b := mul_le_of_le_one_right hb ht1
    nlinarith
  have hX := key a₁ b₁ ha₁ hb₁ ha₁' hb₁'
  have hY0 := key a₂ b₂ ha₂ hb₂ ha₂' hb₂'
  have hαα : α ^ 2 ≤ α := by nlinarith
  have hY : 1 / 4 * (1 + b₂ + (1 + a₂)) * t ≤ 1 / 2 := by nlinarith
  have hX0 : 0 ≤ a₁ + b₁ := by linarith
  have hY1 : 0 ≤ 1 / 4 * (1 + b₂ + (1 + a₂)) := by linarith
  rw [div_pow]
  constructor
  · rw [le_div_iff₀ (by positivity)]
    have := mul_le_mul hX hY (by positivity) (by positivity)
    nlinarith
  · rw [le_div_iff₀ (by positivity)]
    have htt : t ^ 2 ≤ t := by nlinarith
    have h3 : 2 * (1 / 4 * (b₂ + a₂)) * t ^ 2 ≤ 2 * (1 / 4 * (b₂ + a₂)) * t :=
      mul_le_mul_of_nonneg_left htt (by linarith)
    nlinarith

theorem ind_odd (n m : ℕ) (hm : m < n) :
    ind n (2 * m + 1) = ind n (2 * m) + Pi.single (Sum.inl ⟨m, hm⟩) 1 := by
  funext x
  cases x with
  | inl j =>
    have e1 : (2 * (j : ℕ) < 2 * m + 1) ↔ ((j : ℕ) < m ∨ (j : ℕ) = m) := by omega
    have e2 : (2 * (j : ℕ) < 2 * m) ↔ (j : ℕ) < m := by omega
    simp only [ind, pos, Sum.elim_inl, Pi.add_apply, Pi.single_apply, Sum.inl.injEq, Fin.ext_iff,
      e1, e2, Fin.val_mk]
    rcases lt_trichotomy (j : ℕ) m with h | h | h
    · simp [h, h.ne]
    · simp [h]
    · simp [h.ne', not_lt.mpr h.le]
  | inr j =>
    simp only [ind, pos, Sum.elim_inr, Pi.add_apply, Pi.single_apply, reduceCtorEq, ite_false,
      add_zero]
    exact if_congr (by omega) rfl rfl

theorem ind_odd_of_le (n m : ℕ) (hm : n ≤ m) : ind n (2 * m + 1) = ind n (2 * m) := by
  funext x
  have := pos_lt n x
  simp only [ind]
  rw [if_pos (by omega), if_pos (by omega)]

theorem multD_single (n : ℕ) (α : ℝ) (x : Fin n ⊕ Fin n) :
    multD n α (Pi.single x 1) = vecMulVec (fun y => Smat n α y x) (fun y => Sinv n α x y) := by
  ext i j
  rw [multD, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Pi.single_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, vecMulVec_apply]

theorem vecMulVec_sub_sub {ι : Type*} (c c₀ r r₀ : ι → ℂ) :
    vecMulVec c r - vecMulVec c₀ r₀ = vecMulVec (c - c₀) r + vecMulVec c₀ (r - r₀) := by
  ext i j; simp [vecMulVec_apply]; ring

/-- The rank-one odd step: `‖E - F‖ ≤ 2α/(1-α)`. -/
theorem norm_odd_step_le (n : ℕ) {α : ℝ} (h0 : 0 ≤ α) (h1 : α < 1) (x : Fin n) :
    ‖opE (multD n α (Pi.single (Sum.inl x) 1)) - opE (multD n 0 (Pi.single (Sum.inl x) 1))‖
      ≤ 2 * (α / (1 - α)) := by
  rw [← opE_sub, multD_single, multD_single, vecMulVec_sub_sub]
  set c : Fin n ⊕ Fin n → ℂ := fun y => Smat n α y (Sum.inl x) with hc
  set c₀ : Fin n ⊕ Fin n → ℂ := fun y => Smat n 0 y (Sum.inl x) with hc₀
  set r : Fin n ⊕ Fin n → ℂ := fun y => Sinv n α (Sum.inl x) y with hr
  set r₀ : Fin n ⊕ Fin n → ℂ := fun y => Sinv n 0 (Sum.inl x) y with hr₀
  have hhalf : ∀ z : ℂ, ‖(1 / 2 : ℂ) * z‖ ^ 2 = 1 / 4 * ‖z‖ ^ 2 := by
    intro z; rw [norm_mul, mul_pow]; norm_num
  have hcc : ∑ y, ‖(c - c₀) y‖ ^ 2 = ∑ s ∈ range (n - (x + 1)), gb (s + 1) (α / 2) ^ 2
      + ∑ s ∈ range (n - (x + 1)), gb (s + 1) (-(α / 2)) ^ 2 := by
    rw [Fintype.sum_sum_type, ← sum_col, ← sum_col]
    simp [hc, hc₀, Smat_eq, toepM_zero]
  have hrr : ∑ y, ‖(r - r₀) y‖ ^ 2 = 1 / 4 * (∑ s ∈ range x, gb (s + 1) (-(α / 2)) ^ 2
      + ∑ s ∈ range x, gb (s + 1) (α / 2) ^ 2) := by
    rw [Fintype.sum_sum_type, ← sum_row_sub, ← sum_row_sub, mul_add, mul_sum, mul_sum]
    simp only [hr, hr₀, Sinv_eq, Pi.sub_apply, Matrix.smul_apply, fromBlocks_apply₁₁,
      fromBlocks_apply₁₂, smul_eq_mul, ← mul_sub, hhalf]
    simp [toepM_zero]
  have hr2 : ∑ y, ‖r y‖ ^ 2 = 1 / 4 * (1 + ∑ s ∈ range x, gb (s + 1) (-(α / 2)) ^ 2
      + (1 + ∑ s ∈ range x, gb (s + 1) (α / 2) ^ 2)) := by
    rw [Fintype.sum_sum_type, ← sum_row, ← sum_row, mul_add, mul_sum, mul_sum]
    simp only [hr, Sinv_eq, Matrix.smul_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
      smul_eq_mul, hhalf]
  have hc02 : ∑ y, ‖c₀ y‖ ^ 2 = 2 := by
    rw [Fintype.sum_sum_type]
    simp [hc₀, Smat_eq, toepM_zero, Matrix.one_apply]
    have h1 : ∀ y : Fin n, ‖(if y = x then (1 : ℂ) else 0)‖ ^ 2 = if y = x then 1 else 0 := by
      intro y; split_ifs <;> simp
    simp only [h1, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    norm_num
  have hnum := odd_step_numeric h0 h1 (sum_nonneg fun _ _ => sq_nonneg _)
    (sum_nonneg fun _ _ => sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)
    (sum_nonneg fun _ _ => sq_nonneg _)
    (sum_sq_gb_half_le h0 h1 (n - (x + 1))) (sum_sq_gb_neg_half_le h0 h1 (n - (x + 1)))
    (sum_sq_gb_half_le h0 h1 x) (sum_sq_gb_neg_half_le h0 h1 x)
  have hε : 0 ≤ α / (1 - α) := div_nonneg h0 (by linarith)
  rw [opE_add]
  refine (norm_add_le _ _).trans ?_
  rw [two_mul]
  refine add_le_add ((norm_opE_vecMulVec_le _ _).trans ?_) ((norm_opE_vecMulVec_le _ _).trans ?_)
  · refine (sq_le_sq₀ (by positivity) hε).mp ?_
    rw [mul_pow, normSq_toLp, normSq_toLp, hcc, hr2]
    exact hnum.1
  · refine (sq_le_sq₀ (by positivity) hε).mp ?_
    rw [mul_pow, normSq_toLp, normSq_toLp, hc02, hrr]
    exact hnum.2

/-! ## Proposition 2.1 -/

theorem multD_zero_eq (n : ℕ) (d : Fin n ⊕ Fin n → ℂ) :
    multD n 0 d = Ublk n * diagonal d * ((1 / 2 : ℂ) • Ublk n) := by
  rw [multD_factor]; simp [toepM_zero]

/-- The partial-sum projections of `P_{n,k}` deviate from the orthogonal projections
`Q_{n,k}` (the case `α = 0`) by at most `5α/(1-α)`. -/
theorem norm_psp_sub_le (n k : ℕ) {α : ℝ} (h0 : 0 ≤ α) (h1 : α < 1) :
    ‖psp n α k - psp n 0 k‖ ≤ 5 * α / (1 - α) := by
  have h3 : 3 * α / (1 - α) ≤ 5 * α / (1 - α) :=
    div_le_div_of_nonneg_right (by linarith) (by linarith)
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' k
  · exact (norm_psp_even_sub_le n m h0 h1).trans h3
  · by_cases hm : m < n
    · have e : ∀ β, psp n β (2 * m + 1) =
          psp n β (2 * m) + opE (multD n β (Pi.single (Sum.inl ⟨m, hm⟩) 1)) := by
        intro β; rw [psp, psp, ind_odd n m hm, multD_add, opE_add]
      rw [e, e, add_sub_add_comm]
      refine (norm_add_le _ _).trans ?_
      have h5 : 5 * α / (1 - α) = 3 * α / (1 - α) + 2 * (α / (1 - α)) := by ring
      rw [h5]
      exact add_le_add (norm_psp_even_sub_le n m h0 h1) (norm_odd_step_le n h0 h1 ⟨m, hm⟩)
    · rw [psp, psp, ind_odd_of_le n m (by omega)]
      exact (norm_psp_even_sub_le n m h0 h1).trans h3

/-- For `α = 0` the basis is orthogonal and `‖Q_{n,k}‖ ≤ 1`. -/
theorem norm_psp_zero_le (n k : ℕ) : ‖psp n 0 k‖ ≤ 1 := by
  rw [psp, multD_zero_eq]
  exact norm_opE_core_le n _ zero_le_one fun x => by simp only [ind]; split_ifs <;> simp

/-- **Proposition 2.1**, partial sums: `‖P_{n,k}‖ ≤ 1 + 5α/(1-α)`. -/
theorem norm_psp_le (n k : ℕ) {α : ℝ} (h0 : 0 ≤ α) (h1 : α < 1) :
    ‖psp n α k‖ ≤ 1 + 5 * α / (1 - α) := by
  calc ‖psp n α k‖ = ‖psp n 0 k + (psp n α k - psp n 0 k)‖ := by rw [add_sub_cancel]
    _ ≤ ‖psp n 0 k‖ + ‖psp n α k - psp n 0 k‖ := norm_add_le _ _
    _ ≤ 1 + 5 * α / (1 - α) := add_le_add (norm_psp_zero_le n k) (norm_psp_sub_le n k h0 h1)

/-- **Proposition 2.1**, partial sums: `‖P_{n,k}‖ ≤ 5/(1-α)`. -/
theorem norm_psp_le' (n k : ℕ) {α : ℝ} (h0 : 0 ≤ α) (h1 : α < 1) :
    ‖psp n α k‖ ≤ 5 / (1 - α) := by
  refine (norm_psp_le n k h0 h1).trans (le_of_eq_of_le ?_ (div_le_div_of_nonneg_right
    (show 1 - α + 5 * α ≤ 5 by linarith) (by linarith)))
  field_simp

theorem norm_mult_zero_le (n : ℕ) (ξ : ℕ → ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hξ : ∀ p < 2 * n, ‖ξ p‖ ≤ M) : ‖mult n 0 ξ‖ ≤ M := by
  rw [mult, multD_zero_eq]
  exact norm_opE_core_le n _ hM fun x => hξ _ (pos_lt n x)

/-- **Proposition 2.1**, first multiplier bound: `‖Δ_ξ‖ ≤ 4 n^α max |ξ_j|`. -/
theorem norm_mult_le_max (n : ℕ) (hn : 1 ≤ n) {α : ℝ} (h0 : 0 ≤ α) (h1 : α < 1) (ξ : ℕ → ℂ)
    {M : ℝ} (hξ : ∀ p < 2 * n, ‖ξ p‖ ≤ M) : ‖mult n α ξ‖ ≤ 4 * (n : ℝ) ^ α * M := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hξ 0 (by omega))
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hx1 : 1 ≤ (n : ℝ) ^ (α / 2) := one_le_rpow hn1 (by linarith)
  have hpos : 0 ≤ 2 * (n : ℝ) ^ (α / 2) := by positivity
  have ha : ‖opE (toepM n (α / 2))‖ ≤ 2 * (n : ℝ) ^ (α / 2) :=
    norm_toep_le n hn (by linarith) (by linarith)
  have hb : ‖opE (toepM n (-(α / 2)))‖ ≤ 2 * (n : ℝ) ^ (α / 2) :=
    (norm_toep_neg_le n (θ := α / 2) (by linarith) (by linarith)).trans (by linarith)
  have hX := norm_opE_fromBlocks_diag_le _ _ hpos ha hb
  have hY := norm_opE_fromBlocks_diag_le _ _ hpos hb ha
  have hC := norm_opE_core_le n (fun x => ξ (pos n x)) hM fun x => hξ _ (pos_lt n x)
  rw [mult, multD_factor, opE_mul, opE_mul]
  have hx : (n : ℝ) ^ (α / 2) * (n : ℝ) ^ (α / 2) = (n : ℝ) ^ α := by
    rw [← rpow_add (by linarith)]; ring_nf
  calc _ ≤ ‖opE (fromBlocks (toepM n (α / 2)) 0 0 (toepM n (-(α / 2))))‖ *
        ‖opE (Ublk n * diagonal (fun x => ξ (pos n x)) * ((1 / 2 : ℂ) • Ublk n))‖ *
        ‖opE (fromBlocks (toepM n (-(α / 2))) 0 0 (toepM n (α / 2)))‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ (2 * (n : ℝ) ^ (α / 2)) * M * (2 * (n : ℝ) ^ (α / 2)) :=
        mul_le_mul (mul_le_mul hX hC (norm_nonneg _) hpos) hY (norm_nonneg _) (by positivity)
    _ = 4 * (n : ℝ) ^ α * M := by linear_combination (4 * M) * hx

theorem tele_sum (f : ℕ → ℂ) (p N : ℕ) (h : p ≤ N) :
    ∑ k ∈ range N, (f k - f (k + 1)) * (if p < k + 1 then 1 else 0) = f p - f N := by
  simp only [mul_ite, mul_one, mul_zero]
  rw [← sum_filter]
  have : (range N).filter (fun k => p < k + 1) = Ico p N := by
    ext k; simp only [mem_filter, mem_range, mem_Ico]; omega
  rw [this, sum_Ico_eq_sum_range]
  have h2 := sum_range_sub' (fun s => f (p + s)) (N - p)
  beta_reduce at h2
  rw [show p + (N - p) = N by omega, add_zero] at h2
  rw [← h2]
  refine sum_congr rfl fun s _ => ?_
  rw [add_assoc]

/-- Abel summation of a diagonal along the ordering of the basis. -/
theorem abel_decomp (n : ℕ) (hn : 1 ≤ n) (ξ : ℕ → ℂ) :
    (fun x => ξ (pos n x)) = ∑ k ∈ range (2 * n - 1), (ξ k - ξ (k + 1)) • ind n (k + 1)
      + ξ (2 * n - 1) • (fun _ => (1 : ℂ)) := by
  funext x
  have hp := pos_lt n x
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_one, ind]
  rw [tele_sum ξ (pos n x) (2 * n - 1) (by omega)]
  ring

theorem mult_sub_mult_zero (n : ℕ) (hn : 1 ≤ n) (α : ℝ) (ξ : ℕ → ℂ) :
    mult n α ξ - mult n 0 ξ = ∑ k ∈ range (2 * n - 1),
      (ξ k - ξ (k + 1)) • (psp n α (k + 1) - psp n 0 (k + 1)) := by
  have hL : ∀ β, multD n β (fun x => ξ (pos n x)) = ∑ k ∈ range (2 * n - 1),
      (ξ k - ξ (k + 1)) • multD n β (ind n (k + 1)) + ξ (2 * n - 1) • 1 := by
    intro β
    have e : ∀ d, multL n β d = multD n β d := fun d => rfl
    rw [abel_decomp n hn ξ, ← e, map_add, map_sum, map_smul]
    simp only [e, multD_one, multD_smul]
  rw [mult, mult, hL, hL, opE_add, opE_add, opE_sum, opE_sum, add_sub_add_right_eq_sub,
    ← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [opE_smul, opE_smul, smul_sub]
  rfl

/-- **Proposition 2.1**, second multiplier bound:
`‖Δ_ξ‖ ≤ max |ξ_j| + 5α/(1-α) ∑_j |ξ_j - ξ_{j+1}|`. -/
theorem norm_mult_le_variation (n : ℕ) (hn : 1 ≤ n) {α : ℝ} (h0 : 0 ≤ α) (h1 : α < 1)
    (ξ : ℕ → ℂ) {M : ℝ} (hξ : ∀ p < 2 * n, ‖ξ p‖ ≤ M) :
    ‖mult n α ξ‖ ≤ M + 5 * α / (1 - α) * ∑ k ∈ range (2 * n - 1), ‖ξ k - ξ (k + 1)‖ := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hξ 0 (by omega))
  have hdiff : ‖mult n α ξ - mult n 0 ξ‖ ≤
      5 * α / (1 - α) * ∑ k ∈ range (2 * n - 1), ‖ξ k - ξ (k + 1)‖ := by
    rw [mult_sub_mult_zero n hn, mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)
    rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right (norm_psp_sub_le n (k + 1) h0 h1) (norm_nonneg _)
  calc ‖mult n α ξ‖ = ‖mult n 0 ξ + (mult n α ξ - mult n 0 ξ)‖ := by rw [add_sub_cancel]
    _ ≤ _ := norm_add_le _ _
    _ ≤ _ := add_le_add (norm_mult_zero_le n ξ hM hξ) hdiff

theorem diagonal_neg_one (n : ℕ) : diagonal (fun _ : Fin n => (-1 : ℂ)) = -1 := by
  rw [← diagonal_one, diagonal_neg]

theorem core_alt (n : ℕ) :
    Ublk n * fromBlocks (-1) 0 0 1 * ((1 / 2 : ℂ) • Ublk n) = fromBlocks 0 (-1) (-1) 0 := by
  rw [Matrix.mul_smul, Ublk, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_smul]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_neg, Matrix.neg_mul, neg_neg,
    Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, add_neg_cancel, neg_add_cancel,
    smul_zero, half_smul_add_self]

theorem multD_alt (n : ℕ) (α : ℝ) :
    multD n α (fun x => -(-1 : ℂ) ^ pos n x) = fromBlocks 0 (-toepM n α) (-toepM n (-α)) 0 := by
  have hd : (fun x => -(-1 : ℂ) ^ pos n x) = Sum.elim (fun _ => (-1 : ℂ)) (fun _ => 1) := by
    funext x
    cases x with
    | inl j => simp [pos, pow_mul]
    | inr j => simp [pos, pow_succ, pow_mul]
  rw [multD_factor, hd, ← fromBlocks_diagonal, diagonal_neg_one, diagonal_one, core_alt,
    fromBlocks_multiply, fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_neg, Matrix.neg_mul, neg_neg,
    Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, neg_zero]
  rw [toepM_mul, toepM_mul, add_halves, ← neg_add, add_halves]

/-- **Proposition 2.1**, alternating signs: `n^α/2 ≤ ‖Δ_±‖ ≤ 2 n^α`, where
`Δ_± z_j = (-1)^j z_j` (indices counted from `1`). -/
theorem norm_mult_alt (n : ℕ) (hn : 1 ≤ n) {α : ℝ} (h0 : 0 ≤ α) (h1 : α < 1) :
    (n : ℝ) ^ α / 2 ≤ ‖mult n α (fun p => -(-1 : ℂ) ^ p)‖ ∧
      ‖mult n α (fun p => -(-1 : ℂ) ^ p)‖ ≤ 2 * (n : ℝ) ^ α := by
  simp only [mult]
  rw [multD_alt]
  constructor
  · have h := norm_opE_le_fromBlocks_anti (-toepM n α) (-toepM n (-α))
    rw [opE_neg, norm_neg] at h
    exact (norm_toep_ge n hn h0 h1).trans h
  · refine norm_opE_fromBlocks_anti_le _ _ (by positivity) ?_ ?_
    · rw [opE_neg, norm_neg]; exact norm_toep_le n hn h0 h1
    · rw [opE_neg, norm_neg]
      have := one_le_rpow (by exact_mod_cast hn : (1 : ℝ) ≤ n) h0
      exact (norm_toep_neg_le n h0 h1).trans (by linarith)

/-- For `α = 0` the basis is `z_{2j-1} = (e_j, e_j)`, `z_{2j} = (e_j, -e_j)` (unnormalized). -/
theorem basisVec_zero (n : ℕ) (j : Fin n) :
    basisVec n 0 (Sum.inl j) = Sum.elim (Pi.single j 1) (Pi.single j 1) ∧
      basisVec n 0 (Sum.inr j) = Sum.elim (Pi.single j 1) (-Pi.single j 1) := by
  constructor <;> funext y <;> cases y <;>
    simp [basisVec, Smat_eq, toepM_zero, Matrix.one_apply, Pi.single_apply]

/-- **Proposition 2.1** (Lorist–Meyries–Veraar, arXiv:2608.06272v3), collected. For
`0 ≤ α < 1` and `n ≥ 1` the columns `z_x` of `Smat n α` form a basis of `ℂ^{2n}` on which
`P_{n,k}` and `Δ_ξ` act diagonally, and the stated bounds hold. -/
theorem toeplitz_basis (n : ℕ) (hn : 1 ≤ n) {α : ℝ} (h0 : 0 ≤ α) (h1 : α < 1) :
    (Smat n α * Sinv n α = 1 ∧ Sinv n α * Smat n α = 1) ∧
    (∀ (d : Fin n ⊕ Fin n → ℂ) (x : Fin n ⊕ Fin n),
      multD n α d *ᵥ basisVec n α x = d x • basisVec n α x) ∧
    (∀ k, ‖psp n α k‖ ≤ 1 + 5 * α / (1 - α) ∧ 1 + 5 * α / (1 - α) ≤ 5 / (1 - α)) ∧
    (∀ (ξ : ℕ → ℂ) (M : ℝ), (∀ p < 2 * n, ‖ξ p‖ ≤ M) →
      ‖mult n α ξ‖ ≤ min (4 * (n : ℝ) ^ α * M)
        (M + 5 * α / (1 - α) * ∑ k ∈ range (2 * n - 1), ‖ξ k - ξ (k + 1)‖)) ∧
    ((n : ℝ) ^ α / 2 ≤ ‖mult n α (fun p => -(-1 : ℂ) ^ p)‖ ∧
      ‖mult n α (fun p => -(-1 : ℂ) ^ p)‖ ≤ 2 * (n : ℝ) ^ α) := by
  refine ⟨⟨Smat_mul_Sinv n α, Sinv_mul_Smat n α⟩, multD_mulVec_basisVec n α, fun k => ⟨norm_psp_le n k h0 h1, ?_⟩,
    fun ξ M hξ => le_min (norm_mult_le_max n hn h0 h1 ξ hξ)
      (norm_mult_le_variation n hn h0 h1 ξ hξ), norm_mult_alt n hn h0 h1⟩
  rw [le_div_iff₀ (by linarith), add_mul, div_mul_cancel₀ _ (by linarith)]
  linarith

/-! ## The critical parameter `θ = 1/2` (`α = 1`)

Lemma A.4 needs `|θ| < 1/2`. At `θ = 1/2` the bound `6|θ|/(1 - 4θ²)` blows up, and the
perturbation norms themselves are unbounded: they grow at least like `log k / 16`. -/

/-- Harmonic numbers `H_m = ∑_{a < m} 1/(a+1)`. -/
noncomputable def harm (m : ℕ) : ℝ := ∑ a ∈ range m, 1 / ((a : ℝ) + 1)

theorem harm_nonneg (m : ℕ) : 0 ≤ harm m :=
  sum_nonneg fun a _ => by positivity

theorem harm_sq_le (m : ℕ) :
    harm m ^ 2 ≤ 2 * ∑ x ∈ range m, harm (x + 1) / ((x : ℝ) + 1) := by
  induction m with
  | zero => simp [harm]
  | succ m ih =>
    rw [sum_range_succ]
    have hs : harm (m + 1) = harm m + 1 / ((m : ℝ) + 1) := by
      simp [harm, sum_range_succ]
    rw [hs]
    have ht : 0 < 1 / ((m : ℝ) + 1) := by positivity
    have h0 := harm_nonneg m
    have e : (harm m + 1 / ((m : ℝ) + 1)) / ((m : ℝ) + 1)
        = harm m * (1 / ((m : ℝ) + 1)) + (1 / ((m : ℝ) + 1)) ^ 2 := by ring
    rw [e]
    nlinarith

/-- Lower bound for the central coefficients: `a_r(1/2) ≥ 1/(2√(r+1))`, and
`a_{r+1}(1/2) ≥ 1/(2√(r+1))`. -/
theorem gb_half_succ_ge (r : ℕ) : 1 / (2 * √((r : ℝ) + 1)) ≤ gb (r + 1) (1 / 2) := by
  have h := rpow_le_gb (θ := 1 / 2) (by norm_num) (by norm_num) r
  have hpos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  have e : ((r : ℝ) + 1) ^ ((1 : ℝ) / 2 - 1) = 1 / √((r : ℝ) + 1) := by
    rw [show (1 : ℝ) / 2 - 1 = -(1 / 2) by norm_num, Real.rpow_neg hpos.le,
      ← Real.sqrt_eq_rpow, one_div]
  rw [e] at h
  calc 1 / (2 * √((r : ℝ) + 1)) = 1 / 2 * (1 / √((r : ℝ) + 1)) := by
        rw [one_div_mul_one_div]
    _ ≤ _ := h

theorem gb_half_ge (r : ℕ) : 1 / (2 * √((r : ℝ) + 1)) ≤ gb r (1 / 2) := by
  rcases r with _ | r
  · simp only [gb_zero, Nat.cast_zero, zero_add, Real.sqrt_one, mul_one]; norm_num
  · refine le_trans ?_ (gb_half_succ_ge r)
    apply one_div_le_one_div_of_le (by positivity)
    gcongr
    push_cast; linarith

/-- The pointwise estimate for the critical kernel: for `p ≥ 1` and `q + 1 ≤ p`,
`p^{-1/2} M_{p,q} (q+1)^{-1/2} ≥ 1/(8 p (q+1))`. -/
theorem kerPQ_half_test (p q : ℕ) (hp : 1 ≤ p) (hqp : q + 1 ≤ p) :
    1 / (8 * (p : ℝ) * ((q : ℝ) + 1)) ≤
      1 / √(p : ℝ) * kerPQ (1 / 2) p q * (1 / √((q : ℝ) + 1)) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have hq0 : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  have hqp' : (q : ℝ) + 1 ≤ p := by exact_mod_cast hqp
  set sp := √(p : ℝ) with hsp
  set sq := √((q : ℝ) + 1) with hsq
  have hsp0 : 0 < sp := Real.sqrt_pos.2 hp0
  have hsq0 : 0 < sq := Real.sqrt_pos.2 hq0
  have hsp2 : sp ^ 2 = p := Real.sq_sqrt hp0.le
  have hsq2 : sq ^ 2 = (q : ℝ) + 1 := Real.sq_sqrt hq0.le
  have g1 : 1 / (2 * sp) ≤ gb p (1 / 2) := by
    obtain ⟨r, rfl⟩ : ∃ r, p = r + 1 := ⟨p - 1, by omega⟩
    have := gb_half_succ_ge r
    simpa [hsp] using this
  have g2 : 1 / (2 * sq) ≤ gb q (1 - 1 / 2) := by
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]; exact gb_half_ge q
  have hpq : (0 : ℝ) < p + q := by positivity
  have hfrac : 0 ≤ (p : ℝ) / ((p : ℝ) + q) := by positivity
  have hstep : 1 / sp * ((p : ℝ) / ((p : ℝ) + q) * (1 / (2 * sp)) * (1 / (2 * sq))) * (1 / sq)
      ≤ 1 / sp * kerPQ (1 / 2) p q * (1 / sq) := by
    unfold kerPQ
    have hg1 : 0 ≤ gb p (1 / 2) := gb_nonneg (by norm_num) p
    gcongr
  refine le_trans ?_ hstep
  have e : 1 / sp * ((p : ℝ) / ((p : ℝ) + q) * (1 / (2 * sp)) * (1 / (2 * sq))) * (1 / sq)
      = 1 / (4 * ((p : ℝ) + q) * ((q : ℝ) + 1)) := by
    field_simp
    rw [show sp ^ 2 = sp * sp by ring] at hsp2
    rw [show sq ^ 2 = sq * sq by ring] at hsq2
    nlinarith [hsp2, hsq2]
  rw [e]
  apply one_div_le_one_div_of_le (by positivity)
  have : (p : ℝ) + q ≤ 2 * p := by linarith
  nlinarith

/-- Test vectors for the critical parameter. -/
noncomputable def testU (k j : ℕ) : ℝ := if j < k then 1 / √((k - j : ℕ) : ℝ) else 0
noncomputable def testV (k i : ℕ) : ℝ := if k ≤ i then 1 / √((i + 1 - k : ℕ) : ℝ) else 0
noncomputable def testL (k i j : ℕ) : ℝ :=
  if k ≤ i ∧ j < k ∧ k - j ≤ i + 1 - k then 1 / (8 * ((i + 1 - k : ℕ) : ℝ) * ((k - j : ℕ) : ℝ))
  else 0

theorem harm_reflect (k : ℕ) : ∑ j ∈ range k, 1 / ((k - j : ℕ) : ℝ) = harm k := by
  rw [harm, ← sum_range_reflect (fun a => 1 / ((a : ℝ) + 1)) k]
  apply sum_congr rfl
  intro j hj
  rw [mem_range] at hj
  congr 1
  rw [show k - j = (k - 1 - j) + 1 by omega]; push_cast; ring

theorem sum_testU_sq (k : ℕ) : ∑ j ∈ range (2 * k), testU k j ^ 2 = harm k := by
  rw [two_mul, sum_range_add]
  have h2 : ∑ x ∈ range k, testU k (k + x) ^ 2 = 0 :=
    sum_eq_zero fun x _ => by simp [testU]
  rw [h2, add_zero, ← harm_reflect]
  apply sum_congr rfl
  intro j hj
  rw [mem_range] at hj
  have hc : (0 : ℝ) < ((k - j : ℕ) : ℝ) := by exact_mod_cast (show 0 < k - j by omega)
  simp only [testU, if_pos hj, div_pow, one_pow, Real.sq_sqrt hc.le]

theorem sum_testV_sq (k : ℕ) : ∑ i ∈ range (2 * k), testV k i ^ 2 = harm k := by
  rw [two_mul, sum_range_add]
  have h1 : ∑ x ∈ range k, testV k x ^ 2 = 0 :=
    sum_eq_zero fun x hx => by
      rw [mem_range] at hx; simp [testV, show ¬ k ≤ x by omega]
  rw [h1, zero_add, harm]
  apply sum_congr rfl
  intro x _
  have e : k + x + 1 - k = x + 1 := by omega
  have hc : (0 : ℝ) < (x : ℝ) + 1 := by positivity
  simp only [testV, if_pos (show k ≤ k + x by omega), e, div_pow, one_pow]
  push_cast
  rw [Real.sq_sqrt hc.le]

theorem sum_testL (k : ℕ) :
    ∑ i ∈ range (2 * k), ∑ j ∈ range (2 * k), testL k i j
      = ∑ x ∈ range k, harm (x + 1) / (8 * ((x : ℝ) + 1)) := by
  rw [two_mul, sum_range_add]
  have h1 : ∑ i ∈ range k, ∑ j ∈ range (k + k), testL k i j = 0 :=
    sum_eq_zero fun i hi => sum_eq_zero fun j _ => by
      rw [mem_range] at hi; simp [testL, show ¬ k ≤ i by omega]
  rw [h1, zero_add]
  apply sum_congr rfl
  intro x hx
  rw [mem_range] at hx
  rw [sum_range_add]
  have h2 : ∑ y ∈ range k, testL k (k + x) (k + y) = 0 :=
    sum_eq_zero fun y _ => by simp [testL]
  rw [h2, add_zero]
  have e : k + x + 1 - k = x + 1 := by omega
  -- reflect the inner index
  rw [← sum_range_reflect (fun j => testL k (k + x) j) k]
  have hterm : ∀ a ∈ range k, testL k (k + x) (k - 1 - a)
      = if a < x + 1 then 1 / (8 * ((x : ℝ) + 1)) * (1 / ((a : ℝ) + 1)) else 0 := by
    intro a ha
    rw [mem_range] at ha
    have e2 : k - (k - 1 - a) = a + 1 := by omega
    simp only [testL, e, e2]
    by_cases hax : a < x + 1
    · rw [if_pos ⟨by omega, by omega, by omega⟩, if_pos hax]
      push_cast; field_simp
    · rw [if_neg (by omega), if_neg hax]
  rw [sum_congr rfl hterm, ← sum_filter]
  have hf : (range k).filter (· < x + 1) = range (x + 1) := by
    ext a; simp only [mem_filter, mem_range]; omega
  rw [hf, ← mul_sum, harm]
  ring


theorem inner_toLp_mapMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → ℝ) :
    @inner ℂ _ _ (WithLp.toLp 2 (fun i => ((v i : ℝ) : ℂ)) : EuclideanSpace ℂ (Fin n))
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (Complex.ofRealHom.mapMatrix A)
        (WithLp.toLp 2 (fun j => ((u j : ℝ) : ℂ))))
      = ((∑ i, ∑ j, v i * A i j * u j : ℝ) : ℂ) := by
  rw [PiLp.inner_apply]
  simp only [Matrix.toEuclideanCLM_toLp, PiLp.toLp_apply, Matrix.mulVec, dotProduct,
    RingHom.mapMatrix_apply, Matrix.map_apply, Complex.ofRealHom_eq_coe]
  push_cast
  apply Finset.sum_congr rfl; intro i _
  simp [Finset.mul_sum, mul_comm, mul_left_comm]

theorem kerPQ_half_nonneg (p q : ℕ) : 0 ≤ kerPQ (1 / 2) p q := by
  unfold kerPQ
  have h1 := gb_nonneg (θ := 1 / 2) (by norm_num) p
  have h2 := gb_nonneg (θ := 1 - 1 / 2) (by norm_num) q
  positivity

theorem testU_nonneg (k j : ℕ) : 0 ≤ testU k j := by
  unfold testU; split_ifs <;> positivity

theorem testV_nonneg (k i : ℕ) : 0 ≤ testV k i := by
  unfold testV; split_ifs <;> positivity

theorem testL_le (k : ℕ) (hk : 1 ≤ k) (i j : Fin (2 * k)) :
    testL k i j ≤ testV k i *
      (toepR (2 * k) (1 / 2) * projR (2 * k) k * toepR (2 * k) (-(1 / 2)) - projR (2 * k) k) i j
        * testU k j := by
  rw [perturbR_apply (2 * k) k hk (1 / 2) i j]
  by_cases h : k ≤ (i : ℕ) ∧ (j : ℕ) < k ∧ k - (j : ℕ) ≤ (i : ℕ) + 1 - k
  · obtain ⟨h1, h2, h3⟩ := h
    rw [if_pos ⟨h1, h2⟩]
    simp only [testL, testV, testU, h1, h2, h3, and_self, ite_true]
    set p := (i : ℕ) + 1 - k with hp
    set q := k - 1 - (j : ℕ) with hq
    have hkj : k - (j : ℕ) = q + 1 := by omega
    rw [hkj]
    push_cast
    exact kerPQ_half_test p q (by omega) (by omega)
  · have h0 : testL k i j = 0 := by
      simp only [testL]; rw [if_neg h]
    rw [h0]
    have hA : 0 ≤ (if k ≤ (i : ℕ) ∧ (j : ℕ) < k then
        kerPQ (1 / 2) ((i : ℕ) + 1 - k) (k - 1 - (j : ℕ)) else 0) := by
      split_ifs
      · exact kerPQ_half_nonneg _ _
      · exact le_rfl
    have := testV_nonneg k i
    have := testU_nonneg k j
    positivity

/-- **Failure of Lemma A.4 at the critical parameter `θ = 1/2` (`α = 1`).** The prefix-projection
perturbation is not uniformly bounded: `‖T_{2k}(1/2) Π_{2k,k} T_{2k}(-1/2) - Π_{2k,k}‖ ≥ H_k / 16`,
where `H_k = ∑_{a < k} 1/(a+1)` is the harmonic number. The proof tests the operator against the
vectors `((k-j)^{-1/2})_{j<k}` and `((i+1-k)^{-1/2})_{k ≤ i < 2k}`, using
`a_r(1/2) ≥ 1/(2√(r+1))` and `∑_{p ≤ k} H_p/p ≥ H_k²/2`. -/
theorem toeplitz_critical_half_lower (k : ℕ) :
    harm k / 16 ≤
      ‖toep (2 * k) (1 / 2) * proj (2 * k) k * toep (2 * k) (-(1 / 2)) - proj (2 * k) k‖ := by
  rcases Nat.eq_zero_or_pos k with hk0 | hkpos
  · subst hk0; simp [harm]
  have hk : 1 ≤ k := hkpos
  set n := 2 * k with hn
  set A := toepR n (1 / 2) * projR n k * toepR n (-(1 / 2)) - projR n k with hA
  have hmat : toep n (1 / 2) * proj n k * toep n (-(1 / 2)) - proj n k
      = Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (Complex.ofRealHom.mapMatrix A) := by
    simp only [hA, toep, toepM, proj, map_mul, map_sub]
  rw [hmat]
  set X := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (Complex.ofRealHom.mapMatrix A) with hX
  set U : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (fun j => ((testU k j : ℝ) : ℂ)) with hU
  set W : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (fun i => ((testV k i : ℝ) : ℂ)) with hW
  set S : ℝ := ∑ i : Fin n, ∑ j : Fin n, testV k i * A i j * testU k j with hS
  have hinner : @inner ℂ _ _ W (X U) = (S : ℂ) := inner_toLp_mapMatrix A _ _
  have hnU : ‖U‖ ^ 2 = harm k := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [hU, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [Fin.sum_univ_eq_sum_range (fun j => testU k j ^ 2) n, hn, sum_testU_sq]
  have hnW : ‖W‖ ^ 2 = harm k := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [hW, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [Fin.sum_univ_eq_sum_range (fun i => testV k i ^ 2) n, hn, sum_testV_sq]
  have hUW : ‖W‖ * ‖U‖ = harm k := by
    have h := congrArg Real.sqrt (show (‖W‖ * ‖U‖) ^ 2 = harm k ^ 2 by
      rw [mul_pow, hnU, hnW, sq])
    rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (harm_nonneg k)] at h
  have hSle : S ≤ ‖X‖ * harm k := by
    have h1 : S ≤ ‖@inner ℂ _ _ W (X U)‖ := by
      rw [hinner, Complex.norm_real, Real.norm_eq_abs]; exact le_abs_self S
    have h2 : ‖@inner ℂ _ _ W (X U)‖ ≤ ‖W‖ * (‖X‖ * ‖U‖) :=
      (norm_inner_le_norm _ _).trans (by gcongr; exact X.le_opNorm U)
    calc S ≤ ‖W‖ * (‖X‖ * ‖U‖) := h1.trans h2
      _ = ‖X‖ * (‖W‖ * ‖U‖) := by ring
      _ = ‖X‖ * harm k := by rw [hUW]
  have hSge : ∑ x ∈ range k, harm (x + 1) / (8 * ((x : ℝ) + 1)) ≤ S := by
    rw [← sum_testL]
    have e : ∑ i ∈ range (2 * k), ∑ j ∈ range (2 * k), testL k i j
        = ∑ i : Fin n, ∑ j : Fin n, testL k i j := by
      rw [← hn, ← Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ range n, testL k i j) n]
      apply Finset.sum_congr rfl; intro i _
      rw [Fin.sum_univ_eq_sum_range (fun j => testL k i j) n]
    rw [e, hS]
    apply Finset.sum_le_sum; intro i _
    apply Finset.sum_le_sum; intro j _
    exact testL_le k hk i j
  have hH := harm_sq_le k
  have e2 : ∑ x ∈ range k, harm (x + 1) / (8 * ((x : ℝ) + 1))
      = (∑ x ∈ range k, harm (x + 1) / ((x : ℝ) + 1)) / 8 := by
    rw [sum_div]; apply sum_congr rfl; intro x _; field_simp
  rw [e2] at hSge
  have hfin : harm k ^ 2 / 16 ≤ ‖X‖ * harm k := by linarith
  rcases (harm_nonneg k).eq_or_lt with h0 | hpos
  · rw [← h0]; simp
  · have : harm k * (harm k / 16) ≤ harm k * ‖X‖ := by nlinarith
    exact le_of_mul_le_mul_left this hpos

/-- The harmonic numbers are unbounded. -/
theorem harm_unbounded (B : ℝ) : ∃ k, B < harm k := by
  have h := Real.tendsto_sum_range_one_div_nat_succ_atTop
  obtain ⟨k, hk⟩ := (Filter.tendsto_atTop.1 h (B + 1)).exists
  exact ⟨k, by
    have : harm k = ∑ i ∈ range k, 1 / ((i : ℝ) + 1) := rfl
    linarith⟩

/-- At the critical parameter `θ = 1/2` the uniform bound of Lemma A.4 fails: the norms
`‖T_{2k}(1/2) Π_{2k,k} T_{2k}(-1/2) - Π_{2k,k}‖` are unbounded in `k`. -/
theorem toeplitz_critical_half_divergence (B : ℝ) : ∃ k : ℕ,
    B < ‖toep (2 * k) (1 / 2) * proj (2 * k) k * toep (2 * k) (-(1 / 2)) - proj (2 * k) k‖ := by
  obtain ⟨k, hk⟩ := harm_unbounded (16 * B)
  exact ⟨k, by have := toeplitz_critical_half_lower k; linarith⟩

end OperatorTheoryNotes.ToeplitzBasisConstruction
