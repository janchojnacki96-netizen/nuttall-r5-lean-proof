import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace Nuttall.DeficitII

open scoped ComplexConjugate

noncomputable section

def c10Beta (k c : ℂ) : ℝ :=
  ‖c‖ / ‖k‖

def c10Model (Z : ℂ) (β : ℝ) : ℝ :=
  ‖1 + Z‖ ^ 2 - β ^ 2 * ‖Z‖ ^ 2

/-- Explicit coercion of the squared real norm. -/
theorem c10_mul_conj_cast (z : ℂ) :
    z * conj z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  simpa only [Complex.ofReal_pow] using
    Complex.mul_conj' z

theorem c10_beta_nonneg (k c : ℂ) :
    0 ≤ c10Beta k c :=
  div_nonneg (norm_nonneg _) (norm_nonneg _)

/-- The off-diagonal term is a squared modulus
because its value is real. -/
theorem c10_real_square
    (c : ℂ)
    (hc : conj c = c) :
    c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
  calc
    c * c = c * conj c := by rw [hc]
    _ = _ := c10_mul_conj_cast c

/-- Exact cancellation of the diagonal norm
in beta² |m k|². -/
theorem c10_beta_scale
    (m k c : ℂ)
    (hk : k ≠ 0) :
    c10Beta k c ^ 2 * ‖m * k‖ ^ 2 =
      ‖m‖ ^ 2 * ‖c‖ ^ 2 := by
  have hn : ‖k‖ ≠ 0 :=
    norm_ne_zero_iff.mpr hk
  unfold c10Beta
  rw [norm_mul]
  field_simp [hn] <;> ring

/-- Exact contribution of the conjugate pair
of saddles, before any asymptotic estimate. -/
theorem c10_conjugate_pair_exact
    (m k c : ℂ)
    (hk : k ≠ 0)
    (hc : conj c = c) :
    1 + (k * m + conj k * conj m) +
      (k * conj k - c * c) * (m * conj m) =
      (c10Model (m * k) (c10Beta k c) : ℂ) := by

  have hcross :
      (m * conj m) * (c * c) =
        ((c10Beta k c ^ 2 *
          ‖m * k‖ ^ 2 : ℝ) : ℂ) := by
    rw [c10_mul_conj_cast m,
      c10_real_square c hc,
      ← Complex.ofReal_mul,
      c10_beta_scale m k c hk]

  calc
    _ = (1 + m * k) * conj (1 + m * k) -
          (m * conj m) * (c * c) := by
      simp only [map_add, map_one, map_mul]
      ring
    _ = _ := by
      rw [c10_mul_conj_cast (1 + m * k),
        hcross]
      unfold c10Model
      rw [Complex.ofReal_sub]

/-- Adapter accepting the four actual kernel entries
and the two actual asymptotic masses. -/
theorem c10_structure17
    (Q mp mm kpp kmm kpm kmp : ℂ)
    (E : ℝ)
    (hm : mm = conj mp)
    (hd : kmm = conj kpp)
    (hs : kmp = kpm)
    (hr : conj kpm = kpm)
    (hk : kpp ≠ 0)
    (h16 :
      ‖Q -
        (1 + (kpp * mp + kmm * mm) +
          (kpp * kmm - kpm * kmp) *
            (mp * mm))‖ ≤ E) :
    ‖Q -
      (c10Model (mp * kpp)
        (c10Beta kpp kpm) : ℂ)‖ ≤ E := by
  rw [hm, hd, hs] at h16
  rw [c10_conjugate_pair_exact
    mp kpp kpm hk hr] at h16
  exact h16

/-- The subtracted mixed term is nonpositive. -/
theorem c10_mixed_nonpos
    (m k c : ℂ) :
    -(c10Beta k c ^ 2 * ‖m * k‖ ^ 2) ≤ 0 := by
  exact neg_nonpos.mpr
    (mul_nonneg (sq_nonneg _) (sq_nonneg _))

/-- Strict negativity, with the necessary
nonvanishing assumptions stated explicitly. -/
theorem c10_mixed_neg
    (m k c : ℂ)
    (hm : m ≠ 0)
    (hk : k ≠ 0)
    (hc : c ≠ 0) :
    -(c10Beta k c ^ 2 * ‖m * k‖ ^ 2) < 0 := by
  rw [c10_beta_scale m k c hk]
  have hm' : 0 < ‖m‖ := norm_pos_iff.mpr hm
  have hc' : 0 < ‖c‖ := norm_pos_iff.mpr hc
  exact neg_neg_of_pos
    (mul_pos (pow_pos hm' _) (pow_pos hc' _))

end

end Nuttall.DeficitII
