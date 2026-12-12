import Nuttall.DeficitIMellinPhysicalWeightIdentity
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex
open Nuttall.DeficitI
open Nuttall.DeficitI.OuterLog

noncomputable section

set_option autoImplicit false

/-- All theta modes n >= 2. The index of
    dirichletTerm is shifted by one. -/
def dirichletTail (d : ℝ) (w : ℂ) : ℂ :=
  ∑' n : ℕ, dirichletTerm (n + 1) ((d : ℂ) * w)

/-- All theta modes n >= 3. -/
def dirichletRest (d : ℝ) (w : ℂ) : ℂ :=
  ∑' n : ℕ, dirichletTerm (n + 2) ((d : ℂ) * w)

private theorem scaled_re_eq (d : ℝ) (w : ℂ) :
    ((d : ℂ) * w).re = d * w.re := by
  simp [Complex.mul_re]

theorem dirichletTail_summable
    {d : ℝ} {w : ℂ}
    (hw : 1 < d * w.re) :
    Summable
      (fun n : ℕ =>
        dirichletTerm (n + 1) ((d : ℂ) * w)) := by
  have hz : 1 < ((d : ℂ) * w).re := by
    rwa [scaled_re_eq]
  exact (summable_nat_add_iff 1).2
    (summable_dirichletTerm hz)

theorem dirichletRest_summable
    {d : ℝ} {w : ℂ}
    (hw : 1 < d * w.re) :
    Summable
      (fun n : ℕ =>
        dirichletTerm (n + 2) ((d : ℂ) * w)) := by
  have hz : 1 < ((d : ℂ) * w).re := by
    rwa [scaled_re_eq]
  exact (summable_nat_add_iff 2).2
    (summable_dirichletTerm hz)

/-- Exact separation of the first theta mode. -/
theorem mellinZ_eq_one_add_tail
    {d : ℝ} {w : ℂ}
    (hw : 1 < d * w.re) :
    mellinZ ((d : ℂ) * w) =
      1 + dirichletTail d w := by
  have hz : 1 < ((d : ℂ) * w).re := by
    rwa [scaled_re_eq]
  have hs := summable_dirichletTerm hz
  unfold mellinZ dirichletTail
  rw [hs.tsum_eq_zero_add]
  simp [dirichletTerm]

/-- Exact separation of the second theta mode. -/
theorem tail_eq_second_add_rest
    {d : ℝ} {w : ℂ}
    (hw : 1 < d * w.re) :
    dirichletTail d w =
      dirichletTerm 1 ((d : ℂ) * w) +
        dirichletRest d w := by
  have hs := dirichletTail_summable hw
  unfold dirichletTail dirichletRest
  rw [hs.tsum_eq_zero_add] <;> simp [Nat.add_assoc]

/-- The cubic horizontal clearance produces
    a fourth-order Mellin clearance. -/
theorem scaled_clearance_of_saddle_lower
    {q : ℕ} {ε c xstar : ℝ} {w : ℂ}
    (he : 0 ≤ ε)
    (hx : c * ε^3 ≤ xstar)
    (hw : xstar ≤ w.re) :
    4 * (q : ℝ) * c * ε^4 ≤
      (4 * (q : ℝ) * ε) * w.re := by
  calc
    4 * (q : ℝ) * c * ε^4 =
        (4 * (q : ℝ) * ε) * (c * ε^3) := by
          ring
    _ ≤ (4 * (q : ℝ) * ε) * w.re :=
      mul_le_mul_of_nonneg_left
        (hx.trans hw) (by positivity)

/-- Pointwise convergence throughout the
    correction contour, with no condition on a. -/
theorem dirichlet_domain_of_saddle_lower
    {q : ℕ} {ε c xstar : ℝ} {w : ℂ}
    (he : 0 ≤ ε)
    (hx : c * ε^3 ≤ xstar)
    (hw : xstar ≤ w.re)
    (hlarge : 1 < 4 * (q : ℝ) * c * ε^4) :
    1 < (4 * (q : ℝ) * ε) * w.re :=
  hlarge.trans_le
    (scaled_clearance_of_saddle_lower he hx hw)

/-- Prefactor of the first theta mode only. -/
def firstModePrefactor (d : ℝ) (w : ℂ) : ℂ :=
  w ^ (7 / 4 : ℂ) *
    ratFactor d w *
    gammaFactor d w

/-- Tempo, section 2: F = f exp(-q V).
    No Dirichlet series or zeta factor occurs. -/
def firstModeWeight
    (q : ℕ) (d ε : ℝ) (w : ℂ) : ℂ :=
  firstModePrefactor d w *
    Complex.exp
      (-((q : ℂ) * physicalMellinPotential ε w))

/-- Exact identification of the original full
    physical weight with F(1+J), on the old
    right-hand domain only. -/
theorem fullWeight_eq_firstMode_mul
    {q : ℕ} {d ε : ℝ} {w : ℂ}
    (hd : 0 < d)
    (hw : 128 ≤ d * w.re) :
    Complex.exp
      (weightLog d w -
        (q : ℂ) * physicalMellinPotential ε w) =
      firstModeWeight q d ε w *
        (1 + dirichletTail d w) := by
  have hdom : 1 < d * w.re := by
    linarith
  have hz : 1 < ((d : ℂ) * w).re := by
    rwa [scaled_re_eq]
  have hZ :
      zetaFactor d w =
        1 + dirichletTail d w := by
    unfold zetaFactor
    rw [← mellinZ_eq_riemannZeta hz,
      mellinZ_eq_one_add_tail hdom]
  rw [sub_eq_add_neg, Complex.exp_add,
    exp_weightLog hd hw, hZ]
  unfold firstModeWeight firstModePrefactor
  ring

end
end Nuttall.DeficitII
