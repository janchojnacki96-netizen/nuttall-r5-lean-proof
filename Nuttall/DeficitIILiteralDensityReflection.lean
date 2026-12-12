import Nuttall.DeficitIIDirichletDomain
import Nuttall.DeficitIPhysicalMellinSchwarz
import Nuttall.DeficitIPhysicalWeightLogSchwarz
import Nuttall.DeficitIRightStripPhase
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Nuttall.DeficitI
open Nuttall.DeficitI.OuterLog
open Nuttall.DeficitI.OuterWeight
open Nuttall.DeficitI.RightStripPhase
open scoped ComplexConjugate

noncomputable section

theorem c13_tail_conj
    (d : ℝ) (w : ℂ) :
    dirichletTail d (conj w) =
      conj (dirichletTail d w) := by
  unfold dirichletTail
  rw [show (d : ℂ) * conj w =
    conj ((d : ℂ) * w) by simp]
  simp only [RCLike.conj_tsum,
    dirichletTerm_schwarz]

private theorem c13_arg_ne_pi
    {w : ℂ} (hw : 0 < w.re) :
    w.arg ≠ Real.pi := by
  intro h
  exact (not_lt_of_ge hw.le)
    (Complex.arg_eq_pi_iff.mp h).1

/-- The private Part I Gamma reflection is exposed
only for the literal factor needed here. -/
theorem c13_gammaRatio_conj
    {v : ℂ} (hv : 0 < v.re) :
    gammaRatio (conj v) =
      conj (gammaRatio v) := by
  have ha := c13_arg_ne_pi hv

  unfold gammaRatio

  have hΓ :
      conj v + ((5 / 4 : ℝ) : ℂ) =
        conj (v + ((5 / 4 : ℝ) : ℂ)) := by
    simp [Complex.conj_ofNat]

  rw [hΓ, Complex.Gamma_conj,
    Complex.log_conj _ ha]

  simp only [map_mul, map_add, map_sub,
    map_div₀, map_one, Complex.conj_ofReal,
    Complex.conj_ofNat, ← Complex.exp_conj]

theorem c13_prefactor_conj
    {d : ℝ} {w : ℂ}
    (hd : 0 < d)
    (hw : 0 < w.re) :
    firstModePrefactor d (conj w) =
      conj (firstModePrefactor d w) := by

  have ha := c13_arg_ne_pi hw

  have hr :
      ratFactor d (conj w) =
        conj (ratFactor d w) := by
    simp [ratFactor, map_sub, map_mul,
      Complex.conj_inv]

  have hv :
      0 < ((d : ℂ) * w / 4).re := by
    rw [show (4 : ℂ) = ((4 : ℝ) : ℂ)
      by norm_num, Complex.div_ofReal_re,
      Complex.re_ofReal_mul]
    positivity

  have hg :
      gammaFactor d (conj w) =
        conj (gammaFactor d w) := by
    unfold gammaFactor
    rw [show (d : ℂ) * conj w / 4 =
      conj ((d : ℂ) * w / 4) by
        simp [Complex.conj_ofNat],
      c13_gammaRatio_conj hv]

  have hp :
      (conj w) ^ (7 / 4 : ℂ) =
        conj (w ^ (7 / 4 : ℂ)) := by
    rw [Complex.conj_cpow _ _ ha]
    simp [Complex.conj_ofNat]

  unfold firstModePrefactor
  rw [hp, hr, hg]
  simp

theorem c13_potential_conj
    (ε : ℝ)
    {w : ℂ} (hw : 0 < w.re) :
    physicalMellinPotential ε (conj w) =
      conj (physicalMellinPotential ε w) := by
  unfold physicalMellinPotential
  rw [Complex.log_conj _
    (c13_arg_ne_pi hw)]
  have hLog : Complex.log (2 : ℂ) = (Real.log (2 : ℝ) : ℂ) := by
    simpa using (Complex.ofReal_log (x := (2 : ℝ)) (by norm_num)).symm
  rw [hLog]
  simp only [map_sub, map_mul, Complex.conj_ofReal, map_one]
  <;> ring

theorem c13_firstModeWeight_conj
    (q : ℕ)
    {d ε : ℝ} {w : ℂ}
    (hd : 0 < d)
    (hw : 0 < w.re) :
    firstModeWeight q d ε (conj w) =
      conj (firstModeWeight q d ε w) := by
  unfold firstModeWeight
  rw [c13_prefactor_conj hd hw,
    c13_potential_conj ε hw]
  simp [← Complex.exp_conj]

/-- This is the literal FJ of Tempo §2 and §4. -/
theorem c13_literal_FJ_conj
    (q : ℕ)
    {d ε : ℝ} {w : ℂ}
    (hd : 0 < d)
    (hw : 0 < w.re) :
    firstModeWeight q d ε (conj w) *
      dirichletTail d (conj w) =
      conj (firstModeWeight q d ε w *
        dirichletTail d w) := by
  rw [c13_firstModeWeight_conj q hd hw,
    c13_tail_conj, map_mul]

/-- Only the actual algebraic G formula is used.
No global reflection of phi is required. -/
theorem c13_orientedG_conj
    (u h R lam ε : ℝ)
    (w v : ℂ)
    (hv : v.arg ≠ Real.pi)
    (hv1 : (1 - v).arg ≠ Real.pi) :
    orientedG u h R lam ε
      1 (conj w) (conj v) =
      conj (orientedG u h R lam ε 1 w v) := by

  have he : 1 - conj v = conj (1 - v) := by simp

  unfold orientedG

  simp only [one_mul,
    Complex.log_conj _ hv,
    Complex.log_conj _ hv1,
    map_add, map_sub, map_mul,
    Complex.conj_ofReal, Complex.conj_ofNat, map_one]
  rw [he, Complex.log_conj _ hv1]

/-- Exact RH normalizing factor.

ell = ell0 - i*pi*lambda, with q*lambda = p.
The integer p is retained explicitly. -/
def c13Gauge
    (q p : ℕ)
    (ell0 : ℝ)
    (G : ℂ) : ℂ :=
  Complex.exp
    (2 * (q : ℂ) * G -
      (q : ℂ) * (ell0 : ℂ) +
      (p : ℂ) * (Real.pi : ℂ) * Complex.I)

/-- The level contributes a real sign under
reflection, because p is an integer. -/
theorem c13_gauge_conj
    (q p : ℕ)
    (ell0 : ℝ)
    (G : ℂ) :
    c13Gauge q p ell0 (conj G) =
      conj (c13Gauge q p ell0 G) := by

  let a : ℂ :=
    2 * (q : ℂ) * G -
      (q : ℂ) * (ell0 : ℂ) +
      (p : ℂ) * (Real.pi : ℂ) * Complex.I

  have he :
      2 * (q : ℂ) * conj G -
        (q : ℂ) * (ell0 : ℂ) +
        (p : ℂ) * (Real.pi : ℂ) * Complex.I =
      conj a +
        (p : ℂ) *
          (2 * (Real.pi : ℂ) * Complex.I) := by
    have h2 : conj (2 : ℂ) = 2 := by
      rw [show (2 : ℂ) = 1 + 1 by norm_num, map_add, map_one]
    simp [a, Complex.conj_I, h2]
    <;> ring

  unfold c13Gauge
  rw [he, Complex.exp_add,
    Complex.exp_nat_mul_two_pi_mul_I,
    mul_one, Complex.exp_conj]

/-- The normalized literal density inherits
reflection from FJ and the exact RH factor. -/
theorem c13_normalized_FJ_conj
    (q p : ℕ)
    (ell0 : ℝ)
    {d ε : ℝ} {w : ℂ}
    (G : ℂ)
    (hd : 0 < d)
    (hw : 0 < w.re) :
    (firstModeWeight q d ε (conj w) *
      dirichletTail d (conj w)) *
      c13Gauge q p ell0 (conj G) =
    conj
      ((firstModeWeight q d ε w *
        dirichletTail d w) *
        c13Gauge q p ell0 G) := by
  rw [c13_literal_FJ_conj q hd hw, c13_gauge_conj]
  simp only [map_mul]

end
end Nuttall.DeficitII
