import Nuttall.WitnessNativeThetaCut
import Nuttall.WitnessNativeThetaTotalState
import Nuttall.WitnessGridIntervalCheck
import W5.ThetaGaussianSummability
import Mathlib.Analysis.Real.Pi.Bounds

namespace Nuttall

open W5

theorem witnessThetaMassTerm_summable {X : ℝ} (hX : 0 < X) :
    Summable (witnessThetaMassTerm X) := by
  have H := ((W5.theta_gaussian_polynomial_summable 4 X hX).mul_left (2*X^2)).sub
    ((W5.theta_gaussian_polynomial_summable 2 X hX).mul_left (3*X))
  convert H using 1
  funext n
  unfold witnessThetaMassTerm
  ring

/-- Construct the enclosure to be compared against one proposed mass.
The step interval contains T/N; the exponential interval contains exp(u). -/
def witnessNativeMassInterval (p k : ℕ) (step eu : QInterval)
    (x q : FixedIntInterval) : QInterval :=
  let D : ℤ := (2:ℤ)^p
  let sum := witnessWidenOne (witnessNativeThetaState D x q k).1
  step.mul (eu.mul (sum.asQInterval D))

theorem witnessNativeMassInterval_containsReal {p k : ℕ} {u a : ℝ} (hu : 0 ≤ u)
    {step eu : QInterval} (ha : step.ContainsReal a) (heu : eu.ContainsReal (Real.exp u))
    {x q : FixedIntInterval}
    (hx : (x.asQInterval ((2:ℤ)^p)).ContainsReal (Real.pi*Real.exp (4*u)))
    (hq : (q.asQInterval ((2:ℤ)^p)).ContainsReal (Real.exp (-(Real.pi*Real.exp (4*u)))))
    (hcut : Real.exp (-(Real.pi*Real.exp (4*u))*((k+1:ℕ):ℝ)^2) ≤ (2:ℝ)^(-2*(p:ℤ)-40)) :
    (witnessNativeMassInterval p k step eu x q).ContainsReal (a*W5.Phi u) := by
  let X := Real.pi*Real.exp (4*u)
  have he : 1 ≤ Real.exp (4*u) :=
    Real.one_le_exp_iff.mpr (mul_nonneg (by norm_num) hu)
  have hX : 3≤X := by
    change 3 ≤ Real.pi*Real.exp (4*u)
    calc
      _ ≤ Real.pi := Real.pi_gt_three.le
      _ = Real.pi*1 := by rw [mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left he Real.pi_pos.le
  have H := witnessThetaMassTerm_summable (show 0<X by linarith)
  have HS : Summable (fun j : ℕ => witnessThetaMassTerm X (j+1)) :=
    (summable_nat_add_iff 1).2 H
  have Hmass := witnessNativeThetaState_total_containsReal p k hX hx hq HS hcut
  have hshift : (∑' j : ℕ, witnessThetaMassTerm X j) =
      ∑' j : ℕ, witnessThetaMassTerm X (j+1) := by
    rw [H.tsum_eq_zero_add]
    simp [witnessThetaMassTerm]
  rw [witness_phi_eq_exp_mul_native_mass,show Real.pi*Real.exp (4*u)=X by rfl,hshift]
  exact QInterval.mul_containsReal ha (QInterval.mul_containsReal heu Hmass)

/-- The successful integer-grid comparison transfers the actual
analytic mass enclosure to the FFT input error bound. -/
theorem witnessNativeMassInterval_check {d z e : ℤ} (hd : 0 < d) {p k : ℕ}
    {u a : ℝ} (hu : 0 ≤ u) {step eu : QInterval}
    (ha : step.ContainsReal a) (heu : eu.ContainsReal (Real.exp u))
    {x q : FixedIntInterval}
    (hx : (x.asQInterval ((2:ℤ)^p)).ContainsReal (Real.pi*Real.exp (4*u)))
    (hq : (q.asQInterval ((2:ℤ)^p)).ContainsReal (Real.exp (-(Real.pi*Real.exp (4*u)))))
    (hcut : Real.exp (-(Real.pi*Real.exp (4*u))*((k+1:ℕ):ℝ)^2) ≤ (2:ℝ)^(-2*(p:ℤ)-40))
    (hcheck : witnessGridIntervalCheck d z e (witnessNativeMassInterval p k step eu x q) = true) :
    |(z:ℝ)/(d:ℝ)-a*W5.Phi u| ≤ (e:ℝ)/(d:ℝ) :=
  abs_witnessGridIntervalCheck hd
    (witnessNativeMassInterval_containsReal hu ha heu hx hq hcut) hcheck

#print axioms witnessNativeMassInterval_check

end Nuttall
