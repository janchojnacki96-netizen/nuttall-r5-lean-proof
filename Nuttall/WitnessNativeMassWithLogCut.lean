import Nuttall.WitnessNativeThetaMassEnclosure
import Nuttall.WitnessNativeThetaLogCut

namespace Nuttall

open W5

/-- At one sample, the exact logarithmic stopping check can use the
same box for the theta coordinate as the summation. The real inputs
and the numerical tests remain explicit premises. -/
theorem witnessNativeMassWithLogCut
    {d z e : ℤ} (hd : 0 < d) {p k : ℕ} {u a : ℝ} (hu : 0 ≤ u)
    {step eu : QInterval} (ha : step.ContainsReal a) (heu : eu.ContainsReal (Real.exp u))
    {x q : FixedIntInterval}
    (hx : (x.asQInterval ((2:ℤ)^p)).ContainsReal (Real.pi*Real.exp (4*u)))
    (hq : (q.asQInterval ((2:ℤ)^p)).ContainsReal (Real.exp (-(Real.pi*Real.exp (4*u)))))
    (hcut : witnessNativeThetaLogCut ((2:ℤ)^p) p k x = true)
    (hcheck : witnessGridIntervalCheck d z e (witnessNativeMassInterval p k step eu x q) = true) :
    |(z:ℝ)/(d:ℝ)-a*W5.Phi u| ≤ (e:ℝ)/(d:ℝ) :=
  witnessNativeMassInterval_check hd hu ha heu hx hq
    (witnessNativeThetaLogCut_sound (by positivity) hx hcut) hcheck

#print axioms witnessNativeMassWithLogCut

end Nuttall
