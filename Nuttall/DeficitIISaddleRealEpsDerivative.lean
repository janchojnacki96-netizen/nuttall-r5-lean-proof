import Nuttall.DeficitIISaddleRealGermFactor
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Metric Filter
open scoped Topology

noncomputable section

theorem d40_real_eps_derivative
    (B : ℝ)
    (X : TempoParam → TempoJointSpace)
    {e lam r A D N ae ce : ℝ}
    {α : ℂ}
    (hB : 0 < B)
    (he : 0 < e)
    (he1 : e ≤ 1)
    (hα : α^2 = I)
    (hA : 0 ≤ A)
    (hD : 0 ≤ D)
    (hN : 0 ≤ N)

    (hLocal : ∀ᶠ t in 𝓝 e,
      0 < t ∧
      ∃ (S : TempoA16Saddle t lam) (z : ℂ),
        X (t,lam) =
          (c18Params S.a S.b S.u S.h S.R t,z) ∧
        C18Disk S.a S.b S.u S.h S.R lam t r α ∧
        z ∈ ball (0:ℂ) r ∧
        z*tempoSaddleH S.a S.b S.u S.h S.R
          t (z^2) = ((B*t:ℝ):ℂ)) :

    let a (t : ℝ) :=
      d39Horizontal (d39Radius X) (t,lam)

    let C (t : ℝ) :=
      (d39CubicCoeff B X (t,lam)).re

    let F (t : ℝ) :=
      (c18JointPhi (X (t,lam))-
        ((B*t:ℝ):ℂ)*c18JointW (X (t,lam))).re

    let d :=
      -B*a e-B*e*ae+3*e^2*C e+e^3*ce

    let K := B*A+B*D+4*N

    HasDerivAt a ae e →
    HasDerivAt C ce e →

    |a e| ≤ A*e^3 →
    |ae-2| ≤ D*e →
    |C e| ≤ N →
    |ce| ≤ N →

    HasDerivAt F d e ∧
    |d+2*B*e| ≤ K*e^2 ∧
    (K*e ≤ B → d ≤ -B*e ∧ d < 0) := by

  intro a C F d K ha hc hband hda hcv hcd

  -- Exact local identity from D39.
  have hEq :
      F =ᶠ[𝓝 e]
        (fun t => d39RealModel B X (t,lam)) := by

    filter_upwards [hLocal] with t ht

    obtain ⟨htpos,S,z,hX,disk,hz,hstat⟩ := ht

    exact d39_physical_real_factor
      X S hB htpos hα hX disk hz hstat

  -- Differentiate the exact analytic factors.
  have hd₁ :=
    ((hasDerivAt_id' e).const_mul (-B)).mul ha

  have hd₂ :=
    (hasDerivAt_pow 3 e).mul hc

  have hModel :
      HasDerivAt
        (fun t => d39RealModel B X (t,lam))
        d e := by

    change HasDerivAt
      (fun t => -B*t*a t+t^3*C t) d e

    exact (hd₁.add hd₂).congr_deriv
      (by dsimp [d]; norm_num <;> ring)

  have hDerivative : HasDerivAt F d e :=
    hModel.congr_of_eventuallyEq hEq

  -- Cubic errors are bounded by quadratic errors.
  have he3 : e^3 ≤ e^2 := by
    calc
      _ = e^2*e := by ring
      _ ≤ e^2*1 :=
        mul_le_mul_of_nonneg_left he1
          (sq_nonneg e)
      _ = _ := mul_one _

  have ht₁ : |(-B)*a e| ≤ B*A*e^2 := by

    rw [abs_mul,abs_neg,abs_of_pos hB]

    calc
      _ ≤ B*(A*e^3) :=
        mul_le_mul_of_nonneg_left hband hB.le
      _ ≤ B*(A*e^2) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left he3 hA)
          hB.le
      _ = _ := by ring

  have ht₂ :
      |(-B*e)*(ae-2)| ≤ B*D*e^2 := by

    rw [abs_mul,
      show -B*e = -(B*e) by ring,
      abs_neg,abs_of_pos (mul_pos hB he)]

    calc
      _ ≤ (B*e)*(D*e) :=
        mul_le_mul_of_nonneg_left hda
          (mul_nonneg hB.le he.le)
      _ = _ := by ring

  have ht₃ :
      |(3*e^2)*C e| ≤ 3*N*e^2 := by

    rw [abs_mul,
      abs_of_nonneg
        (show 0 ≤ 3*e^2 by positivity)]

    calc
      _ ≤ (3*e^2)*N :=
        mul_le_mul_of_nonneg_left hcv
          (by positivity)
      _ = _ := by ring

  have ht₄ : |e^3*ce| ≤ N*e^2 := by

    rw [abs_mul,
      abs_of_nonneg (pow_nonneg he.le 3)]

    calc
      _ ≤ e^3*N :=
        mul_le_mul_of_nonneg_left hcd
          (pow_nonneg he.le 3)
      _ ≤ e^2*N :=
        mul_le_mul_of_nonneg_right he3 hN
      _ = _ := by ring

  -- Isolate the dominant term -2*B*e.
  let t₁ := (-B)*a e
  let t₂ := (-B*e)*(ae-2)
  let t₃ := (3*e^2)*C e
  let t₄ := e^3*ce

  have hsum :
      d+2*B*e = t₁+t₂+t₃+t₄ := by
    dsimp [d,t₁,t₂,t₃,t₄]
    ring

  have hErr : |d+2*B*e| ≤ K*e^2 := by

    rw [hsum]

    have J₁ := abs_add_le t₁ t₂
    have J₂ := abs_add_le (t₁+t₂) t₃
    have J₃ := abs_add_le (t₁+t₂+t₃) t₄

    change |t₁| ≤ B*A*e^2 at ht₁
    change |t₂| ≤ B*D*e^2 at ht₂
    change |t₃| ≤ 3*N*e^2 at ht₃
    change |t₄| ≤ N*e^2 at ht₄

    dsimp only [K]

    nlinarith only [
      J₁,J₂,J₃,ht₁,ht₂,ht₃,ht₄]

  refine ⟨hDerivative,hErr,?_⟩

  intro hsmall

  have J :=
    mul_le_mul_of_nonneg_right hsmall he.le

  have hnegative : d ≤ -B*e := by
    nlinarith only [(abs_le.mp hErr).2,J]

  exact ⟨hnegative,
    hnegative.trans_lt
      (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hB) he)⟩

end
end Nuttall.DeficitII
