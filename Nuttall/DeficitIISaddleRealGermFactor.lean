import Nuttall.DeficitIICentralParameterLimit
import Nuttall.DeficitIIPhysicalAnalyticGeometry
import Nuttall.DeficitIISaddleJointRadial
import Nuttall.DeficitIISaddleLiteralPhaseMatch
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Metric Filter
open Nuttall.DeficitI.AnalyticEndpointChart
open Nuttall.DeficitI.TruncatedDeformation
open scoped Topology

noncomputable section

/-- Exact signed horizontal endpoint, expressed
through the existing physical radius. -/
def d39Horizontal
    (R : TempoParam → ℝ)
    (p : TempoParam) : ℝ :=
  (2+p.1*R p-2*p.2)*
    (R p/(2+p.1*R p))

/-- The complete first differential of a.

No derivative of R has to be evaluated:
its contributions vanish at the base point. -/
theorem d39_horizontal_jet
    (R : TempoParam → ℝ)
    (hR : AnalyticAt ℝ R (0,1))
    (hR0 : R (0,1) = 2) :

    AnalyticAt ℝ (d39Horizontal R) (0,1) ∧

    HasFDerivAt (d39Horizontal R)
      ((2:ℝ) •
        (ContinuousLinearMap.fst ℝ ℝ ℝ -
          ContinuousLinearMap.snd ℝ ℝ ℝ))
      (0,1) := by

  let p0 : TempoParam := (0,1)

  let N (p : TempoParam) :=
    2+p.1*R p-2*p.2

  let V (p : TempoParam) :=
    R p/(2+p.1*R p)

  have he0 : p0.1 = 0 := rfl

  have hN0 : N p0 = 0 := by
    norm_num [N,p0,hR0]

  have hV0 : V p0 = 1 := by
    norm_num [V,p0,hR0]

  have hER :
      AnalyticAt ℝ
        (fun p : TempoParam => p.1*R p) p0 :=
    analyticAt_fst.mul hR

  have hDen :
      AnalyticAt ℝ
        (fun p : TempoParam => 2+p.1*R p) p0 :=
    analyticAt_const.add hER

  have hNa : AnalyticAt ℝ N p0 :=
    hDen.sub
      (analyticAt_const.mul analyticAt_snd)

  have hVa : AnalyticAt ℝ V p0 :=
    hR.div hDen
      (by norm_num [p0])

  have hEd :=
    hasFDerivAt_fst
      (𝕜:=ℝ) (p:=p0)

  have hLd :=
    hasFDerivAt_snd
      (𝕜:=ℝ) (p:=p0)

  have hNd :
      HasFDerivAt N
        ((2:ℝ) •
          (ContinuousLinearMap.fst ℝ ℝ ℝ -
            ContinuousLinearMap.snd ℝ ℝ ℝ))
        p0 := by

    have J :=
      ((hEd.mul
        hR.differentiableAt.hasFDerivAt).const_add 2).sub
            (hLd.const_mul 2)

    have hRp : R p0 = 2 := hR0
    simpa only [N,Pi.mul_def,Pi.sub_def,hRp,
      he0,hR0,zero_smul,zero_add,
      smul_sub] using J

  constructor

  · exact hNa.mul hVa

  · change HasFDerivAt
      (fun p => N p*V p)
      ((2:ℝ) •
        (ContinuousLinearMap.fst ℝ ℝ ℝ -
          ContinuousLinearMap.snd ℝ ℝ ℝ))
      p0

    have J :=
      hNd.mul hVa.differentiableAt.hasFDerivAt

    simpa only [Pi.mul_def,hN0,hV0,
      zero_smul,one_smul,zero_add] using J

/-- This is the actual A16 parameter a,
not an alternative scalar geometry. -/
theorem d39_horizontal_literal
    {e lam : ℝ}
    (S : TempoA16Saddle e lam)
    (R : TempoParam → ℝ)
    (he : 0 ≤ e)
    (hR : R (e,lam) = S.R) :

    d39Horizontal R (e,lam) = S.a := by

  have hRpos : 0 < S.R := by
    linarith only [S.R_box.1]

  have hden : 0 < 2+e*S.R := by
    positivity

  unfold d39Horizontal
  rw [hR]

  change
    (2+e*S.R-2*lam)*(S.R/(2+e*S.R))
      = S.a

  rw [S.a_eq,S.u_eq,S.h_eq]

  field_simp [hden.ne'] <;> ring

/-- Exact radius extracted from the existing
joint D35 chart. -/
def d39Radius
    (X : TempoParam → TempoJointSpace)
    (p : TempoParam) : ℝ :=
  ((X p).1 4).re

/-- Cubic regular action coefficient.

It is analytic at the limiting point, unlike
a remainder defined by division by epsilon^3. -/
def d39CubicCoeff
    (B : ℝ)
    (X : TempoParam → TempoJointSpace)
    (p : TempoParam) : ℂ :=
  let x := c18Square (X p)
  I*((B:ℂ)/tempoJointH x)^3*
    (tempoJointJ x-tempoJointH x)

/-- Analyticity of the actual cubic coefficient,
using the existing joint H and J germs. -/
theorem d39_cubic_coefficient_analytic
    (B : ℝ)
    (X : TempoParam → TempoJointSpace)
    (hX : AnalyticAt ℝ X (0,1))
    (hX0 : X (0,1) = tempoJointBase) :

    AnalyticAt ℝ (d39CubicCoeff B X) (0,1) := by

  let p0 : TempoParam := (0,1)

  let Q (p : TempoParam) :=
    c18Square (X p)

  have hsq :
      AnalyticAt ℂ c18Square tempoJointBase :=
    analyticAt_fst.prod (analyticAt_snd.pow 2)

  have hsqAt :
      AnalyticAt ℂ c18Square (X p0) := by
    rw [show X p0 = tempoJointBase from hX0]
    exact hsq

  have hQa : AnalyticAt ℝ Q p0 :=
    (hsqAt.restrictScalars (𝕜:=ℝ)).comp hX

  have hQ0 : Q p0 = tempoJointBase := by
    simp [Q,hX0,c18Square,tempoJointBase,p0]

  have hHa :
      AnalyticAt ℂ tempoJointH (Q p0) := by
    rw [hQ0]
    exact tempoJointH_analytic

  have hJa :
      AnalyticAt ℂ tempoJointJ (Q p0) := by
    rw [hQ0]
    exact tempoJointJ_analytic

  have hH :
      AnalyticAt ℝ
        (fun p => tempoJointH (Q p)) p0 :=
    (hHa.restrictScalars (𝕜:=ℝ)).comp hQa

  have hJ :
      AnalyticAt ℝ
        (fun p => tempoJointJ (Q p)) p0 :=
    (hJa.restrictScalars (𝕜:=ℝ)).comp hQa

  have hbase : tempoJointH tempoJointBase = 1 := by

    have hs : Real.sqrt (2*(2:ℝ)) = 2 := by
      rw [show (2:ℝ)*2 = 2^2 by norm_num,
        Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]

    have J := tempoJointH_literal 0 2 1 1 2 0 0
    rw [tempoSaddleH_limit_value] at J

    simpa [tempoJointBase,hs] using J

  have hne : tempoJointH (Q p0) ≠ 0 := by
    rw [hQ0,hbase]
    norm_num

  have hDiv :
      AnalyticAt ℝ
        (fun p => (B:ℂ)/tempoJointH (Q p))
        p0 :=
    analyticAt_const.div hH hne

  exact
    (analyticAt_const.mul (hDiv.pow 3)).mul
      (hJ.sub hH)

/-- Exact real action on the same D35 chart. -/
def d39RealModel
    (B : ℝ)
    (X : TempoParam → TempoJointSpace)
    (p : TempoParam) : ℝ :=
  -B*p.1*d39Horizontal (d39Radius X) p+
    p.1^3*(d39CubicCoeff B X p).re

/-- Literal regular action equals the analytic
cubic factor model at the actual stationary root. -/
theorem d39_physical_real_factor
    {e lam B r : ℝ}
    (X : TempoParam → TempoJointSpace)
    (S : TempoA16Saddle e lam)
    {α z : ℂ}
    (hB : 0 < B)
    (he : 0 < e)
    (hα : α^2 = I)

    (hX :
      X (e,lam) =
        (c18Params
          S.a S.b S.u S.h S.R e,z))

    (disk : C18Disk S.a S.b S.u S.h S.R
      lam e r α)
    (hz : z ∈ ball (0:ℂ) r)

    (hstation :
      z*tempoSaddleH S.a S.b S.u S.h S.R
        e (z^2) = ((B*e:ℝ):ℂ)) :

    (c18JointPhi (X (e,lam))-
      ((B*e:ℝ):ℂ)*
        c18JointW (X (e,lam))).re =
          d39RealModel B X (e,lam) := by

  let p : TempoParam := (e,lam)

  let Y :=
    c18Params S.a S.b S.u S.h S.R e

  let H :=
    tempoSaddleH S.a S.b S.u S.h S.R e

  let V := H (z^2)
  let J := tempoJointJ (Y,z^2)
  let c : ℂ := ((B*e:ℝ):ℂ)

  have hXp : X p = (Y,z) := hX

  have hstat : z*V = c := hstation

  have hVne : V ≠ 0 := by
    intro hv
    have K := hstat
    rw [hv,mul_zero] at K
    exact (Complex.ofReal_ne_zero.mpr
      (mul_pos hB he).ne') K.symm

  have hzEq : z = (e:ℂ)*((B:ℂ)/V) := by

    calc
      z = c/V :=
        (eq_div_iff hVne).mpr hstat
      _ = _ := by
        dsimp [c]
        push_cast
        ring

  have hHfun :
      (fun t : ℂ => tempoJointH (Y,t)) = H :=
    funext
      (tempoJointH_literal
        S.a S.b S.u S.h S.R e)

  have hVeq : tempoJointH (Y,z^2) = V :=
    tempoJointH_literal
      S.a S.b S.u S.h S.R e (z^2)

  have hJeq : J = radialJ H (z^2) := by
    change
      radialJ (fun t => tempoJointH (Y,t))
        (z^2) = _
    rw [hHfun]

  have hPhi :
      c18JointPhi (Y,z) = I*z^3*J := by

    dsimp only [Y]

    rw [c18_joint_phi_literal
      S.a S.b S.u S.h S.R lam e α z
      S.b_pos hα (a18_lambda_eq S he.le)]

    rw [hJeq]

    exact disk.radial z hz

  have hCoeff :
      d39CubicCoeff B X p =
        I*((B:ℂ)/V)^3*(J-V) := by

    unfold d39CubicCoeff

    rw [hXp]

    change
      I*((B:ℂ)/tempoJointH (Y,z^2))^3*
        (J-tempoJointH (Y,z^2)) = _

    rw [hVeq]

  have hRadius :
      d39Radius X p = S.R := by

    unfold d39Radius

    rw [hXp]

    simp [Y,c18Params]

  have ha :
      d39Horizontal (d39Radius X) p = S.a :=
    d39_horizontal_literal
      S (d39Radius X) he.le hRadius

  have hComplex :
      c18JointPhi (X p)-c*c18JointW (X p) =
        -c*cartPoint S.a S.b+
          ((e^3:ℝ):ℂ)*d39CubicCoeff B X p := by

    rw [hXp,hPhi]

    change
      I*z^3*J-c*c18JointW (Y,z) = _

    dsimp only [Y]

    rw [c18_joint_w_literal]

    unfold c18W

    calc
      _ = -c*cartPoint S.a S.b+
          I*z^3*(J-V) := by
        linear_combination
          (I*z^2)*hstat

      _ = _ := by

        rw [hCoeff]

        rw [show z^3 =
          (e:ℂ)^3*((B:ℂ)/V)^3 by
            rw [hzEq,mul_pow]]

        push_cast
        ring

  have hReal := congrArg Complex.re hComplex

  change
    (c18JointPhi (X p)-
      c*c18JointW (X p)).re =
        d39RealModel B X p

  rw [hReal]

  unfold d39RealModel

  rw [ha]

  simp [p,c,← Complex.ofReal_pow,Complex.mul_re,cartPoint_re]

end
end Nuttall.DeficitII
