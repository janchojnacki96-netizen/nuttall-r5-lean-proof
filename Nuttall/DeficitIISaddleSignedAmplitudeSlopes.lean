import Nuttall.DeficitIISaddlePrefactorDerivativeBounds
import Nuttall.DeficitIISaddlePhasePeriod
import Nuttall.DeficitIIPhaseDerivative20
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Metric Filter
open scoped Topology

noncomputable section

def d44RealAction
    (B : ℝ)
    (X : TempoParam → TempoJointSpace)
    (p : TempoParam) : ℝ :=
  (c18JointPhi (X p)-
    ((B*p.1:ℝ):ℂ)*c18JointW (X p)).re

def d44GermAmplitude
    (q B : ℝ)
    (X : TempoParam → TempoJointSpace)
    (p : TempoParam) : ℝ :=
  q*d44RealAction B X p-
    Real.log q/2-
    (3/2)*Real.log p.1+
    Real.log ‖d17P B (X p)‖

theorem d44_exact_signed_H_slopes
    (B : ℝ)
    (hB : 0 < B)
    (X : TempoParam → TempoJointSpace)
    (hX : AnalyticAt ℝ X (0,1))
    (hX0 : X (0,1) = tempoJointBase) :

    ∃ L : TempoParam → ℂ,
      AnalyticAt ℝ L (0,1) ∧

      ∃ N > 0, ∃ r > 0,

      ∀ (q e lam K se sl : ℝ),

        0 < q →
        0 < e →
        e ≤ 1 →
        (e,lam) ∈ ball ((0,1):TempoParam) r →

        -- Exact D40r/D43 derivative receipts.
        HasDerivAt
          (fun t => d44RealAction B X (t,lam))
          se e →

        HasDerivAt
          (fun t => d44RealAction B X (e,t))
          sl lam →

        |se+2*B*e| ≤ K*e^2 →
        |sl-2*B*e| ≤ K*e^2 →

        ∀ A P : TempoParam → ℂ,

        -- Exact neighboring D35/C18 identity.
        (∀ᶠ p in 𝓝 (e,lam),

          A p =
            c18JointPhi (X p)+c18Period p.2-
              ((B*p.1:ℝ):ℂ)*c18JointW (X p) ∧

          P p = d17P B (X p)) →

        let H (p : TempoParam) :=
          tempoLogAmplitude q p.1
            (A p) (Complex.log (P p))

        let de :=
          q*se-(3/2)*(1/e)+
            (fderiv ℝ L (e,lam) (1,0)).re

        let dl :=
          q*sl+
            (fderiv ℝ L (e,lam) (0,1)).re

        HasDerivAt (fun t => H (t,lam)) de e ∧
        HasDerivAt (fun t => H (e,t)) dl lam ∧

        |de+2*B*q*e| ≤
          K*q*e^2+(N+2)/e ∧

        |dl-2*B*q*e| ≤
          K*q*e^2+N ∧

        (K*e ≤ B/2 →
          N+2 ≤ (B/2)*q*e^2 →
          de ≤ -B*q*e ∧
          B*q*e ≤ dl ∧
          de < 0 ∧ 0 < dl) := by

  obtain ⟨L,hL,N,hN,r,hr,h42⟩ :=
    d42_physical_prefactor_log_bounds
      B hB X hX hX0

  refine ⟨L,hL,N,hN,r,hr,?_⟩

  intro q e lam K se sl hq he he1 hp
    hSe hSl hSeErr hSlErr A P hLocal H de dl

  obtain ⟨_,_,hLog,_,_,hLe,hLl⟩ :=
    h42 (e,lam) hp

  -- Literal and regular real amplitudes agree
  -- on a neighborhood, not just at the center.
  have hEq :
      H =ᶠ[𝓝 (e,lam)]
        d44GermAmplitude q B X := by

    filter_upwards [hLocal] with p hp'

    obtain ⟨hA,hP⟩ := hp'

    simp only [H,tempoLogAmplitude,
      d44GermAmplitude,d44RealAction,
      hA,hP,Complex.log_re,Complex.add_re,
      Complex.sub_re,c18_period_real,add_zero]

  have hpathE :
      HasDerivAt (fun t : ℝ => (t,lam))
        (1,0) e :=
    (hasDerivAt_id' e).prodMk
      (hasDerivAt_const e lam)

  have hpathL :
      HasDerivAt (fun t : ℝ => (e,t))
        (0,1) lam :=
    (hasDerivAt_const lam e).prodMk
      (hasDerivAt_id' lam)

  -- D42: exact derivatives of log |P|.
  have hPe :
      HasDerivAt
        (fun t => Real.log ‖d17P B (X (t,lam))‖)
        (fderiv ℝ L (e,lam) (1,0)).re e :=
    hLog.comp_hasDerivAt
      (f := fun t : ℝ => (t,lam)) e hpathE

  have hPl :
      HasDerivAt
        (fun t => Real.log ‖d17P B (X (e,t))‖)
        (fderiv ℝ L (e,lam) (0,1)).re lam :=
    hLog.comp_hasDerivAt
      (f := fun t : ℝ => (e,t)) lam hpathL

  have hGermE :
      HasDerivAt
        (fun t => d44GermAmplitude q B X (t,lam))
        de e := by

    unfold d44GermAmplitude

    exact
      (((hSe.const_mul q).sub_const
        (Real.log q/2)).sub
          (((hasDerivAt_id' e).log he.ne').const_mul
            (3/2:ℝ))).add hPe

  have hGermL :
      HasDerivAt
        (fun t => d44GermAmplitude q B X (e,t))
        dl lam := by

    unfold d44GermAmplitude

    exact
      (((hSl.const_mul q).sub_const
        (Real.log q/2)).sub_const
          ((3/2)*Real.log e)).add hPl

  have hEqE :
      (fun t => H (t,lam)) =ᶠ[𝓝 e]
        (fun t => d44GermAmplitude q B X (t,lam)) :=
    hpathE.continuousAt.tendsto.eventually hEq

  have hEqL :
      (fun t => H (e,t)) =ᶠ[𝓝 lam]
        (fun t => d44GermAmplitude q B X (e,t)) :=
    hpathL.continuousAt.tendsto.eventually hEq

  -- The logarithmic penalty is controlled
  -- at the correct scale q*e^2.
  have hpen : 0 ≤ (3/2:ℝ)*(1/e) := by
    positivity

  have hbudget :
      (3/2:ℝ)*(1/e)+N ≤ (N+2)/e := by

    apply (le_div_iff₀ he).mpr

    rw [add_mul]

    have hc :
        (3/2:ℝ)*(1/e)*e = 3/2 := by
      field_simp [he.ne']

    rw [hc]

    have hn :=
      mul_le_mul_of_nonneg_left he1 hN.le

    linarith only [hn]

  obtain ⟨heL,heR⟩ := abs_le.mp hSeErr
  obtain ⟨hlL,hlR⟩ := abs_le.mp hSlErr

  have heL' := mul_le_mul_of_nonneg_left heL hq.le
  have heR' := mul_le_mul_of_nonneg_left heR hq.le
  have hlL' := mul_le_mul_of_nonneg_left hlL hq.le
  have hlR' := mul_le_mul_of_nonneg_left hlR hq.le

  obtain ⟨hLeL,hLeR⟩ := abs_le.mp hLe
  obtain ⟨hLlL,hLlR⟩ := abs_le.mp hLl

  have hErrE :
      |de+2*B*q*e| ≤
        K*q*e^2+(N+2)/e := by

    dsimp only [de]

    exact abs_le.mpr
      ⟨by nlinarith only [heL',hLeL,hbudget],
       by nlinarith only [heR',hLeR,hbudget,hpen]⟩

  have hErrL :
      |dl-2*B*q*e| ≤ K*q*e^2+N := by

    dsimp only [dl]

    exact abs_le.mpr
      ⟨by nlinarith only [hlL',hLlL],
       by nlinarith only [hlR',hLlR]⟩

  refine ⟨hGermE.congr_of_eventuallyEq hEqE,
    hGermL.congr_of_eventuallyEq hEqL,
    hErrE,hErrL,?_⟩

  -- Strict signs follow from domination.
  intro hsmall hlarge

  have hAction :=
    mul_le_mul_of_nonneg_right hsmall
      (show 0 ≤ q*e by positivity)

  have hLogScale :
      (N+2)/e ≤ (B/2)*q*e := by

    apply (div_le_iff₀ he).mpr
    convert hlarge using 1 <;> ring

  have hNScale : N ≤ (B/2)*q*e := by
    have hn : N ≤ (N+2)/e := by
      linarith only [hbudget,hpen]
    exact hn.trans hLogScale

  have hNeg : de ≤ -B*q*e := by
    nlinarith only [
      (abs_le.mp hErrE).2,
      hAction,hLogScale]

  have hPos : B*q*e ≤ dl := by
    nlinarith only [
      (abs_le.mp hErrL).1,
      hAction,hNScale]

  have hm : 0 < B*q*e := by positivity

  exact ⟨hNeg,hPos,
    hNeg.trans_lt (by linarith only [hm]),
    hm.trans_le hPos⟩

end
end Nuttall.DeficitII
