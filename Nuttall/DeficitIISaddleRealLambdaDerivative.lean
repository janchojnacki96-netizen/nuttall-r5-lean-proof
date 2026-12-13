import Nuttall.DeficitIISaddleRealGermFactor
import Nuttall.DeficitIISaddleActionFactor
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Metric Filter
open scoped Topology

noncomputable section

theorem d43_real_lambda_derivative
    (B L : ℝ)
    (hB : 0 < B)
    (hL : 0 < L)
    (X : TempoParam → TempoJointSpace)
    (hX : AnalyticAt ℝ X (0,1))
    (hX0 : X (0,1) = tempoJointBase)
    (α : ℂ)
    (hα : α^2 = I) :

    ∃ K > 0, ∃ ρ > 0,

    ∀ (e lam r : ℝ),

      0 < e →
      e ≤ 1 →
      e < ρ →
      dist (e,lam) ((0,1):TempoParam) ≤ L*e →

      (∀ᶠ t in 𝓝 lam,
        ∃ (S : TempoA16Saddle e t) (z : ℂ),

          X (e,t) =
            (c18Params S.a S.b S.u S.h S.R e,z) ∧

          C18Disk S.a S.b S.u S.h S.R t e r α ∧

          z ∈ ball (0:ℂ) r ∧

          z*tempoSaddleH S.a S.b S.u S.h S.R
            e (z^2) = ((B*e:ℝ):ℂ)) →

      let a := d39Horizontal (d39Radius X)
      let J := d39CubicCoeff B X

      let al := fderiv ℝ a (e,lam) (0,1)
      let cl := (fderiv ℝ J (e,lam) (0,1)).re

      let d := -B*e*al+e^3*cl

      HasDerivAt
        (fun t =>
          (c18JointPhi (X (e,t))-
            ((B*e:ℝ):ℂ)*c18JointW (X (e,t))).re)
        d lam ∧

      |d-2*B*e| ≤ K*e^2 ∧

      (K*e ≤ B → B*e ≤ d ∧ 0 < d) := by

  let p0 : TempoParam := (0,1)
  let a := d39Horizontal (d39Radius X)
  let J := d39CubicCoeff B X

  -- Same radius extraction as verified D41.
  let E : TempoJointSpace →L[ℝ] ℝ :=
    Complex.reCLM.comp
      ((((ContinuousLinearMap.proj (4:Fin 7) :
        TempoJointParams →L[ℂ] ℂ)).comp
        (ContinuousLinearMap.fst ℂ
          TempoJointParams ℂ)).restrictScalars ℝ)

  have hRa : AnalyticAt ℝ (d39Radius X) p0 := by
    change AnalyticAt ℝ (fun p => E (X p)) p0
    exact (E.analyticAt _).comp hX

  have hR0 : d39Radius X p0 = 2 := by
    unfold d39Radius
    rw [show X p0 = tempoJointBase from hX0]
    norm_num [tempoJointBase]

  obtain ⟨ha,hjet⟩ :=
    d39_horizontal_jet (d39Radius X) hRa hR0

  -- Exact lambda coefficient, not an assumption.
  have hbase : fderiv ℝ a p0 (0,1) = -2 := by
    change fderiv ℝ
      (d39Horizontal (d39Radius X)) p0 (0,1) = -2

    rw [hjet.fderiv]

    norm_num [ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.sub_apply,smul_eq_mul]

  have hSlope :
      AnalyticAt ℝ
        (fun p => fderiv ℝ a p (0,1)) p0 :=
    ((ContinuousLinearMap.apply ℝ ℝ
      ((0,1):TempoParam)).analyticAt _).comp
        ha.fderiv

  obtain ⟨K₀,hK₀⟩ :=
    hSlope.differentiableAt.isBigO_sub.bound

  obtain ⟨N,hN,hJ⟩ :=
    tempoSaddle_remainder_uniform_C1
      (d39_cubic_coefficient_analytic B X hX hX0)

  obtain ⟨η,hη,Hη⟩ :=
    Metric.eventually_nhds_iff_ball.mp
      (ha.eventually_analyticAt.and (hK₀.and hJ))

  let D := max K₀ 1*L
  let K := B*D+N
  let ρ := η/(L+1)

  have hD : 0 < D :=
    mul_pos
      (zero_lt_one.trans_le (le_max_right _ _))
      hL

  have hK : 0 < K := by
    dsimp [K]
    positivity

  have hρ : 0 < ρ := by
    dsimp [ρ]
    positivity

  refine ⟨K,hK,ρ,hρ,?_⟩

  intro e lam r he he1 heρ hpDist hLocal
    a' J' al cl d

  -- Enter the fixed analytic ball.
  have hLe : L*e < η := by

    have H :=
      (lt_div_iff₀
        (show 0 < L+1 by positivity)).mp heρ

    nlinarith only [H,he.le]

  obtain ⟨haAt,hKp,hJd,_,hJnorm⟩ :=
    Hη (e,lam)
      (mem_ball.mpr (hpDist.trans_lt hLe))

  change
    ‖fderiv ℝ a (e,lam) (0,1)-
      fderiv ℝ a p0 (0,1)‖ ≤
        K₀*‖(e,lam)-p0‖ at hKp

  rw [Real.norm_eq_abs,hbase,← dist_eq_norm] at hKp

  have hal : |al+2| ≤ D*e := by

    change |fderiv ℝ a (e,lam) (0,1)+2|
      ≤ D*e

    calc
      _ ≤ K₀*dist (e,lam) p0 := by
        simpa only [sub_neg_eq_add] using hKp

      _ ≤ max K₀ 1*dist (e,lam) p0 :=
        mul_le_mul_of_nonneg_right
          (le_max_left _ _) dist_nonneg

      _ ≤ max K₀ 1*(L*e) :=
        mul_le_mul_of_nonneg_left hpDist
          (zero_le_one.trans (le_max_right _ _))

      _ = _ := by dsimp [D]; ring

  have hcl : |cl| ≤ N := by

    change
      |(fderiv ℝ J (e,lam) (0,1)).re| ≤ N

    exact (Complex.abs_re_le_norm _).trans
      (((fderiv ℝ J (e,lam)).le_opNorm_of_le
        (show ‖((0,1):TempoParam)‖ ≤ 1 by
          norm_num [Prod.norm_def])).trans
            (by simpa using hJnorm))

  -- Fixed epsilon, varying lambda.
  have hpath :
      HasDerivAt (fun t : ℝ => (e,t))
        (0,1) lam :=
    (hasDerivAt_const lam e).prodMk
      (hasDerivAt_id' lam)

  have hAd :
      HasFDerivAt a (fderiv ℝ a (e,lam))
        ((fun t : ℝ => (e,t)) lam) :=
    haAt.differentiableAt.hasFDerivAt

  have haSlice :=
    hAd.comp_hasDerivAt
      (f := fun t : ℝ => (e,t)) lam hpath

  have hJd' :
      HasFDerivAt J (fderiv ℝ J (e,lam))
        ((fun t : ℝ => (e,t)) lam) :=
    hJd.hasFDerivAt

  have hJSlice :=
    hJd'.comp_hasDerivAt
      (f := fun t : ℝ => (e,t)) lam hpath

  have hcSlice :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt
      lam hJSlice

  have hModel :
      HasDerivAt
        (fun t => d39RealModel B X (e,t))
        d lam := by

    change HasDerivAt
      (fun t => -B*e*a (e,t)+e^3*(J (e,t)).re)
      d lam

    exact
      (haSlice.const_mul (-B*e)).add
        (hcSlice.const_mul (e^3))

  -- Exact equality on a neighborhood.
  have hEq :
      (fun t =>
        (c18JointPhi (X (e,t))-
          ((B*e:ℝ):ℂ)*c18JointW (X (e,t))).re)
      =ᶠ[𝓝 lam]
      (fun t => d39RealModel B X (e,t)) := by

    filter_upwards [hLocal] with t ht

    obtain ⟨S,z,hXid,disk,hz,hstat⟩ := ht

    exact d39_physical_real_factor
      X S hB he hα hXid disk hz hstat

  have hDerivative :=
    hModel.congr_of_eventuallyEq hEq

  -- Quantitative domination.
  have he3 : e^3 ≤ e^2 := by
    calc
      _ = e^2*e := by ring
      _ ≤ e^2*1 :=
        mul_le_mul_of_nonneg_left he1
          (sq_nonneg e)
      _ = _ := mul_one _

  have h₁ :
      |(-B*e)*(al+2)| ≤ B*D*e^2 := by

    rw [abs_mul,
      show -B*e = -(B*e) by ring,
      abs_neg,abs_of_pos (mul_pos hB he)]

    calc
      _ ≤ (B*e)*(D*e) :=
        mul_le_mul_of_nonneg_left hal
          (mul_nonneg hB.le he.le)
      _ = _ := by ring

  have h₂ : |e^3*cl| ≤ N*e^2 := by

    rw [abs_mul,
      abs_of_nonneg (pow_nonneg he.le 3)]

    calc
      _ ≤ e^3*N :=
        mul_le_mul_of_nonneg_left hcl
          (pow_nonneg he.le 3)
      _ ≤ e^2*N :=
        mul_le_mul_of_nonneg_right he3 hN.le
      _ = _ := by ring

  have hErr : |d-2*B*e| ≤ K*e^2 := by

    rw [show d-2*B*e =
      (-B*e)*(al+2)+e^3*cl by
        dsimp [d]
        ring]

    calc
      _ ≤ |(-B*e)*(al+2)|+|e^3*cl| :=
        abs_add_le _ _
      _ ≤ B*D*e^2+N*e^2 :=
        add_le_add h₁ h₂
      _ = _ := by dsimp [K]; ring

  refine ⟨hDerivative,hErr,?_⟩

  intro hsmall

  have H :=
    mul_le_mul_of_nonneg_right hsmall he.le

  have hpos : B*e ≤ d := by
    nlinarith only [(abs_le.mp hErr).1,H]

  exact ⟨hpos,(mul_pos hB he).trans_le hpos⟩

end
end Nuttall.DeficitII
