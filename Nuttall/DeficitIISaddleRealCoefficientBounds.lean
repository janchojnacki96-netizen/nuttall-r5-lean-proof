import Nuttall.DeficitIISaddleRealGermFactor
import Nuttall.DeficitIIPhysicalJointNeighborhood
import Nuttall.DeficitIISaddleActionFactor
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Metric Filter
open scoped Topology

noncomputable section

theorem d41_physical_coefficient_bounds
    (t₀ M B : ℝ)
    (hM : 0 ≤ M)
    (hB : 0 < B)
    (X : TempoParam → TempoJointSpace)
    (hX : AnalyticAt ℝ X (0,1))
    (hX0 : X (0,1) = tempoJointBase) :

    ∃ D > 0, ∃ N > 0,

    ∀ᶠ q : ℕ in atTop,
      ∀ (hq : 0 < q) (e lam : ℝ),

      let e₀ := tempoPhysicalEps q hq t₀

      |e-e₀| ≤ (M+1)*e₀^3 →
      |lam-(1+e₀*tempoA16CentralU e₀)| ≤
        10/(q:ℝ) →

      ∀ (S : TempoA16Saddle e lam) (z : ℂ),

      X (e,lam) =
        (c18Params S.a S.b S.u S.h S.R e,z) →

      let a := d39Horizontal (d39Radius X)
      let J := d39CubicCoeff B X

      let ae := fderiv ℝ a (e,lam) (1,0)
      let ce := (fderiv ℝ J (e,lam) (1,0)).re

      HasDerivAt (fun t => a (t,lam)) ae e ∧
      HasDerivAt (fun t => (J (t,lam)).re) ce e ∧

      a (e,lam) = S.a ∧
      |a (e,lam)| ≤ tempoA16Band M*e^3 ∧

      |ae-2| ≤ D*e ∧
      |(J (e,lam)).re| ≤ N ∧
      |ce| ≤ N := by

  let p0 : TempoParam := (0,1)
  let a := d39Horizontal (d39Radius X)
  let J := d39CubicCoeff B X

  let L := 3*tempoA16L+tempoA16Band M+3

  have hL : 0 < L := by
    dsimp [L,tempoA16L,tempoA16Band]
    positivity

  have hBand : 0 ≤ tempoA16Band M := by
    unfold tempoA16Band
    positivity

  -- Extract the actual radius from D35.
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

  have hbase : fderiv ℝ a p0 (1,0) = 2 := by
    change fderiv ℝ
      (d39Horizontal (d39Radius X)) p0 (1,0) = 2
    rw [hjet.fderiv]
    norm_num [ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.sub_apply,smul_eq_mul]

  -- Analyticity of the derivative itself.
  have hSlope :
      AnalyticAt ℝ
        (fun p => fderiv ℝ a p (1,0)) p0 :=
    ((ContinuousLinearMap.apply ℝ ℝ
      ((1,0):TempoParam)).analyticAt _).comp
        ha.fderiv

  obtain ⟨K,hK⟩ :=
    hSlope.differentiableAt.isBigO_sub.bound

  obtain ⟨N,hN,hJ⟩ :=
    tempoSaddle_remainder_uniform_C1
      (d39_cubic_coefficient_analytic B X hX hX0)

  obtain ⟨η,hη,Hη⟩ :=
    Metric.eventually_nhds_iff_ball.mp
      (ha.eventually_analyticAt.and (hK.and hJ))

  let ρ := η/(L+1)

  have hρ : 0 < ρ := by
    dsimp [ρ]
    positivity

  refine ⟨max K 1*L,
    mul_pos (zero_lt_one.trans_le
      (le_max_right _ _)) hL,
    N,hN,?_⟩

  filter_upwards [
    eventually_d25_physical_joint_ball
      t₀ M B ρ hM hB hρ]
    with q H25

  intro hq e lam e₀ hclose hlam S z hXid

  obtain ⟨he,he1,_,hAll⟩ :=
    H25 hq e lam hclose hlam

  have hz0 :
      (7/16:ℝ)*‖(0:ℂ)‖ ≤
        ‖((B*e:ℝ):ℂ)‖ := by
    rw [norm_zero,mul_zero]
    exact norm_nonneg _

  obtain ⟨hband,hx,_⟩ := hAll S 0 hz0

  -- A18: physical distance to the base point.
  have hd :=
    a18_saddle_dist_le S he.le he1 hBand hband

  change dist (a18Parameters S) a18P0 ≤ L*e at hd

  have hc :=
    (dist_pi_le_iff
      (mul_nonneg hL.le he.le)).mp hd

  have hpDist :
      dist (e,lam) p0 ≤ L*e := by
    change max (dist e 0) (dist lam 1) ≤ L*e
    exact max_le
      (by simpa [a18Parameters,a18P0]
        using hc 6)
      (by simpa [a18Parameters,a18P0]
        using hc 5)

  -- D25: ensure that the entire physical window
  -- enters the fixed analytic neighborhood.
  rw [mem_ball,Prod.dist_eq] at hx

  have hpar :
      dist (c18Params S.a S.b S.u S.h S.R e)
        tempoJointBase.1 < ρ :=
    (le_max_left _ _).trans_lt hx

  have heρ : e < ρ := by
    have H := (dist_pi_lt_iff hρ).mp hpar (5:Fin 7)
    change dist (e:ℂ) (0:ℂ) < ρ at H
    rwa [dist_zero_right,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos he] at H

  have hLe : L*e < η := by
    have H := (lt_div_iff₀
      (show 0 < L+1 by positivity)).mp heρ
    nlinarith only [H,he.le]

  obtain ⟨haAt,hKp,hJd,hJv,hJnorm⟩ :=
    Hη (e,lam) (mem_ball.mpr
      (hpDist.trans_lt hLe))

  change
    ‖fderiv ℝ a (e,lam) (1,0)-
      fderiv ℝ a p0 (1,0)‖ ≤
        K*‖(e,lam)-p0‖ at hKp

  rw [Real.norm_eq_abs,hbase,← dist_eq_norm] at hKp

  have hAeps :
      |fderiv ℝ a (e,lam) (1,0)-2| ≤
        (max K 1*L)*e := by
    calc
      _ ≤ K*dist (e,lam) p0 := hKp
      _ ≤ max K 1*dist (e,lam) p0 :=
        mul_le_mul_of_nonneg_right
          (le_max_left _ _) dist_nonneg
      _ ≤ max K 1*(L*e) :=
        mul_le_mul_of_nonneg_left hpDist
          (zero_le_one.trans (le_max_right _ _))
      _ = _ := by ring

  -- Exact physical identification of a.
  have hRphys : d39Radius X (e,lam) = S.R := by
    unfold d39Radius
    rw [hXid]
    simp [c18Params]

  have hAphys : a (e,lam) = S.a :=
    d39_horizontal_literal
      S (d39Radius X) he.le hRphys

  have hAband : |a (e,lam)| ≤
      tempoA16Band M*e^3 := by
    rw [hAphys]
    exact hband

  -- Restrict the joint derivatives to fixed lambda.
  have hpath :
      HasDerivAt (fun t : ℝ => (t,lam))
        (1,0) e :=
    (hasDerivAt_id' e).prodMk
      (hasDerivAt_const e lam)

  have hAd :
      HasFDerivAt a (fderiv ℝ a (e,lam))
        ((fun t : ℝ => (t,lam)) e) :=
    haAt.differentiableAt.hasFDerivAt

  have haSlice :=
    hAd.comp_hasDerivAt
      (f := fun t : ℝ => (t,lam)) e hpath

  have hJd' :
      HasFDerivAt J (fderiv ℝ J (e,lam))
        ((fun t : ℝ => (t,lam)) e) :=
    hJd.hasFDerivAt

  have hJSlice :=
    hJd'.comp_hasDerivAt
      (f := fun t : ℝ => (t,lam)) e hpath

  have hcSlice :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt
      e hJSlice

  have hcDeriv :
      |(fderiv ℝ J (e,lam) (1,0)).re| ≤ N := by
    exact (Complex.abs_re_le_norm _).trans
      (((fderiv ℝ J (e,lam)).le_opNorm_of_le
        (show ‖((1,0):TempoParam)‖ ≤ 1 by
          norm_num [Prod.norm_def])).trans
            (by simpa using hJnorm))

  exact ⟨haSlice,hcSlice,hAphys,hAband,hAeps,
    (Complex.abs_re_le_norm _).trans hJv,
    hcDeriv⟩

end
end Nuttall.DeficitII
