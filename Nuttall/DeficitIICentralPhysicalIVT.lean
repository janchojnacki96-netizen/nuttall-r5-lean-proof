import Nuttall.DeficitIICentralPhysicalSigns
import Nuttall.DeficitIIPhysicalAnalyticBranch
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Metric Filter
open scoped Topology

noncomputable section

/-- Preserve the actual physical identification
    and the already established D33 error. -/
structure D36ReferenceReceipt
    {e lam : ℝ}
    (B E : ℝ)
    (X : TempoParam → TempoJointSpace)
    (Ae : ℂ)
    (S : TempoA16Saddle e lam)
    (z : ℂ) : Prop where

  joint :
    X (e,lam) =
      (c18Params S.a S.b S.u S.h S.R e,z)

  band :
    |S.a| ≤ tempoA16Band (2*B^2)*e^3

  error :
    |Ae.re+B*e*(S.a+(2/3)*B^2*e^3)| ≤
      E*e^5

/-- The actual D34 action and prefactor agree
with one analytic germ throughout the D29 interval.

The amplitude-zero center is then obtained
from the existing D18 theorem. -/
theorem d36_uniform_physical_ivt_with_branch_receipt
    (t₀ B : ℝ)
    (hB : 0 < B)
    (α : ℂ)
    (hα : α^2 = I) :

    ∃ X : TempoParam → TempoJointSpace,

      AnalyticAt ℝ X (0,1) ∧
      X (0,1) = tempoJointBase ∧

      ∃ s > 0,

        (∀ᶠ p in 𝓝 ((0,1):TempoParam),

          0 ≤ p.1 →
          0 < p.2 →
          p.2 ≤ 4/3 →

          ∀ (S : TempoA16Saddle p.1 p.2)
            (z : ℂ),

            z ∈ ball (0:ℂ) s →

            z*tempoSaddleH S.a S.b S.u S.h S.R
              p.1 (z^2) = ((B*p.1:ℝ):ℂ) →

            X p =
              (c18Params
                S.a S.b S.u S.h S.R p.1,z)) ∧

      ∃ E ≥ 0,
      ∀ᶠ q : ℕ in atTop,
        ∀ (hq : 0 < q) (lam : ℝ),

        let e₀ := tempoPhysicalEps q hq t₀

        |lam-(1+e₀*tempoA16CentralU e₀)| ≤
          10/(q:ℝ) →

        let l := d18Left B e₀

        ∀ χ : ℝ → ℝ → ℝ,

        ∃ A P : ℝ → ℂ,

          ContinuousOn A (Icc l e₀) ∧
          ContinuousOn P (Icc l e₀) ∧

          (∀ e ∈ Icc l e₀,

            A e =
              c18JointPhi (X (e,lam))+
              c18Period lam-
              ((B*e:ℝ):ℂ)*
                c18JointW (X (e,lam)) ∧

            P e = d17P B (X (e,lam)) ∧

            P e ≠ 0 ∧

            |Real.log ‖P e‖| ≤
              d24LogBudget B) ∧

          ∃ ec ∈ Ioo l e₀,
            d18Amplitude (q:ℝ) A P ec = 0 ∧

            |ec-e₀| ≤ 2*B^2*e₀^3 ∧

            ∀ (Sr : TempoA16Saddle ec lam)
              (zr : ℂ),

              (7/16:ℝ)*‖zr‖ ≤
                ‖((B*ec:ℝ):ℂ)‖ →

              zr*tempoSaddleH
                Sr.a Sr.b Sr.u Sr.h Sr.R
                ec (zr^2) =
                  ((B*ec:ℝ):ℂ) →

              D36ReferenceReceipt
                B E X (A ec) Sr zr := by

  let M := 2*B^2
  let L := 3*tempoA16L+tempoA16Band M+3

  have hM : 0 ≤ M := by
    dsimp [M]
    positivity

  have hBand : 0 ≤ tempoA16Band M := by
    unfold tempoA16Band
    positivity

  have hL : 0 < L := by
    dsimp [L,tempoA16L]
    positivity

  obtain ⟨X,hX,hX0,hPX,s,hs,H35⟩ :=
    d35_physical_analytic_branch B hB

  -- Analyticity of the exact common phase.
  have hPhiOuter :
      AnalyticAt ℂ c18JointPhi
        (X (0,1)) := by
    rw [hX0]
    exact c18_joint_analytic.2.1

  have hPhi :
      AnalyticAt ℝ
        (fun p => c18JointPhi (X p))
        (0,1) :=
    (hPhiOuter.restrictScalars
      (𝕜:=ℝ)).comp hX

  have hW : Continuous c18JointW := by
    unfold c18JointW tempoJointW c18Square
    fun_prop

  obtain ⟨η,hη,Hgerm⟩ :=
    Metric.eventually_nhds_iff_ball.mp
      (H35.and hPhi.eventually_analyticAt)

  let δ := min η (1/4:ℝ)
  let ρ := min s (min δ (δ/(L+1)))

  have hδ : 0 < δ :=
    lt_min hη (by norm_num)

  have hρ : 0 < ρ :=
    lt_min hs (lt_min hδ (by positivity))

  have hρs : ρ ≤ s := min_le_left _ _

  have hρδ : ρ ≤ δ :=
    (min_le_right _ _).trans
      (min_le_left _ _)

  have hρL : ρ ≤ δ/(L+1) :=
    (min_le_right _ _).trans
      (min_le_right _ _)

  obtain ⟨_,_,H34⟩ :=
    d34_physical_endpoint_signs t₀ B hB α hα

  obtain ⟨a,_,H29⟩ :=
    d29_physical_endpoint_brackets t₀ B hB

  obtain ⟨r,hr,hr1,s₀,hs₀,hsr,N,hN,E,hE,H33⟩ :=
    d33_physical_saddle_composition
      t₀ M B hM hB α hα

  refine ⟨X,hX,hX0,s,hs,H35.mono (fun _ hp => hp.2.2),E,hE,?_⟩

  filter_upwards [
    H34,H29,H33,

    eventually_d25_physical_joint_ball
      t₀ M B ρ hM hB hρ,

    eventually_tempo_amplitude_scale
      t₀ (d24LogBudget B)
      (show 0 < B^3/6 by positivity),

    eventually_tempo_physicalEps_small t₀
      (show 0 < 1/(4*B^2) by positivity),

    eventually_tempo_physicalEps_small t₀
      (show 0 < B^3/(6*(E+1)) by positivity)]
    with q H34' H29' H33' H25 Hscale HB HE

  intro hq lam e₀ hnear l χ

  obtain ⟨A,P,hdata,hP,_,_,_⟩ :=
    H34' hq lam hnear χ

  obtain ⟨hlpos,hlt,_,haR,haL,hGeom,_⟩ :=
    H29' hq lam hnear

  obtain ⟨he₀,he₀1,hmesh,hscale⟩ :=
    Hscale hq

  have hsmall : 2*B^2*e₀^2 ≤ 1/2 := by

    have J := (lt_div_iff₀
      (show 0 < 4*B^2 by positivity)).mp
        (HB hq)

    have K := mul_le_mul_of_nonneg_left
      (show e₀^2 ≤ e₀ by
        nlinarith only [
          mul_nonneg he₀.le
            (sub_nonneg.mpr he₀1)])
      (show 0 ≤ 2*B^2 by positivity)

    nlinarith only [J,K]

  have hEs : E*e₀ ≤ B^3/6 := by
    have J := (lt_div_iff₀
      (show 0 < 6*(E+1) by positivity)).mp
        (HE hq)
    nlinarith only [J,he₀.le]

  have hhalf : e₀/2 ≤ l :=
    (d18_left_bounds hB he₀ hsmall).1

  have hclose (e : ℝ) (he : e ∈ Icc l e₀) :
      |e-e₀| ≤ (M+1)*e₀^3 := by

    rw [abs_of_nonpos (sub_nonpos.mpr he.2)]

    have J := he.1
    change d18Left B e₀ ≤ e at J
    unfold d18Left at J
    dsimp [M]

    nlinarith only [J,pow_nonneg he₀.le 3]

  let Areg (e : ℝ) : ℂ :=
    c18JointPhi (X (e,lam))+
      c18Period lam-
      ((B*e:ℝ):ℂ)*c18JointW (X (e,lam))

  let Preg (e : ℝ) : ℂ :=
    d17P B (X (e,lam))

  -- Pointwise exact identities, including the
  -- fifth-order action error needed by D18.
  have hPoint (e : ℝ) (he : e ∈ Icc l e₀) :

      AnalyticAt ℝ X (e,lam) ∧

      AnalyticAt ℝ
        (fun p => d17P B (X p)) (e,lam) ∧

      AnalyticAt ℝ
        (fun p => c18JointPhi (X p)) (e,lam) ∧

      A e = Areg e ∧
      P e = Preg e ∧

      |(A e).re+
        B*e*(a (e,lam)+(2/3)*B^2*e^3)|
          ≤ E*e^5 ∧

      ∀ (S' : TempoA16Saddle e lam)
        (v : ℂ),

        (7/16:ℝ)*‖v‖ ≤
          ‖((B*e:ℝ):ℂ)‖ →

        v*tempoSaddleH
          S'.a S'.b S'.u S'.h S'.R
          e (v^2) =
            ((B*e:ℝ):ℂ) →

        D36ReferenceReceipt
          B E X (A e) S' v := by

    have hcl := hclose e he

    obtain ⟨S,z,_,hzstat,hzsize,hLift,hAe,hPe⟩ :=
      hdata e he

    obtain ⟨hepos,he1,_,hAll25⟩ :=
      H25 hq e lam hcl hnear

    obtain ⟨hband,hx,_⟩ :=
      hAll25 S z hzsize

    let Y :=
      c18Params S.a S.b S.u S.h S.R e

    change (Y,z) ∈ ball tempoJointBase ρ at hx

    have hpar : dist Y tempoJointBase.1 < ρ := by
      have J := hx
      change (Y,z) ∈
        ball (tempoJointBase.1,(0:ℂ)) ρ at J
      rw [mem_ball,Prod.dist_eq] at J
      exact (le_max_left _ _).trans_lt J

    have heρ : e < ρ := by
      have J :=
        (dist_pi_lt_iff hρ).mp hpar (5:Fin 7)
      change dist (e:ℂ) (0:ℂ) < ρ at J
      rw [dist_zero_right,Complex.norm_real,
        Real.norm_eq_abs,abs_of_pos hepos] at J
      exact J

    -- A18 controls the real lambda coordinate.
    have hdist :=
      a18_saddle_dist_le
        S hepos.le he1 hBand hband

    change dist (a18Parameters S) a18P0 ≤
      L*e at hdist

    have hLam : |lam-1| ≤ L*e := by
      have J :=
        (dist_pi_le_iff
          (mul_nonneg hL.le hepos.le)).mp hdist
      simpa [a18Parameters,a18P0,Real.dist_eq]
        using J 5

    have hLe : L*e < δ := by
      have J := (lt_div_iff₀
        (show 0 < L+1 by positivity)).mp
          (heρ.trans_le hρL)
      nlinarith only [J,hepos.le]

    have hLamδ : |lam-1| < δ :=
      hLam.trans_lt hLe

    have hLamquarter : |lam-1| < 1/4 :=
      hLamδ.trans_le (min_le_right _ _)

    have hlam0 : 0 < lam := by
      linarith only [(abs_lt.mp hLamquarter).1]

    have hlam1 : lam ≤ 4/3 := by
      linarith only [(abs_lt.mp hLamquarter).2]

    have hp : (e,lam) ∈
        ball ((0,1):TempoParam) η := by

      rw [mem_ball,Prod.dist_eq,Real.dist_eq,
        sub_zero,abs_of_pos hepos]

      exact max_lt
        (heρ.trans_le
          (hρδ.trans (min_le_left _ _)))
        (by
          rw [Real.dist_eq]
          exact hLamδ.trans_le (min_le_left _ _))

    obtain ⟨⟨hXa,hPa,hIdent⟩,hPhia⟩ :=
      Hgerm (e,lam) hp

    -- Every D33/D34-sized root lies in the same
    -- uniqueness ball of D35.
    have hroot (v : ℂ)
        (hv : (7/16:ℝ)*‖v‖ ≤
          ‖((B*e:ℝ):ℂ)‖) :
        v ∈ ball (0:ℂ) s := by

      have J := (hAll25 S v hv).2.1

      change (Y,v) ∈
        ball (tempoJointBase.1,(0:ℂ)) ρ at J

      rw [mem_ball,Prod.dist_eq] at J

      exact mem_ball.mpr
        (((le_max_right _ _).trans_lt J).trans_le hρs)

    have hXz :
        X (e,lam) = (Y,z) :=
      hIdent hepos.le hlam0 hlam1 S z
        (hroot z hzsize) hzstat

    -- Retrieve the full physical C18 receipt
    -- for the same scalar saddle from D33.
    obtain ⟨_,_,_,hAll33⟩ :=
      H33' hq e lam hcl hnear

    obtain ⟨disk,_,hBranch⟩ := hAll33 S

    obtain ⟨v,⟨_,hvstat,hvsize,hwR,hwI,
        hwMove,_,_,_,herr⟩,_⟩ :=
      hBranch (χ e)

    have hXv :
        X (e,lam) = (Y,v) :=
      hIdent hepos.le hlam0 hlam1 S v
        (hroot v hvsize) hvstat

    have hvz : v = z :=
      (congrArg Prod.snd hXv).symm.trans
        (congrArg Prod.snd hXz)

    subst v

    -- Exact literal phase, including its period.
    have hsolve :
        2/S.R = 1+e*(Real.log S.u+1-
          (9/4-2*Real.log 2)) := by
      simpa only [tempoSaddleC] using S.solve

    obtain ⟨_,_,_,_,_,hLiteral,_⟩ :=
      c18_literal_point
        S.a S.b S.u S.h S.R lam e r
        α (χ e) (c18W S.a S.b z)
        hr hr1 hα (by linarith [S.u_lower]) S.h_pos S.b_pos
        S.a_eq S.b_eq hsolve disk
        hwR hwI.le hwMove

    rw [hLift] at hLiteral

    have hJoint :=
      c18_joint_phi_literal
        S.a S.b S.u S.h S.R lam e α z
        S.b_pos hα (a18_lambda_eq S hepos.le)

    have hAeq : A e = Areg e := by
      rw [hAe]
      unfold d34Action Areg
      dsimp only
      rw [hLiteral,← hJoint,hXz,
        c18_joint_w_literal]

    have hPeq : P e = Preg e := by
      rw [hPe]
      unfold d34Prefactor Preg
      rw [hXz]

    have ha := (hGeom e he).2 S

    have hErr :
        |(A e).re+
          B*e*(a (e,lam)+(2/3)*B^2*e^3)|
            ≤ E*e^5 := by
      rw [hAe]
      simpa only [d34Action,ha] using herr

    refine ⟨hXa,hPa,hPhia,hAeq,hPeq,hErr,?_⟩

    intro S' v hvsize hvstat

    -- Reuse the SAME D25 neighborhood.
    -- No new physical saddle is selected.

    obtain ⟨hvBand,hvJoint,_⟩ :=
      hAll25 S' v hvsize

    have hvRoot : v ∈ ball (0:ℂ) s := by

      change
        (c18Params
          S'.a S'.b S'.u S'.h S'.R e,v) ∈
          ball
            (tempoJointBase.1,(0:ℂ)) ρ
        at hvJoint

      rw [mem_ball,Prod.dist_eq] at hvJoint

      exact mem_ball.mpr
        (((le_max_right _ _).trans_lt
          hvJoint).trans_le hρs)

    -- SAME D35 germ, supplied D33 root.

    have hvX :=
      hIdent hepos.le hlam0 hlam1
        S' v hvRoot hvstat

    -- SAME D29 physical geometry.

    have hva : S'.a = a (e,lam) :=
      (hGeom e he).2 S'

    refine ⟨hvX,hvBand,?_⟩

    rw [hva]

    exact hErr

  -- Continuity is derived on the original
  -- closed interval, not assumed for A or P.
  have hAc : ContinuousOn A (Icc l e₀) := by

    have hc : ContinuousOn Areg (Icc l e₀) := by

      intro e he

      obtain ⟨hXa,_,hPhia,_,_,_⟩ :=
        hPoint e he

      have hp :
          ContinuousAt
            (fun v : ℝ => (v,lam)) e :=
        (continuous_id.prodMk
          continuous_const).continuousAt

      have h1 := ContinuousAt.comp (f := fun v : ℝ => (v,lam)) hPhia.continuousAt hp

      have h2 := hW.continuousAt.comp
        (ContinuousAt.comp (f := fun v : ℝ => (v,lam)) hXa.continuousAt hp)

      have h3 :
          ContinuousAt
            (fun v : ℝ => ((B*v:ℝ):ℂ)) e :=
        (Complex.continuous_ofReal.comp
          (continuous_const.mul
            continuous_id)).continuousAt

      exact
        ((h1.add continuousAt_const).sub
          (h3.mul h2)).continuousWithinAt

    exact hc.congr
      (fun e he => (hPoint e he).2.2.2.1)

  have hPc : ContinuousOn P (Icc l e₀) := by

    have hc : ContinuousOn Preg (Icc l e₀) := by
      intro e he

      have hp :
          ContinuousAt
            (fun v : ℝ => (v,lam)) e :=
        (continuous_id.prodMk
          continuous_const).continuousAt

      exact
        (ContinuousAt.comp (f := fun v : ℝ => (v,lam))
          (hPoint e he).2.1.continuousAt hp).continuousWithinAt

    exact hc.congr
      (fun e he => (hPoint e he).2.2.2.2.1)

  -- Recover the action margins through the
  -- existing D18 lemma, without a new estimate.
  obtain ⟨hAL,hAR⟩ :=
    d18_action_endpoint_signs
      (fun e => a (e,lam)) A
      hB he₀ hsmall hE hEs haR haL
      (fun e he => by
        obtain ⟨_,_,_,_,_,hErr,_⟩ :=
          hPoint e he
        exact hErr)

  have hqR : (1:ℝ) ≤ (q:ℝ) := by
    exact_mod_cast (show 1 ≤ q by omega)

  have hbudget :
      2*Real.log (q:ℝ)+d24LogBudget B ≤
        (B^3/6)*(q:ℝ)*e₀^4 :=
    (le_abs_self _).trans hscale.le

  -- Existing D18 IVT, with all inputs derived.
  obtain ⟨_,_,ec,hec,hzero,hDist⟩ :=
    d18_center_of_actions A P
      hB hqR he₀ he₀1 hlt
      (hmesh.trans hhalf)
      hAc hPc
      (fun e he => (hP e he).1)
      (fun e he => (hP e he).2)
      hAL hAR hbudget

  have hgap : e₀-l = 2*B^2*e₀^3 := by
    dsimp [l,d18Left]
    ring

  refine
    ⟨A,P,hAc,hPc,?_,
      ec,hec,hzero,?_,?_⟩

  · intro e he

    obtain ⟨_,_,_,hAe,hPe,_,_⟩ :=
      hPoint e he

    exact ⟨hAe,hPe,hP e he⟩

  · rwa [hgap] at hDist

  · obtain ⟨_,_,_,_,_,_,hReceipt⟩ :=
      hPoint ec
        (Ioo_subset_Icc_self hec)

    exact hReceipt

abbrev D36LiteralSlice
    (B E q e₀ l lam : ℝ)
    (X : TempoParam → TempoJointSpace) : Prop :=

  ∃ A P : ℝ → ℂ,

    ContinuousOn A (Icc l e₀) ∧
    ContinuousOn P (Icc l e₀) ∧

    (∀ e ∈ Icc l e₀,

      A e =
        c18JointPhi (X (e,lam))+
          c18Period lam-
          ((B*e:ℝ):ℂ)*
            c18JointW (X (e,lam)) ∧

      P e = d17P B (X (e,lam)) ∧

      P e ≠ 0 ∧

      |Real.log ‖P e‖| ≤
        d24LogBudget B) ∧

    ∃ ec ∈ Ioo l e₀,

      d18Amplitude q A P ec = 0 ∧

      |ec-e₀| ≤ 2*B^2*e₀^3 ∧

      ∀ (Sr : TempoA16Saddle ec lam)
        (zr : ℂ),

        (7/16:ℝ)*‖zr‖ ≤
          ‖((B*ec:ℝ):ℂ)‖ →

        zr*tempoSaddleH
          Sr.a Sr.b Sr.u Sr.h Sr.R
          ec (zr^2) =
            ((B*ec:ℝ):ℂ) →

        D36ReferenceReceipt
          B E X (A ec) Sr zr


/-- Backward-compatible public D36 API. -/
theorem d36_uniform_physical_ivt_with_receipt
    (t₀ B : ℝ)
    (hB : 0 < B)
    (α : ℂ)
    (hα : α^2 = I) :

    ∃ X : TempoParam → TempoJointSpace,

      AnalyticAt ℝ X (0,1) ∧
      X (0,1) = tempoJointBase ∧

      ∃ E ≥ 0,
      ∀ᶠ q : ℕ in atTop,
        ∀ (hq : 0 < q) (lam : ℝ),

        let e₀ := tempoPhysicalEps q hq t₀

        |lam-(1+e₀*tempoA16CentralU e₀)| ≤
          10/(q:ℝ) →

        let l := d18Left B e₀

        ∀ χ : ℝ → ℝ → ℝ,

        ∃ A P : ℝ → ℂ,

          ContinuousOn A (Icc l e₀) ∧
          ContinuousOn P (Icc l e₀) ∧

          (∀ e ∈ Icc l e₀,

            A e =
              c18JointPhi (X (e,lam))+
              c18Period lam-
              ((B*e:ℝ):ℂ)*
                c18JointW (X (e,lam)) ∧

            P e = d17P B (X (e,lam)) ∧

            P e ≠ 0 ∧

            |Real.log ‖P e‖| ≤
              d24LogBudget B) ∧

          ∃ ec ∈ Ioo l e₀,
            d18Amplitude (q:ℝ) A P ec = 0 ∧

            |ec-e₀| ≤ 2*B^2*e₀^3 ∧

            ∀ (Sr : TempoA16Saddle ec lam)
              (zr : ℂ),

              (7/16:ℝ)*‖zr‖ ≤
                ‖((B*ec:ℝ):ℂ)‖ →

              zr*tempoSaddleH
                Sr.a Sr.b Sr.u Sr.h Sr.R
                ec (zr^2) =
                  ((B*ec:ℝ):ℂ) →

              D36ReferenceReceipt
                B E X (A ec) Sr zr := by

  obtain ⟨X,hX,hX0,s,hs,h35,E,hE,H⟩ :=
    d36_uniform_physical_ivt_with_branch_receipt
      t₀ B hB α hα

  exact ⟨X,hX,hX0,E,hE,H⟩


theorem d36_uniform_physical_ivt
    (t₀ B : ℝ)
    (hB : 0 < B)
    (α : ℂ)
    (hα : α^2 = I) :

    ∃ X : TempoParam → TempoJointSpace,

      AnalyticAt ℝ X (0,1) ∧
      X (0,1) = tempoJointBase ∧

      ∀ᶠ q : ℕ in atTop,
        ∀ (hq : 0 < q) (lam : ℝ),

        let e₀ := tempoPhysicalEps q hq t₀

        |lam-(1+e₀*tempoA16CentralU e₀)| ≤
          10/(q:ℝ) →

        let l := d18Left B e₀

        ∀ χ : ℝ → ℝ → ℝ,

        ∃ A P : ℝ → ℂ,

          ContinuousOn A (Icc l e₀) ∧
          ContinuousOn P (Icc l e₀) ∧

          (∀ e ∈ Icc l e₀,

            A e =
              c18JointPhi (X (e,lam))+
              c18Period lam-
              ((B*e:ℝ):ℂ)*
                c18JointW (X (e,lam)) ∧

            P e = d17P B (X (e,lam)) ∧

            P e ≠ 0 ∧

            |Real.log ‖P e‖| ≤
              d24LogBudget B) ∧

          ∃ ec ∈ Ioo l e₀,
            d18Amplitude (q:ℝ) A P ec = 0 ∧
            |ec-e₀| ≤ 2*B^2*e₀^3 := by

  obtain ⟨X,hX,hX0,E,hE,H⟩ :=
    d36_uniform_physical_ivt_with_receipt
      t₀ B hB α hα

  refine ⟨X,hX,hX0,?_⟩

  filter_upwards [H] with q Hq

  intro hq lam e₀ hnear l χ

  obtain ⟨A,P,hAc,hPc,hReg,
    ec,hec,hzero,hDist,_⟩ :=
    Hq hq lam hnear χ

  exact ⟨A,P,hAc,hPc,hReg,
    ec,hec,hzero,hDist⟩

end
end Nuttall.DeficitII
