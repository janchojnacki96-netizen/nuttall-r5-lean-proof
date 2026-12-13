import Nuttall.DeficitIISaddleGeometryDerivative
import Nuttall.DeficitIISaddleCommonPhase
import Nuttall.DeficitIISaddleJointBranch
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Metric Filter
open Nuttall.DeficitI.MellinScalarSaddle
open scoped Topology

noncomputable section

private theorem d35_expHalf_eq_sqrt
    {v : ℝ} (hv : 0 < v) :
    Real.exp (Real.log v/2) = Real.sqrt v := by
  rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos hv]
  congr 1
  ring

/-- Full analytic C18 parameter chart from the
existing D19 reciprocal germ.

All physical coordinates are identified by
the scalar uniqueness theorem from Deficit I. -/
theorem d35_physical_parameter_germ :
    ∃ Y : TempoParam → TempoJointParams,
      AnalyticAt ℝ Y (0,1) ∧
      Y (0,1) = tempoJointBase.1 ∧

      ∀ᶠ p in 𝓝 ((0,1):TempoParam),

        0 ≤ p.1 →
        0 < p.2 →
        p.2 ≤ 4/3 →

        ∀ S : TempoA16Saddle p.1 p.2,

          Y p =
            c18Params
              S.a S.b S.u S.h S.R p.1 := by

  obtain ⟨k,hk,hk0,hkEq⟩ :=
    d19_reciprocal_germ_public

  let p0 : TempoParam := (0,1)

  let R (p : TempoParam) := 2/k p
  let h (p : TempoParam) := p.2/(k p+p.1)
  let u (p : TempoParam) := R p-h p
  let a (p : TempoParam) := u p-h p

  let b (p : TempoParam) :=
    Real.exp (Real.log (4*u p*h p)/2)

  let c (p : TempoParam) :=
    Real.exp (Real.log (2*b p)/2)

  let Y (p : TempoParam) : TempoJointParams :=
    ![(a p:ℂ),(b p:ℂ),(u p:ℂ),
      (h p:ℂ),(R p:ℂ),(p.1:ℂ),(c p:ℂ)]

  have hR0 : R p0 = 2 := by
    norm_num [R,p0,hk0]

  have hh0 : h p0 = 1 := by
    norm_num [h,p0,hk0]

  have hu0 : u p0 = 1 := by
    norm_num [u,hR0,hh0]

  have ha0 : a p0 = 0 := by
    norm_num [a,hu0,hh0]

  have hb0 : b p0 = 2 := by
    unfold b
    rw [hu0,hh0]
    rw [d35_expHalf_eq_sqrt (by positivity)]
    norm_num

  have hc0 : c p0 = 2 := by
    unfold c
    rw [hb0]
    rw [d35_expHalf_eq_sqrt (by positivity)]
    norm_num

  have hRa : AnalyticAt ℝ R p0 :=
    analyticAt_const.div hk
      (by simp [p0,hk0])

  have hha : AnalyticAt ℝ h p0 :=
    analyticAt_snd.div
      (hk.add analyticAt_fst)
      (by simp [p0,hk0])

  have hua : AnalyticAt ℝ u p0 :=
    hRa.sub hha

  have haa : AnalyticAt ℝ a p0 :=
    hua.sub hha

  have hbArg :
      AnalyticAt ℝ
        (fun p => 4*u p*h p) p0 :=
    (analyticAt_const.mul hua).mul hha

  have hba : AnalyticAt ℝ b p0 := by
    unfold b
    have hp : 0 < 4*u p0*h p0 := by rw [hu0,hh0]; norm_num
    have hl : AnalyticAt ℝ (fun p => Real.log (4*u p*h p)) p0 :=
      AnalyticAt.comp (f := fun p : TempoParam => 4*u p*h p)
        (analyticAt_log hp) hbArg
    have hd : AnalyticAt ℝ (fun p : TempoParam => Real.log (4*u p*h p) / 2) p0 := hl.div_const
    exact hd.rexp'

  have hcArg :
      AnalyticAt ℝ
        (fun p => 2*b p) p0 :=
    analyticAt_const.mul hba

  have hca : AnalyticAt ℝ c p0 := by
    unfold c
    have hp : 0 < 2*b p0 := by rw [hb0]; norm_num
    have hl : AnalyticAt ℝ (fun p => Real.log (2*b p)) p0 :=
      AnalyticAt.comp (f := fun p : TempoParam => 2*b p)
        (analyticAt_log hp) hcArg
    have hd : AnalyticAt ℝ (fun p : TempoParam => Real.log (2*b p) / 2) p0 := hl.div_const
    exact hd.rexp'

  have lift {f : TempoParam → ℝ}
      (hf : AnalyticAt ℝ f p0) :
      AnalyticAt ℝ (fun p => (f p:ℂ)) p0 :=
    (Complex.ofRealCLM.analyticAt _).comp hf

  have hYa : AnalyticAt ℝ Y p0 := by
    apply analyticAt_pi_iff.mpr
    intro i
    fin_cases i
    · simpa [Y] using lift haa
    · simpa [Y] using lift hba
    · simpa [Y] using lift hua
    · simpa [Y] using lift hha
    · simpa [Y] using lift hRa
    · simpa [Y] using
        lift (show AnalyticAt ℝ
          (fun p : TempoParam => p.1) p0
          from analyticAt_fst)
    · simpa [Y] using lift hca

  have hY0 : Y p0 = tempoJointBase.1 := by
    ext i
    fin_cases i <;>
      simp [Y,tempoJointBase,p0,
        ha0,hb0,hu0,hh0,hR0,hc0]

  have hkp : ∀ᶠ p in 𝓝 p0, 0 < k p :=
    continuousAt_const.eventually_lt
      hk.continuousAt
      (by simp [p0,hk0])

  have hplus :
      ∀ᶠ p in 𝓝 p0, 0 < k p+p.1 :=
    continuousAt_const.eventually_lt
      (hk.continuousAt.add
        continuous_fst.continuousAt)
      (by simp [p0,hk0])

  refine ⟨Y,hYa,hY0,?_⟩

  filter_upwards [hkEq,hkp,hplus]
    with p hke hkp hplus

  intro he hlam hlamU S

  have hRpos : 0 < R p := by
    unfold R
    positivity

  have hHscaled :
      scalarH p.2 p.1 (R p) = h p := by
    unfold R h scalarH
    rw [show
      2+p.1*(2/k p) =
        2*(k p+p.1)/k p by
          field_simp [hkp.ne'] <;> ring]
    field_simp [hkp.ne',hplus.ne'] <;> ring

  have hUeq :
      scalarU p.2 p.1 (R p) = u p := by
    rw [scalarU_eq_sub,hHscaled]

  have hRec : 2/R p = k p := by
    unfold R
    field_simp [hkp.ne']

  have hSolve :
      2/R p =
        1+p.1*(Real.log
          (scalarU p.2 p.1 (R p))+
            1-tempoSaddleC) := by
    rw [hRec,hUeq]
    exact hke

  obtain ⟨R0,hR0',huniq⟩ :=
    existsUnique_scalar_radius
      (C:=tempoSaddleC) hlam hlamU he

  have hSU' :
      S.u = scalarU p.2 p.1 S.R := by
    rw [scalarU_eq_sub,S.u_eq,S.h_eq,scalarH]

  have hSsolve :
      2/S.R =
        1+p.1*(Real.log
          (scalarU p.2 p.1 S.R)+
            1-tempoSaddleC) := by
    rw [← hSU']
    exact S.solve

  have hSR : S.R = R p :=
    (huniq S.R ⟨by linarith only [S.R_box.1],hSsolve⟩).trans
      (huniq (R p) ⟨hRpos,hSolve⟩).symm

  have hSH : S.h = h p := by
    calc
      S.h = scalarH p.2 p.1 S.R := S.h_eq
      _ = _ := by rw [hSR,hHscaled]

  have hSU : S.u = u p := by
    rw [S.u_eq,hSR,hSH]

  have hSA : S.a = a p := by
    rw [S.a_eq,hSU,hSH]

  have hbPos : 0 < 4*u p*h p := by
    have huPos : 0 < u p := by rw [← hSU]; linarith only [S.u_lower]
    have hhPos : 0 < h p := div_pos hlam hplus
    positivity

  have hSB : S.b = b p := by
    unfold b
    rw [d35_expHalf_eq_sqrt hbPos,
      ← hSU,← hSH,← S.b_eq,
      Real.sqrt_sq S.b_pos.le]

  have hcEq : c p = Real.sqrt (2*S.b) := by
    unfold c
    rw [← hSB]
    exact d35_expHalf_eq_sqrt (mul_pos (by norm_num) S.b_pos)

  simp [Y,c18Params,hSA,hSB,hSU,hSH,hSR,hcEq]

end
end Nuttall.DeficitII
