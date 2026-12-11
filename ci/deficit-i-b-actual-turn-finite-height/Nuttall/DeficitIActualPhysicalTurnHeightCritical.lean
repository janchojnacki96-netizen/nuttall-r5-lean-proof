import Nuttall.DeficitIAnalyticActualTurnModel
import Nuttall.DeficitIFiniteAnalyticHeightCritical
import Nuttall.DeficitILensCommonCollar
import Mathlib.Analysis.Calculus.FDeriv.Analytic

namespace Nuttall.DeficitI
open Complex Set Metric
open LensEndpointAngles LensCommonCollar
noncomputable section

/-- The ACTUAL angular turn on the same physical C44 inverse chart
has finitely many horizontal tangencies. No global monotonicity is
assumed; the true right join is the nonzero analytic anchor. -/
theorem actual_physical_turn_finite_height_critical
    {q : LensCommonCollar.Scales} {A : ℂ}
    {F FPrime FSecond Z ZPrime : ℂ→ℂ} {σ : ℝ}
    (D : LensCommonCollar.Chart q A F FPrime FSecond Z ZPrime σ)
    (side : Bool) {ρ : ℝ} (hρ : 0<ρ) (hsmall : 2*q.c₁≤q.C₁)
    (hCap : 2*(q.C₁*ρ)<q.S) :
    let J := Icc (q.C₁*ρ) (2*(q.C₁*ρ))
    let h := fun t : ℝ => (Z (lensTransition ρ q.c₁ q.C₁ side t)).im
    (J ∩ (deriv h) ⁻¹' {0}).Finite := by
  intro J h
  let d := q.C₁*ρ
  let r := 2*d
  let ew := analyticLensTurnModel ρ q.c₁ q.C₁ side
  let w := lensTransition ρ q.c₁ q.C₁ side
  let H : ℝ→ℝ := fun t => (Z (ew t)).im
  have hc0 : 0<q.C₁ := q.c₁_pos.trans_le (by linarith only [hsmall,q.c₁_pos])
  have hd : 0<d := mul_pos hc0 hρ
  have hLeft : d<r := by dsimp [r]; linarith only [hd]
  have hr : r∈J := ⟨hLeft.le,le_rfl⟩
  have hcρ : 0<q.c₁*ρ := mul_pos q.c₁_pos hρ
  have hcD : 2*(q.c₁*ρ) ≤ d := by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hsmall hρ.le
  have hE (t : ℝ) (ht : t∈J) : ew t=w t :=
    analyticLensTurnModel_eq_actual_on_closed_turn side hd ht
  have htPos (t : ℝ) (ht : t∈J) : 0<t := hd.trans_le ht.1
  have hModel (t : ℝ) (ht : t∈J) : w t∈ball (0:ℂ) q.S := by
    have en : ‖w t‖=t := lensPoint_norm t side _ (htPos t ht).le
    simpa only [Metric.mem_ball,dist_zero_right,en] using ht.2.trans_lt hCap
  have hZD : DifferentiableOn ℂ Z (ball (0:ℂ) q.S) :=
    fun z hz => (D.inverse z (ball_subset_closedBall hz)).1.differentiableAt.differentiableWithinAt
  have hZA : AnalyticOnNhd ℂ Z (ball (0:ℂ) q.S) := hZD.analyticOnNhd isOpen_ball
  have hH : AnalyticOnNhd ℝ H J := by
    intro t ht
    have hGuard : q.c₁*ρ/t ∈ Ioo (-1:ℝ) 1 := by
      have hp := div_pos hcρ (htPos t ht)
      have hb : q.c₁*ρ<t := lt_of_lt_of_le (by linarith only [hcρ,hcD]) ht.1
      exact ⟨by linarith only [hp],(div_lt_iff₀ (htPos t ht)).2 (by simpa using hb)⟩
    have hm : AnalyticAt ℝ ew t :=
      analyticLensTurnModel_analyticAt side hd.ne' (htPos t ht).ne' hGuard
    have hZ : AnalyticAt ℂ Z (ew t) := hZA _ (by rw [hE t ht]; exact hModel t ht)
    let Zew : ℝ → ℂ := fun x => Z (ew x)
    have hZw : AnalyticAt ℝ Zew t := hZ.restrictScalars.comp hm
    have him : AnalyticAt ℝ (fun z : ℂ => z.im) (Zew t) := Complex.imCLM.analyticAt _
    change AnalyticAt ℝ ((fun z : ℂ => z.im) ∘ Zew) t
    exact him.comp hZw
  have hEq (t : ℝ) (ht : t∈J) : H t=h t := by
    change (Z (ew t)).im = (Z (w t)).im
    rw [hE t ht]
  have hWithin (t : ℝ) (ht : t∈J) : UniqueDiffWithinAt ℝ J t :=
    uniqueDiffOn_Icc hLeft t ht
  have hDerEq (t : ℝ) (ht : t∈J) : deriv H t=deriv h t := by
    have Hjet : HasDerivWithinAt H (deriv H t) J t :=
      ((hH t ht).differentiableAt.hasDerivAt).hasDerivWithinAt
    have B : LensTransitionRange ρ q.c₁ q.C₁ t :=
      ⟨hρ,q.c₁_pos,hc0,hsmall,ht.1,ht.2⟩
    have hw := (lensTransition_jet B side).1
    have hZ := (D.inverse (w t) (ball_subset_closedBall (hModel t ht))).1
    have hZold := hZ.scomp t hw
    have hh := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hZold
    have hh' : DifferentiableAt ℝ h t := by
      apply HasDerivAt.differentiableAt (f' := (ZPrime (w t) *
        lensTransitionD ρ q.c₁ q.C₁ side t).im)
      simpa only [h,w,Function.comp_def,Complex.imCLM_apply,smul_eq_mul,mul_comm] using hh
    exact ((Hjet.congr_of_mem (fun x hx => (hEq x hx).symm) ht).derivWithin
      (hWithin t ht)).symm.trans (hh'.hasDerivAt.hasDerivWithinAt.derivWithin (hWithin t ht))
  have hn : deriv h r≠0 := by
    let T := lensTransitionD ρ q.c₁ q.C₁ side r
    have B : LensTransitionRange ρ q.c₁ q.C₁ r :=
      ⟨hρ,q.c₁_pos,hc0,hsmall,hr.1,hr.2⟩
    have hZ := (D.inverse (w r) (ball_subset_closedBall (hModel r hr))).1
    have hh := Complex.imCLM.hasFDerivAt.comp_hasDerivAt r
      (hZ.scomp r (lensTransition_jet B side).1)
    have hJet : HasDerivAt h ((ZPrime (w r))*T).im r := by
      simpa only [h,w,T,Function.comp_def,Complex.imCLM_apply,smul_eq_mul,mul_comm] using hh
    have he : T=lensHorizontalD (q.c₁*ρ) r :=
      (lensTransition_right_value_D ρ q.c₁ q.C₁ r side hρ q.c₁_pos hc0 hsmall le_rfl).2
    have hVert : (ZPrime (w r)).im≠0 := by
      intro hZero
      have ht := D.vertical (ball_subset_closedBall (hModel r hr))
      rw [hZero,mul_zero] at ht
      exact (not_le_of_gt q.my_pos) ht
    have hrad : 0<r^2-(q.c₁*ρ)^2 := by
      have h1 : q.c₁*ρ<r := by dsimp only [r]; linarith only [hcD,hcρ,hd]
      have hm := mul_pos (sub_pos.mpr h1) (add_pos (htPos r hr) hcρ)
      nlinarith only [hm]
    rw [hJet.deriv,he,lensHorizontalD,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,
      mul_zero,zero_add]
    exact mul_ne_zero hVert (div_ne_zero (neg_ne_zero.mpr (htPos r hr).ne')
      (Real.sqrt_pos.mpr hrad).ne')
  have hFin := finite_height_critical_on_compact_analytic_piece
    (K:=J) (U:=J) (g:=deriv H) (t₀:=r) isCompact_Icc Subset.rfl
    (convex_Icc _ _).isPreconnected hH.deriv hr (fun he => hn ((hDerEq r hr).symm.trans he))
  apply hFin.subset
  intro t ht
  exact ⟨ht.1,(hDerEq t ht.1).trans ht.2⟩

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_physical_turn_finite_height_critical
