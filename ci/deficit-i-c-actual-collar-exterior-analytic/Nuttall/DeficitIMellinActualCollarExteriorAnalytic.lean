import Nuttall.DeficitIMellinActualExteriorFixedHAnalytic
import Nuttall.DeficitILensEndpointActualOriginalSourceClearance
import Nuttall.DeficitICauchyLensCollarTurnGap

/-! The two fixed exterior H germs at a genuine ordinary collar
point, with the strict real Mellin clearance and nonreal center
deduced from that same native radial piece. No selection of a
new source, arclength point, or exterior normalization. -/
namespace Nuttall.DeficitI

open Complex Set Metric Filter MeasureTheory HomogeneousRow TruncatedDeformation CurvedRoot
open LensEndpointAngles LensCommonCollar PhysicalCutClearance SzegoLocalTubeBound OuterLog
open scoped Topology Matrix

noncomputable section
set_option autoImplicit false

set_option maxHeartbeats 450000 in
/-- Same-collar physical tube, sign, and original-source clearance.
The numerical reach bound implies pointwise tube membership on the
open native collar; no new chart or tube is selected. -/
theorem CauchyLensEndpointCollar.actual_collar_analytic_geometry
    {A : ℂ} {L L₁ L₂ : ℂ→ℂ} {C : CauchyLensEndpointChart}
    {dlo dhi ρ s a b σ M : ℝ} {χ : ℝ→ℝ}
    (q : Scales)
    (D : PhysicalEndpointInverseCertificate A L q.R q.S dlo dhi q.K)
    (DC : Chart q A (fun w => L (w-A)) L₁ L₂ D.Z D.Z₁ σ)
    (P : CauchyLensEndpointCollar C ρ)
    (hZ : C.Z=D.Z) (hA : A=cartPoint a (σ*b)) (hb : 0<b)
    (hStop : P.stop<q.S) (hDepth : q.V*q.S≤b) (hTube : q.V*P.stop≤M*ρ)
    (hs : s∈Ioo 0 P.len) (hEnds : χ (-b)=a ∧ χ b=a)
    (hCutSlit : ∀ z∈closedBall (0:ℂ) q.S ∩ Complex.slitPlane, D.Z z∉curvedCut b χ) :
    P.point s∉range (physicalMomentPoint a b χ) ∧
    0<σ*(P.point s).im ∧
    P.point s∈physicalCutTube (curvedCut b χ) (M*ρ) := by
  have hs' : s∈Icc 0 P.len := Ioo_subset_Icc_self hs
  have hL : P.len∈Icc 0 P.len := ⟨hs.1.le.trans hs.2.le,le_rfl⟩
  let r := P.curveIndex s
  have hr : r∈Icc P.start P.stop := P.curveIndex_mem hs'
  have hr0 : 0<r := P.start_pos.trans_le hr.1
  have hrStop : r<P.stop := by
    have H := P.regular.inverse_strictMonoOn hs' hL hs.2
    simpa only [r,CauchyLensEndpointCollar.curveIndex,CauchyLensEndpointCollar.len,
      P.regular.inverse_right] using H
  let l := lensPoint r P.side (Real.pi/3)
  have hR : cauchyAiryLensDirection P.side*(r:ℂ)=l := by
    rw [← d8AiryModelRay_eq]
    simp [l,lensRay,lensRayDir,lensPoint,Complex.exp_ofReal_mul_I]
  have hW : P.point s=D.Z l := by
    rw [P.point_index,CauchyLensEndpointChart.point,hZ]
    exact congrArg D.Z hR
  have hnorm : ‖l‖=r := lensPoint_norm r P.side _ hr0.le
  obtain ⟨hSlit,hCone⟩ := lensPoint_slit_left_cone P.side hr0
    (by positivity : 0<Real.pi/3) le_rfl
  have hmod : l∈closedBall (0:ℂ) q.S ∩ Complex.slitPlane := by
    refine ⟨?_,hSlit⟩
    rw [mem_closedBall,dist_zero_right,hnorm]
    exact (hrStop.trans hStop).le
  have hOff : P.point s∉range (physicalMomentPoint a b χ) := by
    rw [hW,physicalMomentPoint_range_eq hEnds]
    exact fun hh => hh.elim (hCutSlit l hmod)
      (DC.model_cone_off_original_rays hA hb hDepth hmod.1
        (Complex.slitPlane_ne_zero hmod.2) hCone)
  have hS : (0:ℝ)≤q.S := (hr0.trans (hrStop.trans hStop)).le
  have hDist : ‖P.point s-A‖≤q.V*r := by
    have H := DC.distortion 0 (mem_closedBall_self hS) l hmod.1
    rw [D.zero,sub_zero,hnorm] at H
    simpa only [hW] using H
  have hNear : ‖P.point s-A‖<b :=
    hDist.trans_lt ((mul_lt_mul_of_pos_left (hrStop.trans hStop) q.V_pos).trans_le hDepth)
  have hIm : |(P.point s).im-A.im|<b := by
    simpa only [Complex.sub_im] using (Complex.abs_im_le_norm (P.point s-A)).trans_lt hNear
  have hAi : A.im=σ*b := by rw [hA,cartPoint_im]
  have hSign : 0<σ*(P.point s).im := by
    have H := abs_lt.mp hIm
    rcases DC.sign with hσ|hσ
    · rw [hAi,hσ,one_mul] at H
      rw [hσ,one_mul]
      linarith only [H.1]
    · rw [hAi,hσ,neg_one_mul] at H
      rw [hσ,neg_one_mul]
      linarith only [H.2]
  have hTip : A∈curvedCut b χ := by
    change A.im∈Icc (-b) b ∧ A.re=χ A.im
    rw [hAi,hA,cartPoint_re]
    rcases DC.sign with hσ|hσ
    · simpa only [hσ,one_mul,hEnds.2] using
        (show b∈Icc (-b) b ∧ a=a from ⟨⟨by linarith,le_rfl⟩,rfl⟩)
    · simpa only [hσ,neg_one_mul,hEnds.1] using
        (show -b∈Icc (-b) b ∧ a=a from ⟨⟨le_rfl,by linarith⟩,rfl⟩)
  have hBound : ‖P.point s-A‖<M*ρ :=
    hDist.trans_lt ((mul_lt_mul_of_pos_left hrStop q.V_pos).trans_le hTube)
  have hWtube : P.point s∈physicalCutTube (curvedCut b χ) (M*ρ) := by
    change infDist (P.point s) (curvedCut b χ)<M*ρ
    exact (infDist_le_dist_of_mem hTip).trans_lt (by simpa only [dist_eq_norm] using hBound)
  exact ⟨hOff,hSign,hWtube⟩

set_option maxHeartbeats 500000 in
theorem CauchyLensEndpointCollar.actual_mellin_exterior_H_fixed_labels_analytic
    {q p : ℕ} (hq : 0<q) (t : ℝ) (hX : 0<Real.pi*Real.exp (4*t))
    (c : Fin p→ℂ)
    {A : ℂ} {L L₁ L₂ : ℂ→ℂ} {C : CauchyLensEndpointChart}
    {dlo dhi ρ s a b σ M u h R lam dTube Xr δ Kmax Ls η B G : ℝ}
    {χ : ℝ→ℝ} {U V W : Set ℂ}
    (sc : Scales)
    (D : PhysicalEndpointInverseCertificate A L sc.R sc.S dlo dhi sc.K)
    (DC : Chart sc A (fun w => L (w-A)) L₁ L₂ D.Z D.Z₁ σ)
    (P : CauchyLensEndpointCollar C ρ)
    (hZ : C.Z=D.Z) (hA : A=cartPoint a (σ*b)) (hb : 0<b)
    (hStop : P.stop<sc.S) (hDepth : sc.V*sc.S≤b) (hTube : sc.V*P.stop≤M*ρ)
    (hs : s∈Ioo 0 P.len) (hρ : 0≤ρ) (hu : 0<u)
    (hχ : ContinuousOn χ (Icc (-b) b)) (hEnds : χ (-b)=a ∧ χ b=a)
    (hRight : ∀ y∈Ioo (-b) b, a<χ y)
    (hCutSlit : ∀ z∈closedBall (0:ℂ) sc.S ∩ Complex.slitPlane, D.Z z∉curvedCut b χ)
    (HT : PhysicalCutTubeClearance a δ Kmax dTube ρ M 128 (curvedCut b χ))
    (HS : SzegoLocalTubeData a b Xr Ls η B G χ (deriv χ) (weightLog dTube) U V W)
    (region : Option Bool) (ell : ℂ) :
    let ε := (mellinW q (Real.pi*Real.exp (4*t)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    dTube=d → 128≤d*a →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
      (scaledMellinWeight q t d)) →
    ∀ j : Fin 2, AnalyticAt ℂ
      (fun z => (physicalMellinLensRow region q p a b u h R lam d ε χ c ell z
        ᵥ* physicalMellinOuterModelInv a b d χ z) j) (P.point s) := by
  intro ε d hdEq ha hInt j
  obtain ⟨hOff,hSign,hTubeW⟩ :=
    CauchyLensEndpointCollar.actual_collar_analytic_geometry sc D DC P hZ hA hb hStop hDepth hTube hs hEnds hCutSlit
  have hi : (P.point s).im≠0 := by
    intro hzero
    rw [hzero,mul_zero] at hSign
    exact (lt_irrefl _ hSign)
  have hStrict : 128<d*(P.point s).re := by
    have H := (HT.tube_disk_pointwise _ hTubeW _ (mem_closedBall_self hρ)).1
    simpa only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,hdEq] using H
  exact actual_mellin_exterior_fixed_label_H_entry_analyticAt_nonreal_off_source
    (h:=h) (R:=R) (lam:=lam) hq t hX c hρ hb hu HT HS hχ hEnds hRight hOff hi
    region ell hdEq ha hStrict hInt j

end

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.CauchyLensEndpointCollar.actual_mellin_exterior_H_fixed_labels_analytic

#print axioms Nuttall.DeficitI.CauchyLensEndpointCollar.actual_collar_analytic_geometry
