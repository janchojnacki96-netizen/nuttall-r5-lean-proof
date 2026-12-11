import Nuttall.DeficitILensEndpointAnchorChoice
import Nuttall.DeficitILensCommonCollar
import Nuttall.DeficitIRightStripGlobalGraphEnds
import Nuttall.DeficitIPhysicalChartInwardCollar

/-!
A single shared physical C44 collar point per bank.  The chart and the
inward ray use the same Z.  Graph agreement is obtained from
B's inwardGraph_eq_closedZeroCoordinate; the signed bank and phase
identity are conclusions here, not supplied as assumptions.
-/
namespace Nuttall.DeficitI.LensEndpointCollarAnchor

open Complex Metric Set
open Nuttall.DeficitI.PhaseGraphSlope
open Nuttall.DeficitI.RightStripBoundary
open Nuttall.DeficitI.RightStripGlobalGraphEnds
open Nuttall.DeficitI.AnalyticEndpointChart
open Nuttall.DeficitI.EndpointPositivity
open Nuttall.DeficitI.PhysicalPhaseAdapter
open Nuttall.DeficitI.LowerEndpointGraph
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.LensEndpointAngles
open Nuttall.DeficitI.LensHorizontalOverlap
open Nuttall.DeficitI.LensPhysicalOrientation
open Nuttall.DeficitI.LensCommonCollar
open Nuttall.DeficitI.LensEndpointAnchorChoice

noncomputable section

/-- Integrate the two publicly certified inward slopes on the same ray.
There is no use of the phase sign in this estimate. -/
private theorem same_ray_margins
    {γ v w : ℝ→ℂ} {A : ℂ} {σ T mx my V B t : ℝ}
    (ray : PhysicalInwardRayData γ v w A σ T mx my V B)
    (ht0 : 0≤t) (htT : t<T) :
    mx*t≤(γ t).re-A.re ∧ my*t≤physicalInwardHeight γ A σ t := by
  let J := Ioo (-T) T
  let X := fun x : ℝ => (γ x).re
  let Y := physicalInwardHeight γ A σ
  have h0 : (0:ℝ)∈J := ⟨neg_lt_zero.mpr ray.radius_pos,ray.radius_pos⟩
  have ht : t∈J := ⟨(neg_lt_zero.mpr ray.radius_pos).trans_le ht0,htT⟩
  have hX (x : ℝ) (hx : x∈J) : HasDerivAt X (v x).re x :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (ray.deriv x hx)
  have hY (x : ℝ) (hx : x∈J) : HasDerivAt Y (-σ*(v x).im) x := by
    have h := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (ray.deriv x hx)
    change HasDerivAt (fun z : ℝ => σ*(A.im-(γ z).im)) (-σ*(v x).im) x
    simpa only [Complex.imCLM_apply,Function.comp_def,mul_neg,neg_mul] using
      (h.const_sub A.im).const_mul σ
  have h₁ := (convex_Ioo (-T) T).mul_sub_le_image_sub_of_le_deriv
    (f:=X) (C:=mx)
    (fun x hx => (hX x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hX x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (fun x hx => by
      rw [(hX x (interior_subset hx)).deriv]
      exact ray.horizontal x (interior_subset hx))
    0 h0 t ht ht0
  have h₂ := (convex_Ioo (-T) T).mul_sub_le_image_sub_of_le_deriv
    (f:=Y) (C:=my)
    (fun x hx => (hY x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hY x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (fun x hx => by
      rw [(hY x (interior_subset hx)).deriv]
      exact ray.vertical x (interior_subset hx))
    0 h0 t ht ht0
  exact ⟨by simpa [X,ray.anchor] using h₁,
    by simpa [Y,physicalInwardHeight,ray.anchor] using h₂⟩

/-- Exact same-chart anchor on the horizontal portion, past its
transition join.  Its height is that of the real inward collar point
Z(-t₀), not a point on a separately chosen graph. -/
theorem same_collar_bank_anchor
    {a b u h R lam ε X ρ T mx B depth rLift : ℝ}
    {Z Z₁ Z₂ F₁ F₂ : ℂ→ℂ}
    (q : Scales) (tipUpper right : Bool)
    (PD : PhaseData a b u h R lam ε) (hρ : ρ∈Ioc 0 q.ρmax)
    (haX : a<X)
    (hpos : ∀ y∈Icc (-b) b, 0<boundaryRePhase a b u h R lam ε X y)
    (hrLift : 0<rLift)
    (hDepth : q.V*q.S≤depth) (hDepthB : depth≤b)
    (hDepthG : depth≤q.my*(T/2)) (hT : q.t₁<T)
    (hDepthLift : depth≤rLift^2/(2*(1+q.V/q.my)))
    (hsmall : q.c₁*ρ/q.m≤mx*q.t₀/2) :
    let σ := sideSign tipUpper
    let s := sideSign right
    let χ := closedZeroCoordinate a b u h R lam ε X
    let A := endpointPoint a b σ
    let c := 2*(A-(a:ℂ))
    let B₀ := endpointFactor b σ
    let H := endpointH c B₀ (fun ξ => phaseM u h R ε (A+ξ))
    let κ := (σ:ℂ)*(Real.pi:ℂ)*I
    let F := fun w : ℂ => chartL H κ (w-A)
    let γ := fun t : ℝ => Z (-(t:ℂ))
    let v₁ := fun t : ℝ => -Z₁ (-(t:ℂ))
    let v₂ := fun t : ℝ => Z₂ (-(t:ℂ))
    Chart q A F F₁ F₂ Z Z₁ σ →
    PhysicalInwardRayData γ v₁ v₂ A σ T mx q.my q.V B →
    ∀ G : PhysicalInwardGraphCertificate γ v₁ v₂ A σ T mx q.my q.V B,
    (∀ y∈Icc 0 (q.my*(T/2)), F (γ (G.index y))= -(G.index y:ℂ)) →
    (∀ v∈ball (0:ℂ) rLift,
      coverL H κ v^3= -(3/4:ℂ)*physicalLocalPhase a u h R lam ε A c B₀ v) →
    (∀ ξ∈closedBall (0:ℂ) q.R, 0<(chartQ H ξ).re) →
    ∃ r∈Icc (2*(q.C₁*ρ)) q.upper,
      let l := lensHorizontal (q.c₁*ρ) (endpointLensUpper tipUpper right) r
      let w := Z l
      let ξ := w-A
      let Tcurve := curvedRoot a b χ w
      let v := Tcurve/rootFactor c B₀ ξ
      w.im=(γ q.t₀).im ∧ w.im∈Ioo (-b) b ∧ a<w.re ∧
      ((s=1 ∧ χ w.im<w.re) ∨ (s= -1 ∧ w.re<χ w.im)) ∧
      F w=l ∧ ‖ξ‖≤q.V*q.S ∧ v^2=ξ ∧
      coverL H κ v=Complex.exp (Complex.log l/2) ∧
      phaseWithRoot a u h R lam ε w Tcurve=physicalLocalPhase a u h R lam ε A c B₀ v := by
  intro σ s χ A c B₀ H κ F γ v₁ v₂ D ray G hChart hCube hQ
  have hb := PD.b_pos
  have hS : 0<q.S := q.t₀_pos.trans (q.t₀_lt_t₁.trans q.t₁_lt_S)
  have hσ : σ=1 ∨ σ= -1 := D.sign
  have hAgree (y : ℝ) (hy : y∈Icc 0 depth) : G.X y=χ (A.im-σ*y) := by
    have hZero := inwardGraph_eq_closedZeroCoordinate PD hσ q.my_pos q.V_pos hrLift haX
      hpos hDepthB hDepthG hDepthLift ray.anchor G hCube hChart
    simpa only [χ,A,endpointPoint] using hZero y hy
  have hs : s=1 ∨ s= -1 := by cases right <;> simp [s,sideSign]
  have hσabs : |σ|=1 := by rcases hσ with e|e <;> simp [e]
  have hσsq : σ*σ=1 := by rcases hσ with e|e <;> rw [e] <;> norm_num
  have h0S : (0:ℂ)∈closedBall (0:ℂ) q.S := mem_closedBall_self hS.le
  have hnorm (t : ℝ) (ht : t∈Icc q.t₀ q.t₁) :
      ‖γ t-A‖≤q.V*t := by
    have htpos : 0≤t := q.t₀_pos.le.trans ht.1
    have hts : -(t:ℂ)∈closedBall (0:ℂ) q.S := by
      simpa only [mem_closedBall,dist_zero_right,norm_neg,Complex.norm_of_nonneg htpos]
        using ht.2.trans q.t₁_lt_S.le
    have h := D.distortion 0 h0S (-(t:ℂ)) hts
    simpa only [D.zero,sub_zero,norm_neg,Complex.norm_of_nonneg htpos,γ] using h
  have hMargins (t : ℝ) (ht : t∈Icc q.t₀ q.t₁) :
      mx*t≤(γ t).re-A.re ∧ q.my*t≤physicalInwardHeight γ A σ t :=
    same_ray_margins ray (q.t₀_pos.le.trans ht.1) (ht.2.trans_lt hT)
  have hDepthAt (t : ℝ) (ht : t∈Icc q.t₀ q.t₁) :
      physicalInwardHeight γ A σ t∈Icc 0 depth := by
    refine ⟨(mul_nonneg q.my_pos.le (q.t₀_pos.le.trans ht.1)).trans (hMargins t ht).2,?_⟩
    calc
      _ ≤ |physicalInwardHeight γ A σ t| := le_abs_self _
      _ = |(γ t).im-A.im| := by rw [physicalInwardHeight,abs_mul,hσabs,one_mul,abs_sub_comm]
      _ ≤ ‖γ t-A‖ := by simpa only [Complex.sub_im] using Complex.abs_im_le_norm (γ t-A)
      _ ≤ q.V*t := hnorm t ht
      _ ≤ q.V*q.S := mul_le_mul_of_nonneg_left (ht.2.trans q.t₁_lt_S.le) q.V_pos.le
      _ ≤ depth := hDepth
  have hAxis (t : ℝ) (ht : t∈Icc q.t₀ q.t₁) :
      graphPoint χ (Z (-(t:ℂ))).im=Z (-(t:ℂ)) := by
    let y := physicalInwardHeight γ A σ t
    have hy := hDepthAt t ht
    have hyt : t∈Ioo (-T) T :=
      ⟨(neg_lt_zero.mpr ray.radius_pos).trans_le (q.t₀_pos.le.trans ht.1),ht.2.trans_lt hT⟩
    have hleft : G.index y=t := G.left t hyt
    have hpoint := G.point y ⟨hy.1,hy.2.trans hDepthG⟩
    rw [hleft,hAgree y hy] at hpoint
    have hHeight : A.im-σ*y=(γ t).im := by
      dsimp only [y,physicalInwardHeight]
      rw [← mul_assoc,hσsq,one_mul]
      ring
    rw [hHeight] at hpoint
    simpa only [γ,graphPoint] using hpoint.symm
  have ht : q.t₀∈Icc q.t₀ q.t₁ := ⟨le_rfl,q.t₀_lt_t₁.le⟩
  let w₀ := γ q.t₀
  let y₀ := w₀.im
  have hwGraph : graphPoint χ y₀=w₀ := hAxis q.t₀ ht
  have hxGraph : χ y₀=w₀.re := by
    simpa only [graphPoint,Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,
      Complex.I_re,mul_zero,zero_mul,sub_zero,add_zero] using congrArg Complex.re hwGraph
  have hyAxis : y₀∈axisHeights q Z := ⟨q.t₀,ht,rfl⟩
  have hStrip : HorizontalStrip F F₁ χ (axisHeights q Z) (-σ) q.η q.m q.M :=
    D.horizontalStrip_of_axis χ hAxis
  obtain ⟨hex,hbounds⟩ := horizontal_offset_existsUnique hStrip hyAxis hρ.1 q.c₁_pos
    (q.width_of_rho hρ).le right
  obtain ⟨d,⟨hd,hval⟩,_⟩ := hex
  obtain ⟨hlo,hhi,habs⟩ := hbounds d hd hval
  have hdCap : |d|≤q.c₁*ρ/q.m := habs.trans_le hhi
  have hM : 0<q.M := by unfold Scales.M; positivity [q.U_pos,q.μ_pos]
  have hdSign : 0<s*d := (div_pos (mul_pos q.c₁_pos hρ.1) hM).trans_le hlo
  let w := w₀+(d:ℂ)
  let l := F w
  have hwi : w.im=y₀ := by simp [w,y₀]
  have hwr : w.re=w₀.re+d := by simp [w]
  have hARe : A.re=a := rfl
  have hAIm : A.im=σ*b := rfl
  have hx : a<w.re := by
    have h₁ : mx*q.t₀≤w₀.re-a := by
      simpa only [w₀,hARe] using (hMargins q.t₀ ht).1
    have h₂ : -(mx*q.t₀/2)≤d :=
      (neg_le_neg (hdCap.trans hsmall)).trans (neg_abs_le d)
    rw [hwr]
    linarith only [h₁,h₂,mul_pos ray.x_pos q.t₀_pos]
  have hy0 : y₀∈Ioo (-b) b := by
    have h₁ : 0<physicalInwardHeight γ A σ q.t₀ :=
      (mul_pos q.my_pos q.t₀_pos).trans_le (hMargins q.t₀ ht).2
    have h₂ := (hDepthAt q.t₀ ht).2.trans hDepthB
    change 0<σ*(A.im-y₀) at h₁
    change σ*(A.im-y₀)≤b at h₂
    rw [hAIm] at h₁ h₂
    rcases hσ with e|e <;> rw [e] at h₁ h₂ <;> constructor <;> nlinarith only [h₁,h₂,hb]
  have hy : w.im∈Ioo (-b) b := hwi.symm ▸ hy0
  have hbank : (s=1 ∧ χ w.im<w.re) ∨ (s= -1 ∧ w.re<χ w.im) := by
    rw [hwi,hxGraph,hwr]
    rcases hs with e|e
    · left
      rw [e,one_mul] at hdSign
      exact ⟨e,by linarith only [hdSign]⟩
    · right
      rw [e,neg_one_mul] at hdSign
      exact ⟨e,by linarith only [hdSign]⟩
  have hlevel : l.im=(-σ)*(s*(q.c₁*ρ)) := by
    simpa only [horizontalHeight,shiftedPoint,hwGraph,l,w,s] using hval
  have hlevel' : 0<(-σ*s)*l.im := by
    rw [hlevel]
    have hm : 0<q.c₁*ρ := mul_pos q.c₁_pos hρ.1
    rcases hσ with e|e <;> rcases hs with f|f <;> rw [e,f] <;> simpa using hm
  have hDsk : w∈closedBall A q.R := D.strip_mem ht hd
  obtain ⟨hlre,hlrad,hlDisk⟩ := D.level_chart_range ht hρ hd hdCap
  change l.re<0 at hlre
  change ‖l‖∈Icc q.lower q.upper at hlrad
  change l∈closedBall (0:ℂ) q.S at hlDisk
  have hz : Z l=w := D.left w hDsk hlDisk
  have hr : ‖l‖∈Icc (2*(q.C₁*ρ)) q.upper :=
    ⟨(q.transition_radius hρ).trans hlrad.1,hlrad.2⟩
  have hhorizontal : l=lensHorizontal (q.c₁*ρ) (endpointLensUpper tipUpper right) ‖l‖ := by
    apply chartPoint_eq_lensHorizontal _ hlre.le
    rw [hlevel,endpointLensUpper_height]
  have hξ : ‖w-A‖≤q.V*q.S := by
    have hn : ‖l‖≤q.S := by simpa only [mem_closedBall,dist_zero_right] using hlDisk
    have H := D.distortion 0 h0S l hlDisk
    rw [D.zero,hz,sub_zero] at H
    exact H.trans (mul_le_mul_of_nonneg_left hn q.V_pos.le)
  have hc : ‖c‖=2*b := by
    have hA : A-(a:ℂ)=((σ*b:ℝ):ℂ)*I := by
      apply Complex.ext <;> simp [A,endpointPoint,Complex.mul_re,Complex.mul_im]
    change ‖(2:ℂ)*(A-(a:ℂ))‖=2*b
    rw [hA,norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_two,
      Complex.norm_real,Real.norm_eq_abs,abs_mul,hσabs,one_mul,abs_of_pos hb]
  have hroom : ‖w-A‖<‖c‖ := by
    rw [hc]
    linarith only [hξ,hDepth,hDepthB,hb]
  have hξdisk : w-A∈closedBall (0:ℂ) q.R := by
    rw [mem_closedBall,dist_zero_right]
    simpa only [mem_closedBall,dist_eq_norm] using hDsk
  obtain ⟨hv,hp,hphase⟩ := actual_bank_anchor_choice
    (u:=u) (h:=h) (R:=R) (lam:=lam) (ε:=ε) (H:=H)
    hb hσ hs hy hx hbank hroom (hQ _ hξdisk) hlevel'
  refine ⟨‖l‖,hr,?_⟩
  rw [←hhorizontal]
  dsimp only
  rw [hz]
  exact ⟨hwi,hy,hx,hbank,rfl,hξ,hv,hp,hphase⟩

end

#print axioms Nuttall.DeficitI.LensEndpointCollarAnchor.same_collar_bank_anchor

end Nuttall.DeficitI.LensEndpointCollarAnchor
