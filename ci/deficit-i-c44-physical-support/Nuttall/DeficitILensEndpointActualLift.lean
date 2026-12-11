import Nuttall.DeficitILensEndpointOffCutSupport
import Nuttall.DeficitIRightStripGlobalGraphRegular

/-!
Actual physical lift on the same model support before branch selection.
The adapter uses the checked graph and inverse certificate at a single
shared parameter.  No contour assembly, lens geometry or anchor is an
input; P is the model support supplied to the independent off-cut lemma.
-/
namespace Nuttall.DeficitI.LensEndpointActualLift

open Complex Set Metric
open Nuttall.DeficitI.RightStripBoundary
open Nuttall.DeficitI.RightStripGlobalGraph
open Nuttall.DeficitI.RightStripGlobalGraphEnds
open Nuttall.DeficitI.RightStripGlobalGraphRegular
open Nuttall.DeficitI.PhaseGraphSlope
open Nuttall.DeficitI.AnalyticEndpointChart
open Nuttall.DeficitI.EndpointPositivity
open Nuttall.DeficitI.PhysicalPhaseAdapter
open Nuttall.DeficitI.LowerEndpointGraph
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.LensEndpointOffCutSupport

noncomputable section

set_option autoImplicit false

abbrev supportTip (p : PhaseParameterVector) (σ : ℝ) : ℂ :=
  endpointPoint (p 0) (p 1) σ

abbrev supportOffset (p : PhaseParameterVector) (σ : ℝ) : ℂ :=
  2*(supportTip p σ-(p 0:ℂ))

abbrev supportH (p : PhaseParameterVector) (σ : ℝ) : ℂ→ℂ :=
  endpointH (supportOffset p σ) (endpointFactor (p 1) σ)
    (fun ζ => phaseM (p 2) (p 3) (p 4) (p 6) (supportTip p σ+ζ))

abbrev supportKappa (σ : ℝ) : ℂ := (σ:ℂ)*(Real.pi:ℂ)*I

abbrev supportChart (p : PhaseParameterVector) (σ : ℝ) : ℂ→ℂ :=
  chartL (supportH p σ) (supportKappa σ)

abbrev supportPhase (p : PhaseParameterVector) (σ : ℝ) : ℂ→ℂ :=
  physicalLocalPhase (p 0) (p 2) (p 3) (p 4) (p 5) (p 6)
    (supportTip p σ) (supportOffset p σ) (endpointFactor (p 1) σ)

abbrev supportCut (p : PhaseParameterVector) (X : ℝ) : ℝ→ℝ :=
  closedZeroCoordinate (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) X

abbrev supportLift (p : PhaseParameterVector) (σ X : ℝ) (Z : ℂ→ℂ) (l : ℂ) : ℂ :=
  curvedRoot (p 0) (p 1) (supportCut p X) (Z l)/
    rootFactor (supportOffset p σ) (endpointFactor (p 1) σ) (Z l-supportTip p σ)

/-- The actual unselected lift is continuous at all chart support points,
and its exact quadratic/cubic data use the very same phase as the moved
cut. The result can be consumed by the independent connected-support
branch theorem, after a single actual anchor is supplied. -/
theorem actual_offcut_support_lift
    {C E X σ r s dlo dhi K T mx my Acc depth rLift : ℝ}
    {p : PhaseParameterVector} {P : Set ℂ}
    (hE : 0≤E) (hX : RightAnchor C E X) (hp : p∈saddleParamDomain C E)
    (hσ : σ=1 ∨ σ= -1) (hs : 0<s) (hdlo : 0<dlo) (hmy : 0<my)
    (hrLift : 0<rLift)
    (hDepthB : depth≤p 1) (hDepthG : depth≤my*(T/2))
    (hDepthV : s/((8/9:ℝ)*dlo)≤depth)
    (hDepthLift : depth≤rLift^2/(2*(1+((8/9:ℝ)*dlo)⁻¹/my)))
    (hP : P⊆closedBall (0:ℂ) s ∩ Complex.slitPlane)
    (D : PhysicalEndpointInverseCertificate (supportTip p σ) (supportChart p σ) r s dlo dhi K)
    (G : PhysicalInwardGraphCertificate
      (fun t => D.Z (-(t:ℂ))) (fun t => -D.Z₁ (-(t:ℂ))) (fun t => D.Z₂ (-(t:ℂ)))
      (supportTip p σ) σ T mx my ((8/9:ℝ)*dlo)⁻¹ Acc)
    (hChart : ∀ y∈Icc 0 (my*(T/2)),
      supportChart p σ (D.Z (-(G.index y:ℂ))-supportTip p σ)= -(G.index y:ℂ))
    (hLocal : ∀ v∈ball (0:ℂ) rLift, AnalyticAt ℂ (supportPhase p σ) v ∧
      coverL (supportH p σ) (supportKappa σ) v^3= -(3/4:ℂ)*supportPhase p σ v) :
    ContinuousOn (supportLift p σ X D.Z) P ∧
      ContinuousOn (supportPhase p σ) (supportLift p σ X D.Z '' P) ∧
      ∀ l∈P, D.Z l∉curvedCut (p 1) (supportCut p X) ∧
        supportLift p σ X D.Z l∈ball (0:ℂ) rLift ∧
        (supportLift p σ X D.Z l)^2=D.Z l-supportTip p σ ∧
        supportChart p σ ((supportLift p σ X D.Z l)^2)=l ∧
        coverL (supportH p σ) (supportKappa σ) (supportLift p σ X D.Z l)^3=
          -(3/4:ℂ)*supportPhase p σ (supportLift p σ X D.Z l) ∧
        phaseWithRoot (p 0) (p 2) (p 3) (p 4) (p 5) (p 6) (D.Z l)
           (curvedRoot (p 0) (p 1) (supportCut p X) (D.Z l))=
          supportPhase p σ (supportLift p σ X D.Z l) := by
  let a := p 0
  let b := p 1
  let u := p 2
  let h := p 3
  let R := p 4
  let lam := p 5
  let ε := p 6
  let A := supportTip p σ
  let c := supportOffset p σ
  let B₀ := endpointFactor b σ
  let H := supportH p σ
  let κ := supportKappa σ
  let L := supportChart p σ
  let Φ := supportPhase p σ
  let χ := supportCut p X
  let V := ((8/9:ℝ)*dlo)⁻¹
  let γ := fun t : ℝ => D.Z (-(t:ℂ))
  let ξ := fun l : ℂ => D.Z l-A
  let Tcurve := fun l : ℂ => curvedRoot a b χ (D.Z l)
  let v := supportLift p σ X D.Z
  have box := saddleParamDomain_inputs hE hp
  have PD : PhaseData a b u h R lam ε := box.1
  have hb := PD.b_pos
  have haX : a<X := by
    change p 0<X
    linarith only [box.2.1,hX.1,endpointRMax_pos C]
  have hpos : ∀ y∈Icc (-b) b, 0<boundaryRePhase a b u h R lam ε X y :=
    hX.2 p hp
  have hcV : 0<V := inv_pos.mpr (by positivity : 0<(8/9:ℝ)*dlo)
  have hDepthStrict : depth<rLift^2 := by
    refine hDepthLift.trans_lt (div_lt_self (sq_pos_of_pos hrLift) ?_)
    have ht : 0<V/my := div_pos hcV hmy
    change 1<2*(1+V/my)
    linarith only [ht]
  have hden : 0<(8/9:ℝ)*dlo := by positivity
  have hγ₀ : γ 0=A := by simpa only [γ,Complex.ofReal_zero,neg_zero] using D.zero
  have hGraph : ∀ y∈Icc 0 depth, G.X y=χ (A.im-σ*y) :=
    inwardGraph_eq_closedZeroCoordinate PD hσ hmy hcV hrLift haX hpos
      hDepthB hDepthG hDepthLift hγ₀ G (fun w hw => (hLocal w hw).2) hChart
  have hoff (l : ℂ) (hl : l∈P) : D.Z l∉curvedCut b χ ∧ ‖ξ l‖≤depth :=
    actual_chart_support_avoids_cut D G hσ (show A.im=σ*b from rfl) hs hden
      hDepthG hDepthV hGraph hChart hP l hl
  have hχC : ContinuousOn χ (Icc (-b) b) := closedZeroCoordinate_continuousOn hE hX hp
  have hχL : χ (-b)=a :=
    by simpa only [χ,supportCut,neg_one_mul] using
      closedZeroCoordinate_tip a b u h R lam ε X (-1) (Or.inr rfl)
  have hχU : χ b=a :=
    by simpa only [χ,supportCut,one_mul] using
      closedZeroCoordinate_tip a b u h R lam ε X 1 (Or.inl rfl)
  have hχR (y : ℝ) (hy : y∈Ioo (-b) b) : a<χ y := by
    change a<closedZeroCoordinate a b u h R lam ε X y
    rw [closedZeroCoordinate_eq_interior hy]
    exact (zeroCoordinate_spec PD haX hy (hpos y ⟨hy.1.le,hy.2.le⟩)).1.1
  have hTipA : cartPoint a b∈curvedCut b χ := by
    change (cartPoint a b).im∈Icc (-b) b ∧
      (cartPoint a b).re=χ (cartPoint a b).im
    constructor
    · simpa only [cartPoint_im] using (show b∈Icc (-b) b from ⟨by linarith only [hb],le_rfl⟩)
    · simp [hχU]
  have hTipB : cartPoint a (-b)∈curvedCut b χ := by
    change (cartPoint a (-b)).im∈Icc (-b) b ∧
      (cartPoint a (-b)).re=χ (cartPoint a (-b)).im
    constructor
    · simpa only [cartPoint_im] using (show -b∈Icc (-b) b from ⟨le_rfl,by linarith only [hb]⟩)
    · simp [hχL]
  have hσabs : |σ|=1 := by rcases hσ with e|e <;> simp [e]
  have hA : A=cartPoint a (σ*b) := by
    apply Complex.ext <;> simp [A,a,b,supportTip,endpointPoint]
  have hAI : A-(a:ℂ)=((σ*b:ℝ):ℂ)*I := by
    apply Complex.ext <;> simp [A,a,b,supportTip,endpointPoint,Complex.mul_re,Complex.mul_im]
  have hcp : ‖c‖=2*b := by
    change ‖(2:ℂ)*(A-(a:ℂ))‖=2*b
    rw [hAI,norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_two,
      Complex.norm_real,Real.norm_eq_abs,abs_mul,hσabs,one_mul,abs_of_pos hb]
  have hc : c≠0 := norm_pos_iff.mp (by rw [hcp]; positivity)
  have hB : B₀^2=c := by
    rcases hσ with e|e <;> apply Complex.ext <;>
      simp [A,c,supportOffset,supportTip,B₀,endpointFactor,endpointPoint,e,pow_two,Complex.mul_re,Complex.mul_im] <;>
      nlinarith only [Real.sq_sqrt hb.le]
  have hRoom (l : ℂ) (hl : l∈P) : ‖ξ l‖<‖c‖ := by
    rw [hcp]
    linarith only [(hoff l hl).2,hDepthB,hb]
  have hLog (l : ℂ) (hl : l∈P) : 1+ξ l/c∈Complex.slitPlane := by
    apply Complex.mem_slitPlane_of_norm_lt_one
    rw [norm_div,div_lt_one (norm_pos_iff.mpr hc)]
    exact hRoom l hl
  let Fct := fun l : ℂ => rootFactor c B₀ (ξ l)
  have hFSq (l : ℂ) (hl : l∈P) : (Fct l)^2=c+ξ l :=
    rootFactor_square hc hB (Complex.slitPlane_ne_zero (hLog l hl))
  have hFn (l : ℂ) (hl : l∈P) : Fct l≠0 := by
    intro e
    have hs := hFSq l hl
    rw [e,zero_pow (by decide : (2:ℕ)≠0)] at hs
    have he : ξ l= -c := by linear_combination -hs
    exact (ne_of_lt (hRoom l hl)) (by rw [he,norm_neg])
  have hZ : ContinuousOn D.Z P := fun l hl =>
    (D.analytic l (hP hl).1).continuousAt.continuousWithinAt
  have hξ : ContinuousOn ξ P := hZ.sub continuousOn_const
  have hLogC : ContinuousOn (fun l => Complex.log (1+ξ l/c)) P := by
    have hIn : ContinuousOn (fun l => 1+ξ l/c) P :=
      continuousOn_const.add (hξ.div_const c)
    intro l hl
    change ContinuousWithinAt (Complex.log ∘ (fun x : ℂ => 1+ξ x/c)) P l
    exact (continuousAt_clog (hLog l hl)).comp_continuousWithinAt
      (f:=fun x : ℂ => 1+ξ x/c) (hIn l hl)
  have hFC : ContinuousOn Fct P :=
    continuousOn_const.mul (Complex.continuous_exp.comp_continuousOn (hLogC.div_const 2))
  have hTC : ContinuousOn Tcurve P :=
    (curvedRoot_holomorphic hb hχC hχL hχU hχR).continuousOn.comp hZ
      (fun l hl => (hoff l hl).1)
  have hvC : ContinuousOn v P := hTC.div hFC hFn
  have hOpp (l : ℂ) : c+ξ l=D.Z l-cartPoint a (-σ*b) := by
    have hPair : A+cartPoint a (-σ*b)=2*(a:ℂ) := by
      apply Complex.ext <;>
        simp [A,supportTip,endpointPoint,Complex.mul_re,Complex.mul_im] <;> ring
    change 2*(A-(a:ℂ)) + (D.Z l-A) = D.Z l-cartPoint a (-σ*b)
    linear_combination hPair
  have hSq (l : ℂ) (hl : l∈P) : (v l)^2=ξ l := by
    have hOff := (hoff l hl).1
    have hAne : D.Z l≠cartPoint a b := fun e => hOff (e.symm ▸ hTipA)
    have hBne : D.Z l≠cartPoint a (-b) := fun e => hOff (e.symm ▸ hTipB)
    have hT : (Tcurve l)^2=ξ l*(c+ξ l) := by
      change (curvedRoot a b χ (D.Z l))^2=(D.Z l-A)*(c+ξ l)
      rw [curvedRoot_square hAne hBne,hOpp, hA]
      rcases hσ with e|e <;> simp [e,mul_comm]
    change (Tcurve l/Fct l)^2=ξ l
    rw [div_pow,hT,←hFSq l hl,mul_div_cancel_right₀ _ (pow_ne_zero 2 (hFn l hl))]
  have hvMem (l : ℂ) (hl : l∈P) : v l∈ball (0:ℂ) rLift := by
    have he : ‖v l‖^2=‖ξ l‖ := by rw [←norm_pow,hSq l hl]
    rw [mem_ball_iff_norm,sub_zero]
    apply (sq_lt_sq₀ (norm_nonneg _) hrLift.le).1
    rw [he]
    exact (hoff l hl).2.trans_lt hDepthStrict
  have hΦC : ContinuousOn Φ (v '' P) := by
    rintro _ ⟨l,hl,rfl⟩
    exact ((hLocal _ (hvMem l hl)).1).continuousAt.continuousWithinAt
  refine ⟨hvC,hΦC,?_⟩
  intro l hl
  have heq : L ((v l)^2)=l := by rw [hSq l hl]; exact (D.right l (hP hl).1).2
  have hW : A+(v l)^2=D.Z l := by
    rw [hSq l hl]
    change A+(D.Z l-A)=D.Z l
    ring
  have hT' : v l*rootFactor c B₀ ((v l)^2)=Tcurve l := by
    rw [hSq l hl]
    exact div_mul_cancel₀ _ (hFn l hl)
  have hPhase : phaseWithRoot a u h R lam ε (D.Z l) (Tcurve l)=Φ (v l) := by
    change _=physicalLocalPhase a u h R lam ε A c B₀ (v l)
    unfold phaseWithRoot physicalLocalPhase liftedG liftedSheet rootSheet
    rw [hW]
    simp only [one_mul,neg_mul,hT']
  exact ⟨(hoff l hl).1,hvMem l hl,hSq l hl,heq,(hLocal _ (hvMem l hl)).2,hPhase⟩

end

#print axioms Nuttall.DeficitI.LensEndpointActualLift.actual_offcut_support_lift

end Nuttall.DeficitI.LensEndpointActualLift
