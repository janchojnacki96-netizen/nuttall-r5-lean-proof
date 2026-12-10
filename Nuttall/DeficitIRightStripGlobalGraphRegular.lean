import Nuttall.DeficitIRightStripGlobalGraphEnds
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! Regularity of the actual D5 zero graph on the strip interior. The
complex derivative is used before taking its real part. -/
namespace Nuttall.DeficitI.RightStripGlobalGraphRegular

open Complex Set Filter MeasureTheory Metric
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.BranchCompatibility
open Nuttall.DeficitI.PhaseGraphSlope
open Nuttall.DeficitI.PhysicalEndpointChart
open Nuttall.DeficitI.RightStripPhase
open Nuttall.DeficitI.RightStripBoundary
open Nuttall.DeficitI.RightStripGlobalGraph
open Nuttall.DeficitI.RightStripGlobalGraphEnds
open scoped Topology BigOperators

noncomputable section

def openRightStrip (a b : ℝ) : Set ℂ := {w | a<w.re ∧ w.im∈Ioo (-b) b}

theorem isOpen_openRightStrip (a b : ℝ) : IsOpen (openRightStrip a b) :=
  (isOpen_Ioi.preimage Complex.continuous_re).inter (isOpen_Ioo.preimage Complex.continuous_im)

def phaseDerivative (a b u h R ε : ℝ) (w : ℂ) : ℂ :=
  closedStripRoot a b w*phaseM u h R ε w

theorem actualPhase_hasDerivAt {a b u h R lam ε : ℝ} {w : ℂ}
    (d : PhaseData a b u h R lam ε) (hw : w∈openRightStrip a b) :
    HasDerivAt (closedRightStripPhase a b u h R lam ε) (phaseDerivative a b u h R ε w) w := by
  have H := rightStripPhase_hasDerivAt d.a_nonneg d.u_pos d.h_pos d.R_pos d.a_eq d.b_sq
    d.R_eq d.lam_eq hw.1 hw.2
  rw [← closedStripRoot_eq_stripRoot hw.2] at H
  have hN : ∀ᶠ z in 𝓝 w, z∈openRightStrip a b := (isOpen_openRightStrip a b).mem_nhds hw
  exact H.congr_of_eventuallyEq (hN.mono fun _ hz => closedRightStripPhase_eq hz.2)

theorem actualPhase_analyticAt {a b u h R lam ε : ℝ} {w : ℂ}
    (d : PhaseData a b u h R lam ε) (hw : w∈openRightStrip a b) :
    AnalyticAt ℂ (closedRightStripPhase a b u h R lam ε) w := by
  have hD : DifferentiableOn ℂ (closedRightStripPhase a b u h R lam ε) (openRightStrip a b) :=
    fun z hz => (actualPhase_hasDerivAt d hz).differentiableAt.differentiableWithinAt
  exact hD.analyticOnNhd (isOpen_openRightStrip a b) w hw

theorem phaseDerivative_analyticAt {a b u h R lam ε : ℝ} {w : ℂ}
    (d : PhaseData a b u h R lam ε) (hw : w∈openRightStrip a b) :
    AnalyticAt ℂ (phaseDerivative a b u h R ε) w := by
  have hN : ∀ᶠ z in 𝓝 w, z∈openRightStrip a b := (isOpen_openRightStrip a b).mem_nhds hw
  exact ((actualPhase_analyticAt d hw).deriv).congr
    (hN.mono fun _ hz => (actualPhase_hasDerivAt d hz).deriv)

theorem phaseDerivative_re_pos {a b u h R lam ε : ℝ} {w : ℂ}
    (d : PhaseData a b u h R lam ε) (hw : w∈openRightStrip a b) :
    0<(phaseDerivative a b u h R ε w).re := by
  rw [phaseDerivative,closedStripRoot_eq_stripRoot hw.2]
  exact physical_phase_re_pos d.a_nonneg hw.1 hw.2 d.u_pos d.h_pos.le d.R_pos d.eps_nonneg

private theorem analytic_real_zeroGraph_via_inverse {F : ℂ→ℂ} {χ : ℝ→ℝ}
    {w₀ d : ℂ} (hF : AnalyticAt ℂ F w₀) (hD : HasDerivAt F d w₀)
    (hd : 0<d.re) (hF₀ : (F w₀).re=0)
    (hUni : ∀ᶠ w in 𝓝 w₀, (F w).re=0 → χ w.im=w.re) :
    AnalyticAt ℝ χ w₀.im := by
  let L (w : ℂ) := F (w₀+w)-F w₀
  have hLd : HasDerivAt L d 0 := by
    have H := hD.comp_of_eq 0 ((hasDerivAt_id' (0:ℂ)).const_add w₀) (by simp)
    simpa [L,Function.comp_def] using H.sub_const (F w₀)
  have hLa : AnalyticAt ℂ L 0 := by
    have H : AnalyticAt ℂ (fun z : ℂ => w₀+z) 0 := analyticAt_const.add analyticAt_id
    exact (hF.comp_of_eq H (by simp)).sub analyticAt_const
  have hd0 : d≠0 := by intro H; rw [H,Complex.zero_re] at hd; linarith
  obtain ⟨Z,hZa,hZ₀,hZd,_,hZr⟩ :=
    analytic_inverse_at_zero hLa (by simp [L]) hLd hd0
  let Q (t : ℝ) := w₀+Z (I*(t:ℂ))
  let g (t : ℝ) := (Q t).im
  have hI₀ : I*((0:ℝ):ℂ)=0 := by simp
  have hI : AnalyticAt ℝ (fun t : ℝ => I*(t:ℂ)) 0 :=
    analyticAt_const.mul (Complex.ofRealCLM.analyticAt _)
  have hQ : AnalyticAt ℝ Q 0 := by
    have H : AnalyticAt ℝ Z (I*((0:ℝ):ℂ)) := hI₀.symm ▸ (hZa.restrictScalars (𝕜:=ℝ))
    exact analyticAt_const.add (H.comp (f:=fun t : ℝ => I*(t:ℂ)) hI)
  have hQ₀ : Q 0=w₀ := by simp [Q,hZ₀]
  have hg₀ : g 0=w₀.im := by simp only [g,hQ₀]
  have hGa : AnalyticAt ℝ g 0 := Complex.imCLM.analyticAt _ |>.comp hQ
  have hi : HasDerivAt (fun t : ℝ => I*(t:ℂ)) I 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).ofReal_comp.const_mul I)
  have hQd : HasDerivAt Q (d⁻¹*I) 0 := by
    have J : HasDerivAt Z d⁻¹ (I*((0:ℝ):ℂ)) := hI₀.symm ▸ hZd
    exact (J.comp (h:=fun t : ℝ => I*(t:ℂ)) 0 hi).const_add w₀
  have hgd : HasDerivAt g d⁻¹.re 0 := by
    change HasDerivAt (fun t : ℝ => (Q t).im) _ 0
    simpa only [Function.comp_def,Complex.imCLM_apply,Complex.mul_I_im] using
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hQd
  have hgn : deriv g 0≠0 := by
    rw [hgd.deriv,Complex.inv_re]
    exact (div_pos hd (Complex.normSq_pos.mpr hd0)).ne'
  let j := hGa.hasStrictDerivAt.localInverse g (deriv g 0) 0 hgn
  have hjA : AnalyticAt ℝ j (g 0) := hGa.analyticAt_localInverse hgn
  have hj₀ : j (g 0)=0 := (hGa.hasStrictDerivAt.eventually_left_inverse hgn).self_of_nhds
  have hjR : ∀ᶠ y in 𝓝 (g 0), g (j y)=y := hGa.hasStrictDerivAt.eventually_right_inverse hgn
  have hQjA : AnalyticAt ℝ (Q ∘ j) (g 0) := (hj₀.symm ▸ hQ).comp hjA
  have hQj₀ : (Q ∘ j) (g 0)=w₀ := by simp only [Function.comp_apply,hj₀,hQ₀]
  have hQjC := hQjA.continuousAt
  have hjC := hjA.continuousAt
  have hQF : ∀ᶠ t : ℝ in 𝓝 0, (F (Q t)).re=0 := by
    have hIC : Tendsto (fun t : ℝ => I*(t:ℂ)) (𝓝 0) (𝓝 (0:ℂ)) := by
      simpa only [hI₀] using hI.continuousAt.tendsto
    filter_upwards [hIC.eventually hZr] with t ht
    change L (Z (I*(t:ℂ)))=I*(t:ℂ) at ht
    have HI := congrArg Complex.re ht
    simpa [L,Q,hF₀,Complex.mul_re] using HI
  have hEq : (fun y => (Q (j y)).re)=ᶠ[𝓝 (g 0)] χ := by
    have H₁ : ∀ᶠ y in 𝓝 (g 0), (F (Q (j y))).re=0 :=
      (show Tendsto j (𝓝 (g 0)) (𝓝 0) by simpa only [hj₀] using hjC.tendsto).eventually hQF
    have H₂ := (show Tendsto (Q ∘ j) (𝓝 (g 0)) (𝓝 w₀) by
      simpa only [hQj₀] using hQjC.tendsto).eventually hUni
    filter_upwards [H₁,H₂,hjR] with y H₁ H₂ H₃
    change (Q (j y)).im=y at H₃
    change (F (Q (j y))).re=0 → χ (Q (j y)).im=(Q (j y)).re at H₂
    exact (H₃ ▸ H₂ H₁).symm
  rw [← hg₀]
  exact (Complex.reCLM.analyticAt _ |>.comp hQjA).congr hEq

/-- Real analyticity of the actual chosen global graph at every interior
height, including the a=y=0 limiting slice. -/
theorem closedZeroCoordinate_analyticAt {a b u h R lam ε X y : ℝ}
    (d : PhaseData a b u h R lam ε) (hX : a<X)
    (hpos : ∀ t∈Icc (-b) b, 0<boundaryRePhase a b u h R lam ε X t)
    (hy : y∈Ioo (-b) b) :
    AnalyticAt ℝ (closedZeroCoordinate a b u h R lam ε X) y := by
  let χ := closedZeroCoordinate a b u h R lam ε X
  let x := zeroCoordinate a b u h R lam ε X y
  let w := cartPoint x y
  let F := closedRightStripPhase a b u h R lam ε
  have H := zeroCoordinate_spec d hX hy (hpos y ⟨hy.1.le,hy.2.le⟩)
  have hw : w∈openRightStrip a b := by
    exact ⟨by simpa only [w,cartPoint_re] using H.1.1,by simpa only [w,cartPoint_im] using hy⟩
  have hUni : ∀ᶠ z in 𝓝 w, (F z).re=0 → χ z.im=z.re := by
    filter_upwards [(isOpen_openRightStrip a b).mem_nhds hw] with z hz hZ
    have HZ : cartPoint z.re z.im=z := by apply Complex.ext <;> simp
    rw [show χ z.im=zeroCoordinate a b u h R lam ε X z.im from closedZeroCoordinate_eq_interior hz.2]
    symm
    apply (zeroCoordinate_eq_iff d hX hz.2 (hpos _ ⟨hz.2.1.le,hz.2.2.le⟩) hz.1).mpr
    simpa only [boundaryRePhase,HZ,F] using hZ
  simpa only [w,cartPoint_im] using analytic_real_zeroGraph_via_inverse
    (actualPhase_analyticAt d hw) (actualPhase_hasDerivAt d hw) (phaseDerivative_re_pos d hw)
    H.2 hUni

private theorem w_of_glued_graph_mem {a b u h R lam ε X y : ℝ}
    (d : PhaseData a b u h R lam ε) (hX : a<X)
    (hpos : ∀ t∈Icc (-b) b, 0<boundaryRePhase a b u h R lam ε X t)
    (hy : y∈Ioo (-b) b) :
    let χ := closedZeroCoordinate a b u h R lam ε X
    let w := cartPoint (χ y) y
    w∈openRightStrip a b ∧ (closedRightStripPhase a b u h R lam ε w).re=0 := by
  intro χ w
  have H := zeroCoordinate_spec d hX hy (hpos y ⟨hy.1.le,hy.2.le⟩)
  have he : χ y=zeroCoordinate a b u h R lam ε X y := closedZeroCoordinate_eq_interior hy
  exact ⟨⟨by simpa only [w,he,cartPoint_re] using H.1.1,by simpa only [w,cartPoint_im] using hy⟩,
    by simpa only [w,he,boundaryRePhase] using H.2⟩

/-- The first derivative of the zero graph comes from the same
holomorphic derivative T*M as in the actual phase, with no phase shift. -/
theorem closedZeroCoordinate_deriv {a b u h R lam ε X y : ℝ}
    (d : PhaseData a b u h R lam ε) (hX : a<X)
    (hpos : ∀ t∈Icc (-b) b, 0<boundaryRePhase a b u h R lam ε X t)
    (hy : y∈Ioo (-b) b) :
    let χ := closedZeroCoordinate a b u h R lam ε X
    let w := cartPoint (χ y) y
    let D := phaseDerivative a b u h R ε w
    deriv χ y=D.im/D.re := by
  intro χ w D
  let F := closedRightStripPhase a b u h R lam ε
  let γ (t : ℝ) := cartPoint (χ t) t
  have hw := (w_of_glued_graph_mem d hX hpos hy).1
  have hx : HasDerivAt χ (deriv χ y) y := (closedZeroCoordinate_analyticAt d hX hpos hy).differentiableAt.hasDerivAt
  have hΓ : HasDerivAt γ (((deriv χ y:ℝ):ℂ)+I) y := graph_hasDerivAt hx
  have hF : HasDerivAt F D (γ y) := actualPhase_hasDerivAt d hw
  have H := hF.comp y hΓ
  have Hd : HasDerivAt (fun t => (F (γ t)).re) (D.re*deriv χ y-D.im) y := by
    have J := Complex.reCLM.hasFDerivAt.comp_hasDerivAt y H
    simpa only [Function.comp_def,Complex.reCLM_apply,Complex.mul_re,Complex.add_re,Complex.add_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,add_zero,zero_add,mul_one] using J
  have hEvent : (fun _ : ℝ => (0:ℝ))=ᶠ[𝓝 y] (fun t => (F (γ t)).re) := by
    filter_upwards [isOpen_Ioo.mem_nhds hy] with t ht
    exact (w_of_glued_graph_mem d hX hpos ht).2.symm
  have H0 := (Hd.congr_of_eventuallyEq hEvent).unique (hasDerivAt_const y 0)
  apply (eq_div_iff (phaseDerivative_re_pos d hw).ne').mpr
  rw [mul_comm]
  linarith only [H0]

/-- Exact second derivative, retaining the mixed and vertical contributions
inside the complex square `(χ′+i)^2`. -/
theorem closedZeroCoordinate_deriv_deriv {a b u h R lam ε X y : ℝ}
    (d : PhaseData a b u h R lam ε) (hX : a<X)
    (hpos : ∀ t∈Icc (-b) b, 0<boundaryRePhase a b u h R lam ε X t)
    (hy : y∈Ioo (-b) b) :
    let χ := closedZeroCoordinate a b u h R lam ε X
    let w := cartPoint (χ y) y
    let D := phaseDerivative a b u h R ε
    deriv (deriv χ) y= -(deriv D w*(((deriv χ y:ℝ):ℂ) + I)^2).re/(D w).re := by
  intro χ w D
  let γ (t : ℝ) := cartPoint (χ t) t
  let V (t : ℝ) := ((deriv χ t:ℝ):ℂ)+I
  have hw := (w_of_glued_graph_mem d hX hpos hy).1
  have hX' : HasDerivAt χ (deriv χ y) y :=
    (closedZeroCoordinate_analyticAt d hX hpos hy).differentiableAt.hasDerivAt
  have hX'' : HasDerivAt (deriv χ) (deriv (deriv χ) y) y :=
    ((closedZeroCoordinate_analyticAt d hX hpos hy).deriv).differentiableAt.hasDerivAt
  have hV : HasDerivAt V ((deriv (deriv χ) y:ℝ):ℂ) y := by
    exact hX''.ofReal_comp.add_const I
  have hΓ : HasDerivAt γ (V y) y := graph_hasDerivAt hX'
  have hD : HasDerivAt D (deriv D w) w := (phaseDerivative_analyticAt d hw).differentiableAt.hasDerivAt
  have HC := (hD.comp y hΓ).mul hV
  let A := (deriv D w*(V y)^2).re
  have HH : HasDerivAt (fun t => (D (γ t)*V t).re)
      (A+(D w).re*deriv (deriv χ) y) y := by
    have J := Complex.reCLM.hasFDerivAt.comp_hasDerivAt y HC
    convert J using 1
    · rfl
    change A+(D w).re*deriv (deriv χ) y =
      (deriv D w*V y*V y+D w*((deriv (deriv χ) y:ℝ):ℂ)).re
    unfold A
    rw [show deriv D w*V y*V y=deriv D w*(V y)^2 by ring]
    simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  have HE : (fun _ : ℝ => (0:ℝ))=ᶠ[𝓝 y] (fun t => (D (γ t)*V t).re) := by
    filter_upwards [isOpen_Ioo.mem_nhds hy] with t ht
    have hpos' := phaseDerivative_re_pos d (w_of_glued_graph_mem d hX hpos ht).1
    have H := (eq_div_iff hpos'.ne').mp (closedZeroCoordinate_deriv d hX hpos ht)
    change deriv χ t*(D (γ t)).re=(D (γ t)).im at H
    simp only [V,Complex.mul_re,Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,add_zero,zero_add,mul_one]
    rw [mul_comm (D (γ t)).re]
    linarith only [H]
  have H := (HH.congr_of_eventuallyEq HE).unique (hasDerivAt_const y 0)
  change deriv (deriv χ) y= -A/(D w).re
  apply (eq_div_iff (phaseDerivative_re_pos d hw).ne').mpr
  rw [mul_comm]
  linarith only [H]


/-- Thickening the actual compact central graph by one fixed complex
radius lets us bound both analytic derivatives by Cauchy's estimate.
Only joint continuity of the phase itself is used on the tube. -/
theorem centralGraph_uniform_complex_jet {C E δ X : ℝ} (hδ : 0<δ) (hE : 0≤E) (hX : RightAnchor C E X) :
    ∃ B₁>0, ∃ B₂>0, ∀ j∈centralParameterDomain C E δ,
      let w := cartPoint (centralGraphCoordinate X j) (setHeight j)
      let D := phaseDerivative (j.1 0) (j.1 1) (j.1 2) (j.1 3) (j.1 4) (j.1 6)
      ‖D w‖≤B₁ ∧ ‖deriv D w‖≤B₂ := by
  obtain ⟨s,hs,Hs⟩ := centralGraph_uniform_separation hδ hE hX
  let b₀ := endpointBMin C E
  have hb₀ : 0<b₀ := endpointBMin_pos hE
  let ρ := min (s/2) (δ*b₀/2)
  have hρ : 0<ρ := lt_min (half_pos hs) (by positivity)
  have hρa : ρ≤s/2 := min_le_left ..
  have hρb : ρ≤δ*b₀/2 := min_le_right ..
  let S := centralParameterDomain C E δ
  let z₀ (j : GraphParameter) := cartPoint (centralGraphCoordinate X j) (setHeight j)
  let addToGraph (j : GraphParameter × ℂ) : PhaseParameterVector × ℂ := (j.1.1,z₀ j.1+j.2)
  let U := addToGraph '' (S ×ˢ closedBall (0:ℂ) ρ)
  have hz₀ : ContinuousOn z₀ S := by
    have H := (continuousOn_centralGraphCoordinate hE hX).mono (centralParameterDomain_subset hδ)
    have J : Continuous setHeight := by unfold setHeight; fun_prop
    unfold z₀ cartPoint
    exact (Complex.continuous_ofReal.comp_continuousOn H).add
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn J.continuousOn))
  have hU : IsCompact U := by
    have H : ContinuousOn addToGraph (S ×ˢ closedBall (0:ℂ) ρ) := by
      have h : ContinuousOn (fun j : GraphParameter × ℂ => z₀ j.1) (S ×ˢ closedBall (0:ℂ) ρ) :=
        hz₀.comp continuous_fst.continuousOn (fun _ x => x.1)
      exact (continuous_fst.comp continuous_fst).continuousOn.prodMk (h.add continuous_snd.continuousOn)
    exact ((isCompact_centralParameterDomain C E δ).prod (isCompact_closedBall _ _)).image_of_continuousOn H
  have htube (j : GraphParameter) (hj : j∈S) {v : ℂ} (hv : v∈closedBall (0:ℂ) ρ) :
      z₀ j+v∈openRightStrip (j.1 0) (j.1 1) := by
    obtain ⟨d,_,_,_⟩ := saddleParamDomain_inputs hE hj.1
    have hB : b₀≤j.1 1 := by simpa [b₀,parameterLower] using hj.1.1.1 1
    have hV : ‖v‖≤ρ := by simpa [mem_closedBall,dist_eq_norm] using hv
    have hRe := abs_le.mp ((Complex.abs_re_le_norm v).trans hV)
    have hIm := abs_le.mp ((Complex.abs_im_le_norm v).trans hV)
    have hx := (Hs j hj).1
    have hy : j.2∈Icc (-(1-δ):ℝ) (1-δ) := hj.2
    have hyL := mul_le_mul_of_nonneg_left hy.1 d.b_pos.le
    have hyU := mul_le_mul_of_nonneg_left hy.2 d.b_pos.le
    have hDb := mul_le_mul_of_nonneg_left hB hδ.le
    have hmargin : 0<δ*b₀ := mul_pos hδ hb₀
    exact ⟨by simp only [z₀,Complex.add_re,cartPoint_re]; linarith only [hx,hRe.1,hρa,hs],
      by simp only [z₀,Complex.add_im,cartPoint_im,setHeight]; constructor <;>
        nlinarith only [hyL,hyU,hIm.1,hIm.2,hρb,hDb,hmargin]⟩
  let F (q : PhaseParameterVector × ℂ) :=
    closedRightStripPhase (q.1 0) (q.1 1) (q.1 2) (q.1 3) (q.1 4) (q.1 5) (q.1 6) q.2
  have hF : ContinuousOn F U := by
    intro q hq
    obtain ⟨⟨j,v⟩,⟨hj,hv⟩,rfl⟩ := hq
    have H (i : Fin 7) : Continuous (fun q : PhaseParameterVector × ℂ => q.1 i) :=
      (continuous_apply i).comp continuous_fst
    have d := (saddleParamDomain_inputs hE hj.1).1
    have hW := htube j hj hv
    have hW0 : z₀ j+v≠0 := by
      intro E
      have HH := hW.1
      rw [E,Complex.zero_re] at HH
      linarith only [HH,d.a_nonneg]
    exact (continuousAt_closedRightStripPhase (H 0).continuousAt (H 1).continuousAt
      (H 2).continuousAt (H 3).continuousAt (H 4).continuousAt (H 5).continuousAt
      (H 6).continuousAt continuous_snd.continuousAt d.a_nonneg d.u_pos d.h_pos d.R_pos d.a_eq d.b_sq
      hW0 hW.1.le ⟨hW.2.1.le,hW.2.2.le⟩).continuousWithinAt
  by_cases hn : U.Nonempty
  · obtain ⟨q,hq,hmax⟩ := hU.exists_isMaxOn hn hF.norm
    let B := 1+‖F q‖
    have hB : 0<B := by unfold B; positivity
    refine ⟨B/ρ,div_pos hB hρ,2*B/ρ^2,by positivity,?_⟩
    intro j hj w D
    let f := closedRightStripPhase (j.1 0) (j.1 1) (j.1 2) (j.1 3) (j.1 4) (j.1 5) (j.1 6)
    have d := (saddleParamDomain_inputs hE hj.1).1
    have hw : w=z₀ j := rfl
    have hDisk {v : ℂ} (hv : v∈closedBall w ρ) : ‖v-w‖≤ρ := by
      simpa [mem_closedBall,dist_eq_norm] using hv
    have hW {v : ℂ} (hv : v∈closedBall w ρ) : v∈openRightStrip (j.1 0) (j.1 1) := by
      have H : v-w∈closedBall (0:ℂ) ρ := by
        simpa [mem_closedBall,dist_eq_norm] using hDisk hv
      have K := htube j hj H
      rw [← hw,show w+(v-w)=v by ring] at K
      exact K
    have hBound {v : ℂ} (hv : v∈closedBall w ρ) : ‖f v‖≤B := by
      have H : (j.1,v)∈U := by
        refine ⟨(j,v-w),⟨hj,by simpa [mem_closedBall,dist_eq_norm] using hDisk hv⟩,?_⟩
        exact Prod.ext rfl (by change z₀ j+(v-w)=v; rw [← hw]; ring)
      exact ((isMaxOn_iff.mp hmax) (j.1,v) H).trans (by unfold B; linarith)
    have diff : DifferentiableOn ℂ f (closedBall w ρ) := fun _ hv =>
      (actualPhase_hasDerivAt d (hW hv)).differentiableAt.differentiableWithinAt
    have cauchy (n : ℕ) : ‖iteratedDeriv n f w‖≤n.factorial*B/ρ^n :=
      Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hρ
        (diff.diffContOnCl_ball subset_rfl) (fun _ h => hBound (sphere_subset_closedBall h))
    have hw' := hW (mem_closedBall_self hρ.le)
    have hEvent : deriv f=ᶠ[𝓝 w] D := by
      filter_upwards [(isOpen_openRightStrip _ _).mem_nhds hw'] with v hv
      exact (actualPhase_hasDerivAt d hv).deriv
    have hD₁ : deriv f w = D w := hEvent.self_of_nhds
    have hD₂ : deriv (deriv f) w=deriv D w := hEvent.deriv_eq
    refine ⟨?_,?_⟩
    · simpa only [iteratedDeriv_one,hD₁,Nat.factorial_one,Nat.cast_one,one_mul,pow_one] using cauchy 1
    · have H := cauchy (1+1)
      rw [iteratedDeriv_succ,iteratedDeriv_one,hD₂] at H
      norm_num at H
      exact H
  · refine ⟨1,zero_lt_one,1,zero_lt_one,fun j hj => ?_⟩
    exact (hn ⟨addToGraph (j,0),⟨(j,0),⟨hj,mem_closedBall_self hρ.le⟩,rfl⟩⟩).elim


/-- Uniform real first/second derivatives on the same compact central
parameter-height band. No positivity or smoothness at the branch tips
is invoked here. -/
theorem centralGraph_uniform_real_jet {C E δ X : ℝ} (hδ : 0<δ) (hE : 0≤E) (hX : RightAnchor C E X) :
    ∃ B₁>0, ∃ B₂>0, ∀ j∈centralParameterDomain C E δ,
      let χ := closedZeroCoordinate (j.1 0) (j.1 1) (j.1 2) (j.1 3) (j.1 4) (j.1 5) (j.1 6) X
      |deriv χ (setHeight j)|≤B₁ ∧ |deriv (deriv χ) (setHeight j)|≤B₂ := by
  obtain ⟨A₁,hA₁,A₂,hA₂,HA⟩ := centralGraph_uniform_complex_jet hδ hE hX
  obtain ⟨c,hc,Hc⟩ := centralGraph_uniform_horizontal_deriv hδ hE hX
  let B₁ := A₁/c
  let B₂ := A₂*(B₁+1)^2/c
  refine ⟨B₁,by unfold B₁; positivity,B₂,by unfold B₂ B₁; positivity,?_⟩
  intro j hj χ
  let y := setHeight j
  let D := phaseDerivative (j.1 0) (j.1 1) (j.1 2) (j.1 3) (j.1 4) (j.1 6)
  let w := cartPoint (χ y) y
  have H := saddleParamDomain_inputs hE hj.1
  have hj' := centralParameterDomain_subset hδ hj
  have hy : y∈Ioo (-j.1 1) (j.1 1) := by
    have hb := H.1.b_pos
    exact ⟨by simpa only [mul_neg,mul_one,y,setHeight] using mul_lt_mul_of_pos_left hj'.2.1 hb,
      by simpa only [mul_one,y,setHeight] using mul_lt_mul_of_pos_left hj'.2.2 hb⟩
  have haX : j.1 0<X := by linarith only [H.2.1,hX.1,endpointRMax_pos C]
  have hχ : χ y=centralGraphCoordinate X j := closedZeroCoordinate_eq_normalized hE hj'
  have hw : w=cartPoint (centralGraphCoordinate X j) (setHeight j) := by simp only [w,hχ,y]
  have Hre : c≤(D w).re := by simpa only [hw,D,phaseDerivative] using Hc j hj
  have hd := hc.trans_le Hre
  have Hjet : ‖D w‖≤A₁ ∧ ‖deriv D w‖≤A₂ := by simpa only [hw,D] using HA j hj
  have J₁ := closedZeroCoordinate_deriv H.1 haX (hX.2 _ hj.1) hy
  have J₂ := closedZeroCoordinate_deriv_deriv H.1 haX (hX.2 _ hj.1) hy
  change deriv χ y=(D w).im/(D w).re at J₁
  change deriv (deriv χ) y= -(deriv D w*(((deriv χ y:ℝ):ℂ)+I)^2).re/(D w).re at J₂
  have h₁ : |deriv χ y|≤B₁ := by
    rw [J₁,abs_div,abs_of_pos hd]
    exact div_le_div₀ hA₁.le ((Complex.abs_im_le_norm _).trans Hjet.1) hc Hre
  refine ⟨h₁,?_⟩
  have Hn : ‖((deriv χ y:ℝ):ℂ)+I‖≤B₁+1 := by
    refine (norm_add_le ..).trans ?_
    simp only [Complex.norm_real,Real.norm_eq_abs,Complex.norm_I]
    linarith only [h₁]
  rw [J₂,abs_div,abs_neg,abs_of_pos hd]
  apply div_le_div₀ (by unfold B₁; positivity) ?_ hc Hre
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul,norm_pow]
  exact mul_le_mul Hjet.2 (pow_le_pow_left₀ (norm_nonneg _) Hn 2) (by positivity) hA₂.le


private theorem local_real_jet_from_end_extension {χ x x₁ x₂ : ℝ→ℝ} {b σ η M₁ M₂ t : ℝ}
    (hσ : σ=1 ∨ σ= -1) (ht : b-σ*t∈Ioo 0 η)
    (H : ∀ s∈Icc 0 η, x s=χ (σ*b-σ*s) ∧ HasDerivAt x (x₁ s) s ∧
      HasDerivAt x₁ (x₂ s) s ∧ 0<x₁ s ∧ x₁ s≤M₁ ∧ |x₂ s|≤M₂) :
    |deriv χ t|≤M₁ ∧ |deriv (deriv χ) t|≤M₂ := by
  let depth (y : ℝ) := b-σ*y
  let f (y : ℝ) := x (depth y)
  let f₁ (y : ℝ) := -σ*x₁ (depth y)
  have he (y : ℝ) : σ*b-σ*depth y=y := by
    rcases hσ with Rσ|Rσ <;> simp only [depth,Rσ] <;> ring
  have hc : Continuous depth := by unfold depth; fun_prop
  have hN : ∀ᶠ y in 𝓝 t, depth y∈Icc 0 η :=
    (hc.continuousAt.tendsto.eventually (Icc_mem_nhds ht.1 ht.2))
  have hEq : f=ᶠ[𝓝 t] χ := by
    filter_upwards [hN] with y hy
    exact (H (depth y) hy).1.trans (congrArg χ (he y))
  have hJ (y : ℝ) (hy : depth y∈Icc 0 η) :
      HasDerivAt f (f₁ y) y ∧ HasDerivAt f₁ (x₂ (depth y)) y := by
    have HH := H (depth y) hy
    simpa only [he y] using inward_depth_to_physical_derivatives (b:=b) hσ HH.2.1 HH.2.2.1
  have hDeriv₁ : deriv f=ᶠ[𝓝 t] f₁ := by
    filter_upwards [hN] with y hy
    exact (hJ y hy).1.deriv
  have ht' : depth t∈Icc 0 η := ⟨ht.1.le,ht.2.le⟩
  have hχ₁ : deriv χ t=f₁ t := hEq.deriv_eq.symm.trans (hJ t ht').1.deriv
  have hχ₂ : deriv (deriv χ) t=x₂ (depth t) :=
    (hEq.deriv.symm.trans hDeriv₁).deriv_eq.trans (hJ t ht').2.deriv
  rw [hχ₁,hχ₂]
  have hs : |σ|=1 := by rcases hσ with Rσ|Rσ <;> simp [Rσ]
  have J := H (depth t) ht'
  refine ⟨?_,J.2.2.2.2.2⟩
  simpa only [f₁,abs_mul,abs_neg,hs,one_mul,abs_of_pos J.2.2.2.1] using J.2.2.2.2.1

/-- Uniform real jets on the full *open* physical height interval,
glued from the analytic center and the exact two endpoint collars.
At the ends themselves the C² charts of the preceding module supply
one-sided derivatives of the same graph. -/
theorem exists_uniform_closedZeroCoordinate_interior_jet {C E X : ℝ}
    (hE : 0≤E) (hX : RightAnchor C E X) :
    ∃ B₁>0, ∃ B₂>0, ∀ {p : PhaseParameterVector}, p∈saddleParamDomain C E →
      ∀ y∈Ioo (-p 1) (p 1),
      let χ := closedZeroCoordinate (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) X
      p 0<χ y ∧ |deriv χ y|≤B₁ ∧ |deriv (deriv χ) y|≤B₂ := by
  obtain ⟨η,hη,M₁,hM₁,M₂,hM₂,HE⟩ := exists_uniform_closedZeroCoordinate_end_collars C E hE
  let Rm := endpointRMax C
  have hRm : 0<Rm := endpointRMax_pos C
  let δ := min (1/2) (η/(Rm+1))
  have hδ : 0<δ := lt_min (by norm_num) (by positivity)
  have hδη : δ≤η/(Rm+1) := min_le_right ..
  obtain ⟨B₁,hB₁,B₂,hB₂,HC⟩ := centralGraph_uniform_real_jet hδ hE hX
  refine ⟨max B₁ M₁,hB₁.trans_le (le_max_left ..),max B₂ M₂,hB₂.trans_le (le_max_left ..),?_⟩
  intro p hp y hy χ
  have H := saddleParamDomain_inputs hE hp
  have hb := H.1.b_pos
  have hx : p 0<X := by linarith only [H.2.1,hX.1,hRm]
  have w := (w_of_glued_graph_mem H.1 hx (hX.2 _ hp) hy).1
  have hχ : p 0<χ y := by simpa only [cartPoint_re,χ] using w.1
  refine ⟨hχ,?_⟩
  let j : GraphParameter := (p,y/(p 1))
  have hjh : setHeight j=y := by
    unfold setHeight j
    field_simp [hb.ne']
  by_cases hj : j∈centralParameterDomain C E δ
  · have K := HC j hj
    rw [hjh] at K
    exact ⟨K.1.trans (le_max_left ..),K.2.trans (le_max_left ..)⟩
  have N : ¬ j.2∈Icc (-(1-δ):ℝ) (1-δ) := fun h => hj ⟨hp,h⟩
  have hδRm : δ*(p 1)<η := by
    have K := (le_div_iff₀ (by positivity : 0<Rm+1)).mp hδη
    have K' := mul_le_mul_of_nonneg_left H.2.2.1 hδ.le
    linarith only [K,K',hδ]
  have hFork : y/(p 1)< -(1-δ) ∨ (1-δ)<y/(p 1) := by
    by_contra! h
    exact N ⟨h.1,h.2⟩
  have Hside {σ : ℝ} (hσ : σ=1 ∨ σ= -1) (ht : p 1-σ*y∈Ioo 0 η) :
      |deriv χ y|≤max B₁ M₁ ∧ |deriv (deriv χ) y|≤max B₂ M₂ := by
    obtain ⟨x,x₁,x₂,HG,_⟩ := HE hp hX hσ
    have K := local_real_jet_from_end_extension hσ ht HG
    exact ⟨K.1.trans (le_max_right ..),K.2.trans (le_max_right ..)⟩
  rcases hFork with h | h
  · have K := (div_lt_iff₀ hb).mp h
    exact Hside (σ:= -1) (Or.inr rfl)
      ⟨by linarith only [hy.1],by nlinarith only [K,hδRm]⟩
  · have K := (lt_div_iff₀ hb).mp h
    exact Hside (σ:=1) (Or.inl rfl)
      ⟨by linarith only [hy.2],by nlinarith only [K,hδRm]⟩


/-- Continuity of the completed graph on both physical endpoint heights
and throughout the interior. -/
theorem closedZeroCoordinate_continuousOn {C E X : ℝ} (hE : 0≤E) (hX : RightAnchor C E X)
    {p : PhaseParameterVector} (hp : p∈saddleParamDomain C E) :
    ContinuousOn (closedZeroCoordinate (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) X)
      (Icc (-p 1) (p 1)) := by
  let χ := closedZeroCoordinate (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) X
  let S := Icc (-p 1) (p 1)
  have H := saddleParamDomain_inputs hE hp
  have haX : p 0<X := by linarith only [H.2.1,hX.1,endpointRMax_pos C]
  have hb := H.1.b_pos
  obtain ⟨η,hη,M₁,_,M₂,_,HE⟩ := exists_uniform_closedZeroCoordinate_end_collars C E hE
  have htip {σ : ℝ} (hσ : σ=1 ∨ σ= -1) : ContinuousWithinAt χ S (σ*p 1) := by
    obtain ⟨x,x₁,x₂,HG,_⟩ := HE hp hX hσ
    let d (y : ℝ) := p 1-σ*y
    have hd : Continuous d := by unfold d; fun_prop
    have hd₀ : d (σ*p 1)=0 := by rcases hσ with Rσ|Rσ <;> simp [d,Rσ]
    have hcont : ContinuousAt (x ∘ d) (σ*p 1) := by
      have H₀ := (HG 0 ⟨le_rfl,hη.le⟩).2.1.continuousAt
      rw [← hd₀] at H₀
      exact H₀.comp hd.continuousAt
    have he (y : ℝ) : σ*p 1-σ*d y=y := by
      rcases hσ with Rσ|Rσ <;> simp only [d,Rσ] <;> ring
    have hdEv : ∀ᶠ y in 𝓝 (σ*p 1), d y<η := hd.continuousAt.tendsto.eventually
      (Iio_mem_nhds (by rw [hd₀]; exact hη))
    have hEq : χ=ᶠ[𝓝[S] (σ*p 1)] (x ∘ d) := by
      filter_upwards [self_mem_nhdsWithin,hdEv.filter_mono nhdsWithin_le_nhds] with y hy hηy
      have hy' : 0≤d y := by
        rcases hσ with Rσ|Rσ
        · simpa only [d,Rσ,one_mul,sub_nonneg] using hy.2
        · simp only [d,Rσ,neg_mul,one_mul,sub_neg_eq_add]
          linarith only [hy.1]
      have HH := (HG (d y) ⟨hy',hηy.le⟩).1
      exact (HH.trans (congrArg χ (he y))).symm
    have hM : σ*p 1∈S := by
      rcases hσ with Rσ|Rσ <;> simp only [S,Rσ,one_mul,neg_mul,mem_Icc] <;> constructor <;> linarith
    exact hcont.continuousWithinAt.congr_of_eventuallyEq_of_mem hEq hM
  intro y hy
  rcases hy.1.eq_or_lt with L|L
  · rw [← L]
    simpa only [neg_mul,one_mul] using htip (σ:= -1) (Or.inr rfl)
  · rcases hy.2.eq_or_lt with U|U
    · rw [U]
      simpa only [one_mul] using htip (σ:=1) (Or.inl rfl)
    · exact (closedZeroCoordinate_analyticAt H.1 haX (hX.2 _ hp) ⟨L,U⟩).continuousAt.continuousWithinAt

/-- Uniform physical Lipschitz bound of the full two-ended graph.
Consequently the arc length is bounded by the height of the strip
times the physical Lipschitz constant. -/
theorem exists_uniform_physicalGraph_lipschitz {C E X : ℝ} (hE : 0≤E) (hX : RightAnchor C E X) :
    ∃ B>0, ∀ {p : PhaseParameterVector}, p∈saddleParamDomain C E →
    ∀ x∈Icc (-p 1) (p 1), ∀ y∈Icc (-p 1) (p 1),
    let χ := closedZeroCoordinate (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) X
    ‖cartPoint (χ y) y-cartPoint (χ x) x‖≤B*|y-x| := by
  obtain ⟨M,hM,N,hN,HJ⟩ := exists_uniform_closedZeroCoordinate_interior_jet hE hX
  refine ⟨M+1,by positivity,?_⟩
  intro p hp x hx y hy χ
  let S := Icc (-p 1) (p 1)
  have d := (saddleParamDomain_inputs hE hp).1
  have haX : p 0<X := by linarith only [(saddleParamDomain_inputs hE hp).2.1,hX.1,endpointRMax_pos C]
  have hC : ContinuousOn χ S := closedZeroCoordinate_continuousOn hE hX hp
  have hD : DifferentiableOn ℝ χ (interior S) := by
    intro t ht
    rw [show interior S=Ioo (-p 1) (p 1) from interior_Icc] at ht
    exact (closedZeroCoordinate_analyticAt d haX (hX.2 _ hp) ht).differentiableAt.differentiableWithinAt
  have hbound (t : ℝ) (ht : t∈interior S) : |deriv χ t|≤M := by
    rw [show interior S=Ioo (-p 1) (p 1) from interior_Icc] at ht
    exact (HJ hp t ht).2.1
  have H (s t : ℝ) (hs : s∈S) (ht : t∈S) (hst : s≤t) : |χ t-χ s|≤M*(t-s) := by
    have H₁ := (convex_Icc ..).image_sub_le_mul_sub_of_deriv_le hC hD
      (fun z hz => (abs_le.mp (hbound z hz)).2) s hs t ht hst
    have H₂ := (convex_Icc ..).mul_sub_le_image_sub_of_le_deriv hC hD
      (fun z hz => (abs_le.mp (hbound z hz)).1) s hs t ht hst
    exact abs_le.mpr ⟨by linarith only [H₂],H₁⟩
  have HL : |χ y-χ x|≤M*|y-x| := by
    rcases le_or_gt x y with h|h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      exact H x y hx hy h
    · rw [abs_sub_comm y x,abs_sub_comm (χ y) (χ x),abs_of_pos (sub_pos.mpr h)]
      exact H y x hy hx h.le
  have E : cartPoint (χ y) y-cartPoint (χ x) x = ((χ y-χ x:ℝ):ℂ)+I*((y-x:ℝ):ℂ) := by
    unfold cartPoint
    push_cast
    ring
  rw [E]
  apply (norm_add_le ..).trans
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,one_mul]
  linarith only [HL]


/-- Explicit uniform bound on all polygonal lengths of the physical
phase graph (hence also on its arc length by taking the supremum). -/
theorem exists_uniform_physicalGraph_polygonal_length {C E X : ℝ} (hE : 0≤E) (hX : RightAnchor C E X) :
    ∃ B>0, ∀ {p : PhaseParameterVector}, p∈saddleParamDomain C E →
    ∀ (n : ℕ) (u : ℕ→ℝ), Monotone u → (∀ i≤n, u i∈Icc (-p 1) (p 1)) →
      let χ := closedZeroCoordinate (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) X
      ∑ i∈Finset.range n, ‖cartPoint (χ (u (i+1))) (u (i+1))-cartPoint (χ (u i)) (u i)‖ ≤ 2*p 1*B := by
  obtain ⟨B,hB,HL⟩ := exists_uniform_physicalGraph_lipschitz hE hX
  refine ⟨B,hB,?_⟩
  intro p hp n u hu hU χ
  calc
    _ ≤ ∑ i∈Finset.range n, B*(u (i+1)-u i) := by
      apply Finset.sum_le_sum
      intro i hi
      have hh := Finset.mem_range.mp hi
      have H := HL hp (u i) (hU i hh.le) (u (i+1)) (hU (i+1) hh)
      rw [abs_of_nonneg (sub_nonneg.mpr (hu (Nat.le_succ i)))] at H
      exact H
    _ = B*(u n-u 0) := by rw [← Finset.mul_sum,Finset.sum_range_sub]
    _ ≤ 2*p 1*B := by
      rw [mul_comm (2*p 1) B]
      exact mul_le_mul_of_nonneg_left (by linarith only [(hU n le_rfl).2,(hU 0 (Nat.zero_le n)).1]) hB.le


private theorem twoJets_contDiffOn {x x₁ x₂ : ℝ→ℝ} {η : ℝ} (hη : 0<η)
    (Hd : ∀ s∈Icc 0 η, HasDerivAt x (x₁ s) s ∧ HasDerivAt x₁ (x₂ s) s)
    (Hc : ContinuousOn x₂ (Icc 0 η)) : ContDiffOn ℝ 2 x (Icc 0 η) := by
  let U := Icc (0:ℝ) η
  have Huni : UniqueDiffOn ℝ U := uniqueDiffOn_Icc hη
  have H₁ : ∀ s∈U, derivWithin x U s=x₁ s := fun s hs =>
    (Hd s hs).1.hasDerivWithinAt.derivWithin (Huni s hs)
  have H₂ : ∀ s∈U, derivWithin x₁ U s=x₂ s := fun s hs =>
    (Hd s hs).2.hasDerivWithinAt.derivWithin (Huni s hs)
  have C₁ : ContDiffOn ℝ 1 x₁ U := (contDiffOn_one_iff_derivWithin Huni).mpr
    ⟨fun s hs => (Hd s hs).2.differentiableAt.differentiableWithinAt,Hc.congr H₂⟩
  change ContDiffOn ℝ (1+1) x U
  apply (contDiffOn_succ_iff_derivWithin Huni).mpr
  exact ⟨fun s hs => (Hd s hs).1.differentiableAt.differentiableWithinAt,
    fun h => (by simpa using h : False).elim,C₁.congr H₁⟩

/-- The selected graph is genuinely C² on the closed physical height
interval in the within-set sense, not merely bounded on the interior. -/
theorem closedZeroCoordinate_contDiffOn {C E X : ℝ} (hE : 0≤E) (hX : RightAnchor C E X)
    {p : PhaseParameterVector} (hp : p∈saddleParamDomain C E) :
    ContDiffOn ℝ 2 (closedZeroCoordinate (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) X)
      (Icc (-p 1) (p 1)) := by
  let χ := closedZeroCoordinate (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) X
  let S := Icc (-p 1) (p 1)
  have H := saddleParamDomain_inputs hE hp
  have haX : p 0<X := by linarith only [H.2.1,hX.1,endpointRMax_pos C]
  have hb := H.1.b_pos
  obtain ⟨η,hη,M₁,_,M₂,_,HE⟩ := exists_uniform_closedZeroCoordinate_end_collars C E hE
  have htip {σ : ℝ} (hσ : σ=1 ∨ σ= -1) : ContDiffWithinAt ℝ 2 χ S (σ*p 1) := by
    obtain ⟨x,x₁,x₂,HG,hG₂⟩ := HE hp hX hσ
    let d (y : ℝ) := p 1-σ*y
    let T := d ⁻¹' Iio η
    have hd : ContDiff ℝ 2 d := by unfold d; fun_prop
    have hd₀ : d (σ*p 1)=0 := by rcases hσ with Rσ|Rσ <;> simp [d,Rσ]
    have he (y : ℝ) : σ*p 1-σ*d y=y := by
      rcases hσ with Rσ|Rσ <;> simp only [d,Rσ] <;> ring
    have hC := twoJets_contDiffOn hη (fun t ht => ⟨(HG t ht).2.1,(HG t ht).2.2.1⟩) hG₂
    have hdM : MapsTo d (S∩T) (Icc 0 η) := by
      intro y hy
      have hy' : 0≤d y := by
        rcases hσ with Rσ|Rσ
        · simpa only [d,Rσ,one_mul,sub_nonneg] using hy.1.2
        · simp only [d,Rσ,neg_mul,one_mul,sub_neg_eq_add]
          linarith only [hy.1.1]
      exact ⟨hy', (show d y<η from hy.2).le⟩
    have here : σ*p 1∈S∩T := by
      refine ⟨?_,?_⟩
      · rcases hσ with Rσ|Rσ <;> simp only [S,Rσ,one_mul,neg_mul,mem_Icc] <;> constructor <;> linarith
      · change d (σ*p 1)<η
        rwa [hd₀]
    have hdC : T∈𝓝 (σ*p 1) := hd.continuous.continuousAt.tendsto (Iio_mem_nhds (by rw [hd₀]; exact hη))
    have J := (hC (d (σ*p 1)) (hdM here)).comp (σ*p 1) hd.contDiffAt.contDiffWithinAt hdM
    apply (contDiffWithinAt_inter hdC).mp
    apply J.congr_of_mem ?_ here
    intro y hy
    exact ((HG (d y) (hdM hy)).1.trans (congrArg χ (he y))).symm
  intro y hy
  rcases hy.1.eq_or_lt with L|L
  · rw [← L]
    simpa only [neg_mul,one_mul] using htip (σ:= -1) (Or.inr rfl)
  · rcases hy.2.eq_or_lt with U|U
    · rw [U]
      simpa only [one_mul] using htip (σ:=1) (Or.inl rfl)
    · exact (closedZeroCoordinate_analyticAt H.1 haX (hX.2 _ hp) ⟨L,U⟩).contDiffAt.contDiffWithinAt


end
end Nuttall.DeficitI.RightStripGlobalGraphRegular

#print axioms Nuttall.DeficitI.RightStripGlobalGraphRegular.actualPhase_analyticAt

#print axioms Nuttall.DeficitI.RightStripGlobalGraphRegular.closedZeroCoordinate_analyticAt
#print axioms Nuttall.DeficitI.RightStripGlobalGraphRegular.closedZeroCoordinate_deriv
#print axioms Nuttall.DeficitI.RightStripGlobalGraphRegular.closedZeroCoordinate_deriv_deriv

#print axioms Nuttall.DeficitI.RightStripGlobalGraphRegular.centralGraph_uniform_complex_jet

#print axioms Nuttall.DeficitI.RightStripGlobalGraphRegular.centralGraph_uniform_real_jet

#print axioms Nuttall.DeficitI.RightStripGlobalGraphRegular.exists_uniform_closedZeroCoordinate_interior_jet

#print axioms Nuttall.DeficitI.RightStripGlobalGraphRegular.closedZeroCoordinate_continuousOn
#print axioms Nuttall.DeficitI.RightStripGlobalGraphRegular.exists_uniform_physicalGraph_lipschitz

#print axioms Nuttall.DeficitI.RightStripGlobalGraphRegular.exists_uniform_physicalGraph_polygonal_length

#print axioms Nuttall.DeficitI.RightStripGlobalGraphRegular.closedZeroCoordinate_contDiffOn
