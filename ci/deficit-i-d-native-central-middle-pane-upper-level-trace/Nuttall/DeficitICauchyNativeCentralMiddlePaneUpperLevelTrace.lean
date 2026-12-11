import Nuttall.DeficitICauchyNativeCentralMiddlePaneJump
import Nuttall.DeficitIMellinActualOuterLipHContinuity
import Nuttall.DeficitINativeMiddleLipOriginalSourceClearance
import Nuttall.DeficitIPhysicalUpperVerticalGSum

/-! Ordinary signed normal limits and the quantitative physical jump
for the **same** four-pane evaluator on an actual central native cell,
at the upper level shared with the sequential exterior rays. This
does not glue the local pane to a global row or assert a representation. -/

noncomputable section

open Complex Set Filter MeasureTheory
open Nuttall.DeficitI.HomogeneousRow Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedRoot Nuttall.DeficitI.RightStripBoundary
open Nuttall.DeficitI.PhysicalCutClearance Nuttall.DeficitI.SzegoLocalTubeBound
open Nuttall.DeficitI.SzegoPhysicalTube Nuttall.DeficitI.OuterLog
open Nuttall.DeficitI.LensHorizontalOverlap Nuttall.DeficitI.LensPhysicalOrientation
open Nuttall.DeficitI.LowerEndpointGraph Nuttall.DeficitI.OuterPhysicalPrefactor
open scoped Topology ENNReal Matrix

namespace Nuttall.DeficitI

set_option autoImplicit false

set_option maxHeartbeats 1800000 in
theorem d8NativeCentralMiddlePaneH_normal_and_jump_upper_level
    (E : Bool → CauchyLensEndpointAssemblyData)
    (M : Bool → D8StoppedLipParent → CauchyAnalyticSource)
    (R : D8StoppedArcRefinement M) (circle : Bool → ℝ) (right : Bool)
    {q p : ℕ} (hq : 0 < q) (c : Fin p → ℂ) (t : ℝ)
    (hX : 0 < Real.pi*Real.exp (4*t))
    {a b u h R₀ lam ρ α β frameL frameR lo hi V s χ' : ℝ}
    {dTube δ Kmax Xr η Bcap Gcap L Mtube : ℝ} {χ : ℝ → ℝ}
    (hρ : 0 < ρ) (i : Fin (R right (.inr none)).cells.count)
    (hDegree : (q:ℝ)*lam=(p:ℝ))
    (hχ : ContinuousOn χ (Icc (-b) b)) (hEnds : χ (-b)=a ∧ χ b=a)
    (hRight : ∀ y∈Ioo (-b) b, a<χ y)
    (hLo : -b ≤ lo) (hHi : hi ≤ b)
    (HT : PhysicalCutTubeClearance a δ Kmax dTube ρ Mtube 128 (curvedCut b χ))
    {Tube Wdomain Guard : Set ℂ}
    (HS : SzegoLocalTubeData a b Xr L η Bcap Gcap χ (deriv χ) (weightLog dTube)
      Tube Wdomain Guard) :
    let W := R right (.inr none)
    let j : D8StoppedArcIndex E M R := ⟨.inr (right,.inr none),i⟩
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E M R) j
    let w := A.point s
    let v := A.tangent s
    let Z (τ z : ℝ) := openedLipPhysicalNormal w v
      ((d8StoppedContourOrientation circle (fun _ => d8StoppedLipParent_direction) j.1)*τ) z
    let ε := (mellinW q (Real.pi*Real.exp (4*t)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let ell := upperVerticalGConstant a u h R₀ lam ε
    CauchyPhysicalGraphHeightBudget W.parentPoint (fun y => χ y+sideSign right*ρ)
      W.parentLength lo hi V →
    PhaseData a b u h R₀ lam ε →
    s ∈ Ioo 0 W.length →
    HasDerivAt χ χ' w.im → w.im ∈ Ioo α β →
    frameL < χ w.im-ρ → χ w.im+ρ < frameR →
    (ρ < ‖w-cartPoint a b‖ ∧ ρ < ‖w-cartPoint a (-b)‖) →
    dTube=d → 128≤d*a → 128≤d*w.re →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
      (scaledMellinWeight q t d)) →
    let H := d8ActualCentralMiddlePaneH q p a b u h R₀ lam d ε χ c ell ρ α β frameL frameR
    let raw := d8ActualMellinLipRawRow q p a b u h R₀ lam d ε χ c ell
    let rPlus : Option Bool := if right then some false else none
    let rMinus : Option Bool := if right then none else some true
    let Hplus := raw rPlus w
    let Hminus := raw rMinus w
    let φ := phaseWithRoot a u h R₀ lam ε w (curvedRoot a b χ w)
    let Δ := physicalOuterLensDelta a b d (q:ℝ) χ (deriv χ) w φ
    (∀ τ : ℝ, τ=1 ∨ τ= -1 →
      (∀ᶠ z in 𝓝[>] (0:ℝ), ρ < ‖Z τ z-cartPoint a b‖ ∧
        ρ < ‖Z τ z-cartPoint a (-b)‖) ∧
      Tendsto (fun z => H (Z τ z)) (𝓝[>] (0:ℝ)) (𝓝 (if τ=1 then Hplus else Hminus))) ∧
    Hplus = d8RowMul Hminus (1+Δ) := by
  intro W j A w v Z ε d ell B DP hs hχ' hBand hFrameL hFrameR hExterior
    hScale hBase hw hInt H raw rPlus rMinus Hplus Hminus φ Δ
  have Cell : CauchyNativeParentArcCell A W.parentPoint W.parentTangent W.parentLength
      (W.start i) W.curvature W.length := W.chart i
  have hs' : s ∈ Icc 0 W.length := Ioo_subset_Icc_self hs
  have hwParent : w = W.parentPoint (W.start i+s) := Cell.point (Cell.support.symm ▸ hs')
  have hLim := Cell.boundedParameterInterval
  have hParent : W.start i+s ∈ Ioo 0 W.parentLength :=
    ⟨add_pos_of_nonneg_of_pos hLim.1 hs.1, by linarith only [hLim.2,hs.2]⟩
  have B' : CauchyPhysicalGraphHeightBudget W.parentPoint
      (if !right then (fun y => χ y-ρ) else (fun y => χ y+ρ)) W.parentLength lo hi V := by
    cases right <;> simpa [sideSign,sub_eq_add_neg] using B
  have hOrder (y : ℝ) : (χ y-ρ)<χ y ∧ χ y<(χ y+ρ) := by
    constructor <;> linarith only [hρ]
  obtain ⟨_,hCut,hOff⟩ := B'.middleLip_off_original_source (!right) hParent hLo hHi
    (hOrder (W.parentPoint (W.start i+s)).im) hEnds
  rw [←hwParent] at hCut hOff
  have hC (r : Option Bool) : ContinuousAt (raw r) w := by
    have hC' := actual_mellin_outer_lip_fixed_label_H_continuousAt hq c t hX
      (R:=R₀) ell (w₀:=w) r DP.u_pos DP.h_pos DP.b_pos hρ.le DP.a_eq DP.b_sq hDegree
      hχ hEnds hRight hCut hOff HT HS hScale hBase hw hInt
    have hTo : Continuous (WithLp.toLp 2 : (Fin 2 → ℂ) → D8Row) :=
      PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℂ)
    exact hTo.continuousAt.comp hC'
  refine ⟨?_,d8ActualMellinLipRawRow_jump_physicalDelta q p a b u h R₀ lam d ε χ c ell w right⟩
  intro τ hτ
  let r := if τ=1 then rPlus else rMinus
  have hLabel : (if (if τ=1 then right else !right) then some (!right) else none) = r := by
    dsimp only [r,rPlus,rMinus]
    cases right <;> by_cases ht : τ=1 <;> simp [ht]
  have hAE := d8NativeCentralMiddlePaneH_agrees_on_actual_probes E M R circle right
    (q:=q) (a:=a) (b:=b) (u:=u) (h:=h) (R₀:=R₀) (lam:=lam) (d:=d) (ε:=ε) c ell
    hρ i B hs hχ' hBand hFrameL hFrameR τ hτ
  have hEq : (fun z => H (Z τ z)) =ᶠ[𝓝[>] (0:ℝ)] (fun z => raw r (Z τ z)) := by
    filter_upwards [hAE] with z hz
    exact hz.2.trans (congrArg (fun k => raw k (Z τ z)) hLabel)
  have hZ : Tendsto (Z τ) (𝓝[>] (0:ℝ)) (𝓝 w) :=
    openedLipPhysicalNormal_tendsto w v _
  have hDist (p₀ : ℂ) : Tendsto (fun z => ‖Z τ z-p₀‖) (𝓝[>] (0:ℝ)) (𝓝 ‖w-p₀‖) :=
    ((continuous_id.sub continuous_const).norm.tendsto w).comp hZ
  refine ⟨?_,?_⟩
  · filter_upwards [(hDist (cartPoint a b)).eventually (Ioi_mem_nhds hExterior.1),
      (hDist (cartPoint a (-b))).eventually (Ioi_mem_nhds hExterior.2)] with z hz₁ hz₂
    exact ⟨hz₁,hz₂⟩
  · have ht := ((hC r).tendsto.comp hZ).congr' hEq.symm
    by_cases hτ1 : τ=1 <;> simpa [r,Hplus,Hminus,hτ1] using ht

end Nuttall.DeficitI
