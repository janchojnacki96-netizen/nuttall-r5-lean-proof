import Nuttall.DeficitIIFirstModeAnalyticNonrealActualAugmented
import Nuttall.DeficitIIFirstModeD9CircleBankLpAugmented
import Nuttall.DeficitIIFirstModeRefinedAugmentedCarrierMeasurable

namespace Nuttall.DeficitII
open Nuttall.DeficitI
open Complex Set Filter Metric TruncatedDeformation CurvedRoot MeasureTheory HomogeneousRow
open LensCommonCollar PhysicalCutClearance SzegoLocalTubeBound SzegoPhysicalTube OuterLog
open Airy Airy.Saddle LowerEndpointGraph LensPhysicalOrientation LensHorizontalOverlap
open scoped Topology Matrix ComplexConjugate
noncomputable section

set_option maxHeartbeats 5500000 in
/-- Analyticity and Borel measurability on the common physical atlas
are supplied to the exact circle-bank L² theorem. The remaining
receipts are directed probe avoidance and literal sided limits. -/
theorem firstMode_native_circle_H_banks_memLp_of_signed_atlas
    (stop : D10ActualStoppedContour) (F₁ F₂ : Bool → ℂ → ℂ)
    {q p : ℕ} (hq : 0 < q) (c : Fin p→ℂ)
    {a b u h R lam d ε ρ M Xr L η B Gcap dloU dhiU dloL dhiL μ : ℝ} {χ χ₂ : ℝ→ℝ} {Lc : Bool → ℂ→ℂ} {W : Set ℂ}
    (hTip : ∀ t : Bool, (stop.E t).chart.tip=cartPoint a (if t then b else -b))
    (D : ∀ tip, PhysicalEndpointInverseCertificate (stop.E tip).chart.tip
      (Lc tip) stop.Q.R stop.Q.S (if tip then dloU else dloL)
      (if tip then dhiU else dhiL) stop.Q.K)
    (C : ∀ tip, Chart stop.Q (stop.E tip).chart.tip (stop.F tip) (F₁ tip) (F₂ tip)
      (D tip).Z (D tip).Z₁ (sideSign tip))
    (hZ : ∀ tip, (stop.E tip).chart.Z = (D tip).Z)
    (hF : ∀ tip, stop.F tip = fun z => Lc tip (z-(stop.E tip).chart.tip))
    (hRadius : ∀ t : Bool, (stop.E t).ρ=ρ)
    (hρ : 0 < ρ) (hb : 0 < b) (hu : 0 < u) (hM : 1 < M)
    (hdhiU : 0 < dhiU) (hdhiL : 0 < dhiL) (hCU : 2*dhiU ≤ stop.Q.C₁) (hCL : 2*dhiL ≤ stop.Q.C₁)
    (hρR : 2*ρ ≤ stop.Q.R) (hρS : stop.Q.U*(2*ρ) ≤ stop.Q.S) (hSmall : stop.Q.K*(2*ρ) ≤ stop.Q.V⁻¹/8)
    (hμ : 0 < μ) (hAxis : μ*‖(D true).Z₁ 0‖≤(-(D true).Z₁ 0).re) (hOutSmall : stop.Q.K*(2*ρ)<μ/stop.Q.V)
    (hCut : stop.Q.C₁*ρ < stop.Q.S)
    (hInv : ∀ᶠ z in 𝓝 (0:ℂ), (D false).Z (conj z)=conj ((D true).Z z))
    (hRight : ∀ y∈Ioo (-b) b, a<χ y) (hEven : ∀ y∈Icc (-b) b, χ (-y)=χ y)
    (Lip : Bool → Set ℂ)
    (hLip : ∀ bank, Lip bank =
      (d8StoppedCollarCarrier stop.E false bank ∪ d8StoppedCollarCarrier stop.E true bank) ∪
        ⋃ i, (stop.N bank i).closedSource)
    (hρmax : ρ ∈ Ioc 0 stop.Q.ρmax) (hρb : ρ < b) (hC₁ : 2*stop.Q.c₁ ≤ stop.Q.C₁)
    (hPad : stop.Q.V*(stop.Q.c₁*ρ) ≤ d8AxisFixedWidth stop.Q)
    (hWidth : stop.Q.c₁*ρ ≤ (stop.Q.t₁-stop.Q.t₀)/2)
    (hMOuter : max 1 (max (stop.Q.V*(2*stop.Q.C₁)) (stop.Q.c₁/stop.Q.m)) < M)
    (hAxisK : ∀ (tip : Bool) t, t ∈ Icc 0 stop.Q.S → (stop.E tip).chart.Z (-(t:ℂ)) ∈ curvedCut b χ)
    (hTiny : stop.Q.V*(2*(stop.Q.C₁*ρ)) < stop.Q.my*stop.Q.t₀)
    (hOffset : stop.Q.V*(stop.Q.c₁*ρ)+stop.Q.V*((stop.Q.V*(stop.Q.c₁*ρ))/stop.Q.my) ≤ stop.Q.η)
    (hCentral :
      ((stop.E false).chart.Z (-(stop.Q.t₀:ℂ))).im+4*d8AxisFixedWidth stop.Q <
        -((d8ConjugateChartFn (stop.E true).chart.Z) (-(stop.Q.t₀:ℂ))).im-4*d8AxisFixedWidth stop.Q)
    (hd : 0 < d)
    (HS : SzegoLocalTubeData a b Xr L η B Gcap χ (deriv χ) (firstModeLog d)
      (physicalCutTube (curvedCut b χ) (M*ρ)) (firstModeLogDomain d) W)
    (hInt : Integrable (firstModeSourceDensity q p a b d ε χ c))
    (hOut : ∀ t : Bool, (stop.E t).o=if t then I else -I)
    (hAxisSet : ∀ tip : Bool, curvedCut b χ ∩ ball (stop.E tip).chart.tip (stop.E tip).ρ =
      d8InternalAiryUnitAxis (D tip) (-1) stop.Q.C₁ (stop.E tip).ρ ∩ ball (stop.E tip).chart.tip (stop.E tip).ρ)
    {Z₁ : ℂ → ℂ}
    (DC : Chart stop.Q (cartPoint a b) (stop.F true) (F₁ true) (F₂ true) (stop.E true).chart.Z Z₁ 1)
    (hFrames : Disjoint (stop.E true).closedEnvelope (stop.E false).closedEnvelope)
    (hDX : ∀ y∈Ioo (-b) b, HasDerivAt χ (deriv χ y) y)
    (hDC : ContinuousOn (deriv χ) (Ioo (-b) b))
    (hD₂ : ∀ y∈Ioo (-b) b, HasDerivAt (deriv χ) (χ₂ y) y)
    (ell : ℂ) (tip : Bool) (cell : Fin 24)
    (child : Fin (d8StoppedArcParents stop.E stop.N stop.R (Sum.inl (tip,.inl cell))).count)
    (hOne : ∃ z : ℂ, curvedCut b χ ∩ {w : ℂ | ‖w-(stop.E tip).chart.tip‖=(stop.E tip).ρ}={z})
    (circle : Bool → ℝ)
    (kind : Bool → D8StoppedLipParent → D8StoppedContinuationDirection)
    (κ : ℕ → ℝ) (hκ : Tendsto κ atTop (𝓝[>] (0:ℝ)))
    (bank : Bool → ℝ → D8Row) :
    let i : FirstModeArc stop := ⟨Sum.inl (tip,.inl cell),child⟩
    let A := firstModeNativeSource stop i
    let V := (volume : Measure ℝ).restrict A.support
    let H := firstModeStoppedH stop q p a b u h R lam d ε ρ χ c ell
    let P := fun (side : Bool) v s =>
      d10StoppedProbe circle kind (if side then 1 else -1) v i s
    let F := ⋃ k, d8AugmentedHeightParentCarrier stop.E stop.N stop.R D stop.Q.C₁ b χ k
    let yL := d8ActualStoppedLensSeam stop.E stop.Q false
    let yU := d8ActualStoppedLensSeam stop.E stop.Q true
    let g := d8ActualStoppedLensMiddleAbscissa stop.E stop.Q ρ χ
    yL < yU →
    (∀ y ∈ Icc yL yU, y ∈ Icc (-b) b ∧
      ∀ bank : Bool, |g bank y-χ y| ≤ (max (stop.Q.c₁/stop.Q.m) 1)*ρ) →
    (∀ y ∈ Icc yL yU, ∀ bank : Bool, cartPoint (g bank y) y ∈ Lip bank) →
    (∀ (w : ℂ) (tip bank : Bool), (if tip then yU < w.im else w.im < yL) →
      (stop.E tip).ρ ≤ ‖w-(stop.E tip).chart.tip‖ →
      d8ActualStoppedEndpointChartRegion stop.E stop.Q stop.F tip w →
      (stop.F tip w).arg = endpointSignedLipAngle tip bank (lensTurnAngleAtSq ρ stop.Q.c₁ stop.Q.C₁) (‖stop.F tip w‖^2) →
      w ∈ Lip bank) →
    (∀ y∈Icc yL yU, ContinuousAt (g false) y ∧ ContinuousAt (g true) y ∧ ContinuousAt χ y) →
    (∀ side, ∀ᵐ s ∂V, ∀ᶠ v in 𝓝[>] (0:ℝ), P side v s∉F) →
    (∀ side, ∀ᵐ s ∂V, Tendsto (fun v => (H (P side v s)).ofLp)
      (𝓝[>] (0:ℝ)) (𝓝 ((bank side s).ofLp))) →
    ∀ side, MemLp (bank side) 2 V := by
  intro i A V H P F yL yU g hOrder hDisp hRail hAng hCont hClear hBanks
  have hClip : ∀ t, stop.Q.C₁*(stop.E t).ρ ≤ stop.Q.S := fun t => by
    rw [hRadius t]
    exact hCut.le
  have hMeas : MeasurableSet F :=
    firstMode_refined_augmented_carrier_measurable stop.E stop.N stop.R D Lip hLip hTip hOut
      HS.graph.graph_cont ⟨HS.graph.left_end,HS.graph.right_end⟩ hClip hAxisSet
  have hAnalytic : ∀ z∉F, z.im≠0 → ∀ j : Fin 2, AnalyticAt ℂ (fun w => (H w).ofLp j) z := by
    intro w hw hi j
    exact firstMode_stopped_H_analytic_off_actual_augmented_nonreal stop F₁ F₂ hq c
      hTip D C hZ hF hRadius hρ hb hu hM hdhiU hdhiL hCU hCL hρR hρS hSmall hμ hAxis
      hOutSmall hCut hInv hRight hEven Lip hLip hρmax hρb hC₁ hPad hWidth
      hMOuter hAxisK hTiny hOffset hCentral hd HS hInt hi hOut hAxisSet hw ell j
      hOrder hDisp hRail (hAng w) (hCont w.im)
  have hδ : ∀ t : Bool, 0 < (if t then dhiU else dhiL) := by
    intro t; cases t
    · simpa only [Bool.false_eq_true,if_false] using hdhiL
    · simpa only [if_true] using hdhiU
  have hC : ∀ t : Bool, 2*(if t then dhiU else dhiL) ≤ stop.Q.C₁ := by
    intro t; cases t
    · simpa only [Bool.false_eq_true,if_false] using hCL
    · simpa only [if_true] using hCU
  have hrR : ρ ≤ stop.Q.R := by linarith only [hρ,hρR]
  have hrS : stop.Q.U*ρ ≤ stop.Q.S := by
    have hu0 : 0 ≤ stop.Q.U := stop.Q.U_pos.le
    exact (mul_le_mul_of_nonneg_left (show ρ ≤ 2*ρ by linarith only [hρ]) hu0).trans hρS
  exact firstMode_native_circle_H_banks_memLp_off_augmented stop DC HS hq hu hd
    hρ hρb hM hrR hrS hTip hRadius (fun y hy => hEven y ⟨hy.1.le,hy.2.le⟩)
    c ell D hFrames hδ hC hClip hDX hDC hD₂ hInt tip cell child hOne circle kind
    κ hκ bank hMeas hAnalytic hClear hBanks

end
end Nuttall.DeficitII
