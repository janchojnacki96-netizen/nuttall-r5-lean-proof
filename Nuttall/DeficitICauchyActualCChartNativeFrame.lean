import Nuttall.DeficitICauchyNativeEndpointFrame
import Nuttall.DeficitICauchyNativeEndpointShortRadius
import Nuttall.DeficitICauchyLensCollarTurnGap
import Nuttall.DeficitILensCommonCollar

/-! Use the original C chart and the original C Airy exit family in
the native D endpoint frame. This is one same-witness assembly. -/

noncomputable section

open Complex Set Metric
open Nuttall.DeficitI.LensCommonCollar Nuttall.DeficitI.LensHorizontalOverlap
open Nuttall.DeficitI.LensEndpointAngles Nuttall.DeficitI.LensPhysicalOrientation

namespace Nuttall.DeficitI

/-- The actual D27 producer uses the same center, chart, circle radius,
and outward vertical as C. Its two native collars are exactly the two
original C Airy ray supports, with the original exit and the actual
turn cutoff as endpoints. -/
theorem d8ActualCChart_nativeEndpointFrameWithUniformCap
    {q : Scales} {A : ℂ} {F F₁ F₂ : ℂ → ℂ} {dlo dhi ρ : ℝ} {tip : Bool}
    (D : PhysicalEndpointInverseCertificate A F q.R q.S dlo dhi q.K)
    (DC : Chart q A (fun w => F (w-A)) F₁ F₂ D.Z D.Z₁ (sideSign tip))
    (hdhi : 0 < dhi) (hC : 2*dhi ≤ q.C₁)
    (hρ : ρ ∈ Ioc 0 (d8NativeEndpoint_shortRadius q.ρmax q.C₁ dlo dhi q.K))
    (start : Bool → ℝ)
    (hStart : ∀ right : Bool, start right ∈ Icc 0 q.S ∧
      ‖D.Z (lensRay (endpointLensUpper tip right) (start right))-A‖ = ρ) :
    ∃ E : CauchyLensEndpointAssemblyData,
      E.C = max 1 ((9/8 : ℝ)*‖D.Z₁ 0‖*q.C₁) ∧
      E.chart.R = q.S ∧ E.chart.linear = D.Z₁ 0 ∧
      E.chart.Z = D.Z ∧ E.chart.W = D.Z₁ ∧ E.chart.tip = A ∧ E.ρ = ρ ∧
      E.o = (sideSign tip : ℂ)*Complex.I ∧
      ∀ right : Bool,
        let j := endpointLensUpper tip right;
        let T := E.collar j;
        T.start = start right ∧ T.stop = q.C₁*ρ ∧
        T.point '' Icc 0 T.len =
          (fun t => D.Z (lensRay j t)) '' Icc (start right) (q.C₁*ρ) := by
  have hS : 0 < q.S := q.t₀_pos.trans (q.t₀_lt_t₁.trans q.t₁_lt_S)
  have hM : 0 ≤ q.K/((8/9 : ℝ)*dlo)^3 :=
    (norm_nonneg (D.Z₂ 0)).trans (D.secondBound 0 (mem_closedBall_self hS.le))
  have hAd := d8NativeEndpoint_shortRadius_admissible q.ρmax_pos hdhi.le q.C₁_nonneg hM
  have hρq : ρ ∈ Ioc 0 q.ρmax := ⟨hρ.1,hρ.2.trans hAd.2.1⟩
  have hCut₀ : q.lower < q.S := by
    unfold Scales.lower
    linarith only [q.t₀_pos,q.t₀_lt_t₁,q.t₁_lt_S]
  have hCρ : 0 ≤ q.C₁*ρ := mul_nonneg q.C₁_nonneg hρ.1.le
  have hCut : q.C₁*ρ < q.S :=
    ((show q.C₁*ρ ≤ 2*(q.C₁*ρ) by linarith only [hCρ]).trans (q.transition_radius hρq)).trans_lt hCut₀
  have hBud := d8NativeEndpoint_shortBudget_of_uniform D hS.le hdhi q.C₁_nonneg hρ.1.le
  have hShort : (2*(q.K/((8/9 : ℝ)*dlo)^3)/((7/8 : ℝ)*‖D.Z₁ 0‖)^2) *
      (((9/8 : ℝ)*‖D.Z₁ 0‖)*(q.C₁*ρ)) ≤ 1 :=
    hBud.trans (hAd.2.2 ρ hρ)
  obtain ⟨E,hCap,hR,hLinear,hZ,hW,hA,hEρ,ho,hT⟩ :=
    d8NativeEndpoint_frame_from_physicalInverseWithUniformCap D hS hdhi hρ.1 hC hCut DC.sign DC.centerVertical hShort
  refine ⟨E,hCap,hR,hLinear,hZ,hW,hA,hEρ,ho,?_⟩
  intro right j T
  have hStop : T.stop = q.C₁*ρ := (hT j).1
  have hR : ‖D.Z (cauchyAiryLensDirection j*(start right : ℂ))-A‖ = ρ := by
    rw [← d8AiryModelRay_eq]
    exact (hStart right).2
  have hAt : T.start = start right := ((hT j).2.2 _ (hStart right).1 hR).symm
  refine ⟨hAt,hStop,?_⟩
  rw [T.arclength_cover,hAt,hStop]
  apply Set.image_congr
  intro t ht
  have hSide : T.side = j := E.side j
  change E.chart.Z (cauchyAiryLensDirection T.side*(t : ℂ)) = D.Z (lensRay j t)
  rw [hSide,hZ,d8AiryModelRay_eq]

theorem d8ActualCChart_nativeEndpointFrameWithChartScalars
    {q : Scales} {A : ℂ} {F F₁ F₂ : ℂ → ℂ} {dlo dhi ρ : ℝ} {tip : Bool}
    (D : PhysicalEndpointInverseCertificate A F q.R q.S dlo dhi q.K)
    (DC : Chart q A (fun w => F (w-A)) F₁ F₂ D.Z D.Z₁ (sideSign tip))
    (hdhi : 0 < dhi) (hC : 2*dhi ≤ q.C₁)
    (hρ : ρ ∈ Ioc 0 (d8NativeEndpoint_shortRadius q.ρmax q.C₁ dlo dhi q.K))
    (start : Bool → ℝ)
    (hStart : ∀ right : Bool, start right ∈ Icc 0 q.S ∧
      ‖D.Z (lensRay (endpointLensUpper tip right) (start right))-A‖ = ρ) :
    ∃ E : CauchyLensEndpointAssemblyData,
      E.chart.R = q.S ∧ E.chart.linear = D.Z₁ 0 ∧
      E.chart.Z = D.Z ∧ E.chart.W = D.Z₁ ∧ E.chart.tip = A ∧ E.ρ = ρ ∧
      E.o = (sideSign tip : ℂ)*Complex.I ∧
      ∀ right : Bool,
        let j := endpointLensUpper tip right;
        let T := E.collar j;
        T.start = start right ∧ T.stop = q.C₁*ρ ∧
        T.point '' Icc 0 T.len =
          (fun t => D.Z (lensRay j t)) '' Icc (start right) (q.C₁*ρ) := by
  obtain ⟨E,_,hR,hLinear,hZ,hW,hA,hρ',ho,hT⟩ :=
    d8ActualCChart_nativeEndpointFrameWithUniformCap D DC hdhi hC hρ start hStart
  exact ⟨E,hR,hLinear,hZ,hW,hA,hρ',ho,hT⟩

/-- Backwards-compatible projection of the same stopped C chart frame. -/
theorem d8ActualCChart_nativeEndpointFrame
    {q : Scales} {A : ℂ} {F F₁ F₂ : ℂ → ℂ} {dlo dhi ρ : ℝ} {tip : Bool}
    (D : PhysicalEndpointInverseCertificate A F q.R q.S dlo dhi q.K)
    (DC : Chart q A (fun w => F (w-A)) F₁ F₂ D.Z D.Z₁ (sideSign tip))
    (hdhi : 0 < dhi) (hC : 2*dhi ≤ q.C₁)
    (hρ : ρ ∈ Ioc 0 (d8NativeEndpoint_shortRadius q.ρmax q.C₁ dlo dhi q.K))
    (start : Bool → ℝ)
    (hStart : ∀ right : Bool, start right ∈ Icc 0 q.S ∧
      ‖D.Z (lensRay (endpointLensUpper tip right) (start right))-A‖ = ρ) :
    ∃ E : CauchyLensEndpointAssemblyData,
      E.chart.Z = D.Z ∧ E.chart.W = D.Z₁ ∧ E.chart.tip = A ∧ E.ρ = ρ ∧
      E.o = (sideSign tip : ℂ)*Complex.I ∧
      ∀ right : Bool,
        let j := endpointLensUpper tip right;
        let T := E.collar j;
        T.start = start right ∧ T.stop = q.C₁*ρ ∧
        T.point '' Icc 0 T.len =
          (fun t => D.Z (lensRay j t)) '' Icc (start right) (q.C₁*ρ) := by
  obtain ⟨E,_,_,hZ,hW,hA,hEρ,ho,hT⟩ :=
    d8ActualCChart_nativeEndpointFrameWithChartScalars D DC hdhi hC hρ start hStart
  exact ⟨E,hZ,hW,hA,hEρ,ho,hT⟩

end Nuttall.DeficitI
