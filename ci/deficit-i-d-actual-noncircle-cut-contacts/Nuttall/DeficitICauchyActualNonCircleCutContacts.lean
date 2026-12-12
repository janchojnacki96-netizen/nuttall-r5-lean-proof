import Nuttall.DeficitICauchyLensEndpointCarrier
import Nuttall.DeficitILensEndpointOffCutSupport
import Nuttall.DeficitILensActualEndpointSupport
import Nuttall.DeficitILensHorizontalOverlap

/-! Whole actual cut K against each noncircle native parent kind.
No argument reduces K to a finite set: endpoint disjointness uses the
same-chart inward graph receipt and the physically stopped model support. -/
namespace Nuttall.DeficitI

open Complex Set Metric
open CurvedRoot LensEndpointAngles LensActualEndpointSupport LensEndpointOffCutSupport
open LensHorizontalOverlap

noncomputable section
set_option autoImplicit false

theorem d8ActualEndpointModelSupport_disjoint_cut
    {b σ r S dlo dhi K T mx my V Acc depth ρ c₁ C₁ rExit rEnd : ℝ}
    {A : ℂ} {L : ℂ→ℂ} {χ : ℝ→ℝ} {γ v₁ v₂ : ℝ→ℂ}
    (D : PhysicalEndpointInverseCertificate A L r S dlo dhi K)
    (G : PhysicalInwardGraphCertificate γ v₁ v₂ A σ T mx my V Acc)
    (hσ : σ=1 ∨ σ= -1) (hAIm : A.im=σ*b)
    (hS : 0<S) (hden : 0<(8/9:ℝ)*dlo)
    (hDepthG : depth≤my*(T/2)) (hDepthV : S/((8/9:ℝ)*dlo)≤depth)
    (hχ : ∀ y∈Icc 0 depth, G.X y=χ (A.im-σ*y))
    (hChart : ∀ y∈Icc 0 (my*(T/2)), L (γ (G.index y)-A)= -(G.index y:ℂ))
    (bank : Bool) (hρ : 0<ρ) (hc₁ : 0<c₁) (hC : 0<C₁) (hSmall : 2*c₁≤C₁)
    (hExit₀ : 0<rExit) (hExit : rExit≤C₁*ρ)
    (hEnd : 2*(C₁*ρ)≤rEnd) (hDisk : rEnd≤S) :
    Disjoint (D.Z '' modelSupport ρ c₁ C₁ rExit rEnd bank) (curvedCut b χ) := by
  have hP := (modelSupport_connected_disk_guards bank hρ hc₁ hC hSmall
    hExit₀ hExit hEnd hDisk).1
  apply Set.disjoint_left.mpr
  rintro _ ⟨l,hl,rfl⟩ hk
  exact (actual_chart_support_avoids_cut D G hσ hAIm hS hden hDepthG hDepthV
    hχ hChart hP l hl).1 hk

/-- Unlike the endpoint profile, the full joined middle does not need an
argument about the chart slit: the strict lateral gap at its true
height suffices, including endpoints for which this gate is supplied. -/
theorem d8ActualMiddleGraph_disjoint_cut {lo hi b : ℝ} {χ g : ℝ→ℝ}
    (hOrder : ∀ y∈Icc lo hi, g y<χ y ∨ χ y<g y) :
    Disjoint (graphPoint g '' Icc lo hi) (curvedCut b χ) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨y,hy,rfl⟩ hk
  have hI : (graphPoint g y).im=y := by simp [graphPoint,Complex.mul_im]
  have hR : (graphPoint g y).re=g y := by simp [graphPoint,Complex.mul_re]
  have hEq : (graphPoint g y).re=χ (graphPoint g y).im := hk.2
  rw [hI,hR] at hEq
  rcases hOrder y hy with h|h
  · exact h.ne hEq
  · exact h.ne hEq.symm

/-- The actual true vertical exterior ray starts strictly beyond the
height interval of the curved cut, including its closed starting point. -/
theorem CauchyLensEndpointAssemblyData.nativeRay_disjoint_cut
    (E : CauchyLensEndpointAssemblyData) {b : ℝ} {χ : ℝ→ℝ} (tip : Bool)
    (hTip : E.chart.tip.im=(if tip then b else -b))
    (hV : E.o=(if tip then Complex.I else -Complex.I)) :
    Disjoint (E.analyticSource (.inr none)).closedSource (curvedCut b χ) := by
  apply Set.disjoint_left.mpr
  intro z hz hk
  rw [E.ray_closedSource] at hz
  obtain ⟨t,ht,rfl⟩ := hz
  have ht₀ : 0≤t := mem_Ici.mp ht
  have hb : (E.outRay t).im∈Icc (-b) b := hk.1
  have hρ := E.ρ_pos
  cases tip
  · have hI : (E.outRay t).im= -b-(E.ρ+t) := by
      simp [CauchyLensEndpointAssemblyData.outRay,cauchyCircleOutRay,hTip,hV,
        Complex.add_im,Complex.mul_im] <;> ring
    linarith only [hI,hb.1,hρ,ht₀]
  · have hI : (E.outRay t).im=b+(E.ρ+t) := by
      simp [CauchyLensEndpointAssemblyData.outRay,cauchyCircleOutRay,hTip,hV,
        Complex.add_im,Complex.mul_im]
    linarith only [hI,hb.2,hρ,ht₀]

end
end Nuttall.DeficitI
