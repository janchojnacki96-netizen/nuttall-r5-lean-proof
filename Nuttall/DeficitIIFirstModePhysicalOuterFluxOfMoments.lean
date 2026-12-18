import Nuttall.DeficitIIFirstModeGrowingSquareDecay
import Nuttall.DeficitIIFirstModeD7FarField

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Nuttall.DeficitI TruncatedDeformation CurvedRoot LensCommonCollar
open LensHorizontalOverlap PhysicalCutClearance SzegoLocalTubeBound SzegoLocalInfinity SzegoRegularizedTrace HomogeneousRow
open scoped Topology Matrix Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4500000 in
/-- Derive the vanishing exterior flux from the literal homogeneous
moments. The row is the same one used on the native contour. -/
theorem firstModeStoppedH_outer_flux_zero_of_literal_moments
    (G : D10ActualStoppedContour)
    {q p : ℕ}
    {a b u h R lam d ε Xr L η B K δ Kmax : ℝ}
    {χ : ℝ → ℝ} {U V W : Set ℂ}
    (c : Fin p → ℂ) (pole : ℂ) (j : Fin 2)
    (F₁ F₂ Z₁ : Bool → ℂ → ℂ)
    (C : ∀ tip : Bool,
      Chart G.Q (G.E tip).chart.tip
        (G.F tip) (F₁ tip) (F₂ tip)
        (G.E tip).chart.Z (Z₁ tip)
        (sideSign tip))
    (hρ : 0 < ε^8)
    (hSmall : 2*G.Q.c₁ ≤ G.Q.C₁)
    (hAxis : ∀ (tip : Bool) t,
      t ∈ Icc 0 G.Q.S →
        (G.E tip).chart.Z (-(t:ℂ)) ∈
          curvedCut b χ)
    (HK : PhysicalCutGeometry
      a δ Kmax (curvedCut b χ))
    (HS : SzegoLocalTubeData
      a b Xr L η B K χ (deriv χ)
      (firstModeLog d) U V W)
    (hMid :
      ∀ y ∈ Icc
        (d8ActualStoppedLensSeam G.E G.Q false)
        (d8ActualStoppedLensSeam G.E G.Q true),
        y ∈ Icc (-b) b ∧
        ∀ bank : Bool,
          |d8ActualStoppedLensMiddleAbscissa
            G.E G.Q (ε^8) χ bank y-χ y| ≤
              (max (G.Q.c₁/G.Q.m) 1)*ε^8)
    (hu : 0 < u) (hh : 0 < h) (hb₂ : b^2 = 4*u*h) (hDegree : (q:ℝ)*lam = (p:ℝ))
    (hq : 0 < q) (hp : 0 < p) (hdLarge : 144 ≤ d) (he : 0 < ε)
    (heM : ε*(|a|+1) ≤ 2) (hL : 0 ≤ L)
    (DGraph : SzegoData a b Xr L 1 χ (deriv χ) (fun z : ℂ => z) univ)
    (hCutSlit : curvedCut b χ ⊆ Complex.slitPlane)
    (hCutBound : ∀ z ∈ curvedCut b χ, ‖z‖ ≤ Kmax)
    (hMom : ∀ i < p,
      let γ := physicalMomentPoint a b χ
      let g := physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
        (firstModeWeight q d ε)
      Integrable (fun y => (γ y)^i*g y) ∧ (∫ y, (γ y)^i*g y)=0) :
    let ell := upperVerticalGConstant a u h R lam ε
    let H := firstModeStoppedH
      G q p a b u h R lam d ε (ε^8) χ c ell
    let k := fun z : ℂ => (H z).ofLp j/(z-pole)
    let outer := fun T : ℝ =>
      ((∫ x in (-T)..T, k (cartPoint x (-T)))+
       (∫ y in (-T)..T, k (cartPoint T y)*I))-
      ((∫ x in (-T)..T, k (cartPoint x T))+
       (∫ y in (-T)..T, k (cartPoint (-T) y)*I))
    Tendsto outer atTop (𝓝 (0:ℂ)) := by
  intro ell H k outer
  have hD7 := firstMode_source_D7_farField hq hdLarge he DGraph.height_pos heM hL
    DGraph.graph_cont ⟨DGraph.left_end,DGraph.right_end⟩ DGraph.graph_deriv_bound
    hCutSlit hCutBound c hMom
  have hNorm := firstModeNormalizedRow_decay_signed (R:=R) hp hu hh hb₂ hDegree DGraph c
    ell (by simpa only [firstModeY₂,firstModeSourceDensity] using hD7.2)
  have hDecay := firstModeStoppedH_decay_cocompact (h:=h) (R:=R) (lam:=lam) G c ell
    F₁ F₂ Z₁ C hρ hSmall hAxis HK HS hMid hNorm
  exact firstModeStoppedH_outer_square_flux_tendsto_zero (h:=h) (R:=R) (lam:=lam) G c ell
    pole j HK ⟨HS.graph.left_end,HS.graph.right_end⟩ hDecay

end
end Nuttall.DeficitII
