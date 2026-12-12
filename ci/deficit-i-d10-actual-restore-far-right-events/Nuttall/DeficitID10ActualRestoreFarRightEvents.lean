import Nuttall.DeficitICauchyActualStoppedHFarRightContinuity
import Nuttall.DeficitID10LiteralRepresentationHorizontalEvents

/-! The same literal upper-normalization H in D10 obtains the concrete
far-right extension over omitted horizontal event heights. This does
not prove the still-required physical face representation away from events. -/
namespace Nuttall.DeficitI

open Complex Set MeasureTheory TruncatedDeformation HomogeneousRow
open CurvedRoot LowerEndpointGraph PhysicalPhaseAdapter
open OuterLog PhysicalCutClearance SzegoLocalTubeBound SzegoPhysicalTube
open LensCommonCollar
open scoped Matrix

noncomputable section
set_option autoImplicit false

set_option maxRecDepth 4096 in
theorem d10ActualStoppedH_representation_restore_farRight_events
    (E : Bool→CauchyLensEndpointAssemblyData) (Q : Scales) (F : Bool→ℂ→ℂ)
    {q p : ℕ} (hq : 0<q) (t : ℝ) (hX : 0<Real.pi*Real.exp (4*t))
    {a b u h R₀ lam Xr δ Kmax ρ M L η B G : ℝ}
    {χ : ℝ→ℝ} {U V T : Set ℂ}
    (hu : 0<u) (hh : 0<h) (hb₂ : b^2=4*u*h) (hρ : 0≤ρ)
    (hEven : ∀ y∈Icc (-b) b, χ (-y)=χ y)
    (c : Fin p→ℂ) (ell : ℂ) (Xgeom : ℝ)
    (hCenter : ∀ tip : Bool, (E tip).chart.tip.re+max Q.R (E tip).ρ≤Xgeom)
    (hRail : ∀ y∈Icc (d8ActualStoppedLensSeam E Q false) (d8ActualStoppedLensSeam E Q true),
      d8ActualStoppedLensMiddleAbscissa E Q ρ χ true y≤Xgeom)
    (N : D10NativeParentFamily) (R : D8StoppedArcRefinement N) (β : ℝ) (Sasm : Set ℂ)
    (hSasm : Sasm=⋃ i, (d10StoppedSource E N R i).closedSource)
    (J : Set ℂ) (hJ : IsClosed J) (Y : Finset ℝ) :
    let ε := (mellinW q (Real.pi*Real.exp (4*t)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let H := d8ActualStoppedH E Q F q p a b u h R₀ lam d ε ρ χ c ell
    ∀ (W : D10NativeBoundaryData E N R (q:ℝ) ρ β Sasm H),
    0<d → 128≤d*a →
    PhysicalCutTubeClearance a δ Kmax d ρ M 128 (curvedCut b χ) →
    SzegoLocalTubeData a b Xr L η B G χ (deriv χ) (weightLog d) U V T →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
      (scaledMellinWeight q t d)) →
    (∀ (k : Fin 2) z, z∉Sasm → z∉J → z.im∉Y →
      (H z).ofLp k=(W.literalIntegral z).ofLp k) →
    ∃ Xcut : ℝ, Xgeom≤Xcut ∧ ∀ (k : Fin 2) z, z∉Sasm →
      z∉J∪cauchyHorizontalEventExceptions Y Xcut →
      (H z).ofLp k=(W.literalIntegral z).ofLp k := by
  intro ε d H W hd hda HT HS hInt hRep
  obtain ⟨Xcut,hXcut,hCont⟩ := d8ActualStoppedH_continuousAt_right_halfPlane
    (lam:=lam) (R:=R₀) E Q F hq t hX hu hh hb₂ hρ hEven c ell Xgeom
    hCenter hRail hd hda HT HS hInt
  refine ⟨Xcut,hXcut,?_⟩
  exact W.representation_away_of_offHorizontalEvents hJ hSasm Y Xcut
    (fun k z _ _ hz => hCont k z hz) hRep

end
end Nuttall.DeficitI
