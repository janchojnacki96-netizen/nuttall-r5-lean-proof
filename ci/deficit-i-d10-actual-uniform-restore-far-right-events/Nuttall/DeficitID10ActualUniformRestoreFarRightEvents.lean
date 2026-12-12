import Nuttall.DeficitICauchyActualStoppedHFarRightContinuity
import Nuttall.DeficitID10LiteralRepresentationHorizontalEvents

/-! A fixed clipped horizontal set for the D10 representation, chosen
from actual geometry before any coefficient vector or decay budget. -/
namespace Nuttall.DeficitI

open Complex Set MeasureTheory TruncatedDeformation HomogeneousRow
open CurvedRoot LowerEndpointGraph PhysicalPhaseAdapter
open OuterLog PhysicalCutClearance SzegoLocalTubeBound SzegoPhysicalTube
open LensCommonCollar
open scoped Matrix

noncomputable section
set_option autoImplicit false

set_option maxRecDepth 4096 in
theorem d10ActualStoppedH_representation_restore_farRight_events_uniform_coefficients
    (E : Bool→CauchyLensEndpointAssemblyData) (Q : Scales) (F : Bool→ℂ→ℂ)
    {q p : ℕ} (hq : 0<q) (t : ℝ) (hX : 0<Real.pi*Real.exp (4*t))
    {a b u h R₀ lam Xr δ Kmax ρ M L η B G : ℝ}
    {χ : ℝ→ℝ} {U V T : Set ℂ}
    (hu : 0<u) (hh : 0<h) (hb₂ : b^2=4*u*h) (hρ : 0≤ρ)
    (hEven : ∀ y∈Icc (-b) b, χ (-y)=χ y)
    (Xgeom : ℝ)
    (hCenter : ∀ tip : Bool, (E tip).chart.tip.re+max Q.R (E tip).ρ≤Xgeom)
    (hRail : ∀ y∈Icc (d8ActualStoppedLensSeam E Q false) (d8ActualStoppedLensSeam E Q true),
      d8ActualStoppedLensMiddleAbscissa E Q ρ χ true y≤Xgeom)
    (N : D10NativeParentFamily) (R : D8StoppedArcRefinement N) (Sasm : Set ℂ)
    (hSasm : Sasm=⋃ i, (d10StoppedSource E N R i).closedSource)
    (J : Set ℂ) (hJ : IsClosed J) (Y : Finset ℝ) :
    let ε := (mellinW q (Real.pi*Real.exp (4*t)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    0<d → 128≤d*a →
    PhysicalCutTubeClearance a δ Kmax d ρ M 128 (curvedCut b χ) →
    SzegoLocalTubeData a b Xr L η B G χ (deriv χ) (weightLog d) U V T →
    ∃ Xcut : ℝ, Xgeom≤Xcut ∧ ∀ (c : Fin p→ℂ) (ell : ℂ) (β : ℝ),
      let H := d8ActualStoppedH E Q F q p a b u h R₀ lam d ε ρ χ c ell
      ∀ (W : D10NativeBoundaryData E N R (q:ℝ) ρ β Sasm H),
      Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
        (scaledMellinWeight q t d)) →
      (∀ (k : Fin 2) z, z∉Sasm → z∉J → z.im∉Y →
        (H z).ofLp k=(W.literalIntegral z).ofLp k) →
      ∀ (k : Fin 2) z, z∉Sasm → z∉J∪cauchyHorizontalEventExceptions Y Xcut →
        (H z).ofLp k=(W.literalIntegral z).ofLp k := by
  intro ε d hd hda HT HS
  obtain ⟨Xcut,hXcut,hCont⟩ := d8ActualStoppedH_continuousAt_right_halfPlane_uniform_coefficients
    (p:=p) (lam:=lam) (R:=R₀) E Q F hq t hX hu hh hb₂ hρ hEven Xgeom
    hCenter hRail hd hda HT HS
  refine ⟨Xcut,hXcut,?_⟩
  intro c ell β H W hInt hRep
  exact W.representation_away_of_offHorizontalEvents hJ hSasm Y Xcut
    (fun k z _ _ hz => hCont c ell hInt k z hz) hRep

end
end Nuttall.DeficitI
