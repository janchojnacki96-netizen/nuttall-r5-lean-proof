import Nuttall.DeficitICauchyActualStoppedHFarRight
import Nuttall.DeficitICauchyActualNoneRowContinuity
import Nuttall.DeficitIPhysicalActualRealSelectedSheet
import Nuttall.DeficitICurvedGraphComplement

/-! The original stopped H, at one fixed coefficient vector and level,
has a continuous complex germ at every point in a sufficiently far
right half-plane. The genuine real axis uses its actual positive log
arguments; no pointwise-tail identity pretends to be continuity. -/

noncomputable section

namespace Nuttall.DeficitI

open Complex Set Filter MeasureTheory TruncatedDeformation HomogeneousRow
open CurvedRoot CurvedGraphComplement LowerEndpointGraph PhysicalPhaseAdapter
open OuterLog PhysicalCutClearance SzegoLocalTubeBound SzegoPhysicalTube
open LensCommonCollar
open scoped Topology Matrix

set_option autoImplicit false

set_option maxHeartbeats 1200000 in
theorem d8ActualStoppedH_continuousAt_right_halfPlane_uniform_coefficients
    (E : Bool→CauchyLensEndpointAssemblyData) (Q : Scales) (F : Bool→ℂ→ℂ)
    {q p : ℕ} (hq : 0<q) (t : ℝ) (hX : 0<Real.pi*Real.exp (4*t))
    {a b u h R lam Xr δ Kmax ρ M L η B G : ℝ}
    {χ : ℝ→ℝ} {U V W : Set ℂ}
    (hu : 0<u) (hh : 0<h) (hb₂ : b^2=4*u*h) (hρ : 0≤ρ)
    (hEven : ∀ y∈Icc (-b) b, χ (-y)=χ y)
    (Xgeom : ℝ)
    (hCenter : ∀ tip : Bool, (E tip).chart.tip.re+max Q.R (E tip).ρ≤Xgeom)
    (hRail : ∀ y∈Icc (d8ActualStoppedLensSeam E Q false) (d8ActualStoppedLensSeam E Q true),
      d8ActualStoppedLensMiddleAbscissa E Q ρ χ true y≤Xgeom) :
    let ε := (mellinW q (Real.pi*Real.exp (4*t)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    0<d →
    128≤d*a →
    PhysicalCutTubeClearance a δ Kmax d ρ M 128 (curvedCut b χ) →
    SzegoLocalTubeData a b Xr L η B G χ (deriv χ) (weightLog d) U V W →
    ∃ Xcut : ℝ, Xgeom≤Xcut ∧
      ∀ (c : Fin p→ℂ) (ell : ℂ),
      Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
        (scaledMellinWeight q t d)) →
      ∀ (k : Fin 2) z, Xcut<z.re →
        ContinuousAt (fun w => (d8ActualStoppedH E Q F q p a b u h R lam d ε ρ χ c ell w).ofLp k) z := by
  intro ε d hd hda HT HS
  have hχ : ∀ y∈Ioo (-b) b, a<χ y := fun y hy => (HS.graph.graph_value y hy).1
  obtain ⟨X₁,hSlit⟩ := eventually_atTop.1
    (physical_selectedRootSheet_far_right_real_slit HS.graph.height_pos hu hh hb₂
      HS.graph.graph_cont hχ hEven)
  have hK : IsCompact (curvedCut b χ) := by
    rw [curvedCut_eq_horizontalGraph]
    exact isCompact_horizontalGraph HS.graph.graph_cont
  obtain ⟨X₂,hKBound⟩ := isBounded_iff_forall_norm_le.mp hK.isBounded
  let Xcut := max (max Xgeom X₂) (max a X₁)
  have hGeomLe : Xgeom≤Xcut := (le_max_left _ _).trans (le_max_left _ _)
  have hKLe : X₂≤Xcut := (le_max_right _ _).trans (le_max_left _ _)
  have haLe : a≤Xcut := (le_max_left _ _).trans (le_max_right _ _)
  have hX₁Le : X₁≤Xcut := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨Xcut,hGeomLe,?_⟩
  intro c ell hInt k z hz
  have hzK : z∉curvedCut b χ := by
    intro h
    have hLe := (le_abs_self z.re).trans ((Complex.abs_re_le_norm z).trans (hKBound z h))
    exact (not_le_of_gt (hKLe.trans_lt hz)) hLe
  have hzSrc : z∉range (physicalMomentPoint a b χ) := by
    rw [physicalMomentPoint_range_eq ⟨HS.graph.left_end,HS.graph.right_end⟩]
    intro h
    rcases h with h|h
    · exact hzK h
    · exact (ne_of_gt (haLe.trans_lt hz)) h.1
  have hGood : z.im≠0 ∨
      (let v := rootSheet a u z (curvedRoot a b χ z); 0<v.re ∧ v.re<1) := by
    by_cases hIm : z.im=0
    · right
      have hzReal : ((z.re:ℝ):ℂ)=z := Complex.ext rfl hIm.symm
      rw [←hzReal]
      exact hSlit z.re (hX₁Le.trans hz.le)
    · exact Or.inl hIm
  have hc := d8ActualMellinLipRawRow_none_coordinate_continuousAt
    (u:=u) (h:=h) (R:=R) (lam:=lam) hq t hX hu hρ c ell
      hd hda HT HS hzK hzSrc hInt hGood k
  have he := d8ActualStoppedH_eventually_eq_raw_none_right_halfPlane
    E Q F q p a b u h R lam d ε ρ χ c ell Xgeom hCenter hRail (hGeomLe.trans_lt hz)
  exact hc.congr_of_eventuallyEq (he.mono fun w hw => congrArg (fun M : D8Row => M.ofLp k) hw)

set_option maxHeartbeats 1200000 in
theorem d8ActualStoppedH_continuousAt_right_halfPlane
    (E : Bool→CauchyLensEndpointAssemblyData) (Q : Scales) (F : Bool→ℂ→ℂ)
    {q p : ℕ} (hq : 0<q) (t : ℝ) (hX : 0<Real.pi*Real.exp (4*t))
    {a b u h R lam Xr δ Kmax ρ M L η B G : ℝ}
    {χ : ℝ→ℝ} {U V W : Set ℂ}
    (hu : 0<u) (hh : 0<h) (hb₂ : b^2=4*u*h) (hρ : 0≤ρ)
    (hEven : ∀ y∈Icc (-b) b, χ (-y)=χ y)
    (c : Fin p→ℂ) (ell : ℂ) (Xgeom : ℝ)
    (hCenter : ∀ tip : Bool, (E tip).chart.tip.re+max Q.R (E tip).ρ≤Xgeom)
    (hRail : ∀ y∈Icc (d8ActualStoppedLensSeam E Q false) (d8ActualStoppedLensSeam E Q true),
      d8ActualStoppedLensMiddleAbscissa E Q ρ χ true y≤Xgeom) :
    let ε := (mellinW q (Real.pi*Real.exp (4*t)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    0<d →
    128≤d*a →
    PhysicalCutTubeClearance a δ Kmax d ρ M 128 (curvedCut b χ) →
    SzegoLocalTubeData a b Xr L η B G χ (deriv χ) (weightLog d) U V W →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
      (scaledMellinWeight q t d)) →
    ∃ Xcut : ℝ, Xgeom≤Xcut ∧ ∀ (k : Fin 2) z, Xcut<z.re →
      ContinuousAt (fun w => (d8ActualStoppedH E Q F q p a b u h R lam d ε ρ χ c ell w).ofLp k) z := by
  intro ε d hd hda HT HS hInt
  obtain ⟨Xcut,hXcut,H⟩ :=
    d8ActualStoppedH_continuousAt_right_halfPlane_uniform_coefficients
      (p:=p) (R:=R) (lam:=lam) E Q F hq t hX hu hh hb₂ hρ hEven
      Xgeom hCenter hRail hd hda HT HS
  exact ⟨Xcut,hXcut,H c ell hInt⟩

end Nuttall.DeficitI
