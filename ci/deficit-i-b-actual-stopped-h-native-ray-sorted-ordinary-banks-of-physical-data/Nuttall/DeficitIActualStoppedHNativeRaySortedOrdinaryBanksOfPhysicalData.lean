import Nuttall.DeficitIActualStoppedAtlasNativeCircleAndRayRows
import Nuttall.DeficitICauchyActualStoppedHExteriorRays

namespace Nuttall.DeficitI
open Complex Set Filter Metric MeasureTheory TruncatedDeformation HomogeneousRow
  LensCommonCollar LensHorizontalOverlap LensPhysicalOrientation
  CurvedRoot OuterLog LowerEndpointGraph PhysicalPhaseAdapter PhysicalCutClearance
  SzegoLocalTubeBound SzegoPhysicalTube
open scoped Topology
noncomputable section

set_option maxHeartbeats 3500000 in
/-- Full ordinary banks on the actual selected outer native ray row.
The same exact outward arc parameter proves ambient raw-none
admission. The source-level bank theorem then transfers to the
sorted face filters of that same row. -/
theorem actual_stopped_H_native_ray_sorted_ordinary_banks_of_physical_data
    (E : Bool→CauchyLensEndpointAssemblyData) (Q : Scales) (F : Bool→ℂ→ℂ)
    {q p : ℕ} (hq : 0<q) (τ : ℝ) (hX : 0<Real.pi*Real.exp (4*τ)) (coef : Fin p→ℂ)
    {a b u h R lam dTube Xr Δ Kmax ρ M L η B G y : ℝ} {χ : ℝ→ℝ}
    {U V W : Set ℂ}
    (hρ : 0≤ρ) (hb : 0<b) (hu : 0<u)
    (HT : PhysicalCutTubeClearance a Δ Kmax dTube ρ M 128 (curvedCut b χ))
    (HS : SzegoLocalTubeData a b Xr L η B G χ (deriv χ) (weightLog dTube) U V W)
    (hχ : ContinuousOn χ (Icc (-b) b)) (hEnds : χ (-b)=a ∧ χ b=a)
    (hRight : ∀ s∈Ioo (-b) b, a<χ s)
    (hEven : ∀ s∈Ioo (-b) b, χ (-s)=χ s)
    (hDeriv : ∀ s∈Ioo (-b) b, HasDerivAt χ (deriv χ s) s)
    (M₀ : Bool→D8StoppedLipParent→CauchyAnalyticSource) (R₀ : D8StoppedArcRefinement M₀)
    (src : D8StoppedArcIndex E M₀ R₀) (tip : Bool)
    (hParent : src.1=Sum.inl (tip,Sum.inr none))
    (F₁ F₂ Z₁ : Bool→ℂ→ℂ)
    (C : Chart Q (E tip).chart.tip (F tip) (F₁ tip) (F₂ tip) (E tip).chart.Z (Z₁ tip) (sideSign tip))
    (hρE : ∀ t, (E t).ρ=ρ) (hB : ∀ t, (E t).chart.tip=cartPoint a (sideSign t*b))
    (hOut : (E tip).o=if tip then I else -I)
    (hρI : ρ∈Ioc 0 Q.ρmax) (hSmall : 2*Q.c₁≤Q.C₁)
    (hPad : Q.V*(Q.c₁*ρ)≤d8AxisFixedWidth Q) (hWidth : Q.c₁*ρ≤(Q.t₁-Q.t₀)/2)
    (hOrder : d8ActualStoppedLensSeam E Q false≤d8ActualStoppedLensSeam E Q true)
    (X : ℝ→ℝ) {lo hi : ℝ} (hy : y∈Ioo lo hi)
    (hAttach : ((E tip).outRay 0).im∉Ioo lo hi)
    (hRow : ∀ t∈Ioo lo hi, cartPoint (X t) t∈
      (CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E M₀ R₀) src).closedSource)
    (ell : ℂ) (j : Fin 2) :
    let ε := (mellinW q (Real.pi*Real.exp (4*τ)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let w := cartPoint (X y) y
    let H := d8ActualStoppedH E Q F q p a b u h R lam d ε ρ χ coef ell
    dTube=d → 128<d*a →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial coef)
      (scaledMellinWeight q τ d)) →
    ∃ vWest vEast : ℂ,
      Tendsto (fun z => (H z).ofLp j) (𝓝[{z : ℂ | z.re<X z.im}] w) (𝓝 vWest) ∧
      Tendsto (fun z => (H z).ofLp j) (𝓝[{z : ℂ | X z.im<z.re}] w) (𝓝 vEast) := by
  intro ε d w H hd hClear hDensity
  have hNat := actual_stopped_atlas_native_ray_row_coordinate E M₀ R₀ src tip hParent hOut X hAttach hRow
  have hRe : (E tip).chart.tip.re=a := by rw [hB tip,cartPoint_re]
  have hIm (t : Bool) : (E t).chart.tip.im=sideSign t*b := by rw [hB t,cartPoint_im]
  have hXc (t : ℝ) (ht : t∈Ioo lo hi) : X t=a := (hNat t ht).1.trans hRe
  have hY' := (hNat y hy).2
  rw [hIm,hρE] at hY'
  let s := if tip then y-b-ρ else -b-ρ-y
  have hs : 0<s := by
    cases tip
    · simp only [s,if_false,Bool.false_eq_true,sideSign,neg_one_mul] at hY' ⊢
      linarith only [hY']
    · simp only [s,if_true,sideSign,one_mul] at hY' ⊢
      linarith only [hY']
  have hy' : b<y ∨ y< -b := by
    cases tip
    · right
      simp only [if_false,Bool.false_eq_true,sideSign,neg_one_mul] at hY'
      linarith only [hY',hρI.1]
    · left
      simp only [if_true,sideSign,one_mul] at hY'
      linarith only [hY',hρI.1]
  have hv : (E tip).outRay s=cartPoint a y := by
    unfold CauchyLensEndpointAssemblyData.outRay cauchyCircleOutRay
    rw [hOut,hB,hρE]
    cases tip <;> apply Complex.ext <;>
      simp [s,sideSign,cartPoint_re,cartPoint_im,Complex.add_re,Complex.add_im,Complex.mul_re,
        Complex.mul_im] <;> ring
  have hw : w=cartPoint a y := by simp only [w,hXc y hy]
  obtain ⟨hV,hAt,hDisk⟩ := d8ActualStoppedOutRay_physical_admission E Q F F₁ F₂ Z₁ tip C
    hρE hIm hOut hρI.1 hb hs
  have hLit := d8ActualStoppedH_eventually_eq_raw_none_outRay E Q F F₁ F₂ Z₁ tip C
    hρI hSmall hPad hWidth hOrder (add_pos hρI.1 hs)
    q p a b u h R lam d ε χ coef ell hV hAt hDisk
  rw [hv] at hLit
  obtain ⟨vW,vE,hW,hE⟩ := actual_stopped_H_ordinary_banks_on_regular_exterior_ray
    E Q F (u:=u) (h:=h) (R:=R) (lam:=lam) hq τ hX coef hρ hb hu HT HS hχ hEnds hRight hEven hDeriv hy' ell j hd hClear hDensity hLit
  rw [←hw] at hW hE
  have hT : Tendsto Complex.im (𝓝 w) (𝓝 y) := by
    simpa only [w,cartPoint_im] using (Complex.continuous_im.continuousAt.tendsto :
      Tendsto Complex.im (𝓝 w) (𝓝 w.im))
  have hN : ∀ᶠ z : ℂ in 𝓝 w, X z.im=a :=
    (hT.eventually (Ioo_mem_nhds hy.1 hy.2)).mono (fun z hz => hXc _ hz)
  have hW' : 𝓝[{z : ℂ | z.re<X z.im}] w ≤ 𝓝[{z : ℂ | z.re<a}] w := by
    refine le_inf nhdsWithin_le_nhds ?_
    rw [Filter.le_principal_iff]
    filter_upwards [hN.filter_mono nhdsWithin_le_nhds,
      (self_mem_nhdsWithin : ∀ᶠ z : ℂ in 𝓝[{z : ℂ | z.re<X z.im}] w,z.re<X z.im)] with z hz hs
    change z.re<a
    simpa only [hz] using hs
  have hE' : 𝓝[{z : ℂ | X z.im<z.re}] w ≤ 𝓝[{z : ℂ | a<z.re}] w := by
    refine le_inf nhdsWithin_le_nhds ?_
    rw [Filter.le_principal_iff]
    filter_upwards [hN.filter_mono nhdsWithin_le_nhds,
      (self_mem_nhdsWithin : ∀ᶠ z : ℂ in 𝓝[{z : ℂ | X z.im<z.re}] w,X z.im<z.re)] with z hz hs
    change a<z.re
    simpa only [hz] using hs
  exact ⟨vW,vE,hW.mono_left hW',hE.mono_left hE'⟩

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_stopped_H_native_ray_sorted_ordinary_banks_of_physical_data
