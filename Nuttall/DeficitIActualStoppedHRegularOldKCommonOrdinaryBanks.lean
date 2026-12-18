import Nuttall.DeficitIActualStoppedHExteriorKRegularOrdinaryCommonBanks
import Nuttall.DeficitIActualStoppedHUpperInsideDiskKCommonOrdinary
import Nuttall.DeficitIActualStoppedHLowerInsideDiskKCommonOrdinary

namespace Nuttall.DeficitI
open Complex Set Filter Metric MeasureTheory CurvedRoot CurvedQuarterRoot TruncatedDeformation
  LensCommonCollar LensHorizontalOverlap LensPhysicalOrientation SzegoLocalTubeBound
  OuterLog LowerEndpointGraph PhysicalPhaseAdapter HomogeneousRow
open scoped Topology Matrix
noncomputable section

set_option maxHeartbeats 4500000 in
/-- At every actual regular old-cut section, choose the correct
physical bank proof from strict disk incidence. The two disks
cannot both contain the point, and circle equality is a deleted
event. All three branches have the same literal stopped H. -/
theorem actual_stopped_H_regular_old_K_common_ordinary_banks
    (E : Bool→CauchyLensEndpointAssemblyData) (Q : Scales)
    (F F₁ F₂ Lchart : Bool→ℂ→ℂ)
    {q p : ℕ} (hq : 0<q) (τ : ℝ) (hX : 0<Real.pi*Real.exp (4*τ))
    (c : Fin p→ℂ) {a b u h R lam dTube Xr L η B Gcap ρ : ℝ}
    {χ χ'' : ℝ→ℝ}
    {U V W : Set ℂ}
    (HS : SzegoLocalTubeData a b Xr L η B Gcap χ (deriv χ) (weightLog dTube) U V W)
    (hu : 0<u) (hh : 0<h) (hb : 0<b)
    (ha : a=u-h) (hb₂ : b^2=4*u*h) (hDegree : (q:ℝ)*lam=(p:ℝ))
    (hRight : ∀ s∈Ioo (-b) b, a<χ s)
    (hχm : Measurable χ) (hχ : ContinuousOn χ (Icc (-b) b))
    (hEnds : χ (-b)=a ∧ χ b=a)
    (hDeriv : ∀ y∈Ioo (-b) b, HasDerivAt χ (deriv χ y) y)
    (hDerivCont : ContinuousOn (deriv χ) (Ioo (-b) b))
    (hSecond : ∀ y∈Ioo (-b) b, HasDerivAt (deriv χ) (χ'' y) y)
    {dlo dhi : Bool→ℝ}
    (D : ∀ tip, PhysicalEndpointInverseCertificate (cartPoint a (if tip then b else -b)) (Lchart tip)
      Q.R Q.S (dlo tip) (dhi tip) Q.K)
    (C : ∀ tip, Chart Q (cartPoint a (if tip then b else -b)) (F tip) (F₁ tip) (F₂ tip)
      (D tip).Z (D tip).Z₁ (sideSign tip))
    (hZ : ∀ tip, (E tip).chart.Z=(D tip).Z)
    (hTip : ∀ tip, (E tip).chart.tip=cartPoint a (if tip then b else -b))
    (hRad : ∀ tip, (E tip).ρ=ρ)
    (hρb : ρ<b) (hdhi : 0<dhi true) (hρR : 2*ρ≤Q.R) (hρS : Q.U*(2*ρ)≤Q.S)
    (hKsmall : Q.K*(2*ρ)≤Q.V⁻¹/8)
    (hEven : ∀ t∈Ioo (-b) b, χ (-t)=χ t)
    (hSingle : ∀ tip : Bool, ∃ v : ℂ, curvedCut b χ ∩
      {z : ℂ | ‖z-cartPoint a (if tip then b else -b)‖=ρ}={v})
    (hAxis : ∀ tip t, t∈Icc 0 Q.S → (D tip).Z (-(t:ℂ))∈curvedCut b χ)
    (hρ : 0<ρ) (hSmall : 2*Q.c₁≤Q.C₁)
    (hSeam : d8ActualStoppedLensSeam E Q false≤d8ActualStoppedLensSeam E Q true)
    {y : ℝ} (hy : y∈Ioo (-b) b)
    (hYL : y≠d8ActualStoppedLensSeam E Q false) (hYU : y≠d8ActualStoppedLensSeam E Q true) :
    let ε := (mellinW q (Real.pi*Real.exp (4*τ)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let ell := upperVerticalGConstant a u h R lam ε
    let w := cartPoint (χ y) y
    let G := d8ActualStoppedLensMiddleAbscissa E Q ρ χ
    let H := d8ActualStoppedH E Q F q p a b u h R lam d ε ρ χ c ell
    dTube=d → 128≤d*a → 2/R=1+ε*(Real.log u+1-(9/4-2*Real.log 2)) →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c) (scaledMellinWeight q τ d)) →
    (∀ tip, ‖w-(E tip).chart.tip‖≠ (E tip).ρ) →
    (y∈Ioo (d8ActualStoppedLensSeam E Q false) (d8ActualStoppedLensSeam E Q true) →
      ContinuousAt (G false) y ∧ ContinuousAt (G true) y ∧ G false y<χ y ∧ χ y<G true y) →
    ∃ v : Fin 2 → ℂ, Tendsto (fun z => (H z).ofLp) (𝓝[betweenCuts a b χ] w) (𝓝 v) ∧
      Tendsto (fun z => (H z).ofLp) (𝓝[rightPatch a b χ] w) (𝓝 v) := by
  intro ε d ell w G H hdEq hClear hR hDensity hDisk hMiddle
  have hSep : 2*b≤‖(E true).chart.tip-(E false).chart.tip‖ := by
    have ht : (E true).chart.tip=cartPoint a b := hTip true
    have hf : (E false).chart.tip=cartPoint a (-b) := hTip false
    rw [ht,hf]
    have he : (cartPoint a b-cartPoint a (-b)).im=2*b := by
      simp only [Complex.sub_im,cartPoint_im]
      ring
    rw [←he]
    exact (le_abs_self _).trans (Complex.abs_im_le_norm _)
  have hDisjoint : ¬ (‖w-(E true).chart.tip‖<(E true).ρ ∧
      ‖w-(E false).chart.tip‖<(E false).ρ) := by
    rintro ⟨hU,hL⟩
    rw [hRad] at hU hL
    have hTri := norm_sub_le ((E true).chart.tip-w) ((E false).chart.tip-w)
    have he : ((E true).chart.tip-w)-((E false).chart.tip-w) =
        (E true).chart.tip-(E false).chart.tip := by ring
    rw [he,norm_sub_rev (E true).chart.tip w,norm_sub_rev (E false).chart.tip w] at hTri
    linarith only [hTri,hSep,hU,hL,hρb]
  by_cases hU : ‖w-(E true).chart.tip‖<(E true).ρ
  · have hL : (E false).ρ<‖w-(E false).chart.tip‖ :=
      lt_of_le_of_ne (le_of_not_gt (fun h => hDisjoint ⟨hU,h⟩)) (hDisk false).symm
    exact actual_stopped_H_upper_inside_disk_K_common_ordinary hq τ hX c HS
      hu hh hb ha hb₂ hDegree hRight hy E Q F (D true) (C true) (hAxis true) (hSingle true)
      hχm hDeriv hDerivCont hSecond (hTip true) (hRad true) hρ hdhi hρR hρS hKsmall
      hdEq hClear hR hU hL hDensity
  by_cases hL : ‖w-(E false).chart.tip‖<(E false).ρ
  · have hU' : (E true).ρ<‖w-(E true).chart.tip‖ :=
      lt_of_le_of_ne (le_of_not_gt hU) (hDisk true).symm
    exact actual_stopped_H_lower_inside_disk_K_common_ordinary hq τ hX c HS
      hu hh hb ha hb₂ hDegree hRight hEven hy E Q F D C hAxis hSingle hχm hDeriv hDerivCont hSecond
      (hTip false) (hRad false) hρ hdhi hρR hρS hKsmall hdEq hClear hR hL hU' hDensity
  have hOut (tip : Bool) : (E tip).ρ<‖w-(E tip).chart.tip‖ := by
    cases tip
    · exact lt_of_le_of_ne (le_of_not_gt hL) (hDisk false).symm
    · exact lt_of_le_of_ne (le_of_not_gt hU) (hDisk true).symm
  let liftD (tip : Bool) (A : ℂ) (hA : A=cartPoint a (if tip then b else -b)) :
      PhysicalEndpointInverseCertificate A (Lchart tip) Q.R Q.S (dlo tip) (dhi tip) Q.K :=
    hA.symm ▸ D tip
  let D' (tip : Bool) := liftD tip (E tip).chart.tip (hTip tip)
  have hLift (tip : Bool) (A : ℂ) (hA : A=cartPoint a (if tip then b else -b)) :
      (liftD tip A hA).Z=(D tip).Z ∧ (liftD tip A hA).Z₁=(D tip).Z₁ := by
    subst A
    exact ⟨rfl,rfl⟩
  have hz (tip : Bool) := hLift tip (E tip).chart.tip (hTip tip)
  have C' (tip : Bool) :
      Chart Q (E tip).chart.tip (F tip) (F₁ tip) (F₂ tip) (D' tip).Z (D' tip).Z₁ (sideSign tip) := by
    change Chart Q (E tip).chart.tip (F tip) (F₁ tip) (F₂ tip)
      (liftD tip (E tip).chart.tip (hTip tip)).Z (liftD tip (E tip).chart.tip (hTip tip)).Z₁ (sideSign tip)
    rw [(hz tip).1,(hz tip).2,hTip tip]
    exact C tip
  have hZ' (tip : Bool) : (E tip).chart.Z=(D' tip).Z :=
    (hZ tip).trans (hz tip).1.symm
  have hT (tip : Bool) : ((E tip).chart.tip).im=sideSign tip*b := by
    rw [hTip tip,cartPoint_im]
    cases tip <;> simp [sideSign]
  have hA (tip : Bool) (t : ℝ) (ht : t∈Icc 0 Q.S) :
      (D' tip).Z (-(t:ℂ))∈curvedCut b χ := by
    change (liftD tip (E tip).chart.tip (hTip tip)).Z (-(t:ℂ))∈_
    rw [(hz tip).1]
    exact hAxis tip t ht
  exact actual_stopped_H_exterior_K_regular_ordinary_common_banks E Q F F₁ F₂ Lchart
    hq τ hX c HS hu hh hb ha hb₂ hDegree hRight hχm hχ hEnds hDeriv hDerivCont hSecond
    D' C' hZ' hT hA hρ hSmall hSeam hy hYL hYU hdEq hClear hR hDensity hOut hMiddle


/-! Local-cut continuity variant. The old global-measurability API above is unchanged. -/

set_option maxHeartbeats 4500000 in
/-- At every actual regular old-cut section, choose the correct
physical bank proof from strict disk incidence. The two disks
cannot both contain the point, and circle equality is a deleted
event. All three branches have the same literal stopped H. -/
theorem actual_stopped_H_regular_old_K_common_ordinary_banks_of_local_continuity
    (E : Bool→CauchyLensEndpointAssemblyData) (Q : Scales)
    (F F₁ F₂ Lchart : Bool→ℂ→ℂ)
    {q p : ℕ} (hq : 0<q) (τ : ℝ) (hX : 0<Real.pi*Real.exp (4*τ))
    (c : Fin p→ℂ) {a b u h R lam dTube Xr L η B Gcap ρ : ℝ}
    {χ χ'' : ℝ→ℝ}
    {U V W : Set ℂ}
    (HS : SzegoLocalTubeData a b Xr L η B Gcap χ (deriv χ) (weightLog dTube) U V W)
    (hu : 0<u) (hh : 0<h) (hb : 0<b)
    (ha : a=u-h) (hb₂ : b^2=4*u*h) (hDegree : (q:ℝ)*lam=(p:ℝ))
    (hRight : ∀ s∈Ioo (-b) b, a<χ s)
    (hχ : ContinuousOn χ (Icc (-b) b))
    (hEnds : χ (-b)=a ∧ χ b=a)
    (hDeriv : ∀ y∈Ioo (-b) b, HasDerivAt χ (deriv χ y) y)
    (hDerivCont : ContinuousOn (deriv χ) (Ioo (-b) b))
    (hSecond : ∀ y∈Ioo (-b) b, HasDerivAt (deriv χ) (χ'' y) y)
    {dlo dhi : Bool→ℝ}
    (D : ∀ tip, PhysicalEndpointInverseCertificate (cartPoint a (if tip then b else -b)) (Lchart tip)
      Q.R Q.S (dlo tip) (dhi tip) Q.K)
    (C : ∀ tip, Chart Q (cartPoint a (if tip then b else -b)) (F tip) (F₁ tip) (F₂ tip)
      (D tip).Z (D tip).Z₁ (sideSign tip))
    (hZ : ∀ tip, (E tip).chart.Z=(D tip).Z)
    (hTip : ∀ tip, (E tip).chart.tip=cartPoint a (if tip then b else -b))
    (hRad : ∀ tip, (E tip).ρ=ρ)
    (hρb : ρ<b) (hdhi : 0<dhi true) (hρR : 2*ρ≤Q.R) (hρS : Q.U*(2*ρ)≤Q.S)
    (hKsmall : Q.K*(2*ρ)≤Q.V⁻¹/8)
    (hEven : ∀ t∈Ioo (-b) b, χ (-t)=χ t)
    (hSingle : ∀ tip : Bool, ∃ v : ℂ, curvedCut b χ ∩
      {z : ℂ | ‖z-cartPoint a (if tip then b else -b)‖=ρ}={v})
    (hAxis : ∀ tip t, t∈Icc 0 Q.S → (D tip).Z (-(t:ℂ))∈curvedCut b χ)
    (hρ : 0<ρ) (hSmall : 2*Q.c₁≤Q.C₁)
    (hSeam : d8ActualStoppedLensSeam E Q false≤d8ActualStoppedLensSeam E Q true)
    {y : ℝ} (hy : y∈Ioo (-b) b)
    (hYL : y≠d8ActualStoppedLensSeam E Q false) (hYU : y≠d8ActualStoppedLensSeam E Q true) :
    let ε := (mellinW q (Real.pi*Real.exp (4*τ)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let ell := upperVerticalGConstant a u h R lam ε
    let w := cartPoint (χ y) y
    let G := d8ActualStoppedLensMiddleAbscissa E Q ρ χ
    let H := d8ActualStoppedH E Q F q p a b u h R lam d ε ρ χ c ell
    dTube=d → 128≤d*a → 2/R=1+ε*(Real.log u+1-(9/4-2*Real.log 2)) →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c) (scaledMellinWeight q τ d)) →
    (∀ tip, ‖w-(E tip).chart.tip‖≠ (E tip).ρ) →
    (y∈Ioo (d8ActualStoppedLensSeam E Q false) (d8ActualStoppedLensSeam E Q true) →
      ContinuousAt (G false) y ∧ ContinuousAt (G true) y ∧ G false y<χ y ∧ χ y<G true y) →
    ∃ v : Fin 2 → ℂ, Tendsto (fun z => (H z).ofLp) (𝓝[betweenCuts a b χ] w) (𝓝 v) ∧
      Tendsto (fun z => (H z).ofLp) (𝓝[rightPatch a b χ] w) (𝓝 v) := by
  intro ε d ell w G H hdEq hClear hR hDensity hDisk hMiddle
  have hSep : 2*b≤‖(E true).chart.tip-(E false).chart.tip‖ := by
    have ht : (E true).chart.tip=cartPoint a b := hTip true
    have hf : (E false).chart.tip=cartPoint a (-b) := hTip false
    rw [ht,hf]
    have he : (cartPoint a b-cartPoint a (-b)).im=2*b := by
      simp only [Complex.sub_im,cartPoint_im]
      ring
    rw [←he]
    exact (le_abs_self _).trans (Complex.abs_im_le_norm _)
  have hDisjoint : ¬ (‖w-(E true).chart.tip‖<(E true).ρ ∧
      ‖w-(E false).chart.tip‖<(E false).ρ) := by
    rintro ⟨hU,hL⟩
    rw [hRad] at hU hL
    have hTri := norm_sub_le ((E true).chart.tip-w) ((E false).chart.tip-w)
    have he : ((E true).chart.tip-w)-((E false).chart.tip-w) =
        (E true).chart.tip-(E false).chart.tip := by ring
    rw [he,norm_sub_rev (E true).chart.tip w,norm_sub_rev (E false).chart.tip w] at hTri
    linarith only [hTri,hSep,hU,hL,hρb]
  by_cases hU : ‖w-(E true).chart.tip‖<(E true).ρ
  · have hL : (E false).ρ<‖w-(E false).chart.tip‖ :=
      lt_of_le_of_ne (le_of_not_gt (fun h => hDisjoint ⟨hU,h⟩)) (hDisk false).symm
    exact actual_stopped_H_upper_inside_disk_K_common_ordinary_of_local_continuity hq τ hX c HS
      hu hh hb ha hb₂ hDegree hRight hy E Q F (D true) (C true) (hAxis true) (hSingle true)
      hDeriv hDerivCont hSecond (hTip true) (hRad true) hρ hdhi hρR hρS hKsmall
      hdEq hClear hR hU hL hDensity
  by_cases hL : ‖w-(E false).chart.tip‖<(E false).ρ
  · have hU' : (E true).ρ<‖w-(E true).chart.tip‖ :=
      lt_of_le_of_ne (le_of_not_gt hU) (hDisk true).symm
    exact actual_stopped_H_lower_inside_disk_K_common_ordinary_of_local_continuity hq τ hX c HS
      hu hh hb ha hb₂ hDegree hRight hEven hy E Q F D C hAxis hSingle hDeriv hDerivCont hSecond
      (hTip false) (hRad false) hρ hdhi hρR hρS hKsmall hdEq hClear hR hL hU' hDensity
  have hOut (tip : Bool) : (E tip).ρ<‖w-(E tip).chart.tip‖ := by
    cases tip
    · exact lt_of_le_of_ne (le_of_not_gt hL) (hDisk false).symm
    · exact lt_of_le_of_ne (le_of_not_gt hU) (hDisk true).symm
  let liftD (tip : Bool) (A : ℂ) (hA : A=cartPoint a (if tip then b else -b)) :
      PhysicalEndpointInverseCertificate A (Lchart tip) Q.R Q.S (dlo tip) (dhi tip) Q.K :=
    hA.symm ▸ D tip
  let D' (tip : Bool) := liftD tip (E tip).chart.tip (hTip tip)
  have hLift (tip : Bool) (A : ℂ) (hA : A=cartPoint a (if tip then b else -b)) :
      (liftD tip A hA).Z=(D tip).Z ∧ (liftD tip A hA).Z₁=(D tip).Z₁ := by
    subst A
    exact ⟨rfl,rfl⟩
  have hz (tip : Bool) := hLift tip (E tip).chart.tip (hTip tip)
  have C' (tip : Bool) :
      Chart Q (E tip).chart.tip (F tip) (F₁ tip) (F₂ tip) (D' tip).Z (D' tip).Z₁ (sideSign tip) := by
    change Chart Q (E tip).chart.tip (F tip) (F₁ tip) (F₂ tip)
      (liftD tip (E tip).chart.tip (hTip tip)).Z (liftD tip (E tip).chart.tip (hTip tip)).Z₁ (sideSign tip)
    rw [(hz tip).1,(hz tip).2,hTip tip]
    exact C tip
  have hZ' (tip : Bool) : (E tip).chart.Z=(D' tip).Z :=
    (hZ tip).trans (hz tip).1.symm
  have hT (tip : Bool) : ((E tip).chart.tip).im=sideSign tip*b := by
    rw [hTip tip,cartPoint_im]
    cases tip <;> simp [sideSign]
  have hA (tip : Bool) (t : ℝ) (ht : t∈Icc 0 Q.S) :
      (D' tip).Z (-(t:ℂ))∈curvedCut b χ := by
    change (liftD tip (E tip).chart.tip (hTip tip)).Z (-(t:ℂ))∈_
    rw [(hz tip).1]
    exact hAxis tip t ht
  exact actual_stopped_H_exterior_K_regular_ordinary_common_banks_of_local_continuity E Q F F₁ F₂ Lchart
    hq τ hX c HS hu hh hb ha hb₂ hDegree hRight hχ hEnds hDeriv hDerivCont hSecond
    D' C' hZ' hT hA hρ hSmall hSeam hy hYL hYU hdEq hClear hR hDensity hOut hMiddle

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_stopped_H_regular_old_K_common_ordinary_banks

#print axioms Nuttall.DeficitI.actual_stopped_H_regular_old_K_common_ordinary_banks_of_local_continuity
