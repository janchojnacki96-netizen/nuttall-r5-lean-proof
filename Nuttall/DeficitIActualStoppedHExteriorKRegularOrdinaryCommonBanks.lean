import Nuttall.DeficitIActualEndpointKAxisAdmissionOfStrictStopHeight
import Nuttall.DeficitIActualStoppedEndpointKOrdinaryRawLabels
import Nuttall.DeficitIActualKExteriorCommonOrdinaryH
import Nuttall.DeficitIPhysicalHomogeneousY2RegularCutOrdinary

namespace Nuttall.DeficitI
open Complex Set Filter Metric MeasureTheory CurvedRoot CurvedQuarterRoot TruncatedDeformation
  LensCommonCollar LensHorizontalOverlap LensPhysicalOrientation SzegoLocalTubeBound
  OuterLog LowerEndpointGraph PhysicalPhaseAdapter HomogeneousRow
open scoped Topology Matrix
noncomputable section

set_option maxHeartbeats 5000000 in
/-- For old K strictly exterior to both true disks, the actual
stopped row has one ordinary common value on its two original sides.
Strict endpoint windows use the physical negative axis and exact
angular labels; the middle uses its genuine left and right rail.
Neither seam height itself nor circle contacts are included. -/
theorem actual_stopped_H_exterior_K_regular_ordinary_common_banks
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
    (D : ∀ tip, PhysicalEndpointInverseCertificate (E tip).chart.tip (Lchart tip) Q.R Q.S (dlo tip) (dhi tip) Q.K)
    (C : ∀ tip, Chart Q (E tip).chart.tip (F tip) (F₁ tip) (F₂ tip) (D tip).Z (D tip).Z₁ (sideSign tip))
    (hZ : ∀ tip, (E tip).chart.Z=(D tip).Z)
    (hTip : ∀ tip, ((E tip).chart.tip).im=sideSign tip*b)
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
    (∀ tip, (E tip).ρ<‖w-(E tip).chart.tip‖) →
    (y∈Ioo (d8ActualStoppedLensSeam E Q false) (d8ActualStoppedLensSeam E Q true) →
      ContinuousAt (G false) y ∧ ContinuousAt (G true) y ∧ G false y<χ y ∧ χ y<G true y) →
    ∃ v : Fin 2 → ℂ, Tendsto (fun z => (H z).ofLp) (𝓝[betweenCuts a b χ] w) (𝓝 v) ∧
      Tendsto (fun z => (H z).ofLp) (𝓝[rightPatch a b χ] w) (𝓝 v) := by
  intro ε d ell w G H hdEq hClear hR hDensity hDisk hMiddle
  let west := 𝓝[betweenCuts a b χ] w
  let east := 𝓝[rightPatch a b χ] w
  let Raw := d8ActualMellinLipRawRow q p a b u h R lam d ε χ c ell
  have hχy : ContinuousAt χ y :=
    (hχ y (Ioo_subset_Icc_self hy)).continuousAt (Icc_mem_nhds hy.1 hy.2)
  have endpoint (tip : Bool) (hh : if tip then d8ActualStoppedLensSeam E Q true < y
      else y < d8ActualStoppedLensSeam E Q false) :
      (H =ᶠ[west] Raw (some true)) ∧ (H =ᶠ[east] Raw (some false)) := by
    obtain ⟨t,ht,hAst,hBall,hNear⟩ := actual_endpoint_K_axis_admission_of_strict_stop_height
      E Q F F₁ F₂ tip (D tip) (C tip) (hZ tip) (hTip tip) (hAxis tip) hy hh
    exact actual_stopped_endpoint_K_ordinary_raw_labels E Q F q p a b u h R lam d ε ρ χ c ell
      tip (C tip) ht.1 ht.2 hρ hSmall hχy hAst hBall hNear hSeam hDisk
      (by simpa only [w,cartPoint_im] using hh)
  have hLabels : (H =ᶠ[west] Raw (some true)) ∧ (H =ᶠ[east] Raw (some false)) := by
    by_cases hYL' : y<d8ActualStoppedLensSeam E Q false
    · exact endpoint false hYL'
    by_cases hYU' : d8ActualStoppedLensSeam E Q true<y
    · exact endpoint true hYU'
    have hMid : y∈Ioo (d8ActualStoppedLensSeam E Q false) (d8ActualStoppedLensSeam E Q true) :=
      ⟨lt_of_le_of_ne (le_of_not_gt hYL') hYL.symm,lt_of_le_of_ne (le_of_not_gt hYU') hYU⟩
    obtain ⟨hLG,hRG,hLl,hRl⟩ := hMiddle hMid
    have hI : Tendsto Complex.im (𝓝 w) (𝓝 y) := by
      simpa only [w,cartPoint_im] using (Complex.continuous_im.continuousAt.tendsto :
        Tendsto Complex.im (𝓝 w) (𝓝 w.im))
    have hP : Tendsto Complex.re (𝓝 w) (𝓝 (χ y)) := by
      simpa only [w,cartPoint_re] using (Complex.continuous_re.continuousAt.tendsto :
        Tendsto Complex.re (𝓝 w) (𝓝 w.re))
    have hG₀ := (hLG.tendsto.comp hI).eventually_lt hP hLl
    have hG₁ := hP.eventually_lt (hRG.tendsto.comp hI) hRl
    have hY' := hI.eventually (Ioo_mem_nhds hMid.1 hMid.2)
    have hDisk' (tip : Bool) : ∀ᶠ z : ℂ in 𝓝 w, (E tip).ρ < ‖z-(E tip).chart.tip‖ :=
      ((continuous_id.sub continuous_const).norm.continuousAt.tendsto).eventually (Ioi_mem_nhds (hDisk tip))
    have hActual : ∀ᶠ z in 𝓝 w, H z=Raw (openedGraphLipRegion (G false) (G true) χ z) z := by
      filter_upwards [hY',hDisk' false,hDisk' true] with z hz h₀ h₁
      have hD (tip : Bool) : (E tip).ρ ≤ ‖z-(E tip).chart.tip‖ := by
        cases tip
        · exact h₀.le
        · exact h₁.le
      have hEq := d8ActualStoppedH_outer E Q F q p a b u h R lam d ε ρ χ c ell hD
      rw [d8ActualStoppedOuterLensLabel_middle E Q F ρ χ (Ioo_subset_Icc_self hz)] at hEq
      exact hEq
    constructor
    · filter_upwards [hActual.filter_mono (show west≤𝓝 w from nhdsWithin_le_nhds),
        hG₀.filter_mono (show west≤𝓝 w from nhdsWithin_le_nhds),
        hG₁.filter_mono (show west≤𝓝 w from nhdsWithin_le_nhds),
        (self_mem_nhdsWithin : ∀ᶠ z in west, z∈betweenCuts a b χ)] with z hA hL hR hs
      change G false z.im<z.re at hL
      change z.re<G true z.im at hR
      simp only [openedGraphLipRegion,if_neg (not_or.mpr ⟨not_lt_of_gt hL,not_lt_of_gt hR⟩),
        if_pos hs.2.2] at hA
      exact hA
    · filter_upwards [hActual.filter_mono (show east≤𝓝 w from nhdsWithin_le_nhds),
        hG₀.filter_mono (show east≤𝓝 w from nhdsWithin_le_nhds),
        hG₁.filter_mono (show east≤𝓝 w from nhdsWithin_le_nhds),
        (self_mem_nhdsWithin : ∀ᶠ z in east, z∈rightPatch a b χ)] with z hA hL hR hs
      change G false z.im<z.re at hL
      change z.re<G true z.im at hR
      simp only [openedGraphLipRegion,if_neg (not_or.mpr ⟨not_lt_of_gt hL,not_lt_of_gt hR⟩),
        if_neg (not_lt_of_gt hs.2.2),if_pos hs.2.2] at hA
      exact hA
  have hd : 0<d := by
    have hqR : 0<(q:ℝ) := by exact_mod_cast hq
    exact mul_pos (mul_pos (by norm_num) hqR) (inv_pos.mpr (mellinW_spec hq hX).1)
  have hStrict : 128<d*χ y := hClear.trans_lt (mul_lt_mul_of_pos_left (hRight y hy) hd)
  obtain ⟨T,hTW,hTE⟩ := physical_homogeneousY₂_regular_cut_ordinary_limits
    hq c τ hX hb hy hχm hχ hEnds hDeriv hDerivCont hSecond hStrict hDensity
  obtain ⟨v,hW,hE⟩ := (actual_K_exterior_and_raw_ordinary_banks hq τ hX c HS hu hh hb
    ha hb₂ hDegree hRight hy T hdEq hClear hR hTW hTE).1
  refine ⟨v,?_,?_⟩
  · change Tendsto (fun z => (H z).ofLp) west (𝓝 v)
    refine hW.congr' ?_
    change ∀ᶠ z in west, (Raw (some true) z).ofLp = (H z).ofLp
    filter_upwards [hLabels.1] with z hz
    exact congrArg (fun x : D8Row => x.ofLp) hz.symm
  · change Tendsto (fun z => (H z).ofLp) east (𝓝 v)
    refine hE.congr' ?_
    change ∀ᶠ z in east, (Raw (some false) z).ofLp = (H z).ofLp
    filter_upwards [hLabels.2] with z hz
    exact congrArg (fun x : D8Row => x.ofLp) hz.symm


/-! Local-cut continuity variant. The old global-measurability API above is unchanged. -/

set_option maxHeartbeats 5000000 in
/-- For old K strictly exterior to both true disks, the actual
stopped row has one ordinary common value on its two original sides.
Strict endpoint windows use the physical negative axis and exact
angular labels; the middle uses its genuine left and right rail.
Neither seam height itself nor circle contacts are included. -/
theorem actual_stopped_H_exterior_K_regular_ordinary_common_banks_of_local_continuity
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
    (D : ∀ tip, PhysicalEndpointInverseCertificate (E tip).chart.tip (Lchart tip) Q.R Q.S (dlo tip) (dhi tip) Q.K)
    (C : ∀ tip, Chart Q (E tip).chart.tip (F tip) (F₁ tip) (F₂ tip) (D tip).Z (D tip).Z₁ (sideSign tip))
    (hZ : ∀ tip, (E tip).chart.Z=(D tip).Z)
    (hTip : ∀ tip, ((E tip).chart.tip).im=sideSign tip*b)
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
    (∀ tip, (E tip).ρ<‖w-(E tip).chart.tip‖) →
    (y∈Ioo (d8ActualStoppedLensSeam E Q false) (d8ActualStoppedLensSeam E Q true) →
      ContinuousAt (G false) y ∧ ContinuousAt (G true) y ∧ G false y<χ y ∧ χ y<G true y) →
    ∃ v : Fin 2 → ℂ, Tendsto (fun z => (H z).ofLp) (𝓝[betweenCuts a b χ] w) (𝓝 v) ∧
      Tendsto (fun z => (H z).ofLp) (𝓝[rightPatch a b χ] w) (𝓝 v) := by
  intro ε d ell w G H hdEq hClear hR hDensity hDisk hMiddle
  let west := 𝓝[betweenCuts a b χ] w
  let east := 𝓝[rightPatch a b χ] w
  let Raw := d8ActualMellinLipRawRow q p a b u h R lam d ε χ c ell
  have hχy : ContinuousAt χ y :=
    (hχ y (Ioo_subset_Icc_self hy)).continuousAt (Icc_mem_nhds hy.1 hy.2)
  have endpoint (tip : Bool) (hh : if tip then d8ActualStoppedLensSeam E Q true < y
      else y < d8ActualStoppedLensSeam E Q false) :
      (H =ᶠ[west] Raw (some true)) ∧ (H =ᶠ[east] Raw (some false)) := by
    obtain ⟨t,ht,hAst,hBall,hNear⟩ := actual_endpoint_K_axis_admission_of_strict_stop_height
      E Q F F₁ F₂ tip (D tip) (C tip) (hZ tip) (hTip tip) (hAxis tip) hy hh
    exact actual_stopped_endpoint_K_ordinary_raw_labels E Q F q p a b u h R lam d ε ρ χ c ell
      tip (C tip) ht.1 ht.2 hρ hSmall hχy hAst hBall hNear hSeam hDisk
      (by simpa only [w,cartPoint_im] using hh)
  have hLabels : (H =ᶠ[west] Raw (some true)) ∧ (H =ᶠ[east] Raw (some false)) := by
    by_cases hYL' : y<d8ActualStoppedLensSeam E Q false
    · exact endpoint false hYL'
    by_cases hYU' : d8ActualStoppedLensSeam E Q true<y
    · exact endpoint true hYU'
    have hMid : y∈Ioo (d8ActualStoppedLensSeam E Q false) (d8ActualStoppedLensSeam E Q true) :=
      ⟨lt_of_le_of_ne (le_of_not_gt hYL') hYL.symm,lt_of_le_of_ne (le_of_not_gt hYU') hYU⟩
    obtain ⟨hLG,hRG,hLl,hRl⟩ := hMiddle hMid
    have hI : Tendsto Complex.im (𝓝 w) (𝓝 y) := by
      simpa only [w,cartPoint_im] using (Complex.continuous_im.continuousAt.tendsto :
        Tendsto Complex.im (𝓝 w) (𝓝 w.im))
    have hP : Tendsto Complex.re (𝓝 w) (𝓝 (χ y)) := by
      simpa only [w,cartPoint_re] using (Complex.continuous_re.continuousAt.tendsto :
        Tendsto Complex.re (𝓝 w) (𝓝 w.re))
    have hG₀ := (hLG.tendsto.comp hI).eventually_lt hP hLl
    have hG₁ := hP.eventually_lt (hRG.tendsto.comp hI) hRl
    have hY' := hI.eventually (Ioo_mem_nhds hMid.1 hMid.2)
    have hDisk' (tip : Bool) : ∀ᶠ z : ℂ in 𝓝 w, (E tip).ρ < ‖z-(E tip).chart.tip‖ :=
      ((continuous_id.sub continuous_const).norm.continuousAt.tendsto).eventually (Ioi_mem_nhds (hDisk tip))
    have hActual : ∀ᶠ z in 𝓝 w, H z=Raw (openedGraphLipRegion (G false) (G true) χ z) z := by
      filter_upwards [hY',hDisk' false,hDisk' true] with z hz h₀ h₁
      have hD (tip : Bool) : (E tip).ρ ≤ ‖z-(E tip).chart.tip‖ := by
        cases tip
        · exact h₀.le
        · exact h₁.le
      have hEq := d8ActualStoppedH_outer E Q F q p a b u h R lam d ε ρ χ c ell hD
      rw [d8ActualStoppedOuterLensLabel_middle E Q F ρ χ (Ioo_subset_Icc_self hz)] at hEq
      exact hEq
    constructor
    · filter_upwards [hActual.filter_mono (show west≤𝓝 w from nhdsWithin_le_nhds),
        hG₀.filter_mono (show west≤𝓝 w from nhdsWithin_le_nhds),
        hG₁.filter_mono (show west≤𝓝 w from nhdsWithin_le_nhds),
        (self_mem_nhdsWithin : ∀ᶠ z in west, z∈betweenCuts a b χ)] with z hA hL hR hs
      change G false z.im<z.re at hL
      change z.re<G true z.im at hR
      simp only [openedGraphLipRegion,if_neg (not_or.mpr ⟨not_lt_of_gt hL,not_lt_of_gt hR⟩),
        if_pos hs.2.2] at hA
      exact hA
    · filter_upwards [hActual.filter_mono (show east≤𝓝 w from nhdsWithin_le_nhds),
        hG₀.filter_mono (show east≤𝓝 w from nhdsWithin_le_nhds),
        hG₁.filter_mono (show east≤𝓝 w from nhdsWithin_le_nhds),
        (self_mem_nhdsWithin : ∀ᶠ z in east, z∈rightPatch a b χ)] with z hA hL hR hs
      change G false z.im<z.re at hL
      change z.re<G true z.im at hR
      simp only [openedGraphLipRegion,if_neg (not_or.mpr ⟨not_lt_of_gt hL,not_lt_of_gt hR⟩),
        if_neg (not_lt_of_gt hs.2.2),if_pos hs.2.2] at hA
      exact hA
  have hd : 0<d := by
    have hqR : 0<(q:ℝ) := by exact_mod_cast hq
    exact mul_pos (mul_pos (by norm_num) hqR) (inv_pos.mpr (mellinW_spec hq hX).1)
  have hStrict : 128<d*χ y := hClear.trans_lt (mul_lt_mul_of_pos_left (hRight y hy) hd)
  obtain ⟨T,hTW,hTE⟩ := physical_homogeneousY₂_regular_cut_ordinary_limits_of_local_continuity
    hq c τ hX hb hy hχ hEnds hDeriv hDerivCont hSecond hStrict hDensity
  obtain ⟨v,hW,hE⟩ := (actual_K_exterior_and_raw_ordinary_banks hq τ hX c HS hu hh hb
    ha hb₂ hDegree hRight hy T hdEq hClear hR hTW hTE).1
  refine ⟨v,?_,?_⟩
  · change Tendsto (fun z => (H z).ofLp) west (𝓝 v)
    refine hW.congr' ?_
    change ∀ᶠ z in west, (Raw (some true) z).ofLp = (H z).ofLp
    filter_upwards [hLabels.1] with z hz
    exact congrArg (fun x : D8Row => x.ofLp) hz.symm
  · change Tendsto (fun z => (H z).ofLp) east (𝓝 v)
    refine hE.congr' ?_
    change ∀ᶠ z in east, (Raw (some false) z).ofLp = (H z).ofLp
    filter_upwards [hLabels.2] with z hz
    exact congrArg (fun x : D8Row => x.ofLp) hz.symm

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_stopped_H_exterior_K_regular_ordinary_common_banks

#print axioms Nuttall.DeficitI.actual_stopped_H_exterior_K_regular_ordinary_common_banks_of_local_continuity
