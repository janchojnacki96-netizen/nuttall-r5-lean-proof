import Nuttall.DeficitIActualStoppedAtlasNativeMiddleRows
import Nuttall.DeficitIActualStoppedRawOuterBankAllLabelsContinuous
import Nuttall.DeficitIActualStoppedClosedLipMellinClearance

namespace Nuttall.DeficitI
open Complex Set Filter Metric MeasureTheory TruncatedDeformation HomogeneousRow
  LensCommonCollar LensHorizontalOverlap LensPhysicalOrientation
  CurvedRoot OuterLog LowerEndpointGraph PhysicalPhaseAdapter PhysicalCutClearance
  SzegoLocalTubeBound SzegoPhysicalTube
open scoped Topology Matrix
noncomputable section

set_option maxHeartbeats 3400000 in
/-- The original same-W middle/splice row supplies both ordinary
banks on the sorted physical side filters, without any assumed
pointwise equality of that row with the joined rail. -/
theorem actual_stopped_native_middle_sorted_ordinary_banks_of_physical_data
    (E : Bool→CauchyLensEndpointAssemblyData) (Q : Scales) (F : Bool→ℂ→ℂ)
    (M : Bool→D8StoppedLipParent→CauchyAnalyticSource) (R : D8StoppedArcRefinement M)
    (j : D8StoppedArcIndex E M R) (right : Bool) (splice : Option Bool)
    (hParent : j.1=Sum.inr (right,Sum.inr splice))
    {ρ stopL stopU : ℝ} {χ gL gc gU : ℝ→ℝ} {lL rL u₀ u₁ : ℝ}
    (N : D8StoppedLipLabelCarriers (M right) (E false).chart.Z (E true).chart.Z ρ Q.c₁ Q.C₁
      stopL stopU (endpointLensUpper false right) (endpointLensUpper true right) gL gc gU lL rL u₀ u₁)
    (G : D8LipMiddleData gL gc gU lL rL u₀ u₁)
    (hGraph : d8LipMiddleAbscissa rL u₀ gL gc gU =
      d8ActualStoppedLensMiddleAbscissa E Q ρ χ right)
    (X : ℝ→ℝ) {lo hi : ℝ}
    (hRow : ∀ t∈Ioo lo hi, cartPoint (X t) t∈
      (CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E M R) j).closedSource)
    {q p : ℕ} (hq : 0<q) (coef : Fin p→ℂ) (τ : ℝ) (hX : 0<Real.pi*Real.exp (4*τ))
    {a b u h R₀ lam dTube δ Kmax MTube Xr L η B Gcap : ℝ} (ell : ℂ)
    (hu : 0<u) (hh : 0<h) (hb : 0<b) (hρ : 0≤ρ)
    (ha : a=u-h) (hb₂ : b^2=4*u*h) (hDegree : (q:ℝ)*lam=(p:ℝ))
    (hχ : ContinuousOn χ (Icc (-b) b)) (hEnds : χ (-b)=a ∧ χ b=a)
    (hRight : ∀ y∈Ioo (-b) b, a<χ y)
    (HT : PhysicalCutTubeClearance a δ Kmax dTube ρ MTube 128 (curvedCut b χ))
    {U V W : Set ℂ}
    (HS : SzegoLocalTubeData a b Xr L η B Gcap χ (deriv χ) (weightLog dTube) U V W)
    (htMiddle : ∀ z∈graphPoint (d8LipMiddleAbscissa rL u₀ gL gc gU) '' Icc lL u₁,
      z∈physicalCutTube (curvedCut b χ) (MTube*ρ))
    {y : ℝ} (hy : y∈Ioo lo hi)
    (hY : y∈Ioo (d8ActualStoppedLensSeam E Q false) (d8ActualStoppedLensSeam E Q true)) :
    let ε := (mellinW q (Real.pi*Real.exp (4*τ)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let w := cartPoint (X y) y
    let GG := d8ActualStoppedLensMiddleAbscissa E Q ρ χ
    let H := d8ActualStoppedH E Q F q p a b u h R₀ lam d ε ρ χ coef ell
    dTube=d → 128≤d*a →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial coef)
      (scaledMellinWeight q τ d)) →
    (∀ tip, (E tip).ρ<‖w-(E tip).chart.tip‖) →
    w∉curvedCut b χ → w∉range (physicalMomentPoint a b χ) →
    ContinuousAt (GG false) y → ContinuousAt (GG true) y → ContinuousAt χ y →
    GG false y<χ y → χ y<GG true y →
    ∀ k : Fin 2, ∃ vW vE : ℂ,
      Tendsto (fun z => (H z).ofLp k) (𝓝[{z : ℂ | z.re<X z.im}] w) (𝓝 vW) ∧
      Tendsto (fun z => (H z).ofLp k) (𝓝[{z : ℂ | X z.im<z.re}] w) (𝓝 vE) := by
  intro ε d w GG H hd hClear hDensity hDisk hCut hOff hC₀ hC₁ hCχ hL hR k
  have hMid := actual_stopped_atlas_native_middle_row_coordinate E Q M R j right splice
    hParent N G hGraph X hRow
  have hAt : w.re=GG right w.im := by
    simp only [w,cartPoint_re,cartPoint_im]
    exact (hMid y hy).2
  have hwT : w∈physicalCutTube (curvedCut b χ) (MTube*ρ) := by
    apply htMiddle
    refine ⟨y,(hMid y hy).1,?_⟩
    rw [hGraph]
    change ((d8ActualStoppedLensMiddleAbscissa E Q ρ χ right y : ℝ) : ℂ) + (y:ℂ)*I = w
    rw [← (hMid y hy).2]
    simp only [w,cartPoint] <;> ring
  have hC : 128≤d*w.re := by
    have hC₀ := (HT.tube_disk_pointwise w hwT w (mem_closedBall_self hρ)).1
    simpa only [hd,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using hC₀.le
  have hRaw := actual_stopped_raw_outer_bank_all_labels_continuousAt
    (u:=u) (h:=h) (R:=R₀) (lam:=lam) hq coef τ hX ell hu hh hb hρ ha hb₂ hDegree
    hχ hEnds hRight hCut hOff HT HS hd hClear hC hDensity
  obtain ⟨hW,hE⟩ := actual_stopped_H_middle_ordinary_graph_banks E Q F q p a b u h R₀ lam d ε ρ χ coef ell
    right (by simpa only [w,cartPoint_im] using hY) hDisk hAt
    (by simpa only [w,cartPoint_im] using hC₀) (by simpa only [w,cartPoint_im] using hC₁)
    (by simpa only [w,cartPoint_im] using hCχ)
    (by simpa only [w,cartPoint_im] using hL) (by simpa only [w,cartPoint_im] using hR)
    (fun j => ⟨hRaw _ j,hRaw _ j⟩) k
  have hT : Tendsto Complex.im (𝓝 w) (𝓝 y) := by
    simpa only [w,cartPoint_im] using (Complex.continuous_im.continuousAt.tendsto :
      Tendsto Complex.im (𝓝 w) (𝓝 w.im))
  have hN : ∀ᶠ z : ℂ in 𝓝 w, X z.im=GG right z.im :=
    (hT.eventually (Ioo_mem_nhds hy.1 hy.2)).mono (fun z hz => (hMid _ hz).2)
  have hW' : 𝓝[{z : ℂ | z.re<X z.im}] w ≤ 𝓝[{z : ℂ | z.re<GG right z.im}] w := by
    refine le_inf nhdsWithin_le_nhds ?_
    rw [Filter.le_principal_iff]
    filter_upwards [hN.filter_mono nhdsWithin_le_nhds,
      (self_mem_nhdsWithin : ∀ᶠ z : ℂ in 𝓝[{z : ℂ | z.re<X z.im}] w,z.re<X z.im)] with z hz hs
    change z.re<GG right z.im
    simpa only [hz] using hs
  have hE' : 𝓝[{z : ℂ | X z.im<z.re}] w ≤ 𝓝[{z : ℂ | GG right z.im<z.re}] w := by
    refine le_inf nhdsWithin_le_nhds ?_
    rw [Filter.le_principal_iff]
    filter_upwards [hN.filter_mono nhdsWithin_le_nhds,
      (self_mem_nhdsWithin : ∀ᶠ z : ℂ in 𝓝[{z : ℂ | X z.im<z.re}] w,X z.im<z.re)] with z hz hs
    change GG right z.im<z.re
    simpa only [hz] using hs
  exact ⟨_,_,hW.mono_left hW',hE.mono_left hE'⟩

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_stopped_native_middle_sorted_ordinary_banks_of_physical_data
