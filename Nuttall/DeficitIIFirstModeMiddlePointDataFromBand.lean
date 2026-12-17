import Nuttall.DeficitIIFirstModeMiddlePointNormalProbes
import Nuttall.DeficitIIFirstModeMiddleHeightInverseTrim
import Nuttall.DeficitIActualNativeShortCellHeightBandFragments

namespace Nuttall.DeficitII
open Complex Set Filter Nuttall.DeficitI TruncatedDeformation LensCommonCollar
open scoped Topology
noncomputable section
set_option autoImplicit false

/-- At the actual parameter of an active middle/splice child, the
band atlas selects the literal graph row. Strict height monotonicity
identifies the fragment inverse with that parameter, yielding the
point and tangent data for the exact normal bank calculations. -/
theorem firstMode_native_middle_point_data_of_band_rows
    (G : D10ActualStoppedContour)
    (right : Bool) (splice : Option Bool)
    (child : Fin (G.R right (Sum.inr splice)).cells.count)
    {g : ℝ → ℝ} {a b speed lo hi s : ℝ}
    (B : CauchyPhysicalGraphHeightBudget
      (G.R right (Sum.inr splice)).parentPoint g
      (G.R right (Sum.inr splice)).parentLength a b speed)
    {levels : Set ℝ} :
    let i : D8StoppedArcIndex G.E G.N G.R := ⟨Sum.inr (right,Sum.inr splice),child⟩
    let A := d10StoppedSource G.E G.N G.R i
    let y := (A.point s).im
    s∈Ioo 0 (G.R right (Sum.inr splice)).length →
    y∈Ioo lo hi →
    ∀ rows : D8HeightBandArcRows A.closedSource lo hi,
      D8NativeHeightBandFragments A levels rows →
      ∃ (j : Fin rows.count) (l r : ℝ),
        Icc l r ⊆ A.support ∧ l < r ∧ s∈Ioo l r ∧
        A.point s=cartPoint (rows.X j y) y ∧
        HasDerivAt A.point (A.tangent s) s ∧
        (A.tangent s).im≠0 ∧
        (A.tangent s).re=rows.X₁ j y*(A.tangent s).im ∧
        HasDerivAt (rows.X j) (rows.X₁ j y) y := by
  intro i A y hs hy rows frag
  let Rm := G.R right (Sum.inr splice)
  have hc : CauchyNativeParentArcCell A Rm.parentPoint Rm.parentTangent
      Rm.parentLength (Rm.start child) Rm.curvature Rm.length := Rm.chart child
  have hsSupp : s∈A.support := hc.support.symm ▸ Ioo_subset_Icc_self hs
  have hz : A.point s∈A.closedSource := subset_closure ⟨s,hsSupp,rfl⟩
  obtain ⟨j,_,_⟩ := rows.complete (A.point s) hz hy
  obtain ⟨l,r,inv,hSupp,hLR,_,_,_,_,hInv⟩ := frag j
  obtain ⟨ht,hY,hPt,hSlope,hVel,_⟩ := hInv y hy
  have hMono := native_height_child_strictMono B hc
  have he : inv y=s := hMono.injOn (hSupp (Ioo_subset_Icc_self ht)) hsSupp hY
  rw [he] at ht hPt hSlope hVel
  have hDeriv : HasDerivAt A.point (A.tangent s) s := by
    have H := hc.shortData.curveDeriv s (Ioo_subset_Icc_self hs)
    rw [show A.tangent s = Rm.parentTangent (Rm.start child+s) from hc.tangent hsSupp]

    apply H.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht
    exact hc.point (hc.support.symm ▸ Ioo_subset_Icc_self ht)
  refine ⟨j,l,r,hSupp,hLR,ht,hPt,hDeriv,hVel,?_,(rows.jet j y hy).1⟩
  rw [hSlope,div_mul_cancel₀ _ hVel]

end
end Nuttall.DeficitII
