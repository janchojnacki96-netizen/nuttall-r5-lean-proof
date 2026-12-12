import Nuttall.DeficitIActualBoundedNativeSourceHeightBandRows

namespace Nuttall.DeficitI
open Complex Set Metric TruncatedDeformation
noncomputable section

/-- Retains the actual native circle arclength inverse already
constructed by the bounded-source theorem. -/
theorem actual_native_circle_cell_height_band_rows_with_fragments
    (E : CauchyLensEndpointAssemblyData) (i : Fin 24)
    {lo hi anchor : ℝ} (hAnchor : anchor∈Ioo lo hi)
    {H : Set ℝ} (hH : H.Finite) (hGap : Disjoint (Ioo lo hi) H)
    (hFirst : (E.cellPoint i 0).im∈H) (hLast : (E.cellPoint i (E.cellLen i)).im∈H)
    (hLo : E.chart.tip.im-E.ρ∈H) (hHi : E.chart.tip.im+E.ρ∈H) :
    let A₀ := E.analyticSource (Sum.inl i)
    let h := fun t : ℝ => (E.cellPoint i t).im
    ∃ rows : D8HeightBandArcRows A₀.closedSource lo hi,
      ∀ j : Fin rows.count, ∃ (l r : ℝ) (inv : ℝ → ℝ),
        0 ≤ l ∧ l < r ∧ r ≤ E.cellLen i ∧ h l ∈ H ∧ h r ∈ H ∧
        Disjoint (Ioo l r) (h ⁻¹' H) ∧
        (StrictMonoOn h (Icc l r) ∨ StrictAntiOn h (Icc l r)) ∧
        ∀ y ∈ Ioo lo hi,
          inv y ∈ Ioo l r ∧ h (inv y) = y ∧
          A₀.point (inv y) = cartPoint (rows.X j y) y ∧
          rows.X₁ j y = (A₀.tangent (inv y)).re / (A₀.tangent (inv y)).im ∧
          (A₀.tangent (inv y)).im ≠ 0 ∧
          HasDerivAt inv ((A₀.tangent (inv y)).im)⁻¹ y := by
  dsimp only
  let idx : CauchyLensEndpointPiece := Sum.inl i
  let A₀ := E.analyticSource idx
  let P := E.cellPoint i
  let V := E.cellVel i
  let u := cauchyLensCircleCellRadial E.o E.α E.β i
  let acc := cauchyCirclePatchAcc u E.ρ 1
  let h : ℝ→ℝ := fun x => (P x).im
  have hSupp : A₀.support=Icc 0 (E.cellLen i) := E.analyticSource_support idx
  have hInj : InjOn A₀.point A₀.support := E.analyticSource_injOn_support idx
  have hPoint : EqOn P A₀.point (Icc 0 (E.cellLen i)) :=
    fun _ ht => (E.analyticSource_point idx ht).symm
  have hVel : EqOn V A₀.tangent (Icc 0 (E.cellLen i)) :=
    fun _ ht => (E.analyticSource_tangent idx ht).symm
  have hp (t : ℝ) (_ : t∈Icc 0 (E.cellLen i)) : HasDerivAt P (V t) t :=
    cauchyCirclePatch_hasDerivAt E.ρ_pos E.chart.tip u 1 t
  have hv (t : ℝ) (_ : t∈Ioo 0 (E.cellLen i)) : HasDerivAt V (acc t) t :=
    cauchyCirclePatchVel_hasDerivAt E.ρ u 1 t
  obtain ⟨hFinite,hCrit⟩ := actual_circle_native_finite_parameter_event_marks E i hH
  have hFin : (Icc 0 (E.cellLen i) ∩ h ⁻¹' H).Finite := by
    apply hFinite.subset
    intro t ht
    exact Or.inr ⟨ht.1,Or.inr (Or.inl ht.2)⟩
  apply actual_bounded_native_source_height_band_rows_with_fragments A₀ (E.cellFinite i).length_nonneg
    hSupp hInj P V acc hPoint hVel hp hv hAnchor hGap hFin hFirst hLast
  intro t ht ht₀
  have hT := Ioo_subset_Icc_self ht
  have hY : deriv h t=(V t).im := (actual_circle_native_height_velocity E i t).1
  rw [←hVel hT,←hY] at ht₀
  rcases hCrit t hT ht₀ with he|he
  · exact he.symm ▸ hLo
  · exact he.symm ▸ hHi

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_native_circle_cell_height_band_rows_with_fragments
