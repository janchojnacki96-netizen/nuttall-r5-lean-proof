import Nuttall.DeficitID10ActualNativeRadialStationaryEvents

/-! The height secant estimate on the true arclength parent gives a
positive vertical derivative on each interior middle child. Its own
two endpoints can be retained as event marks without making an
extension claim about the padded source. Dispatch all labels using
the independent frame and radial results. -/
namespace Nuttall.DeficitI

open Complex Set Filter LensCommonCollar
open scoped Topology

noncomputable section
set_option autoImplicit false

/-- Only the first (vertical) part of the height secant argument is
needed for stationary events. In particular no derivative of the
horizontal graph abscissa is required; the actual child jet is the
shifted parent jet already certified on the same support. -/
theorem CauchyNativeParentArcCell.height_speed_lower_of_heightBudget
    {A : CauchyAnalyticSource} {P V : ℝ→ℂ} {g : ℝ→ℝ}
    {L a b m offset κ len s : ℝ}
    (C : CauchyNativeParentArcCell A P V L offset κ len)
    (B : CauchyPhysicalGraphHeightBudget P g L a b m)
    (hs : s ∈ Ioo 0 len) :
    1/m ≤ (A.tangent s).im := by
  let γ := fun t : ℝ => P (offset+t)
  let v := V (offset+s)
  have hsC : s ∈ Icc 0 len := ⟨hs.1.le,hs.2.le⟩
  have hsA : s ∈ A.support := by rw [C.support]; exact hsC
  have hArc : HasDerivAt γ v s := C.shortData.curveDeriv s hsC
  have hY : HasDerivAt (fun x : ℝ => (γ x).im) v.im s :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt s hArc
  have hHi : ∀ᶠ t in 𝓝[>] (0:ℝ), t < len-s :=
    nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.mpr hs.2))
  have hPos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0<t := self_mem_nhdsWithin
  have hSlope : ∀ᶠ t in 𝓝[>] (0:ℝ), 1/m≤t⁻¹ • ((γ (s+t)).im-(γ s).im) := by
    filter_upwards [hHi,hPos] with t ht hp
    have hstC : s+t ∈ Icc 0 len := ⟨by linarith only [hs.1,hp],by linarith only [ht]⟩
    have hstA : s+t ∈ A.support := by rw [C.support]; exact hstC
    have hMono : offset+s ≤ offset+(s+t) := by linarith only [hp]
    have h := B.between (offset+s) (C.parentParameter_mem s hsA)
      (offset+(s+t)) (C.parentParameter_mem (s+t) hstA) hMono
    have hquo : 1/m≤((γ (s+t)).im-(γ s).im)/t := by
      apply (div_le_div_iff₀ B.speed_pos hp).2
      change 1*t ≤ ((P (offset+(s+t))).im-(P (offset+s)).im)*m
      nlinarith only [h]
    simpa only [smul_eq_mul,inv_mul_eq_div] using hquo
  have hRate : 1/m ≤ v.im := ge_of_tendsto hY.tendsto_slope_zero_right hSlope
  have hEq : A.tangent s = v := C.tangent hsA
  rw [hEq]
  exact hRate

/-- Stationary values of one actual middle child lie at its own two
endpoints, not at endpoints of a different global parametrization. -/
theorem D10ActualNativeGeometry.middle_stationary_height_endpoints
    {Q : Scales} {dlo dhi X ρ R₀ speed count : ℝ}
    {p : RightStripBoundary.PhaseParameterVector} {circle : Bool→ℝ}
    (J : D10ActualNativeGeometry Q dlo dhi X ρ R₀ speed count p circle) :
    let E := J.contour.E
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E J.N J.R)
    ∀ (bank : Bool) (middle : Option Bool) (i : Fin (J.R bank (Sum.inr middle)).cells.count),
      let k : D8StoppedArcIndex E J.N J.R :=
        ⟨Sum.inr (bank,(Sum.inr middle:D8StoppedLipParent)),i⟩
      let len := (J.R bank (Sum.inr middle)).length
      ∀ s∈(A k).support, ((A k).tangent s).im=0 →
        ((A k).point s).im ∈ ({((A k).point 0).im,((A k).point len).im}:Set ℝ) := by
  intro E A bank middle i k len s hs hz
  let W := J.R bank (Sum.inr middle)
  let P := W.cells.source i
  let C := W.chart i
  change s ∈ P.support at hs
  change (P.tangent s).im=0 at hz
  have hsC : s ∈ Icc 0 len := C.support ▸ hs
  by_cases hs0 : s=0
  · subst s
    exact Or.inl rfl
  by_cases hsLen : s=len
  · subst s
    exact Or.inr rfl
  have hc : s ∈ Ioo 0 len := ⟨lt_of_le_of_ne hsC.1 (Ne.symm hs0),lt_of_le_of_ne hsC.2 hsLen⟩
  have hB := J.heights bank middle
  have hRate := C.height_speed_lower_of_heightBudget hB hc
  rw [hz] at hRate
  exact (not_le_of_gt (div_pos zero_lt_one hB.speed_pos) hRate).elim

set_option maxHeartbeats 1700000 in
/-- Fixed finite stationary heights for every literal native cell.
Frame sets are supplied by the independent actual frame theorem;
radial sets use the checked same-native radial result. No extra
geometric assumptions are introduced for the middle components. -/
theorem D10ActualNativeGeometry.stationary_height_marks_of_frame
    {Q : Scales} {dlo dhi X ρ R₀ speed count : ℝ}
    {p : RightStripBoundary.PhaseParameterVector} {circle : Bool→ℝ}
    (J : D10ActualNativeGeometry Q dlo dhi X ρ R₀ speed count p circle)
    (hρ : 0<ρ) (hSmall : 2*Q.c₁≤Q.C₁) (hdlo : 0<dlo) (hdhi : 0<dhi) :
    let E := J.contour.E
    let R := d8StoppedArcParents E J.N J.R
    let A := CauchyPhysicalNativeCells.physicalSource R
    ∀ Sframe : Bool→CauchyLensEndpointPiece→Set ℝ, (∀ tip j, (Sframe tip j).Finite) →
      (∀ tip j (i : Fin (R (Sum.inl (tip,j))).count),
        let k : D8StoppedArcIndex E J.N J.R := ⟨Sum.inl (tip,j),i⟩
        ∀ s ∈ (A k).support, ((A k).tangent s).im=0 → ((A k).point s).im ∈ Sframe tip j) →
    ∃ S : D8StoppedArcIndex E J.N J.R → Set ℝ,
      (∀ j, (S j).Finite) ∧
      ∀ j s, s ∈ (A j).support → ((A j).tangent s).im=0 → ((A j).point s).im ∈ S j := by
  intro E R A Sframe hFrameFin hFrame
  obtain ⟨Y,hRad⟩ := J.radial_stationary_height_marks hρ hSmall hdlo hdhi
  let S (j : D8StoppedArcIndex E J.N J.R) : Set ℝ :=
    match j.1 with
    | .inl (tip,k) => Sframe tip k
    | .inr (_, .inl _) => (Y : Set ℝ)
    | .inr (bank,.inr k) =>
        {((A j).point 0).im,((A j).point (J.R bank (Sum.inr k)).length).im}
  refine ⟨S,?_,?_⟩
  · rintro ⟨j,i⟩
    rcases j with ⟨tip,k⟩ | ⟨bank,k⟩
    · exact hFrameFin tip k
    · rcases k with k | mid
      · exact Y.finite_toSet
      · exact (finite_singleton _).insert _
  · rintro ⟨j,i⟩ s hs hz
    rcases j with ⟨tip,k⟩ | ⟨bank,k⟩
    · exact hFrame tip k i s hs hz
    · rcases k with ⟨tip,par⟩ | mid
      · exact hRad bank tip par i s hs hz
      · exact J.middle_stationary_height_endpoints bank mid i s hs hz

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.CauchyNativeParentArcCell.height_speed_lower_of_heightBudget
#print axioms Nuttall.DeficitI.D10ActualNativeGeometry.middle_stationary_height_endpoints
#print axioms Nuttall.DeficitI.D10ActualNativeGeometry.stationary_height_marks_of_frame
