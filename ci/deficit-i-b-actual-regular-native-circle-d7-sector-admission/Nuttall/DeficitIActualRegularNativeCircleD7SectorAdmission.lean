import Nuttall.DeficitIActualAugmentedCrossFamilyEvents
import Nuttall.DeficitIActualInternalAiryInterfacesReflection
import Nuttall.DeficitILensEndpointActualExit

namespace Nuttall.DeficitI
open Complex Set Metric CurvedRoot TruncatedDeformation LensCommonCollar
  LensEndpointAngles
open scoped Topology ComplexConjugate
noncomputable section

/-- For the selected actual native circular edge, the same finite
augmented calendar removes the model real-axis/oblique contacts.
The upper point used to build paired D7 data is the exact reflected
point if the original circle is lower. -/
theorem actual_regular_native_circle_D7_sector_admission
    (E : Bool→CauchyLensEndpointAssemblyData) (Q : Scales)
    (F F₁ F₂ L : Bool→ℂ→ℂ) {dlo dhi : Bool→ℝ}
    (D : ∀ tip, PhysicalEndpointInverseCertificate (E tip).chart.tip
      (L tip) Q.R Q.S (dlo tip) (dhi tip) Q.K)
    (C : ∀ tip, Chart Q (E tip).chart.tip (F tip) (F₁ tip) (F₂ tip)
      (D tip).Z (D tip).Z₁ (LensHorizontalOverlap.sideSign tip))
    (hF : ∀ tip z, F tip z=L tip (z-(E tip).chart.tip))
    {ρ b : ℝ} {χ : ℝ→ℝ}
    (hRad : ∀ tip, (E tip).ρ=ρ) (hρ : 0<ρ)
    (hA : (E false).chart.tip=conj (E true).chart.tip)
    (hR : 2*ρ≤Q.R) (hS : Q.U*(2*ρ)≤Q.S)
    (hCut : Q.C₁*ρ<Q.S) (hdhi : ∀ tip, 0<dhi tip)
    (hC₁ : ∀ tip, 2*dhi tip≤Q.C₁)
    (hGerm : ∀ᶠ l in 𝓝 (0:ℂ), (D false).Z (conj l)=conj ((D true).Z l))
    (hAxis : ∀ tip t, t∈Icc 0 Q.S → (D tip).Z (-(t:ℂ))∈curvedCut b χ)
    (M : Bool→D8StoppedLipParent→CauchyAnalyticSource) (R : D8StoppedArcRefinement M)
    (Y : Set ℝ)
    (hCross : ∀ j z, z∈((CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E M R)) j).closedSource →
      (z∈curvedCut b χ ∨ (∃ k : Bool×Option Bool, z∈d8InternalAiryUnitAxis (D k.1)
        (actualInternalAiryDirection (actualAuxAiryDirection k.2)) Q.C₁ (E k.1).ρ)) → z.im∈Y)
    (tip : Bool) (j : D8StoppedArcIndex E M R) {v : ℂ}
    (hv : v∈((CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E M R)) j).closedSource)
    (hy : v.im∉Y) (hCircle : ‖v-(E tip).chart.tip‖=ρ) :
    let w := if tip then v else conj v
    ‖w-(E true).chart.tip‖=ρ ∧
    v∉d8InternalAirySectorInterfaces (D tip) Q.C₁ ρ ∧
    w∉d8InternalAirySectorInterfaces (D true) Q.C₁ ρ ∧
    F true w∈slitPlane ∧ (F true w).arg≠0 ∧
    (F true w).arg≠2*Real.pi/3 ∧ (F true w).arg≠ -(2*Real.pi/3) := by
  intro w
  have hPos : 0<Q.S := Q.t₀_pos.trans (Q.t₀_lt_t₁.trans Q.t₁_lt_S)
  have hNo (k : Option Bool) :
      v∉d8InternalAiryUnitAxis (D tip)
        (actualInternalAiryDirection (actualAuxAiryDirection k)) Q.C₁ ρ := by
    intro h
    apply hy
    exact hCross j v hv (Or.inr ⟨⟨tip,k⟩,by simpa only [hRad] using h⟩)
  have hVN : v∉d8InternalAiryUnitAxis (D tip) (-1) Q.C₁ ρ := by
    rintro ⟨⟨t,ht,he⟩,_⟩
    have hh : (D tip).Z (-(t:ℂ))∈curvedCut b χ :=
      hAxis tip t ⟨ht.1,ht.2.trans hCut.le⟩
    rw [neg_one_mul] at he
    exact hy (hCross j v hv (Or.inl (he ▸ hh)))
  have hInt : v∉d8InternalAirySectorInterfaces (D tip) Q.C₁ ρ := by
    intro hv
    rcases hv with (h|h)|(h|h)
    · exact hNo none h
    · exact hVN h
    · apply hNo (some false)
      change v∈d8InternalAiryUnitAxis (D tip) (cauchyAiryLensDirection false) Q.C₁ ρ
      rwa [←d8InternalAiryOblique_eq_unitAxis]
    · apply hNo (some true)
      change v∈d8InternalAiryUnitAxis (D tip) (cauchyAiryLensDirection true) Q.C₁ ρ
      rwa [←d8InternalAiryOblique_eq_unitAxis]
  have hwC : ‖w-(E true).chart.tip‖=ρ := by
    cases tip
    · change ‖conj v-(E true).chart.tip‖=ρ
      have hh : (E true).chart.tip=conj (E false).chart.tip := by rw [hA,Complex.conj_conj]
      rw [hh,←map_sub,Complex.norm_conj]
      exact hCircle
    · exact hCircle
  have hwI : w∉d8InternalAirySectorInterfaces (D true) Q.C₁ ρ := by
    cases tip
    · have h := actual_internalAiry_sectorInterfaces_conj_iff (D true) (D false) hA
        (by simpa only [min_self] using hCut) hGerm hPos hPos v
      exact fun hv => hInt (h.mpr hv)
    · exact hInt
  have hwB : w∈closedBall (E true).chart.tip ρ := by
    rw [mem_closedBall,dist_eq_norm,hwC] <;> exact le_rfl
  have hρR : ρ≤Q.R := by linarith only [hρ,hR]
  have hwR : w∈closedBall (E true).chart.tip Q.R :=
    closedBall_subset_closedBall hρR hwB
  have hm : L true (w-(E true).chart.tip)∈closedBall (0:ℂ) Q.S := by
    rw [←hF,mem_closedBall,dist_zero_right]
    have hN := (C true).forward_norm_le_dist_tip hwR
    rw [hwC] at hN
    exact hN.trans (((mul_le_mul_of_nonneg_left (by linarith only [hρ]) Q.U_pos.le)).trans hS)
  refine ⟨hwC,hInt,hwI,?_⟩
  rw [hF true]
  exact d8ActualModel_sector_guards_of_offInternalInterfaces (D true) hρ
    (hdhi true) (hC₁ true) hρR hPos hwB hm hwI

/-- If the regular same-circle point is off the literal compact
interfaces, it is unequal to each actual oblique circle exit. -/
theorem actual_regular_circle_off_actual_oblique_exits
    {A : ℂ} {L : ℂ→ℂ} {r S dlo dhi K C₁ ρ : ℝ}
    (D : PhysicalEndpointInverseCertificate A L r S dlo dhi K)
    (rExit : Bool→ℝ) {w : ℂ}
    (hOff : w∉d8InternalAirySectorInterfaces D C₁ ρ)
    (hExit : ∀ j, rExit j∈Icc 0 (C₁*ρ) ∧ ‖D.Z (lensRay j (rExit j))-A‖=ρ) :
    ∀ j, w≠D.Z (lensRay j (rExit j)) := by
  intro j he
  have hx : w∈d8InternalAiryOblique D j C₁ ρ := by
    rw [d8InternalAiryOblique_eq_unitAxis]
    refine ⟨⟨rExit j,(hExit j).1,?_⟩,?_⟩
    · rw [LensEndpointActualExit.airyDirection_mul_eq_lensRay]
      exact he.symm
    · rw [mem_closedBall,dist_eq_norm,he,(hExit j).2] <;> exact le_rfl
  cases j
  · exact hOff (Or.inr (Or.inl hx))
  · exact hOff (Or.inr (Or.inr hx))

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_regular_native_circle_D7_sector_admission

#print axioms Nuttall.DeficitI.actual_regular_circle_off_actual_oblique_exits
