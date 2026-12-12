import Nuttall.DeficitICauchyNativeCircleInternalContacts
import Nuttall.DeficitICauchyLensEndpointCarrier

/-! The entire true 27-piece endpoint frame also clears the closed
internal disk (except for its boundary). This includes the actual collar
relative to its own first exit, and the actual unbounded outward ray. -/
namespace Nuttall.DeficitI

open Complex Set Metric
open RightStripBoundary RightStripGlobalGraph RightStripGlobalGraphEnds CurvedRoot

noncomputable section
set_option autoImplicit false

theorem CauchyLensEndpointAssemblyData.nativeFrame_radius_lower
    (E : CauchyLensEndpointAssemblyData) (p : CauchyLensEndpointPiece)
    {z : ℂ} (hz : z∈(E.analyticSource p).closedSource) :
    E.ρ≤‖z-E.chart.tip‖ := by
  rcases p with i|p
  · have h : ‖z-E.chart.tip‖=E.ρ := E.nativeCircle_closedSource_subset_sphere i hz
    exact h.ge
  cases p with
  | none =>
      rw [E.ray_closedSource] at hz
      obtain ⟨t,ht,rfl⟩ := hz
      have ht₀ : 0≤t := mem_Ici.mp ht
      have htR : ‖E.outRay t-E.chart.tip‖=E.ρ+t := by
        simp only [CauchyLensEndpointAssemblyData.outRay,cauchyCircleOutRay,add_sub_cancel_left,
          norm_mul,E.o_unit,one_mul,norm_real,Real.norm_eq_abs,
          abs_of_nonneg (add_nonneg E.ρ_pos.le ht₀)]
      rw [htR]
      linarith only [ht₀]
  | some j =>
      rw [E.collar_closedSource j] at hz
      obtain ⟨t,ht,rfl⟩ := hz
      let A := E.collar j
      have hs : A.start∈Icc 0 E.chart.R := A.start_mem
      have ht' : t∈Icc 0 E.chart.R :=
        ⟨hs.1.trans ht.1,ht.2.trans A.stop_mem.2⟩
      have hR := (E.chart.rayData j).radius_strictMono.monotoneOn hs ht' ht.1
      have hExit : ‖E.chart.point j A.start-E.chart.tip‖=E.ρ := by
        have hh := A.circle_exit
        change ‖E.chart.point A.side A.start-E.chart.tip‖=E.ρ at hh
        have he : A.side=j := E.side j
        rwa [he] at hh
      change ‖E.chart.point j A.start-E.chart.tip‖≤‖E.chart.point j t-E.chart.tip‖ at hR
      exact hExit.symm.trans_le hR

/-- Close a disk-clipped set's contact ledger from the native cells,
without adding the whole original ray or any horizon. -/
theorem CauchyLensEndpointAssemblyData.nativeFrame_finite_contacts_of_circleCells
    (E : CauchyLensEndpointAssemblyData) (p : CauchyLensEndpointPiece) {J : Set ℂ}
    (hJ : J ⊆ closedBall E.chart.tip E.ρ)
    (hF : ∀ i : Fin 24, ((E.analyticSource (.inl i)).closedSource ∩ J).Finite) :
    ((E.analyticSource p).closedSource ∩ J).Finite := by
  apply (Set.finite_iUnion hF).subset
  intro z hz
  have hle : ‖z-E.chart.tip‖≤E.ρ := by
    simpa only [dist_eq_norm] using mem_closedBall.mp (hJ hz.2)
  have hR : z∈{w : ℂ | ‖w-E.chart.tip‖=E.ρ} :=
    le_antisymm hle (E.nativeFrame_radius_lower p hz.1)
  rw [← E.circle_closedSources] at hR
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hR
  exact Set.mem_iUnion.mpr ⟨i,hi,hz.2⟩

/-- Compact internal rays can meet any piece of this frame only at the
same first exit nodes as on the full circle. -/
theorem CauchyLensEndpointAssemblyData.nativeFrame_ownObliques_finite_contacts
    (E : CauchyLensEndpointAssemblyData) (p : CauchyLensEndpointPiece)
    {L : ℂ→ℂ} {r S dlo dhi K C₁ : ℝ}
    (D : PhysicalEndpointInverseCertificate E.chart.tip L r S dlo dhi K)
    (hdhi : 0<dhi) (hC : 2*dhi≤C₁) (hCut : C₁*E.ρ≤S) :
    ((E.analyticSource p).closedSource ∩
      (d8InternalAiryOblique D false C₁ E.ρ ∪ d8InternalAiryOblique D true C₁ E.ρ)).Finite := by
  refine E.nativeFrame_finite_contacts_of_circleCells p ?_ (fun i =>
    E.nativeCircle_ownObliques_finite_contacts i D hdhi hC hCut)
  intro z hz
  rcases hz with h|h <;> exact h.2

/-- The original source is deliberately restricted to the physical closed
disk here. The full original upward ray includes the true exterior ray
and would not have finite contacts with that ray. -/
theorem exists_nativeFrame_clippedOriginalSource_finite_contacts (C E : ℝ) (hE : 0≤E) :
    ∃ η>0, ∀ (P : PhaseParameterVector) (X : ℝ), P∈saddleParamDomain C E →
      RightAnchor C E X →
      ∀ (tip : Bool) (F : CauchyLensEndpointAssemblyData),
        F.chart.tip=d8CircleCenter (P 0) (P 1) tip → F.ρ≤η →
        ∀ p : CauchyLensEndpointPiece,
        let χ := closedZeroCoordinate (P 0) (P 1) (P 2) (P 3) (P 4) (P 5) (P 6) X
        ((F.analyticSource p).closedSource ∩
          (range (physicalMomentPoint (P 0) (P 1) χ) ∩ closedBall F.chart.tip F.ρ)).Finite := by
  obtain ⟨η,hη,hK⟩ := exists_nativeCircle_originalSource_finite_contacts C E hE
  refine ⟨η,hη,?_⟩
  intro P X hP hX tip F hTip hF p χ
  refine F.nativeFrame_finite_contacts_of_circleCells p (fun _ hz => hz.2) ?_
  intro i
  have hFin := hK P X hP hX tip F hTip hF i
  exact hFin.subset (fun _ hz => ⟨hz.1,hz.2.1⟩)

end
end Nuttall.DeficitI
