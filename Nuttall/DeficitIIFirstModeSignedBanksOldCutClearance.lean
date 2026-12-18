import Nuttall.DeficitICauchyActualMiddlePhysicalDisplacement
import Nuttall.DeficitICauchyActualIndexedLipModelCarrier
import Nuttall.DeficitIIFirstModeNativeMiddleLabelCarriers
import Nuttall.DeficitICauchyActualStoppedIndexedInternalContacts
import Nuttall.DeficitIIFirstModeSignedNativeOldCutContacts

namespace Nuttall.DeficitII
open Complex Set Nuttall.DeficitI TruncatedDeformation CurvedRoot
open LensCommonCollar LensHorizontalOverlap LensEndpointAngles LensPhysicalOrientation
open LensGlobalBlend LensActualEndpointSupport
noncomputable section

set_option maxHeartbeats 3200000 in
/-- Derive whole-bank old-cut clearance from literal stopped parents
and the exact Part I splice displacements. Only the two endpoint
model supports still need their own off-cut certificates. -/
theorem firstMode_stopped_banks_disjoint_old_cut_of_signed_splices
    (stop : D10ActualStoppedContour)
    {FU FU₁ FU₂ FL FL₁ FL₂ ZU₁ ZL₁ : ℂ → ℂ}
    (CU : Chart stop.Q (stop.E true).chart.tip FU FU₁ FU₂ (stop.E true).chart.Z ZU₁ 1)
    (CL : Chart stop.Q (stop.E false).chart.tip FL FL₁ FL₂ (stop.E false).chart.Z ZL₁ (-1))
    {ρ b : ℝ} (χ : ℝ → ℝ) (stopL stopU : Bool → ℝ)
    (hρ : ρ ∈ Ioc 0 stop.Q.ρmax) :
    let q := stop.Q
    let E := stop.E
    let ZL := (E false).chart.Z
    let ZU := (E true).chart.Z
    let ω := d8AxisFixedWidth q
    let yL := (ZL (-(q.t₀:ℂ))).im
    let yU := ((d8ConjugateChartFn ZU) (-(q.t₀:ℂ))).im
    let lL := yL+ω
    let rL := yL+4*ω
    let lU := yU+ω
    let rU := yU+4*ω
    let gL := fun right => joinedPhysical lL rL (yL+2*ω) ω ρ right χ
      (d8ActualOldHorizontalBank q ZL false right ρ)
    let gU := fun right y => joinedPhysical lU rU (yU+2*ω) ω ρ right (fun u => χ (-u))
      (fun u => d8ActualOldHorizontalBank q ZU true right ρ (-u)) (-y)
    (∀ t ∈ Icc q.t₀ q.t₁, graphPoint χ (ZL (-(t:ℂ))).im = ZL (-(t:ℂ))) →
    (∀ t ∈ Icc q.t₀ q.t₁, graphPoint χ (ZU (-(t:ℂ))).im = ZU (-(t:ℂ))) →
    (∀ tip k, ((E tip).collar k).stop = q.C₁*ρ) →
    (∀ right, D8StoppedLipLabelCarriers (stop.N right) ZL ZU ρ q.c₁ q.C₁
      (stopL right) (stopU right) (endpointLensUpper false right) (endpointLensUpper true right)
      (gL right) (fun y => χ y+sideSign right*ρ) (gU right) lL rL (-rU) (-lU)) →
    (∀ tip right, let j := endpointLensUpper tip right
      Disjoint ((E tip).chart.Z '' modelSupport ρ q.c₁ q.C₁ ((E tip).collar j).start
        (if tip then stopU right else stopL right) j) (curvedCut b χ)) →
    ∀ right, Disjoint (d8StoppedNativeBankCarrier E stop.N right) (curvedCut b χ) := by
  intro q E ZL ZU ω yL yU lL rL lU rU gL gU hAxisL hAxisU hStop hLabel hModel right
  have hM : 0 < q.M := by unfold Scales.M; positivity [q.U_pos,q.μ_pos]
  have hPos : 0 < min (q.c₁/q.M) 1 * ρ :=
    mul_pos (lt_min (div_pos q.c₁_pos hM) zero_lt_one) hρ.1
  have hΔ := d8ActualFixedWindow_splice_signed_displacements CU CL hAxisL hAxisU hρ right
  have hL (y : ℝ) (hy : y ∈ Icc lL rL) : gL right y ≠ χ y := by
    intro hy0
    have H := (hΔ.1 y hy).1
    change min (q.c₁/q.M) 1 * ρ ≤ sideSign right*(gL right y-χ y) at H
    rw [hy0,sub_self,mul_zero] at H
    exact (not_le_of_gt hPos) H
  have hU (y : ℝ) (hy : y ∈ Icc (-rU) (-lU)) : gU right y ≠ χ y := by
    intro hy0
    have H := (hΔ.2 y hy).1
    change min (q.c₁/q.M) 1 * ρ ≤ sideSign right*(gU right y-χ y) at H
    rw [hy0,sub_self,mul_zero] at H
    exact (not_le_of_gt hPos) H
  have hCenter (y : ℝ) : χ y+sideSign right*ρ ≠ χ y := by
    cases right <;> simp [sideSign] <;> linarith only [hρ.1]
  have hRail (g : ℝ → ℝ) (lo hi : ℝ) (h : ∀ y ∈ Icc lo hi, g y ≠ χ y) :
      Disjoint (graphPoint g '' Icc lo hi) (curvedCut b χ) := by
    apply Set.disjoint_left.mpr
    rintro z ⟨y,hy,rfl⟩ hz
    exact h y hy (by simpa [graphPoint,Complex.add_re,Complex.add_im,
      Complex.mul_re,Complex.mul_im] using hz.2)
  have hCollar (tip : Bool) : Disjoint (d8StoppedCollarCarrier E tip right) (curvedCut b χ) := by
    rw [d8StoppedCollarCarrier_eq_radial_image E tip right rfl
      (hStop tip (endpointLensUpper tip right))]
    exact (hModel tip right).mono_left (Set.image_mono fun _ hz => Or.inl (Or.inl hz))
  change Disjoint ((d8StoppedCollarCarrier E false right ∪ d8StoppedCollarCarrier E true right) ∪
    ⋃ j, (stop.N right j).closedSource) (curvedCut b χ)
  apply Set.disjoint_left.mpr
  rintro z ((hz|hz)|hz) hk
  · exact Set.disjoint_left.mp (hCollar false) hz hk
  · exact Set.disjoint_left.mp (hCollar true) hz hk
  · obtain ⟨k,hk₀⟩ := Set.mem_iUnion.mp hz
    rcases k with ⟨tip,par⟩ | k
    · cases tip <;> cases par
      · rw [(hLabel right).lowerTurn] at hk₀
        exact Set.disjoint_left.mp (hModel false right)
          (Set.image_mono (fun _ h => Or.inl (Or.inr h)) hk₀) hk
      · rw [(hLabel right).lowerParallel] at hk₀
        exact Set.disjoint_left.mp (hModel false right) (Set.image_mono (fun _ h => Or.inr h) hk₀) hk
      · rw [(hLabel right).upperTurn] at hk₀
        exact Set.disjoint_left.mp (hModel true right)
          (Set.image_mono (fun _ h => Or.inl (Or.inr h)) hk₀) hk
      · rw [(hLabel right).upperParallel] at hk₀
        exact Set.disjoint_left.mp (hModel true right) (Set.image_mono (fun _ h => Or.inr h) hk₀) hk
    · cases k with
      | none =>
        rw [(hLabel right).centralMiddle] at hk₀
        exact Set.disjoint_left.mp (hRail _ _ _ (fun y _ => hCenter y)) hk₀ hk
      | some tip =>
        cases tip
        · rw [(hLabel right).lowerMiddle] at hk₀
          exact Set.disjoint_left.mp (hRail _ _ _ hL) hk₀ hk
        · rw [(hLabel right).upperMiddle] at hk₀
          exact Set.disjoint_left.mp (hRail _ _ _ hU) hk₀ hk

end
end Nuttall.DeficitII
