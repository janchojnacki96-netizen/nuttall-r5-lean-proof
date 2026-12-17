import Nuttall.DeficitIIFirstModeSpliceRawBankFromSignedOffset

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Metric Nuttall.DeficitI TruncatedDeformation CurvedRoot
open LensCommonCollar PhysicalCutClearance LowerEndpointGraph SzegoLocalTubeBound
open LensPhysicalOrientation LensHorizontalOverlap
open scoped Topology Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

/-- The actual native splice child chart supplies continuity and point
membership on its entire arclength support. The signed separation
and tube width refer to the unchanged labelled splice. -/
theorem firstMode_native_splice_raw_bank_memLp_whole_support
    (G : D10ActualStoppedContour)
    {q p : ℕ} {a b u h R lam d ε Xr L η B K δ M S lo hi : ℝ} {χ g : ℝ → ℝ}
    {W : Set ℂ}
    (HS : SzegoLocalTubeData a b Xr L η B K χ (deriv χ) (firstModeLog d)
      (physicalCutTube (curvedCut b χ) S) (firstModeLogDomain d) W)
    (hu : 0 < u) (hh : 0 < h) (hd : 0 < d) (hδ : 0 < δ) (hS : M < S)
    (hCross : 0 < χ 0)
    (haPhys : a = u-h) (hb₂ : b^2 = 4*u*h) (hDegree : (q:ℝ)*lam = (p:ℝ))
    (c : Fin p → ℂ) (hI : Integrable (firstModeSourceDensity q p a b d ε χ c))
    (right tip : Bool) (child : Fin (G.R right (Sum.inr (some tip))).cells.count)
    (hCarrier : (G.N right (.inr (some tip))).closedSource = graphPoint g '' Icc lo hi)
    (hLo : -b < lo) (hHi : hi < b)
    (hSigned : ∀ y∈Icc lo hi, δ ≤ sideSign right*(g y-χ y) ∧ sideSign right*(g y-χ y) ≤ M)
    (hReal : 0 ∈ Icc lo hi → 0 < g 0) :
    let i : D8StoppedArcIndex G.E G.N G.R := ⟨Sum.inr (right,Sum.inr (some tip)),child⟩
    let A := d10StoppedSource G.E G.N G.R i
    ∀ tag : Option Bool,
      let bank := fun s => firstModeLipRawRow q p a b u h R lam d ε χ c
        (upperVerticalGConstant a u h R lam ε) tag (A.point s)
      ContinuousOn bank A.support ∧ MemLp bank 2 (volume.restrict A.support) := by
  intro i A tag bank
  let Rm := G.R right (Sum.inr (some tip))
  have hc : CauchyNativeParentArcCell A Rm.parentPoint Rm.parentTangent
      Rm.parentLength (Rm.start child) Rm.curvature Rm.length := Rm.chart child
  have hA : ContinuousOn A.point (Icc 0 Rm.length) :=
    hc.shortData.toFiniteArcData.continuousOn.congr (fun _ hs => hc.point (hc.support.symm ▸ hs))
  have hMem (s : ℝ) (hs : s∈Icc 0 Rm.length) : A.point s ∈ A.closedSource :=
    subset_closure ⟨s,hc.support.symm ▸ hs,rfl⟩
  have h := firstMode_native_splice_raw_bank_memLp_of_signed_offset (R:=R) G HS hu hh hd hδ hS
    hCross haPhys hb₂ hDegree c hI right tip child hCarrier hLo hHi hSigned hReal hA hMem tag
  change ContinuousOn bank (Icc 0 Rm.length) ∧ MemLp bank 2 (volume.restrict (Icc 0 Rm.length)) at h
  rw [hc.support]
  exact h
end
end Nuttall.DeficitII
