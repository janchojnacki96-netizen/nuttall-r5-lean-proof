import Nuttall.DeficitIIFirstModePhysicalNativeJumpFamily
import Nuttall.DeficitIIFirstModeNativeSequenceBankFamilyCases

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Nuttall.DeficitI TruncatedDeformation CurvedRoot LensCommonCollar
open LensHorizontalOverlap LowerEndpointGraph LensPhysicalOrientation RightStripBoundary
open scoped Topology Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

/-- All indices above the ray parent describe exactly the same physical
source and the same orientation as the canonical ray. Transfer its
whole-source sequence receipt without any change of parametrization. -/
theorem firstMode_native_ray_bank_pair_of_canonical
    (G : D10ActualStoppedContour) (q : ℕ) (a b u h R lam d ε : ℝ) (χ : ℝ→ℝ)
    (circle : Bool → ℝ) (κ : ℕ → ℝ)
    (tip : Bool) (src : D8StoppedArcIndex G.E G.N G.R)
    (hParent : src.1 = Sum.inl (tip,Sum.inr none))
    (Hp Hm : ℝ → D8Row) :
    let j := c61RayIndex G tip
    let Δ := firstModePhysicalNativeJumpFamily G q a b u h R lam d ε χ circle
    ∀ H : ℂ → D8Row,
    FirstModeNativeSequenceBankPair G circle (fun _ => d8StoppedLipParent_direction)
      κ H j (Δ j) Hp Hm →
    FirstModeNativeSequenceBankPair G circle (fun _ => d8StoppedLipParent_direction)
      κ H src (Δ src) Hp Hm := by
  intro j Δ H hBanks
  have hj : j.1 = src.1 := (show j.1 = Sum.inl (tip,Sum.inr none) from rfl).trans hParent.symm
  have hA : d10StoppedSource G.E G.N G.R src = (G.E tip).analyticSource (Sum.inr none) := by
    rcases src with ⟨parent,child⟩
    change parent = Sum.inl (tip,Sum.inr none) at hParent
    subst parent
    rfl
  have hSources : d10StoppedSource G.E G.N G.R j = d10StoppedSource G.E G.N G.R src :=
    (show d10StoppedSource G.E G.N G.R j = (G.E tip).analyticSource (Sum.inr none) from rfl).trans hA.symm
  have hOri : d10StoppedOrientation circle (fun _ => d8StoppedLipParent_direction) j =
      d10StoppedOrientation circle (fun _ => d8StoppedLipParent_direction) src :=
    congrArg (d8StoppedContourOrientation circle (fun _ => d8StoppedLipParent_direction)) hj
  have hD : Δ j = Δ src := by
    funext s
    unfold Δ
    rw [firstMode_physical_native_jump_family_ray G q a b u h R lam d ε χ circle tip j rfl,
      firstMode_physical_native_jump_family_ray G q a b u h R lam d ε χ circle tip src hParent]
  simpa only [FirstModeNativeSequenceBankPair,d10StoppedProbe,hSources,hOri,hD] using hBanks

end
end Nuttall.DeficitII
