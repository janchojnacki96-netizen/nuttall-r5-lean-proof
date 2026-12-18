import Nuttall.DeficitIIFirstModePhysicalNativeJumpFamily
import Nuttall.DeficitIIFirstModeNativeSequenceBankFamilyCases

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Nuttall.DeficitI TruncatedDeformation CurvedRoot LensCommonCollar
open LensHorizontalOverlap LowerEndpointGraph LensPhysicalOrientation RightStripBoundary
open scoped Topology Matrix
noncomputable section
set_option autoImplicit false

/-- All opened and middle pieces use the exact generalized lip jump
with the native arclength point, hence they feed the same assembler. -/
theorem firstMode_native_bank_pair_lip_jump
    (G : D10ActualStoppedContour) (q : ℕ) (a b u h R lam d ε : ℝ) (χ : ℝ→ℝ)
    (circle : Bool → ℝ) (κ : ℕ → ℝ) (HH : ℂ → D8Row)
    (src : D8StoppedArcIndex G.E G.N G.R) (Hp Hm : ℝ → D8Row)
    (hLip : (∃ tip collar : Bool, src.1 = Sum.inl (tip,Sum.inr (some collar))) ∨
      (∃ bank k, src.1 = Sum.inr (bank,k))) :
    let Δ := fun s =>
      let w := (d10StoppedSource G.E G.N G.R src).point s
      firstModeLensDelta (q:ℝ) a b d χ w
        (phaseWithRoot a u h R lam ε w (curvedRoot a b χ w))
    FirstModeNativeSequenceBankPair G circle (fun _ => d8StoppedLipParent_direction)
      κ HH src Δ Hp Hm →
    FirstModeNativeSequenceBankPair G circle (fun _ => d8StoppedLipParent_direction)
      κ HH src (firstModePhysicalNativeJumpFamily G q a b u h R lam d ε χ circle src) Hp Hm := by
  intro Δ hBanks
  have hΔ : firstModePhysicalNativeJumpFamily G q a b u h R lam d ε χ circle src = Δ := by
    funext s
    rcases hLip with ⟨tip,collar,hj⟩|⟨bank,k,hj⟩
    · simp only [firstModePhysicalNativeJumpFamily,Δ,hj]
    · simp only [firstModePhysicalNativeJumpFamily,Δ,hj]
  rwa [hΔ]

end
end Nuttall.DeficitII
