import Nuttall.DeficitIIFirstModeEndpointOrdinaryViaSquareInverse
import Nuttall.DeficitIActualStoppedHGrowingPhysicalHeightAtlases

namespace Nuttall.DeficitII
open Complex Set Filter Nuttall.DeficitI TruncatedDeformation LensCommonCollar
open LensEndpointAngles LensPhysicalOrientation LensHorizontalOverlap
open scoped Topology
noncomputable section
set_option autoImplicit false

/-- Exhaust the labels of the *same* sorted square. In particular both
collar signs come from the physical xor convention; no arbitrary
assignment of a circle, ray, middle or endpoint bank is made. -/
theorem firstMode_square_native_ordinary_of_actual_parent_cases
    (G : D10ActualStoppedContour) (H : ℂ → D8Row)
    {n : ℕ} {Y : Fin (n+2) → ℝ} {T : ℝ} {carrier : Set ℂ}
    (P : D8StoppedSquareBandCoordinates G.E G.N G.R Y T carrier) :
    let Bank := fun (i : Fin (n+1)) (e : Fin (P.m i)) =>
      ∀ y ∈ Ioo (Y i.castSucc) (Y i.succ), ∀ k : Fin 2, ∃ west east : ℂ,
        Tendsto (fun z => (H z).ofLp k)
          (𝓝[{z : ℂ | z.re < P.X i e.castSucc.succ z.im}]
            (cartPoint (P.X i e.castSucc.succ y) y)) (𝓝 west) ∧
        Tendsto (fun z => (H z).ofLp k)
          (𝓝[{z : ℂ | P.X i e.castSucc.succ z.im < z.re}]
            (cartPoint (P.X i e.castSucc.succ y) y)) (𝓝 east)
    (∀ i e j, P.label i e = Sum.inl j → ∀ tip slot,
      j.1 = Sum.inl (tip,Sum.inl slot) → Bank i e) →
    (∀ i e j, P.label i e = Sum.inl j → ∀ tip,
      j.1 = Sum.inl (tip,Sum.inr none) → Bank i e) →
    (∀ i e j, P.label i e = Sum.inl j → ∀ tip right piece,
      j.1 = actualEndpointProfileParent tip right piece → Bank i e) →
    (∀ i e j, P.label i e = Sum.inl j → ∀ right splice,
      j.1 = Sum.inr (right,Sum.inr splice) → Bank i e) →
    ∀ i e j, P.label i e = Sum.inl j → Bank i e := by
  intro Bank hCircle hRay hEndpoint hMiddle i e j hj
  cases hP : j.1 with
  | inl outer =>
    rcases outer with ⟨tip,piece⟩
    cases piece with
    | inl slot => exact hCircle i e j hj tip slot hP
    | inr piece =>
      cases piece with
      | none => exact hRay i e j hj tip hP
      | some side =>
        have hSide : endpointLensUpper tip (Bool.xor tip side) = side := by
          cases tip <;> cases side <;> decide
        apply hEndpoint i e j hj tip (Bool.xor tip side) none
        simpa only [actualEndpointProfileParent,hSide] using hP
  | inr inner =>
    rcases inner with ⟨right,piece⟩
    cases piece with
    | inl tipPiece =>
      exact hEndpoint i e j hj tipPiece.1 right (some tipPiece.2) hP
    | inr splice =>
      exact hMiddle i e j hj right splice hP

end
end Nuttall.DeficitII
