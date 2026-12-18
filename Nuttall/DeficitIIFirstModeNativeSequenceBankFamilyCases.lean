import Nuttall.DeficitIIFirstModeSquareBandReceiptsFromSourceSequence

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Nuttall.DeficitI
open scoped Topology Matrix
noncomputable section
set_option autoImplicit false

/-- The row jump and both normal limits use these same L² traces
on the entire native arclength support. -/
def FirstModeNativeSequenceBankPair
    (G : D10ActualStoppedContour)
    (circle : Bool → ℝ) (kind : Bool → D8StoppedLipParent → D8StoppedContinuationDirection)
    (κ : ℕ → ℝ) (H : ℂ → D8Row)
    (j : D8StoppedArcIndex G.E G.N G.R)
    (Δ : ℝ → D8JumpMatrix) (Hp Hm : ℝ → D8Row) : Prop :=
  let A := d10StoppedSource G.E G.N G.R j
  let μ := (volume : Measure ℝ).restrict A.support
  MemLp Hp 2 μ ∧ MemLp Hm 2 μ ∧
  ∀ᵐ s ∂μ, Hp s = d8RowMul (Hm s) (1+Δ s) ∧
    Tendsto (fun n => H (d10StoppedProbe circle kind 1 (κ n) j s)) atTop (𝓝 (Hp s)) ∧
    Tendsto (fun n => H (d10StoppedProbe circle kind (-1) (κ n) j s)) atTop (𝓝 (Hm s))

/-- Select one full native source family from the actual collar,
circle, ray, turn/parallel and middle/splice cases. The choice retains
the original dependent native index and prescribed jump, not a padded
carrier or an independent selection on each square edge. -/
theorem firstMode_native_sequence_bank_family_of_physical_cases
    (G : D10ActualStoppedContour)
    (circle : Bool → ℝ) (kind : Bool → D8StoppedLipParent → D8StoppedContinuationDirection)
    (κ : ℕ → ℝ) (H : ℂ → D8Row)
    (Δ : D8StoppedArcIndex G.E G.N G.R → ℝ → D8JumpMatrix) :
    let Native := D8StoppedArcIndex G.E G.N G.R
    let B := fun (j : Native) => ∃ Hp Hm, FirstModeNativeSequenceBankPair G circle kind κ H j (Δ j) Hp Hm
    (∀ (tip : Bool) (k : Fin 24)
      (i : Fin (d8StoppedArcParents G.E G.N G.R (Sum.inl (tip,Sum.inl k))).count),
      B ⟨Sum.inl (tip,Sum.inl k),i⟩) →
    (∀ (tip : Bool)
      (i : Fin (d8StoppedArcParents G.E G.N G.R (Sum.inl (tip,Sum.inr none))).count),
      B ⟨Sum.inl (tip,Sum.inr none),i⟩) →
    (∀ (tip collar : Bool)
      (i : Fin (d8StoppedArcParents G.E G.N G.R (Sum.inl (tip,Sum.inr (some collar)))).count),
      B ⟨Sum.inl (tip,Sum.inr (some collar)),i⟩) →
    (∀ (bank tip parallel : Bool)
      (i : Fin (G.R bank (Sum.inl (tip,parallel))).cells.count),
      B ⟨Sum.inr (bank,Sum.inl (tip,parallel)),i⟩) →
    (∀ (bank : Bool) (splice : Option Bool)
      (i : Fin (G.R bank (Sum.inr splice)).cells.count),
      B ⟨Sum.inr (bank,Sum.inr splice),i⟩) →
    ∃ Hplus Hminus : Native → ℝ → D8Row, ∀ j,
      FirstModeNativeSequenceBankPair G circle kind κ H j (Δ j) (Hplus j) (Hminus j) := by
  intro Native B hCircle hRay hCollar hEndpoint hMiddle
  have h (j : Native) : B j := by
    rcases j with ⟨parent,i⟩
    rcases parent with ⟨tip,k⟩|⟨bank,k⟩
    · rcases k with cell|o
      · exact hCircle tip cell i
      · cases o with
        | none => exact hRay tip i
        | some collar => exact hCollar tip collar i
    · rcases k with ⟨tip,parallel⟩|splice
      · exact hEndpoint bank tip parallel i
      · exact hMiddle bank splice i
  choose Hp Hm hBank using h
  exact ⟨Hp,Hm,hBank⟩

end
end Nuttall.DeficitII
