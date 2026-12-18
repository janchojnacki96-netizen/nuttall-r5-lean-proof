import Nuttall.DeficitIIFirstModePhysicalNativeJumpFamily
import Nuttall.DeficitIIFirstModeNativeSequenceBankFamilyCases

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Nuttall.DeficitI
open scoped Topology Matrix
noncomputable section
set_option autoImplicit false

/-- Turn the two actual vector-coordinate circle limits (given in the
physical circle estimate) into the same row-valued, signed sequence
receipt used by the assembled contour. -/
theorem firstMode_native_circle_sequence_pair_of_coordinate_banks
    (G : D10ActualStoppedContour) (q : ℕ) (a b u h R lam d ε : ℝ)
    (χ : ℝ → ℝ) (circle : Bool → ℝ) (kind : Bool → D8StoppedLipParent → D8StoppedContinuationDirection)
    (κ : ℕ → ℝ) (hκ : Tendsto κ atTop (𝓝[>] (0:ℝ)))
    (H : ℂ → D8Row)
    (tip : Bool) (cell : Fin 24)
    (child : Fin (d8StoppedArcParents G.E G.N G.R (Sum.inl (tip,.inl cell))).count)
    (bank : Bool → ℝ → D8Row) :
    let j : D8StoppedArcIndex G.E G.N G.R := ⟨Sum.inl (tip,.inl cell),child⟩
    let A := d10StoppedSource G.E G.N G.R j
    let V := (volume : Measure ℝ).restrict A.support
    let P := fun (side : Bool) v s => d10StoppedProbe circle kind (if side then 1 else -1) v j s
    (∀ side, MemLp (bank side) 2 V) →
    (∀ side, ∀ᵐ s ∂V, Tendsto (fun v => (H (P side v s)).ofLp)
      (𝓝[>] (0:ℝ)) (𝓝 ((bank side s).ofLp))) →
    (∀ᵐ s ∂V, bank true s = d8RowMul (bank false s)
      (1+(firstModeStoppedCircleJump G q a b u h R lam d ε χ
        tip (decide (circle tip=1)) (A.point s)-1))) →
    FirstModeNativeSequenceBankPair G circle kind κ H j
      (firstModePhysicalNativeJumpFamily G q a b u h R lam d ε χ circle j)
      (bank true) (bank false) := by
  intro j A V P hLp hLimit hJump
  refine ⟨hLp true,hLp false,?_⟩
  filter_upwards [hLimit true,hLimit false,hJump] with s hPlus hMinus hJ
  have turn (g : ℝ → D8Row) (v : D8Row)
      (hv : Tendsto (fun t => (g t).ofLp) (𝓝[>] (0:ℝ)) (𝓝 v.ofLp)) :
      Tendsto (fun n => g (κ n)) atTop (𝓝 v) :=
    ((PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℂ)).continuousAt.tendsto.comp hv).comp hκ
  exact ⟨hJ,turn _ _ hPlus,turn _ _ hMinus⟩

end
end Nuttall.DeficitII
