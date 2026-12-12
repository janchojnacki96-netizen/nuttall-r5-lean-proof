import Nuttall.DeficitIActualStoppedHOldSourceSortedBankBundle
import Nuttall.DeficitIActualStoppedEndpointSortedBothOrdinaryBanks
import Nuttall.DeficitIActualStoppedHSortedNativeEdgeFluxFromActualNormalProbes

namespace Nuttall.DeficitI
open Complex Set Filter MeasureTheory LensCommonCollar TruncatedDeformation
open scoped Topology Interval Matrix
noncomputable section

set_option maxHeartbeats 1700000 in
/-- Dispatch both strict physical banks of every genuine native edge
in a trimmed augmented slab. The exact dependent native index is
retained; the five inputs correspond to circle, ray, collar,
turn/parallel, and middle/splice. No radius or physical branch
is inferred from a numerical tag without its source receipt. -/
theorem actual_stopped_H_one_augmented_band_native_ordinary_banks
    (E : Bool→CauchyLensEndpointAssemblyData) (Q : Scales) (F : Bool→ℂ→ℂ)
    (q p : ℕ) (a b u h R lam d ε ρ : ℝ) (χ : ℝ→ℝ) (c : Fin p→ℂ) (ell : ℂ)
    (M : Bool→D8StoppedLipParent→CauchyAnalyticSource) (Rarc : D8StoppedArcRefinement M)
    {n : ℕ} (X : Fin (n+2)→ℝ→ℝ) (label : Fin n→D8AugmentedHeightParent E M Rarc)
    (α β : ℝ) (k : Fin 2) :
    let H := fun z => (d8ActualStoppedH E Q F q p a b u h R lam d ε ρ χ c ell z).ofLp k
    let bank := fun (i : Fin n) =>
      ∀ y∈Icc α β, ∃ w e : ℂ,
        Tendsto H (𝓝[{z : ℂ | z.re<X i.castSucc.succ z.im}] (cartPoint (X i.castSucc.succ y) y)) (𝓝 w) ∧
        Tendsto H (𝓝[{z : ℂ | X i.castSucc.succ z.im<z.re}] (cartPoint (X i.castSucc.succ y) y)) (𝓝 e)
    (∀ i j tip circ, label i=Sum.inl j → j.1=Sum.inl (tip,Sum.inl circ) → bank i) →
    (∀ i j tip, label i=Sum.inl j → j.1=Sum.inl (tip,Sum.inr none) → bank i) →
    (∀ i j tip collar, label i=Sum.inl j → j.1=Sum.inl (tip,Sum.inr (some collar)) → bank i) →
    (∀ i j right tip parallel, label i=Sum.inl j → j.1=Sum.inr (right,Sum.inl (tip,parallel)) → bank i) →
    (∀ i j right splice, label i=Sum.inl j → j.1=Sum.inr (right,Sum.inr splice) → bank i) →
    ∀ i j, label i=Sum.inl j → bank i := by
  intro H bank hCircle hRay hCollar hTurn hMiddle i j he
  rcases h : j.1 with ⟨tip,k⟩|⟨right,k⟩
  · rcases k with circle|old
    · exact hCircle i j tip circle he h
    · cases old with
      | none => exact hRay i j tip he h
      | some collar => exact hCollar i j tip collar he h
  · rcases k with ⟨tip,parallel⟩|splice
    · exact hTurn i j right tip parallel he h
    · exact hMiddle i j right splice he h

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_stopped_H_one_augmented_band_native_ordinary_banks
