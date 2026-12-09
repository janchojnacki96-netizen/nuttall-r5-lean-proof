import Nuttall.LimitTwoJacobiPhysical
import Nuttall.LimitTwoMellinFrozenSymbol

/-! Transfer the actual Jacobi strip to the normalized critical
Mellin symbol, not just to the characteristic polynomial in isolation. -/
namespace Nuttall.LimitTwo
open MeasureTheory Set Filter Matrix
open scoped Matrix.Norms.L2Operator

theorem thetaJacobi_charpoly_eval_eq_full_mellin_symbol_of_RR {q r : ℕ}
    (hRR : reverseSignRegular (psi (2*q)) r) (hr : q < r)
    {t : ℝ} (ht : 0 < t) {z : ℂ} (hz : z ≠ 0) :
    (thetaJacobi q t).charpoly.eval z =
      z^q*frozenThetaInverseSymbol (Finset.range (q+1)) q t z := by
  have h : wronskian (psi (2*q)) q t ≠ 0 := (mul_ne_zero_iff.mp
    (signed_wronskian_psi_of_reverseSignRegular hRR (by omega : q ≤ 2*q+1) hr ht).ne').2
  rw [full_frozenThetaInverseSymbol_eq_criticalJet h hz]
  exact thetaJacobi_charpoly_eval_eq_criticalJet_of_RR hRR hr ht z

/-- The actual symbol in exact (11.1) is zero-free on the same two half
planes in (9.1). In particular, the lower bound on distance to the strip
can now be used for the physical Mellin amplitude. -/
theorem eventually_frozenThetaInverseSymbol_ne_zero_of_RR (T : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℕ in atTop,
      ∀ r > q+1, reverseSignRegular (psi (2*q)) r → ∀ t ∈ Ioc (0:ℝ) T,
        ∀ z : ℂ, 2*(C*(q:ℝ)/Real.log q) < |z.im| →
          frozenThetaInverseSymbol (Finset.range (q+1)) q t z ≠ 0 := by
  obtain ⟨C,hC,H⟩ := eventually_thetaJacobi_strip_resolvent_of_RR T
  refine ⟨C,hC,?_⟩
  filter_upwards [H,eventually_ge_atTop (2:ℕ)] with q Hq hq r hr hRR t ht z hz hZero
  have hR : 0 ≤ C*(q:ℝ)/Real.log q :=
    div_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast (show 1≤q by omega)))
  have hz' : z ≠ 0 := by
    rintro rfl
    simp only [Complex.zero_im,abs_zero] at hz
    linarith only [hR,hz]
  have h := (Hq r hr hRR t ht).1 z
    (by rw [thetaJacobi_charpoly_eval_eq_full_mellin_symbol_of_RR hRR (by omega) ht.1 hz',hZero,mul_zero])
  exact (not_le_of_gt hz) h

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.thetaJacobi_charpoly_eval_eq_full_mellin_symbol_of_RR
#print axioms Nuttall.LimitTwo.eventually_frozenThetaInverseSymbol_ne_zero_of_RR
