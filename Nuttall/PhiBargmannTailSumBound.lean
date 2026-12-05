import Nuttall.MatrixFrobeniusSandwichBound
import Nuttall.PhiBargmannTailPerturbation
import Nuttall.PhiGeneralTailEnvelope
import Mathlib.Analysis.Normed.Group.InfiniteSum

namespace Nuttall

open scoped Matrix.Norms.Frobenius

noncomputable section

/-- Norm control on the Gaussian blocks gives absolute summability
and total perturbation below one in the manuscript's normalized basis. -/
theorem phiBargmann_tailNorm_summable_lt_one {p : ℕ} {X : ℝ}
    (hX : 144 ≤ X) (hp : (p:ℝ) ≤ X)
    (S : Matrix (Fin p) (Fin p) ℝ)
    (hGram : S*S.transpose = Matrix.diagonal (fun i : Fin p => (i.val:ℝ)))
    (G : ℕ → Matrix (Fin p) (Fin p) ℝ)
    (hG : ∀ k, ‖G k‖ ≤ 3*Real.exp (-(((k:ℝ)+2)^2/12)*X)) :
    let P : Matrix (Fin p) (Fin p) ℝ := 1+(Real.sqrt X)⁻¹ • S
    let B (k : ℕ) :=
      let q := ((k:ℝ)+2)^2
      q • ((2*q*X) • (P*G k*P.transpose) - (3:ℝ) • G k)
    (Summable fun k => ‖B k‖) ∧ ‖∑' k, B k‖ < 1 := by
  intro P B
  have hx : 0 < X := by linarith
  have hB (k : ℕ) : ‖B k‖ ≤ phiGeneralTailEnvelope X k := by
    let q := ((k:ℝ)+2)^2
    have hq : 4 ≤ q := by
      dsimp [q]
      have hk := Nat.cast_nonneg (α:=ℝ) k
      nlinarith only [hk, sq_nonneg (k:ℝ)]
    have hP : ‖P*G k*P.transpose‖ ≤ 4*‖G k‖ :=
      bargmann_frobenius_sandwich_le S (G k) hGram hx hp
    rw [phiGeneralTailEnvelope_eq]
    convert phiBargmann_tailTerm_frobenius_le P (G k) hq (by linarith) hP (hG k) using 1
    dsimp [q]
    ring_nf
  obtain ⟨hs,hlt⟩ := phiGeneralTailEnvelope_summable_le hX
  have hsum : Summable fun k => ‖B k‖ := hs.of_nonneg_of_le (fun _ => norm_nonneg _) hB
  refine ⟨hsum, (norm_tsum_le_tsum_norm hsum).trans_lt ?_⟩
  exact (hsum.tsum_le_tsum hB hs).trans_lt hlt

#print axioms phiBargmann_tailNorm_summable_lt_one

end
end Nuttall
