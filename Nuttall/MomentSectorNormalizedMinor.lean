import Nuttall.MomentDeterminantWedge
import Nuttall.ToeplitzCoefficientScaling
import Nuttall.ShiftedToeplitzSection

namespace Nuttall

open Matrix

/-- The positive normalizing factors in the manuscript can be
removed from a shifted coefficient minor exactly. -/
theorem shiftedToeplitzBlock_scaled_moments (c d : ℝ) (hd : 0 < d) (n r : ℕ) :
    (shiftedToeplitzBlock (fun j => c*d^j*thetaEvenMoment (j:ℤ)) n r).det =
      c^r*d^(n*r)*thetaMomentDeterminant n r := by
  have hneg : ∀ j < 0, thetaEvenMoment j = 0 := by
    intro j hj
    simp [thetaEvenMoment,hj]
  simpa only [zpow_natCast,thetaMomentDeterminant] using
    shiftedToeplitzBlock_scaled_coefficients thetaEvenMoment hneg c d hd n r

theorem thetaMomentDeterminant_pos_of_normalized_section {c d : ℝ}
    (hc : 0 < c) (hd : 0 < d) {r m n : ℕ} (hm : r+n ≤ m)
    (a : ℕ → ℝ) (ha : ∀ j, a j = c*d^j*thetaEvenMoment (j:ℤ))
    (hpos :
      let row (i : Fin r) : Fin m := ⟨i.val,by have := i.isLt; omega⟩
      let col (i : Fin r) : Fin m := ⟨i.val+n,by have := i.isLt; omega⟩
      0 < ((upperToeplitz m a).submatrix row col).det) :
    0 < thetaMomentDeterminant n r := by
  have H := shiftedToeplitzBlock_eq_upperSection a hm
  dsimp only at H hpos
  have hpos' : 0 < (shiftedToeplitzBlock a n r).det := by
    rw [H]
    exact hpos
  have ha' : a = fun j : ℕ => c*d^j*thetaEvenMoment (j:ℤ) := funext ha
  rw [ha',shiftedToeplitzBlock_scaled_moments c d hd n r] at hpos'
  exact (mul_pos_iff_of_pos_left (by positivity)).mp hpos'

#print axioms thetaMomentDeterminant_pos_of_normalized_section

end Nuttall
