import Nuttall.ShiftParityNormTable

namespace Nuttall

open scoped Matrix.Norms.L2Operator

/-- The diagonal may be bounded in absolute value for the inexpensive
Schur test; only cells that fail this coarse test need signed sampling. -/
theorem abs_schurCentralDiag_le_bin {H j L l : ℕ} {d : ℝ}
    (hj₀ : 0 < j) (hj : j < H)
    (hlo : (j:ℝ)/(H:ℝ) ≤ d) (hhi : d ≤ ((j:ℝ)+1)/(H:ℝ))
    (hd : 0 < d) (hd₁ : d < 1) (hL : L ≤ 2*l) :
    |(shiftCore (2*l) (l+1) d * shiftSignMatrix (l+1)) (Fin.last l) (Fin.last l)| ≤
      (parityGaussianCachedUnit (parityLayerBinIndex H j L 0):ℝ)/parityGaussianScale := by
  let i := Fin.last l
  have hk : 2*((l+1)-1) ≤ 2*l := by omega
  have hi : ((2*l:ℕ):ℝ)/2-i.val ≤
      (((2*l)-2*((l+1)-1):ℕ):ℝ)/2+(0:ℕ)+2*(0:ℕ) := by
    simp only [i,Fin.val_last,show 2*l-2*(l+1-1)=0 by omega]
    push_cast
    ring_nf
    exact le_rfl
  have hcore := abs_shiftReflectionPower_entry_parityGaussian (p:=0) (a:=0) hd hd₁ hk i i hi hi
  rw [show 2*l-2*((l+1)-1) = 0 by omega] at hcore
  have hbin := parityLayerGaussianBin_sound (h:=0) (p:=0) (a:=0) (T:=0)
    (by omega : 0 < H) hj hlo hhi hd.le hd₁.le hL (by omega)
  rw [parityGaussianCachedUnit_eq]
  refine le_trans ?_ ((hcore.trans hbin).trans (parityGaussianBinUpper_le_units _))
  simp only [shiftSignMatrix,Matrix.mul_diagonal,abs_mul,abs_neg_one_pow,mul_one]
  rw [shiftCore_eq_scaled_reflectionPower hd.le hd₁ hk]
  simp only [Fin.val_last,show 2*l-(l+l)=0 by omega,pow_zero,one_mul,i]
  exact le_rfl

#print axioms abs_schurCentralDiag_le_bin

end Nuttall
