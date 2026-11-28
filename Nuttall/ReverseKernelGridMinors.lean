import Nuttall.ReverseSignRegularity
import Nuttall.SignedTailDeterminant

namespace Nuttall

/-- Reversing the column nodes of a weakly reverse-sign-regular addition
kernel makes every minor covered by the kernel hypothesis nonnegative. -/
theorem reversedKernelGrid_minor_nonneg {f : ℝ → ℝ} {r m n p : ℕ}
    (hf : reverseSignRegular f r) (hp : 1 ≤ p) (hpr : p ≤ r)
    (x : Fin m → ℝ) (y : Fin n → ℝ) (hx : StrictMono x) (hy : StrictMono y)
    (hx₀ : ∀ i, 0 < x i) (hy₀ : ∀ j, 0 < y j)
    (rows : Fin p → Fin m) (cols : Fin p → Fin n)
    (hr : StrictMono rows) (hc : StrictMono cols) :
    0 ≤ (Matrix.of (fun (i j : Fin p) => f (x (rows i)+y (Fin.rev (cols j))))).det := by
  let xr (i : Fin p) := x (rows i)
  let yc (j : Fin p) := y (Fin.rev (cols (Fin.rev j)))
  let A := Matrix.of (fun (i j : Fin p) => f (xr i+yc j))
  have hyc : StrictMono yc := by
    intro i j hij
    apply hy
    apply Fin.rev_lt_rev.mpr
    exact hc (Fin.rev_lt_rev.mpr hij)
  have ha : 0 ≤ kernelMinorSign p * A.det :=
    hf p hp hpr xr yc (hx.comp hr) hyc (fun i => hx₀ (rows i))
      (fun j => hy₀ (Fin.rev (cols (Fin.rev j))))
  have hmat : (Matrix.of (fun (i j : Fin p) => f
        (x (rows i)+y (Fin.rev (cols j))))) = A.submatrix id Fin.revPerm := by
    ext i j
    simp only [A, xr, yc, Matrix.of_apply, Matrix.submatrix_apply, id_eq,
      Fin.revPerm_apply, Fin.rev_rev]
  have hsign : (((Equiv.Perm.sign (@Fin.revPerm p) : ℤˣ) : ℤ) : ℝ) =
      kernelMinorSign p := by
    rw [sign_revPerm]
    norm_num [kernelMinorSign, Units.val_pow_eq_pow_val]
  rw [hmat, Matrix.det_permute', hsign]
  exact ha

#print axioms reversedKernelGrid_minor_nonneg

end Nuttall
