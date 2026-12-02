import Nuttall.ShiftParityLayerCore

namespace Nuttall

open scoped Matrix.Norms.L2Operator

/-- Enlarging the leading block shifts its reverse-distance parity labels.
The original block is a compression of the corresponding enlarged block. -/
theorem norm_shiftLayerParity_le_enlarge {M k p : ℕ} (hk : 0 < k)
    (hp : p ≤ 1) (q : ℕ) (d : ℝ) :
    ‖shiftLayerParity M k p d‖ ≤ ‖shiftLayerParity M (k+q) ((p+q)%2) d‖ := by
  let f : Fin k ↪ Fin (k+q) :=
    ⟨Fin.castLE (by omega), Fin.castLE_injective (by omega)⟩
  have hlabel (i : Fin k) : ((k+q)-1-(f i).val)%2 = (p+q)%2 ↔ (k-1-i.val)%2 = p := by
    have := i.isLt
    change (k+q-1-i.val)%2 = (p+q)%2 ↔ (k-1-i.val)%2 = p
    omega
  have heq : shiftLayerParity M k p d =
      (shiftLayerParity M (k+q) ((p+q)%2) d).submatrix f f := by
    ext i j
    simp only [shiftLayerParity, Matrix.submatrix_apply, Matrix.of_apply, hlabel]
    rfl
  rw [heq]
  exact norm_submatrix_le _ f

/-- For any deficit bucket, four starting layers suffice. In each parity the
remaining blocks are compressions of one of these four at the same degree. -/
theorem exists_shiftLayerParity_bucket_compression {M k p lower : ℕ}
    (hk : 0 < k) (hM : 2*(k-1) ≤ M) (hp : p ≤ 1)
    (hlower : lower ≤ M-2*(k-1)+2*p) (d : ℝ) :
    ∃ k' p' : ℕ, 0 < k' ∧ 2*(k'-1) ≤ M ∧ p' ≤ 1 ∧
      lower ≤ M-2*(k'-1)+2*p' ∧ M-2*(k'-1)+2*p' < lower+4 ∧
      ‖shiftLayerParity M k p d‖ ≤ ‖shiftLayerParity M k' p' d‖ := by
  let h := M-2*(k-1)
  let r := lower+(h+2*p-lower)%4
  let e := (h+2*p-lower)/4
  have hr₀ : lower ≤ r := by dsimp [r]; omega
  have hr₁ : r < lower+4 := by dsimp [r]; omega
  have hrep : h+2*p = r+4*e := by dsimp [r,e]; change lower ≤ h+2*p at hlower; omega
  by_cases he : e = 0
  · have H : h+2*p = r := by omega
    exact ⟨k,p,hk,hM,hp,by change lower ≤ h+2*p; omega,
      by change h+2*p < lower+4; omega,le_rfl⟩
  · let q := 2*e-p
    have hq : 2*q ≤ h := by dsimp [q]; omega
    have hk' : 0 < k+q := by omega
    have hM' : 2*(k+q-1) ≤ M := by dsimp [h] at hq; omega
    have hp' : (p+q)%2 = 0 := by dsimp [q]; omega
    have hstart : M-2*(k+q-1)+2*((p+q)%2) = r := by
      rw [hp']
      have hd : M-2*(k+q-1) = h-2*q := by dsimp [h]; omega
      rw [hd]
      dsimp [q]
      omega
    refine ⟨k+q,(p+q)%2,hk',hM',by omega,?_,?_,norm_shiftLayerParity_le_enlarge hk hp q d⟩
    · rwa [hstart]
    · rwa [hstart]

#print axioms norm_shiftLayerParity_le_enlarge
#print axioms exists_shiftLayerParity_bucket_compression

end Nuttall
