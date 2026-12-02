import Nuttall.DiscreteInitialMinorCriterion

namespace Nuttall

open scoped BigOperators

/-- Strict positivity of all solid minors through order r implies strict
positivity of all minors through that order. Apply the one-dimensional
initial-minor criterion first to column selections and then to row selections. -/
theorem submatrix_det_pos_of_solid_minors {N r : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ)
    (hsolid : ∀ p : ℕ, 1 ≤ p → p ≤ r → ∀ (a b : ℕ) (_ha : a+p ≤ N) (_hb : b+p ≤ N),
      0 < (Matrix.of (fun i j : Fin p => A ⟨a+i.val, by omega⟩ ⟨b+j.val, by omega⟩)).det)
    (p : ℕ) (hp : 1 ≤ p) (hpr : p ≤ r) (u v : Fin p → Fin N)
    (hu : StrictMono u) (hv : StrictMono v) :
    0 < (A.submatrix u v).det := by
  have hrows (q : ℕ) (hq : 1 ≤ q) (hqr : q ≤ r) (a : ℕ) (ha : a+q ≤ N)
      (w : Fin q → Fin N) (hw : StrictMono w) :
      0 < (Matrix.of (fun i j : Fin q => A ⟨a+i.val, by omega⟩ (w j))).det := by
    let f (x : ℕ) (j : Fin q) : ℝ :=
      if hx : x < N then A ⟨a+j.val, by omega⟩ ⟨x,hx⟩ else 0
    have H := det_pos_of_discrete_initial_minors q N f ?_ (fun i => (w i).val)
      (fun i j hij => hw hij) (fun i => (w i).isLt)
    · rw [← Matrix.det_transpose]
      have he : (Matrix.of (fun i j : Fin q => A ⟨a+i.val, by omega⟩ (w j))).transpose =
          Matrix.of (fun i j => f (w i).val j) := by
        ext i j
        simp [Matrix.of_apply,f,(w i).isLt]
      rwa [he]
    · intro s hs hs₀ b hb
      have h := hsolid s (by omega) (by omega) a b (by omega) hb
      rw [← Matrix.det_transpose] at h
      change 0 < (Matrix.of (fun i j : Fin s => f (b+i.val) (Fin.castLE hs j))).det
      have he : (Matrix.of (fun i j : Fin s => A ⟨a+i.val,by omega⟩ ⟨b+j.val,by omega⟩)).transpose =
          Matrix.of (fun i j : Fin s => f (b+i.val) (Fin.castLE hs j)) := by
        ext i j
        have hi : b+i.val < N := by omega
        simp [Matrix.of_apply,f,hi]
      rwa [he] at h
  let g (x : ℕ) (j : Fin p) : ℝ := if hx : x < N then A ⟨x,hx⟩ (v j) else 0
  have H := det_pos_of_discrete_initial_minors p N g ?_ (fun i => (u i).val)
    (fun i j hij => hu hij) (fun i => (u i).isLt)
  · have he : A.submatrix u v = Matrix.of (fun i j => g (u i).val j) := by
      ext i j
      simp [Matrix.submatrix_apply, Matrix.of_apply, g, (u i).isLt]
    rwa [he]
  · intro s hs hs₀ a ha
    have hw : StrictMono (fun j : Fin s => v (Fin.castLE hs j)) := by
      intro i j hij
      exact hv hij
    have h := hrows s (by omega) (by omega) a ha _ hw
    change 0 < (Matrix.of (fun i j : Fin s => g (a+i.val) (Fin.castLE hs j))).det
    have he : Matrix.of (fun i j : Fin s => A ⟨a+i.val, by omega⟩ (v (Fin.castLE hs j))) =
        Matrix.of (fun i j : Fin s => g (a+i.val) (Fin.castLE hs j)) := by
      ext i j
      have hi : a+i.val < N := by omega
      simp [Matrix.of_apply,g,hi]
    rwa [he] at h

#print axioms submatrix_det_pos_of_solid_minors

end Nuttall
