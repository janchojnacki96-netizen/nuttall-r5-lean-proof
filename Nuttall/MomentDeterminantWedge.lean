import Nuttall.DiscreteContiguousMinors
import Nuttall.SignedTailDeterminant
import Nuttall.TailWronskianPersistence
import Nuttall.PhiPowerMoments

namespace Nuttall

open MeasureTheory Set

/-- Use integer indices so the negative moments in the preprint are exactly zero. -/
noncomputable def thetaEvenTailMoment (j : ℤ) : ℝ :=
  if j < 0 then 0 else psi (2*j.toNat+1) 0

noncomputable def thetaEvenTailDeterminant (n r : ℕ) : ℝ :=
  (Matrix.of (fun i j : Fin r => thetaEvenTailMoment ((n:ℤ)+j.val-i.val))).det

/-- The preprint's coefficient beta_j, with negative indices zero. -/
noncomputable def thetaEvenMoment (j : ℤ) : ℝ :=
  if j < 0 then 0 else
    (∫ u in Ioi (0:ℝ), u^(2*j.toNat)*W5.Phi u)/((2*j.toNat).factorial:ℝ)

theorem thetaEvenTailMoment_eq_moment (j : ℤ) :
    thetaEvenTailMoment j = thetaEvenMoment j := by
  by_cases hj : j < 0
  · simp [thetaEvenTailMoment,thetaEvenMoment,hj]
  · simp only [thetaEvenTailMoment,thetaEvenMoment,if_neg hj]
    rw [psi_succ_eq_phi_power_moment _ _ le_rfl,integral_Ici_eq_integral_Ioi]
    simp

/-- Nuttall's determinant in the preprint's indexing convention. -/
noncomputable def thetaMomentDeterminant (n r : ℕ) : ℝ :=
  (Matrix.of (fun i j : Fin r => thetaEvenMoment ((n:ℤ)+j.val-i.val))).det

private noncomputable def thetaWedgeFull (n N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j => psi (2*n+j.val-i.val+1) 0

/-- The contiguous-minor criterion, isolated as an explicit input until
the corresponding literature lemma is formalized. -/
def ContiguousMinorCriterionAt (N r : ℕ) : Prop :=
  ∀ A : Matrix (Fin N) (Fin N) ℝ,
    (∀ p : ℕ, 1 ≤ p → p ≤ r → ∀ (a b : ℕ) (_ha : a+p ≤ N) (_hb : b+p ≤ N),
      0 < (Matrix.of (fun i j : Fin p => A ⟨a+i.val, by omega⟩ ⟨b+j.val, by omega⟩)).det) →
    ∀ p : ℕ, 1 ≤ p → p ≤ r → ∀ u v : Fin p → Fin N,
      StrictMono u → StrictMono v → 0 < (A.submatrix u v).det

private theorem thetaWedge_contiguous_pos {n r p a b : ℕ}
    (hn : r ≤ n) (hp : 1 ≤ p) (hpr : p ≤ r)
    (ha : a+p ≤ 2*r-1) (hb : b+p ≤ 2*r-1)
    (hall : ∀ q : ℕ, 1 ≤ q → q ≤ r → signRegularWronskians (2*q) q) :
    0 < (Matrix.of (fun i j : Fin p =>
      thetaWedgeFull n (2*r-1) ⟨a+i.val,by omega⟩ ⟨b+j.val,by omega⟩)).det := by
  let l := 2*n+b-a
  let m := l+p
  let A : Matrix (Fin p) (Fin p) ℝ := Matrix.of (fun i j =>
    thetaWedgeFull n (2*r-1) ⟨a+i.val,by omega⟩ ⟨b+j.val,by omega⟩)
  have hl : p+1 ≤ l := by dsimp [l]; omega
  have hm : 2*p ≤ m := by dsimp [m]; omega
  have hder : 2*(p-1) ≤ m := by omega
  have hW : 0 < kernelMinorSign p * wronskian (psi m) p 0 :=
    (hall p hp hpr).mono_level hm p hp le_rfl 0 le_rfl
  change 0 < A.det
  have hA : A.transpose = Matrix.of (fun i j : Fin p => psi (m-(p-1)+i.val-j.val) 0) := by
    ext i j
    have hh : 2*n+(b+i.val)-(a+j.val)+1 = m-(p-1)+i.val-j.val := by
      dsimp [l,m]
      have := j.isLt
      omega
    simpa only [A,Matrix.transpose_apply,Matrix.of_apply,thetaWedgeFull,hh]
  rw [← Matrix.det_transpose A, hA, ← signed_wronskian_psi_eq_tail_det hder]
  exact hW

/-- The determinant wedge uses only the strict Wronskian bound, strict
tail persistence, and the independently stated contiguous-minor criterion. -/
theorem thetaEvenTailDeterminant_pos_of_wedge {n r : ℕ} (hr : 1 ≤ r) (hn : r ≤ n)
    (hall : ∀ q : ℕ, 1 ≤ q → q ≤ r → signRegularWronskians (2*q) q)
    (hcont : ContiguousMinorCriterionAt (2*r-1) r) :
    0 < thetaEvenTailDeterminant n r := by
  let u (i : Fin r) : Fin (2*r-1) := ⟨2*i.val, by have := i.isLt; omega⟩
  have hu : StrictMono u := by
    intro i j hij
    change 2*i.val < 2*j.val
    exact Nat.mul_lt_mul_of_pos_left hij (by decide)
  have hmin := hcont (thetaWedgeFull n (2*r-1))
    (fun p hp hpr a b ha hb => thetaWedge_contiguous_pos hn hp hpr ha hb hall)
    r hr le_rfl u u hu hu
  have he : (thetaWedgeFull n (2*r-1)).submatrix u u =
      Matrix.of (fun i j : Fin r => thetaEvenTailMoment ((n:ℤ)+j.val-i.val)) := by
    ext i j
    have hi := i.isLt
    have hj := j.isLt
    have hnon : 0 ≤ (n:ℤ)+j.val-i.val := by omega
    have hnat : ((n:ℤ)+j.val-i.val).toNat = n+j.val-i.val := by omega
    have hscale : 2*n+2*j.val-2*i.val+1 = 2*(n+j.val-i.val)+1 := by omega
    simp only [Matrix.submatrix_apply,thetaWedgeFull,Matrix.of_apply,u,thetaEvenTailMoment,
      if_neg (not_lt_of_ge hnon),hnat,hscale]
  rwa [he] at hmin

private theorem thetaWedge_contiguous_pos_with_offset {n r p a b : ℕ}
    (hn : r ≤ n) (hp : 1 ≤ p) (hpr : p ≤ r)
    (ha : a+p ≤ 2*r-1) (hb : b+p ≤ 2*r-1)
    (hall : ∀ p : ℕ, 1 ≤ p → p ≤ r → ∃ q : ℕ,
      p ≤ q ∧ 2*q ≤ 2*p+2*(n-r)+1 ∧ signRegularWronskians (2*q) q) :
    0 < (Matrix.of (fun i j : Fin p =>
      thetaWedgeFull n (2*r-1) ⟨a+i.val,by omega⟩ ⟨b+j.val,by omega⟩)).det := by
  let l := 2*n+b-a
  let m := l+p
  let A : Matrix (Fin p) (Fin p) ℝ := Matrix.of (fun i j =>
    thetaWedgeFull n (2*r-1) ⟨a+i.val,by omega⟩ ⟨b+j.val,by omega⟩)
  have hmargin : 2*p+2*(n-r)+1 ≤ m := by dsimp [m,l]; omega
  obtain ⟨q,hpq,hq,hWq⟩ := hall p hp hpr
  have hder : 2*(p-1) ≤ m := by omega
  have hW : 0 < kernelMinorSign p * wronskian (psi m) p 0 :=
    hWq.mono_level (hq.trans hmargin) p hp hpq 0 le_rfl
  change 0 < A.det
  have hA : A.transpose = Matrix.of (fun i j : Fin p => psi (m-(p-1)+i.val-j.val) 0) := by
    ext i j
    have hh : 2*n+(b+i.val)-(a+j.val)+1 = m-(p-1)+i.val-j.val := by
      dsimp [l,m]
      have := j.isLt
      omega
    simpa only [A,Matrix.transpose_apply,Matrix.of_apply,thetaWedgeFull,hh]
  rw [← Matrix.det_transpose A, hA, ← signed_wronskian_psi_eq_tail_det hder]
  exact hW

/-- The determinant wedge uses only the strict Wronskian bound, strict
tail persistence, and the independently stated contiguous-minor criterion. -/
theorem thetaEvenTailDeterminant_pos_of_wedge_with_offset {n r : ℕ} (hr : 1 ≤ r) (hn : r ≤ n)
    (hall : ∀ p : ℕ, 1 ≤ p → p ≤ r → ∃ q : ℕ,
      p ≤ q ∧ 2*q ≤ 2*p+2*(n-r)+1 ∧ signRegularWronskians (2*q) q)
    (hcont : ContiguousMinorCriterionAt (2*r-1) r) :
    0 < thetaEvenTailDeterminant n r := by
  let u (i : Fin r) : Fin (2*r-1) := ⟨2*i.val, by have := i.isLt; omega⟩
  have hu : StrictMono u := by
    intro i j hij
    change 2*i.val < 2*j.val
    exact Nat.mul_lt_mul_of_pos_left hij (by decide)
  have hmin := hcont (thetaWedgeFull n (2*r-1))
    (fun p hp hpr a b ha hb => thetaWedge_contiguous_pos_with_offset hn hp hpr ha hb hall)
    r hr le_rfl u u hu hu
  have he : (thetaWedgeFull n (2*r-1)).submatrix u u =
      Matrix.of (fun i j : Fin r => thetaEvenTailMoment ((n:ℤ)+j.val-i.val)) := by
    ext i j
    have hi := i.isLt
    have hj := j.isLt
    have hnon : 0 ≤ (n:ℤ)+j.val-i.val := by omega
    have hnat : ((n:ℤ)+j.val-i.val).toNat = n+j.val-i.val := by omega
    have hscale : 2*n+2*j.val-2*i.val+1 = 2*(n+j.val-i.val)+1 := by omega
    simp only [Matrix.submatrix_apply,thetaWedgeFull,Matrix.of_apply,u,thetaEvenTailMoment,
      if_neg (not_lt_of_ge hnon),hnat,hscale]
  rwa [he] at hmin

/-- The first row of the region theorem, conditional only on the already
isolated hypotheses (the central upper bound and the contiguous-minor lemma). -/
theorem thetaMomentDeterminant_pos_of_wedge {n r : ℕ} (hr : 1 ≤ r) (hn : r ≤ n)
    (hall : ∀ q : ℕ, 1 ≤ q → q ≤ r → signRegularWronskians (2*q) q)
    (hcont : ContiguousMinorCriterionAt (2*r-1) r) :
    0 < thetaMomentDeterminant n r := by
  have H := thetaEvenTailDeterminant_pos_of_wedge hr hn hall hcont
  unfold thetaEvenTailDeterminant at H
  simpa only [thetaEvenTailMoment_eq_moment,thetaMomentDeterminant] using H

/-- The discrete criterion is proved independently without a trust axiom. -/
theorem contiguousMinorCriterionAt (N r : ℕ) : ContiguousMinorCriterionAt N r := by
  intro A h p hp hpr u v hu hv
  exact submatrix_det_pos_of_solid_minors A h p hp hpr u v hu hv

/-- All shifts at least the rank are positive once the strict upper bound
is known through that rank. No results at larger ranks are needed. -/
theorem thetaMomentDeterminant_pos_of_wedge_of_signs {n r : ℕ}
    (hr : 1 ≤ r) (hn : r ≤ n)
    (hall : ∀ q : ℕ, 1 ≤ q → q ≤ r → signRegularWronskians (2*q) q) :
    0 < thetaMomentDeterminant n r :=
  thetaMomentDeterminant_pos_of_wedge hr hn hall (contiguousMinorCriterionAt _ _)

/-- A positive shift margin permits a verified larger rank to certify
a smaller contiguous minor by strict tail persistence. -/
theorem thetaMomentDeterminant_pos_of_wedge_with_offset {n r : ℕ}
    (hr : 1 ≤ r) (hn : r ≤ n)
    (hall : ∀ p : ℕ, 1 ≤ p → p ≤ r → ∃ q : ℕ,
      p ≤ q ∧ 2*q ≤ 2*p+2*(n-r)+1 ∧ signRegularWronskians (2*q) q) :
    0 < thetaMomentDeterminant n r := by
  have H := thetaEvenTailDeterminant_pos_of_wedge_with_offset hr hn hall
    (contiguousMinorCriterionAt _ _)
  unfold thetaEvenTailDeterminant at H
  simpa only [thetaEvenTailMoment_eq_moment,thetaMomentDeterminant] using H

#print axioms thetaMomentDeterminant_pos_of_wedge_with_offset

#print axioms contiguousMinorCriterionAt
#print axioms thetaMomentDeterminant_pos_of_wedge_of_signs

#print axioms thetaEvenTailDeterminant_pos_of_wedge

end Nuttall
