import Nuttall.DeficitIAiryExitShift
import Nuttall.DeficitIPhysicalYUSTipRow
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

namespace Nuttall.DeficitI

open Complex Airy Airy.Saddle
open scoped Matrix
noncomputable section

private abbrev lowerObliqueJump (k : ℂ) : Mat := !![1,0;k,1]

/-- On the incoming upper oblique ray, minus is the plus lens and
plus is exterior. On the incoming lower oblique ray, minus is
exterior and plus is the minus lens. -/
def physicalUpperObliqueRegion (upper side : Bool) : Option Bool :=
  if upper then (if side then none else some true)
  else (if side then some false else none)

private def physicalObliqueRay (upper : Bool) : Ray :=
  if upper then Ray.upperOblique else Ray.lowerOblique

theorem physicalOblique_YUS_jump (upper : Bool) (q : ℕ) (ell G f φ Y₁ Y₂ : ℂ) :
    let k := (f * Complex.exp ((q:ℂ)*φ))⁻¹
    let S := fun b => Matrix.replicateRow (Fin 1)
      (physicalYUSRow (physicalUpperObliqueRegion upper b) q ell G f φ Y₁ Y₂)
    S true = S false * lowerObliqueJump k := by
  intro k S
  let K := f⁻¹ * Complex.exp (-((q:ℂ)*φ))
  have hK : k = K := by
    dsimp only [k,K]
    rw [mul_inv_rev,Complex.exp_neg,mul_comm]
  have H (side : Bool) :=
    physicalYUSRow_entries (physicalUpperObliqueRegion upper side) q ell G f φ Y₁ Y₂
  have e (side : Bool) (j : Fin 2) :
      S side 0 j = physicalYUSRow (physicalUpperObliqueRegion upper side) q ell G f φ Y₁ Y₂ j := rfl
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply,Fin.sum_univ_two,e,lowerObliqueJump,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons,hK]
  · change S true 0 0 = S false 0 0 * 1 + S false 0 1 * K
    rw [e true 0, e false 0, e false 1, (H true).1, (H false).1, (H false).2]
    cases upper <;> simp [physicalUpperObliqueRegion,physicalSLensCoefficient,K] <;> ring
  · change S true 0 1 = S false 0 0 * 0 + S false 0 1 * 1
    rw [e true 1, e false 1, (H true).2, (H false).2]
    ring

/-- The common Airy tail on either actual oblique ray has exactly the
same lower triangular coefficient as the physical Y→U→S transform. -/
theorem physicalOblique_d7_tail_jump (upper : Bool) (z : ℂ) (θ : ℝ)
    (t f φ : ℂ) (q : ℕ) (ht : t ≠ 0) (hf : t^2 = f)
    (hφ : -(4/3:ℂ)*d7PolarPower ‖z‖ θ (3/2) = (q:ℂ)*φ) :
    d7TailInverse z θ t * (physicalObliqueRay upper).jump * d7Tail z θ t =
      lowerObliqueJump ((f * Complex.exp ((q:ℂ)*φ))⁻¹) := by
  have hq : (q:ℂ) = ((q:ℝ):ℂ) := by simp
  have hp := d7_exit_tail_jump z θ t f φ (q:ℝ) ht hf (by simpa only [hq] using hφ)
  rw [(d7_tail_same_trace_jumps z θ t ht).1] at hp
  have hp' := congrArg (fun M : Mat => M 0 1) hp
  change (t*d7ColumnExp z θ false)^2 = f * Complex.exp (((q:ℝ):ℂ)*φ) at hp'
  rw [← hq] at hp'
  have hr : (physicalObliqueRay upper).jump = Ray.upperOblique.jump := by
    cases upper <;> rfl
  rw [hr, (d7_tail_same_trace_jumps z θ t ht).2, hp'] <;> rfl

/-- Genuine ordinary model oblique banks. This is a pointwise
cancellation of the matched trace values, not a hypothesis of equal
H traces. Analytic/continuous trace producers can use a common E off
the cut; no statement at the tip is made. -/
theorem physicalOblique_H_cancel (upper : Bool) (q : ℕ)
    (E : Mat) (z : ℂ) (θ : ℝ) (t f φ ell G Y₁ Y₂ : ℂ)
    (ht : t ≠ 0) (hf : t^2 = f)
    (hφ : -(4/3:ℂ)*d7PolarPower ‖z‖ θ (3/2) = (q:ℂ)*φ)
    (hP : (E * physicalAiryMatrix z (physicalObliqueRay upper).minusSide *
      d7Tail z θ t).det ≠ 0) :
    let S := fun b => Matrix.replicateRow (Fin 1)
      (physicalYUSRow (physicalUpperObliqueRegion upper b) q ell G f φ Y₁ Y₂)
    let A := fun b => E *
      physicalAiryMatrix z (if b then (physicalObliqueRay upper).plusSide
        else (physicalObliqueRay upper).minusSide) * d7Tail z θ t
    S true * (A true)⁻¹ = S false * (A false)⁻¹ := by
  intro S A
  let k := (f*Complex.exp ((q:ℂ)*φ))⁻¹
  let J := lowerObliqueJump k
  let Ji := lowerObliqueJump (-k)
  have hs : S true = S false * J := physicalOblique_YUS_jump upper q ell G f φ Y₁ Y₂
  have hA : A true = A false * J := by
    have hTail := (d7Tail_inverse_pair z θ t ht).1
    have hJ : d7TailInverse z θ t * (physicalObliqueRay upper).jump * d7Tail z θ t = J :=
      physicalOblique_d7_tail_jump upper z θ t f φ q ht hf hφ
    change E * physicalAiryMatrix z (physicalObliqueRay upper).plusSide * d7Tail z θ t =
      E * physicalAiryMatrix z (physicalObliqueRay upper).minusSide * d7Tail z θ t * J
    rw [physicalAiryMatrix_jump z (physicalObliqueRay upper), ← hJ]
    calc
      _ = E * physicalAiryMatrix z (physicalObliqueRay upper).minusSide *
          (d7Tail z θ t * d7TailInverse z θ t) * (physicalObliqueRay upper).jump * d7Tail z θ t := by
            rw [hTail, mul_one]
            simp only [mul_assoc]
      _ = _ := by simp only [mul_assoc]
  have hj : J * Ji = 1 := by
    simp [J,Ji,lowerObliqueJump,Matrix.mul_fin_two,Matrix.one_fin_two]
  have hInv : (A false * J)⁻¹ = Ji * (A false)⁻¹ := by
    apply Matrix.inv_eq_right_inv
    rw [← Matrix.mul_assoc, Matrix.mul_assoc (A false) J Ji, hj, Matrix.mul_one]
    have hPminus : IsUnit (A false).det := isUnit_iff_ne_zero.mpr hP
    exact Matrix.mul_nonsing_inv (A false) hPminus
  rw [hs,hA,hInv,← Matrix.mul_assoc,Matrix.mul_assoc (S false) J Ji,hj,Matrix.mul_one]

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.physicalOblique_YUS_jump
#print axioms Nuttall.DeficitI.physicalOblique_d7_tail_jump
#print axioms Nuttall.DeficitI.physicalOblique_H_cancel
