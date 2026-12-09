import Nuttall.Literature.Andreief
import Nuttall.TripleDeterminantSymmetry
import Mathlib.MeasureTheory.Integral.Prod

namespace Nuttall

open MeasureTheory

/-- Two uses of the same single Andréief identity. The integrability
hypotheses are exactly the paired-product assumptions for those uses;
a separate integrability lemma is needed to exchange the two integrals. -/
theorem double_andreief {n : ℕ} (μ ν : Measure ℝ) [SigmaFinite μ] [SigmaFinite ν]
    (p q : Fin n → ℝ → ℝ) (F : ℝ → ℝ → ℝ)
    (hy : ∀ x j, Integrable (fun y => F x y*q j y) ν)
    (hx : ∀ i j, Integrable (fun x => p i x*(∫ y,F x y*q j y ∂ν)) μ) :
    (n.factorial:ℝ)^2 *
      (Matrix.of (fun i j : Fin n => ∫ x,p i x*(∫ y,F x y*q j y ∂ν) ∂μ)).det =
      ∫ x, ∫ y,tripleDeterminant p q F x y ∂Measure.pi (fun _ => ν) ∂Measure.pi (fun _ => μ) := by
  let Q (j : Fin n) (x : ℝ) : ℝ := ∫ y,F x y*q j y ∂ν
  let A (x : Fin n → ℝ) : ℝ := (Matrix.of (fun i j : Fin n => p i (x j))).det
  let C (x : Fin n → ℝ) : ℝ := (Matrix.of (fun i j : Fin n => Q i (x j))).det
  let B : ℝ := (Matrix.of (fun i j : Fin n => ∫ x,p i x*Q j x ∂μ)).det
  have H := Literature.andreief μ p Q hx
  change (n.factorial:ℝ)*B = ∫ x,A x*C x ∂Measure.pi (fun _ => μ) at H
  change (n.factorial:ℝ)^2*B = _
  rw [pow_two,mul_assoc,H,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  have J := Literature.andreief ν (fun i : Fin n => F (x i)) q (fun i j => hy (x i) j)
  have ht : (Matrix.of (fun i j : Fin n => ∫ y,F (x i) y*q j y ∂ν)).det = C x := by
    rw [← Matrix.det_transpose]
    rfl
  change (n.factorial:ℝ)*(A x*C x) = _
  rw [show (n.factorial:ℝ)*(A x*C x) = A x*((n.factorial:ℝ)*C x) by ring,← ht,J,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  simp only [tripleDeterminant,A,Matrix.of_apply]
  have hs : (Matrix.of (fun i j : Fin n => q i (y j))).det =
      (Matrix.of (fun i j : Fin n => q j (y i))).det := by
    rw [← Matrix.det_transpose]
    rfl
  rw [hs]
  ring

#print axioms double_andreief

end Nuttall
