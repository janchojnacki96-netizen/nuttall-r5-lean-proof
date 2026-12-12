import Nuttall.DeficitILensCommonCollar
import Mathlib.Tactic.Linarith

namespace Nuttall.DeficitI
open Complex Set
open LensCommonCollar LensHorizontalOverlap
noncomputable section

/-- On the actual same-C44 axis strip the quantitative chart already
separates the ordinary two negative-ray banks. This holds at every
height in the identified axis band and on both physical tips. -/
theorem actual_K_axis_strip_model_bank_sides
    {q : LensCommonCollar.Scales} {A : ℂ}
    {F FPrime FSecond Z ZPrime : ℂ→ℂ} {σ : ℝ}
    (D : LensCommonCollar.Chart q A F FPrime FSecond Z ZPrime σ)
    (χ : ℝ→ℝ)
    (hχ : ∀ t ∈ Icc q.t₀ q.t₁, graphPoint χ (Z (-(t:ℂ))).im = Z (-(t:ℂ)))
    {y d : ℝ} (hy : y ∈ axisHeights q Z) (hd : d ∈ Icc (-q.η) q.η) :
    (d < 0 → (-σ)*(F (shiftedPoint χ y d)).im < 0) ∧
    (0 < d → 0 < (-σ)*(F (shiftedPoint χ y d)).im) := by
  have B := D.horizontalStrip_of_axis χ hχ
  have h0 : (0:ℝ) ∈ Icc (-q.η) q.η :=
    ⟨neg_nonpos.mpr q.η_pos.le,q.η_pos.le⟩
  have hz : signedHeight F χ (-σ) y 0=0 := by
    simp only [signedHeight, B.zero_height y hy, mul_zero]
  constructor
  · intro h
    have H := (horizontalStrip_increment B hy hd h0 h.le).1
    rw [hz,zero_sub,zero_sub] at H
    have hp : 0 < q.m*(-d) := mul_pos q.m_pos (neg_pos.mpr h)
    exact neg_pos.mp (hp.trans_le H)
  · intro h
    have H := (horizontalStrip_increment B hy h0 hd h.le).1
    rw [hz,sub_zero,sub_zero] at H
    exact (mul_pos q.m_pos h).trans_le H

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_K_axis_strip_model_bank_sides
