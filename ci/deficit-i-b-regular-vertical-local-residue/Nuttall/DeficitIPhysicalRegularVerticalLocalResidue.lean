import Nuttall.DeficitICauchyGraphWeightedResidue

/-! Signed residue on the finite straight section of the actual upward
vertical ray, obtained by a right detour. The west value is the detour
value, the east value subtracts the true density F; no trace assumed. -/
namespace Nuttall.DeficitI

open Complex Set MeasureTheory TruncatedDeformation
open scoped Interval
noncomputable section

theorem physical_regular_vertical_local_residue
    {a c η δ : ℝ} {F : ℂ → ℂ} {U : Set ℂ}
    (hη : 0 < η) (hδ : 0 < δ) (hU : IsOpen U)
    (hF : DifferentiableOn ℂ F U)
    (hBox : {z : ℂ | z.im ∈ Icc (c-η) (c+η) ∧ z.re ∈ Icc a (a+δ)} ⊆ U) :
    let Y (w : ℂ) := (2*(Real.pi:ℂ)*I)⁻¹*
      (∫ y in (c-η)..(c+η), F (cartPoint a y)/(cartPoint a y-w)*I)
    let T (w : ℂ) := (2*(Real.pi:ℂ)*I)⁻¹*
      (graphHorizontal (fun z => F z/(z-w)) (c-η) a (a+δ) -
       graphHorizontal (fun z => F z/(z-w)) (c+η) a (a+δ) +
       graphUpward (fun z => F z/(z-w)) (c-η) (c+η) (fun _ => a+δ) (fun _ => 0))
    (∀ w, w.re < a → Y w = T w) ∧
      (∀ w, c-η < w.im → w.im < c+η → a < w.re → w.re < a+δ →
        Y w = T w-F w) := by
  intro Y T
  let L : ℝ → ℝ := fun _ => a
  let R : ℝ → ℝ := fun _ => a+δ
  let z₀ : ℝ → ℝ := fun _ => 0
  let k : ℂ := (2*(Real.pi:ℂ)*I)⁻¹
  have hk : 2*(Real.pi:ℂ)*I ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  have hDL : ∀ y ∈ Icc (c-η) (c+η), HasDerivAt L (z₀ y) y := by
    intro y _
    exact hasDerivAt_const y a
  have hDR : ∀ y ∈ Icc (c-η) (c+η), HasDerivAt R (z₀ y) y := by
    intro y _
    exact hasDerivAt_const y (a+δ)
  have hd₀ : ∀ y ∈ Ioo (c-η) (c+η), HasDerivAt z₀ (z₀ y) y := by
    intro y _
    exact hasDerivAt_const y (0:ℝ)
  have hc : ContinuousOn z₀ (Icc (c-η) (c+η)) := continuousOn_const
  have hwidth : ∀ y ∈ Icc (c-η) (c+η), L y < R y := by
    intro y _
    change a < a+δ
    linarith
  have hlocal (w : ℂ) :
      Y w = k*graphUpward (fun z => F z/(z-w)) (c-η) (c+η) L z₀ := by
    simp [Y,k,graphUpward,L,z₀,cartPoint,mul_comm]
  constructor
  · intro w hw
    have hOff : w ∉ {z : ℂ | z.im ∈ Icc (c-η) (c+η) ∧ z.re ∈ Icc (L z.im) (R z.im)} :=
      fun H => (not_le_of_gt hw) H.2.1
    have H := graphStrip_weighted_no_pole (l₂:=z₀) (r₂:=z₀)
      (by linarith : c-η ≤ c+η) hDL hDR hc hc hd₀ hd₀ hwidth hU hF hBox hOff
    have H' := congrArg (k * ·) H
    rw [mul_sub,mul_zero] at H'
    rw [hlocal]
    exact (sub_eq_zero.mp H').symm
  · intro w hlo hhi hL hR
    have H := graphStrip_weighted_residue (l₂:=z₀) (r₂:=z₀)
      hlo hhi hL hR hDL hDR hc hc hd₀ hd₀ hwidth hU hF hBox
    have H' := congrArg (k * ·) H
    rw [mul_sub,← mul_assoc _ _ (F w)] at H'
    have hk' : k*(2*(Real.pi:ℂ)*I)=1 := inv_mul_cancel₀ hk
    rw [hk',one_mul] at H'
    rw [hlocal]
    change T w-k*graphUpward (fun z => F z/(z-w)) (c-η) (c+η) L z₀ = F w at H'
    linear_combination -H'

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.physical_regular_vertical_local_residue
