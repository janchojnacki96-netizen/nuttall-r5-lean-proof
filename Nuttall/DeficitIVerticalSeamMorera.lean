import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Tactic

/-! Morera across a regular vertical seam. Continuity on the whole
open set is a distinct premise. No derivative on the interface and no
endpoint or removability assertion is used. -/
namespace Nuttall.DeficitI
open Complex MeasureTheory Metric Set
open scoped Topology Interval
noncomputable section

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem conservativeOn_of_continuous_vertical_seam
    {a : ℝ} {U : Set ℂ} {f : ℂ → E}
    (hc : ContinuousOn f U)
    (hW : DifferentiableOn ℂ f (U ∩ {z : ℂ | z.re<a}))
    (hE : DifferentiableOn ℂ f (U ∩ {z : ℂ | a<z.re})) :
    Complex.IsConservativeOn f U := by
  let Q (x y : ℝ) := (x:ℂ)+(y:ℂ)*I
  have hQr (x y : ℝ) : (Q x y).re=x := by simp [Q,mul_re]
  have hQi (x y : ℝ) : (Q x y).im=y := by simp [Q,mul_im]
  have hOrdered (z w : ℂ) (hzw : z.re≤w.re)
      (hRect : Rectangle z w ⊆ U) : wedgeIntegral z w f = -wedgeIntegral w z f := by
    rw [← add_eq_zero_iff_eq_neg,wedgeIntegral_add_wedgeIntegral_eq]
    by_cases hLeft : w.re≤a
    · apply integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn f z w
        (hc.mono hRect)
      apply hW.mono
      intro p hp
      rw [mem_reProdIm] at hp
      have hUp : p ∈ Rectangle z w := by
        rw [Rectangle,mem_reProdIm,uIcc_of_le hzw]
        rw [min_eq_left hzw,max_eq_right hzw] at hp
        exact ⟨Ioo_subset_Icc_self hp.1,Ioo_subset_Icc_self hp.2⟩
      exact ⟨hRect hUp, (show p.re<w.re by simpa only [max_eq_right hzw] using hp.1.2).trans_le hLeft⟩
    by_cases hRight : a≤z.re
    · apply integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn f z w
        (hc.mono hRect)
      apply hE.mono
      intro p hp
      rw [mem_reProdIm] at hp
      have hUp : p ∈ Rectangle z w := by
        rw [Rectangle,mem_reProdIm,uIcc_of_le hzw]
        rw [min_eq_left hzw,max_eq_right hzw] at hp
        exact ⟨Ioo_subset_Icc_self hp.1,Ioo_subset_Icc_self hp.2⟩
      exact ⟨hRect hUp, hRight.trans_lt (show z.re<p.re by simpa only [min_eq_left hzw] using hp.1.1)⟩
    have hz : z.re≤a := (lt_of_not_ge hRight).le
    have hw : a≤w.re := (lt_of_not_ge hLeft).le
    let za := Q a z.im
    let wa := Q a w.im
    have hZaR : za.re=a := hQr _ _
    have hWaR : wa.re=a := hQr _ _
    have hZaI : za.im=z.im := hQi _ _
    have hWaI : wa.im=w.im := hQi _ _
    have hL : Rectangle z wa ⊆ Rectangle z w := by
      intro p hp
      simp only [Rectangle,mem_reProdIm,hWaR,hWaI,uIcc_of_le hz,uIcc_of_le hzw] at hp ⊢
      exact ⟨⟨hp.1.1,hp.1.2.trans hw⟩,hp.2⟩
    have hR : Rectangle za w ⊆ Rectangle z w := by
      intro p hp
      simp only [Rectangle,mem_reProdIm,hZaR,hZaI,uIcc_of_le hw,uIcc_of_le hzw] at hp ⊢
      exact ⟨⟨hz.trans hp.1.1,hp.1.2⟩,hp.2⟩
    have hCL : DifferentiableOn ℂ f
        (Ioo (min z.re wa.re) (max z.re wa.re) ×ℂ
          Ioo (min z.im wa.im) (max z.im wa.im)) := by
      apply hW.mono
      intro p hp
      simp only [mem_reProdIm,hWaR,hWaI,min_eq_left hz,max_eq_right hz] at hp
      have hx : p ∈ Rectangle z wa := by
        simp only [Rectangle,mem_reProdIm,hWaR,hWaI,uIcc_of_le hz]
        exact ⟨Ioo_subset_Icc_self hp.1,Ioo_subset_Icc_self hp.2⟩
      exact ⟨hRect (hL hx),hp.1.2⟩
    have hCR : DifferentiableOn ℂ f
        (Ioo (min za.re w.re) (max za.re w.re) ×ℂ
          Ioo (min za.im w.im) (max za.im w.im)) := by
      apply hE.mono
      intro p hp
      simp only [mem_reProdIm,hZaR,hZaI,min_eq_left hw,max_eq_right hw] at hp
      have hx : p ∈ Rectangle za w := by
        simp only [Rectangle,mem_reProdIm,hZaR,hZaI,uIcc_of_le hw]
        exact ⟨Ioo_subset_Icc_self hp.1,Ioo_subset_Icc_self hp.2⟩
      exact ⟨hRect (hR hx),hp.1.1⟩
    have left_zero := integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn
      f z wa ((hc.mono hRect).mono hL) hCL
    have right_zero := integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn
      f za w ((hc.mono hRect).mono hR) hCR
    rw [hWaR,hWaI] at left_zero
    rw [hZaR,hZaI] at right_zero
    have hHoriz (y : ℝ) (hy : y ∈ uIcc z.im w.im) :
        (∫ x : ℝ in z.re..a, f ((x:ℂ)+(y:ℂ)*I)) +
          (∫ x : ℝ in a..w.re, f ((x:ℂ)+(y:ℂ)*I)) =
          ∫ x : ℝ in z.re..w.re, f ((x:ℂ)+(y:ℂ)*I) := by
      have hFun : Continuous (Q · y) := by unfold Q; fun_prop
      have hC : ContinuousOn (fun x : ℝ => f (Q x y)) (uIcc z.re w.re) :=
        hc.comp hFun.continuousOn (fun x hx => by
          apply hRect
          simpa only [Rectangle,mem_reProdIm,hQr,hQi] using And.intro hx hy)
      have hl : uIcc z.re a ⊆ uIcc z.re w.re := by
        rw [uIcc_of_le hz,uIcc_of_le hzw]
        exact Icc_subset_Icc le_rfl hw
      have hr : uIcc a w.re ⊆ uIcc z.re w.re := by
        rw [uIcc_of_le hw,uIcc_of_le hzw]
        exact Icc_subset_Icc hz le_rfl
      exact intervalIntegral.integral_add_adjacent_intervals
        (hC.mono hl).intervalIntegrable (hC.mono hr).intervalIntegrable
    rw [← hHoriz z.im left_mem_uIcc,← hHoriz w.im right_mem_uIcc]
    have hSum := congrArg₂ (·+·) left_zero right_zero
    rw [zero_add] at hSum
    rw [← hSum]
    simp only [add_comm]
    abel
  intro z w hRect
  rcases le_total z.re w.re with h | h
  · exact hOrdered z w h hRect
  · have hSw : Rectangle w z ⊆ U := by simpa only [Rectangle,uIcc_comm] using hRect
    calc
      wedgeIntegral z w f = -(-wedgeIntegral z w f) := (neg_neg _).symm
      _ = -wedgeIntegral w z f := congrArg Neg.neg (hOrdered w z h hSw).symm

theorem differentiableOn_of_continuous_vertical_seam
    {a : ℝ} {U : Set ℂ} {f : ℂ → E} (hU : IsOpen U)
    (hc : ContinuousOn f U)
    (hW : DifferentiableOn ℂ f (U ∩ {z : ℂ | z.re<a}))
    (hE : DifferentiableOn ℂ f (U ∩ {z : ℂ | a<z.re})) :
    DifferentiableOn ℂ f U :=
  (Complex.isConservativeOn_and_continuousOn_iff_isDifferentiableOn hU).mp
    ⟨conservativeOn_of_continuous_vertical_seam hc hW hE,hc⟩

end
end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.conservativeOn_of_continuous_vertical_seam
#print axioms Nuttall.DeficitI.differentiableOn_of_continuous_vertical_seam
