import Nuttall.DeficitIActualStoppedHSeamOrdinaryRawBank

namespace Nuttall.DeficitI
open Complex Set Filter TruncatedDeformation LensHorizontalOverlap
open scoped Topology
noncomputable section

/-- In the strict middle-height band the genuine selector provides the
bank premise of the ordinary raw-row germ directly. No endpoint seam
agreement or exact value at a true contour point is assumed. -/
theorem actual_stopped_H_middle_eventually_fixed_raw_bank
    (E : Bool → CauchyLensEndpointAssemblyData) (Q : LensCommonCollar.Scales)
    (F : Bool → ℂ → ℂ)
    (q p : ℕ) (a b u h R lam d ε ρ : ℝ) (χ : ℝ → ℝ) (coef : Fin p → ℂ) (ell : ℂ)
    {w : ℂ}
    (hDisk : ∀ tip : Bool, (E tip).ρ < ‖w-(E tip).chart.tip‖)
    (hMid : w.im ∈ Ioo (d8ActualStoppedLensSeam E Q false) (d8ActualStoppedLensSeam E Q true)) :
    let G := d8ActualStoppedLensMiddleAbscissa E Q ρ χ
    let H := d8ActualStoppedH E Q F q p a b u h R lam d ε ρ χ coef ell
    let raw := d8ActualMellinLipRawRow q p a b u h R lam d ε ρ χ coef ell
    ContinuousAt (G false) w.im → ContinuousAt (G true) w.im → ContinuousAt χ w.im →
    w.re ≠ G false w.im → w.re ≠ χ w.im → w.re ≠ G true w.im →
    (∀ᶠ y in 𝓝 w.im, G false y < χ y ∧ χ y < G true y) →
    ∀ᶠ z in 𝓝 w, H z = raw (openedGraphLipRegion (G false) (G true) χ w) z := by
  intro G H raw hL hR hχ h₀ h₁ h₂ hOrder
  apply actual_stopped_H_seam_eventually_fixed_raw_bank E Q F
    q p a b u h R lam d ε ρ χ coef ell hDisk hL hR hχ h₀ h₁ h₂
  filter_upwards [isOpen_Ioo.mem_nhds hMid, hOrder] with y hy hOrd
  refine ⟨G false y-χ y, G true y-χ y, sub_neg.mpr hOrd.1, sub_pos.mpr hOrd.2, ?_, ?_, ?_⟩
  · ring
  · ring
  intro e _ _ _
  dsimp only
  intro hOut
  let z := shiftedPoint χ y e
  have hzY : z.im = y := by
    simp only [z,shiftedPoint,graphPoint,Complex.add_im,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
      mul_one,zero_mul,zero_add,add_zero]
  have hm : z.im ∈ Icc (d8ActualStoppedLensSeam E Q false) (d8ActualStoppedLensSeam E Q true) := by
    rw [hzY]
    exact ⟨hy.1.le,hy.2.le⟩
  change H z = raw (openedGraphLipRegion (G false) (G true) χ z) z
  exact (d8ActualStoppedH_outer E Q F q p a b u h R lam d ε ρ χ coef ell hOut).trans
    (congrArg (fun k => raw k z) (d8ActualStoppedOuterLensLabel_middle E Q F ρ χ hm))

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_stopped_H_middle_eventually_fixed_raw_bank
