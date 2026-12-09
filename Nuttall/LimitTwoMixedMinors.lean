import Nuttall.LimitTwoStrictPivot

/-! A scalar strictness criterion for the mixed-minor route to §2.
The normalized limits and the determinant identity are separate obligations. -/

namespace Nuttall.LimitTwo

open Set

/-- If the left and right bordered minors have opposite orientation in the
cross-minor inequality, vanishing of the central minor is impossible. -/
theorem signed_central_pos_of_mixed_minors
    {sgnD sgnE X Y A C B E : ℝ}
    (hx : 0 < sgnD * X) (hy : 0 < Y)
    (hc : 0 ≤ -sgnD * (A * C))
    (hE : 0 ≤ sgnE * E) (hs : sgnE ≠ 0)
    (hdet : A * C = X * Y - B * E) :
    0 < sgnE * E := by
  have hn : E ≠ 0 := by
    intro hz
    rw [hz, mul_zero, sub_zero] at hdet
    have hp := mul_pos hx hy
    rw [hdet] at hc
    rw [mul_assoc] at hp
    rw [neg_mul] at hc
    exact (not_lt_of_ge (neg_nonneg.mp hc)) hp
  exact lt_of_le_of_ne hE (Ne.symm (mul_ne_zero hs hn))

/-- The nonzero points in the mixed-minor test need not be prescribed:
analyticity gives a nonzero bordered minor in each half interval. The
right bordered minor has already been rescaled to its expected sign. -/
theorem signed_central_pos_of_analytic_mixed_minors
    {e sgnD sgnE A E : ℝ} (he : 0 < e)
    (D : ℝ → ℝ) (B C : ℝ → ℝ → ℝ)
    (hd : sgnD ≠ 0)
    (han : AnalyticOnNhd ℝ D (Ioo (-e) e))
    (hnz : ∃ t ∈ Ioo (-e) e, D t ≠ 0)
    (hx : ∀ x ∈ Ioo (-e) 0, 0 ≤ sgnD * D x)
    (hy : ∀ y ∈ Ioo 0 e, 0 ≤ D y)
    (hc : ∀ x ∈ Ioo (-e) 0, ∀ y ∈ Ioo 0 e,
      0 ≤ -sgnD * (A * C x y))
    (hE : 0 ≤ sgnE * E) (hs : sgnE ≠ 0)
    (hdet : ∀ x ∈ Ioo (-e) 0, ∀ y ∈ Ioo 0 e,
      A * C x y = D x * D y - B x y * E) :
    0 < sgnE * E := by
  have he' : -e < 0 := neg_lt_zero.mpr he
  obtain ⟨x, hxl, hx0⟩ := exists_nonzero_on_open_subset han isPreconnected_Ioo
    (V := Ioo (-e) 0) isOpen_Ioo
    (fun _ hz => ⟨hz.1, hz.2.trans he⟩) (nonempty_Ioo.mpr he') hnz
  obtain ⟨y, hyr, hy0⟩ := exists_nonzero_on_open_subset han isPreconnected_Ioo
    (V := Ioo 0 e) isOpen_Ioo
    (fun _ hz => ⟨he'.trans hz.1, hz.2⟩) (nonempty_Ioo.mpr he) hnz
  exact signed_central_pos_of_mixed_minors
    (lt_of_le_of_ne (hx x hxl) (Ne.symm (mul_ne_zero hd hx0)))
    (lt_of_le_of_ne (hy y hyr) hy0.symm) (hc x hxl y hyr) hE hs
    (hdet x hxl y hyr)

#print axioms signed_central_pos_of_mixed_minors
#print axioms signed_central_pos_of_analytic_mixed_minors

end Nuttall.LimitTwo
