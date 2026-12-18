import Nuttall.DeficitIPhysicalGTipPair

namespace Nuttall.DeficitI
open Complex Metric Set TruncatedDeformation PhysicalPhaseAdapter
open LowerEndpointGraph RightStripPhase CurvedRoot

/-- A single true tip disk bounds both exterior sheet signs used by the
Mellin gauge and their difference, without a continuous root through K. -/
theorem physicalOrientedG_both_curved_sheets_near_tip
    {a b u h R lam ε : ℝ} {χ : ℝ → ℝ}
    (hb : 0 < b) (hu : 0 < u) (top : Bool) (s t : ℂ)
    (hs : s = 1 ∨ s = -1) :
    let A := cartPoint a (if top then b else -b)
    let G := fun (v w : ℂ) =>
      orientedG u h R lam ε s w (rootSheet a u w (v * curvedRoot a b χ w))
    let C := ‖orientedG u h R lam ε s A (rootSheet a u A 0)‖ + 1
    ∃ r > 0, ∀ w ∈ ball A r, w ≠ cartPoint a b → w ≠ cartPoint a (-b) →
      ‖G t w‖ ≤ C ∧ ‖G (-t) w‖ ≤ C ∧ ‖G t w - G (-t) w‖ ≤ 2*C := by
  intro A G C
  obtain ⟨rp,hrp,hp⟩ := physicalOrientedG_curvedRoot_bounded_at_tip
    (a := a) (χ := χ) (h := h) (R := R) (lam := lam) (ε := ε) hb hu top hs t
  obtain ⟨rm,hrm,hm⟩ := physicalOrientedG_curvedRoot_bounded_at_tip
    (χ := χ) (h := h) (R := R) (lam := lam) (ε := ε) hb hu top hs (-t)
  refine ⟨min rp rm, lt_min hrp hrm, ?_⟩
  intro w hw hplus hminus
  have hwp : w ∈ ball A rp := Metric.mem_ball.mpr
    (lt_of_lt_of_le (Metric.mem_ball.mp hw) (min_le_left rp rm))
  have hwm : w ∈ ball A rm := Metric.mem_ball.mpr
    (lt_of_lt_of_le (Metric.mem_ball.mp hw) (min_le_right rp rm))
  have h1 : ‖G t w‖ ≤ C := hp w hwp hplus hminus
  have h2 : ‖G (-t) w‖ ≤ C := hm w hwm hplus hminus
  refine ⟨h1,h2, (norm_sub_le _ _).trans ?_⟩
  linarith only [h1,h2]

open LowerEndpointGraph in
theorem actual_curvedG_and_phase_common_tip_cap
    {a b u h R lam ε : ℝ} {χ : ℝ → ℝ}
    (hb : 0 < b) (hu : 0 < u) (top : Bool) :
    let A := cartPoint a (if top then b else -b)
    ∃ r > 0, ∃ C > 0, ∀ w ∈ ball A r,
      w ≠ cartPoint a b → w ≠ cartPoint a (-b) →
      ‖localG u h R lam ε w (rootSheet a u w (curvedRoot a b χ w))‖ ≤ C ∧
      ‖phaseWithRoot a u h R lam ε w (curvedRoot a b χ w)‖ ≤ 2*C := by
  intro A
  obtain ⟨r,hr,hB⟩ := physicalOrientedG_both_curved_sheets_near_tip
    (a := a) (χ := χ) (h := h) (R := R) (lam := lam) (ε := ε)
    hb hu top 1 1 (Or.inl rfl)
  let C := ‖localG u h R lam ε A (rootSheet a u A 0)‖ + 1
  refine ⟨r,hr,C, add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one, ?_⟩
  intro w hw hP hM
  obtain ⟨h1,_,h3⟩ := hB w hw hP hM
  exact ⟨by simpa only [C,orientedG,localG,one_mul] using h1,
    by simpa only [C,phaseWithRoot,orientedG,localG,one_mul,neg_one_mul] using h3⟩

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.physicalOrientedG_both_curved_sheets_near_tip
#print axioms Nuttall.DeficitI.actual_curvedG_and_phase_common_tip_cap
