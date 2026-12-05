import Nuttall.MomentSchurGrowthLocalRule

namespace Nuttall

/-- Fill the growth diagram in reverse coordinates from two given
decreasing boundary chains that meet at the same final partition. -/
def schurGrowthReverse (bottom right : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, j => bottom j
  | i+1, 0 => right (i+1)
  | i+1, j+1 => schurGrowthUndo (schurGrowthReverse bottom right (i+1) j)
      (schurGrowthReverse bottom right i (j+1)) (schurGrowthReverse bottom right i j)
termination_by i j => i+j

theorem schurGrowthReverse_edges {bottom right : ℕ → ℕ → ℕ} (h0 : bottom 0=right 0)
    (hb : ∀ j, schurGrowthInterlaces (bottom (j+1)) (bottom j))
    (hr : ∀ i, schurGrowthInterlaces (right (i+1)) (right i)) (i j : ℕ) :
    (0<i → schurGrowthInterlaces (schurGrowthReverse bottom right i j)
      (schurGrowthReverse bottom right (i-1) j)) ∧
    (0<j → schurGrowthInterlaces (schurGrowthReverse bottom right i j)
      (schurGrowthReverse bottom right i (j-1))) := by
  cases i with
  | zero =>
    simp only [Nat.lt_irrefl,false_implies,true_and,schurGrowthReverse]
    cases j with
    | zero => simp
    | succ j => simpa only [Nat.succ_sub_one] using fun _ : 0<j.succ => hb j
  | succ i =>
    cases j with
    | zero =>
      simp only [Nat.lt_irrefl,false_implies,and_true,schurGrowthReverse,Nat.succ_sub_one]
      cases i with
      | zero => simpa only [schurGrowthReverse,h0] using fun _ : 0<(1:ℕ) => hr 0
      | succ i => simpa only [schurGrowthReverse] using fun _ : 0<i.succ.succ => hr i.succ
    | succ j =>
      have hne := (schurGrowthReverse_edges h0 hb hr (i+1) j).1 (by omega)
      have hsw := (schurGrowthReverse_edges h0 hb hr i (j+1)).2 (by omega)
      simp only [Nat.add_sub_cancel] at hne hsw
      have H := schurGrowthUndo_interlaces hne hsw
      constructor
      · intro _
        simpa only [Nat.succ_eq_add_one,Nat.add_sub_cancel,schurGrowthReverse] using H.2
      · intro _
        simpa only [Nat.succ_eq_add_one,Nat.add_sub_cancel,schurGrowthReverse] using H.1
termination_by i+j
decreasing_by all_goals omega

theorem schurGrowthReverse_inner_reconstruct {bottom right : ℕ → ℕ → ℕ}
    (h0 : bottom 0=right 0) (hb : ∀ j, schurGrowthInterlaces (bottom (j+1)) (bottom j))
    (hr : ∀ i, schurGrowthInterlaces (right (i+1)) (right i)) (i j : ℕ) :
    let R := schurGrowthReverse bottom right
    schurGrowthUpdate (R (i+1) (j+1)) (R (i+1) j) (R i (j+1))
      (schurGrowthEntry (R (i+1) j) (R i (j+1)) (R i j)) = R i j := by
  have hne := (schurGrowthReverse_edges h0 hb hr (i+1) j).1 (by omega)
  have hsw := (schurGrowthReverse_edges h0 hb hr i (j+1)).2 (by omega)
  simp only [Nat.add_sub_cancel] at hne hsw
  simpa only [schurGrowthReverse] using schurGrowthUpdate_undo hne hsw

/-- The left incoming boundary is forced to be zero by the terminal
zero of the bottom chain, since reverse rows only lose cells. -/
theorem schurGrowthReverse_zero_v {bottom right : ℕ → ℕ → ℕ}
    (h0 : bottom 0=right 0) (hb : ∀ j, schurGrowthInterlaces (bottom (j+1)) (bottom j))
    (hr : ∀ i, schurGrowthInterlaces (right (i+1)) (right i)) {j : ℕ}
    (hz : bottom j=fun _ => 0) (i : ℕ) :
    schurGrowthReverse bottom right i j=fun _ => 0 := by
  induction i with
  | zero => simpa only [schurGrowthReverse] using hz
  | succ i ih =>
    funext k
    have H := ((schurGrowthReverse_edges h0 hb hr (i+1) j).1 (by omega) k).2
    simpa only [Nat.add_sub_cancel,ih,Nat.le_zero] using H

theorem schurGrowthReverse_zero_h {bottom right : ℕ → ℕ → ℕ}
    (h0 : bottom 0=right 0) (hb : ∀ j, schurGrowthInterlaces (bottom (j+1)) (bottom j))
    (hr : ∀ i, schurGrowthInterlaces (right (i+1)) (right i)) {i : ℕ}
    (hz : right i=fun _ => 0) (j : ℕ) :
    schurGrowthReverse bottom right i j=fun _ => 0 := by
  induction j with
  | zero => cases i <;> simpa only [schurGrowthReverse,h0] using hz
  | succ j ih =>
    funext k
    have H := ((schurGrowthReverse_edges h0 hb hr i (j+1)).2 (by omega) k).2
    simpa only [Nat.add_sub_cancel,ih,Nat.le_zero] using H

#print axioms schurGrowthReverse_edges
#print axioms schurGrowthReverse_inner_reconstruct
#print axioms schurGrowthReverse_zero_v
#print axioms schurGrowthReverse_zero_h

end Nuttall
