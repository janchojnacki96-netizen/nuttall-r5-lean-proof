import Nuttall.DeficitIActualPhysicalTurnExteriorSamplesAboveGraph

namespace Nuttall.DeficitI
open Complex Set Metric Filter LensEndpointAngles LensCommonCollar
open scoped Topology
noncomputable section

set_option maxHeartbeats 1700000 in
/-- Every point of either open exterior horizontal interval is above
the graph of the literal native turn, not just selected examples.
The two excluded open-root endpoints have native height exactly y;
the two open-clip endpoints are excluded so the assertion needs no
selecting chart outside the given native interval. The statement
is invariant under reversal of the real coordinate. -/
theorem actual_physical_turn_exterior_open_intervals_iff_above_native_graph
    {q : LensCommonCollar.Scales} {A : ℂ}
    {F FPrime FSecond Z ZPrime : ℂ→ℂ} {σ : ℝ}
    (D : LensCommonCollar.Chart q A F FPrime FSecond Z ZPrime σ)
    (side : Bool) {ρ L t₀ R l r y : ℝ}
    (hρ : 0<ρ) (hsmall : 2*q.c₁≤q.C₁) (hCap : 2*(q.C₁*ρ)<q.S)
    (hRange : Icc L R ⊆ Icc (q.C₁*ρ) (2*(q.C₁*ρ)))
    (hl : l∈Ioo L t₀) (hr : r∈Ioo t₀ R) :
    let P := fun t : ℝ => Z (lensTransition ρ q.c₁ q.C₁ side t)
    let H := fun t : ℝ => (P t).im
    let X := fun t : ℝ => (P t).re
    H l=y → H r=y →
    StrictMonoOn H (Icc L t₀) → StrictAntiOn H (Icc t₀ R) →
    (StrictMonoOn X (Icc L R) ∨ StrictAntiOn X (Icc L R)) →
    ∀ x : ℝ,
      (x∈Ioo (min (X L) (X l)) (max (X L) (X l)) ∨
        x∈Ioo (min (X r) (X R)) (max (X r) (X R))) ↔
      ∃ t∈Ioo L R, X t=x ∧ H t<y := by
  intro P H X hly hry hInc hDec hReal x
  have hc : 0<q.C₁ := q.c₁_pos.trans_le (by linarith only [hsmall,q.c₁_pos])
  have hX : ContinuousOn X (Icc L R) := by
    intro s hs
    have hs' := hRange hs
    have hB : LensTransitionRange ρ q.c₁ q.C₁ s :=
      ⟨hρ,q.c₁_pos,hc,hsmall,hs'.1,hs'.2⟩
    have hs₀ : 0≤s := (mul_pos hc hρ).le.trans hs'.1
    have hn : ‖lensTransition ρ q.c₁ q.C₁ side s‖=s := lensPoint_norm s side _ hs₀
    have hm : lensTransition ρ q.c₁ q.C₁ side s∈closedBall (0:ℂ) q.S := by
      simpa only [mem_closedBall,dist_zero_right,hn] using hs'.2.trans hCap.le
    have hZ := (D.inverse _ hm).1.continuousAt
    have hT := (lensTransition_jet hB side).1.continuousAt
    have hP : ContinuousAt P s := hZ.comp hT
    exact (Complex.continuous_re.continuousAt.comp hP).continuousWithinAt
  have hInterval {a b : ℝ} (ha : L≤a) (hb : b≤R) (hab : a<b) :
      x∈Ioo (min (X a) (X b)) (max (X a) (X b)) ↔ ∃ t∈Ioo a b, X t=x := by
    have hSub : Icc a b⊆Icc L R := fun t ht => ⟨ha.trans ht.1,ht.2.trans hb⟩
    have ha' : a∈Icc L R := hSub ⟨le_rfl,hab.le⟩
    have hb' : b∈Icc L R := hSub ⟨hab.le,le_rfl⟩
    constructor
    · intro hx
      have hFind : ∃ t∈Icc a b, X t=x := by
        rcases le_total (X a) (X b) with h|h
        · have he : x∈Ioo (X a) (X b) := by simpa only [min_eq_left h,max_eq_right h] using hx
          exact intermediate_value_Icc hab.le (hX.mono hSub) ⟨he.1.le,he.2.le⟩
        · have he : x∈Ioo (X b) (X a) := by simpa only [min_eq_right h,max_eq_left h] using hx
          exact intermediate_value_Icc' hab.le (hX.mono hSub) ⟨he.1.le,he.2.le⟩
      obtain ⟨t,ht,he⟩ := hFind
      have hneA : X a≠x := by
        rcases le_total (X a) (X b) with h|h
        · exact (show X a<x by simpa only [min_eq_left h] using hx.1).ne
        · exact (show x<X a by simpa only [max_eq_left h] using hx.2).ne'
      have hneB : X b≠x := by
        rcases le_total (X a) (X b) with h|h
        · exact (show x<X b by simpa only [max_eq_right h] using hx.2).ne'
        · exact (show X b<x by simpa only [min_eq_right h] using hx.1).ne
      refine ⟨t,⟨lt_of_le_of_ne ht.1 ?_,lt_of_le_of_ne ht.2 ?_⟩,he⟩
      · intro e
        exact hneA ((congrArg X e).trans he)
      · intro e
        exact hneB ((congrArg X e).symm.trans he)
    · rintro ⟨t,ht,rfl⟩
      have ht' := hSub (Ioo_subset_Icc_self ht)
      rcases hReal with h|h
      · have hab' := (h ha' hb' hab).le
        simpa only [min_eq_left hab',max_eq_right hab'] using
          (show X t∈Ioo (X a) (X b) from ⟨h ha' ht' ht.1,h ht' hb' ht.2⟩)
      · have hab' := (h ha' hb' hab).le
        simpa only [min_eq_right hab',max_eq_left hab'] using
          (show X t∈Ioo (X b) (X a) from ⟨h ht' hb' ht.2,h ha' ht' ht.1⟩)
  have hlR : l≤R := hl.2.le.trans (hr.1.le.trans hr.2.le)
  have hLr : L≤r := hl.1.le.trans (hl.2.le.trans hr.1.le)
  constructor
  · rintro (h|h)
    · obtain ⟨t,ht,he⟩ := (hInterval le_rfl hlR hl.1).mp h
      exact ⟨t,⟨ht.1,ht.2.trans_lt (hl.2.trans (hr.1.trans hr.2))⟩,he,
        (hInc ⟨ht.1.le,ht.2.le.trans hl.2.le⟩ ⟨hl.1.le,hl.2.le⟩ ht.2).trans_eq hly⟩
    · obtain ⟨t,ht,he⟩ := (hInterval hLr le_rfl hr.2).mp h
      exact ⟨t,⟨(hl.1.trans (hl.2.trans hr.1)).trans ht.1,ht.2⟩,he,
        (hDec ⟨hr.1.le,hr.2.le⟩ ⟨hr.1.le.trans ht.1.le,ht.2.le⟩ ht.1).trans_eq hry⟩
  · rintro ⟨t,ht,he,htH⟩
    by_cases htl : t<l
    · exact Or.inl ((hInterval le_rfl hlR hl.1).mpr ⟨t,⟨ht.1,htl⟩,he⟩)
    by_cases hrt : r<t
    · exact Or.inr ((hInterval hLr le_rfl hr.2).mpr ⟨t,⟨hrt,ht.2⟩,he⟩)
    have hlT : l≤t := le_of_not_gt htl
    have hTr : t≤r := le_of_not_gt hrt
    exfalso
    apply (not_le_of_gt htH)
    by_cases hMid : t≤t₀
    · rcases lt_or_eq_of_le hlT with hs|hs
      · exact hly.symm.trans_le (hInc ⟨hl.1.le,hl.2.le⟩ ⟨ht.1.le,hMid⟩ hs).le
      · exact ((congrArg H hs).symm.trans hly).ge
    · have hMid' : t₀<t := lt_of_not_ge hMid
      rcases lt_or_eq_of_le hTr with hs|hs
      · exact hry.symm.trans_le (hDec ⟨hMid'.le,ht.2.le⟩ ⟨hr.1.le,hr.2.le⟩ hs).le
      · exact ((congrArg H hs).trans hry).ge

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_physical_turn_exterior_open_intervals_iff_above_native_graph
