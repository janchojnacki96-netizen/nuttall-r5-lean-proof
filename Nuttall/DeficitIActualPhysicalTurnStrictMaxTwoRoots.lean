import Nuttall.DeficitIActualPhysicalTurnHeightCritical
import Nuttall.DeficitIStrictHeightOnCriticalGap

namespace Nuttall.DeficitI
open Complex Set Metric Filter LensEndpointAngles LensCommonCollar
open scoped Topology
noncomputable section

/-- At a strict change of height on the actual C44 radial turn,
two distinct literal native-turn points meet a nearby horizontal
line. There are exactly two radii in the selected two intervals,
and the roots can be confined in any smaller pair about the event.
The exposed hypotheses are the ordered height orientations of the
two adjacent critical gaps, not a preexisting root or cap limit. -/
theorem actual_physical_turn_two_roots_near_strict_max
    {q : LensCommonCollar.Scales} {A : ℂ}
    {F FPrime FSecond Z ZPrime : ℂ→ℂ} {σ : ℝ}
    (D : LensCommonCollar.Chart q A F FPrime FSecond Z ZPrime σ)
    (side : Bool) {ρ L t₀ R : ℝ}
    (hρ : 0<ρ) (hsmall : 2*q.c₁≤q.C₁) (hCap : 2*(q.C₁*ρ)<q.S)
    (hRange : Icc L R ⊆ Icc (q.C₁*ρ) (2*(q.C₁*ρ)))
    (hLt : L<t₀) (htR : t₀<R) :
    let P := fun t : ℝ => Z (lensTransition ρ q.c₁ q.C₁ side t)
    let H := fun t : ℝ => (P t).im
    ContinuousOn H (Icc L R) →
    StrictMonoOn H (Icc L t₀) → StrictAntiOn H (Icc t₀ R) →
    ∀ l∈Ico L t₀, ∀ r∈Ioc t₀ R,
      ∀ y∈Ioo (max (H l) (H r)) (H t₀),
        ∃! tL : ℝ, tL∈Ioo l t₀ ∧ H tL=y ∧
          ∃! tR : ℝ, tR∈Ioo t₀ r ∧ H tR=y ∧ P tL≠P tR := by
  intro P H hC hInc hDec l hl r hr y hy
  have hLh : H l<y := (le_max_left _ _).trans_lt hy.1
  have hRh : H r<y := (le_max_right _ _).trans_lt hy.1
  have hlt : l<t₀ := hl.2
  have htr : t₀<r := hr.1
  have hSubL : Icc l t₀ ⊆ Icc L R := fun t ht =>
    ⟨hl.1.trans ht.1,ht.2.trans htR.le⟩
  have hSubR : Icc t₀ r ⊆ Icc L R := fun t ht =>
    ⟨hLt.le.trans ht.1,ht.2.trans hr.2⟩
  obtain ⟨tL,htL,hLy⟩ := intermediate_value_Icc hlt.le (hC.mono hSubL)
    (show y∈Icc (H l) (H t₀) from ⟨hLh.le,hy.2.le⟩)
  obtain ⟨tR,htR',hRy⟩ := intermediate_value_Icc' htr.le (hC.mono hSubR)
    (show y∈Icc (H r) (H t₀) from ⟨hRh.le,hy.2.le⟩)
  have htLi : tL∈Ioo l t₀ :=
    ⟨lt_of_le_of_ne htL.1 (by intro e; rw [← e] at hLy; exact hLh.ne hLy),
      lt_of_le_of_ne htL.2 (by intro e; rw [e] at hLy; exact hy.2.ne' hLy)⟩
  have htRi : tR∈Ioo t₀ r :=
    ⟨lt_of_le_of_ne htR'.1 (by intro e; rw [← e] at hRy; exact hy.2.ne' hRy),
      lt_of_le_of_ne htR'.2 (by intro e; rw [e] at hRy; exact hRh.ne hRy)⟩
  have hC₁ : 0<q.C₁ := q.c₁_pos.trans_le (by linarith only [hsmall,q.c₁_pos])
  have hModel (t : ℝ) (ht : t∈Icc L R) :
      ‖lensTransition ρ q.c₁ q.C₁ side t‖=t ∧
      lensTransition ρ q.c₁ q.C₁ side t∈closedBall (0:ℂ) q.S := by
    have ht' := hRange ht
    have hp : 0<t := (mul_pos hC₁ hρ).trans_le ht'.1
    have hn : ‖lensTransition ρ q.c₁ q.C₁ side t‖=t := lensPoint_norm t side _ hp.le
    exact ⟨hn,by simpa only [mem_closedBall,dist_zero_right,hn] using ht'.2.trans hCap.le⟩
  have hSeparate : P tL≠P tR := by
    intro he
    have ml := hModel _ (hSubL htL)
    have mr := hModel _ (hSubR htR')
    have hf := congrArg F he
    change F (Z (lensTransition ρ q.c₁ q.C₁ side tL)) =
      F (Z (lensTransition ρ q.c₁ q.C₁ side tR)) at hf
    rw [D.right _ ml.2,D.right _ mr.2] at hf
    exact (htLi.2.trans htRi.1).ne (ml.1.symm.trans ((congrArg (fun z : ℂ => ‖z‖) hf).trans mr.1))
  refine ⟨tL,⟨htLi,hLy,tR,⟨htRi,hRy,hSeparate⟩,?_⟩,?_⟩
  · intro s hs
    have hsI : s∈Icc t₀ R := ⟨hs.1.1.le,hs.1.2.le.trans hr.2⟩
    have htI : tR∈Icc t₀ R := ⟨htRi.1.le,htRi.2.le.trans hr.2⟩
    have he : H s=H tR := hs.2.1.trans hRy.symm
    rcases lt_trichotomy s tR with hlt|hEq|hgt
    · exact False.elim ((hDec hsI htI hlt).ne he.symm)
    · exact hEq
    · exact False.elim ((hDec htI hsI hgt).ne he)
  · intro s hs
    have hsI : s∈Icc L t₀ := ⟨hl.1.trans hs.1.1.le,hs.1.2.le⟩
    have htI : tL∈Icc L t₀ := ⟨hl.1.trans htLi.1.le,htLi.2.le⟩
    have he : H s=H tL := hs.2.1.trans hLy.symm
    rcases lt_trichotomy s tL with hlt|hEq|hgt
    · exact False.elim ((hInc hsI htI hlt).ne he)
    · exact hEq
    · exact False.elim ((hInc htI hsI hgt).ne he.symm)

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_physical_turn_two_roots_near_strict_max
