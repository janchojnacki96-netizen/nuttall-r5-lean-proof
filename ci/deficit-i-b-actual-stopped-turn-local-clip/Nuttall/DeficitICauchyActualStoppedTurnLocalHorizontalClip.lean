import Nuttall.DeficitICauchyActualStoppedTurnClosedBallIsolation
import Nuttall.DeficitIActualPhysicalTurnStrictMaxClippedRootLimits

namespace Nuttall.DeficitI
open Complex Set Metric Filter LensEndpointAngles LensCommonCollar
open scoped Topology
noncomputable section

set_option maxHeartbeats 1800000 in
/-- A true native stopped turn near a strict maximum, retained across
its own native subdivisions. The identity of its parent comes from
the corresponding field of the actual stopped-lip label carrier
record (not just membership of its arclength subcell). Every other
native arc, and every radius of the same parent outside the chosen
two monotone sides, is excluded from the same compact disk. -/
theorem actual_stopped_strict_max_turn_local_horizontal_clip
    {q : LensCommonCollar.Scales} {a₀ : ℂ}
    {F FPrime FSecond Z ZPrime : ℂ→ℂ} {σ : ℝ}
    (D : LensCommonCollar.Chart q a₀ F FPrime FSecond Z ZPrime σ)
    (side : Bool) {ρ L t₀ R : ℝ}
    (hρ : 0<ρ) (hsmall : 2*q.c₁≤q.C₁) (hCap : 2*(q.C₁*ρ)<q.S)
    (hRange : Icc L R ⊆ Icc (q.C₁*ρ) (2*(q.C₁*ρ)))
    (hLt : L<t₀) (htR : t₀<R)
    (E : Bool→CauchyLensEndpointAssemblyData)
    (M : Bool→D8StoppedLipParent→CauchyAnalyticSource)
    (RC : ∀ right j, CauchyPhysicalNativeCells (M right j))
    {N K : Set ℂ}
    (hParent : ∀ i j, i≠j →
      (d8StoppedContourSource E M i).closedSource ∩ (d8StoppedContourSource E M j).closedSource ⊆ N)
    (right tip : Bool) (hK : IsClosed K)
    (hLiteral : (M right (.inl (tip,false))).closedSource =
      Z '' (lensTransition ρ q.c₁ q.C₁ side '' Icc (q.C₁*ρ) (2*(q.C₁*ρ)))) :
    let J := Icc (q.C₁*ρ) (2*(q.C₁*ρ))
    let P := fun t : ℝ => Z (lensTransition ρ q.c₁ q.C₁ side t)
    let H := fun t : ℝ => (P t).im
    let z₀ := P t₀
    let RR := CauchyPhysicalNativeCells.stoppedContourParents E M RC
    let A := CauchyPhysicalNativeCells.physicalSource RR
    let carrier := ⋃ i, (A i).closedSource
    z₀∉N → z₀∉K →
    StrictMonoOn H (Icc L t₀) → StrictAntiOn H (Icc t₀ R) →
    ∃ δ>0,
      (closedBall z₀ δ ∩ K=∅) ∧
      (∀ z∈closedBall z₀ δ, z∈carrier ↔ z∈P '' Ioo L R) ∧
      (∀ x∈Icc (z₀.re-δ/4) (z₀.re+δ/4), ∀ y∈Icc (z₀.im-δ/4) (z₀.im+δ/4),
        (x:ℂ)+(y:ℂ)*I∈closedBall z₀ δ) ∧
      (∀ z∈closedBall z₀ δ, z₀.im<z.im → z∉carrier) := by
  intro J P H z₀ RR A carrier hzN hzK hInc hDec
  have hC₁ : 0<q.C₁ := q.c₁_pos.trans_le (by linarith only [hsmall,q.c₁_pos])
  have hModel (t : ℝ) (ht : t∈J) :
      ‖lensTransition ρ q.c₁ q.C₁ side t‖=t ∧
      lensTransition ρ q.c₁ q.C₁ side t∈closedBall (0:ℂ) q.S := by
    have hp : 0<t := (mul_pos hC₁ hρ).trans_le ht.1
    have hn : ‖lensTransition ρ q.c₁ q.C₁ side t‖=t := lensPoint_norm t side _ hp.le
    exact ⟨hn,by simpa only [mem_closedBall,dist_zero_right,hn] using ht.2.trans hCap.le⟩
  have hPC : ContinuousOn P J := by
    intro t ht
    have hB : LensTransitionRange ρ q.c₁ q.C₁ t :=
      ⟨hρ,q.c₁_pos,hC₁,hsmall,ht.1,ht.2⟩
    have hZ := (D.inverse _ (hModel t ht).2).1.continuousAt
    have hT := (lensTransition_jet hB side).1.continuousAt
    exact (hZ.comp hT).continuousWithinAt
  have hInj : InjOn P J := by
    intro s hs t ht he
    have hf := congrArg F he
    change F (Z (lensTransition ρ q.c₁ q.C₁ side s)) =
      F (Z (lensTransition ρ q.c₁ q.C₁ side t)) at hf
    rw [D.right _ (hModel s hs).2,D.right _ (hModel t ht).2] at hf
    exact (hModel s hs).1.symm.trans ((congrArg (fun z : ℂ => ‖z‖) hf).trans (hModel t ht).1)
  have htJ : t₀∈J := hRange ⟨hLt.le,htR.le⟩
  have hExact : (M right (.inl (tip,false))).closedSource=P '' J := by
    simpa only [Set.image_image, Function.comp_def, P,J] using hLiteral
  have hzParent : z₀∈(M right (.inl (tip,false))).closedSource := by
    rw [hExact]
    exact ⟨t₀,htJ,rfl⟩
  let Fremote := P '' (J ∩ (Ioo L R)ᶜ)
  have hCompact : IsCompact Fremote :=
    (isCompact_Icc.inter_right isOpen_Ioo.isClosed_compl).image_of_continuousOn (hPC.mono inter_subset_left)
  have hRemote : z₀∉Fremote := by
    rintro ⟨t,ht,he⟩
    have E₀ : t=t₀ := hInj ht.1 htJ he
    exact ht.2 (E₀.symm ▸ (show t₀∈Ioo L R from ⟨hLt,htR⟩))
  have hBad : IsClosed (K ∪ Fremote) := hK.union hCompact.isClosed
  have hzBad : z₀∉K ∪ Fremote := by
    rintro (h|h)
    · exact hzK h
    · exact hRemote h
  obtain ⟨δ,hδ,hClean,hIso⟩ := actual_stopped_turn_parent_isolated_closedBall
    E M RC hParent right tip hzParent hzN hBad hzBad
  have hAvoid (z : ℂ) (hz : z∈closedBall z₀ δ) : z∉K ∪ Fremote := by
    intro hb
    have e : z ∈ closedBall z₀ δ ∩ (K ∪ Fremote) := ⟨hz,hb⟩
    rw [hClean] at e
    exact e
  have hLocal (z : ℂ) (hz : z∈closedBall z₀ δ) : z∈carrier ↔ z∈P '' Ioo L R := by
    change (z∈⋃ i, (A i).closedSource) ↔ z∈P '' Ioo L R
    rw [hIso z hz,hExact]
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨t,by
        by_contra hn
        exact hAvoid _ hz (Or.inr (mem_image_of_mem _ ⟨ht,hn⟩)),rfl⟩
    · rintro ⟨t,ht,rfl⟩
      exact mem_image_of_mem _ (hRange (Ioo_subset_Icc_self ht))
  refine ⟨δ,hδ,?_,hLocal,?_,?_⟩
  · exact eq_empty_iff_forall_notMem.mpr (fun _ h => hAvoid _ h.1 (Or.inl h.2))
  · intro x hx y hy
    have hx' : |x-z₀.re|≤δ/4 := abs_le.mpr ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
    have hy' : |y-z₀.im|≤δ/4 := abs_le.mpr ⟨by linarith only [hy.1],by linarith only [hy.2]⟩
    have he : (x:ℂ)+(y:ℂ)*I-z₀ =
        ((x-z₀.re:ℝ):ℂ)+((y-z₀.im:ℝ):ℂ)*I := by
      push_cast
      linear_combination Complex.re_add_im z₀
    apply Metric.mem_closedBall.mpr
    rw [dist_eq_norm,he]
    exact (norm_add_le _ _).trans (by
      simpa only [Complex.norm_real,Real.norm_eq_abs,Complex.norm_mul,Complex.norm_I,mul_one]
        using (show |x-z₀.re|+|y-z₀.im|≤δ by linarith only [hx',hy',hδ]))
  · intro z hz hhi hmem
    obtain ⟨t,ht,rfl⟩ := (hLocal z hz).mp hmem
    obtain ⟨l,r,_,_,_,hNoHits⟩ := actual_physical_turn_strict_max_clipped_root_limits
      D side hρ hsmall hCap hRange hLt htR hInc hDec
    exact hNoHits (P t).im hhi t (Ioo_subset_Icc_self ht) rfl

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_stopped_strict_max_turn_local_horizontal_clip
