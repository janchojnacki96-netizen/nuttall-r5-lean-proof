import Nuttall.DeficitIActualTurnFiniteParameterEventMarks
import Nuttall.DeficitIStrictHeightOnCriticalGap
import Nuttall.DeficitICauchyActualNativeRefinementConstructors
import Nuttall.DeficitICauchyNativeCentralMiddlePaneJump
import Mathlib.Data.Finset.Sort

namespace Nuttall.DeficitI
open Complex Set Filter MeasureTheory LensEndpointAngles LensCommonCollar
open scoped Interval BigOperators
noncomputable section

set_option maxHeartbeats 3800000 in
/-- Insert every event level into the original native turn cell.
Neither the D9 source index nor the native density or orientation
is replaced: only the one literal integral is split at finite marks.
The continuous strictly increasing radial chart is the actual
arclength inverse on this same child, passed by its exact point equation. -/
theorem actual_native_turn_cell_Cauchy_split_at_height_events
    {q : LensCommonCollar.Scales} {B : ℂ}
    {F FPrime FSecond Z ZPrime : ℂ→ℂ} {sgn : ℝ}
    (D : LensCommonCollar.Chart q B F FPrime FSecond Z ZPrime sgn)
    (side : Bool) {ρ : ℝ} (hρ : 0<ρ) (hsmall : 2*q.c₁ ≤ q.C₁)
    (hCap : 2*(q.C₁*ρ)<q.S) {levels : Set ℝ} (hLevels : levels.Finite)
    (E : Bool→CauchyLensEndpointAssemblyData)
    (M : Bool→D8StoppedLipParent→CauchyAnalyticSource)
    (R : D8StoppedArcRefinement M) (circle : Bool→ℝ)
    (kind : Bool→D8StoppedLipParent→D8StoppedContinuationDirection)
    (bank tip : Bool) (i : Fin (R bank ((Sum.inl (tip,false) : D8StoppedLipParent))).cells.count)
    (rad : ℝ→ℝ)
    (Hminus : D8StoppedArcIndex E M R→ℝ→D8Row)
    (Δ : D8StoppedArcIndex E M R→ℝ→D8JumpMatrix)
    (k : Fin 2) (z : ℂ) :
    let W := R bank ((Sum.inl (tip,false) : D8StoppedLipParent))
    let j : D8StoppedArcIndex E M R := ⟨Sum.inr (bank,(Sum.inl (tip,false) : D8StoppedLipParent)),i⟩
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E M R) j
    let a := q.C₁*ρ
    let b := 2*a
    let y := fun t : ℝ => (Z (lensTransition ρ q.c₁ q.C₁ side t)).im
    let h := fun s : ℝ => (A.point s).im
    let G := fun s => (cauchyArcCauchyScale ((d8StoppedContourOrientation circle kind j.1:ℝ):ℂ) *
      (A.tangent s/(A.point s-z))) * (d8RowMul (Hminus j s) (Δ j s)).ofLp k
    MapsTo rad (Icc 0 W.length) (Icc a b) →
    ContinuousOn rad (Icc 0 W.length) →
    StrictMonoOn rad (Icc 0 W.length) →
    (∀ s∈Icc 0 W.length, A.point s=Z (lensTransition ρ q.c₁ q.C₁ side (rad s))) →
    ContinuousOn y (Icc a b) → ContinuousOn (deriv y) (Ioo a b) →
    IntegrableOn G A.support volume →
    ∃ N : ℕ, ∃ ξ : ℕ→ℝ,
      ξ 0=0 ∧ ξ N=W.length ∧
      (∀ n<N, ξ n<ξ (n+1)) ∧
      (∀ n<N, (StrictMonoOn h (Icc (ξ n) (ξ (n+1))) ∨ StrictAntiOn h (Icc (ξ n) (ξ (n+1))))) ∧
      (∀ n<N, ∀ s∈Ioo (ξ n) (ξ (n+1)), h s ∉ levels ∧ deriv y (rad s)≠0) ∧
      ((∫ s in A.support, G s) = (Finset.range N).sum (fun n => (∫ s in ξ n..ξ (n+1), G s))) := by
  intro W j A a b y h G hRad hRadCont hRadMono hPoint hY hY' hInt
  classical
  have hAS : A.support=Icc 0 W.length := (W.chart i).support
  have hM0 : 0 ≤ W.length := (W.chart i).shortData.length_nonneg
  let J := Icc 0 W.length
  let events := ({a,b}:Set ℝ) ∪ (Icc a b ∩ ((deriv y) ⁻¹' {0} ∪ y ⁻¹' levels))
  have hEvents : events.Finite :=
    actual_physical_turn_finite_parameter_event_marks D side hρ hsmall hCap hLevels
  let marks := ({0,W.length}:Set ℝ) ∪ (J ∩ rad ⁻¹' events)
  have hMarks : marks.Finite := by
    refine ((finite_singleton W.length).insert (0:ℝ)).union ?_
    exact (hEvents.subset (show rad '' (J ∩ rad ⁻¹' events) ⊆ events from
      by rintro _ ⟨u,hu,he⟩; exact he ▸ hu.2)).of_finite_image (hRadMono.injOn.mono inter_subset_left)
  let e := hMarks.toFinset
  have hn : (0:ℝ)∈marks := Or.inl (by simp)
  have hEnd : W.length∈marks := Or.inl (by simp)
  have hAll : marks⊆J := by
    intro x hx
    rcases hx with hx|hx
    · simp only [mem_insert_iff,mem_singleton_iff] at hx
      rcases hx with rfl|rfl
      · exact ⟨le_rfl,hM0⟩
      · exact ⟨hM0,le_rfl⟩
    · exact hx.1
  have he : e.Nonempty := ⟨0, hMarks.mem_toFinset.mpr hn⟩
  let N := e.card-1
  have hcard : 0<e.card := Finset.card_pos.mpr he
  have hc : e.card=N+1 := by dsimp only [N]; omega
  let ξ := fun n : ℕ => e.orderEmbOfFin hc ⟨min n N, lt_of_le_of_lt (min_le_right _ _) (Nat.lt_succ_self _)⟩
  have hxMem (n : ℕ) : ξ n∈marks :=
    hMarks.mem_toFinset.mp (e.orderEmbOfFin_mem hc _)
  have hxJ (n : ℕ) : ξ n∈J := hAll (hxMem n)
  have hRange (x : ℝ) (hx : x∈marks) : ∃ n ≤ N, ξ n=x := by
    have hx' : x∈range (e.orderEmbOfFin hc) := by
      rw [e.range_orderEmbOfFin hc]
      exact hMarks.mem_toFinset.mpr hx
    obtain ⟨v,hv⟩ := hx'
    have hvN : (v:ℕ)≤N := Nat.le_of_lt_succ v.isLt
    refine ⟨v,hvN,?_⟩
    have he' : (⟨min (v:ℕ) N, lt_of_le_of_lt (min_le_right _ _) (Nat.lt_succ_self _)⟩ : Fin (N+1))=v :=
      Fin.ext (min_eq_left hvN)
    change e.orderEmbOfFin hc _=x
    rw [he']
    exact hv
  have hMono : Monotone ξ := by
    intro u v huv
    apply (e.orderEmbOfFin hc).monotone
    exact min_le_min_right N huv
  have hξ0 : ξ 0=0 := by
    obtain ⟨n,hn',hN⟩ := hRange 0 hn
    exact le_antisymm (hN ▸ hMono (Nat.zero_le n)) (hxJ 0).1
  have hξN : ξ N=W.length := by
    obtain ⟨n,hn',hN⟩ := hRange _ hEnd
    exact le_antisymm (hxJ N).2 (hN ▸ hMono hn')
  have hξs (n : ℕ) (hn : n<N) : ξ n<ξ (n+1) := by
    apply (e.orderEmbOfFin hc).strictMono
    change min n N < min (n+1) N
    rw [min_eq_left hn.le,min_eq_left (Nat.succ_le_of_lt hn)]
    exact Nat.lt_succ_self _
  have hNo (n : ℕ) (hn : n<N) (s : ℝ) (hs : s∈Ioo (ξ n) (ξ (n+1))) : s∉marks := by
    intro hm
    obtain ⟨m,hmN,hr⟩ := hRange s hm
    rcases le_or_gt m n with hmn|hnm
    · exact (not_le_of_gt hs.1) (hr ▸ hMono hmn)
    · exact (not_le_of_gt hs.2) (hr ▸ hMono (Nat.succ_le_of_lt hnm))
  have hSub (n : ℕ) : Icc (ξ n) (ξ (n+1)) ⊆ J :=
    Icc_subset_Icc (hxJ n).1 (hxJ (n+1)).2
  have hMark (n : ℕ) (hn : n<N) (v : ℝ) (hv : v∈Ioo (rad (ξ n)) (rad (ξ (n+1)))) :
      v∉events := by
    intro hE
    have hh := hRadCont.mono (hSub n)
    obtain ⟨s,hs,he⟩ := (intermediate_value_Icc (hξs n hn).le hh)
      (Ioo_subset_Icc_self hv)
    have hneL : s≠ξ n := fun e => hv.1.ne (by simpa only [e] using he)
    have hneR : s≠ξ (n+1) := fun e => hv.2.ne (by simpa only [e] using he.symm)
    have hE' : s∈rad ⁻¹' events := by
      change rad s∈events
      rw [he]
      exact hE
    exact hNo n hn s ⟨lt_of_le_of_ne hs.1 (Ne.symm hneL),lt_of_le_of_ne hs.2 hneR⟩
      (Or.inr ⟨hSub n hs,hE'⟩)
  have hMonos (n : ℕ) (hn : n<N) :
      StrictMonoOn h (Icc (ξ n) (ξ (n+1))) ∨ StrictAntiOn h (Icc (ξ n) (ξ (n+1))) := by
    let J' := Icc (rad (ξ n)) (rad (ξ (n+1)))
    have hJ' : J'⊆Icc a b := Icc_subset_Icc (hRad (hxJ n)).1 (hRad (hxJ (n+1))).2
    have hN (v : ℝ) (hv : v∈Ioo (rad (ξ n)) (rad (ξ (n+1)))) : deriv y v≠0 :=
      fun e => hMark n hn v hv (Or.inr ⟨hJ' (Ioo_subset_Icc_self hv),Or.inl e⟩)
    have hYC := hY'.mono (Ioo_subset_Ioo (hRad (hxJ n)).1 (hRad (hxJ (n+1))).2)
    have hMaps : MapsTo rad (Icc (ξ n) (ξ (n+1))) J' := by
      intro s hs
      exact ⟨hRadMono.monotoneOn (hxJ n) (hSub n hs) hs.1,
        hRadMono.monotoneOn (hSub n hs) (hxJ (n+1)) hs.2⟩
    have he (s : ℝ) (hs : s∈J) : h s=y (rad s) := congrArg Complex.im (hPoint s hs)
    rcases strict_height_on_each_critical_gap (hY.mono hJ') hYC hN with hm|hm
    · left
      intro u hu v hv huv
      rw [he u (hSub n hu),he v (hSub n hv)]
      exact hm (hMaps hu) (hMaps hv) (hRadMono (hSub n hu) (hSub n hv) huv)
    · right
      intro u hu v hv huv
      rw [he u (hSub n hu),he v (hSub n hv)]
      exact hm (hMaps hu) (hMaps hv) (hRadMono (hSub n hu) (hSub n hv) huv)
  have hsInt : IntervalIntegrable G volume 0 W.length := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hM0]
    apply hInt.mono_set
    rw [hAS]
    exact Ioc_subset_Icc_self
  have hs' (n : ℕ) (hn : n<N) : IntervalIntegrable G volume (ξ n) (ξ (n+1)) :=
    hsInt.mono_set (by
      rw [uIcc_of_le (hξs n hn).le,uIcc_of_le hM0]
      exact hSub n)
  refine ⟨N,ξ,hξ0,hξN,hξs,hMonos,?_,?_⟩
  · intro n hn s hs
    have hsJ := hSub n (Ioo_subset_Icc_self hs)
    have hE : rad s∉events := fun e => hNo n hn s hs (Or.inr ⟨hsJ,e⟩)
    constructor
    · intro hL
      have hEq : h s = y (rad s) := congrArg Complex.im (hPoint s hsJ)
      have hL' : rad s∈y ⁻¹' levels := by
        change y (rad s)∈levels
        rw [← hEq]
        exact hL
      exact hE (Or.inr ⟨hRad hsJ,Or.inr hL'⟩)
    · intro hD
      exact hE (Or.inr ⟨hRad hsJ,Or.inl hD⟩)
  · have hSum := intervalIntegral.sum_integral_adjacent_intervals hs'
    rw [hξ0,hξN,intervalIntegral.integral_of_le hM0] at hSum
    have he : (∫ x in Ioc 0 W.length, G x)=(∫ x in Icc 0 W.length, G x) := MeasureTheory.integral_Icc_eq_integral_Ioc.symm
    rw [he,← hAS] at hSum
    exact hSum.symm

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_native_turn_cell_Cauchy_split_at_height_events
