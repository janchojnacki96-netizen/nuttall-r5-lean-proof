import Nuttall.DeficitIActualStoppedSquareNativeFluxFiniteReassembly

/-! The fixed-square canonical calendar supplies the exact finite gap
index for native fluxes. The row permutation is the same one retained
by the framed physical bands. -/
namespace Nuttall.DeficitI
open Complex Set Filter MeasureTheory
open scoped BigOperators Interval Topology
noncomputable section
set_option autoImplicit false

private theorem actual_framed_mark_set (marks₀ : Finset ℝ) (T : ℝ) :
    ((↑(insert (-T) (insert T marks₀)) : Set ℝ)) =
      ({-T,T} : Set ℝ) ∪ (marks₀ : Set ℝ) := by
  ext x
  change x∈insert (-T) (insert T marks₀) ↔ (x = -T ∨ x=T) ∨ x∈marks₀
  simp only [Finset.mem_insert,or_assoc]

/-- Use exactly the fixed physical marks and the two moving frame
heights. The adjacent slab coordinates are the actual gap endpoints. -/
theorem actual_fixed_square_height_gap_equiv_frame_marks
    (marks₀ : Finset ℝ) {T : ℝ} {n : ℕ}
    (Y : Fin (n+2) → ℝ) (hY : StrictMono Y)
    (hBot : Y 0 = -T) (hTop : Y (Fin.last (n+1)) = T)
    (hRange : Set.range Y = ({-T,T} : Set ℝ) ∪ (marks₀ : Set ℝ)) :
    let marks := insert (-T) (insert T marks₀)
    ∃ band : Fin (n+1) ≃ (d8ActualTrimmedSquareHeightGaps marks (-T) T : Set (ℝ×ℝ)),
      ∀ i, (band i).1 = (Y i.castSucc,Y i.succ) := by
  intro marks
  have hm : Set.range Y = (marks : Set ℝ) := hRange.trans (actual_framed_mark_set marks₀ T).symm
  have hIn : Set.range Y ⊆ Icc (-T) T := by
    rintro _ ⟨i,rfl⟩
    exact ⟨hBot.symm.trans_le (hY.monotone (Fin.zero_le i)),
      (hY.monotone (Fin.le_last i)).trans_eq hTop⟩
  have hh : Set.range Y = (marks : Set ℝ) ∩ Icc (-T) T := by
    apply Subset.antisymm
    · intro y hy
      exact ⟨by rwa [←hm],hIn hy⟩
    · intro y hy
      rw [hm]
      exact hy.1
  exact actual_trimmed_square_height_gap_equiv_sorted marks Y hY hh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2600000 in
/-- Exact all-band native hCover for the fixed physical square.
The auxiliary rows contribute zero; native start/stop are the same
chosen inverse at the two trim heights, stored in increasing
native arclength order. No H-bank data are used or constructed. -/
theorem actual_fixed_square_native_hCover_of_same_rows
    (E : Bool → CauchyLensEndpointAssemblyData)
    (M : Bool → D8StoppedLipParent → CauchyAnalyticSource) (R : D8StoppedArcRefinement M)
    {Lchart : Bool → ℂ → ℂ} {r S dlo dhi K : Bool → ℝ}
    (D : ∀ tip, PhysicalEndpointInverseCertificate (E tip).chart.tip (Lchart tip)
      (r tip) (S tip) (dlo tip) (dhi tip) (K tip))
    (C₁ b : ℝ) (χ : ℝ → ℝ)
    (circle : Bool → ℝ) (kind : Bool → D8StoppedLipParent → D8StoppedContinuationDirection)
    (Hminus : D8StoppedArcIndex E M R → ℝ → D8Row)
    (Δ : D8StoppedArcIndex E M R → ℝ → D8JumpMatrix)
    (pole : ℂ) (k : Fin 2) (marks₀ : Finset ℝ) {T : ℝ} {n : ℕ}
    (Y : Fin (n+2) → ℝ)
    (hRange : Set.range Y = ({-T,T} : Set ℝ) ∪ (marks₀ : Set ℝ)) :
    let marks := insert (-T) (insert T marks₀)
    let J := D8StoppedArcIndex E M R
    let P := D8AugmentedHeightParent E M R
    let B := (d8ActualTrimmedSquareHeightGaps marks (-T) T : Set (ℝ×ℝ))
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E M R)
    let y := fun j s => ((A j).point s).im
    let G := fun j s =>
      (cauchyArcCauchyScale (d8StoppedContourOrientation circle kind j.1:ℂ) *
        ((A j).tangent s/((A j).point s-pole))) * (d8RowMul (Hminus j s) (Δ j s)).ofLp k
    ∀ (band : Fin (n+1) ≃ B)
      (rows : ∀ e : B, ∀ p : P,
        D8HeightBandArcRows (d8AugmentedHeightParentCarrier E M R D C₁ b χ p) e.1.1 e.1.2)
      (m : Fin (n+1) → ℕ)
      (ord : ∀ i, Fin (m i) ≃ Sigma (fun p : P => Fin (rows (band i) p).count))
      (inv : ∀ e : B, ∀ j : J, Fin (rows e (Sum.inl j)).count → ℝ → ℝ),
    (∀ e j i v, v∈Ioo e.1.1 e.1.2 →
      inv e j i v∈(A j).support ∧
      (A j).point (inv e j i v)=TruncatedDeformation.cartPoint ((rows e (Sum.inl j)).X i v) v) →
    (∀ e j i, ∃ l r : ℝ, (StrictMonoOn (y j) (Icc l r) ∨ StrictAntiOn (y j) (Icc l r)) ∧
      ∀ v∈Ioo e.1.1 e.1.2, inv e j i v ∈ Icc l r) →
    (∀ j, IntegrableOn (G j) (A j).support volume) →
    let lo := fun i : Fin (n+1) => (band i).1.1
    let hi := fun i : Fin (n+1) => (band i).1.2
    let start (δ : ℝ) (i : Fin (n+1)) (e : Fin (m i)) : ℝ :=
      match ord i e with
      | ⟨Sum.inl j,r⟩ => min (inv (band i) j r (lo i + δ)) (inv (band i) j r (hi i - δ))
      | ⟨Sum.inr _,_⟩ => 0
    let stop (δ : ℝ) (i : Fin (n+1)) (e : Fin (m i)) : ℝ :=
      match ord i e with
      | ⟨Sum.inl j,r⟩ => max (inv (band i) j r (lo i + δ)) (inv (band i) j r (hi i - δ))
      | ⟨Sum.inr _,_⟩ => 0
    let Native (δ : ℝ) (i : Fin (n+1)) := ∑ e : Fin (m i),
      match (ord i e).1 with
      | Sum.inl j => ∫ s in start δ i e..stop δ i e, G j s
      | Sum.inr _ => 0
    ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ),
      (∑ i, Native δ i) =
        ∑ j, ∫ s in ((A j).support ∩ {t : ℝ | ∀ v∈Set.range Y, δ≤|y j t-v|}) ∩
          {t : ℝ | |y j t|≤T}, G j s := by
  intro marks J P B A y G band rows m ord inv hInv hMono hInt lo hi start stop Native
  classical
  have hBot : -T∈marks := by simp [marks]
  have hTop : T∈marks := by simp [marks]
  have hm : Set.range Y = (marks : Set ℝ) := hRange.trans (actual_framed_mark_set marks₀ T).symm
  have hPos : ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ), 0 < δ := self_mem_nhdsWithin
  have hSmall : ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ),
      ∀ e : B, e∈(Set.univ : Set B) → e.1.1+δ≤e.1.2-δ := by
    apply (Set.finite_univ.eventually_all).mpr
    intro e _
    have hle : e.1.1 < e.1.2 := by
      have he := e.2
      change e.1∈(marks.product marks).filter (fun g =>
        -T ≤ g.1 ∧ g.2 ≤ T ∧ g.1 < g.2 ∧ Disjoint (Ioo g.1 g.2) (marks : Set ℝ)) at he
      exact (Finset.mem_filter.mp he).2.2.2.1
    have hd : 0 < (e.1.2-e.1.1)/2 := div_pos (sub_pos.mpr hle) (by norm_num)
    have hNear : ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ), δ < (e.1.2-e.1.1)/2 :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hd)
    exact hNear.mono (fun δ h => by linarith only [h])
  filter_upwards [hPos,hSmall] with δ hδ hs
  let endpoints := fun (e : B) (j : J) (i : Fin (rows e (Sum.inl j)).count) =>
    (min (inv e j i (e.1.1+δ)) (inv e j i (e.1.2-δ)),
     max (inv e j i (e.1.1+δ)) (inv e j i (e.1.2-δ)))
  let val : ∀ (e : B) (p : P), Fin (rows e p).count → ℂ := fun e p =>
    match p with
    | Sum.inl j => fun i => ∫ s in (endpoints e j i).1..(endpoints e j i).2, G j s
    | Sum.inr _ => fun _ => 0
  have hOld := actual_stopped_square_native_fluxes_eq_windowed_event_trim E M R D C₁ b χ
    circle kind Hminus Δ pole k marks (T:=T) (δ:=δ) hBot hTop hδ band rows m ord inv hInv (fun e => hs e (mem_univ e)) hMono hInt
  change (∑ i : Fin (n+1), ∑ e : Fin (m i), val (band i) (ord i e).1 (ord i e).2) =
    ∑ j, ∫ s in ((A j).support ∩ {t : ℝ | ∀ v∈(marks : Set ℝ), δ≤|y j t-v|}) ∩
      {t : ℝ | |y j t|≤T}, G j s at hOld
  rw [←hm] at hOld
  refine Eq.trans (Finset.sum_congr rfl (fun i _ => ?_)) hOld
  change (∑ e : Fin (m i), match (ord i e).1 with
    | Sum.inl j => ∫ s in start δ i e..stop δ i e, G j s
    | Sum.inr _ => 0) = ∑ e : Fin (m i), val (band i) (ord i e).1 (ord i e).2
  apply Finset.sum_congr rfl
  intro e _
  -- Rewrite this very dependent ordinal, not a new row permutation.
  cases hOrd : ord i e with
  | mk p j =>
    cases p <;> simp only [start,stop,val,endpoints,lo,hi,hOrd]

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_fixed_square_height_gap_equiv_frame_marks
#print axioms Nuttall.DeficitI.actual_fixed_square_native_hCover_of_same_rows
