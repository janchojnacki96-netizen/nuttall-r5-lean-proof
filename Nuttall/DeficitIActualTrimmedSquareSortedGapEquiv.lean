import Nuttall.DeficitIActualNativeSquareSliceUniqueFragments
import Nuttall.DeficitICauchyNativeCentralMiddlePaneJump

namespace Nuttall.DeficitI
open Complex Set TruncatedDeformation MeasureTheory
open scoped BigOperators Interval
noncomputable section

/-- Ordered adjacent fixed-square positions and the actual finite
calendar gaps are exactly the same finite index. This is the
bridge from per-source parameter exhaustion to the cap telescope. -/
theorem actual_trimmed_square_height_gap_equiv_sorted
    (marks : Finset ℝ) {bottom top : ℝ} {n : ℕ}
    (Y : Fin (n+1) → ℝ) (hY : StrictMono Y)
    (hRange : Set.range Y = (marks:Set ℝ) ∩ Icc bottom top) :
    ∃ e : Fin n ≃ (d8ActualTrimmedSquareHeightGaps marks bottom top : Set (ℝ×ℝ)),
      ∀ i, (e i).1 = (Y i.castSucc,Y i.succ) := by
  classical
  let G := (d8ActualTrimmedSquareHeightGaps marks bottom top : Set (ℝ×ℝ))
  have hG (g : ℝ×ℝ) : g∈G ↔ g.1∈marks ∧ g.2∈marks ∧
      bottom≤g.1 ∧ g.2≤top ∧ g.1<g.2 ∧ Disjoint (Ioo g.1 g.2) (marks:Set ℝ) := by
    have hp : g ∈ marks.product marks ↔ g.1 ∈ marks ∧ g.2 ∈ marks := Finset.mem_product
    simp only [G,Finset.mem_coe,d8ActualTrimmedSquareHeightGaps,Finset.mem_filter,hp,and_assoc]
  have hMem (j : Fin (n+1)) : Y j∈(marks:Set ℝ) ∩ Icc bottom top := by
    rw [←hRange]
    exact mem_range_self j
  have hAdj (i : Fin n) : (Y i.castSucc,Y i.succ)∈G := by
    have hlt : i.castSucc < i.succ := by change i.val < i.val+1; omega
    refine (hG _).mpr ⟨(hMem _).1,(hMem _).1,(hMem _).2.1,(hMem _).2.2,hY hlt,?_⟩
    apply Set.disjoint_left.mpr
    intro t hT hMark
    have ht : t∈(marks:Set ℝ)∩Icc bottom top :=
      ⟨hMark,⟨(hMem i.castSucc).2.1.trans hT.1.le,hT.2.le.trans (hMem i.succ).2.2⟩⟩
    rw [←hRange] at ht
    obtain ⟨k,hk⟩ := ht
    rw [←hk] at hT
    have hlo := hY.lt_iff_lt.mp hT.1
    have hhi := hY.lt_iff_lt.mp hT.2
    change i.val < k.val at hlo
    change k.val < i.val+1 at hhi
    omega
  let e : Fin n → G := fun j => ⟨(Y j.castSucc,Y j.succ),hAdj j⟩
  have hInjective : Function.Injective e := by
    intro i j he
    have h : Y i.castSucc=Y j.castSucc := congrArg (fun p : G => p.val.1) he
    exact Fin.ext (congrArg (fun a : Fin (n+1) => a.val) (hY.injective h))
  have hSurj : Function.Surjective e := by
    intro g
    obtain ⟨hl,hr,hLB,hRT,hlt,hGap⟩ := (hG g.1).mp g.2
    have hLR : g.1.1∈Set.range Y := by
      rw [hRange]
      exact ⟨hl,⟨hLB,hlt.le.trans hRT⟩⟩
    have hUR : g.1.2∈Set.range Y := by
      rw [hRange]
      exact ⟨hr,⟨hLB.trans hlt.le,hRT⟩⟩
    obtain ⟨j,hj⟩ := hLR
    obtain ⟨k,hk⟩ := hUR
    have hjk : j < k := hY.lt_iff_lt.mp (by rwa [hj,hk])
    have hjN : j.val<n := by omega
    let i : Fin n := ⟨j.val,hjN⟩
    have hj' : i.castSucc=j := Fin.ext rfl
    have hSame : i.succ=k := by
      by_contra hn
      have hki : i.succ<k := by
        refine lt_of_le_of_ne ?_ hn
        change j.val+1≤k.val
        change j.val < k.val at hjk
        omega
      have hji : j < i.succ := by change j.val < j.val+1; omega
      have hA : g.1.1<Y i.succ := by rw [←hj]; exact hY hji
      have hB : Y i.succ<g.1.2 := by rw [←hk]; exact hY hki
      exact Set.disjoint_left.mp hGap ⟨hA,hB⟩ (hMem i.succ).1
    refine ⟨i,Subtype.ext (Prod.ext ?_ ?_)⟩
    · change Y i.castSucc = g.1.1
      exact (congrArg Y hj').trans hj
    · change Y i.succ = g.1.2
      exact (congrArg Y hSame).trans hk
  exact ⟨Equiv.ofBijective e ⟨hInjective,hSurj⟩,fun _ => rfl⟩


/-- Reindex the actual ordered rows from slab order to their
unaltered D9 source labels, maintaining every native fragment
when a single parent returns multiple active branches. -/
theorem actual_sorted_square_native_flux_reindex
    (E : Bool → CauchyLensEndpointAssemblyData)
    (M : Bool → D8StoppedLipParent → CauchyAnalyticSource) (R : D8StoppedArcRefinement M)
    (circle : Bool → ℝ) (kind : Bool → D8StoppedLipParent → D8StoppedContinuationDirection)
    (Hminus : D8StoppedArcIndex E M R → ℝ → D8Row)
    (Δ : D8StoppedArcIndex E M R → ℝ → D8JumpMatrix) (pole : ℂ) (k : Fin 2)
    (marks : Finset ℝ) (T : ℝ) {n : ℕ} :
    let J := D8StoppedArcIndex E M R
    let P := D8AugmentedHeightParent E M R
    let B := (d8ActualTrimmedSquareHeightGaps marks (-T) T : Set (ℝ×ℝ))
    ∀ (band : Fin n ≃ B) (count : B → P → ℕ) (m : Fin n → ℕ)
      (ord : ∀ i, Fin (m i) ≃ Sigma (fun p : P => Fin (count (band i) p)))
      (interval : ∀ b : B, ∀ j : J, Fin (count b (Sum.inl j)) → ℝ×ℝ),
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E M R)
    let G := fun j s =>
      (cauchyArcCauchyScale (d8StoppedContourOrientation circle kind j.1:ℂ) *
        ((A j).tangent s/((A j).point s-pole))) * (d8RowMul (Hminus j s) (Δ j s)).ofLp k
    let val : ∀ (b : B) (p : P), Fin (count b p) → ℂ := fun b p =>
      match p with
      | Sum.inl j => fun r => ∫ s in (interval b j r).1..(interval b j r).2, G j s
      | Sum.inr _ => fun _ => 0
    (∑ i : Fin n, ∑ e : Fin (m i), val (band i) (ord i e).1 (ord i e).2) =
      ∑ j : J, ∑ b : B, ∑ r : Fin (count b (Sum.inl j)),
        ∫ s in (interval b j r).1..(interval b j r).2, G j s := by
  intro J P B band count m ord interval A G val
  classical
  let Whole := fun (b : B) (j : J) => ∑ r : Fin (count b (Sum.inl j)),
    ∫ s in (interval b j r).1..(interval b j r).2, G j s
  have hOne (i : Fin n) :
      (∑ e : Fin (m i), val (band i) (ord i e).1 (ord i e).2) =
        ∑ j : J, Whole (band i) j := by
    have hEq := Fintype.sum_equiv (ord i)
      (fun e => val (band i) (ord i e).1 (ord i e).2)
      (fun e => val (band i) e.1 e.2) (fun _ => rfl)
    rw [Fintype.sum_sigma] at hEq
    change _ = ∑ p : J ⊕ Option (Bool ⊕ (Bool×Option Bool)),
      (∑ r : Fin (count (band i) p), val (band i) p r) at hEq
    rw [Fintype.sum_sum_type] at hEq
    simpa only [val,Whole,Finset.sum_const_zero,add_zero] using hEq
  calc
    _ = ∑ i : Fin n, ∑ j : J, Whole (band i) j :=
      Finset.sum_congr rfl (fun i _ => hOne i)
    _ = ∑ j : J, ∑ i : Fin n, Whole (band i) j := Finset.sum_comm
    _ = _ := by
      exact Finset.sum_congr rfl (fun j _ => Fintype.sum_equiv band
        (fun i => Whole (band i) j) (fun b => Whole b j) (fun _ => rfl))

end
end Nuttall.DeficitI
