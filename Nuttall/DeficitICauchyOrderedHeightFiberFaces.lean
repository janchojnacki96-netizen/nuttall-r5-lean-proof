import Nuttall.DeficitICauchyActualStoppingHeightBandOrder
import Mathlib.Data.Nat.Find
import Mathlib.Data.Finset.Sort

namespace Nuttall.DeficitI
open Set
noncomputable section

/-- Once the actual graph pieces are ordered at a single height
in a crossing-free band, the SAME finite order gives every
horizontal fiber. Re-sorting separately at each height would hide
the identity of the incident faces. -/
theorem ordered_height_fiber_of_one_anchor
    {n : ℕ} {a b ya : ℝ} {e : Fin n→ℝ→ℝ}
    (ha : ya∈Ioo a b)
    (hC : ∀ j, ContinuousOn (e j) (Ioo a b))
    (hNo : ∀ i j, i≠j → ∀ y∈Ioo a b, e i y≠e j y)
    (hAt : StrictMono (fun j => e j ya)) :
    ∀ y∈Ioo a b, StrictMono (fun j => e j y) := by
  intro y hy i j hij
  exact strict_height_graph_order_persists ha (hC i) (hC j) (hNo i j hij.ne)
    (hAt hij) y hy

/-- Choose the order exactly once by sorting ORIGINAL graph labels
via their abscissae at the anchor. The resulting equivalence carries
the same label to each adjacent strip throughout the band. -/
theorem finite_height_graph_anchors_ordered_on_band
    {ι : Type*} [Fintype ι] {a b ya : ℝ} {e : ι→ℝ→ℝ}
    (ha : ya∈Ioo a b)
    (hC : ∀ j, ContinuousOn (e j) (Ioo a b))
    (hNo : ∀ i j, i≠j → ∀ y∈Ioo a b, e i y≠e j y) :
    ∃ m : ℕ, ∃ A : Fin m ≃ ι, ∀ y∈Ioo a b, StrictMono (fun j => e (A j) y) := by
  classical
  let S := Finset.univ.image (fun i : ι => e i ya)
  let O := S.orderEmbOfFin (k:=S.card) rfl
  have hWitness (j : Fin S.card) : ∃ i : ι, e i ya=O j := by
    have hMem : O j∈S := S.orderEmbOfFin_mem rfl j
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hMem
    exact ⟨i,hi⟩
  let A : Fin S.card→ι := fun j => Classical.choose (hWitness j)
  have hA (j : Fin S.card) : e (A j) ya=O j := Classical.choose_spec (hWitness j)
  have hi : Function.Injective A := by
    intro u v h
    apply O.injective
    rw [← hA u,← hA v,h]
  have hs : Function.Surjective A := by
    intro i
    have hMem : e i ya∈S := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
    have hRange : e i ya∈range O := by
      rw [show range O=(S : Set ℝ) from S.range_orderEmbOfFin rfl]
      exact hMem
    obtain ⟨j,hj⟩ := hRange
    refine ⟨j,?_⟩
    by_contra hn
    exact hNo (A j) i hn ya ha ((hA j).trans hj)
  let B := Equiv.ofBijective A ⟨hi,hs⟩
  refine ⟨S.card,B,?_⟩
  apply ordered_height_fiber_of_one_anchor ha (fun j => hC (B j))
    (fun i j h => hNo (B i) (B j) (fun he => h (B.injective he)))
  intro i j hij
  change e (A i) ya<e (A j) ya
  rw [hA i,hA j]
  exact O.strictMono hij

/-- A point in a horizontal fiber, off all edges and strictly
inside the two frame sides, belongs to exactly one adjacent
face interval. The face index is independent of heights. -/
theorem ordered_height_fiber_unique_adjacent_face
    {n : ℕ} (x : Fin (n+1)→ℝ) (hX : StrictMono x) {t : ℝ}
    (h0 : x 0<t) (h1 : t<x (Fin.last n))
    (hOff : ∀ j : Fin (n+1), x j≠t) :
    ∃! i : Fin n, x i.castSucc<t ∧ t<x i.succ := by
  let p (k : ℕ) := ∃ hk : k<n+1, t<x ⟨k,hk⟩
  have hp : ∃ k, p k := ⟨n, Nat.lt_succ_self _,h1⟩
  let k := Nat.find hp
  obtain ⟨hk,hkx⟩ := Nat.find_spec hp
  have hkp : 0<k := by
    by_contra! hh
    have he : (⟨k,hk⟩ : Fin (n+1))=0 := Fin.ext (show k=0 by omega)
    rw [he] at hkx
    exact h0.not_gt hkx
  let i : Fin n := ⟨k-1,by omega⟩
  have hR : i.succ=(⟨k,hk⟩ : Fin (n+1)) := by
    apply Fin.ext
    change (k-1)+1=k
    omega
  have hL : ¬ t<x i.castSucc := by
    intro H
    have hc : p (k-1) := ⟨i.castSucc.isLt,H⟩
    have h := Nat.find_min' hp hc
    change k≤k-1 at h
    omega
  have hI : x i.castSucc<t ∧ t<x i.succ :=
    ⟨lt_of_le_of_ne (le_of_not_gt hL) (hOff _),by rwa [hR]⟩
  refine ⟨i,hI,?_⟩
  intro j hj
  rcases lt_trichotomy j i with hj'|he|hj'
  · have hAdj : j.succ ≤ i.castSucc := by
      change j.val + 1 ≤ i.val
      change j.val < i.val at hj'
      omega
    exact ((hj.2.trans_le (hX.monotone hAdj)).not_gt hI.1).elim
  · exact he
  · have hAdj : i.succ ≤ j.castSucc := by
      change i.val + 1 ≤ j.val
      change i.val < j.val at hj'
      omega
    exact ((hI.2.trans_le (hX.monotone hAdj)).not_gt hj.1).elim

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.ordered_height_fiber_of_one_anchor
#print axioms Nuttall.DeficitI.finite_height_graph_anchors_ordered_on_band
#print axioms Nuttall.DeficitI.ordered_height_fiber_unique_adjacent_face
