import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Interval.Finset.Nat

namespace Nuttall


/-- Rank counted with zero as the lowest element of a finite set. -/
def schurFiniteRank {α : Type*} [LinearOrder α] (s : Finset α) (x : α) : ℕ :=
  (s.filter (fun y => y<x)).card

theorem schurFiniteRank_orderEmbOfFin {α : Type*} [LinearOrder α] (s : Finset α)
    (i : Fin s.card) : schurFiniteRank s (s.orderEmbOfFin rfl i)=i.val := by
  classical
  let e := s.orderEmbOfFin rfl
  have E : s.filter (fun x => x<e i) = (Finset.Iio i).map e.toEmbedding := by
    ext x
    constructor
    · intro hx
      obtain ⟨hxS,hxi⟩ := Finset.mem_filter.mp hx
      obtain ⟨j,hj⟩ := (s.orderIsoOfFin rfl).surjective ⟨x,hxS⟩
      have hje : e j=x := congrArg Subtype.val hj
      exact Finset.mem_map.mpr ⟨j,Finset.mem_Iio.mpr (e.lt_iff_lt.mp (by simpa only [hje] using hxi)),hje⟩
    · intro hx
      obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hx
      exact Finset.mem_filter.mpr ⟨s.orderEmbOfFin_mem rfl j,e.strictMono (Finset.mem_Iio.mp hj)⟩
  unfold schurFiniteRank
  change (s.filter (fun x => x<e i)).card = _
  rw [E,Finset.card_map,Fin.card_Iio]

theorem schurFiniteRank_filter_card_ge {α : Type*} [LinearOrder α]
    (s : Finset α) (b : ℕ) :
    (s.filter (fun j => b≤schurFiniteRank s j)).card=s.card-b := by
  classical
  let e := s.orderEmbOfFin rfl
  let u := (Finset.univ : Finset (Fin s.card)).filter (fun j => b≤j.val)
  have E : s.filter (fun j => b≤schurFiniteRank s j) = u.map e.toEmbedding := by
    ext x
    constructor
    · intro hx
      obtain ⟨hxS,hxR⟩ := Finset.mem_filter.mp hx
      obtain ⟨j,hj⟩ := (s.orderIsoOfFin rfl).surjective ⟨x,hxS⟩
      have hje : e j=x := congrArg Subtype.val hj
      have hR : schurFiniteRank s (e j)=j.val := schurFiniteRank_orderEmbOfFin s j
      refine Finset.mem_map.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,hje⟩
      rw [hje] at hR
      exact hR ▸ hxR
    · intro hx
      obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hx
      have hR : schurFiniteRank s (e j)=j.val := schurFiniteRank_orderEmbOfFin s j
      refine Finset.mem_filter.mpr ⟨s.orderEmbOfFin_mem rfl j,?_⟩
      change b≤schurFiniteRank s (e j)
      rw [hR]
      exact (Finset.mem_filter.mp hj).2
  have I : u.map Fin.valEmbedding = Finset.Ico b s.card := by
    ext j
    simp only [u,Finset.mem_map,Finset.mem_filter,Finset.mem_univ,true_and,
      Fin.valEmbedding_apply,Finset.mem_Ico]
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact ⟨hi,i.isLt⟩
    · rintro ⟨hj,hj'⟩
      exact ⟨⟨j,hj'⟩,hj,rfl⟩
  rw [E,Finset.card_map,← Finset.card_map (s:=u) Fin.valEmbedding,I,Nat.card_Ico]

#print axioms schurFiniteRank_filter_card_ge

end Nuttall
