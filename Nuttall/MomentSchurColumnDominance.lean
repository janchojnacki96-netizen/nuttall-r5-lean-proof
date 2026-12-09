import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Sets
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

namespace Nuttall

open scoped BigOperators

/-- Count a column's letters at or below an alphabet threshold. -/
def schurColumnPrefixCount {α : Type*} [LinearOrder α] (s : Finset α) (x : α) : ℕ :=
  (s.filter (fun y => y≤x)).card

/-- The order on adjacent columns: the left column contains at least
as many early letters as the right at every alphabet threshold. -/
def SchurColumnNoLater {α : Type*} [LinearOrder α] (s t : Finset α) : Prop :=
  ∀ x, schurColumnPrefixCount t x≤schurColumnPrefixCount s x

theorem schurColumnPrefixCount_add_complement {α : Type*}
    [Fintype α] [LinearOrder α] (s : Finset α) (x : α) :
    schurColumnPrefixCount s x + schurColumnPrefixCount sᶜ x =
      schurColumnPrefixCount Finset.univ x := by
  classical
  unfold schurColumnPrefixCount
  have H : Disjoint (s.filter (fun y => y≤x)) (sᶜ.filter (fun y => y≤x)) := by
    refine Finset.disjoint_left.mpr ?_
    intro z h₁ h₂
    exact (Finset.mem_compl.mp (Finset.mem_filter.mp h₂).1) (Finset.mem_filter.mp h₁).1
  rw [← Finset.card_union_of_disjoint H, ← Finset.filter_union,Finset.union_compl]

/-- Reversing the column order and complementing every set preserves
the adjacent-column order. This is the row comparison in the
complement Schur identity. -/
theorem schurColumnNoLater_complement {α : Type*} [Fintype α] [LinearOrder α]
    {s t : Finset α} (h : SchurColumnNoLater s t) :
    SchurColumnNoLater tᶜ sᶜ := by
  intro x
  have h₁ := schurColumnPrefixCount_add_complement s x
  have h₂ := schurColumnPrefixCount_add_complement t x
  have hh := h x
  omega

/-- The order embedding of a column sends the initial segment of the
indices to the initial segment of the sorted alphabet entries. -/
theorem schurColumnPrefixCount_orderEmbOfFin {α : Type*}
    [LinearOrder α] (s : Finset α) (i : Fin s.card) (x : α) :
    i.val < schurColumnPrefixCount s x ↔ s.orderEmbOfFin rfl i≤x := by
  classical
  let e := s.orderEmbOfFin rfl
  change _ ↔ e i≤x
  constructor
  · intro h
    by_contra hn
    have H : s.filter (fun y => y≤x) ⊆ (Finset.Iio i).map e.toEmbedding := by
      intro y hy
      obtain ⟨hyS,hyx⟩ := Finset.mem_filter.mp hy
      obtain ⟨j,hj⟩ := (s.orderIsoOfFin rfl).surjective ⟨y,hyS⟩
      have hj' : e j=y := congrArg Subtype.val hj
      have hji : e j<e i := by
        rw [hj']
        exact hyx.trans_lt (lt_of_not_ge hn)
      exact Finset.mem_map.mpr ⟨j,Finset.mem_Iio.mpr (e.lt_iff_lt.mp hji),hj'⟩
    have H' := Finset.card_le_card H
    rw [Finset.card_map, Fin.card_Iio] at H'
    exact (not_lt_of_ge H') h
  · intro h
    have H : (Finset.Iic i).map e.toEmbedding ⊆ s.filter (fun y => y≤x) := by
      intro y hy
      obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hy
      exact Finset.mem_filter.mpr ⟨s.orderEmbOfFin_mem rfl j,
        (e.monotone (Finset.mem_Iic.mp hj)).trans h⟩
    have H' := Finset.card_le_card H
    rw [Finset.card_map, Fin.card_Iic] at H'
    exact H'

/-- Prefix dominance implies the corresponding row comparison between
sorted entries whenever both columns have that row. -/
theorem schurColumnNoLater_orderEmbOfFin {α : Type*} [LinearOrder α] {s t : Finset α}
    (h : SchurColumnNoLater s t) {i : Fin s.card} {j : Fin t.card}
    (hij : i.val=j.val) : s.orderEmbOfFin rfl i≤t.orderEmbOfFin rfl j := by
  have H := (schurColumnPrefixCount_orderEmbOfFin t j (t.orderEmbOfFin rfl j)).mpr le_rfl
  apply (schurColumnPrefixCount_orderEmbOfFin s i _).mp
  rw [hij]
  exact H.trans_le (h _)

/-- The converse comparison: enough slots in the left column and
row-wise sorted inequalities imply prefix dominance. -/
theorem schurColumnNoLater_of_orderEmbOfFin {α : Type*} [LinearOrder α]
    {s t : Finset α} (hsize : t.card≤s.card)
    (hrow : ∀ j : Fin t.card, s.orderEmbOfFin rfl (j.castLE hsize)≤t.orderEmbOfFin rfl j) :
    SchurColumnNoLater s t := by
  intro x
  let p := schurColumnPrefixCount t x
  have hp : p≤t.card := Finset.card_le_card (Finset.filter_subset _ _)
  by_cases h0 : p=0
  · change p≤schurColumnPrefixCount s x
    rw [h0]
    exact Nat.zero_le _
  · let j : Fin t.card := ⟨p-1,by omega⟩
    have H := (schurColumnPrefixCount_orderEmbOfFin t j x).mp (by change p-1<p; omega)
    have J := (schurColumnPrefixCount_orderEmbOfFin s (j.castLE hsize) x).mpr
      ((hrow j).trans H)
    change p-1<schurColumnPrefixCount s x at J
    change p≤schurColumnPrefixCount s x
    omega

/-- Exact monomial identity in one column; the complementary
column uses inverse variables. -/
theorem schurColumnProduct_eq_complement {α R : Type*}
    [Fintype α] [DecidableEq α] [CommGroupWithZero R]
    (s : Finset α) (x : α → R) (hx : ∀ i, x i≠0) :
    (∏ i ∈ s, x i) = (∏ i, x i)*(∏ i ∈ sᶜ, (x i)⁻¹) := by
  classical
  have HD : Disjoint s sᶜ := Finset.disjoint_left.mpr
    (fun i hi hc => (Finset.mem_compl.mp hc) hi)
  have H := Finset.prod_union HD (f:=x)
  rw [Finset.union_compl] at H
  have Hn : (∏ i ∈ sᶜ, x i)≠0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => hx i)
  rw [H,Finset.prod_inv_distrib,mul_assoc,mul_inv_cancel₀ Hn,mul_one]

#print axioms schurColumnProduct_eq_complement

#print axioms schurColumnNoLater_complement
#print axioms schurColumnNoLater_orderEmbOfFin

end Nuttall
