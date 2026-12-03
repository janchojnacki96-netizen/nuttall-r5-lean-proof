import Nuttall.DoubleAndreief
import Nuttall.TripleDeterminantSymmetry
import Nuttall.SraOrderedSimplex
import Nuttall.SraOrderedIntegrand
import Mathlib.MeasureTheory.Integral.Prod

namespace Nuttall

open MeasureTheory Set

private def nodeOrthant (n : ℕ) : Set (Fin n → ℝ) :=
  Set.univ.pi (fun _ => Ioi (0:ℝ))

private theorem nodeOrthant_measurable (n : ℕ) : MeasurableSet (nodeOrthant n) :=
  MeasurableSet.univ_pi (fun _ => measurableSet_Ioi)

private theorem ordered_subset_nodeOrthant (n : ℕ) :
    positiveOrderedNodes n ⊆ nodeOrthant n := by
  intro x hx
  exact Set.mem_pi.mpr (fun i _ => hx.2 i)

/-- The determinant of the iterated moments is positive when the
triple determinant is integrable and positive for ordered nodes.
Only the existing Andréief statement is used for determinant integration. -/
theorem doubleMoment_det_pos_of_ordered {n : ℕ}
    (p q : Fin n → ℝ → ℝ) (F : ℝ → ℝ → ℝ)
    (hy : ∀ x j, IntegrableOn (fun y => F x y*q j y) (Ioi (0:ℝ)) volume)
    (hx : ∀ i j, IntegrableOn
      (fun x => p i x*(∫ y in Ioi (0:ℝ),F x y*q j y))
      (Ioi (0:ℝ)) volume)
    (hi : IntegrableOn (fun z : (Fin n → ℝ) × (Fin n → ℝ) =>
      tripleDeterminant p q F z.1 z.2)
      (nodeOrthant n ×ˢ nodeOrthant n) volume)
    (hp : ∀ x y : Fin n → ℝ, StrictMono x → StrictMono y →
      (∀ i, 0 < x i) → (∀ j, 0 < y j) → 0 < tripleDeterminant p q F x y) :
    0 < (Matrix.of (fun i j : Fin n =>
      ∫ x in Ioi (0:ℝ),p i x*(∫ y in Ioi (0:ℝ),F x y*q j y))).det := by
  let μ : Measure ℝ := volume.restrict (Ioi (0:ℝ))
  let μn : Measure (Fin n → ℝ) := Measure.pi (fun _ => μ)
  let O := nodeOrthant n
  let f (z : (Fin n → ℝ) × (Fin n → ℝ)) := tripleDeterminant p q F z.1 z.2
  have he : μn = volume.restrict O := by
    simp only [μn,μ,O,nodeOrthant,MeasureTheory.volume_pi,Measure.restrict_pi_pi]
  have hProd : μn.prod μn = volume.restrict (O ×ˢ O) := by
    rw [he,Measure.prod_restrict] <;> rfl
  have hOn : MeasurableSet (O ×ˢ O) := (nodeOrthant_measurable n).prod (nodeOrthant_measurable n)
  have hn : 0 ≤ᵐ[volume.restrict (O ×ˢ O)] f := by
    apply (ae_restrict_iff' hOn).mpr
    apply Filter.Eventually.of_forall
    intro z hz
    exact tripleDeterminant_nonneg_of_ordered p q F hp z.1 z.2
      (fun i => (Set.mem_pi.mp hz.1) i (Set.mem_univ _))
      (fun i => (Set.mem_pi.mp hz.2) i (Set.mem_univ _))
  have hs : positiveOrderedNodes n ×ˢ positiveOrderedNodes n ⊆ Function.support f := by
    intro z hz
    exact (hp z.1 z.2 hz.1.1 hz.2.1 hz.1.2 hz.2.2).ne'
  let S := positiveOrderedNodes n ×ˢ positiveOrderedNodes n
  have hS : S ⊆ O ×ˢ O :=
    Set.prod_mono (ordered_subset_nodeOrthant n) (ordered_subset_nodeOrthant n)
  have hOpen : IsOpen S := (positiveOrderedNodes_isOpen n).prod (positiveOrderedNodes_isOpen n)
  have hS₀ : S.Nonempty := (positiveOrderedNodes_nonempty n).prod (positiveOrderedNodes_nonempty n)
  have hSupport : 0 < (volume.restrict (O ×ˢ O)) (Function.support f) := by
    refine (lt_of_lt_of_le (IsOpen.measure_pos volume hOpen hS₀) ?_).trans_le (measure_mono hs)
    rw [Measure.restrict_apply hOpen.measurableSet,Set.inter_eq_left.mpr hS]
  have hInt : 0 < ∫ z, f z ∂μn.prod μn := by
    rw [hProd]
    exact (integral_pos_iff_support_of_nonneg_ae hn hi).2 hSupport
  have hFubini : (∫ z, f z ∂μn.prod μn) = ∫ x, ∫ y,f (x,y) ∂μn ∂μn := by
    apply integral_prod
    rwa [hProd]
  have hD := double_andreief μ μ p q F hy hx
  change (n.factorial:ℝ)^2*(Matrix.of (fun i j : Fin n =>
        ∫ x,p i x*(∫ y,F x y*q j y ∂μ) ∂μ)).det =
      ∫ x, ∫ y,f (x,y) ∂μn ∂μn at hD
  rw [hFubini, ← hD] at hInt
  exact (mul_pos_iff_of_pos_left (pow_pos (by positivity) _)).mp hInt

#print axioms doubleMoment_det_pos_of_ordered

end Nuttall
