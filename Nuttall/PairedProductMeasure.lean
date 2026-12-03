import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Prod

namespace Nuttall

open MeasureTheory MeasurableSpace Set

variable {ι α β : Type*} [Fintype ι] [MeasurableSpace α] [MeasurableSpace β]

/-- Pair the x and y coordinates, allowing a permutation in the y
coordinates. Its distribution is the product of the pair distributions. -/
theorem measurePreserving_pairCoordinates (μ : Measure α) (ν : Measure β)
    [SigmaFinite μ] [SigmaFinite ν] (τ : Equiv.Perm ι) :
    MeasurePreserving
      (fun z : (ι → α) × (ι → β) => fun i => (z.1 i, z.2 (τ i)))
      ((Measure.pi (fun _ : ι => μ)).prod (Measure.pi (fun _ : ι => ν)))
      (Measure.pi (fun _ : ι => μ.prod ν)) := by
  let f (z : (ι → α) × (ι → β)) (i : ι) := (z.1 i,z.2 (τ i))
  have hf : Measurable f := measurable_pi_iff.mpr fun i =>
    ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply (τ i)).comp measurable_snd)
  refine ⟨hf, ?_⟩
  symm
  apply Measure.pi_eq_generateFrom
      (fun _ => generateFrom_prod) (fun _ => isPiSystem_prod)
      (fun _ => μ.toFiniteSpanningSetsIn.prod ν.toFiniteSpanningSetsIn)
  intro w hw
  choose s hs t ht he using hw
  have hwM : MeasurableSet (Set.univ.pi w) :=
    MeasurableSet.univ_pi fun i => by rw [← he i]; exact (hs i).prod (ht i)
  have heq : f ⁻¹' (Set.univ.pi w) =
      (Set.univ.pi s) ×ˢ (Set.univ.pi fun i => t (τ.symm i)) := by
    ext z
    constructor
    · intro hz
      have H (i : ι) := Set.mem_univ_pi.mp hz i
      simp only [← he,Set.mem_prod,f] at H
      exact ⟨Set.mem_univ_pi.mpr fun i => (H i).1,
        Set.mem_univ_pi.mpr fun i => by simpa only [Equiv.apply_symm_apply] using (H (τ.symm i)).2⟩
    · intro hz
      apply Set.mem_univ_pi.mpr
      intro i
      rw [← he i]
      exact ⟨Set.mem_univ_pi.mp hz.1 i, by
        simpa only [Equiv.symm_apply_apply] using Set.mem_univ_pi.mp hz.2 (τ i)⟩
  change Measure.map f _ (Set.univ.pi w) = _
  rw [Measure.map_apply hf hwM,heq,Measure.prod_prod,Measure.pi_pi,Measure.pi_pi]
  simp_rw [← he,Measure.prod_prod,Finset.prod_mul_distrib]
  rw [Equiv.prod_comp τ.symm fun i => ν (t i)]

#print axioms measurePreserving_pairCoordinates

end Nuttall
