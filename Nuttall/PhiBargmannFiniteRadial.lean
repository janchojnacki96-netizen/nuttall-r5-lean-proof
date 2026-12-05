import Nuttall.PhiBargmannRadialTonelli
import Mathlib.Data.ENNReal.BigOperators

namespace Nuttall

open MeasureTheory Set
open scoped ENNReal BigOperators

noncomputable section

/-- Integrating a finite array of radial monomials multiplies each
coefficient by its two factorials, without an infinite exchange. -/
theorem bargmann_finiteRadial_integral (S : Finset (ℕ × ℕ))
    (a : ℕ × ℕ → ℝ≥0∞) :
    (∫⁻ r : ℝ in Ioi 0, ∫⁻ s : ℝ in Ioi 0, ∑ i ∈ S,
      (a i * ENNReal.ofReal (bargmannRadialWeight i.1 r)) *
        ENNReal.ofReal (bargmannRadialWeight i.2 s)) =
      ∑ i ∈ S, (a i * (i.1.factorial:ℝ≥0∞)) * (i.2.factorial:ℝ≥0∞) := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let F (i : ℕ × ℕ) (r s : ℝ) :=
    (a i * ENNReal.ofReal (bargmannRadialWeight i.1 r)) *
      ENNReal.ofReal (bargmannRadialWeight i.2 s)
  have hm (n : ℕ) : Measurable (fun r => ENNReal.ofReal (bargmannRadialWeight n r)) :=
    ENNReal.measurable_ofReal.comp (bargmannRadialWeight_measurable n)
  have hF (i : ℕ × ℕ) : Measurable (fun p : ℝ × ℝ => F i p.1 p.2) :=
    (measurable_const.mul ((hm i.1).comp measurable_fst)).mul ((hm i.2).comp measurable_snd)
  have h (r : ℝ) :
      (∫⁻ s, ∑ i ∈ S, F i r s ∂μ) = ∑ i ∈ S, ∫⁻ s, F i r s ∂μ :=
    lintegral_finsetSum S (fun i _ =>
      (hF i).comp (measurable_const.prodMk measurable_id))
  change (∫⁻ r, ∫⁻ s, ∑ i ∈ S, F i r s ∂μ ∂μ) = _
  simp_rw [h]
  rw [lintegral_finsetSum S (fun i _ => (hF i).lintegral_prod_right' (ν:=μ))]
  apply Finset.sum_congr rfl
  intro i _
  exact bargmann_radial_two_factorials_lintegral i.1 i.2 (a i)

#print axioms bargmann_finiteRadial_integral

end
end Nuttall
