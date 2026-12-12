import Nuttall.DeficitICauchyPhysicalMonotoneHeightGraph
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Inv

namespace Nuttall.DeficitI
open Complex Set Filter
open scoped Interval Topology
noncomputable section

/-- Exact strict-interior jets of a physical height graph, on the
same inverse chosen from its genuine monotone parameter piece.
At the removed turning heights the derivative is not asserted. -/
theorem physical_monotone_height_graph_strict_interior_jet
    {a b : ℝ} {γ γ₁ γ₂ : ℝ→ℂ} {inv : ℝ→ℝ}
    (hC : ContinuousOn inv (uIcc (γ a).im (γ b).im))
    (hR : ∀ y∈uIcc (γ a).im (γ b).im, inv y∈Icc a b ∧ (γ (inv y)).im=y)
    (hγ : ∀ t∈Ioo a b, HasDerivAt γ (γ₁ t) t)
    (hγ₁ : ∀ t∈Ioo a b, HasDerivAt γ₁ (γ₂ t) t)
    (hNonzero : ∀ t∈Ioo a b, (γ₁ t).im≠0)
    {y : ℝ} (hy : y∈Ioo (min (γ a).im (γ b).im) (max (γ a).im (γ b).im)) :
    let x := fun s => (γ (inv s)).re
    let x₁ := fun s => (γ₁ (inv s)).re/(γ₁ (inv s)).im
    let v := γ₁ (inv y)
    let acc := γ₂ (inv y)
    HasDerivAt inv v.im⁻¹ y ∧ HasDerivAt x (x₁ y) y ∧
      HasDerivAt x₁ ((acc.re*v.im-v.re*acc.im)/v.im^3) y := by
  intro x x₁ v acc
  let T := uIcc (γ a).im (γ b).im
  have hyN : T∈𝓝 y := Icc_mem_nhds hy.1 hy.2
  have hyT : y∈T := mem_of_mem_nhds hyN
  obtain ⟨hI,hEq⟩ := hR y hyT
  have ha : inv y≠a := by
    intro hh
    rw [hh] at hEq
    rcases le_total (γ a).im (γ b).im with h|h
    · have H := hy.1
      rw [min_eq_left h, hEq] at H
      exact (lt_irrefl _ H)
    · have H := hy.2
      rw [max_eq_left h, hEq] at H
      exact (lt_irrefl _ H)
  have hb : inv y≠b := by
    intro hh
    rw [hh] at hEq
    rcases le_total (γ a).im (γ b).im with h|h
    · have H := hy.2
      rw [max_eq_right h,hEq] at H
      exact (lt_irrefl _ H)
    · have H := hy.1
      rw [min_eq_right h,hEq] at H
      exact (lt_irrefl _ H)
  have ht : inv y∈Ioo a b :=
    ⟨lt_of_le_of_ne hI.1 ha.symm,lt_of_le_of_ne hI.2 hb⟩
  have hNon : v.im≠0 := hNonzero (inv y) ht
  have hHeight : HasDerivAt (fun t => (γ t).im) v.im (inv y) := by
    simpa only [v,Function.comp_def,Complex.imCLM_apply] using
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt (inv y) (hγ (inv y) ht)
  have hInv : HasDerivAt inv v.im⁻¹ y :=
    hHeight.of_local_left_inverse (hC.continuousAt hyN) hNon
      (by filter_upwards [hyN] with s hs using (hR s hs).2)
  have hRe : HasDerivAt (fun t => (γ t).re) v.re (inv y) := by
    simpa only [v,Function.comp_def,Complex.reCLM_apply] using
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt (inv y) (hγ (inv y) ht)
  have hx : HasDerivAt x (x₁ y) y :=
    (hRe.comp y hInv).congr_deriv (by simp only [x₁,v,div_eq_mul_inv])
  have hA : HasDerivAt (fun s => (γ₁ (inv s)).re) (acc.re*v.im⁻¹) y := by
    have hA₀ : HasDerivAt (fun t => (γ₁ t).re) acc.re (inv y) := by
      simpa only [acc,Function.comp_def,Complex.reCLM_apply] using
        Complex.reCLM.hasFDerivAt.comp_hasDerivAt (inv y) (hγ₁ (inv y) ht)
    exact hA₀.comp y hInv
  have hB : HasDerivAt (fun s => (γ₁ (inv s)).im) (acc.im*v.im⁻¹) y := by
    have hB₀ : HasDerivAt (fun t => (γ₁ t).im) acc.im (inv y) := by
      simpa only [acc,Function.comp_def,Complex.imCLM_apply] using
        Complex.imCLM.hasFDerivAt.comp_hasDerivAt (inv y) (hγ₁ (inv y) ht)
    exact hB₀.comp y hInv
  refine ⟨hInv,hx,(hA.div hB hNon).congr_deriv ?_⟩
  change ((acc.re*v.im⁻¹)*v.im-v.re*(acc.im*v.im⁻¹))/v.im^2 =
    (acc.re*v.im-v.re*acc.im)/v.im^3
  field_simp [hNon] <;> ring

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.physical_monotone_height_graph_strict_interior_jet
