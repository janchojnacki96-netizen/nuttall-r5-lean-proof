import Nuttall.DeficitICauchyActualStoppedH
import Mathlib.Analysis.Matrix.Normed

namespace Nuttall.DeficitI
open Complex Filter Set Metric MeasureTheory TruncatedDeformation HomogeneousRow
open LowerEndpointGraph CurvedRoot OuterReflection LensCommonCollar Airy Airy.Saddle PhysicalPhaseAdapter
open scoped Topology Matrix Matrix.Norms.Operator BigOperators
noncomputable section

/-- The checked all-fixed-label inside/outside row caps for one
physical circle bound the literal stopped H, including crossing of
the circle. The selectors on the two sides need not be the same. -/
theorem actual_stopped_H_ambient_circle_of_fixed_bank_caps
    (E : Bool→CauchyLensEndpointAssemblyData) (Q : Scales) (F : Bool→ℂ→ℂ)
    (q p : ℕ) (a b u h R lam d ε ρ : ℝ) (χ : ℝ→ℝ) (c : Fin p→ℂ) (ell : ℂ)
    (tip : Bool) (z₀ : ℂ)
    (hOther : (E (!tip)).ρ < ‖z₀-(E (!tip)).chart.tip‖) :
    let φ := fun z => phaseWithRoot a u h R lam ε z (curvedRoot a b χ z)
    let PU := actualD7UpperCircleValue (q:ℝ) ρ a b d χ (deriv χ) (F true) φ
    let P := fun z => if tip then PU z else lowerParametrixReflection PU z
    let S := fun tag z => physicalMellinLensRow tag q p a b u h R lam d ε χ c ell z
    let N := physicalMellinOuterModelInv a b d χ
    (∀ tag : Option Bool, ∃ C : ℝ, ∀ᶠ z in 𝓝 z₀,
      z∉range (physicalMomentPoint a b χ) →
      ‖Matrix.replicateRow (Fin 1) (S tag z ᵥ* (P z)⁻¹)‖≤C ∧
      ‖Matrix.replicateRow (Fin 1) (S tag z ᵥ* N z)‖≤C) →
    ∃ C≥0, ∀ᶠ z in 𝓝 z₀, z∉range (physicalMomentPoint a b χ) →
      ∀ j : Fin 2, ‖(d8ActualStoppedH E Q F q p a b u h R lam d ε ρ χ c ell z).ofLp j‖≤C := by
  intro φ PU P S N hB
  obtain ⟨C₀,h₀⟩ := hB none
  obtain ⟨C₁,h₁⟩ := hB (some true)
  obtain ⟨C₂,h₂⟩ := hB (some false)
  let C := max 0 (max C₀ (max C₁ C₂))
  refine ⟨C,le_max_left _ _,?_⟩
  have hc : Continuous (fun z : ℂ => ‖z-(E (!tip)).chart.tip‖) :=
    (continuous_id.sub continuous_const).norm
  have hEx : ∀ᶠ z in 𝓝 z₀, (E (!tip)).ρ ≤ ‖z-(E (!tip)).chart.tip‖ :=
    ((hc.continuousAt.tendsto.eventually (Ioi_mem_nhds hOther))).mono (fun _ hz => hz.le)
  have hEntry (v : Fin 2→ℂ) (j : Fin 2) : ‖v j‖≤‖Matrix.replicateRow (Fin 1) v‖ := by
    have he : ‖Matrix.replicateRow (Fin 1) v‖=∑ i, ‖v i‖ :=
      Matrix.linfty_opNorm_replicateRow (ι:=Fin 1) v
    rw [he]
    exact Finset.single_le_sum (fun i _ => norm_nonneg (v i)) (Finset.mem_univ j)
  filter_upwards [hEx,h₀,h₁,h₂] with z hzOther h₀' h₁' h₂'
  intro hzOff j
  have hAll (tag : Option Bool) :
      ‖Matrix.replicateRow (Fin 1) (S tag z ᵥ* (P z)⁻¹)‖≤C ∧
      ‖Matrix.replicateRow (Fin 1) (S tag z ᵥ* N z)‖≤C := by
    cases tag with
    | none =>
      have hh : C₀≤C := (le_max_left _ _).trans (le_max_right _ _)
      exact ⟨(h₀' hzOff).1.trans hh,(h₀' hzOff).2.trans hh⟩
    | some b =>
      cases b
      · have hh : C₂≤C :=
          (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
        exact ⟨(h₂' hzOff).1.trans hh,(h₂' hzOff).2.trans hh⟩
      · have hh : C₁≤C :=
          (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
        exact ⟨(h₁' hzOff).1.trans hh,(h₁' hzOff).2.trans hh⟩
  by_cases hIn : ‖z-(E tip).chart.tip‖ < (E tip).ρ
  · rw [d8ActualStoppedH_inside E Q F q p a b u h R lam d ε ρ χ c ell tip hIn hzOther]
    let v := S (endpointCircleLensRegion tip (F tip z)) z ᵥ* (P z)⁻¹
    change ‖v j‖≤C
    exact (hEntry v j).trans (hAll _).1
  · have hz : ∀ t : Bool, (E t).ρ ≤ ‖z-(E t).chart.tip‖ := by
      intro t
      cases tip <;> cases t
      · exact not_lt.mp hIn
      · exact hzOther
      · exact hzOther
      · exact not_lt.mp hIn
    rw [d8ActualStoppedH_outer E Q F q p a b u h R lam d ε ρ χ c ell hz]
    let v := S (d8ActualStoppedOuterLensLabel E Q ρ F χ z) z ᵥ* N z
    change ‖v j‖≤C
    exact (hEntry v j).trans (hAll _).2

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_stopped_H_ambient_circle_of_fixed_bank_caps
