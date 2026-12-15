import Nuttall.DeficitIIFirstModeStoppedRow

namespace Nuttall.DeficitII
open Nuttall.DeficitI Complex Filter Set MeasureTheory TruncatedDeformation HomogeneousRow
open LowerEndpointGraph CurvedRoot OuterReflection LensCommonCollar Airy Airy.Saddle
open scoped Topology Matrix BigOperators
noncomputable section

/-- At or near a physical circle the actual first-mode evaluator is
bounded by the six fixed-bank component bounds. No continuity of the
selector, nor equality of the inner and outer labels, is assumed. -/
theorem firstMode_stopped_H_ambient_circle_of_fixed_bank_caps
    (stop : D10ActualStoppedContour)
    (q p : ℕ) (a b u h R lam d ε ρ : ℝ) (χ : ℝ → ℝ) (c : Fin p → ℂ) (ell : ℂ)
    (tip : Bool) (z₀ : ℂ) (j : Fin 2)
    (hOther : (stop.E (!tip)).ρ < ‖z₀-(stop.E (!tip)).chart.tip‖) :
    let φ := fun z => phaseWithRoot a u h R lam ε z (curvedRoot a b χ z)
    let PU := firstModeUpperCircleValue (q:ℝ) ρ a b d χ (stop.F true) φ
    let P := fun z => if tip then PU z else lowerParametrixReflection PU z
    let S := fun tag z => firstModeLensRow tag q p a b u h R lam d ε χ c ell z
    let N := firstModeOuterModelInv a b d χ
    (∀ tag : Option Bool, ∃ B : ℝ, ∀ᶠ z in 𝓝 z₀,
      z ∉ range (physicalMomentPoint a b χ) →
      ‖(S tag z ᵥ* (P z)⁻¹) j‖ ≤ B ∧ ‖(S tag z ᵥ* N z) j‖ ≤ B) →
    ∃ B ≥ 0, ∀ᶠ z in 𝓝 z₀, z ∉ range (physicalMomentPoint a b χ) →
      ‖(firstModeStoppedH stop q p a b u h R lam d ε ρ χ c ell z).ofLp j‖ ≤ B := by
  intro φ PU P S N hB
  obtain ⟨B₀,h₀⟩ := hB none
  obtain ⟨B₁,h₁⟩ := hB (some true)
  obtain ⟨B₂,h₂⟩ := hB (some false)
  let B := max 0 (max B₀ (max B₁ B₂))
  refine ⟨B,le_max_left _ _,?_⟩
  have hc : Continuous (fun z : ℂ => ‖z-(stop.E (!tip)).chart.tip‖) :=
    (continuous_id.sub continuous_const).norm
  have hEx : ∀ᶠ z in 𝓝 z₀, (stop.E (!tip)).ρ ≤ ‖z-(stop.E (!tip)).chart.tip‖ :=
    (hc.continuousAt.tendsto.eventually (Ioi_mem_nhds hOther)).mono (fun _ hz => hz.le)
  filter_upwards [hEx,h₀,h₁,h₂] with z hzOther h₀' h₁' h₂'
  intro hzOff
  have hAll (tag : Option Bool) :
      ‖(S tag z ᵥ* (P z)⁻¹) j‖ ≤ B ∧ ‖(S tag z ᵥ* N z) j‖ ≤ B := by
    cases tag with
    | none =>
      have hh : B₀ ≤ B := (le_max_left _ _).trans (le_max_right _ _)
      exact ⟨(h₀' hzOff).1.trans hh,(h₀' hzOff).2.trans hh⟩
    | some bank =>
      cases bank
      · have hh : B₂ ≤ B :=
          (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
        exact ⟨(h₂' hzOff).1.trans hh,(h₂' hzOff).2.trans hh⟩
      · have hh : B₁ ≤ B :=
          (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
        exact ⟨(h₁' hzOff).1.trans hh,(h₁' hzOff).2.trans hh⟩
  by_cases hIn : ‖z-(stop.E tip).chart.tip‖ < (stop.E tip).ρ
  · have hh := (hAll (endpointCircleLensRegion tip (stop.F tip z))).1
    cases tip
    · simpa only [firstModeStoppedH,hIn,if_pos,WithLp.ofLp_toLp,P,PU,φ,S,if_false,Bool.false_eq_true] using hh
    · have hNon : ¬ ‖z-(stop.E false).chart.tip‖ < (stop.E false).ρ := not_lt_of_ge hzOther
      simpa only [firstModeStoppedH,hNon,if_neg,hIn,if_pos,WithLp.ofLp_toLp,P,PU,φ,S,if_false,if_true] using hh
  · have hh (t : Bool) : (stop.E t).ρ ≤ ‖z-(stop.E t).chart.tip‖ := by
      cases tip <;> cases t
      · exact not_lt.mp hIn
      · exact hzOther
      · exact hzOther
      · exact not_lt.mp hIn
    rw [firstModeStoppedH_outer stop q p a b u h R lam d ε ρ χ c ell hh]
    exact (hAll _).2

end
end Nuttall.DeficitII
