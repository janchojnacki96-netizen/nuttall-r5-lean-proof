import Nuttall.DeficitICauchyNativeExteriorRaySequence

/-! Change only the ambient representative along the two native ray
approaches. The boundary rows, jump, measures, orientation and
common sequence are unchanged. -/

noncomputable section
open Complex Set Filter MeasureTheory
open scoped Topology

namespace Nuttall.DeficitI

private abbrev d8ExteriorNormalSample (A : Bool → CauchyAnalyticSource)
    (e : Bool → ℝ) (i j : Bool) (s h : ℝ) : ℂ :=
  (A i).point s+((((e i*physicalMellinBankSign j)*h:ℝ):ℂ)*I)*(A i).tangent s

theorem D8ExteriorNativeSequence.congr_eventually_sequence
    {A : Bool → CauchyAnalyticSource} {e : Bool → ℝ}
    {H H' : ℂ → D8Row} {k : ℕ → ℝ}
    {r : Bool → Bool → ℝ → D8Row} {Δ : Bool → ℝ → D8JumpMatrix}
    (h : D8ExteriorNativeSequence A e H k r Δ)
    (hEq : ∀ i j, ∀ᵐ s ∂volume.restrict (A i).support,
      ∀ᶠ n in atTop,
        H (d8ExteriorNormalSample A e i j s (k n)) =
        H' (d8ExteriorNormalSample A e i j s (k n))) :
    D8ExteriorNativeSequence A e H' k r Δ := by
  refine ⟨?_,h.memLp,h.jump⟩
  intro i j m
  filter_upwards [h.normal i j m,hEq i j] with s hs he
  exact Tendsto.congr' (he.mono fun n hn =>
    congrArg (fun v : D8Row => v.ofLp m) hn) hs

/-- Full positive-normal eventual equality is more than enough; only
its restriction to the already selected common sequence is used. -/
theorem D8ExteriorNativeSequence.congr_eventually_normal
    {A : Bool → CauchyAnalyticSource} {e : Bool → ℝ}
    {H H' : ℂ → D8Row} {k : ℕ → ℝ}
    {r : Bool → Bool → ℝ → D8Row} {Δ : Bool → ℝ → D8JumpMatrix}
    (h : D8ExteriorNativeSequence A e H k r Δ)
    (hk : Tendsto k atTop (𝓝[>] (0:ℝ)))
    (hEq : ∀ i j, ∀ᵐ s ∂volume.restrict (A i).support,
      ∀ᶠ u in 𝓝[>] (0:ℝ),
        H (d8ExteriorNormalSample A e i j s u) =
        H' (d8ExteriorNormalSample A e i j s u)) :
    D8ExteriorNativeSequence A e H' k r Δ :=
  h.congr_eventually_sequence fun i j =>
    (hEq i j).mono fun _ hs => hk.eventually hs

end Nuttall.DeficitI
