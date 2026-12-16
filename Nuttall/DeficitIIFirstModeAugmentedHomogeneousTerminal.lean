import Nuttall.DeficitIIFirstModeAugmentedRealExterior
import Nuttall.DeficitIIFirstModeHomogeneousTerminal

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Metric Nuttall.DeficitI TruncatedDeformation CurvedRoot
open scoped Topology Matrix
noncomputable section

namespace FirstModeRankInput

/-- Terminal implication with the square-band carrier, not just the
native jump carrier. The callback has to prove vanishing of the literal
homogeneous row (e.g. by D9) off the very same augmented set. -/
theorem det_ne_zero_of_augmented_vanish
    {q p : ℕ} {d ε x₀ : ℝ} (P : FirstModeRankInput q p d ε x₀)
    {L : Bool → ℂ → ℂ} {r S dlo dhi K : Bool → ℝ}
    (D : ∀ tip, PhysicalEndpointInverseCertificate (P.G.E tip).chart.tip (L tip)
      (r tip) (S tip) (dlo tip) (dhi tip) (K tip))
    (hAxis : ∀ tip : Bool, curvedCut P.b P.χ ∩ ball (P.G.E tip).chart.tip (P.G.E tip).ρ =
      d8InternalAiryUnitAxis (D tip) (-1) P.G.Q.C₁ (P.G.E tip).ρ ∩
        ball (P.G.E tip).chart.tip (P.G.E tip).ρ)
    (hCut : ∀ tip, P.G.Q.C₁*(P.G.E tip).ρ ≤ S tip)
    (hq : 0 < q) (hp : 0 < p) (hd : 144 ≤ d) (he : 0 < ε) :
    let aug := ⋃ i, d8AugmentedHeightParentCarrier P.G.E P.G.N P.G.R D P.G.Q.C₁ P.b P.χ i
    (∀ c : Fin p → ℂ, c ≠ 0 →
      FirstModeLiteralMomentZero q p P.a P.b d ε P.χ c →
      Integrable (firstModeSourceDensity q p P.a P.b d ε P.χ c) →
      P.FarField c → P.NormalizedDecay c →
      ∀ w ∉ aug, P.stoppedH c w = 0) →
    (firstModeMomentMatrix q p d ε x₀).det ≠ 0 := by
  intro aug hVanish hdet
  obtain ⟨c,hc,hMom⟩ :=
    firstMode_literalMoments_of_det_zero P.monomial_integrable P.monomial_transport hdet
  have hEnds := And.intro P.graph.left_end P.graph.right_end
  have hD7 := firstMode_source_D7_farField hq hd he P.graph.height_pos P.heM
    P.hL P.graph.graph_cont hEnds P.graph.graph_deriv_bound P.cutSlit P.cutBound c hMom
  have hFar : P.FarField c := by
    simpa only [FarField,firstModeY₂,firstModeSourceDensity] using hD7.2
  have hU : P.NormalizedDecay c :=
    firstModeNormalizedRow_decay_signed hp P.hu P.hh P.hb₂ P.hDegree P.graph c P.ell hFar
  have hZero := hVanish c hc hMom hD7.1 hFar hU
  have hTail := firstMode_eventually_real_off_augmented_stopped_carrier P.G D
    P.tip_eq hEnds hAxis P.graph.graph_cont hCut
  have hReal := firstModeStoppedH_real_exterior P.G q p P.a P.b P.u P.h P.R P.lam
    d ε (ε^8) P.χ c P.ell P.graph.graph_cont
  apply firstMode_false_of_d9_and_exterior hc hZero
  filter_upwards [hTail,hReal] with x hx hrow
  exact ⟨hx,hrow.2⟩

end FirstModeRankInput
end
end Nuttall.DeficitII
