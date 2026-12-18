import Nuttall.DeficitIIFirstModeAugmentedRealExterior
import Nuttall.DeficitIIFirstModeHomogeneousTerminal
import Nuttall.DeficitIIFirstModeRealVanishOfUnmarkedHeights
import Nuttall.DeficitIIFirstModeRefinedAugmentedCarrierMeasurable

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Metric Nuttall.DeficitI TruncatedDeformation CurvedRoot
open scoped Topology Matrix
noncomputable section

namespace FirstModeRankInput

/-- The homogeneous row need only vanish at the unmarked heights.
Recover vanishing on the actual real tail by continuity there, before
applying the nonzero-polynomial contradiction. -/
theorem det_ne_zero_of_vanish_off_marked_heights
    {q p : ℕ} {d ε x₀ : ℝ} (P : FirstModeRankInput q p d ε x₀)
    {L : Bool → ℂ → ℂ} {r S dlo dhi K : Bool → ℝ}
    (D : ∀ tip, PhysicalEndpointInverseCertificate (P.G.E tip).chart.tip (L tip)
      (r tip) (S tip) (dlo tip) (dhi tip) (K tip))
    (hAxis : ∀ tip : Bool, curvedCut P.b P.χ ∩ ball (P.G.E tip).chart.tip (P.G.E tip).ρ =
      d8InternalAiryUnitAxis (D tip) (-1) P.G.Q.C₁ (P.G.E tip).ρ ∩
        ball (P.G.E tip).chart.tip (P.G.E tip).ρ)
    (hCut : ∀ tip, P.G.Q.C₁*(P.G.E tip).ρ ≤ S tip)
    (marks : Finset ℝ) (hq : 0 < q) (hp : 0 < p) (hd : 144 ≤ d) (he : 0 < ε) :
    let aug := ⋃ i, d8AugmentedHeightParentCarrier P.G.E P.G.N P.G.R D P.G.Q.C₁ P.b P.χ i
    (∀ c : Fin p → ℂ, c ≠ 0 →
      FirstModeLiteralMomentZero q p P.a P.b d ε P.χ c →
      Integrable (firstModeSourceDensity q p P.a P.b d ε P.χ c) →
      P.FarField c → P.NormalizedDecay c →
      ∀ w ∉ aug, w.im ∉ (marks : Set ℝ) → P.stoppedH c w = 0) →
    (∀ c : Fin p → ℂ,
      Integrable (firstModeSourceDensity q p P.a P.b d ε P.χ c) →
      ∀ᶠ x : ℝ in atTop, ContinuousAt (P.stoppedH c) (x:ℂ)) →
    (firstModeMomentMatrix q p d ε x₀).det ≠ 0 := by
  intro aug hVanish hCont hdet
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
  have hClosed : IsClosed aug :=
    firstMode_refined_augmented_carrier_closed P.G.E P.G.N P.G.R D
      P.G.Lip P.G.hLip P.tip_eq P.G.hOut P.graph.graph_cont hEnds hCut hAxis
  have hTail := firstMode_eventually_real_off_augmented_stopped_carrier P.G D
    P.tip_eq hEnds hAxis P.graph.graph_cont hCut
  have hReal := firstModeStoppedH_real_exterior P.G q p P.a P.b P.u P.h P.R P.lam
    d ε (ε^8) P.χ c P.ell P.graph.graph_cont
  classical
  apply firstMode_false_of_d9_and_exterior (Sasm := {w | P.stoppedH c w ≠ 0}) (H := P.stoppedH c) hc (fun _ hw => not_not.mp hw)
  filter_upwards [hTail,hReal,hCont c hD7.1] with x hx hrow hcx
  have hz : P.stoppedH c (x:ℂ)=0 :=
    firstMode_real_vanish_of_off_marked_heights (P.stoppedH c) aug marks hClosed hx hcx hZero
  exact ⟨fun h => h hz,hrow.2⟩

end FirstModeRankInput
end
end Nuttall.DeficitII
