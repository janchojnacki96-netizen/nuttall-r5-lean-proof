import Nuttall.DeficitIIFirstModeObliqueAnchorsOfCertifiedAtlas
import Nuttall.DeficitIActualRetainedInternalAxisCalendar

namespace Nuttall.DeficitII
open Complex Set Filter Nuttall.DeficitI EndpointPositivity LensCommonCollar
open scoped Topology
noncomputable section

/-- The signed saddle certificates give the internal-axis event
calendar of the same stop. The old inward cut is not counted again.
Unlike the unsigned whole-atlas constructor this does not assume
that the real abscissa of the saddle is nonnegative. -/
theorem firstMode_retained_axis_calendar_of_signed_atlas
    {e lam ru su rl sl dloU dhiU KU dloL dhiL KL : ℝ}
    (S : TempoA16Saddle e lam)
    (E : Bool → CauchyLensEndpointAssemblyData) (Q : Scales)
    (U : PhysicalEndpointInverseCertificate
      (endpointPoint S.a S.b 1) (d66Chart S 1) ru su dloU dhiU KU)
    (L : PhysicalEndpointInverseCertificate
      (endpointPoint S.a S.b (-1)) (d66Chart S (-1)) rl sl dloL dhiL KL)
    (he : 0 ≤ e) (hSmall : e ≤ 1/100) (hBudget : 384*|S.a| ≤ e)
    (hTip : (E true).chart.tip = endpointPoint S.a S.b 1)
    (hsu : 0 < su) (hsl : 0 < sl) (hrl : 0 < rl)
    {G F F₁ F₂ : Bool → ℂ → ℂ} {dlo dhi σ : Bool → ℝ}
    (D : ∀ tip, PhysicalEndpointInverseCertificate (E tip).chart.tip (G tip)
      Q.R Q.S (dlo tip) (dhi tip) Q.K)
    (DC : ∀ tip, Chart Q (E tip).chart.tip (F tip) (F₁ tip) (F₂ tip)
      (D tip).Z (D tip).Z₁ (σ tip))
    (hZ : ∀ tip, (E tip).chart.Z = (D tip).Z)
    (hU : (D true).Z = U.Z) (hL : (D false).Z = L.Z)
    (hR : ∀ tip, (E tip).chart.R = Q.S)
    (hdhi : ∀ tip, 0 < dhi tip) (hLarge : ∀ tip, 2*dhi tip ≤ Q.C₁)
    (hCut : ∀ tip, Q.C₁*(E tip).ρ < Q.S)
    (extra : Finset ℝ) :
    ∃ (exit : Bool → Option Bool → ℝ) (marks : Finset ℝ),
      (extra : Set ℝ) ⊆ (marks : Set ℝ) ∧
      (∀ tip, (E tip).chart.tip.im ∈ marks) ∧
      ∀ tip k,
        let u := actualInternalAiryDirection (actualAuxAiryDirection k)
        let P := fun t : ℝ => (D tip).Z (u*(t:ℂ))
        let g := fun t : ℝ => (P t).im
        let r := exit tip k
        r ∈ Ioo 0 (Q.C₁*(E tip).ρ) ∧
        d8InternalAiryUnitAxis (D tip) u Q.C₁ (E tip).ρ = P '' Icc 0 r ∧
        g 0 ∈ marks ∧ g r ∈ marks ∧ (∀ t ∈ Icc 0 r, deriv g t = 0 → g t ∈ marks) := by
  classical
  have hER (tip : Bool) : 0 < (E tip).chart.R := by
    rw [hR]
    exact Q.t₀_pos.trans (Q.t₀_lt_t₁.trans Q.t₁_lt_S)
  have hU' : (E true).chart.Z =ᶠ[𝓝 (0:ℂ)] U.Z := by rw [(hZ true).trans hU]
  have hL' : (E false).chart.Z =ᶠ[𝓝 (0:ℂ)] L.Z := by rw [(hZ false).trans hL]
  have hSeed := firstMode_signed_oblique_anchors_of_certified_atlas
    S E U L he hSmall hBudget hER hTip hsu hsl hrl hU' hL'
  obtain ⟨exit,H,hH,hTipH,hAx⟩ :=
    exists_actual_retained_internal_axis_calendar E Q D DC hZ hR hdhi hLarge hCut hSeed
  let marks := extra ∪ hH.toFinset
  have hm {x : ℝ} (hx : x ∈ H) : x ∈ marks :=
    Finset.mem_union.mpr (Or.inr (hH.mem_toFinset.mpr hx))
  refine ⟨exit,marks,?_,fun t => hm (hTipH t),?_⟩
  · intro x hx
    exact Finset.mem_union.mpr (Or.inl hx)
  · intro tip k u P g r
    obtain ⟨hr,hImage,h0,h1,hStat⟩ := hAx tip k
    exact ⟨hr,hImage,hm h0,hm h1,fun t ht hz => hm (hStat t ht hz)⟩

end
end Nuttall.DeficitII
