import Nuttall.DeficitIActualStoppedHNonrealEventOppositeCaps
import Nuttall.DeficitIActualNonrealHorizontalSectionIntegrableMajorant

namespace Nuttall.DeficitI
open Complex Set Metric Filter MeasureTheory CurvedRoot TruncatedDeformation LensCommonCollar
open scoped Topology
noncomputable section

set_option maxHeartbeats 3200000 in
/-- Nonreal caps on the same fixed physical horizontal frame. This
connects the actual closed native/old/Airy fibre and the constructed
half-power majorant to the weighted slab interface. The analytic
input is only on the exact open pieces; no limit on a true edge or
value at an internal Airy interface is used. -/
theorem actual_stopped_H_nonreal_frame_flux_and_intervalIntegrable
    (E : Bool→CauchyLensEndpointAssemblyData) (Q : Scales) (F : Bool→ℂ→ℂ)
    (MM : Bool→D8StoppedLipParent→CauchyAnalyticSource) (RR : D8StoppedArcRefinement MM)
    (n p : ℕ) (a b u h R lam d ε ρ : ℝ) (χ : ℝ→ℝ) (c : Fin p→ℂ) (ell : ℂ)
    (hOut : ∀ t : Bool, (E t).o=if t then I else -I)
    (hTip : ∀ tip : Bool, (E tip).chart.tip=cartPoint a (if tip then b else -b))
    {L F₁ F₂ : Bool→ℂ→ℂ} {σ dlo dhi : Bool→ℝ}
    (D : ∀ t : Bool, PhysicalEndpointInverseCertificate (E t).chart.tip (L t) Q.R Q.S (dlo t) (dhi t) Q.K)
    (C : ∀ t : Bool, Chart Q (E t).chart.tip (F t) (F₁ t) (F₂ t) (D t).Z (D t).Z₁ (σ t))
    (hZ : ∀ t : Bool, (E t).chart.Z=(D t).Z)
    (hRadius : ∀ t : Bool, (E t).chart.R=Q.S)
    (hCut : ∀ t : Bool, Q.C₁*(E t).ρ<Q.S)
    (hSeed : ∀ t k : Bool, ∃ s : ℝ, s∈Ioo (-(E t).chart.R) (E t).chart.R ∧
        ((E t).chart.velocity k s).im≠0)
    {l r y : ℝ} (hlr : l≤r) (hy : y≠0) {pole : ℂ} (hPole : y≠pole.im) (j : Fin 2) :
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E MM RR)
    let Bad := ((⋃ k, (A k).closedSource) ∪ range (physicalMomentPoint a b χ)) ∪
      (d8InternalAirySectorInterfaces (D false) Q.C₁ (E false).ρ ∪
        d8InternalAirySectorInterfaces (D true) Q.C₁ (E true).ρ)
    let H := d8ActualStoppedH E Q F n p a b u h R lam d ε ρ χ c ell
    let flux := fun t : ℝ => ∫ x in l..r, (H (cartPoint x t)).ofLp j/(cartPoint x t-pole)
    (∀ (t : ℝ) k, ((A k).support ∩ (fun s => ((A k).point s).im) ⁻¹' ({t}:Set ℝ)).Finite) →
    (∀ z∉Bad, z.im≠0 → AnalyticAt ℂ (fun v => (H v).ofLp j) z) →
    (∀ s>0, ∃ D₀>0, ∃ e>0, ∀ x∈Icc l r,
      s≤‖cartPoint x y-(E false).chart.tip‖ →
      s≤‖cartPoint x y-(E true).chart.tip‖ →
      ∀ t : ℝ, |t-y|<e → cartPoint x t∉range (physicalMomentPoint a b χ) →
      ‖(H (cartPoint x t)).ofLp j‖≤D₀) →
    (∀ tip : Bool, ∃ u₀>0, ∃ C₀≥0, ∀ w∈ball (E tip).chart.tip u₀,
      w∉range (physicalMomentPoint a b χ) →
      ‖(H w).ofLp j‖≤C₀*‖w-(E tip).chart.tip‖^(-(1/2):ℝ)) →
    Tendsto flux (𝓝 y) (𝓝 (flux y)) ∧
    (∀ sL sR : ℕ→ℝ, Tendsto sL atTop (𝓝 y) → Tendsto sR atTop (𝓝 y) →
      Tendsto (fun k => flux (sL k)-flux (sR k)) atTop (𝓝 0)) ∧
    (∀ᶠ t in 𝓝 y, IntervalIntegrable (fun x : ℝ =>
      (H (cartPoint x t)).ofLp j/(cartPoint x t-pole)) volume l r) := by
  intro A Bad H flux hFib hLoc hReg hTips
  obtain ⟨D₀,C₀,e,_,_,he,hInt,hB⟩ :=
    actual_nonreal_horizontal_section_same_H_integrable_majorant E Q F n p a b u h R lam d ε ρ χ c ell
      hTip l r y j hReg hTips
  let e' : ℝ := min e (|y|/2)
  have he' : 0<e' := lt_min he (div_pos (abs_pos.mpr hy) (by norm_num))
  have hFin (t : ℝ) (_ : |t-y|<e') : {x : ℝ | cartPoint x t∈Bad}.Finite :=
    actual_native_and_internalAiry_horizontal_bad_finite E Q MM RR hOut (y:=t) χ
      D C hZ hRadius hCut hSeed (hFib t)
  apply actual_stopped_H_nonreal_event_flux_and_intervalIntegrable E Q F n p a b u h R lam d ε ρ χ c ell
    Bad hlr he' hPole j D₀ C₀ hFin
  · intro t ht z hz hzY
    have hTC : t≠0 := by
      intro hzero
      have ht' : |t-y| < |y|/2 := ht.trans_le (min_le_right _ _)
      rw [hzero,zero_sub,abs_neg] at ht'
      linarith only [ht',abs_nonneg y]
    exact (hLoc z hz (hzY.symm ▸ hTC)).continuousAt
  · exact hInt
  · intro t ht
    exact hB t (ht.trans_le (min_le_left _ _))


/-- Preserve the checked physical opposite-caps statement. -/
theorem actual_stopped_H_nonreal_frame_opposite_caps_cancel
    (E : Bool→CauchyLensEndpointAssemblyData) (Q : Scales) (F : Bool→ℂ→ℂ)
    (MM : Bool→D8StoppedLipParent→CauchyAnalyticSource) (RR : D8StoppedArcRefinement MM)
    (n p : ℕ) (a b u h R lam d ε ρ : ℝ) (χ : ℝ→ℝ) (c : Fin p→ℂ) (ell : ℂ)
    (hOut : ∀ t : Bool, (E t).o=if t then I else -I)
    (hTip : ∀ tip : Bool, (E tip).chart.tip=cartPoint a (if tip then b else -b))
    {L F₁ F₂ : Bool→ℂ→ℂ} {σ dlo dhi : Bool→ℝ}
    (D : ∀ t : Bool, PhysicalEndpointInverseCertificate (E t).chart.tip (L t) Q.R Q.S (dlo t) (dhi t) Q.K)
    (C : ∀ t : Bool, Chart Q (E t).chart.tip (F t) (F₁ t) (F₂ t) (D t).Z (D t).Z₁ (σ t))
    (hZ : ∀ t : Bool, (E t).chart.Z=(D t).Z)
    (hRadius : ∀ t : Bool, (E t).chart.R=Q.S)
    (hCut : ∀ t : Bool, Q.C₁*(E t).ρ<Q.S)
    (hSeed : ∀ t k : Bool, ∃ s : ℝ, s∈Ioo (-(E t).chart.R) (E t).chart.R ∧
        ((E t).chart.velocity k s).im≠0)
    {l r y : ℝ} (hlr : l≤r) (hy : y≠0) {pole : ℂ} (hPole : y≠pole.im) (j : Fin 2) :
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E MM RR)
    let Bad := ((⋃ k, (A k).closedSource) ∪ range (physicalMomentPoint a b χ)) ∪
      (d8InternalAirySectorInterfaces (D false) Q.C₁ (E false).ρ ∪
        d8InternalAirySectorInterfaces (D true) Q.C₁ (E true).ρ)
    let H := d8ActualStoppedH E Q F n p a b u h R lam d ε ρ χ c ell
    let flux := fun t : ℝ => ∫ x in l..r, (H (cartPoint x t)).ofLp j/(cartPoint x t-pole)
    (∀ (t : ℝ) k, ((A k).support ∩ (fun s => ((A k).point s).im) ⁻¹' ({t}:Set ℝ)).Finite) →
    (∀ z∉Bad, z.im≠0 → AnalyticAt ℂ (fun v => (H v).ofLp j) z) →
    (∀ s>0, ∃ D₀>0, ∃ e>0, ∀ x∈Icc l r,
      s≤‖cartPoint x y-(E false).chart.tip‖ →
      s≤‖cartPoint x y-(E true).chart.tip‖ →
      ∀ t : ℝ, |t-y|<e → cartPoint x t∉range (physicalMomentPoint a b χ) →
      ‖(H (cartPoint x t)).ofLp j‖≤D₀) →
    (∀ tip : Bool, ∃ u₀>0, ∃ C₀≥0, ∀ w∈ball (E tip).chart.tip u₀,
      w∉range (physicalMomentPoint a b χ) →
      ‖(H w).ofLp j‖≤C₀*‖w-(E tip).chart.tip‖^(-(1/2):ℝ)) →
    Tendsto flux (𝓝 y) (𝓝 (flux y)) ∧
    (∀ sL sR : ℕ→ℝ, Tendsto sL atTop (𝓝 y) → Tendsto sR atTop (𝓝 y) →
      Tendsto (fun k => flux (sL k)-flux (sR k)) atTop (𝓝 0)) := by
  intro A Bad H flux hFib hLoc hReg hTips
  obtain ⟨hT,hSeq,_⟩ := actual_stopped_H_nonreal_frame_flux_and_intervalIntegrable
    E Q F MM RR n p a b u h R lam d ε ρ χ c ell hOut hTip D C hZ hRadius hCut hSeed
    hlr hy hPole j hFib hLoc hReg hTips
  exact ⟨hT,hSeq⟩

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_stopped_H_nonreal_frame_opposite_caps_cancel
#print axioms Nuttall.DeficitI.actual_stopped_H_nonreal_frame_flux_and_intervalIntegrable
