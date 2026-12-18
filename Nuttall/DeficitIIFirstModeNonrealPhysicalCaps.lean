import Nuttall.DeficitIIFirstModeHorizontalFluxMajorant
import Nuttall.DeficitIIFirstModeStoppedRow
import Nuttall.DeficitIActualNonrealHorizontalSectionIntegrableMajorant
import Nuttall.DeficitIActualStoppedHNonrealFrameOppositeCaps

namespace Nuttall.DeficitII

open Nuttall.DeficitI TruncatedDeformation LensCommonCollar CurvedRoot
open Complex Set Metric Filter MeasureTheory
open scoped Topology Interval

noncomputable section

private theorem firstMode_tip_weight_intervalIntegrable (a l r : ℝ) :
    IntervalIntegrable (fun x : ℝ => |x-a|^(-(1/2):ℝ)) volume l r := by
  let t : ℂ := ((-(1/2):ℝ):ℂ)
  have ht : -1<t.re := by norm_num [t]
  have hI : IntervalIntegrable (fun x : ℝ => (x:ℂ)^t) volume (l-a) (r-a) :=
    intervalIntegral.intervalIntegrable_cpow' ht
  have hShift := (hI.comp_sub_right a).norm
  simpa only [sub_add_cancel,t,Complex.norm_cpow_real,Complex.norm_real,Real.norm_eq_abs] using hShift

/-- Stitch the already constructed regular nonreal section cover with
the supplied half-power caps at both physical tips. A common moving
horizontal section now has a single integrable majorant, including
the exact event heights of the tips. No value of H on the old source
or at the one singular abscissa is used. -/
theorem firstMode_horizontal_section_integrable_majorant
    (H : ℂ → ℂ) (E : Bool→CauchyLensEndpointAssemblyData) (a b : ℝ) (χ : ℝ→ℝ)
    (hTip : ∀ tip : Bool, (E tip).chart.tip=cartPoint a (if tip then b else -b))
    (l r y : ℝ) :
    (∀ s>0, ∃ D>0, ∃ e>0, ∀ x∈Icc l r,
      s≤‖cartPoint x y-(E false).chart.tip‖ →
      s≤‖cartPoint x y-(E true).chart.tip‖ →
      ∀ t : ℝ, |t-y|<e → cartPoint x t∉range (physicalMomentPoint a b χ) →
      ‖H (cartPoint x t)‖≤D) →
    (∀ tip : Bool, ∃ u>0, ∃ C≥0, ∀ w∈ball (E tip).chart.tip u,
      w∉range (physicalMomentPoint a b χ) →
      ‖H w‖≤C*‖w-(E tip).chart.tip‖^(-(1/2):ℝ)) →
    ∃ D C e : ℝ, 0<D ∧ 0≤C ∧ 0<e ∧
      IntervalIntegrable (fun x : ℝ => D+C*|x-a|^(-(1/2):ℝ)) volume l r ∧
      ∀ t : ℝ, |t-y|<e → ∀ᵐ x : ℝ ∂volume, x∈Icc l r →
        ‖H (cartPoint x t)‖≤D+C*|x-a|^(-(1/2):ℝ) := by
  intro hK hTips
  obtain ⟨uL,huL,CL,hCL,hL⟩ := hTips false
  obtain ⟨uR,huR,CR,hCR,hR⟩ := hTips true
  let C := max CL CR
  have hC : 0≤C := hCL.trans (le_max_left _ _)
  let s := min uL uR / 4
  have hs : 0<s := div_pos (lt_min huL huR) (by norm_num)
  obtain ⟨D,hD,e,he,hReg⟩ := hK s hs
  have hInt : IntervalIntegrable (fun x : ℝ => D+C*|x-a|^(-(1/2):ℝ)) volume l r :=
    intervalIntegrable_const.add ((firstMode_tip_weight_intervalIntegrable a l r).const_mul C)
  refine ⟨D,C,min s e,hD,hC,lt_min hs he,hInt,?_⟩
  intro t ht
  have htS : |t-y|<s := ht.trans_le (min_le_left _ _)
  have htE : |t-y|<e := ht.trans_le (min_le_right _ _)
  have hn : ∀ᵐ x : ℝ ∂volume, x≠a := by
    rw [ae_iff]
    simp only [not_not]
    change volume ({a}:Set ℝ)=0
    exact measure_singleton a
  filter_upwards [physical_horizontal_ae_off_original_source a b t χ,hn] with x hOff hxa
  have hOff' : cartPoint x t ∉ range (physicalMomentPoint a b χ) := by
    simpa only [cartPoint, mul_comm (t : ℂ) I] using hOff
  intro hx
  by_cases hFarL : s≤‖cartPoint x y-(E false).chart.tip‖
  · by_cases hFarR : s≤‖cartPoint x y-(E true).chart.tip‖
    · exact (hReg x hx hFarL hFarR t htE hOff').trans
        (le_add_of_nonneg_right (mul_nonneg hC (Real.rpow_nonneg (abs_nonneg _) _)))
    · have hNear : ‖cartPoint x y-(E true).chart.tip‖<s := lt_of_not_ge hFarR
      have hDelta : ‖cartPoint x t-cartPoint x y‖=|t-y| := by
        have e : cartPoint x t-cartPoint x y=I*((t-y:ℝ):ℂ) := by unfold cartPoint; push_cast; ring
        rw [e,Complex.norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
      have hT := norm_add_le (cartPoint x t-cartPoint x y) (cartPoint x y-(E true).chart.tip)
      rw [sub_add_sub_cancel,hDelta] at hT
      have hBall : cartPoint x t∈ball (E true).chart.tip uR := by
        rw [mem_ball,dist_eq_norm]
        have hS : 4*s≤uR := by dsimp only [s]; linarith only [min_le_right uL uR]
        linarith only [hT,hNear,htS,hS,hs]
      have hDist : |x-a|≤‖cartPoint x t-(E true).chart.tip‖ := by
        have e := Complex.abs_re_le_norm (cartPoint x t-(E true).chart.tip)
        simpa only [Complex.sub_re,hTip,cartPoint_re] using e
      have hP : ‖cartPoint x t-(E true).chart.tip‖^(-(1/2):ℝ)≤|x-a|^(-(1/2):ℝ) :=
        Real.rpow_le_rpow_of_nonpos (abs_pos.mpr (sub_ne_zero.mpr hxa)) hDist (by norm_num)
      have hR' := hR (cartPoint x t) hBall hOff'
      exact (hR'.trans (mul_le_mul (le_max_right _ _) hP (Real.rpow_nonneg (norm_nonneg _) _) hC)).trans
        (le_add_of_nonneg_left hD.le)
  · have hNear : ‖cartPoint x y-(E false).chart.tip‖<s := lt_of_not_ge hFarL
    have hDelta : ‖cartPoint x t-cartPoint x y‖=|t-y| := by
      have e : cartPoint x t-cartPoint x y=I*((t-y:ℝ):ℂ) := by unfold cartPoint; push_cast; ring
      rw [e,Complex.norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
    have hT := norm_add_le (cartPoint x t-cartPoint x y) (cartPoint x y-(E false).chart.tip)
    rw [sub_add_sub_cancel,hDelta] at hT
    have hBall : cartPoint x t∈ball (E false).chart.tip uL := by
      rw [mem_ball,dist_eq_norm]
      have hS : 4*s≤uL := by dsimp only [s]; linarith only [min_le_left uL uR]
      linarith only [hT,hNear,htS,hS,hs]
    have hDist : |x-a|≤‖cartPoint x t-(E false).chart.tip‖ := by
      have e := Complex.abs_re_le_norm (cartPoint x t-(E false).chart.tip)
      simpa only [Complex.sub_re,hTip,cartPoint_re] using e
    have hP : ‖cartPoint x t-(E false).chart.tip‖^(-(1/2):ℝ)≤|x-a|^(-(1/2):ℝ) :=
      Real.rpow_le_rpow_of_nonpos (abs_pos.mpr (sub_ne_zero.mpr hxa)) hDist (by norm_num)
    have hL' := hL (cartPoint x t) hBall hOff'
    exact (hL'.trans (mul_le_mul (le_max_left _ _) hP (Real.rpow_nonneg (norm_nonneg _) _) hC)).trans
      (le_add_of_nonneg_left hD.le)


set_option maxHeartbeats 3200000 in
/-- Nonreal caps on the same fixed physical horizontal frame. This
connects the actual closed native/old/Airy fibre and the constructed
half-power majorant to the weighted slab interface. The analytic
input is only on the exact open pieces; no limit on a true edge or
value at an internal Airy interface is used. -/
theorem firstMode_nonreal_physical_caps_and_intervalIntegrability
    (G : D10ActualStoppedContour)
    (MM : Bool→D8StoppedLipParent→CauchyAnalyticSource) (RR : D8StoppedArcRefinement MM)
    (n p : ℕ) (a b u h R lam d ε : ℝ) (χ : ℝ→ℝ) (c : Fin p→ℂ) (ell : ℂ)
    (hOut : ∀ t : Bool, (G.E t).o=if t then I else -I)
    (hTip : ∀ tip : Bool, (G.E tip).chart.tip=cartPoint a (if tip then b else -b))
    {L F₁ F₂ : Bool→ℂ→ℂ} {σ dlo dhi : Bool→ℝ}
    (D : ∀ t : Bool, PhysicalEndpointInverseCertificate (G.E t).chart.tip (L t) G.Q.R G.Q.S (dlo t) (dhi t) G.Q.K)
    (C : ∀ t : Bool, Chart G.Q (G.E t).chart.tip (G.F t) (F₁ t) (F₂ t) (D t).Z (D t).Z₁ (σ t))
    (hZ : ∀ t : Bool, (G.E t).chart.Z=(D t).Z)
    (hRadius : ∀ t : Bool, (G.E t).chart.R=G.Q.S)
    (hCut : ∀ t : Bool, G.Q.C₁*(G.E t).ρ<G.Q.S)
    (hSeed : ∀ t k : Bool, ∃ s : ℝ, s∈Ioo (-(G.E t).chart.R) (G.E t).chart.R ∧
        ((G.E t).chart.velocity k s).im≠0)
    {l r y : ℝ} (hlr : l≤r) (hy : y≠0) {pole : ℂ} (hPole : y≠pole.im) (j : Fin 2) :
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents G.E MM RR)
    let Bad := ((⋃ k, (A k).closedSource) ∪ range (physicalMomentPoint a b χ)) ∪
      (d8InternalAirySectorInterfaces (D false) G.Q.C₁ (G.E false).ρ ∪
        d8InternalAirySectorInterfaces (D true) G.Q.C₁ (G.E true).ρ)
    let H := firstModeStoppedH G n p a b u h R lam d ε (ε^8) χ c ell
    let flux := fun t : ℝ => ∫ x in l..r, (H (cartPoint x t)).ofLp j/(cartPoint x t-pole)
    (∀ (t : ℝ) k, ((A k).support ∩ (fun s => ((A k).point s).im) ⁻¹' ({t}:Set ℝ)).Finite) →
    (∀ z∉Bad, z.im≠0 → AnalyticAt ℂ (fun v => (H v).ofLp j) z) →
    (∀ s>0, ∃ D₀>0, ∃ e>0, ∀ x∈Icc l r,
      s≤‖cartPoint x y-(G.E false).chart.tip‖ →
      s≤‖cartPoint x y-(G.E true).chart.tip‖ →
      ∀ t : ℝ, |t-y|<e → cartPoint x t∉range (physicalMomentPoint a b χ) →
      ‖(H (cartPoint x t)).ofLp j‖≤D₀) →
    (∀ tip : Bool, ∃ u₀>0, ∃ C₀≥0, ∀ w∈ball (G.E tip).chart.tip u₀,
      w∉range (physicalMomentPoint a b χ) →
      ‖(H w).ofLp j‖≤C₀*‖w-(G.E tip).chart.tip‖^(-(1/2):ℝ)) →
    Tendsto flux (𝓝 y) (𝓝 (flux y)) ∧
    (∀ sL sR : ℕ→ℝ, Tendsto sL atTop (𝓝 y) → Tendsto sR atTop (𝓝 y) →
      Tendsto (fun k => flux (sL k)-flux (sR k)) atTop (𝓝 0)) ∧
    (∀ᶠ t in 𝓝 y, IntervalIntegrable (fun x : ℝ =>
      (H (cartPoint x t)).ofLp j/(cartPoint x t-pole)) volume l r) := by
  intro A Bad H flux hFib hLoc hReg hTips
  obtain ⟨D₀,C₀,e,_,_,he,hInt,hB⟩ :=
    firstMode_horizontal_section_integrable_majorant (fun z => (H z).ofLp j)
      G.E a b χ hTip l r y hReg hTips
  let e' : ℝ := min e (|y|/2)
  have he' : 0<e' := lt_min he (div_pos (abs_pos.mpr hy) (by norm_num))
  have hFin (t : ℝ) (_ : |t-y|<e') : {x : ℝ | cartPoint x t∈Bad}.Finite :=
    actual_native_and_internalAiry_horizontal_bad_finite G.E G.Q MM RR hOut (y:=t) χ
      D C hZ hRadius hCut hSeed (hFib t)
  apply firstMode_horizontal_flux_limit_of_majorant (fun z => (H z).ofLp j) Bad
    hlr he' hPole (fun x => D₀+C₀*|x-a|^(-(1/2):ℝ)) hFin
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



end
end Nuttall.DeficitII
