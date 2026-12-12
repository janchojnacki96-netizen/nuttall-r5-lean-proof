import Nuttall.DeficitIActualCollarFramesCanonicalSeeds
import Nuttall.DeficitIActualUpperObliqueCollarHeightSeed
import Nuttall.DeficitIActualLowerObliqueCollarHeightSeed
import Nuttall.DeficitIActualNativeObliqueCollarFiniteAnchor
import Nuttall.DeficitIActualNativeObliqueCollarFiniteStationary
import Nuttall.DeficitIActualObliqueCollarNativeStationary

namespace Nuttall.DeficitI
open Complex Filter Metric Set EndpointPositivity PhaseGraphSlope AnalyticEndpointChart
open scoped Topology
noncomputable section

/-- The actual canonical-chart seed retained independently of the
native arclength interval; used also on the inner clipped obliques. -/
theorem actual_canonical_oblique_collars_nonhorizontal_seed
    {a b u h R ε ru su rl sl dloU dhiU KU dloL dhiL KL : ℝ}
    (E : Bool → CauchyLensEndpointAssemblyData)
    (ha : 0 ≤ a) (hb : 0 < b) (hu : 0 < u) (hh : 0 ≤ h) (hR : 0 < R)
    (he : 0 < ε) (hsu : 0 < su) (hsl : 0 < sl) (hrl : 0 < rl)
    (hTip : (E true).chart.tip=endpointPoint a b 1) :
    let A := endpointPoint a b 1
    let H := endpointH (2*(A-(a:ℂ))) (endpointFactor b 1) (fun ξ => phaseM u h R ε (A+ξ))
    let Am := endpointPoint a b (-1)
    let Hm := endpointH (2*(Am-(a:ℂ))) (endpointFactor b (-1)) (fun ξ => phaseM u h R ε (Am+ξ))
    let κ := (Real.pi:ℂ)*I
    ∀ (U : PhysicalEndpointInverseCertificate A (chartL H κ) ru su dloU dhiU KU)
      (L : PhysicalEndpointInverseCertificate Am (chartL Hm (-κ)) rl sl dloL dhiL KL),
      (E true).chart.Z = U.Z → (E false).chart.Z = L.Z →
      ∀ tip k : Bool,
        ∃ r : ℝ, r ∈ Ioo (-(E tip).chart.R) (E tip).chart.R ∧
          ((E tip).chart.velocity ((E tip).collar k).side r).im ≠ 0 := by
  intro A H Am Hm κ U L hZU hZL tip k
  obtain ⟨hInv₀,hRefl⟩ := actual_collar_frames_canonical_inverse_seeds E ha hb hu hh hR he.le
    hsu hsl hrl U L hZU hZL
  have hLensPos (t : Bool) : 0 < (E t).chart.R :=
    ((E t).collar false).start_pos.trans_le ((E t).collar false).start_mem.2
  have hA : A=(⟨a,b⟩ : ℂ) := by apply Complex.ext <;> simp [A,endpointPoint]
  have hc : (2:ℂ)*(A-(a:ℂ))=2*I*(b:ℂ) := by
    apply Complex.ext <;> simp [A,endpointPoint,Complex.mul_re,Complex.mul_im]
  have hB : (endpointFactor b 1)^2 = (2:ℂ)*I*(b:ℂ) := by
    apply Complex.ext <;>
      simp [endpointFactor,pow_two,Complex.mul_re,Complex.mul_im] <;>
      nlinarith [Real.sq_sqrt hb.le]
  have hBr : 0 < (endpointFactor b 1).re := Real.sqrt_pos.2 hb
  have hK : Complex.exp (-κ) = -1 := by
    simp [κ,Complex.exp_neg_pi_mul_I]
  have hG : 0 < (endpointFactor b 1 * phaseM u h R ε (E true).chart.tip).re := by
    rw [hTip]
    exact endpoint_B0_phaseM_re_pos ha hb hu hh hR he.le (Or.inl rfl)
  have hInv : ∀ᶠ z in 𝓝 (0:ℂ),
      chartL (endpointH (2*I*(b:ℂ)) (endpointFactor b 1)
        (fun ξ => phaseM u h R ε ((E true).chart.tip+ξ))) κ
        ((E true).chart.Z z-(E true).chart.tip)=z := by
    change ∀ᶠ z in 𝓝 (0:ℂ), chartL (endpointH (2*(A-(a:ℂ))) (endpointFactor b 1)
      (fun ξ => phaseM u h R ε (A+ξ))) κ ((E true).chart.Z z-A)=z at hInv₀
    rw [hc] at hInv₀
    simpa only [hTip] using hInv₀
  have hUpper (j : Bool) (δ : ℝ) (hδ : 0 < δ) :=
    actual_upper_oblique_collar_height_seed (E true) j ha hb hu hh hR he
      (hLensPos true) δ hδ (hTip.trans hA) hB hBr hK
      (actual_airy_lens_direction_cube _) hG hInv
  have hSeed : ∃ r : ℝ, r∈Ioo (-(E tip).chart.R) (E tip).chart.R ∧
      ((E tip).chart.velocity ((E tip).collar k).side r).im≠0 := by
    cases tip
    · have hSide : ((E false).collar k).side = !((E true).collar (!k)).side := by
        rw [(E false).side,(E true).side]
        simp
      exact actual_lower_oblique_collar_height_seed_of_reflection (E true) (E false)
        (!k) k (hLensPos true) (hLensPos false) hSide hRefl (hUpper (!k))
    · obtain ⟨r,hr,_,hn⟩ := hUpper k 1 (by norm_num)
      exact ⟨r,hr,hn⟩
  exact hSeed

/-- Finite event-level pullback on all four actual oblique collars.
The canonical inverse data are exactly those of the two stopped
physical frames, with their existing hZU/hZL point assignments. -/
theorem actual_canonical_oblique_collars_finite_height_and_stationary
    {a b u h R ε ru su rl sl dloU dhiU KU dloL dhiL KL : ℝ}
    (E : Bool → CauchyLensEndpointAssemblyData)
    (ha : 0 ≤ a) (hb : 0 < b) (hu : 0 < u) (hh : 0 ≤ h) (hR : 0 < R)
    (he : 0 < ε) (hsu : 0 < su) (hsl : 0 < sl) (hrl : 0 < rl)
    (hTip : (E true).chart.tip=endpointPoint a b 1)
    (hStop : ∀ tip k, ((E tip).collar k).stop<(E tip).chart.R) :
    let A := endpointPoint a b 1
    let H := endpointH (2*(A-(a:ℂ))) (endpointFactor b 1) (fun ξ => phaseM u h R ε (A+ξ))
    let Am := endpointPoint a b (-1)
    let Hm := endpointH (2*(Am-(a:ℂ))) (endpointFactor b (-1)) (fun ξ => phaseM u h R ε (Am+ξ))
    let κ := (Real.pi:ℂ)*I
    ∀ (U : PhysicalEndpointInverseCertificate A (chartL H κ) ru su dloU dhiU KU)
      (L : PhysicalEndpointInverseCertificate Am (chartL Hm (-κ)) rl sl dloL dhiL KL),
      (E true).chart.Z = U.Z → (E false).chart.Z = L.Z →
      ∀ tip k : Bool,
        let S := (E tip).analyticSource (Sum.inr (some k))
        let Stat := {s∈S.support | (S.tangent s).im=0}
        Stat.Finite ∧ ((fun s => (S.point s).im) '' Stat).Finite ∧
        (∀ Levels : Set ℝ, Levels.Finite →
          (S.support ∩ (fun t => (S.point t).im) ⁻¹' Levels).Finite) := by
  intro A H Am Hm κ U L hZU hZL tip k S Stat
  obtain ⟨r,hr,hn⟩ := actual_canonical_oblique_collars_nonhorizontal_seed E
    ha hb hu hh hR he hsu hsl hrl hTip U L hZU hZL tip k
  have hStationary := actual_oblique_collar_finite_stationary_heights_of_anchor
    (E tip) k (hStop tip k) hr hn
  obtain ⟨hFin,_⟩ := actual_collar_native_stationary_height_levels (E tip) k hStationary.1
  change Stat.Finite at hFin
  refine ⟨hFin,hFin.image _,?_⟩
  intro Levels hLevels
  exact actual_oblique_collar_finite_height_pullback_of_anchor (E tip) k (hStop tip k) hr hn hLevels

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_canonical_oblique_collars_finite_height_and_stationary

#print axioms Nuttall.DeficitI.actual_canonical_oblique_collars_nonhorizontal_seed
