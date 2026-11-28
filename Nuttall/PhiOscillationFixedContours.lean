import Nuttall.PhiOscillationRadialEnvelope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

namespace Nuttall

open Complex Filter Set
open scoped Topology

/-- An exterior circle gives a strict loss for all parameters below
any fixed threshold smaller than the critical parameter. -/
theorem exists_phiOscillation_outer_contour {aLo : ℝ}
    (hLo : aLo < 1/(Real.pi/2)) :
    ∃ ρ γ : ℝ, Real.pi/2 < ρ ∧ 0 < γ ∧
      ∀ a : ℝ, 0 ≤ a → a ≤ aLo → ∀ θ : ℝ,
        -a*(exp (circleMap 0 ρ θ)).re-Real.log ρ ≤ -Real.log (Real.pi/2)-γ := by
  let R := Real.pi/2
  let B (ρ : ℝ) := Real.exp (Real.sqrt (ρ^2-R^2))
  have hR : 0 < R := Real.pi_div_two_pos
  have hB : Continuous B := by unfold B; fun_prop
  have hbR : B R = 1 := by simp [B]
  have hcont : ContinuousAt (fun ρ => ρ⁻¹-aLo*B ρ) R :=
    (continuousAt_id.inv₀ hR.ne').sub (continuousAt_const.mul hB.continuousAt)
  have hpos : 0 < R⁻¹-aLo*B R := by rw [hbR, mul_one, ← one_div]; exact sub_pos.mpr hLo
  obtain ⟨r, hr, hclose⟩ := Metric.eventually_nhds_iff.mp
    (hcont.eventually (eventually_gt_nhds hpos))
  let ρ := R + r/2
  have hρ : R < ρ := by dsimp [ρ]; linarith
  have hρ0 : 0 < ρ := hR.trans hρ
  have hd : dist ρ R < r := by
    rw [Real.dist_eq, show ρ-R = r/2 by dsimp [ρ]; ring, abs_of_pos (half_pos hr)]
    exact half_lt_self hr
  let γ := (ρ-R)*(ρ⁻¹-aLo*B ρ)
  have hγ : 0 < γ := mul_pos (sub_pos.mpr hρ) (hclose hd)
  refine ⟨ρ, γ, hρ, hγ, ?_⟩
  intro a ha hamin θ
  have hb := mul_le_mul_of_nonneg_left (phiOscillation_outer_radial_envelope hρ.le θ) ha
  rw [neg_mul, ← mul_neg]
  have hb' := mul_le_mul_of_nonneg_right hamin
    (show 0 ≤ B ρ*(ρ-R) by exact mul_nonneg (Real.exp_nonneg _) (sub_nonneg.mpr hρ.le))
  have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hρ0 hR)
  rw [Real.log_div hρ0.ne' hR.ne', inv_div] at hlog
  change a*(-(exp (circleMap 0 ρ θ)).re) - Real.log ρ ≤ -Real.log R-γ
  change a * -(exp (circleMap 0 ρ θ)).re ≤ a*(B ρ*(ρ-R)) at hb
  have hgap : aLo*(B ρ*(ρ-R))+γ = 1-R/ρ := by dsimp [γ]; field_simp; ring
  linarith only [hb,hb',hgap,hlog]

/-- The interior contour keeps a fixed loss at the upper threshold and
adds a loss linear in the excess parameter. -/
theorem exists_phiOscillation_inner_contour {aHi : ℝ}
    (hHi : 1/(Real.pi/2) < aHi) :
    ∃ ρ γ β : ℝ, 0 < ρ ∧ ρ < Real.pi/2 ∧ 0 < γ ∧ 0 < β ∧
      ∀ a : ℝ, aHi ≤ a → ∀ θ : ℝ,
        -a*(exp (circleMap 0 ρ θ)).re-Real.log ρ ≤
          -Real.log (Real.pi/2)-γ-β*(a-aHi) := by
  let R := Real.pi/2
  have hR : 0 < R := Real.pi_div_two_pos
  have hHi' : R⁻¹ < aHi := by rwa [← one_div]
  have hapos : 0 < aHi := (inv_pos.mpr hR).trans hHi'
  have hcont : Continuous (fun h : ℝ => aHi*Real.exp (-h)) := by fun_prop
  have hapos' : R⁻¹ < aHi*Real.exp (-(0:ℝ)) := by simpa using hHi'
  obtain ⟨u, hu, hnear⟩ := Metric.eventually_nhds_iff.mp
    (hcont.continuousAt.eventually (eventually_gt_nhds hapos'))
  let h := min (R/2) (u/2)
  have hh : 0 < h := lt_min (half_pos hR) (half_pos hu)
  have hhu : dist h 0 < u := by
    rw [Real.dist_0_eq_abs, abs_of_pos hh]
    exact (min_le_right _ _).trans_lt (half_lt_self hu)
  have hhgood : R⁻¹ < aHi*Real.exp (-h) := hnear hhu
  let F := Real.exp (-R)*Real.cos (Real.sqrt (R^2-h^2))
  have hF : 0 < F := by
    have hsq : Real.sqrt (R^2-h^2) < R := by
      apply (Real.sqrt_lt' hR).mpr
      linarith [sq_pos_of_pos hh]
    exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo
      ⟨(neg_lt_zero.mpr hR).trans_le (Real.sqrt_nonneg _), hsq⟩)
  let g (t : ℝ) := aHi*Real.exp (-h)*(Real.sin t/t) - (R-t)⁻¹
  have hsub : ContinuousAt (fun t : ℝ => (R-t)⁻¹) 0 := by
    apply (continuousAt_const.sub continuousAt_id).inv₀
    change R-0 ≠ 0
    simpa only [sub_zero] using hR.ne'
  have hlimit : Tendsto g (𝓝[≠] (0:ℝ)) (𝓝 (aHi*Real.exp (-h)-R⁻¹)) := by
    simpa [g] using
      (Real.tendsto_sin_div_nhdsNE_zero.const_mul (aHi*Real.exp (-h))).sub
        (hsub.tendsto.mono_left inf_le_left)
  have hg : ∀ᶠ t : ℝ in 𝓝[≠] 0, 0 < g t :=
    hlimit.eventually (eventually_gt_nhds (sub_pos.mpr hhgood))
  have hsmall : ∀ᶠ t : ℝ in 𝓝 (0:ℝ), Real.exp (-h)*Real.sin t < F := by
    have hc : Continuous (fun t : ℝ => Real.exp (-h)*Real.sin t) := by fun_prop
    exact hc.continuousAt.eventually (eventually_lt_nhds (by simpa using hF))
  obtain ⟨v, hv, hclose⟩ := Metric.nhdsWithin_basis_ball.eventually_iff.mp
    (hg.and (hsmall.filter_mono inf_le_left))
  let t := min (R/2) (v/2)
  have ht : 0 < t := lt_min (half_pos hR) (half_pos hv)
  have htR : t < R := (min_le_left _ _).trans_lt (half_lt_self hR)
  have htv : dist t 0 < v := by
    rw [Real.dist_0_eq_abs, abs_of_pos ht]
    exact (min_le_right _ _).trans_lt (half_lt_self hv)
  have hdata := hclose (show t ∈ Metric.ball 0 v ∩ ({0} : Set ℝ)ᶜ from ⟨htv, ht.ne'⟩)
  let ρ := R-t
  have hρ : 0 < ρ := sub_pos.mpr htR
  have hρR : ρ < R := sub_lt_self R ht
  let β := Real.exp (-h)*Real.sin t
  have hβ : 0 < β := mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi ht
    (htR.trans (half_lt_self Real.pi_pos)))
  have hb (θ : ℝ) : β ≤ (exp (circleMap 0 ρ θ)).re := by
    have he := phiOscillation_inner_radial_envelope hρ hρR.le hh.le θ
    change min (Real.exp (-h)*Real.cos (Real.pi/2-t)) F ≤ _ at he
    rw [Real.cos_pi_div_two_sub, min_eq_left hdata.2.le] at he
    exact he
  let γ := t*g t
  have hγ : 0 < γ := mul_pos ht hdata.1
  have hγeq : γ = aHi*β - (R/ρ-1) := by
    dsimp [γ,g,β,ρ]
    field_simp [ht.ne', hρ.ne']
    ring
  have hlog := Real.log_le_sub_one_of_pos (div_pos hR hρ)
  rw [Real.log_div hR.ne' hρ.ne'] at hlog
  refine ⟨ρ,γ,β,hρ,hρR,hγ,hβ,?_⟩
  intro a ha θ
  have hhθ := mul_le_mul_of_nonneg_left (hb θ) (hapos.le.trans ha)
  change -a*(exp (circleMap 0 ρ θ)).re-Real.log ρ ≤ -Real.log R-γ-β*(a-aHi)
  nlinarith only [hhθ,hlog,hγeq]

/-- Both fixed contours required for the nonlocal theta ranges. -/
theorem exists_phiOscillation_fixed_contours {aLo aHi : ℝ}
    (hLo : aLo < 1/(Real.pi/2)) (hHi : 1/(Real.pi/2) < aHi) :
    (∃ ρ γ : ℝ, Real.pi/2 < ρ ∧ 0 < γ ∧
      ∀ a : ℝ, 0 ≤ a → a ≤ aLo → ∀ θ : ℝ,
        -a*(exp (circleMap 0 ρ θ)).re-Real.log ρ ≤ -Real.log (Real.pi/2)-γ) ∧
    (∃ ρ γ β : ℝ, 0 < ρ ∧ ρ < Real.pi/2 ∧ 0 < γ ∧ 0 < β ∧
      ∀ a : ℝ, aHi ≤ a → ∀ θ : ℝ,
        -a*(exp (circleMap 0 ρ θ)).re-Real.log ρ ≤
          -Real.log (Real.pi/2)-γ-β*(a-aHi)) :=
  ⟨exists_phiOscillation_outer_contour hLo, exists_phiOscillation_inner_contour hHi⟩

#print axioms exists_phiOscillation_fixed_contours

end Nuttall
