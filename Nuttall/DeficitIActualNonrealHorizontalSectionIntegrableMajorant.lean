import Nuttall.DeficitIActualStoppedHCircleHorizontalCap
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

namespace Nuttall.DeficitI
open Complex Set Filter Metric MeasureTheory TruncatedDeformation CurvedRoot LensCommonCollar
open scoped Topology
noncomputable section

private theorem actual_section_tip_weight_intervalIntegrable (a l r : ℝ) :
    IntervalIntegrable (fun x : ℝ => |x-a|^(-(1/2):ℝ)) volume l r := by
  let t : ℂ := ((-(1/2):ℝ):ℂ)
  have ht : -1<t.re := by norm_num [t]
  have hI : IntervalIntegrable (fun x : ℝ => (x:ℂ)^t) volume (l-a) (r-a) :=
    intervalIntegral.intervalIntegrable_cpow' ht
  have hShift := (hI.comp_sub_right a).norm
  simpa only [sub_add_cancel,t,Complex.norm_cpow_real,Complex.norm_real,Real.norm_eq_abs] using hShift

/-- Stitch the already constructed true nonreal section cover with
the actual half-power caps at both physical tips. A common moving
horizontal section now has a single integrable majorant, including
the exact event heights of the tips. No value of H on the old source
or at the one singular abscissa is used. -/
theorem actual_nonreal_horizontal_section_same_H_integrable_majorant
    (E : Bool→CauchyLensEndpointAssemblyData) (Q : Scales) (F : Bool→ℂ→ℂ)
    (q p : ℕ) (a b u h R lam d ε ρ : ℝ) (χ : ℝ→ℝ) (c : Fin p→ℂ) (ell : ℂ)
    (hTip : ∀ tip : Bool, (E tip).chart.tip=cartPoint a (if tip then b else -b))
    (l r y : ℝ) (j : Fin 2) :
    let H := d8ActualStoppedH E Q F q p a b u h R lam d ε ρ χ c ell
    (∀ s>0, ∃ D>0, ∃ e>0, ∀ x∈Icc l r,
      s≤‖cartPoint x y-(E false).chart.tip‖ →
      s≤‖cartPoint x y-(E true).chart.tip‖ →
      ∀ t : ℝ, |t-y|<e → cartPoint x t∉range (physicalMomentPoint a b χ) →
      ‖(H (cartPoint x t)).ofLp j‖≤D) →
    (∀ tip : Bool, ∃ u>0, ∃ C≥0, ∀ w∈ball (E tip).chart.tip u,
      w∉range (physicalMomentPoint a b χ) →
      ‖(H w).ofLp j‖≤C*‖w-(E tip).chart.tip‖^(-(1/2):ℝ)) →
    ∃ D C e : ℝ, 0<D ∧ 0≤C ∧ 0<e ∧
      IntervalIntegrable (fun x : ℝ => D+C*|x-a|^(-(1/2):ℝ)) volume l r ∧
      ∀ t : ℝ, |t-y|<e → ∀ᵐ x : ℝ ∂volume, x∈Icc l r →
        ‖(H (cartPoint x t)).ofLp j‖≤D+C*|x-a|^(-(1/2):ℝ) := by
  intro H hK hTips
  obtain ⟨uL,huL,CL,hCL,hL⟩ := hTips false
  obtain ⟨uR,huR,CR,hCR,hR⟩ := hTips true
  let C := max CL CR
  have hC : 0≤C := hCL.trans (le_max_left _ _)
  let s := min uL uR / 4
  have hs : 0<s := div_pos (lt_min huL huR) (by norm_num)
  obtain ⟨D,hD,e,he,hReg⟩ := hK s hs
  have hInt : IntervalIntegrable (fun x : ℝ => D+C*|x-a|^(-(1/2):ℝ)) volume l r :=
    intervalIntegrable_const.add ((actual_section_tip_weight_intervalIntegrable a l r).const_mul C)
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

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_nonreal_horizontal_section_same_H_integrable_majorant
