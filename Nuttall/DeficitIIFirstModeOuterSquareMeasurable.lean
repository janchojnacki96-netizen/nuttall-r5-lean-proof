import Nuttall.DeficitIIFirstModeOuterSquareIntegrability
import Nuttall.DeficitIIFirstModeHorizontalFluxMajorant

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Metric Nuttall.DeficitI TruncatedDeformation
open PhysicalCutClearance CurvedRoot
open scoped Interval
noncomputable section

private theorem outer_edge_measurable_off_point
    (g : ℝ → ℂ) (c : ℝ) (hg : ∀ t ≠ c, ContinuousAt g t) : Measurable g := by
  have hc : ContinuousOn g ({c}ᶜ : Set ℝ) := by
    intro t ht
    exact (hg t (by simpa only [mem_compl_iff,mem_singleton_iff] using ht)).continuousWithinAt
  exact hc.measurable_of_countable_compl (by simpa only [compl_compl] using countable_singleton c)

/-- At large radii the bounded cut cannot touch the square. A horizontal
side may meet the original vertical source once; the vertical sides
may meet the real axis once. Neither exceptional value is assumed
continuous, but the four physical integrands are measurable. -/
theorem firstMode_outer_square_measurable_of_far_continuity
    {a b δ Kmax : ℝ} {χ : ℝ → ℝ} (H : ℂ → ℂ) (pole : ℂ)
    (HK : PhysicalCutGeometry a δ Kmax (curvedCut b χ))
    (hEnds : χ (-b)=a ∧ χ b=a)
    (hFar : ∀ᶠ z : ℂ in cocompact ℂ, z ∉ range (physicalMomentPoint a b χ) →
      z.im ≠ 0 → ContinuousAt H z) :
    let k := fun z : ℂ => H z/(z-pole)
    ∀ᶠ T : ℝ in atTop,
      Measurable (fun x => k (cartPoint x (-T))) ∧
      Measurable (fun y => k (cartPoint T y)*I) ∧
      Measurable (fun x => k (cartPoint x T)) ∧
      Measurable (fun y => k (cartPoint (-T) y)*I) := by
  intro k
  rw [← Metric.cobounded_eq_cocompact] at hFar
  obtain ⟨r₀,_,hF⟩ := (Metric.hasBasis_cobounded_compl_ball (0:ℂ)).eventually_iff.mp hFar
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop r₀,
    eventually_ge_atTop (Kmax+1),eventually_ge_atTop (|a|+1),
    eventually_ge_atTop (‖pole‖+1)] with T ht hr hK ha hp
  have hT : 0 < T := zero_lt_one.trans_le ht
  have hC (z : ℂ) (hz : T ≤ ‖z‖) (hreal : z.re ≠ a) (him : z.im ≠ 0) : ContinuousAt k z := by
    have hf : z ∈ (ball (0:ℂ) r₀)ᶜ := by
      rw [mem_compl_iff,mem_ball,dist_zero_right,not_lt]
      exact hr.trans hz
    have hOff : z ∉ range (physicalMomentPoint a b χ) := by
      rw [physicalMomentPoint_range_eq hEnds]
      rintro (hk|hy)
      · have hb := (HK.pointwise z hk).2.2
        linarith only [hK,hb,hz]
      · exact hreal hy.1
    have hP : z-pole ≠ 0 := by
      intro he
      have hh := sub_eq_zero.mp he
      rw [hh] at hz
      linarith only [hp,hz]
    exact (hF hf hOff him).div (continuousAt_id.sub continuousAt_const) hP
  have hHor (t : ℝ) (h : |t|=T) : Measurable (fun x => k (cartPoint x t)) := by
    apply outer_edge_measurable_off_point _ a
    intro x hx
    have hn := Complex.abs_im_le_norm (cartPoint x t)
    rw [cartPoint_im,h] at hn
    have htn : t ≠ 0 := by
      intro he
      rw [he,abs_zero] at h
      linarith only [h,hT]
    have hc := hC _ hn (by simpa only [cartPoint_re] using hx)
      (by simpa only [cartPoint_im] using htn)
    have hpath : ContinuousAt (fun u : ℝ => cartPoint u t) x := by unfold cartPoint; fun_prop
    exact hc.comp_of_eq hpath rfl
  have hVert (x : ℝ) (h : |x|=T) : Measurable (fun y => k (cartPoint x y)*I) := by
    apply outer_edge_measurable_off_point _ 0
    intro y hy
    have hn := Complex.abs_re_le_norm (cartPoint x y)
    rw [cartPoint_re,h] at hn
    have hxn : x ≠ a := by
      intro he
      rw [he] at h
      linarith only [h,ha]
    have hc := hC _ hn (by simpa only [cartPoint_re] using hxn)
      (by simpa only [cartPoint_im] using hy)
    exact (hc.comp (by unfold cartPoint; fun_prop)).mul continuousAt_const
  have hpos : |T|=T := abs_of_nonneg hT.le
  have hneg : |-T|=T := (abs_neg T).trans hpos
  exact ⟨hHor _ hneg,hVert _ hpos,hHor _ hpos,hVert _ hneg⟩

end
end Nuttall.DeficitII
