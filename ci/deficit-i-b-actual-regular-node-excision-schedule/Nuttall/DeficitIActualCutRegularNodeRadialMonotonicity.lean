import Nuttall.DeficitIPhysicalMomentSourceGeometry
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.MeanValue

namespace Nuttall.DeficitI
open Complex Set Metric Filter TruncatedDeformation
open scoped Topology
noncomputable section

/-- At an actual regular K point each one-sided height segment
crosses a sufficiently small excision circle at most once. The
squared physical radius is strictly monotone away from the node on
either bank, even if the tangent happens to be horizontal in x(y). -/
theorem actual_cut_regular_node_radial_monotonicity
    {b c : ℝ} {χ : ℝ → ℝ}
    (hc : c ∈ Ioo (-b) b)
    (hDiff : ∀ y ∈ Ioo (-b) b, DifferentiableAt ℝ χ y)
    (hCont : ContinuousOn (deriv χ) (Ioo (-b) b)) :
    let R := fun y : ℝ => (χ y-χ c)^2+(y-c)^2
    ∃ s > 0, Icc (c-s) (c+s) ⊆ Ioo (-b) b ∧
      StrictAntiOn R (Ioo (c-s) c) ∧ StrictMonoOn R (Ioo c (c+s)) := by
  intro R
  let A := fun y : ℝ => 1+((χ y-χ c)/(y-c))*deriv χ y
  have hSlope : Tendsto (fun y : ℝ => (χ y-χ c)/(y-c)) (𝓝[≠] c) (𝓝 (deriv χ c)) := by
    rw [← slope_fun_def_field]
    exact (hDiff c hc).hasDerivAt.tendsto_slope
  have hDerivCont : ContinuousAt (deriv χ) c :=
    (hCont c hc).continuousAt (Ioo_mem_nhds hc.1 hc.2)
  have hDeriv : Tendsto (deriv χ) (𝓝[≠] c) (𝓝 (deriv χ c)) :=
    hDerivCont.tendsto.mono_left nhdsWithin_le_nhds
  have hAt : Tendsto A (𝓝[≠] c) (𝓝 (1+(deriv χ c)*(deriv χ c))) :=
    tendsto_const_nhds.add (hSlope.mul hDeriv)
  have hPos : ∀ᶠ y in 𝓝[≠] c, 0 < A y :=
    hAt.eventually (Ioi_mem_nhds (by nlinarith [sq_nonneg (deriv χ c)]))
  have hPos' : ∀ᶠ y in 𝓝 c, y ∈ ({c}ᶜ : Set ℝ) → 0 < A y :=
    eventually_nhdsWithin_iff.mp hPos
  obtain ⟨t,ht,hball⟩ := Metric.eventually_nhds_iff_ball.mp hPos'
  let s := min (t/2) (min (c+b) (b-c)/2)
  have hs : 0 < s := lt_min (by positivity)
    (div_pos (lt_min (by linarith [hc.1]) (by linarith [hc.2])) (by norm_num))
  have hst : s < t := (min_le_left _ _).trans_lt (by linarith)
  have hsl : s ≤ (c+b)/2 :=
    (min_le_right _ _).trans (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
  have hsr : s ≤ (b-c)/2 :=
    (min_le_right _ _).trans (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
  have hIcc : Icc (c-s) (c+s) ⊆ Ioo (-b) b := by
    intro y hy
    exact ⟨by linarith [hc.1,hy.1],by linarith [hc.2,hy.2]⟩
  have hSign (y : ℝ) (hy : y ∈ Icc (c-s) (c+s)) (hne : y ≠ c) :
      0 < A y := by
    apply hball y
    · rw [mem_ball,Real.dist_eq]
      exact (abs_le.mpr ⟨by linarith [hy.1],by linarith [hy.2]⟩).trans_lt hst
    · exact hne
  have hAtR (y : ℝ) (hy : y ∈ Icc (c-s) (c+s)) :
      HasDerivAt R (2*(χ y-χ c)*deriv χ y+2*(y-c)) y := by
    have hχ := ((hDiff y (hIcc hy)).hasDerivAt.sub_const (χ c)).pow 2
    have hY := ((hasDerivAt_id y).sub_const c).pow 2
    convert hχ.add hY using 1
    · funext z
      rfl
    · simp only [id_eq]
      ring
  have heq (y : ℝ) (hy : y ∈ Icc (c-s) (c+s)) (hne : y ≠ c) :
      deriv R y = 2*(y-c)*A y := by
    rw [(hAtR y hy).deriv]
    dsimp only [A]
    field_simp [sub_ne_zero.mpr hne]
    ring
  have hLeft : Ioo (c-s) c ⊆ Icc (c-s) (c+s) := by
    intro y hy
    exact ⟨hy.1.le,by linarith [hy.2]⟩
  have hRight : Ioo c (c+s) ⊆ Icc (c-s) (c+s) := by
    intro y hy
    exact ⟨by linarith [hy.1],hy.2.le⟩
  refine ⟨s,hs,hIcc,?_,?_⟩
  · apply strictAntiOn_of_deriv_neg (convex_Ioo _ _)
    · exact fun y hy => (hAtR y (hLeft hy)).continuousAt.continuousWithinAt
    · intro y hy
      rw [interior_Ioo] at hy
      rw [heq y (hLeft hy) hy.2.ne]
      exact mul_neg_of_neg_of_pos (by linarith [hy.2]) (hSign y (hLeft hy) hy.2.ne)
  · apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    · exact fun y hy => (hAtR y (hRight hy)).continuousAt.continuousWithinAt
    · intro y hy
      rw [interior_Ioo] at hy
      rw [heq y (hRight hy) hy.1.ne']
      exact mul_pos (by linarith [hy.1]) (hSign y (hRight hy) hy.1.ne')

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_cut_regular_node_radial_monotonicity
