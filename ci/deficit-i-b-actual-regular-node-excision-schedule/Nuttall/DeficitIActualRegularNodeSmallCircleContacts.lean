import Nuttall.DeficitIActualCutRegularNodeRadialMonotonicity
import Nuttall.DeficitIPhysicalY2TipSplit

namespace Nuttall.DeficitI
open Complex Set Metric TruncatedDeformation
noncomputable section

/-- A regular interior contact has only finitely many contacts with
the whole original physical source on each sufficiently small excision
circle. The height constraint excludes both rays automatically. -/
theorem actual_cut_regular_node_small_circle_finite_source
    {a b c : ℝ} {χ : ℝ → ℝ}
    (hc : c ∈ Ioo (-b) b)
    (hDiff : ∀ y ∈ Ioo (-b) b, DifferentiableAt ℝ χ y)
    (hCont : ContinuousOn (deriv χ) (Ioo (-b) b)) :
    ∃ s > 0, ∀ r ∈ Ioo 0 s,
      (range (physicalMomentPoint a b χ) ∩ sphere (cartPoint (χ c) c) r).Finite := by
  obtain ⟨s,hs,hI,hL,hR⟩ := actual_cut_regular_node_radial_monotonicity hc hDiff hCont
  refine ⟨s,hs,?_⟩
  intro r hr
  let F : ℝ → ℂ := fun y => cartPoint (χ y) y
  let R : ℝ → ℝ := fun y => (χ y-χ c)^2+(y-c)^2
  let L := {y : ℝ | y ∈ Ioo (c-s) c ∧ R y=r^2}
  let U := {y : ℝ | y ∈ Ioo c (c+s) ∧ R y=r^2}
  have hLf : L.Finite := by
    apply Set.Subsingleton.finite
    intro x hx y hy
    exact hL.injOn hx.1 hy.1 (hx.2.trans hy.2.symm)
  have hUf : U.Finite := by
    apply Set.Subsingleton.finite
    intro x hx y hy
    exact hR.injOn hx.1 hy.1 (hx.2.trans hy.2.symm)
  apply ((hLf.image F).union (hUf.image F)).subset
  rintro w ⟨⟨y,rfl⟩,hw⟩
  rw [mem_sphere,dist_eq_norm] at hw
  have hyH := Complex.abs_im_le_norm (physicalMomentPoint a b χ y-cartPoint (χ c) c)
  rw [Complex.sub_im,physicalMomentPoint_im,cartPoint_im,hw] at hyH
  have hy : y ∈ Ioo (c-s) (c+s) := by
    rcases abs_le.mp hyH with ⟨hl,hh⟩
    exact ⟨by linarith [hr.2],by linarith [hr.2]⟩
  have hyn : y ∈ Ioo (-b) b := hI (Ioo_subset_Icc_self hy)
  rw [physicalMomentPoint,if_pos hyn] at hw ⊢
  have hyne : y ≠ c := by
    intro h
    rw [h,sub_self,norm_zero] at hw
    exact hr.1.ne' hw.symm
  have hyR : R y=r^2 := by
    rw [← hw,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      cartPoint_re,cartPoint_re,cartPoint_im,cartPoint_im]
    unfold R
    ring
  rcases lt_or_gt_of_ne hyne with hl|hu
  · exact Or.inl ⟨y,⟨⟨hy.1,hl⟩,hyR⟩,rfl⟩
  · exact Or.inr ⟨y,⟨⟨hu,hy.2⟩,hyR⟩,rfl⟩

/-- At a true vertical attachment the nearby original source is the
literal straight line; each excision circle meets it only at the two
signed height endpoints. -/
theorem actual_vertical_regular_node_small_circle_finite_source
    {a b c : ℝ} {χ : ℝ → ℝ} (hb : 0 < b) (hc : c < -b ∨ b < c) :
    ∃ s > 0, ∀ r ∈ Ioo 0 s,
      (range (physicalMomentPoint a b χ) ∩ sphere (cartPoint a c) r).Finite := by
  let s := if c < -b then -b-c else c-b
  have hs : 0 < s := by
    rcases hc with hc|hc
    · simpa only [s,if_pos hc] using sub_pos.mpr hc
    · have hn : ¬ c < -b := by linarith
      simpa only [s,if_neg hn] using sub_pos.mpr hc
  refine ⟨s,hs,?_⟩
  intro r hr
  apply ((finite_singleton (cartPoint a (c-r))).union
    (finite_singleton (cartPoint a (c+r)))).subset
  rintro w ⟨⟨y,rfl⟩,hw⟩
  rw [mem_sphere,dist_eq_norm] at hw
  have hyH := Complex.abs_im_le_norm (physicalMomentPoint a b χ y-cartPoint a c)
  rw [Complex.sub_im,physicalMomentPoint_im,cartPoint_im,hw] at hyH
  have hn : y ∉ Ioo (-b) b := by
    intro hy
    have hY := abs_le.mp hyH
    by_cases hC : c < -b
    · have hRad : r < -b-c := by simpa only [s,if_pos hC] using hr.2
      linarith [hY.2,hy.1,hRad]
    · have hC' : b < c := hc.resolve_left hC
      have hRad : r < c-b := by simpa only [s,if_neg hC] using hr.2
      linarith [hY.1,hy.2,hRad]
  rw [physicalMomentPoint,if_neg hn] at hw ⊢
  have H : cartPoint a y-cartPoint a c = ((y-c:ℝ):ℂ)*I := by
    simp only [cartPoint,Complex.ofReal_sub]
    ring
  rw [H,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs] at hw
  rcases abs_eq_abs.mp (hw.trans (abs_of_pos hr.1).symm) with h|h
  · exact Or.inr (mem_singleton_iff.mpr (by rw [show y=c+r by linarith]))
  · exact Or.inl (mem_singleton_iff.mpr (by rw [show y=c-r by linarith]))

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_cut_regular_node_small_circle_finite_source
#print axioms Nuttall.DeficitI.actual_vertical_regular_node_small_circle_finite_source
