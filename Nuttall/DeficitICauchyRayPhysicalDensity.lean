import Nuttall.DeficitICauchyRayUniformFarField
import Mathlib.Analysis.Complex.Liouville
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Part I, §§4, 7: restriction of a holomorphic density to a physical
vertical ray. A fixed positive disk radius, not the distance of the
Cauchy target from the bank, controls the derivative. -/
namespace Nuttall.DeficitI

open Complex MeasureTheory Set Metric
open scoped Topology RealInnerProductSpace

noncomputable section

/-- The factor κ is the oriented unit tangent, independent of whether the
arclength parameter traverses the ray with or against its orientation. -/
def cauchyRayPhysicalDensity (o : ℂ) (σ : ℝ) (κ : ℂ) (F : ℂ → ℂ) (s : ℝ) : ℂ :=
  κ * F (cauchySeparatedLine o ((σ : ℂ) * I) s)

set_option backward.isDefEq.respectTransparency false in
/-- Complex Cauchy estimate and exact real derivative of the oriented
density at the center of a disk of fixed radius. -/
theorem cauchyRayPhysicalDensity_hasDerivAt_of_disk
    {o κ : ℂ} {σ r s B : ℝ} {F : ℂ → ℂ}
    (hσ : σ = 1 ∨ σ = -1) (hr : 0 < r)
    (hF : AnalyticOnNhd ℂ F (closedBall (cauchySeparatedLine o ((σ : ℂ)*I) s) r))
    (hB : ∀ z ∈ sphere (cauchySeparatedLine o ((σ : ℂ)*I) s) r, ‖F z‖ ≤ B) :
    let z := cauchySeparatedLine o ((σ : ℂ)*I) s
    HasDerivAt (cauchyRayPhysicalDensity o σ κ F) (κ*(deriv F z*((σ : ℂ)*I))) s ∧
    ‖κ*(deriv F z*((σ : ℂ)*I))‖ ≤ ‖κ‖*(B/r) := by
  let z := cauchySeparatedLine o ((σ : ℂ)*I) s
  have hd : HasDerivAt F (deriv F z) z :=
    (hF z (mem_closedBall_self hr.le)).differentiableAt.hasDerivAt
  have hline : HasDerivAt (fun x : ℂ => o+x*((σ : ℂ)*I)) ((σ : ℂ)*I) (s:ℂ) := by
    have H := (hasDerivAt_id' (s:ℂ)).mul_const ((σ : ℂ)*I)
    simpa only [one_mul] using H.const_add o
  refine ⟨?_, ?_⟩
  · have H := ((hd.comp (s:ℂ) hline).const_mul κ).comp_ofReal
    change HasDerivAt (fun t : ℝ => κ * F (o+(t:ℂ)*((σ:ℂ)*I)))
      (κ*(deriv F z*((σ:ℂ)*I))) s
    exact H
  ·
    have hc := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 1 hr
      (hF.differentiableOn.diffContOnCl_ball subset_rfl) hB
    have hd' : ‖deriv F z‖ ≤ B/r := by simpa [z, iteratedDeriv_one] using hc
    have hσ' : ‖((σ : ℂ)*I)‖ = 1 := by rcases hσ with h|h <;> simp [h]
    rw [norm_mul, norm_mul, hσ', mul_one]
    exact mul_le_mul_of_nonneg_left hd' (norm_nonneg κ)

/-- A fixed-disk O(s⁻²) bound on a holomorphic density gives all of the
whole-ray hypotheses, including L¹ near the actual finite endpoint.
The input bound is on the physical density before orientation. -/
theorem cauchyRayPhysicalDensity_farFieldData_of_disks
    {o κ : ℂ} {σ r T A : ℝ} {F : ℂ → ℂ}
    (hσ : σ = 1 ∨ σ = -1) (hr : 0 < r) (hT : 1 ≤ T) (hA : 0 ≤ A)
    (hFc : ContinuousOn (fun s : ℝ => F (cauchySeparatedLine o ((σ : ℂ)*I) s)) (Ici 0))
    (hF : ∀ s > T, AnalyticOnNhd ℂ F
      (closedBall (cauchySeparatedLine o ((σ : ℂ)*I) s) r))
    (hA' : ∀ s > T, ∀ z ∈ closedBall (cauchySeparatedLine o ((σ : ℂ)*I) s) r,
      ‖F z‖ ≤ A/s^2) :
    CauchyRayFarFieldData (cauchyRayPhysicalDensity o σ κ F)
      (fun s => κ*(deriv F (cauchySeparatedLine o ((σ : ℂ)*I) s)*((σ : ℂ)*I)))
      T (‖κ‖*max A (A/r)) := by
  let g := cauchyRayPhysicalDensity o σ κ F
  let C := ‖κ‖*max A (A/r)
  have hc : ContinuousOn g (Ici 0) := continuousOn_const.mul hFc
  have hC : 0 ≤ C := mul_nonneg (norm_nonneg _) (hA.trans (le_max_left _ _))
  have hvalue (s : ℝ) (hs : T < s) : ‖g s‖ ≤ C/s^2 := by
    change ‖κ * F (cauchySeparatedLine o ((σ : ℂ)*I) s)‖ ≤ C/s^2
    rw [norm_mul]
    calc
      _ ≤ ‖κ‖*(A/s^2) := mul_le_mul_of_nonneg_left
        (hA' s hs _ (mem_closedBall_self hr.le)) (norm_nonneg _)
      _ = (‖κ‖*A)/s^2 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg _)) (sq_nonneg _)
  have htpos : 0 < T := by linarith
  have hsmall : IntegrableOn g (Icc 0 T) volume :=
    (hc.mono (fun _ hx => hx.1)).integrableOn_Icc
  have htailbound : IntegrableOn (fun s : ℝ => C/s^2) (Ioi T) volume := by
    have H : IntegrableOn (fun s : ℝ => C*s^(-2:ℝ)) (Ioi T) volume :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) htpos).const_mul C
    refine H.congr_fun ?_ measurableSet_Ioi
    intro s hs
    change C*s^(-2:ℝ) = C/s^2
    rw [show (-2:ℝ) = -(2:ℝ) by norm_num,
      Real.rpow_neg (htpos.trans (mem_Ioi.mp hs)).le, Real.rpow_two,div_eq_mul_inv]
  have htailc : ContinuousOn g (Ioi T) := hc.mono (fun _ hx => (htpos.trans (mem_Ioi.mp hx)).le)
  have htail : IntegrableOn g (Ioi T) volume := by
    refine htailbound.mono' (htailc.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := T))] with s hs
    exact hvalue s (mem_Ioi.mp hs)
  have hl1 : IntegrableOn g (Ioi 0) volume := by
    apply (integrableOn_union.mpr ⟨hsmall, htail⟩).mono_set
    intro t ht
    rcases le_or_gt t T with htT | htT
    · exact Or.inl ⟨(mem_Ioi.mp ht).le, htT⟩
    · exact Or.inr htT
  refine ⟨by linarith,hC,hl1,?_,hvalue,?_⟩
  · intro s hs
    exact (cauchyRayPhysicalDensity_hasDerivAt_of_disk (κ := κ) hσ hr (hF s hs)
      (fun z hz => hA' s hs z (sphere_subset_closedBall hz))).1
  · intro s hs
    calc
      _ ≤ ‖κ‖*((A/s^2)/r) := (cauchyRayPhysicalDensity_hasDerivAt_of_disk (κ := κ) hσ hr
        (hF s hs) (fun z hz => hA' s hs z (sphere_subset_closedBall hz))).2
      _ = (‖κ‖*(A/r))/s^2 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg _)) (sq_nonneg _)

/-- Control both vertical directions with the same strip width. The
closed disks used for the Cauchy estimate remain in this actual strip. -/
theorem cauchyRayPhysicalDensity_farFieldData_of_strip
    {o κ : ℂ} {σ r A : ℝ} {F : ℂ → ℂ}
    (hσ : σ = 1 ∨ σ = -1) (hr : 0 < r) (hA : 0 ≤ A)
    (hF : AnalyticOnNhd ℂ F {z : ℂ | |z.re-o.re| ≤ r})
    (hA' : ∀ z : ℂ, |z.re-o.re| ≤ r → 1 ≤ |z.im| → ‖F z‖ ≤ A/|z.im|^2) :
    CauchyRayFarFieldData (cauchyRayPhysicalDensity o σ κ F)
      (fun s => κ*(deriv F (cauchySeparatedLine o ((σ : ℂ)*I) s)*((σ : ℂ)*I)))
      (2*(|o.im|+r+1)) (‖κ‖*max (4*A) ((4*A)/r)) := by
  let γ := cauchySeparatedLine o ((σ : ℂ)*I)
  have he (s : ℝ) : (γ s).re = o.re ∧ (γ s).im = o.im + σ*s := by
    constructor <;> simp [γ, cauchySeparatedLine, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im]; ring
  have hm (s : ℝ) : γ s ∈ {z : ℂ | |z.re-o.re| ≤ r} := by
    simp [ (he s).1, hr.le]
  have hγ : Continuous γ := by unfold γ cauchySeparatedLine; fun_prop
  have hFc : ContinuousOn (fun s : ℝ => F (γ s)) (Ici 0) :=
    hF.continuousOn.comp hγ.continuousOn (fun s _ => hm s)
  have hsub (s : ℝ) : closedBall (γ s) r ⊆ {z : ℂ | |z.re-o.re| ≤ r} := by
    intro z hz
    have H := Complex.abs_re_le_norm (z-γ s)
    rw [Complex.sub_re,(he s).1] at H
    exact H.trans (by simpa only [dist_eq_norm] using mem_closedBall.mp hz)
  have hT : 1 ≤ 2*(|o.im|+r+1) := by linarith [abs_nonneg o.im]
  apply cauchyRayPhysicalDensity_farFieldData_of_disks
    hσ hr hT (by positivity) hFc (fun s _ => hF.mono (hsub s))
  intro s hs z hz
  have hspos : 0 < s := by linarith only [hs,hT]
  have habs : |σ*s| = s := by
    rcases hσ with h|h <;> simp [h, abs_of_pos hspos]
  have he' : σ*s = z.im - o.im + ((γ s).im-z.im) := by rw [(he s).2]; ring
  have htr := abs_add_le (z.im-o.im) ((γ s).im-z.im)
  rw [← he',habs] at htr
  have htr' : |z.im-o.im| ≤ |z.im|+|o.im| := by
    simpa only [sub_eq_add_neg, abs_neg] using abs_add_le z.im (-o.im)
  have hdist : |(z-γ s).im| ≤ r :=
    (Complex.abs_im_le_norm (z-γ s)).trans (by simpa only [dist_eq_norm] using mem_closedBall.mp hz)
  rw [Complex.sub_im,abs_sub_comm] at hdist
  have hIm : s/2 ≤ |z.im| := by linarith only [hs,htr,htr',hdist]
  have h1 : 1 ≤ |z.im| := by linarith [abs_nonneg o.im]
  refine (hA' z (hsub s hz) h1).trans ?_
  have hsp : 0 < s/2 := by linarith only [hs,hT]
  calc
    _ ≤ A/(s/2)^2 :=
      div_le_div_of_nonneg_left hA (by positivity) (pow_le_pow_left₀ hsp.le hIm 2)
    _ = _ := by ring

/-- Plug the disk certificate into the true whole-ray estimate (both
banks, with no minimum source-to-target distance in the constant). -/
theorem cauchyRayPhysicalDensity_farField_of_disks
    {o κ w : ℂ} {σ r T A : ℝ} {F : ℂ → ℂ}
    (hσ : σ = 1 ∨ σ = -1) (hr : 0 < r) (hT : 1 ≤ T) (hA : 0 ≤ A)
    (hFc : ContinuousOn (fun s : ℝ => F (cauchySeparatedLine o ((σ : ℂ)*I) s)) (Ici 0))
    (hF : ∀ s > T, AnalyticOnNhd ℂ F
      (closedBall (cauchySeparatedLine o ((σ : ℂ)*I) s) r))
    (hA' : ∀ s > T, ∀ z ∈ closedBall (cauchySeparatedLine o ((σ : ℂ)*I) s) r,
      ‖F z‖ ≤ A/s^2)
    (hw : 2*‖o‖+4*(T+1) ≤ ‖w‖)
    (hoff : w ∉ (cauchySeparatedLine o ((σ : ℂ)*I)) '' Ici 0) :
    ‖cauchySourceTransform cauchyRayMeasure (cauchySeparatedLine o ((σ : ℂ)*I))
      (cauchyRayPhysicalDensity o σ κ F) w‖ ≤
      (8*(∫ s in Ioi 0, ‖cauchyRayPhysicalDensity o σ κ F s‖)+
        (24+4*Real.pi)*(‖κ‖*max A (A/r)))/‖w‖ := by
  exact cauchySourceTransform_verticalRay_farField_absolute
    (cauchyRayPhysicalDensity_farFieldData_of_disks hσ hr hT hA hFc hF hA') hσ hw hoff

end
end Nuttall.DeficitI
