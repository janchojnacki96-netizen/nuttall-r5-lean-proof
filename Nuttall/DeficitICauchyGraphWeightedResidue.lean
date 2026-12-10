import Nuttall.DeficitICauchyGraphResidue
import Mathlib.Analysis.Complex.RemovableSingularity

/-! Regular local Cauchy continuation through an actual finite path
detour: subtract the holomorphic divided difference and keep the
signed F(w) term of the pole. No a.e. trace is invoked. -/
namespace Nuttall.DeficitI
open Complex Set MeasureTheory
open scoped Interval
noncomputable section

private theorem weighted_path_split
    {a b : ℝ} {w : ℂ} {F : ℂ → ℂ} {Z J : ℝ → ℂ}
    (hJ : ContinuousOn J (uIcc a b))
    (hZ : ContinuousOn Z (uIcc a b))
    (hA : ContinuousOn (fun t => dslope F w (Z t)) (uIcc a b))
    (hOff : ∀ t ∈ uIcc a b, Z t ≠ w) :
    (∫ t in a..b, J t*(F (Z t)/(Z t-w))) =
      (∫ t in a..b, J t*dslope F w (Z t)) +
        F w*(∫ t in a..b, J t*(Z t-w)⁻¹) := by
  have hB : ContinuousOn (fun t => (Z t-w)⁻¹) (uIcc a b) :=
    (hZ.sub continuousOn_const).inv₀ (fun t ht => sub_ne_zero.mpr (hOff t ht))
  have hi : IntervalIntegrable (fun t => J t*dslope F w (Z t)) volume a b :=
    (hJ.mul hA).intervalIntegrable
  have hj : IntervalIntegrable (fun t => J t*(Z t-w)⁻¹) volume a b :=
    (hJ.mul hB).intervalIntegrable
  have he (t : ℝ) (ht : t ∈ uIcc a b) :
      J t*(F (Z t)/(Z t-w)) =
        J t*dslope F w (Z t) + F w*(J t*(Z t-w)⁻¹) := by
    rw [dslope_of_ne _ (hOff t ht),slope_def_field,div_eq_mul_inv,div_eq_mul_inv]
    ring
  rw [intervalIntegral.integral_congr he, intervalIntegral.integral_add hi (hj.const_mul _),
    intervalIntegral.integral_const_mul]

/-- The complete physical four-edge path has exactly the positive
residue 2πi F(w). The graph path on the left is subtracted; in solving
for either original upward path the residual sign is therefore fixed. -/
theorem graphStrip_weighted_residue
    {a b : ℝ} {L R l r l₂ r₂ : ℝ → ℝ} {w : ℂ} {F : ℂ → ℂ} {U : Set ℂ}
    (hlo : a < w.im) (hhi : w.im < b)
    (hLw : L w.im < w.re) (hRw : w.re < R w.im)
    (hDL : ∀ y ∈ Icc a b, HasDerivAt L (l y) y)
    (hDR : ∀ y ∈ Icc a b, HasDerivAt R (r y) y)
    (hl : ContinuousOn l (Icc a b)) (hr : ContinuousOn r (Icc a b))
    (hDl : ∀ y ∈ Ioo a b, HasDerivAt l (l₂ y) y)
    (hDr : ∀ y ∈ Ioo a b, HasDerivAt r (r₂ y) y)
    (hwidth : ∀ y ∈ Icc a b, L y < R y)
    (hU : IsOpen U) (hF : DifferentiableOn ℂ F U)
    (hFace : {z : ℂ | z.im ∈ Icc a b ∧ z.re ∈ Icc (L z.im) (R z.im)} ⊆ U) :
    let f := fun z : ℂ => F z/(z-w)
    graphHorizontal f a (L a) (R a) - graphHorizontal f b (L b) (R b) +
      graphUpward f a b R r - graphUpward f a b L l =
        (2*(Real.pi:ℂ)*I)*F w := by
  intro f
  let Z (x y : ℝ) : ℂ := (x:ℂ)+(y:ℂ)*I
  let A : ℂ → ℂ := dslope F w
  let B : ℂ → ℂ := fun z => (z-w)⁻¹
  have hab : a ≤ b := (hlo.trans hhi).le
  have hw : w ∈ U := hFace ⟨⟨hlo.le,hhi.le⟩,⟨hLw.le,hRw.le⟩⟩
  have hA : DifferentiableOn ℂ A U :=
    (Complex.differentiableOn_dslope (hU.mem_nhds hw)).mpr hF
  have hZr (x y : ℝ) : (Z x y).re = x := by simp [Z,Complex.mul_re]
  have hZi (x y : ℝ) : (Z x y).im = y := by simp [Z,Complex.mul_im]
  have hZU {x y : ℝ} (hy : y ∈ Icc a b) (hx : x ∈ Icc (L y) (R y)) : Z x y ∈ U :=
    hFace (by simpa only [Set.mem_ofPred_eq,hZr,hZi] using And.intro hy hx)
  have hL : ContinuousOn L (Icc a b) :=
    fun y hy => (hDL y hy).continuousAt.continuousWithinAt
  have hR : ContinuousOn R (Icc a b) :=
    fun y hy => (hDR y hy).continuousAt.continuousWithinAt
  have hG0 : graphHorizontal A a (L a) (R a) - graphHorizontal A b (L b) (R b) +
      graphUpward A a b R r - graphUpward A a b L l = 0 :=
    cauchyGraphStrip_physical_boundary_eq_zero A L R l r l₂ r₂ a b hab
      hL hR hl hr (fun y hy => hDL y (Ioo_subset_Icc_self hy))
      (fun y hy => hDR y (Ioo_subset_Icc_self hy)) hDl hDr (hA.continuousOn.mono hFace)
      (fun z hz hzr => hA.differentiableAt (hU.mem_nhds
        (hFace ⟨Ioo_subset_Icc_self hz,Ioo_subset_Icc_self hzr⟩))) hwidth
  have hV (S s : ℝ → ℝ) (hS : ContinuousOn S (Icc a b))
      (hs : ContinuousOn s (Icc a b)) (hBounds : ∀ y ∈ Icc a b, S y ∈ Icc (L y) (R y))
      (hOff : S w.im ≠ w.re) :
      graphUpward f a b S s = graphUpward A a b S s + F w*graphUpward B a b S s := by
    have hZ : ContinuousOn (fun y => Z (S y) y) (uIcc a b) := by
      rw [uIcc_of_le hab]
      unfold Z
      exact (Complex.continuous_ofReal.comp_continuousOn hS).add
        (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)
    have hAc := hA.continuousOn.comp hZ (fun y hy => by
      rw [uIcc_of_le hab] at hy
      exact hZU hy (hBounds y hy))
    have hJ : ContinuousOn (fun y => (s y:ℂ)+I) (uIcc a b) := by
      rw [uIcc_of_le hab]
      exact (Complex.continuous_ofReal.comp_continuousOn hs).add continuousOn_const
    have hn (y : ℝ) : Z (S y) y ≠ w := by
      intro h
      have hi := congrArg Complex.im h
      rw [hZi] at hi
      exact hOff (by simpa only [hZr,hi] using congrArg Complex.re h)
    exact weighted_path_split hJ hZ hAc (fun y _ => hn y)
  have hH (y : ℝ) (hy : y ∈ Icc a b) (hne : y ≠ w.im) :
      graphHorizontal f y (L y) (R y) =
        graphHorizontal A y (L y) (R y) + F w*graphHorizontal B y (L y) (R y) := by
    have hZ : Continuous (fun x => Z x y) := by unfold Z; fun_prop
    have hAc : ContinuousOn (fun x => A (Z x y)) (uIcc (L y) (R y)) :=
      hA.continuousOn.comp hZ.continuousOn (fun x hx => by
        rw [uIcc_of_le (hwidth y hy).le] at hx
        exact hZU hy hx)
    have hn (x : ℝ) : Z x y ≠ w := by
      intro h
      exact hne (by simpa only [hZi] using congrArg Complex.im h)
    have H := weighted_path_split (J := fun _ => 1) continuousOn_const hZ.continuousOn hAc
      (fun x _ => hn x)
    simpa only [graphHorizontal,f,A,B,Z,one_mul] using H
  have hG1 := graphStrip_inv_residue hlo hhi hLw hRw hDL hDR hl hr
  change graphHorizontal B a (L a) (R a) - graphHorizontal B b (L b) (R b) +
      graphUpward B a b R r - graphUpward B a b L l = 2*(Real.pi:ℂ)*I at hG1
  rw [hH a ⟨le_rfl,hab⟩ hlo.ne, hH b ⟨hab,le_rfl⟩ hhi.ne',
    hV R r hR hr (fun y hy => ⟨(hwidth y hy).le,le_rfl⟩) hRw.ne',
    hV L l hL hl (fun y hy => ⟨le_rfl,(hwidth y hy).le⟩) hLw.ne]
  linear_combination hG0 + F w*hG1

/-- Same geometry, but when no pole is in the closed strip the signed
difference is exactly zero, by the already verified finite-face theorem. -/
theorem graphStrip_weighted_no_pole
    {a b : ℝ} {L R l r l₂ r₂ : ℝ → ℝ} {w : ℂ} {F : ℂ → ℂ} {U : Set ℂ}
    (hab : a ≤ b)
    (hDL : ∀ y ∈ Icc a b, HasDerivAt L (l y) y)
    (hDR : ∀ y ∈ Icc a b, HasDerivAt R (r y) y)
    (hl : ContinuousOn l (Icc a b)) (hr : ContinuousOn r (Icc a b))
    (hDl : ∀ y ∈ Ioo a b, HasDerivAt l (l₂ y) y)
    (hDr : ∀ y ∈ Ioo a b, HasDerivAt r (r₂ y) y)
    (hwidth : ∀ y ∈ Icc a b, L y < R y)
    (hU : IsOpen U) (hF : DifferentiableOn ℂ F U)
    (hFace : {z : ℂ | z.im ∈ Icc a b ∧ z.re ∈ Icc (L z.im) (R z.im)} ⊆ U)
    (hw : w ∉ {z : ℂ | z.im ∈ Icc a b ∧ z.re ∈ Icc (L z.im) (R z.im)}) :
    let f := fun z : ℂ => F z/(z-w)
    graphHorizontal f a (L a) (R a) - graphHorizontal f b (L b) (R b) +
      graphUpward f a b R r - graphUpward f a b L l = 0 := by
  intro f
  have hL : ContinuousOn L (Icc a b) :=
    fun y hy => (hDL y hy).continuousAt.continuousWithinAt
  have hR : ContinuousOn R (Icc a b) :=
    fun y hy => (hDR y hy).continuousAt.continuousWithinAt
  have hne {z : ℂ}
      (hz : z ∈ {z : ℂ | z.im ∈ Icc a b ∧ z.re ∈ Icc (L z.im) (R z.im)}) :
      z-w ≠ 0 := fun he => hw ((sub_eq_zero.mp he) ▸ hz)
  apply cauchyGraphStrip_physical_boundary_eq_zero f L R l r l₂ r₂ a b hab
    hL hR hl hr (fun y hy => hDL y (Ioo_subset_Icc_self hy))
    (fun y hy => hDR y (Ioo_subset_Icc_self hy)) hDl hDr _ _ hwidth
  · exact (hF.continuousOn.mono hFace).div (continuous_id.continuousOn.sub continuousOn_const)
      (fun _ hz => hne hz)
  · intro z hz hz'
    have H : z ∈ {z : ℂ | z.im ∈ Icc a b ∧ z.re ∈ Icc (L z.im) (R z.im)} :=
      ⟨Ioo_subset_Icc_self hz,Ioo_subset_Icc_self hz'⟩
    exact (hF.differentiableAt (hU.mem_nhds (hFace H))).div
      (differentiableAt_id.sub_const w) (hne H)

/-- Upward left-bank normalized Cauchy transform has two analytic
continuations to a regular neighborhood avoiding the detoured path.
The supplied detour analyticity is the ordinary existing off-source
theorem, not a boundary a.e. assumption. Both equalities are pointwise. -/
theorem graphStrip_regular_bank_extensions
    {a b : ℝ} {L R l r l₂ r₂ : ℝ → ℝ} {F : ℂ → ℂ} {U V : Set ℂ}
    (hab : a ≤ b)
    (hDL : ∀ y ∈ Icc a b, HasDerivAt L (l y) y)
    (hDR : ∀ y ∈ Icc a b, HasDerivAt R (r y) y)
    (hl : ContinuousOn l (Icc a b)) (hr : ContinuousOn r (Icc a b))
    (hDl : ∀ y ∈ Ioo a b, HasDerivAt l (l₂ y) y)
    (hDr : ∀ y ∈ Ioo a b, HasDerivAt r (r₂ y) y)
    (hwidth : ∀ y ∈ Icc a b, L y < R y)
    (hU : IsOpen U) (hF : AnalyticOnNhd ℂ F U)
    (hFace : {z : ℂ | z.im ∈ Icc a b ∧ z.re ∈ Icc (L z.im) (R z.im)} ⊆ U)
    (hVU : V ⊆ U) :
    let kernel (w z : ℂ) := F z/(z-w)
    let Y (w : ℂ) := (2*(Real.pi:ℂ)*I)⁻¹ * graphUpward (kernel w) a b L l
    let T (w : ℂ) := (2*(Real.pi:ℂ)*I)⁻¹ *
      (graphHorizontal (kernel w) a (L a) (R a) -
        graphHorizontal (kernel w) b (L b) (R b) + graphUpward (kernel w) a b R r)
    AnalyticOnNhd ℂ T V →
    AnalyticOnNhd ℂ T V ∧ AnalyticOnNhd ℂ (fun w => T w-F w) V ∧
    (∀ w ∈ V, w.re < L w.im → Y w = T w) ∧
    (∀ w ∈ V, a < w.im → w.im < b → L w.im < w.re → w.re < R w.im →
      Y w = T w-F w) := by
  intro kernel Y T hT
  refine ⟨hT,hT.sub (hF.mono hVU),?_,?_⟩
  · intro w _ hwl
    have hw : w ∉ {z : ℂ | z.im ∈ Icc a b ∧ z.re ∈ Icc (L z.im) (R z.im)} :=
      fun hw => (not_le_of_gt hwl) hw.2.1
    have H := graphStrip_weighted_no_pole hab hDL hDR hl hr hDl hDr hwidth hU
      hF.differentiableOn hFace hw
    have H' := congrArg ((2*(Real.pi:ℂ)*I)⁻¹ * ·) H
    dsimp only [kernel,Y,T] at *
    rw [mul_sub,mul_zero,sub_eq_zero] at H'
    exact H'.symm
  · intro w _ hlo hhi hlw hwr
    have H := graphStrip_weighted_residue hlo hhi hlw hwr hDL hDR hl hr hDl hDr
      hwidth hU hF.differentiableOn hFace
    have H' := congrArg ((2*(Real.pi:ℂ)*I)⁻¹ * ·) H
    have hn : 2*(Real.pi:ℂ)*I ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
    dsimp only [kernel,Y,T] at *
    rw [mul_sub,← mul_assoc _ _ (F w),inv_mul_cancel₀ hn,one_mul] at H'
    linear_combination -H'

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.graphStrip_weighted_residue

#print axioms Nuttall.DeficitI.graphStrip_weighted_no_pole
#print axioms Nuttall.DeficitI.graphStrip_regular_bank_extensions
