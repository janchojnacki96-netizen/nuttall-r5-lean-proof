import Nuttall.DeficitICauchyActualStoppedH
import Nuttall.DeficitICauchyEndpointAngularProfile

namespace Nuttall.DeficitI
open Complex Set Filter Metric LensCommonCollar LensEndpointAngles
open scoped Topology
noncomputable section

/-- The actual angular profile is continuous at every positive model
radius, including both blend joins. The zero model value is already
excluded by the slit-plane guard. -/
theorem lensTurnAngleAtSq_continuousAt_pos (ρ c₁ C₁ : ℝ) {t : ℝ} (ht : 0 < t) :
    ContinuousAt (lensTurnAngleAtSq ρ c₁ C₁) t := by
  have hCut : Continuous (lensCutoff ρ C₁) := (lensCutoff_contDiff ρ C₁).continuous
  have hs : ContinuousAt Real.sqrt t := Real.continuous_sqrt.continuousAt
  have hDen : Real.sqrt t ≠ 0 := (Real.sqrt_pos.2 ht).ne'
  have hQuot : ContinuousAt (fun x : ℝ => c₁*ρ/Real.sqrt x) t :=
    continuousAt_const.div hs hDen
  have hArc : ContinuousAt (fun x : ℝ => Real.arcsin (c₁*ρ/Real.sqrt x)) t := by
    exact Real.continuous_arcsin.continuousAt.comp hQuot
  have hC : ContinuousAt (fun x : ℝ => lensCutoff ρ C₁ (Real.sqrt x)) t :=
    hCut.continuousAt.comp hs
  exact continuousAt_const.sub
    (((continuousAt_const.sub hC).mul continuousAt_const).add (hC.mul hArc))

/-- At a strict admitted endpoint the geometric branch is locally fixed away from the actual angular boundaries. -/
theorem d8ActualStoppedOuterLensLabel_eventually_fixed_endpoint
    (E : Bool → CauchyLensEndpointAssemblyData) (Q : Scales) (F : Bool → ℂ → ℂ)
    (tip : Bool) (ρ : ℝ) (χ : ℝ → ℝ) {w : ℂ}
    (hOrder : d8ActualStoppedLensSeam E Q false ≤ d8ActualStoppedLensSeam E Q true)
    (hHeight : if tip then d8ActualStoppedLensSeam E Q true < w.im
      else w.im < d8ActualStoppedLensSeam E Q false)
    (hIn : d8ActualStoppedEndpointChartRegion E Q F tip w)
    (hF : ContinuousAt (F tip) w) (hSlit : F tip w ∈ Complex.slitPlane)
    (hPlus : (F tip w).arg ≠ lensTurnAngleAtSq ρ Q.c₁ Q.C₁ (‖F tip w‖^2))
    (hMinus : (F tip w).arg ≠ -lensTurnAngleAtSq ρ Q.c₁ Q.C₁ (‖F tip w‖^2)) :
    let lab := endpointTwoLipAngularRegion tip (lensTurnAngleAtSq ρ Q.c₁ Q.C₁) (F tip w)
    ∀ᶠ z : ℂ in 𝓝 w, d8ActualStoppedOuterLensLabel E Q ρ F χ z = lab := by
  intro lab
  classical
  let T := lensTurnAngleAtSq ρ Q.c₁ Q.C₁
  have hG : ∀ᶠ z : ℂ in 𝓝 w, d8ActualStoppedEndpointChartRegion E Q F tip z := by
    have h₁ : ∀ᶠ z : ℂ in 𝓝 w, ‖z-(E tip).chart.tip‖ < Q.R :=
      ((continuous_id.sub continuous_const).norm.continuousAt.tendsto).eventually (Iio_mem_nhds hIn.1)
    have h₂ : ∀ᶠ z : ℂ in 𝓝 w, ‖F tip z‖ < Q.S :=
      hF.norm.tendsto.eventually (Iio_mem_nhds hIn.2)
    exact h₁.and h₂
  have hDir : ∀ᶠ z : ℂ in 𝓝 w, if tip then d8ActualStoppedLensSeam E Q true < z.im
      else z.im < d8ActualStoppedLensSeam E Q false := by
    cases tip
    · exact Complex.continuous_im.continuousAt.tendsto.eventually (Iio_mem_nhds hHeight)
    · exact Complex.continuous_im.continuousAt.tendsto.eventually (Ioi_mem_nhds hHeight)
  let A : ℂ → ℝ := fun z => (F tip z).arg
  let B : ℂ → ℝ := fun z => T (‖F tip z‖^2)
  have hA : ContinuousAt A w := (Complex.continuousAt_arg hSlit).comp hF
  have hf₀ : F tip w ≠ 0 := (Complex.mem_slitPlane_iff_arg.mp hSlit).2
  have hP : 0 < ‖F tip w‖^2 := pow_pos (norm_pos_iff.mpr hf₀) 2
  let N : ℂ → ℝ := fun z => ‖F tip z‖^2
  have hN : ContinuousAt N w := hF.norm.pow 2
  have hBT : ContinuousAt T (N w) := lensTurnAngleAtSq_continuousAt_pos ρ Q.c₁ Q.C₁ hP
  have hB' : ContinuousAt (T ∘ N) w := hBT.comp hN
  have hB : ContinuousAt B w := hB'
  let Bneg : ℂ → ℝ := fun z => -B z
  have hNB : ContinuousAt Bneg w := by
    exact ((continuous_neg : Continuous (fun x : ℝ => -x)).continuousAt :
      ContinuousAt (fun x : ℝ => -x) (B w)).comp hB
  have cmp {L R : ℂ → ℝ} (hL : ContinuousAt L w) (hR : ContinuousAt R w) (hN : L w ≠ R w) :
      ∀ᶠ z in 𝓝 w, L z < R z ↔ L w < R w := by
    rcases lt_or_gt_of_ne hN with hh|hh
    · exact ((hL.sub hR).tendsto.eventually (Iio_mem_nhds (sub_neg.mpr hh))).mono
        fun z hz => iff_of_true (sub_neg.mp hz) hh
    · exact ((hR.sub hL).tendsto.eventually (Iio_mem_nhds (sub_neg.mpr hh))).mono
        fun z hz => iff_of_false (not_lt_of_gt (sub_neg.mp hz)) (not_lt_of_gt hh)
  filter_upwards [hG,hDir,cmp hB hA hPlus.symm,cmp hA hNB hMinus]
    with z hZ hzY hUp hDown
  rw [d8ActualStoppedOuterLensLabel_endpoint E Q F ρ χ tip hOrder hzY hZ]
  change (B z < A z ↔ B w < A w) at hUp
  change (A z < Bneg z ↔ A w < Bneg w) at hDown
  have hLab : endpointTwoLipAngularRegion tip T (F tip z) = lab := by
    change (if B z < A z then some tip else if A z < Bneg z then some (!tip) else none) =
      (if B w < A w then some tip else if A w < Bneg w then some (!tip) else none)
    simp only [hUp,hDown]
  exact hLab

/-- An admitted, strictly exterior non-seam endpoint point has an
ordinary fixed raw-bank germ once the two true angular boundaries
have been excluded. This uses the exact actual selector. -/
theorem actual_stopped_H_endpoint_eventually_fixed_raw_bank
    (E : Bool → CauchyLensEndpointAssemblyData) (Q : Scales) (F : Bool → ℂ → ℂ)
    (tip : Bool) (q p : ℕ) (a b u h R lam d ε ρ : ℝ) (χ : ℝ → ℝ)
    (coef : Fin p → ℂ) (ell : ℂ) {w : ℂ}
    (hD : ∀ t : Bool, (E t).ρ < ‖w-(E t).chart.tip‖)
    (hOrder : d8ActualStoppedLensSeam E Q false ≤ d8ActualStoppedLensSeam E Q true)
    (hHeight : if tip then d8ActualStoppedLensSeam E Q true < w.im
      else w.im < d8ActualStoppedLensSeam E Q false)
    (hIn : d8ActualStoppedEndpointChartRegion E Q F tip w)
    (hF : ContinuousAt (F tip) w) (hSlit : F tip w ∈ Complex.slitPlane)
    (hPlus : (F tip w).arg ≠ lensTurnAngleAtSq ρ Q.c₁ Q.C₁ (‖F tip w‖^2))
    (hMinus : (F tip w).arg ≠ -lensTurnAngleAtSq ρ Q.c₁ Q.C₁ (‖F tip w‖^2)) :
    let H := d8ActualStoppedH E Q F q p a b u h R lam d ε ρ χ coef ell
    let raw := d8ActualMellinLipRawRow q p a b u h R lam d ε χ coef ell
    let lab := endpointTwoLipAngularRegion tip (lensTurnAngleAtSq ρ Q.c₁ Q.C₁) (F tip w)
    ∀ᶠ z in 𝓝 w, H z = raw lab z := by
  intro H raw lab
  have hTag := d8ActualStoppedOuterLensLabel_eventually_fixed_endpoint
    E Q F tip ρ χ hOrder hHeight hIn hF hSlit hPlus hMinus
  have hD' (t : Bool) : ∀ᶠ z : ℂ in 𝓝 w, (E t).ρ < ‖z-(E t).chart.tip‖ :=
    ((continuous_id.sub continuous_const).norm.continuousAt.tendsto).eventually (Ioi_mem_nhds (hD t))
  filter_upwards [hTag,hD' false,hD' true] with z hLab h0 h1
  have hOut (t : Bool) : (E t).ρ ≤ ‖z-(E t).chart.tip‖ := by
    cases t
    · exact h0.le
    · exact h1.le
  have hEq := d8ActualStoppedH_outer E Q F q p a b u h R lam d ε ρ χ coef ell hOut
  change H z = raw (d8ActualStoppedOuterLensLabel E Q ρ F χ z) z at hEq
  rw [hEq,hLab]

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.lensTurnAngleAtSq_continuousAt_pos
#print axioms Nuttall.DeficitI.actual_stopped_H_endpoint_eventually_fixed_raw_bank
