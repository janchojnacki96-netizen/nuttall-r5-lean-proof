import Nuttall.DeficitIPhysicalY2RegularCutDetourAnalytic

/-! The physical regular detour needs no global measurable extension
of χ. All kernel measurability is with respect to the actual restricted
interval measure; all graph, contour and integral values are unchanged. -/
namespace Nuttall.DeficitI
open Complex Set Filter MeasureTheory TruncatedDeformation
open scoped Topology Interval
noncomputable section

theorem cauchy_weighted_integral_hasDerivAt_of_ae_gap_of_aemeasurable
    {γ g : ℝ → ℂ} {w₀ : ℂ} {δ : ℝ} {μ : Measure ℝ}
    (hγ : AEMeasurable γ μ) (hg : Integrable g μ) (hδ : 0 < δ)
    (hgap : ∀ᵐ y ∂μ, δ ≤ ‖γ y-w₀‖) :
    HasDerivAt (fun w : ℂ => ∫ y, g y/(γ y-w) ∂μ)
      (∫ y, g y/(γ y-w₀)^2 ∂μ) w₀ := by
  let γ₀ := hγ.mk γ
  have hM : Measurable γ₀ := hγ.measurable_mk
  have he : γ =ᵐ[μ] γ₀ := hγ.ae_eq_mk
  have hgap₀ : ∀ᵐ y ∂μ, δ ≤ ‖γ₀ y-w₀‖ := by
    filter_upwards [hgap,he] with y hy hz
    rw [← hz]
    exact hy
  have hEq : (fun w : ℂ => ∫ y, g y/(γ y-w) ∂μ) =
      (fun w : ℂ => ∫ y, g y/(γ₀ y-w) ∂μ) := by
    funext w
    apply integral_congr_ae
    filter_upwards [he] with y hy
    rw [hy]
  have hEq' : (∫ y, g y/(γ y-w₀)^2 ∂μ) = ∫ y, g y/(γ₀ y-w₀)^2 ∂μ := by
    apply integral_congr_ae
    filter_upwards [he] with y hy
    rw [hy]
  rw [hEq,hEq']
  exact cauchy_weighted_integral_hasDerivAt_of_ae_gap hM hg hδ hgap₀

private theorem aemeasurable_restrict_Ioc_of_continuousOn_Icc
    {l r : ℝ} {γ : ℝ → ℂ} (hγ : ContinuousOn γ (Icc l r)) :
    AEMeasurable γ (volume.restrict (Ioc l r)) := by
  classical
  let γ₀ := (Icc l r).piecewise γ (fun _ => (0:ℂ))
  have hM : Measurable γ₀ := hγ.measurable_piecewise continuousOn_const measurableSet_Icc
  apply hM.aemeasurable.congr
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc : MeasurableSet (Ioc l r))]
    with y hy
  have hI : y∈Icc l r := Ioc_subset_Icc_self hy
  simp [γ₀, Set.piecewise, hI]

private theorem detourInterval_analytic_of_continuity
    {l r : ℝ} {γ g : ℝ → ℂ} {W : Set ℂ} {e : ℝ}
    (hlr : l ≤ r) (hW : IsOpen W) (he : 0 < e)
    (hγ : ContinuousOn γ (Icc l r)) (hg : ContinuousOn g (Icc l r))
    (hsep : ∀ w ∈ W, ∀ y ∈ Icc l r, e ≤ ‖γ y-w‖) :
    AnalyticOnNhd ℂ (fun w => ∫ y in l..r, g y/(γ y-w)) W := by
  have hgi : IntervalIntegrable g volume l r := by
    rw [← uIcc_of_le hlr] at hg
    exact hg.intervalIntegrable
  have hgm : Integrable g (volume.restrict (Ioc l r)) := hgi.1
  have hγm : AEMeasurable γ (volume.restrict (Ioc l r)) :=
    aemeasurable_restrict_Ioc_of_continuousOn_Icc hγ
  have hDiff : DifferentiableOn ℂ (fun w => ∫ y in l..r, g y/(γ y-w)) W := by
    intro w hw
    have hG : ∀ᵐ y ∂(volume.restrict (Ioc l r)), e ≤ ‖γ y-w‖ := by
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with y hy
      exact hsep w hw y ⟨hy.1.le,hy.2⟩
    simp_rw [intervalIntegral.integral_of_le hlr]
    exact (cauchy_weighted_integral_hasDerivAt_of_ae_gap_of_aemeasurable hγm hgm he hG).differentiableAt.differentiableWithinAt
  exact hDiff.analyticOnNhd hW

/-- The literal three-edge replacement for the bounded K row is analytic on
one ordinary neighborhood. No Cauchy trace or singular integral bound is used. -/
theorem physical_regular_cut_detour_analytic_of_local_continuity
    {c η δ : ℝ} {χ χ' : ℝ → ℝ} {F : ℂ → ℂ} {U : Set ℂ}
    (hη : 0 < η) (hδ : 0 < δ)
    (hχ : ContinuousOn χ (Icc (c-η) (c+η)))
    (hχ' : ContinuousOn χ' (Icc (c-η) (c+η)))
    (hSmall : ∀ y ∈ Icc (c-η) (c+η), |χ y-χ c| < δ/4)
    (hF : ContinuousOn F U)
    (hFace : {z : ℂ | z.im ∈ Icc (c-η) (c+η) ∧
      z.re ∈ Icc (χ z.im) (χ z.im+δ)} ⊆ U) :
    let L := c-η
    let R := c+η
    let Q := fun y => χ y+δ
    let T := fun w : ℂ =>
      (2*(Real.pi:ℂ)*I)⁻¹ *
        (graphHorizontal (fun z => F z/(z-w)) L (χ L) (Q L) -
         graphHorizontal (fun z => F z/(z-w)) R (χ R) (Q R) +
         graphUpward (fun z => F z/(z-w)) L R Q χ')
    ∃ V : Set ℂ, IsOpen V ∧ cartPoint (χ c) c ∈ V ∧ AnalyticOnNhd ℂ T V := by
  intro L R Q T
  let w₀ := cartPoint (χ c) c
  obtain ⟨s,hs,hball⟩ :=
    Metric.eventually_nhds_iff_ball.mp (physicalY2_regular_cut_detour_clearance hη hδ hSmall)
  let V := Metric.ball w₀ s
  have hV : IsOpen V := Metric.isOpen_ball
  have hlo : L ≤ R := by dsimp only [L,R]; linarith
  have hH (y : ℝ) (hy : y ∈ Icc L R)
      (hSep : ∀ w ∈ V, ∀ x : ℝ, η/2 ≤ ‖cartPoint x y-w‖) :
      AnalyticOnNhd ℂ (fun w => graphHorizontal (fun z => F z/(z-w)) y (χ y) (Q y)) V := by
    have hPath : Continuous (fun x : ℝ => cartPoint x y) := by unfold cartPoint; fun_prop
    have hFc : ContinuousOn (fun x => F (cartPoint x y)) (Icc (χ y) (Q y)) :=
      hF.comp hPath.continuousOn (fun x hx => hFace (by
        change (cartPoint x y).im ∈ Icc L R ∧
          (cartPoint x y).re ∈ Icc (χ (cartPoint x y).im) (Q (cartPoint x y).im)
        rw [cartPoint_re,cartPoint_im]
        exact ⟨hy,hx⟩))
    have hA : AnalyticOnNhd ℂ
        (fun w => ∫ x in χ y..Q y, F (cartPoint x y)/(cartPoint x y-w)) V :=
      detourInterval_analytic_of_continuity (by dsimp only [Q]; linarith [hδ])
        hV (by positivity : 0 < η/2) hPath.continuousOn hFc (fun w hw x _ => hSep w hw x)
    simpa only [graphHorizontal,cartPoint,mul_comm Complex.I] using hA
  have hBot := hH L ⟨le_rfl,hlo⟩ (fun w hw => (hball w hw).2.2.1)
  have hTop := hH R ⟨hlo,le_rfl⟩ (fun w hw => (hball w hw).2.2.2.1)
  let γ : ℝ → ℂ := fun y => cartPoint (Q y) y
  have hγc : ContinuousOn γ (Icc L R) := by
    have hQ : ContinuousOn Q (Icc L R) := hχ.add continuousOn_const
    change ContinuousOn (fun y : ℝ => (Q y : ℂ) + I * (y : ℂ)) (Icc L R)
    have hi : Continuous (fun y : ℝ => I * (y : ℂ)) :=
      continuous_const.mul Complex.continuous_ofReal
    exact (Complex.continuous_ofReal.comp_continuousOn hQ).add hi.continuousOn
  have hFc : ContinuousOn (fun y => F (γ y)) (Icc L R) := by
    apply hF.comp hγc
    intro y hy
    apply hFace
    change (cartPoint (Q y) y).im ∈ Icc L R ∧
      (cartPoint (Q y) y).re ∈ Icc (χ (cartPoint (Q y) y).im) (χ (cartPoint (Q y) y).im+δ)
    rw [cartPoint_re,cartPoint_im]
    exact ⟨hy, ⟨(lt_add_of_pos_right _ hδ).le, le_rfl⟩⟩
  have hg : ContinuousOn (fun y => ((χ' y:ℂ)+I) * F (γ y)) (Icc L R) :=
    ((Complex.continuous_ofReal.comp_continuousOn hχ').add continuousOn_const).mul hFc
  have hG := detourInterval_analytic_of_continuity hlo hV (by positivity : 0 < δ/2) hγm hg
    (fun w hw y hy => (hball w hw).2.2.2.2 y hy)
  have hUp : AnalyticOnNhd ℂ (fun w => graphUpward (fun z => F z/(z-w)) L R Q χ') V := by
    simpa only [graphUpward,γ,cartPoint,div_eq_mul_inv,mul_assoc,mul_comm Complex.I] using hG
  refine ⟨V,hV,Metric.mem_ball_self hs,?_⟩
  exact analyticOnNhd_const.mul ((hBot.sub hTop).add hUp)


end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.cauchy_weighted_integral_hasDerivAt_of_ae_gap_of_aemeasurable
#print axioms Nuttall.DeficitI.physical_regular_cut_detour_analytic_of_local_continuity
