import Nuttall.DeficitICauchyActualStoppedH
import Nuttall.DeficitIMellinActualOuterLipHContinuity
import Nuttall.DeficitICauchyFiniteFaceFlux
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Normed.Group.Bounded

namespace Nuttall.DeficitI
open Complex Filter Set Metric MeasureTheory HomogeneousRow TruncatedDeformation CurvedRoot
open PhysicalCutClearance OuterLog SzegoLocalTubeBound LensCommonCollar LensEndpointAngles
open scoped Topology Matrix Interval
noncomputable section

set_option maxHeartbeats 3500000 in
/-- At a fixed exterior event slice in one literal endpoint chart, the
actual stopped H has a common full horizontal flux limit. It is not
necessary to select a particular root shape (min/max/through), and
several physical crossings may have the same height. Finite angular
contacts are discarded only in the one-dimensional Lebesgue measure.
This is an exterior regular-box leaf; tips, circles and original K
contacts are not being claimed analytic here. -/
theorem actual_stopped_H_endpoint_chart_horizontal_event_common_flux
    {q p : ℕ} (hq : 0<q) (τ : ℝ) (hX : 0<Real.pi*Real.exp (4*τ)) (coef : Fin p→ℂ)
    {a b u h R lam dTube Xr δ Kmax ρ M L η B Gcap : ℝ} {χ : ℝ→ℝ}
    {U V W K : Set ℂ}
    (hu : 0<u) (hh : 0<h) (hb : 0<b) (hρ : 0≤ρ)
    (ha : a=u-h) (hb₂ : b^2=4*u*h) (hqdeg : (q:ℝ)*lam=(p:ℝ))
    (HT : PhysicalCutTubeClearance a δ Kmax dTube ρ M 128 (curvedCut b χ))
    (HS : SzegoLocalTubeData a b Xr L η B Gcap χ (deriv χ) (weightLog dTube) U V W)
    (E : Bool → CauchyLensEndpointAssemblyData) (Q : Scales) (F : Bool → ℂ → ℂ)
    (tip : Bool) (ell w : ℂ) (xL xR y₀ : ℝ)
    (hK : IsCompact K) (hw : w∉K)
    (hKoff : ∀ z∈K, z∉range (physicalMomentPoint a b χ))
    (hOrder : d8ActualStoppedLensSeam E Q false ≤ d8ActualStoppedLensSeam E Q true)
    (hKguards : ∀ z∈K,
      (∀ t : Bool, (E t).ρ ≤ ‖z-(E t).chart.tip‖) ∧
      (if tip then d8ActualStoppedLensSeam E Q true < z.im
              else z.im < d8ActualStoppedLensSeam E Q false) ∧
      d8ActualStoppedEndpointChartRegion E Q F tip z)
    (hFit : ∀ᶠ y : ℝ in 𝓝 y₀, ∀ x∈uIoc xL xR, (x:ℂ)+(y:ℂ)*I∈K)
    {N : Set ℝ} (hN : N.Finite) :
    let θ := lensTurnAngleAtSq ρ Q.c₁ Q.C₁
    let g := fun z : ℂ => (F tip z).arg
    let c := fun z : ℂ => θ (‖F tip z‖^2)
    let P := fun y x : ℝ => (x:ℂ)+(y:ℂ)*I
    let ε := (mellinW q (Real.pi*Real.exp (4*τ)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let H := d8ActualStoppedH E Q F q p a b u h R lam d ε ρ χ coef ell
    let J := fun (k : Fin 2) (z : ℂ) => (H z).ofLp k/(z-w)
    (∀ x∈uIoc xL xR, x∉N →
      ContinuousAt g (P y₀ x) ∧ ContinuousAt c (P y₀ x) ∧
      g (P y₀ x) ≠ c (P y₀ x) ∧ g (P y₀ x) ≠ -c (P y₀ x)) →
    dTube=d → 128≤d*a → (∀ z∈K, 128≤d*z.re) →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial coef)
      (scaledMellinWeight q τ d)) →
    ContinuousOn g K → ContinuousOn c K →
    ∀ k : Fin 2,
      Tendsto (fun y => graphHorizontal (J k) y xL xR) (𝓝 y₀)
        (𝓝 (graphHorizontal (J k) y₀ xL xR)) := by
  intro θ g c P ε d H J hStrict hdEq hA hClear hInt hgK hcK k
  classical
  let Rw : Option Bool → ℂ → ℂ := fun tag z =>
    (physicalMellinLensRow tag q p a b u h R lam d ε χ coef ell z ᵥ*
      physicalMellinOuterModelInv a b d χ z) k/(z-w)
  let lab : ℂ → Option Bool := fun z => endpointTwoLipAngularRegion tip θ (F tip z)
  have hJ (z : ℂ) (hz : z∈K) : J k z=Rw (lab z) z := by
    rcases hKguards z hz with ⟨hD,hY,hC⟩
    change (d8ActualStoppedH E Q F q p a b u h R lam d ε ρ χ coef ell z).ofLp k/(z-w) = _
    rw [d8ActualStoppedH_outer E Q F q p a b u h R lam d ε ρ χ coef ell hD,
      d8ActualStoppedOuterLensLabel_endpoint E Q F ρ χ tip hOrder hY hC] <;> rfl
  have hRw (tag : Option Bool) : ContinuousOn (Rw tag) K := by
    have hBranch : ContinuousOn (fun z : ℂ =>
        (physicalMellinLensRow tag q p a b u h R lam d ε χ coef ell z ᵥ*
          physicalMellinOuterModelInv a b d χ z) k) K := by
      intro z hz
      have hEnds := And.intro HS.graph.left_end HS.graph.right_end
      have hRight (s : ℝ) (hs : s∈Ioo (-b) b) : a<χ s := (HS.graph.graph_value s hs).1
      have hCut : z∉curvedCut b χ := by
        intro he
        apply hKoff z hz
        rw [physicalMomentPoint_range_eq hEnds]
        exact Or.inl he
      have hc := actual_mellin_outer_lip_fixed_label_H_continuousAt (R:=R) hq coef τ hX ell tag
        hu hh hb hρ ha hb₂ hqdeg HS.graph.graph_cont hEnds hRight hCut (hKoff z hz)
        HT HS hdEq hA (hClear z hz) hInt
      exact ((continuous_apply k).continuousAt.comp hc).continuousWithinAt
    exact hBranch.div (continuous_id.continuousOn.sub continuousOn_const)
      (fun z hz => sub_ne_zero.mpr (fun he => hw (he ▸ hz)))
  obtain ⟨C₀,hC₀⟩ := hK.exists_bound_of_continuousOn (hRw none)
  obtain ⟨C₁,hC₁⟩ := hK.exists_bound_of_continuousOn (hRw (some true))
  obtain ⟨C₂,hC₂⟩ := hK.exists_bound_of_continuousOn (hRw (some false))
  let C := max C₀ (max C₁ C₂)
  have hCap (tag : Option Bool) (z : ℂ) (hz : z∈K) : ‖Rw tag z‖≤C := by
    cases tag with
    | none => exact (hC₀ z hz).trans (le_max_left _ _)
    | some side =>
      cases side
      · exact (hC₂ z hz).trans ((le_max_right _ _).trans (le_max_right _ _))
      · exact (hC₁ z hz).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hLab (z : ℂ) (hg : ContinuousAt g z) (hc : ContinuousAt c z)
      (h₁ : g z≠c z) (h₂ : g z≠-c z) :
      lab =ᶠ[𝓝 z] fun _ => lab z := by
    have hh (A B : ℂ → ℝ) (hA : ContinuousAt A z) (hB : ContinuousAt B z)
        (hN : A z≠B z) : ∀ᶠ v in 𝓝 z, (A v<B v ↔ A z<B z) := by
      rcases lt_or_gt_of_ne hN with hlt|hgt
      · have hev := (hA.sub hB).tendsto.eventually (Iio_mem_nhds (sub_neg.mpr hlt))
        exact hev.mono (fun v hv => iff_of_true (sub_neg.mp hv) hlt)
      · have hev := (hB.sub hA).tendsto.eventually (Iio_mem_nhds (sub_neg.mpr hgt))
        exact hev.mono (fun v hv => iff_of_false (not_lt_of_gt (sub_neg.mp hv)) (not_lt_of_gt hgt))
    have hn : ContinuousAt (fun x : ℝ => -x) (c z) := continuous_neg.continuousAt
    have hcn : ContinuousAt (fun v : ℂ => -c v) z := ContinuousAt.comp (f := c) hn hc
    filter_upwards [hh c g hc hg h₁.symm,hh g (fun v => -c v) hg hcn h₂] with v hv₁ hv₂
    change (if c v<g v then some tip else if g v < -c v then some (!tip) else none) =
      (if c z<g z then some tip else if g z < -c z then some (!tip) else none)
    simp only [hv₁,hv₂]
  have hMeas : ∀ᶠ y in 𝓝 y₀,
      AEStronglyMeasurable (fun x => J k (P y x)) (volume.restrict (uIoc xL xR)) := by
    filter_upwards [hFit] with y hy
    let A := uIoc xL xR
    have hp : Continuous (P y) := by unfold P; fun_prop
    have hgc : Continuous (fun x : A => g (P y x)) :=
      continuousOn_iff_continuous_restrict.mp (hgK.comp hp.continuousOn hy)
    have hcc : Continuous (fun x : A => c (P y x)) :=
      continuousOn_iff_continuous_restrict.mp (hcK.comp hp.continuousOn hy)
    have hM (r : Option Bool) : Measurable (fun x : A => Rw r (P y x)) :=
      (continuousOn_iff_continuous_restrict.mp ((hRw r).comp hp.continuousOn hy)).measurable
    have huSet : MeasurableSet {x : A | c (P y x)<g (P y x)} :=
      measurableSet_lt hcc.measurable hgc.measurable
    have hlSet : MeasurableSet {x : A | g (P y x)< -c (P y x)} :=
      measurableSet_lt hgc.measurable hcc.neg.measurable
    have hM' : Measurable (fun x : A =>
        if c (P y x)<g (P y x) then Rw (some tip) (P y x)
        else if g (P y x)< -c (P y x) then Rw (some (!tip)) (P y x)
        else Rw none (P y x)) :=
      Measurable.ite huSet (hM _) (Measurable.ite hlSet (hM _) (hM _))
    have he : (fun x : A => J k (P y x)) = (fun x : A =>
        if c (P y x)<g (P y x) then Rw (some tip) (P y x)
        else if g (P y x)< -c (P y x) then Rw (some (!tip)) (P y x)
        else Rw none (P y x)) := by
      funext x
      rw [hJ _ (hy x x.property)]
      change Rw (if c (P y x)<g (P y x) then some tip
          else if g (P y x)< -c (P y x) then some (!tip) else none) (P y x) = _
      by_cases hUp : c (P y x)<g (P y x)
      · simp only [if_pos hUp]
      · by_cases hDn : g (P y x)< -c (P y x)
        · simp only [if_neg hUp,if_pos hDn]
        · simp only [if_neg hUp,if_neg hDn]
    have ha : AEMeasurable (fun x => J k (P y x)) (volume.restrict A) :=
      aemeasurable_restrict_of_measurable_subtype measurableSet_uIoc (by rwa [he])
    exact ha.aestronglyMeasurable
  have hLimit : Tendsto (fun y => ∫ x in xL..xR, J k (P y x)) (𝓝 y₀)
      (𝓝 (∫ x in xL..xR, J k (P y₀ x))) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (bound := fun _ => C)
    · exact hMeas
    · filter_upwards [hFit] with y hy
      exact Eventually.of_forall (fun x hx => by rw [hJ _ (hy x hx)]; exact hCap _ _ (hy x hx))
    · exact intervalIntegrable_const
    · have hAE : ∀ᵐ x ∂(volume : Measure ℝ), x∉N := by
        rw [ae_iff]
        simp only [not_not]
        change volume N=0
        exact hN.measure_zero (volume : Measure ℝ)
      filter_upwards [hAE] with x hx hS
      have hp : Tendsto (fun y => P y x) (𝓝 y₀) (𝓝 (P y₀ x)) := by
        apply Continuous.continuousAt
        unfold P
        fun_prop
      have hFit₀ := Filter.Eventually.self_of_nhds hFit
      have hpK : Tendsto (fun y => P y x) (𝓝 y₀) (𝓝[K] (P y₀ x)) :=
        tendsto_nhdsWithin_iff.mpr ⟨hp,hFit.mono (fun _ hy => hy x hS)⟩
      obtain ⟨hgc,hcc,h₁,h₂⟩ := hStrict x hS hx
      have he : ∀ᶠ y in 𝓝 y₀, lab (P y x)=lab (P y₀ x) := hp.eventually (hLab _ hgc hcc h₁ h₂)
      rw [hJ _ (hFit₀ _ hS)]
      apply (((hRw _ _ (hFit₀ _ hS)).tendsto).comp hpK).congr'
      filter_upwards [he,hFit] with y hy hyK
      rw [hJ _ (hyK _ hS),hy]
      rfl
  simpa only [graphHorizontal,P] using hLimit

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_stopped_H_endpoint_chart_horizontal_event_common_flux
