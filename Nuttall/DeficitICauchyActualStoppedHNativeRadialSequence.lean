import Nuttall.DeficitICauchyActualStoppedHEndpointModelGerm
import Nuttall.DeficitICauchyActualStoppedEndpointHeightGates
import Nuttall.DeficitICauchyActualStoppedRadialOpenCellModel
import Nuttall.DeficitICauchyEndpointAngularProfileProbes
import Nuttall.DeficitICauchyActualNativeOuterLipJump

/-! Two signed ordinary parent limits give the same stopped H
on the true turn/parallel native cells, at the common exterior
ray sequence. The actual geometry supplies endpoint germ
selection. Neither side is glued by assuming H equality. -/

noncomputable section

namespace Nuttall.DeficitI

open Complex Set Filter MeasureTheory Metric
open LensCommonCollar LensEndpointAngles LensPhysicalOrientation LensHorizontalOverlap
open OuterLog LowerEndpointGraph
open scoped Topology Matrix

set_option autoImplicit false

set_option maxHeartbeats 2900000 in
theorem d8ActualStoppedH_native_radial_sequence_and_jump
    (E : Bool → CauchyLensEndpointAssemblyData) (Q : Scales)
    (F F₁ F₂ : Bool → ℂ→ℂ) (n p : ℕ) (a b u h R lam d ε ρ : ℝ)
    (χ : ℝ→ℝ) (c : Fin p→ℂ) (tip right parallel : Bool)
    {Lc : ℂ→ℂ} {dlo dhi stop : ℝ}
    (D : PhysicalEndpointInverseCertificate (E tip).chart.tip Lc Q.R Q.S dlo dhi Q.K)
    (C : Chart Q (E tip).chart.tip (F tip) (F₁ tip) (F₂ tip) D.Z D.Z₁ (sideSign tip))
    (hZ : (E tip).chart.Z=D.Z) (hF : ∀ z, F tip z=Lc (z-(E tip).chart.tip))
    (hOrder : d8ActualStoppedLensSeam E Q false≤d8ActualStoppedLensSeam E Q true)
    (hρ : ρ∈Ioc 0 Q.ρmax) (hρE : ∀ e, (E e).ρ=ρ) (hρb : ρ<b)
    (hTips : 2*b≤‖(E tip).chart.tip-(E (!tip)).chart.tip‖) (hDepth : Q.V*Q.S≤b)
    (hdlo : 0<dlo) (hdhi : 0<dhi) (hC : 2*dhi≤Q.C₁) (hSmall : 2*Q.c₁≤Q.C₁)
    (hClear : Q.V*(2*(Q.C₁*ρ))<Q.my*Q.t₀)
    (hStop₀ : 2*(Q.C₁*ρ) ≤ stop) (hStop : stop<Q.upper)
    (hStopHeight : parallel=true → ((E tip).chart.Z
      (lensHorizontal (Q.c₁*ρ) (endpointLensUpper tip right) stop)).im=d8ActualStoppedLensSeam E Q tip)
    {Ap : CauchyAnalyticSource} (W : CauchyPhysicalNativeArcRefinement Ap)
    (hW : W.StoppedRadialLiteral D (endpointLensUpper tip right) parallel ρ Q.c₁ Q.C₁ stop)
    (κ : ℕ→ℝ) (hκ : Tendsto κ atTop (𝓝[>] (0:ℝ))) :
    let Ac := (E tip).chart.tip
    let j := endpointLensUpper tip right
    let r₀ := Q.C₁*ρ
    let α := if parallel then 2*r₀ else r₀
    let β := if parallel then stop else 2*r₀
    let ψ := fun t => D.Z (lensTransition ρ Q.c₁ Q.C₁ j t)
    let v := d8PhysicalLensTurnD D.Z₁ ρ Q.c₁ Q.C₁ j
    let P := cauchyCurveArclengthParam ψ v α (r₀/2) Q.S
    let V := cauchyCurveArclengthTangent v α (r₀/2) Q.S
    let ell := upperVerticalGConstant a u h R lam ε
    let H := d8ActualStoppedH E Q F n p a b u h R lam d ε ρ χ c ell
    let raw := d8ActualMellinLipRawRow n p a b u h R lam d ε χ c ell
    let profile := endpointTwoLipAngularRegion tip (lensTurnAngleAtSq ρ Q.c₁ Q.C₁)
    let Hloc := d8EndpointUpperLevelH n p a b u h R lam d ε χ c Ac Lc profile
    let o : ℝ := if tip then -1 else 1
    let tag (τ : ℝ) := if τ=1 then (if right then some false else none)
      else (if right then none else some true)
    (∀ x∈Ioo 0 (cauchyCurveArclength v α β), ∀ τ : ℝ, τ=1 ∨ τ= -1 →
      Tendsto (fun k => Hloc (openedLipPhysicalNormal (P x) (V x) (o*τ) k))
        (𝓝[>] (0:ℝ)) (𝓝 (raw (tag τ) (P x)))) →
    ∀ i : Fin W.cells.count,
      let A' := W.cells.source i
      let plus (s : ℝ) := raw (if right then some false else none) (A'.point s)
      let minus (s : ℝ) := raw (if right then none else some true) (A'.point s)
      let Δ (s : ℝ) := d8ActualMellinLipDelta n a b u h R lam d ε χ (A'.point s)
      (∀ k : Fin 2, ∀ᵐ s ∂volume.restrict A'.support,
        Tendsto (fun m => (H (A'.point s+((((o*1)*(κ m):ℝ):ℂ)*Complex.I)*A'.tangent s)).ofLp k)
          atTop (𝓝 ((plus s).ofLp k))) ∧
      (∀ k : Fin 2, ∀ᵐ s ∂volume.restrict A'.support,
        Tendsto (fun m => (H (A'.point s+((((o*(-1))*(κ m):ℝ):ℂ)*Complex.I)*A'.tangent s)).ofLp k)
          atTop (𝓝 ((minus s).ofLp k))) ∧
      (∀ s, plus s=d8RowMul (minus s) (1+Δ s)) := by
  intro Ac j r₀ α β ψ v P V ell H raw profile Hloc o tag hLocal i A' plus minus Δ
  have hSupport : A'.support=Icc 0 W.length := (W.chart i).support
  have hS : ∀ᵐ s ∂volume.restrict A'.support,s∈Ioo 0 W.length := by
    rw [hSupport,←(Measure.restrict_congr_set Ioo_ae_eq_Icc :
      (volume : Measure ℝ).restrict (Ioo 0 W.length)=volume.restrict (Icc 0 W.length))]
    exact ae_restrict_mem (μ:=volume) measurableSet_Ioo
  have hc₀ : 0<Q.C₁ := by linarith only [Q.c₁_pos,hSmall]
  have hr₀ : 0<r₀ := mul_pos hc₀ hρ.1
  have hUpper : Q.upper<Q.S := by unfold Scales.upper; linarith only [Q.t₁_lt_S]
  have hCL : Chart Q Ac (F tip) (F₁ tip) (F₂ tip) (E tip).chart.Z D.Z₁ (sideSign tip) := by
    simpa only [hZ] using C
  have hBoth : ∀ᵐ s ∂volume.restrict A'.support, ∀ k : Fin 2, ∀ τ : ℝ, τ=1 ∨ τ= -1 →
      Tendsto (fun m => (H (A'.point s+((((o*τ)*(κ m):ℝ):ℂ)*Complex.I)*A'.tangent s)).ofLp k)
        atTop (𝓝 ((raw (tag τ) (A'.point s)).ofLp k)) := by
    filter_upwards [hS] with s hs
    intro k τ hτ
    let x := W.start i+s
    let r := cauchyCurveArclengthInv v α (r₀/2) Q.S x
    let l := lensTransition ρ Q.c₁ Q.C₁ j r
    obtain ⟨hx,hr,hPoint,hTan⟩ := W.stoppedRadialLiteral_open_cell_model D j parallel
      hW hρ hSmall hdlo hdhi hStop₀ (hStop.trans hUpper) i hs
    have hPV : P x=D.Z l := rfl
    have hP : A'.point s=P x := hPoint.trans hPV.symm
    have hV : A'.tangent s=V x := hTan
    have hrBase : r₀≤r := by
      change r₀≤r
      cases parallel
      · exact hr.1.le
      · have h := hr.1
        change 2*r₀<r at h
        linarith only [h,hr₀]
    have hNorm : ‖l‖=r :=
      lensPoint_norm r j _ (hr₀.le.trans hrBase)
    have hGeom : ‖l‖<Q.S ∧
        (if tip then d8ActualStoppedLensSeam E Q true<(D.Z l).im
         else (D.Z l).im<d8ActualStoppedLensSeam E Q false) := by
      cases parallel
      · have hupper := hr.2
        change r<2*r₀ at hupper
        have hRadius : ‖l‖≤2*(Q.C₁*ρ) := hNorm.symm ▸ hupper.le
        simpa only [hZ] using d8ActualShortModel_strict_endpoint_band E Q tip hCL hρ hClear hRadius
      · have hR : 2*(Q.C₁*ρ)≤r := hr.1.le
        have hT := (lensTransition_right_value_D ρ Q.c₁ Q.C₁ r j hρ.1 Q.c₁_pos hc₀ hSmall hR).1
        have hL : l=lensHorizontal (Q.c₁*ρ) j r := hT
        rw [hL]
        simpa only [hZ] using d8ActualClippedParallel_strict_endpoint_band E Q tip right
          hCL hρ hSmall hStop hR hr.2 (hStopHeight rfl)
    have hl : l∈closedBall (0:ℂ) Q.S := by
      simpa only [mem_closedBall,dist_zero_right] using hGeom.1.le
    have hOwn := actual_model_turn_parallel_outside_own_disk D hρ.1 hdhi hC hl
      (hNorm.symm ▸ hrBase)
    have hOpp := actual_model_endpoint_outside_opposite_disk C hTips hDepth hρb hl
    have hOut (e : Bool) : (E e).ρ<‖D.Z l-(E e).chart.tip‖ := by
      rw [hρE]
      by_cases he : e=tip
      · subst e
        exact hOwn
      · rw [Bool.eq_not_iff.mpr he]
        exact hOpp
    have hG := d8ActualStoppedH_eventually_eq_endpointRaw_of_inverseModel
      E Q F F₁ F₂ n p a b u h R lam d ε ρ χ c ell tip D C hF hOrder hGeom.1 hGeom.2 hOut
    have hG' : H =ᶠ[𝓝 (P x)] Hloc := by
      rw [hPV]
      filter_upwards [hG] with z hz
      simpa only [H,Hloc,d8EndpointUpperLevelH,profile,Ac,hF,ell] using hz
    let probe (t : ℝ) := openedLipPhysicalNormal (P x) (V x) (o*τ) t
    have hNear : Tendsto probe (𝓝[>] (0:ℝ)) (𝓝 (P x)) :=
      openedLipPhysicalNormal_tendsto (P x) (V x) (o*τ)
    have hEq : (fun t => H (probe t)) =ᶠ[𝓝[>] (0:ℝ)] fun t => Hloc (probe t) :=
      hNear.eventually hG'
    have hLim := Tendsto.congr' hEq.symm (hLocal x hx τ hτ)
    let J : D8Row →L[ℂ] (Fin 2→ℂ) :=
      (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 2 => ℂ)).toContinuousLinearMap
    have hk : Continuous (fun row : D8Row => row.ofLp k) := (continuous_apply k).comp J.continuous
    simpa only [Function.comp_def,probe,openedLipPhysicalNormal,hP,hV] using
      hk.continuousAt.tendsto.comp (hLim.comp hκ)
  refine ⟨?_,?_,?_⟩
  · intro k
    filter_upwards [hBoth] with s hs
    simpa only [tag,if_pos rfl,ite_true] using hs k 1 (Or.inl rfl)
  · intro k
    filter_upwards [hBoth] with s hs
    have he : (-1:ℝ)≠1 := by norm_num
    simpa only [tag,if_neg he] using hs k (-1) (Or.inr rfl)
  · intro s
    have hJ := d8ActualMellinLipRawRows_jump n p a b u h R lam d ε χ c ell (A'.point s) (!right)
    cases right <;> simpa [plus,minus,Δ] using hJ

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.d8ActualStoppedH_native_radial_sequence_and_jump
