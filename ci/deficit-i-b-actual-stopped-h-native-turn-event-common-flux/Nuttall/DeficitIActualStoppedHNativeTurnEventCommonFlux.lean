import Nuttall.DeficitIActualTurnEventStrictBox
import Nuttall.DeficitIActualTurnAngularThresholdContinuity
import Nuttall.DeficitIActualTurnHorizontalAngularExceptions
import Nuttall.DeficitIActualStoppedHEndpointChartEventFlux

namespace Nuttall.DeficitI
open Complex Filter Set Metric MeasureTheory HomogeneousRow TruncatedDeformation CurvedRoot
open PhysicalCutClearance OuterLog SzegoLocalTubeBound LensCommonCollar LensEndpointAngles
open scoped Topology Matrix Interval
noncomputable section

set_option maxHeartbeats 4400000 in
/-- A common horizontal event limit at an actual nonendpoint native
turn, on one strict box produced from its literal model radius and
actual stopped H selector. No distinction between a minimum, maximum
or through-root is needed. Multiple contacts at the same physical
height inside this box are handled by the actual two finite fibres. -/
theorem actual_stopped_H_native_interior_turn_event_common_flux
    {q p : ℕ} (hq : 0<q) (τ : ℝ) (hX : 0<Real.pi*Real.exp (4*τ)) (coef : Fin p→ℂ)
    {a b u h R lam dTube Xr δ Kmax ρ M Lbox η B Gcap : ℝ} {χ : ℝ→ℝ}
    {U V W : Set ℂ}
    (hu : 0<u) (hh : 0<h) (hb : 0<b) (hρ : 0<ρ)
    (ha : a=u-h) (hb₂ : b^2=4*u*h) (hDegree : (q:ℝ)*lam=(p:ℝ))
    (HT : PhysicalCutTubeClearance a δ Kmax dTube ρ M 128 (curvedCut b χ))
    (HS : SzegoLocalTubeData a b Xr Lbox η B Gcap χ (deriv χ) (weightLog dTube) U V W)
    (E : Bool→CauchyLensEndpointAssemblyData) (Q : Scales) (F : Bool→ℂ→ℂ)
    {A : ℂ} {L L₁ L₂ : ℂ→ℂ} {dlo dhi : ℝ}
    (D : PhysicalEndpointInverseCertificate A L Q.R Q.S dlo dhi Q.K)
    (tip side : Bool)
    (DC : Chart Q A (fun z => L (z-A)) L₁ L₂ D.Z D.Z₁ (if tip then 1 else -1))
    (hTip : (E tip).chart.tip=A) (hF : F tip=fun z => L (z-A))
    (hSmall : 2*Q.c₁≤Q.C₁) (hScale : 2*(Q.C₁*ρ)<Q.S)
    {r : ℝ} (hr : r∈Ioo (Q.C₁*ρ) (2*(Q.C₁*ρ)))
    (hOrder : d8ActualStoppedLensSeam E Q false ≤ d8ActualStoppedLensSeam E Q true)
    (ell w : ℂ) :
    let z₀ := D.Z (lensTransition ρ Q.c₁ Q.C₁ side r)
    let ε := (mellinW q (Real.pi*Real.exp (4*τ)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let H := d8ActualStoppedH E Q F q p a b u h R lam d ε ρ χ coef ell
    (∀ t : Bool, (E t).ρ < ‖z₀-(E t).chart.tip‖) →
    (if tip then d8ActualStoppedLensSeam E Q true < z₀.im
            else z₀.im < d8ActualStoppedLensSeam E Q false) →
    z₀≠w → z₀∉range (physicalMomentPoint a b χ) → 128<d*z₀.re →
    dTube=d → 128≤d*a →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial coef)
      (scaledMellinWeight q τ d)) →
    ∃ e>0, ∀ k : Fin 2,
      let J := fun z : ℂ => (H z).ofLp k/(z-w)
      let f := fun y : ℝ => graphHorizontal J y (z₀.re-e) (z₀.re+e)
      Tendsto f (𝓝 z₀.im) (𝓝 (f z₀.im)) := by
  intro z₀ ε d H hDisk hSeam hPole hOff hClear hdEq hBase hInt
  let O₁ : Set ℂ := {z | 128<d*z.re}
  let O₂ : Set ℂ := (range (physicalMomentPoint a b χ))ᶜ
  let O₃ : Set ℂ := ({w}:Set ℂ)ᶜ
  let O₄ : Set ℂ := (closedBall (E false).chart.tip (E false).ρ)ᶜ
  let O₅ : Set ℂ := (closedBall (E true).chart.tip (E true).ρ)ᶜ
  let O₆ : Set ℂ := {z | if tip then d8ActualStoppedLensSeam E Q true < z.im
                              else z.im < d8ActualStoppedLensSeam E Q false}
  let O := (((((O₁∩O₂)∩O₃)∩O₄)∩O₅)∩O₆)
  have hOpen₁ : IsOpen O₁ := isOpen_lt continuous_const (continuous_const.mul Complex.continuous_re)
  have hOpen₂ : IsOpen O₂ := (physicalMomentPoint_isClosed_range HS.graph.graph_cont
    ⟨HS.graph.left_end,HS.graph.right_end⟩).isOpen_compl
  have hOpen₃ : IsOpen O₃ := isClosed_singleton.isOpen_compl
  have hOpen₄ : IsOpen O₄ := isClosed_closedBall.isOpen_compl
  have hOpen₅ : IsOpen O₅ := isClosed_closedBall.isOpen_compl
  have hOpen₆ : IsOpen O₆ := by
    cases tip
    · exact isOpen_lt Complex.continuous_im continuous_const
    · exact isOpen_lt continuous_const Complex.continuous_im
  have hO : IsOpen O := ((((hOpen₁.inter hOpen₂).inter hOpen₃).inter hOpen₄).inter hOpen₅).inter hOpen₆
  have hdisk₀ (t : Bool) {z : ℂ} :
      z∉closedBall (E t).chart.tip (E t).ρ ↔ (E t).ρ<‖z-(E t).chart.tip‖ := by
    rw [mem_closedBall,dist_eq_norm,not_le]
  have hzO : z₀∈O :=
    ⟨⟨⟨⟨⟨hClear,hOff⟩,by simpa only [O₃,mem_compl_iff,mem_singleton_iff] using hPole⟩,
        (hdisk₀ false).mpr (hDisk false)⟩,(hdisk₀ true).mpr (hDisk true)⟩,hSeam⟩
  have hEnvelope (z : ℂ) (hz : z∈O) :
      z≠w ∧ (∀ t : Bool, (E t).ρ < ‖z-(E t).chart.tip‖) ∧
      (if tip then d8ActualStoppedLensSeam E Q true < z.im
              else z.im < d8ActualStoppedLensSeam E Q false) := by
    refine ⟨fun e => hz.1.1.1.2 (mem_singleton_iff.mpr e),?_,hz.2⟩
    intro t
    cases t
    · exact (hdisk₀ false).mp hz.1.1.2
    · exact (hdisk₀ true).mp hz.1.2
  obtain ⟨e,he,hBox⟩ := actual_turn_common_event_strict_box D tip side DC hρ hSmall hScale hr E
    hTip F hF hO hEnvelope hzO
  let K := closedBall z₀ e
  let c := e/3
  let P := fun y x : ℝ => (x:ℂ)+(y:ℂ)*I
  have hc : 0<c := div_pos he (by norm_num)
  have hFit : ∀ᶠ y in 𝓝 z₀.im, ∀ x∈uIoc (z₀.re-c) (z₀.re+c), P y x∈K := by
    have hY : ∀ᶠ y : ℝ in 𝓝 z₀.im, y∈Ioo (z₀.im-c) (z₀.im+c) :=
      Ioo_mem_nhds (by linarith) (by linarith)
    filter_upwards [hY] with y hy
    intro x hx
    have hx' : x∈Icc (z₀.re-c) (z₀.re+c) := by
      have hx'' := uIoc_subset_uIcc hx
      rwa [uIcc_of_le (by linarith : z₀.re-c≤z₀.re+c)] at hx''
    have hxA : |x-z₀.re|≤c := abs_le.mpr ⟨by linarith only [hx'.1],by linarith only [hx'.2]⟩
    have hyA : |y-z₀.im|≤c := abs_le.mpr ⟨by linarith only [hy.1],by linarith only [hy.2]⟩
    have heq : P y x-z₀ = ((x-z₀.re:ℝ):ℂ)+((y-z₀.im:ℝ):ℂ)*I := by
      dsimp only [P]
      push_cast
      linear_combination Complex.re_add_im z₀
    change P y x∈closedBall z₀ e
    rw [mem_closedBall,dist_eq_norm,heq]
    apply (norm_add_le _ _).trans
    simpa only [Complex.norm_real,Real.norm_eq_abs,norm_mul,Complex.norm_I,mul_one] using
      (show |x-z₀.re|+|y-z₀.im|≤e by dsimp only [c] at hxA hyA; linarith only [hxA,hyA,he])
  let θ := lensTurnAngleAtSq ρ Q.c₁ Q.C₁
  let N := {x : ℝ | P z₀.im x∈closedBall A Q.R ∧ ‖F tip (P z₀.im x)‖∈Icc (Q.C₁*ρ) (2*(Q.C₁*ρ)) ∧
    ((F tip (P z₀.im x)).arg=θ (‖F tip (P z₀.im x)‖^2) ∨
     (F tip (P z₀.im x)).arg= -θ (‖F tip (P z₀.im x)‖^2))}
  have hN : N.Finite := by
    dsimp only [N,P,θ]
    rw [hF]
    exact actual_turn_horizontal_angular_exception_finite DC hρ hSmall hScale z₀.im
  have hcAt (z : ℂ) (hz : z∈K) :
      ContinuousAt (fun v : ℂ => (F tip v).arg) z ∧
        ContinuousAt (fun v : ℂ => θ (‖F tip v‖^2)) z := by
    obtain ⟨_,hReg,hSlit,hNorm,_⟩ := hBox z hz
    have hRegA : z∈closedBall A Q.R := by
      rw [mem_closedBall,dist_eq_norm,← hTip]
      exact hReg.1.le
    rw [hF] at hSlit hNorm ⊢
    exact actual_turn_angular_thresholds_continuousAt DC hρ hSmall hRegA hSlit
      (Ioo_subset_Icc_self hNorm)
  have hGuard (z : ℂ) (hz : z∈K) :
      (∀ t : Bool, (E t).ρ≤‖z-(E t).chart.tip‖) ∧
      (if tip then d8ActualStoppedLensSeam E Q true < z.im
         else z.im < d8ActualStoppedLensSeam E Q false) ∧
      d8ActualStoppedEndpointChartRegion E Q F tip z := by
    obtain ⟨_,hReg,_,_,_,hDis,hH⟩ := hBox z hz
    exact ⟨fun t => (hDis t).le,hH,hReg⟩
  have hKoff (z : ℂ) (hz : z∈K) : z∉range (physicalMomentPoint a b χ) :=
    (hBox z hz).1.1.1.1.1.2
  have hKw : w∉K := fun hz => (hBox w hz).2.2.2.2.1 rfl
  have hClearK (z : ℂ) (hz : z∈K) : 128≤d*z.re :=
    (show 128<d*z.re from (hBox z hz).1.1.1.1.1.1).le
  refine ⟨c,hc,?_⟩
  apply actual_stopped_H_endpoint_chart_horizontal_event_common_flux hq τ hX coef
    (R:=R) hu hh hb hρ.le ha hb₂ hDegree HT HS E Q F tip ell w
    (z₀.re-c) (z₀.re+c) z₀.im (isCompact_closedBall z₀ e) hKw hKoff hOrder hGuard hFit hN
    _ hdEq hBase hClearK hInt
    (fun z hz => (hcAt z hz).1.continuousWithinAt)
    (fun z hz => (hcAt z hz).2.continuousWithinAt)
  intro x hx hxN
  have hz := (Filter.Eventually.self_of_nhds hFit) x hx
  obtain ⟨_,hReg,_,hNorm,_⟩ := hBox _ hz
  have hRegA : P z₀.im x∈closedBall A Q.R := by
    rw [mem_closedBall,dist_eq_norm,←hTip]
    exact hReg.1.le
  exact ⟨(hcAt _ hz).1,(hcAt _ hz).2,
    fun h => hxN ⟨hRegA,Ioo_subset_Icc_self hNorm,Or.inl h⟩,
    fun h => hxN ⟨hRegA,Ioo_subset_Icc_self hNorm,Or.inr h⟩⟩

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_stopped_H_native_interior_turn_event_common_flux
