import Nuttall.DeficitIActualStoppedHUpperOutgoingCanonicalRaw
import Nuttall.DeficitIActualUpperSameRadiusExitWedgeAtVertical
import Nuttall.DeficitIPhysicalUpperVerticalActualHNeighborhood

namespace Nuttall.DeficitI
open Complex Set Filter Metric MeasureTheory TruncatedDeformation HomogeneousRow
open CurvedRoot CurvedQuarterRoot OuterLog OuterModel SzegoInfinity SzegoRegularizedTrace
open SzegoLocalTubeBound LowerEndpointGraph PhysicalPhaseAdapter LocalGDerivative Airy Airy.Saddle
open LensCommonCollar LensPhysicalOrientation LensHorizontalOverlap
open scoped Topology Matrix
noncomputable section

set_option maxHeartbeats 4200000 in
/-- Both ordinary physical sides of an actual short original outgoing
upper vertical have one stopped H limit. The canonical completion
is used only off the old axis, so the chosen total value on that
artificial edge is not part of the conclusion. -/
theorem actual_stopped_H_short_upper_vertical_common_ordinary
    {q p : ℕ} (hq : 0<q) (τ : ℝ) (hX : 0 < Real.pi*Real.exp (4*τ))
    (coef : Fin p → ℂ)
    {a b u h R lam ρ t μ M L η₀ B G₀ dlo dhi : ℝ} {χ : ℝ → ℝ}
    {U V W : Set ℂ} {Lchart F₁ F₂ : ℂ → ℂ}
    (E : Bool→CauchyLensEndpointAssemblyData) (Q : Scales) (F : Bool→ℂ→ℂ)
    (D : PhysicalEndpointInverseCertificate (cartPoint a b) Lchart Q.R Q.S dlo dhi Q.K)
    (C : Chart Q (cartPoint a b) (F true) F₁ F₂ D.Z D.Z₁ 1)
    (hF : F true = fun z => Lchart (z-cartPoint a b))
    (hu : 0<u) (hh : 0<h) (ha : a=u-h) (hb₂ : b^2=4*u*h)
    (ht : t∈Ioo 0 ρ) (hR : 2*ρ≤Q.R) (hS : Q.U*(2*ρ)≤Q.S)
    (hSmall : Q.K*(2*ρ)≤Q.V⁻¹/8)
    (hdhi : 0<dhi) (hμ : 0<μ) (hAxis : μ*‖D.Z₁ 0‖≤(-D.Z₁ 0).re)
    (hAngle : Q.K*(2*ρ)<μ/Q.V)
    (hTip : (E true).chart.tip = cartPoint a b) (hRad : (E true).ρ=ρ)
    (hRight : ∀ y∈Ioo (-b) b, a≤χ y) (k : Fin 2) :
    let ε := (mellinW q (Real.pi*Real.exp (4*τ)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let ell := upperVerticalGConstant a u h R lam ε
    let w := cartPoint a (b+t)
    let H := d8ActualStoppedH E Q F q p a b u h R lam d ε ρ χ coef ell
    w∈U → (E false).ρ < ‖w-(E false).chart.tip‖ →
    SzegoLocalTubeData a b M L η₀ B G₀ χ (deriv χ) (weightLog d) U V W →
    2/R=1+ε*(Real.log u+1-(9/4-2*Real.log 2)) →
    128<d*a →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial coef)
      (scaledMellinWeight q τ d)) →
    ∃ v : ℂ,
      Tendsto (fun z => (H z).ofLp k) (𝓝[{z : ℂ | z.re<a}] w) (𝓝 v) ∧
      Tendsto (fun z => (H z).ofLp k) (𝓝[{z : ℂ | a<z.re}] w) (𝓝 v) := by
  intro ε d ell w H hTube hOther HS hRC hCut hInt
  let A := cartPoint a b
  let g := fun s : ℝ => F true (cartPoint a (b+s))
  have hCart (v : ℝ) : A + ((v:ℝ):ℂ)*I = cartPoint a (b+v) := by
    simp only [A,cartPoint,Complex.ofReal_add]
    ring
  have hρ := ht.1.trans ht.2
  have ht' : t∈Ioo 0 (2*ρ) := ⟨ht.1,by linarith only [ht.2,hρ]⟩
  have hp := actual_outgoing_vertical_chart_regular_radius_packet
    (tip:=true) C hρ hR hS hμ hAxis hAngle t ht'
  have hPacket : g t∈ball (0:ℂ) Q.S ∧ 0<(g t).re ∧ (g t).im<0 ∧
      D.Z (g t)=w ∧ 0<(D.Z₁ (g t)*g t).im ∧
      (∀ᶠ s : ℝ in 𝓝 t, ContinuousAt g s ∧ D.Z (g s)=cartPoint a (b+s) ∧
        ∃ c>0, HasDerivAt (fun v => Complex.normSq (g v)) c s) := by
    simpa only [A,w,g,hCart,sideSign,if_true,one_mul] using hp
  have hNorm : ‖w-A‖=t := by
    have hDiff : w-A=(t:ℂ)*I := by change cartPoint a (b+t)-A=_; rw [←hCart t]; ring
    rw [hDiff,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht.1,Complex.norm_I,mul_one]
  have hR₀ : ‖w-A‖<Q.R := by rw [hNorm]; linarith only [ht.2,hR,hρ]
  have hWB : w∈ball A Q.R := by rwa [mem_ball,dist_eq_norm]
  have hFC : ContinuousAt (F true) w := (C.forward w (ball_subset_closedBall hWB)).1.continuousAt
  have hL : ContinuousAt Lchart (w-A) := by
    have htrans : ContinuousAt (fun z : ℂ => z+A) (w-A) := continuousAt_id.add continuousAt_const
    have hShift : (w-A)+A=w := by ring
    have hh' : ContinuousAt ((F true) ∘ (fun z : ℂ => z+A)) (w-A) :=
      hFC.comp_of_eq htrans hShift
    have he : (F true) ∘ (fun z : ℂ => z+A) = Lchart := by
      funext z
      rw [Function.comp_apply,hF]
      change Lchart (z+A-A) = Lchart z
      rw [add_sub_cancel_right]
    rwa [he] at hh'
  have hActual : ∀ᶠ v : ℝ in 𝓝 t, ContinuousAt g v ∧ (D.Z (g v)).re=a ∧
      ∃ c>0, HasDerivAt (fun s => Complex.normSq (g s)) c v := by
    filter_upwards [hPacket.2.2.2.2.2] with v hv
    exact ⟨hv.1,(congrArg Complex.re hv.2.1).trans (cartPoint_re _ _),hv.2.2⟩
  obtain ⟨tL,tR,_,J,hJC,hJ⟩ := physical_upper_vertical_actual_H_local_both_presentations
    (δ:=1) (η:=t/2) coef hq τ hX D g hu hh ht.1 (div_pos ht.1 (by norm_num)) (by norm_num)
    (by linarith only [ht.1]) ha hb₂ hPacket.1 hPacket.2.1 hPacket.2.2.1 hPacket.2.2.2.1
    (by rwa [hPacket.2.2.2.1]) hL hPacket.2.2.2.2.1 hActual HS hRC hCut hInt
  have hW := actual_upper_sameRadius_exit_wedge_eq_west_near_outgoing_vertical
    D C hdhi ht hR hS hSmall hμ hAxis hAngle
  have hW' : ∀ᶠ z in 𝓝 w, physicalSameRadiusExitWedge (F true) A I 1 (2*ρ) z ↔ z.re<a := by
    simpa only [Complex.real_smul,hCart,A,w,cartPoint_re] using hW
  have hRe : ∀ᶠ z in 𝓝 w, 0<(F true z).re :=
    (Complex.continuous_re.continuousAt.tendsto.comp hFC.tendsto).eventually
      (Ioi_mem_nhds (show 0<(F true w).re from hPacket.2.1))
  have hIm : ∀ᶠ z in 𝓝 w, (F true z).im<0 :=
    (Complex.continuous_im.continuousAt.tendsto.comp hFC.tendsto).eventually
      (Iio_mem_nhds (show (F true w).im<0 from hPacket.2.2.1))
  have hMF : ∀ᶠ z in 𝓝 w, F true z∈ball (0:ℂ) Q.S :=
    hFC.tendsto.eventually (isOpen_ball.mem_nhds (show F true w∈ball (0:ℂ) Q.S from hPacket.1))
  have hDistC : Continuous (fun z : ℂ => ‖z-(E false).chart.tip‖) :=
    (continuous_id.sub continuous_const).norm
  have hEout : ∀ᶠ z in 𝓝 w, (E false).ρ < ‖z-(E false).chart.tip‖ :=
    hDistC.continuousAt.tendsto.eventually (Ioi_mem_nhds hOther)
  have hIn : ball A ρ ∈ 𝓝 w := isOpen_ball.mem_nhds (by rw [mem_ball,dist_eq_norm,hNorm]; exact ht.2)
  have hGerm : ∀ᶠ z in 𝓝 w, z.re≠a → (H z).ofLp k = J z 0 k := by
    filter_upwards [hEout,hIn, hMF, hRe,hIm,hW',hJ, isOpen_ball.mem_nhds hWB]
      with z hzOut hzIn hzM hzRe hzIm hzW hzJ hzDom hOff
    have hzDisk : ‖z-(E true).chart.tip‖ < (E true).ρ := by
      rw [hTip,hRad]
      simpa only [dist_eq_norm] using (mem_ball.mp hzIn)
    have hzBack : D.Z (F true z)=z := C.left z (ball_subset_closedBall hzDom) (ball_subset_closedBall hzM)
    have hLit := actual_stopped_H_upper_outgoing_eq_canonical_raw (u:=u) (h:=h) (R:=R) (lam:=lam) hq τ hX coef D E Q F hRight
      hCut.le hzDisk hzOut.le (congrFun hF z) (by simpa only [hF] using hzBack)
      (by simpa only [hF] using hzRe) (by simpa only [hF] using hzIm) hzW
    exact congrArg (fun m : Matrix (Fin 1) (Fin 2) ℂ => m 0 k) (hLit.trans (hzJ hOff).2.symm)
  have hEval0 : Tendsto (fun m : Matrix (Fin 1) (Fin 2) ℂ => m 0) (𝓝 (J w)) (𝓝 (J w 0)) :=
    (continuous_apply (0:Fin 1)).continuousAt
  have hEvalk : Tendsto (fun m : Fin 2 → ℂ => m k) (𝓝 (J w 0)) (𝓝 (J w 0 k)) :=
    (continuous_apply k).continuousAt
  have hK : ContinuousAt (fun z => J z 0 k) w :=
    hEvalk.comp (hEval0.comp hJC.tendsto)
  have hBank (B : Set ℂ) (hOff : ∀ z∈B, z.re≠a) :
      Tendsto (fun z => (H z).ofLp k) (𝓝[B] w) (𝓝 (J w 0 k)) := by
    apply (hK.tendsto.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [hGerm.filter_mono (nhdsWithin_le_nhds (s:=B)),
      (self_mem_nhdsWithin : ∀ᶠ z in 𝓝[B] w, z∈B)] with z hz hzB
    exact (hz (hOff z hzB)).symm
  exact ⟨J w 0 k, hBank _ (fun z hz => (show z.re<a from hz).ne),
    hBank _ (fun z hz => (show a<z.re from hz).ne')⟩

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_stopped_H_short_upper_vertical_common_ordinary
