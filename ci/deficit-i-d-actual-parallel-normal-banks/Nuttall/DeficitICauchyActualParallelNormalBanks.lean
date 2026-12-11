import Nuttall.DeficitICauchyEndpointAngularProfile
import Nuttall.DeficitICauchyLensTurnParallelJoin
import Nuttall.DeficitINativeTurnPhysicalChartData

/-! Ordinary labels on the strict interior of the true parallel
endpoint piece. In the unchanged forward chart a native radial
tangent is negative real. Its signed physical normal therefore
crosses the actual horizontal model height strictly. -/

noncomputable section

namespace Nuttall.DeficitI

open Complex Set Filter Metric
open Nuttall.DeficitI.LensEndpointAngles Nuttall.DeficitI.LensPhysicalOrientation
open scoped Topology

set_option autoImplicit false

set_option maxHeartbeats 1200000 in
theorem PhysicalEndpointInverseCertificate.parallel_arclength_chart_vector
    {A : ℂ} {L : ℂ → ℂ} {R S dlo dhi K ρ c₁ C₁ stop s : ℝ}
    (D : PhysicalEndpointInverseCertificate A L R S dlo dhi K) (bank : Bool)
    (hρ : 0 < ρ) (hc : 0 < c₁) (hC : 0 < C₁) (hSmall : 2*c₁ ≤ C₁)
    (hdlo : 0 < dlo) (hdhi : 0 < dhi) (hStop : 2*(C₁*ρ) ≤ stop) (hS : stop < S)
    (hF : AnalyticOnNhd ℂ L (ball (0:ℂ) R)) :
    let d := C₁*ρ
    let vv := d8PhysicalLensTurnD D.Z₁ ρ c₁ C₁ bank
    let rad := cauchyCurveArclengthInv vv (2*d) (d/2) S
    let W := cauchyCurveArclengthParam (fun t => D.Z (lensTransition ρ c₁ C₁ bank t))
      vv (2*d) (d/2) S
    let V := cauchyCurveArclengthTangent vv (2*d) (d/2) S
    let speed := ‖vv (rad s)‖⁻¹
    let k := speed*(lensHorizontalD (c₁*ρ) (rad s)).re
    s∈Ioo 0 (cauchyCurveArclength vv (2*d) stop) →
      2*d < rad s ∧
      L (W s-A)=lensHorizontal (c₁*ρ) bank (rad s) ∧
      HasDerivAt W (V s) s ∧
      HasDerivAt (fun z : ℂ => L (z-A)) (deriv L (W s-A)) (W s) ∧
      deriv L (W s-A)*(V s)=(k:ℂ) ∧ k<0 := by
  intro d vv rad W V speed k hs
  let P := D.regular_lensParallel bank hρ hc hC hSmall hdlo hdhi hStop hS
  have hd : 0 < d := mul_pos hC hρ
  have hs' : s∈Icc 0 (cauchyCurveArclength vv (2*d) stop) := Ioo_subset_Icc_self hs
  have hs₀ : 0∈Icc 0 (cauchyCurveArclength vv (2*d) stop) :=
    ⟨le_rfl,hs.1.le.trans hs.2.le⟩
  have hLt : 2*d<rad s := by
    have h := P.inverse_strictMonoOn hs₀ hs' hs.1
    rw [P.inverse_left] at h
    exact h
  have hRad : rad s∈Icc (2*d) stop := P.inverse_mem hs'
  have hr : 0 < rad s := by linarith only [hd,hLt]
  let z := lensHorizontal (c₁*ρ) bank (rad s)
  have hJet := d8LensTurn_parallel_physicalJet_of_ge D.Z D.Z₁ D.Z₂ bank
    hρ hc hC hSmall hRad.1
  have hw : W s = D.Z z := hJet.1
  have hVel : vv (rad s)=D.Z₁ z*lensHorizontalD (c₁*ρ) (rad s) := hJet.2.1
  have hm₀ : 0 < c₁*ρ := mul_pos hc hρ
  have hm : c₁*ρ < rad s := by
    have h1 := mul_lt_mul_of_pos_right (show c₁<C₁ by linarith only [hc,hSmall]) hρ
    exact h1.trans (show d<rad s by linarith only [hd,hLt])
  have hzn : ‖z‖=rad s := by
    change ‖lensHorizontal (c₁*ρ) bank (rad s)‖=rad s
    rw [←lensBeta_polar_eq_horizontal _ _ bank hm₀.le hm]
    exact lensPoint_norm _ _ _ hr.le
  have hz : z∈closedBall (0:ℂ) S := by
    rw [mem_closedBall,dist_zero_right,hzn]
    exact hRad.2.trans hS.le
  have hwBall : W s∈ball A R := by
    rw [hw]
    exact (D.right z hz).1
  have hzValue : L (W s-A)=z := by rw [hw]; exact (D.right z hz).2
  have hD := nativeTurn_forward_deriv_of_image hF hwBall
  have hI : D.Z₁ z=(deriv L (W s-A))⁻¹ := by
    rw [hw]
    exact (D.first z hz).2
  have hLne : deriv L (W s-A) ≠ 0 := by
    intro hZero
    have hp : 0 < ‖D.Z₁ z‖ :=
      (mul_pos (by norm_num : (0:ℝ)<7/8) (inv_pos.mpr hdhi)).trans_le
        (D.first_norm_ge_of_mem_closedBall hz)
    rw [hI,hZero,inv_zero,norm_zero] at hp
    exact (lt_irrefl _ hp)
  have hInv : deriv L (W s-A)*D.Z₁ z=1 := by
    rw [hI,mul_inv_cancel₀ hLne]
  have hv : V s=((speed:ℝ):ℂ)*(vv (rad s)) := by
    change speed • vv (rad s) = _
    exact Complex.real_smul speed (vv (rad s))
  let Dm := lensHorizontalD (c₁*ρ) (rad s)
  have hDm : Dm = ((Dm.re:ℝ):ℂ) := by
    simp only [Dm,lensHorizontalD,Complex.ofReal_re]
  have hRat : 0 < (rad s)^2-(c₁*ρ)^2 := by
    have h := mul_pos (sub_pos.mpr hm) (add_pos hr hm₀)
    nlinarith only [h]
  have hDmNeg : Dm.re < 0 := by
    simpa only [Dm,lensHorizontalD,Complex.ofReal_re] using
      (div_neg_of_neg_of_pos (neg_lt_zero.mpr hr) (Real.sqrt_pos.2 hRat))
  have hsp : 0 < speed := inv_pos.mpr (P.speed_pos.trans_le (P.speed_lower _ hRad))
  refine ⟨hLt,hzValue,P.arclengthParam.toFiniteArcData.tangent s hs',hD,?_,mul_neg_of_pos_of_neg hsp hDmNeg⟩
  rw [hv,hVel]
  calc
    _ = (deriv L (W s-A)*D.Z₁ z)*((speed:ℂ)*Dm) := by dsimp only [Dm]; ring
    _ = _ := by rw [hInv,one_mul,hDm,←Complex.ofReal_mul] <;> rfl

private theorem parallel_im_increasing_right
    {g : ℝ→ℝ} {k : ℝ} (hD : HasDerivAt g k 0) (hk : 0 < k) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), g 0 < g t := by
  have hPos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0<t := self_mem_nhdsWithin
  filter_upwards [hPos,hD.tendsto_slope_zero_right.eventually (Ioi_mem_nhds hk)] with t ht hq
  change 0 < t⁻¹ • (g (0+t)-g 0) at hq
  have hR : 0 < (g t-g 0)/t := by simpa only [zero_add,smul_eq_mul,div_eq_mul_inv,mul_comm] using hq
  have h := (lt_div_iff₀ ht).mp hR
  linarith only [h]

private theorem parallel_im_decreasing_right
    {g : ℝ→ℝ} {k : ℝ} (hD : HasDerivAt g k 0) (hk : k < 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), g t < g 0 := by
  have h := parallel_im_increasing_right hD.neg (neg_pos.mpr hk)
  filter_upwards [h] with _ ht
  exact neg_lt_neg_iff.mp ht

set_option maxHeartbeats 1000000 in
theorem endpointHorizontalStripRegion_normal_signed_banks
    {F : ℂ→ℂ} {w v F₁ : ℂ} {k m : ℝ} (tipUpper right : Bool)
    (hm : 0 < m) (hk : k < 0)
    (hF : HasDerivAt F F₁ w) (hTan : F₁*v=(k:ℂ))
    (hHeight : (F w).im = lensHeight m (endpointLensUpper tipUpper right)) :
    let σ : ℝ := if tipUpper then -1 else 1
    let Z (τ t : ℝ) := F (openedLipPhysicalNormal w v (σ*τ) t)
    (∀ᶠ t in 𝓝[>] (0:ℝ), endpointHorizontalStripRegion tipUpper m (Z 1 t)=
       (if right then some false else none)) ∧
    (∀ᶠ t in 𝓝[>] (0:ℝ), endpointHorizontalStripRegion tipUpper m (Z (-1) t)=
       (if right then none else some true)) := by
  intro σ Z
  let Q (e t : ℝ) := F (openedLipPhysicalNormal w v e t)
  have h0 (e : ℝ) : (Q e 0).im=(F w).im := by simp [Q,openedLipPhysicalNormal]
  have hDer (e : ℝ) : HasDerivAt (fun t => (Q e t).im) (e*k) 0 := by
    have ht : (1:ℂ)*(F₁*v)=(k:ℂ)*(1+((2*(0:ℝ)^2*(0:ℝ):ℝ):ℂ)*Complex.I) := by
      simp [hTan]
    have h₀ := conformalPolarLipNormal_hasDerivAt
      (ω:=(1:ℂ)) (r:=0) (β:=0) (speed:=k) (σ:=e) hF ht
    have hq : HasDerivAt (Q e) (((e*k:ℝ):ℂ)*Complex.I) 0 := by
      simpa [Q] using h₀
    have H : HasDerivAt (fun t => (Q e t).im) ((((e*k:ℝ):ℂ)*Complex.I).im) 0 :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0:ℝ) hq
    simpa [Complex.mul_im] using H
  have hLess (e : ℝ) (he : 0 < e) :
      ∀ᶠ t in 𝓝[>] (0:ℝ), (Q e t).im < (F w).im := by
    simpa only [h0 e] using parallel_im_decreasing_right (hDer e) (mul_neg_of_pos_of_neg he hk)
  have hMore (e : ℝ) (he : e < 0) :
      ∀ᶠ t in 𝓝[>] (0:ℝ), (F w).im < (Q e t).im := by
    simpa only [h0 e] using parallel_im_increasing_right (hDer e) (mul_pos_of_neg_of_neg he hk)
  have hPos (e : ℝ) (h : 0<(F w).im) : ∀ᶠ t in 𝓝[>] (0:ℝ), 0<(Q e t).im := by
    have ht := (hDer e).continuousAt.tendsto.mono_left
      (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
    rw [h0 e] at ht
    exact ht.eventually (Ioi_mem_nhds h)
  have hNeg (e : ℝ) (h : (F w).im<0) : ∀ᶠ t in 𝓝[>] (0:ℝ), (Q e t).im<0 := by
    have ht := (hDer e).continuousAt.tendsto.mono_left
      (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
    rw [h0 e] at ht
    exact ht.eventually (Iio_mem_nhds h)
  have hup_in (e : ℝ) (he : 0<e) (h : (F w).im=m) :
      ∀ᶠ t in 𝓝[>] (0:ℝ), endpointHorizontalStripRegion tipUpper m (Q e t)=some tipUpper := by
    filter_upwards [hLess e he,hPos e (h.symm ▸ hm)] with t ht hp
    have hL : (Q e t).im < m := ht.trans_le h.le
    simp [endpointHorizontalStripRegion,hp,hL]
  have hup_out (e : ℝ) (he : e<0) (h : (F w).im=m) :
      ∀ᶠ t in 𝓝[>] (0:ℝ), endpointHorizontalStripRegion tipUpper m (Q e t)=none := by
    filter_upwards [hMore e he,hPos e (h.symm ▸ hm)] with t ht hp
    have hL : m ≤ (Q e t).im := by rw [←h]; exact ht.le
    simp [endpointHorizontalStripRegion,not_lt.mpr hL,not_lt.mpr hp.le]
  have hlow_in (e : ℝ) (he : e<0) (h : (F w).im= -m) :
      ∀ᶠ t in 𝓝[>] (0:ℝ), endpointHorizontalStripRegion tipUpper m (Q e t)=some (!tipUpper) := by
    filter_upwards [hMore e he,hNeg e (h.symm ▸ neg_lt_zero.mpr hm)] with t ht hp
    have hL : -m < (Q e t).im := by rw [←h]; exact ht
    simp [endpointHorizontalStripRegion,not_lt.mpr hp.le,hp,hL]
  have hlow_out (e : ℝ) (he : 0<e) (h : (F w).im= -m) :
      ∀ᶠ t in 𝓝[>] (0:ℝ), endpointHorizontalStripRegion tipUpper m (Q e t)=none := by
    filter_upwards [hLess e he,hNeg e (h.symm ▸ neg_lt_zero.mpr hm)] with t ht hp
    have hL : (Q e t).im ≤ -m := ht.le.trans h.le
    simp [endpointHorizontalStripRegion,not_lt.mpr hp.le,not_lt.mpr hL]
  cases tipUpper <;> cases right
  · have h : (F w).im= -m := by simpa [endpointLensUpper,lensHeight] using hHeight
    exact ⟨by simpa [σ,Z,Q] using hlow_out 1 (by norm_num) h,
      by simpa [σ,Z,Q] using hlow_in (-1) (by norm_num) h⟩
  · have h : (F w).im=m := by simpa [endpointLensUpper,lensHeight] using hHeight
    exact ⟨by simpa [σ,Z,Q] using hup_in 1 (by norm_num) h,
      by simpa [σ,Z,Q] using hup_out (-1) (by norm_num) h⟩
  · have h : (F w).im=m := by simpa [endpointLensUpper,lensHeight] using hHeight
    exact ⟨by simpa [σ,Z,Q] using hup_out (-1) (by norm_num) h,
      by simpa [σ,Z,Q] using hup_in 1 (by norm_num) h⟩
  · have h : (F w).im= -m := by simpa [endpointLensUpper,lensHeight] using hHeight
    exact ⟨by simpa [σ,Z,Q] using hlow_in (-1) (by norm_num) h,
      by simpa [σ,Z,Q] using hlow_out 1 (by norm_num) h⟩

set_option maxHeartbeats 1400000 in
theorem PhysicalEndpointInverseCertificate.actual_parallel_model_normal_signed_banks
    {A : ℂ} {L : ℂ → ℂ} {R S dlo dhi K ρ c₁ C₁ stop s : ℝ}
    (D : PhysicalEndpointInverseCertificate A L R S dlo dhi K) (tipUpper right : Bool)
    (hρ : 0 < ρ) (hc : 0 < c₁) (hC : 0 < C₁) (hSmall : 2*c₁ ≤ C₁)
    (hdlo : 0 < dlo) (hdhi : 0 < dhi) (hStop : 2*(C₁*ρ) ≤ stop) (hS : stop < S)
    (hF : AnalyticOnNhd ℂ L (ball (0:ℂ) R)) :
    let bank := endpointLensUpper tipUpper right
    let d := C₁*ρ
    let vv := d8PhysicalLensTurnD D.Z₁ ρ c₁ C₁ bank
    let W := cauchyCurveArclengthParam (fun t => D.Z (lensTransition ρ c₁ C₁ bank t)) vv (2*d) (d/2) S
    let V := cauchyCurveArclengthTangent vv (2*d) (d/2) S
    let σ : ℝ := if tipUpper then -1 else 1
    let Z (τ t : ℝ) := L (openedLipPhysicalNormal (W s) (V s) (σ*τ) t-A)
    s∈Ioo 0 (cauchyCurveArclength vv (2*d) stop) →
      (∀ᶠ t in 𝓝[>] (0:ℝ), endpointHorizontalStripRegion tipUpper (c₁*ρ) (Z 1 t)=
         (if right then some false else none)) ∧
      (∀ᶠ t in 𝓝[>] (0:ℝ), endpointHorizontalStripRegion tipUpper (c₁*ρ) (Z (-1) t)=
         (if right then none else some true)) := by
  intro bank d vv W V σ Z hs
  obtain ⟨_,hChart,_,hDer,hTan,hNeg⟩ := D.parallel_arclength_chart_vector bank hρ hc hC
    hSmall hdlo hdhi hStop hS hF (s:=s) hs
  have hHeight : (L (W s-A)).im=lensHeight (c₁*ρ) (endpointLensUpper tipUpper right) := by
    rw [hChart,lensHorizontal_im]
  exact endpointHorizontalStripRegion_normal_signed_banks tipUpper right
    (mul_pos hc hρ) hNeg hDer hTan hHeight

end Nuttall.DeficitI
