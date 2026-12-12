import Nuttall.DeficitIMellinActualTurnSelectedHorizontalIntegrable
import Nuttall.DeficitIMellinActualRegularEventComplementFlux

namespace Nuttall.DeficitI
open Complex Set Metric Filter LensEndpointAngles LensCommonCollar LensPhysicalOrientation TruncatedDeformation CurvedRoot OuterLog HomogeneousRow
open PhysicalCutClearance SzegoLocalTubeBound MeasureTheory
open scoped Topology Matrix Interval
noncomputable section

set_option maxHeartbeats 5000000 in
/-- The ordinary two-bank horizontal flux at a native through-root
has one limit from both radial sides. The left and right banks are
retained with their actual order; the common value is not set to zero. -/
theorem PhysicalEndpointInverseCertificate.actual_turn_through_root_selected_horizontal_flux
    {q : LensCommonCollar.Scales} {A : ℂ} {L F₁ F₂ : ℂ→ℂ}
    {ρ dlo dhi ℓ t₀ r : ℝ}
    (D : PhysicalEndpointInverseCertificate A L q.R q.S dlo dhi q.K)
    (tipUpper right : Bool)
    (CD : LensCommonCollar.Chart q A (fun z => L (z-A)) F₁ F₂ D.Z D.Z₁ (if tipUpper then 1 else -1))
    (hρ : 0<ρ) (hsmall : 2*q.c₁≤q.C₁) (hCap : 2*(q.C₁*ρ)<q.S)
    (ht₀ : t₀∈Ioo (q.C₁*ρ) (2*(q.C₁*ρ)))
    {a b u h R₀ lam dTube δTube Kmax Mtube Xr Lt ηt B Gcap : ℝ} {χ : ℝ→ℝ}
    {U V W : Set ℂ} {Q : Set ℂ}
    {n p : ℕ} (hn : 0<n) (t : ℝ)
    (hX : 0<Real.pi*Real.exp (4*t)) (coef : Fin p→ℂ)
    (hu : 0<u) (hh : 0<h) (hb : 0<b) (ha : a=u-h) (hb₂ : b^2=4*u*h)
    (hDegree : (n:ℝ)*lam=(p:ℝ))
    (HT : PhysicalCutTubeClearance a δTube Kmax dTube ρ Mtube 128 (curvedCut b χ))
    (HS : SzegoLocalTubeData a b Xr Lt ηt B Gcap χ (deriv χ) (weightLog dTube) U V W)
    (ell w : ℂ) (xL xR : ℝ) (left rightTag : Option Bool) (hComp : IsCompact Q) :
    let P := fun r : ℝ => D.Z (lensTransition ρ q.c₁ q.C₁ (endpointLensUpper tipUpper right) r)
    let z₀ := P t₀
    let ε := (mellinW n (Real.pi*Real.exp (4*t)) hn hX)⁻¹
    let d := 4*(n:ℝ)*ε
    let F := fun z => L (z-A)
    let θ := lensTurnAngleAtSq ρ q.c₁ q.C₁
    let label := fun z => endpointTwoLipAngularRegion tipUpper θ (F z)
    let raw := fun tag z => physicalMellinLensRow tag n p a b u h R₀ lam d ε χ coef ell z
      ᵥ* physicalMellinOuterModelInv a b d χ z
    let Z := fun x y : ℝ => (x:ℂ)+(y:ℂ)*I
    xL<z₀.re → z₀.re<xR →
    (∀ z∈Q, z∈closedBall A q.R ∧ F z∈Complex.slitPlane ∧
      ‖F z‖∈Icc (q.C₁*ρ) (2*(q.C₁*ρ)) ∧
      z∉range (physicalMomentPoint a b χ) ∧ z≠w ∧ 128 ≤ d*z.re) →
    (∀ᶠ r in 𝓝 t₀, ∀ x∈Icc xL xR, Z x (P r).im ∈ Q) →
    (∀ᶠ r in 𝓝[({t₀} : Set ℝ)ᶜ] t₀,
      (∀ x∈Ioo xL (P r).re, label (Z x (P r).im)=left) ∧
      (∀ x∈Ioo (P r).re xR, label (Z x (P r).im)=rightTag)) →
    dTube=d → 128 ≤ d*a →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial coef) (scaledMellinWeight n t d)) →
    ∀ j : Fin 2,
      let S := fun z => raw (label z) z j/(z-w)
      let FL := fun z => raw left z j/(z-w)
      let FR := fun z => raw rightTag z j/(z-w)
      let f := fun r => graphHorizontal S (P r).im xL xR
      let lim := graphHorizontal FL z₀.im xL z₀.re + graphHorizontal FR z₀.im z₀.re xR
      Tendsto f (𝓝[({t₀} : Set ℝ)ᶜ] t₀) (𝓝 lim) := by
  intro P z₀ ε d F θ label raw Z hXL hXR hGuard hFit hLabels hdEq hBase hInt j S FL FR f lim
  let l := 𝓝[({t₀} : Set ℝ)ᶜ] t₀
  have hC : 0<q.C₁ := q.c₁_pos.trans_le (by linarith only [hsmall,q.c₁_pos])
  let side := endpointLensUpper tipUpper right
  have hT : LensTransitionRange ρ q.c₁ q.C₁ t₀ :=
    ⟨hρ,q.c₁_pos,hC,hsmall,ht₀.1.le,ht₀.2.le⟩
  have hn₀ : ‖lensTransition ρ q.c₁ q.C₁ side t₀‖=t₀ :=
    lensPoint_norm t₀ side _ ((mul_pos hC hρ).le.trans ht₀.1.le)
  have hm : lensTransition ρ q.c₁ q.C₁ side t₀ ∈ closedBall (0:ℂ) q.S := by
    simpa only [Metric.mem_closedBall,dist_zero_right,hn₀] using ht₀.2.le.trans hCap.le
  have hPC : ContinuousAt P t₀ :=
    (CD.inverse _ hm).1.continuousAt.comp (lensTransition_jet hT side).1.continuousAt
  have hXt : Tendsto (fun r => (P r).re) (𝓝 t₀) (𝓝 z₀.re) :=
    (Complex.continuous_re.continuousAt.comp hPC).tendsto
  have hYt : Tendsto (fun r => (P r).im) l (𝓝 z₀.im) :=
    (Complex.continuous_im.continuousAt.comp hPC).tendsto.mono_left nhdsWithin_le_nhds
  have hXt' : Tendsto (fun r => (P r).re) l (𝓝 z₀.re) :=
    hXt.mono_left nhdsWithin_le_nhds
  have hOrd : ∀ᶠ r in l, (P r).re ∈ Ioo xL xR :=
    hXt'.eventually (Ioo_mem_nhds hXL hXR)
  have hFit' : ∀ᶠ r in l, ∀ x∈Icc xL xR, Z x (P r).im∈Q :=
    hFit.filter_mono nhdsWithin_le_nhds
  have hFit₀ : ∀ x∈Icc xL xR, Z x z₀.im∈Q :=
    Filter.Eventually.self_of_nhds hFit
  have hInterp {y v₁ v₂ : ℝ} (hY : ∀ x∈Icc xL xR, Z x y∈Q)
      (h₁ : xL ≤ v₁) (h₂ : v₁ ≤ v₂) (h₃ : v₂ ≤ xR) :
      ∀ s∈Icc (0:ℝ) 1, (v₁:ℂ)+(s:ℂ)*((v₂:ℂ)-(v₁:ℂ))+(y:ℂ)*I∈Q := by
    intro s hs
    have h₀ : 0 ≤ s*(v₂-v₁) := mul_nonneg hs.1 (sub_nonneg.mpr h₂)
    have h₁' : s*(v₂-v₁) ≤ v₂-v₁ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hs.2 (sub_nonneg.mpr h₂)
    have hx₁ : xL ≤ v₁+s*(v₂-v₁) := by linarith only [h₁,h₀]
    have hx₂ : v₁+s*(v₂-v₁) ≤ xR := by linarith only [h₃,h₁']
    simpa only [Z,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_sub] using
      hY _ ⟨hx₁,hx₂⟩
  have hPL : ∀ᶠ r in l, ∀ s∈Icc (0:ℝ) 1,
      (xL:ℂ)+(s:ℂ)*(((P r).re:ℂ)-(xL:ℂ))+((P r).im:ℂ)*I∈Q := by
    filter_upwards [hOrd,hFit'] with r ho hq
    exact hInterp hq le_rfl ho.1.le ho.2.le
  have hPR : ∀ᶠ r in l, ∀ s∈Icc (0:ℝ) 1,
      ((P r).re:ℂ)+(s:ℂ)*((xR:ℂ)-((P r).re:ℂ))+((P r).im:ℂ)*I∈Q := by
    filter_upwards [hOrd,hFit'] with r ho hq
    exact hInterp hq ho.1.le ho.2.le le_rfl
  have hOff : ∀ z∈Q, z∉range (physicalMomentPoint a b χ) :=
    fun z hz => (hGuard z hz).2.2.2.1
  have hClear : ∀ z∈Q, 128 ≤ d*z.re := fun z hz => (hGuard z hz).2.2.2.2.2
  have hW : w∉Q := fun hw => (hGuard w hw).2.2.2.2.1 rfl
  have hLt : Tendsto (fun r => graphHorizontal FL (P r).im xL (P r).re) l
      (𝓝 (graphHorizontal FL z₀.im xL z₀.re)) :=
    actual_mellin_fixed_label_moving_horizontal_regular_complement
      (R:=R₀) hn t hX coef hu hh hb hρ.le ha hb₂ hDegree HT HS ell w left
      hComp hW hOff tendsto_const_nhds hXt' hYt hPL
      (hInterp hFit₀ le_rfl hXL.le hXR.le) hdEq hBase hClear hInt j
  have hRt : Tendsto (fun r => graphHorizontal FR (P r).im (P r).re xR) l
      (𝓝 (graphHorizontal FR z₀.im z₀.re xR)) :=
    actual_mellin_fixed_label_moving_horizontal_regular_complement
      (R:=R₀) hn t hX coef hu hh hb hρ.le ha hb₂ hDegree HT HS ell w rightTag
      hComp hW hOff hXt' tendsto_const_nhds hYt hPR
      (hInterp hFit₀ hXL.le hXR.le le_rfl) hdEq hBase hClear hInt j
  apply (hLt.add hRt).congr'
  filter_upwards [hOrd,hFit',hLabels] with r ho hq htags
  have hIntS : IntervalIntegrable (fun x => S (Z x (P r).im)) volume xL xR :=
    actual_mellin_native_turn_selected_horizontal_intervalIntegrable
      (R:=R₀) (y:=(P r).im) hn t hX coef CD tipUpper right hu hh hb hρ hsmall
      ha hb₂ hDegree (ho.1.le.trans ho.2.le) HT HS ell w
      (fun x hx => let h := hGuard _ (hq x hx); ⟨h.1,h.2.1,h.2.2.1⟩)
      (fun x hx => (hGuard _ (hq x hx)).2.2.2) hdEq hBase hInt j
  have hIL : IntervalIntegrable (fun x => S (Z x (P r).im)) volume xL (P r).re :=
    hIntS.mono_set (by
      rw [uIcc_of_le ho.1.le,uIcc_of_le (ho.1.le.trans ho.2.le)]
      exact Icc_subset_Icc_right ho.2.le)
  have hIR : IntervalIntegrable (fun x => S (Z x (P r).im)) volume (P r).re xR :=
    hIntS.mono_set (by
      rw [uIcc_of_le ho.2.le,uIcc_of_le (ho.1.le.trans ho.2.le)]
      exact Icc_subset_Icc_left ho.1.le)
  have eL : graphHorizontal S (P r).im xL (P r).re =
      graphHorizontal FL (P r).im xL (P r).re := by
    apply intervalIntegral.integral_congr_Ioo_of_le ho.1.le
    intro x hx
    change raw (label (Z x (P r).im)) (Z x (P r).im) j/(Z x (P r).im-w) =
      raw left (Z x (P r).im) j/(Z x (P r).im-w)
    rw [htags.1 x hx]
  have eR : graphHorizontal S (P r).im (P r).re xR =
      graphHorizontal FR (P r).im (P r).re xR := by
    apply intervalIntegral.integral_congr_Ioo_of_le ho.2.le
    intro x hx
    change raw (label (Z x (P r).im)) (Z x (P r).im) j/(Z x (P r).im-w) =
      raw rightTag (Z x (P r).im) j/(Z x (P r).im-w)
    rw [htags.2 x hx]
  rw [← eL, ← eR]
  exact intervalIntegral.integral_add_adjacent_intervals hIL hIR

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.PhysicalEndpointInverseCertificate.actual_turn_through_root_selected_horizontal_flux
