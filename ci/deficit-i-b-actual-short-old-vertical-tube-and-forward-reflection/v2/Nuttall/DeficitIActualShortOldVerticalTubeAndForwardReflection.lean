import Nuttall.DeficitIActualInternalAiryInterfacesReflection
import Nuttall.DeficitIActualOutgoingVerticalChartRadiusSq
import Nuttall.DeficitIPhysicalCutClearance

namespace Nuttall.DeficitI
open Complex Set Filter Metric TruncatedDeformation LensCommonCollar LensPhysicalOrientation
  PhysicalCutClearance CurvedRoot LensHorizontalOverlap
open scoped Topology ComplexConjugate
noncomputable section

/-- At the two literal short old verticals, the upper anchor is in
the same physical Mellin tube, the opposite disk is strictly clear,
and the lower forward chart agrees with reflection on an ordinary
ambient neighborhood. The inverse identity is the same canonical
identity on the common model ball, not an unrelated chart. -/
theorem actual_short_old_vertical_tube_and_forward_reflection
    (E : Bool→CauchyLensEndpointAssemblyData) (Q : Scales)
    (F F₁ F₂ Z Z₁ : Bool→ℂ→ℂ)
    {a b ρ t μ M : ℝ} {χ : ℝ→ℝ}
    (hTip : ∀ tip, (E tip).chart.tip=cartPoint a (sideSign tip*b))
    (hρE : ∀ tip, (E tip).ρ=ρ)
    (CU : Chart Q (cartPoint a b) (F true) (F₁ true) (F₂ true) (Z true) (Z₁ true) 1)
    (CL : Chart Q (cartPoint a (-b)) (F false) (F₁ false) (F₂ false) (Z false) (Z₁ false) (-1))
    (hInv : ∀ z∈ball (0:ℂ) Q.S, Z false (conj z)=conj (Z true z))
    (ht : t∈Ioo 0 ρ) (hρb : ρ<b) (hM : 1≤M)
    (hR : 2*ρ≤Q.R) (hS : Q.U*(2*ρ)≤Q.S) (hμ : 0<μ)
    (hAxis : μ*‖Z₁ true 0‖≤(-Z₁ true 0).re) (hAngle : Q.K*(2*ρ)<μ/Q.V)
    (hUpperTip : cartPoint a b ∈ curvedCut b χ) :
    let wU := cartPoint a (b+t)
    let wL := cartPoint a (-b-t)
    wU∈physicalCutTube (curvedCut b χ) (M*ρ) ∧
    (E false).ρ < ‖wU-(E false).chart.tip‖ ∧
    (E true).ρ < ‖wL-(E true).chart.tip‖ ∧
    (∀ᶠ z in 𝓝 wL, F false z=conj (F true (conj z))) := by
  intro wU wL
  have hρ : 0<ρ := ht.1.trans ht.2
  have hA (v : ℝ) : cartPoint a b + (v:ℂ)*I = cartPoint a (b+v) := by
    simp only [cartPoint,Complex.ofReal_add]
    ring
  have hCart : conj wL=wU := by
    apply Complex.ext
    · simp [wL,wU,Complex.conj_re,cartPoint_re]
    · simp [wL,wU,Complex.conj_im,cartPoint_im] <;> ring
  have hDist : ‖wU-cartPoint a b‖=t := by
    have hD : wU-cartPoint a b=(t:ℂ)*I := by rw [show wU=cartPoint a (b+t) from rfl,←hA]; ring
    rw [hD,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht.1,Complex.norm_I,mul_one]
  have hRadU : wU∈ball (cartPoint a b) Q.R := by
    rw [mem_ball,dist_eq_norm,hDist]
    linarith only [ht.2,hR,hρ]
  have ht' : t∈Ioo 0 (2*ρ) := ⟨ht.1,by linarith only [ht.2,hρ]⟩
  have hP := actual_outgoing_vertical_chart_regular_radius_packet
    (tip:=true) CU hρ hR hS hμ hAxis hAngle t ht'
  have hMod : F true wU∈ball (0:ℂ) Q.S := by
    simpa only [sideSign,if_true,one_mul,Complex.real_smul,hA,wU] using hP.1
  have hCU : ContinuousAt (F true) wU :=
    (CU.forward wU (ball_subset_closedBall hRadU)).1.continuousAt
  have hConj : Tendsto (conj : ℂ→ℂ) (𝓝 wL) (𝓝 wU) := by
    rw [←hCart]
    exact Complex.continuous_conj.continuousAt
  have hNear : ∀ᶠ z : ℂ in 𝓝 wL, conj z∈ball (cartPoint a b) Q.R :=
    hConj.eventually (isOpen_ball.mem_nhds hRadU)
  have hNearM : ∀ᶠ z : ℂ in 𝓝 wL, F true (conj z)∈ball (0:ℂ) Q.S :=
    (hCU.tendsto.comp hConj).eventually (isOpen_ball.mem_nhds hMod)
  refine ⟨?_,?_,?_,?_⟩
  · change infDist wU (curvedCut b χ) < M*ρ
    calc
      _ ≤ dist wU (cartPoint a b) := infDist_le_dist_of_mem hUpperTip
      _ = t := by rw [dist_eq_norm,hDist]
      _ < ρ := ht.2
      _ ≤ M*ρ := by simpa using mul_le_mul_of_nonneg_right hM hρ.le
  · rw [hρE false,hTip false]
    have hh : ((wU-cartPoint a (sideSign false*b)).im)=2*b+t := by
      simp only [Complex.sub_im,cartPoint_im,wU,sideSign,Bool.false_eq_true,if_false,neg_one_mul]
      ring
    have hb : 0<b := hρ.trans hρb
    have hDom : ρ < 2*b+t := by linarith only [ht.1,hρb,hb]
    exact hDom.trans_le (by rw [←hh]; exact (le_abs_self _).trans (Complex.abs_im_le_norm _))
  · rw [hρE true,hTip true]
    have hh : ((wL-cartPoint a (sideSign true*b)).im)=-(2*b+t) := by
      simp only [Complex.sub_im,cartPoint_im,wL,sideSign,if_true,one_mul]
      ring
    have hb : 0<b := hρ.trans hρb
    have hDom : ρ < 2*b+t := by linarith only [ht.1,hρb,hb]
    exact hDom.trans_le (by
      have hf : |(wL-cartPoint a (sideSign true*b)).im| = 2*b+t := by
        rw [hh,abs_neg,abs_of_nonneg (by linarith only [ht.1,hb])]
      rw [←hf]
      exact Complex.abs_im_le_norm _)
  · filter_upwards [hNear,hNearM] with z hz hm
    exact actual_forward_chart_conj_of_common_model_inverse CU CL hInv (ball_subset_closedBall hz) hm

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_short_old_vertical_tube_and_forward_reflection
