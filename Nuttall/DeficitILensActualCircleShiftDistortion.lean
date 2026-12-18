import Nuttall.DeficitILensActualCircleChartGuards

/-! The actual same-model-radius outward reference lies far enough
from the endpoint to use the existing D7 quantitative exit cap.
The resulting `(U V)^(3/2)` loss is the literal shared C budget. -/
namespace Nuttall.DeficitI

open Complex Set Metric
open Nuttall.DeficitI.LensCommonCollar

noncomputable section

set_option autoImplicit false

/-- No new distortion constant: same D, same circle radius and same
reference radius give `ρ / (U V) ≤ t`. -/
theorem actual_circle_matched_outward_parameter_lower
    {q : Scales} {A w u : ℂ} {L F F₁ F₂ : ℂ→ℂ} {σ dlo dhi ρ t : ℝ}
    (D : PhysicalEndpointInverseCertificate A L q.R q.S dlo dhi q.K)
    (C : Chart q A F F₁ F₂ D.Z D.Z₁ σ)
    (hU : q.U=(10/9:ℝ)*dhi) (hρ : 0<ρ)
    (hρR : 2*ρ≤q.R) (hρS : q.U*(2*ρ)≤q.S) (hu : ‖u‖=1)
    (ht : t∈Ioo 0 (2*ρ)) (hw : ‖w-A‖=ρ)
    (hRadius : ‖F (A+t•u)‖=‖F w‖) :
    ρ/(q.U*q.V)≤t := by
  let v := A+t•u
  have hv : ‖v-A‖=t := by
    simp only [v,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1.le,hu,mul_one]
  have hW (z : ℂ) (hz : ‖z-A‖≤2*ρ) :
      z∈closedBall A q.R ∧ F z∈closedBall (0:ℂ) q.S := by
    have hZ : z∈closedBall A q.R := by
      rw [mem_closedBall,dist_eq_norm]
      exact hz.trans hρR
    refine ⟨hZ,?_⟩
    rw [mem_closedBall,dist_zero_right]
    exact (C.forward_norm_le_dist_tip hZ).trans
      ((mul_le_mul_of_nonneg_left hz q.U_pos.le).trans hρS)
  obtain ⟨hwR,hwS⟩ := hW w (by rw [hw]; linarith only [hρ])
  obtain ⟨hvR,hvS⟩ := hW v (hv.trans_le ht.2.le)
  have hS : 0≤q.S := (q.t₀_pos.trans (q.t₀_lt_t₁.trans q.t₁_lt_S)).le
  have h0 : (0:ℂ)∈closedBall (0:ℂ) q.S := mem_closedBall_self hS
  have Hρ := C.distortion 0 h0 (F w) hwS
  rw [D.zero,C.left w hwR hwS,hw,sub_zero] at Hρ
  have Ht := (D.distortion 0 h0 (F v) hvS).1
  rw [D.zero,C.left v hvR hvS,hv,sub_zero,←hU] at Ht
  have H := (div_le_iff₀ q.U_pos).1 Ht
  change ‖F v‖=‖F w‖ at hRadius
  rw [hRadius] at H
  apply (div_le_iff₀ (mul_pos q.U_pos q.V_pos)).2
  calc
    ρ ≤ q.V*‖F w‖ := Hρ
    _ ≤ q.V*(t*q.U) := mul_le_mul_of_nonneg_left H q.V_pos.le
    _ = t*(q.U*q.V) := by ring

/-- The exact D7 real-phase cap, once the signed same-radius
comparison has selected the genuine decaying reference and B's
ordinary vertical estimate is applied there. This lemma only
rescales the existing constants; it does not re-prove that
vertical estimate or infer the phase comparison from norms. -/
theorem d7_same_radius_reference_cap
    {ρ t U V κ ε : ℝ} {φ φRef : ℂ}
    (hρ : 0<ρ) (hU : 0<U) (hV : 0<V) (hκ : 0≤κ) (hε : 0≤ε)
    (ht : ρ/(U*V)≤t) (ht₁ : t≤1)
    (hPhase : φ.re≤φRef.re)
    (hVertical : φRef.re≤ -κ*ε*min (t^(3/2:ℝ)) t) :
    φ.re≤ -((κ/(U*V)^(3/2:ℝ))*ε*ρ^(3/2:ℝ)) := by
  have hUV := mul_pos hU hV
  let r := ρ/(U*V)
  have hr : 0<r := div_pos hρ hUV
  have hrt : r≤t := ht
  have hr₁ : r≤1 := hrt.trans ht₁
  have hMin : r^(3/2:ℝ)≤min (t^(3/2:ℝ)) t :=
    le_min (Real.rpow_le_rpow hr.le hrt (by norm_num))
      ((Real.rpow_le_self_of_le_one hr.le hr₁ (by norm_num : (1:ℝ)≤3/2)).trans hrt)
  calc
    φ.re ≤ φRef.re := hPhase
    _ ≤ -κ*ε*min (t^(3/2:ℝ)) t := hVertical
    _ ≤ -κ*ε*r^(3/2:ℝ) :=
      mul_le_mul_of_nonpos_left hMin (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hκ) hε)
    _ = -((κ/(U*V)^(3/2:ℝ))*ε*ρ^(3/2:ℝ)) := by
      rw [show r=ρ/(U*V) from rfl,Real.div_rpow hρ.le hUV.le]
      ring

end

#print axioms Nuttall.DeficitI.actual_circle_matched_outward_parameter_lower
#print axioms Nuttall.DeficitI.d7_same_radius_reference_cap

end Nuttall.DeficitI
