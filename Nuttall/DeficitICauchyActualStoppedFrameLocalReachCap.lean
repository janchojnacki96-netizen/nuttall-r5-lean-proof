import Nuttall.DeficitICauchyActualStoppedFramePair

/-! Individual actual frame reach and scalar cap on the same
stopped physical geometry. This is the one-frame projection
needed when the other source is a new radial continuation. -/

open Complex Set Metric
open Nuttall.DeficitI.LensCommonCollar
noncomputable section
namespace Nuttall.DeficitI

theorem d8ActualStoppedFrame_localReachAndCap
    {q : Scales} (E : CauchyLensEndpointAssemblyData)
    {F Fc Fc₁ Fc₂ : ℂ → ℂ} {dlo dhi ρ b ε : ℝ}
    (D : PhysicalEndpointInverseCertificate E.chart.tip F q.R q.S dlo dhi q.K)
    (C : Chart q E.chart.tip Fc Fc₁ Fc₂ D.Z D.Z₁ ε)
    (hLin : E.chart.linear = D.Z₁ 0)
    (hCE : E.C = max 1 ((9/8 : ℝ)*‖D.Z₁ 0‖*q.C₁))
    (hρE : E.ρ = ρ) (hρ : ρ ∈ Ioc 0 q.ρmax) (hρb : ρ ≤ b)
    (hStop : ∀ j, (E.collar j).stop = q.C₁*ρ)
    (hDepth : q.V*q.S ≤ b) :
    E.C ≤ max 1 ((9/8 : ℝ)*q.V*q.C₁) ∧ E.radialReach ≤ b := by
  let K := (9/8 : ℝ)*q.V*q.C₁
  let Cf := max 1 K
  have hS : 0 < q.S := q.t₀_pos.trans (q.t₀_lt_t₁.trans q.t₁_lt_S)
  have hSpeed : ‖D.Z₁ 0‖ ≤ q.V := C.inverse_speed (mem_ball_self hS)
  have hE : E.C ≤ Cf := by
    rw [hCE]
    exact max_le (le_max_left _ _) ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hSpeed (by norm_num)) q.C₁_nonneg).trans (le_max_right _ _))
  have hLinCap : (9/8 : ℝ)*‖E.chart.linear‖*q.C₁ ≤ E.C := by
    rw [hLin,hCE]
    exact le_max_right _ _
  have hReach : E.radialReach ≤ E.C*E.ρ := E.radialReach_le_of_model_stops
    (fun j => by rw [hStop j,hρE]) E.C_ge hLinCap
  have hCut := q.transition_radius hρ
  unfold Scales.lower at hCut
  have hKV : K*ρ ≤ b := by
    calc
      _ = (9/16 : ℝ)*(q.V*(2*(q.C₁*ρ))) := by dsimp only [K]; ring
      _ ≤ (9/16 : ℝ)*(q.V*(q.t₀/2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hCut q.V_pos.le) (by norm_num)
      _ = (9/32 : ℝ)*(q.V*q.t₀) := by ring
      _ ≤ q.V*q.t₀ := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right
          (show (9/32 : ℝ) ≤ 1 by norm_num) (mul_nonneg q.V_pos.le q.t₀_pos.le)
      _ ≤ q.V*q.S := mul_le_mul_of_nonneg_left (q.t₀_lt_t₁.trans q.t₁_lt_S).le q.V_pos.le
      _ ≤ b := hDepth
  have hCf : Cf*E.ρ ≤ b := by
    rw [hρE]
    by_cases h : 1 ≤ K
    · simpa only [Cf,max_eq_right h] using hKV
    · simpa only [Cf,max_eq_left (le_of_not_ge h),one_mul] using hρb
  exact ⟨hE,hReach.trans ((mul_le_mul_of_nonneg_right hE E.ρ_pos.le).trans hCf)⟩

end Nuttall.DeficitI
