import Nuttall.DeficitICauchyEndpointFramePair
import Nuttall.DeficitILensCommonCollar
import Nuttall.DeficitIPhysicalChartQuantitativeInverse

/-! The final two native endpoint frames are disjoint on the same
admissible C scale. This discharges the cross-frame reach budget
using q.transition_radius, actual inverse speed, and the true
common Mellin height, without choosing a second smaller contour. -/

noncomputable section

open Complex Set Metric
open Nuttall.DeficitI.LensCommonCollar

namespace Nuttall.DeficitI

theorem d8ActualStoppedFrames_exact_block_reach
    {q : Scales} (E : Bool → CauchyLensEndpointAssemblyData)
    {FU FUL FUU FL FLL FLU : ℂ → ℂ} {dhi dlo b ρ : ℝ}
    (U : PhysicalEndpointInverseCertificate (E true).chart.tip FU q.R q.S dlo dhi q.K)
    (L : PhysicalEndpointInverseCertificate (E false).chart.tip FL q.R q.S dlo dhi q.K)
    (DU : Chart q (E true).chart.tip (fun z => FU (z-(E true).chart.tip)) FUL FUU U.Z U.Z₁ 1)
    (DL : Chart q (E false).chart.tip (fun z => FL (z-(E false).chart.tip)) FLL FLU L.Z L.Z₁ (-1))
    (hA : (E true).chart.tip.im = b) (hB : (E false).chart.tip.im = -b)
    (hoU : (E true).o = I) (hoL : (E false).o = -I)
    (hLinU : (E true).chart.linear = U.Z₁ 0) (hLinL : (E false).chart.linear = L.Z₁ 0)
    (hρU : (E true).ρ = ρ) (hρL : (E false).ρ = ρ)
    (hStopU : ∀ j, ((E true).collar j).stop = q.C₁*ρ)
    (hStopL : ∀ j, ((E false).collar j).stop = q.C₁*ρ)
    (hdhi : 0 < dhi) (hC : 2*dhi ≤ q.C₁)
    (hρ : ρ ∈ Ioc 0 q.ρmax) (hDepth : q.V*q.S ≤ b) :
    0 < b ∧ (E true).ρ ≤ b ∧ (E false).ρ ≤ b ∧
      (∀ z ∈ (E true).closedEnvelope, ∀ w ∈ (E false).closedEnvelope, b ≤ ‖z-w‖) := by
  have hS : 0 < q.S := q.t₀_pos.trans (q.t₀_lt_t₁.trans q.t₁_lt_S)
  have hb : 0 < b := (mul_pos q.V_pos hS).trans_le hDepth
  have hUV : ‖U.Z₁ 0‖ ≤ q.V := DU.inverse_speed (mem_ball_self hS)
  have hLV : ‖L.Z₁ 0‖ ≤ q.V := DL.inverse_speed (mem_ball_self hS)
  let K := (9/8 : ℝ)*q.V*q.C₁
  have hProd : 2 ≤ q.V*q.C₁ := by
    calc
      2 = dhi⁻¹*(2*dhi) := by field_simp [hdhi.ne'] <;> ring
      _ ≤ q.V*q.C₁ :=
        mul_le_mul (U.centerSpeedLower.trans hUV) hC (by positivity) q.V_pos.le
  have hK : 1 ≤ K := by dsimp only [K]; nlinarith only [hProd]
  have hKUp : (9/8 : ℝ)*‖(E true).chart.linear‖*q.C₁ ≤ K := by
    rw [hLinU]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hUV (by norm_num)) q.C₁_nonneg
  have hKDown : (9/8 : ℝ)*‖(E false).chart.linear‖*q.C₁ ≤ K := by
    rw [hLinL]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLV (by norm_num)) q.C₁_nonneg
  have hEpU (j : Bool) : ((E true).collar j).stop ≤ q.C₁*(E true).ρ := by
    rw [hStopU j,hρU]
  have hEpL (j : Bool) : ((E false).collar j).stop ≤ q.C₁*(E false).ρ := by
    rw [hStopL j,hρL]
  have hRad := q.transition_radius hρ
  unfold Scales.lower at hRad
  have hRad' := mul_le_mul_of_nonneg_left hRad q.V_pos.le
  have ht := mul_lt_mul_of_pos_left (q.t₀_lt_t₁.trans q.t₁_lt_S) q.V_pos
  have hSmall : K*(E true).ρ+K*(E false).ρ ≤ b := calc
    _ = (9/8 : ℝ)*(q.V*(2*(q.C₁*ρ))) := by rw [hρU,hρL]; dsimp only [K]; ring
    _ ≤ (9/8 : ℝ)*(q.V*(q.t₀/2)) :=
      mul_le_mul_of_nonneg_left hRad' (by norm_num)
    _ = (9/16 : ℝ)*(q.V*q.t₀) := by ring
    _ ≤ q.V*q.t₀ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (show (9/16 : ℝ) ≤ 1 by norm_num) (mul_nonneg q.V_pos.le q.t₀_pos.le)
    _ ≤ b := ht.le.trans hDepth
  have hKρU := mul_nonneg (zero_le_one.trans hK) (E true).ρ_pos.le
  have hKρL := mul_nonneg (zero_le_one.trans hK) (E false).ρ_pos.le
  have hUR : (E true).ρ ≤ K*(E true).ρ := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hK (E true).ρ_pos.le
  have hLR : (E false).ρ ≤ K*(E false).ρ := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hK (E false).ρ_pos.le
  refine ⟨hb,hUR.trans ((le_add_of_nonneg_right hKρL).trans hSmall),
    hLR.trans ((le_add_of_nonneg_left hKρU).trans hSmall),?_⟩
  intro z hz w hw
  exact d8PhysicalEndpointFrames_cross_gap (E true) (E false) hA hB hoU hoL
    hEpU hEpL hK hK hKUp hKDown hSmall hz hw

theorem d8ActualStoppedFrames_disjoint
    {q : Scales} (E : Bool → CauchyLensEndpointAssemblyData)
    {FU FUL FUU FL FLL FLU : ℂ → ℂ} {dhi dlo b ρ : ℝ}
    (U : PhysicalEndpointInverseCertificate (E true).chart.tip FU q.R q.S dlo dhi q.K)
    (L : PhysicalEndpointInverseCertificate (E false).chart.tip FL q.R q.S dlo dhi q.K)
    (DU : Chart q (E true).chart.tip (fun z => FU (z-(E true).chart.tip)) FUL FUU U.Z U.Z₁ 1)
    (DL : Chart q (E false).chart.tip (fun z => FL (z-(E false).chart.tip)) FLL FLU L.Z L.Z₁ (-1))
    (hA : (E true).chart.tip.im = b) (hB : (E false).chart.tip.im = -b)
    (hoU : (E true).o = I) (hoL : (E false).o = -I)
    (hLinU : (E true).chart.linear = U.Z₁ 0) (hLinL : (E false).chart.linear = L.Z₁ 0)
    (hρU : (E true).ρ = ρ) (hρL : (E false).ρ = ρ)
    (hStopU : ∀ j, ((E true).collar j).stop = q.C₁*ρ)
    (hStopL : ∀ j, ((E false).collar j).stop = q.C₁*ρ)
    (hdhi : 0 < dhi) (hC : 2*dhi ≤ q.C₁)
    (hρ : ρ ∈ Ioc 0 q.ρmax) (hDepth : q.V*q.S ≤ b) :
    Disjoint (E true).closedEnvelope (E false).closedEnvelope := by
  obtain ⟨hb,_,_,H⟩ := d8ActualStoppedFrames_exact_block_reach E U L DU DL hA hB hoU hoL hLinU hLinL
    hρU hρL hStopU hStopL hdhi hC hρ hDepth
  apply Set.disjoint_left.mpr
  intro z hz hw
  have h := H z hz z hw
  rw [sub_self,norm_zero] at h
  exact (not_le_of_gt hb) h

end Nuttall.DeficitI
