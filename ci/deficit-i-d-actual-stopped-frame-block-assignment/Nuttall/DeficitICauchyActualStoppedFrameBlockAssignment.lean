import Nuttall.DeficitICauchyActualNativeFrameBlocks
import Nuttall.DeficitICauchyActualStoppedFramePair

/-! Actual physical two-frame quantitative block assignment:
normalizations and true source signs are not changed, and the
uniform cap is taken from the explicit physical frame choice on
the common C radius. This covers every pair of two frame parents,
not only the finite corners of the 54-piece frame matrix. -/

noncomputable section

open Complex Set Metric
open Nuttall.DeficitI.LensCommonCollar

namespace Nuttall.DeficitI

theorem d8ActualStoppedFrames_native_blockAssignment
    {q : Scales} (E : Bool → CauchyLensEndpointAssemblyData)
    {FU FUL FUU FL FLL FLU : ℂ → ℂ} {dhi dlo a b ρ : ℝ}
    (U : PhysicalEndpointInverseCertificate (E true).chart.tip FU q.R q.S dlo dhi q.K)
    (L : PhysicalEndpointInverseCertificate (E false).chart.tip FL q.R q.S dlo dhi q.K)
    (DU : Chart q (E true).chart.tip (fun z => FU (z-(E true).chart.tip)) FUL FUU U.Z U.Z₁ 1)
    (DL : Chart q (E false).chart.tip (fun z => FL (z-(E false).chart.tip)) FLL FLU L.Z L.Z₁ (-1))
    (hA : (E true).chart.tip = d8CircleCenter a b true)
    (hB : (E false).chart.tip = d8CircleCenter a b false)
    (hoU : (E true).o = I) (hoL : (E false).o = -I)
    (hLinU : (E true).chart.linear = U.Z₁ 0) (hLinL : (E false).chart.linear = L.Z₁ 0)
    (hCU : (E true).C = max 1 ((9/8 : ℝ)*‖U.Z₁ 0‖*q.C₁))
    (hCL : (E false).C = max 1 ((9/8 : ℝ)*‖L.Z₁ 0‖*q.C₁))
    (hρU : (E true).ρ = ρ) (hρL : (E false).ρ = ρ)
    (hStopU : ∀ j, ((E true).collar j).stop = q.C₁*ρ)
    (hStopL : ∀ j, ((E false).collar j).stop = q.C₁*ρ)
    (hdhi : 0 < dhi) (hC : 2*dhi ≤ q.C₁)
    (hρ : ρ ∈ Ioc 0 q.ρmax) (hDepth : q.V*q.S ≤ b)
    (σ : Bool × CauchyLensEndpointPiece → ℂ) (hσ : ∀ p, ‖σ p‖ = 1) :
    let K := max 1 ((9/8 : ℝ)*q.V*q.C₁)
    let A := fun p : Bool × CauchyLensEndpointPiece => (E p.1).analyticSource p.2
    ∀ i j, i ≠ j → ∃ T : CauchyArcOp, ‖T‖ ≤ 104*K ∧
      CauchyEndpointBlockRep (A i).support (A j).support
        (A i).point (A j).point (A j).tangent (σ j) T := by
  intro K A
  have hS : 0 < q.S := q.t₀_pos.trans (q.t₀_lt_t₁.trans q.t₁_lt_S)
  have hUV : ‖U.Z₁ 0‖ ≤ q.V := DU.inverse_speed (mem_ball_self hS)
  have hLV : ‖L.Z₁ 0‖ ≤ q.V := DL.inverse_speed (mem_ball_self hS)
  have hAt : (E true).chart.tip.im = b := by
    rw [hA]
    simp [d8CircleCenter,cauchyD8CircleCenter,Complex.mul_im]
  have hBt : (E false).chart.tip.im = -b := by
    rw [hB]
    simp [d8CircleCenter,cauchyD8CircleCenter,Complex.mul_im]
  obtain ⟨hb,hUb,hLb,hGap⟩ := d8ActualStoppedFrames_exact_block_reach E U L DU DL hAt hBt
    hoU hoL hLinU hLinL hρU hρL hStopU hStopL hdhi hC hρ hDepth
  have hK₁ : 1 ≤ K := le_max_left _ _
  have hKU : (E true).C ≤ K := by
    rw [hCU]
    exact max_le hK₁ ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hUV (by norm_num)) q.C₁_nonneg).trans (le_max_right _ _))
  have hKL : (E false).C ≤ K := by
    rw [hCL]
    exact max_le hK₁ ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hLV (by norm_num)) q.C₁_nonneg).trans (le_max_right _ _))
  have hK : K ≤ 104*K := by
    have h : 0 ≤ K := zero_le_one.trans hK₁
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ 104 by norm_num) h
  have hCap (tip : Bool) : (E tip).cap ≤ 104*K := by
    change 104*(E tip).C ≤ 104*K
    cases tip
    · exact mul_le_mul_of_nonneg_left hKL (by norm_num)
    · exact mul_le_mul_of_nonneg_left hKU (by norm_num)
  intro i j h
  rcases i with ⟨ti,i⟩
  rcases j with ⟨tj,j⟩
  cases ti <;> cases tj
  · have hij : i ≠ j := fun e => h (by cases e; rfl)
    obtain ⟨T,hT,hTR⟩ := (E false).offdiag_native hij (hσ (false,j))
    exact ⟨T,hT.trans (hCap false),hTR⟩
  · obtain ⟨_,T,_,hT,_,hTR⟩ := d8PhysicalEndpointFrames_native_crossOperators
      (E true) (E false) a b ρ hb hρU hρL hA hB hoU hoL hUb hLb hGap hKU hKL
      j i (hσ (false,i)) (hσ (true,j))
    exact ⟨T,hT.trans hK,hTR⟩
  · obtain ⟨T,_,hT,_,hTR,_⟩ := d8PhysicalEndpointFrames_native_crossOperators
      (E true) (E false) a b ρ hb hρU hρL hA hB hoU hoL hUb hLb hGap hKU hKL
      i j (hσ (false,j)) (hσ (true,i))
    exact ⟨T,hT.trans hK,hTR⟩
  · have hij : i ≠ j := fun e => h (by cases e; rfl)
    obtain ⟨T,hT,hTR⟩ := (E true).offdiag_native hij (hσ (true,j))
    exact ⟨T,hT.trans (hCap true),hTR⟩

end Nuttall.DeficitI
