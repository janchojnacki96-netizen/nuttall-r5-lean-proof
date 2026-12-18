import Nuttall.DeficitIPhysicalChartQuantitativeInverse

/-! A single radius shrink suffices for the native short Airy collars.
The radius depends only on the existing fixed chart constants, not on
the particular physical inverse or the lens bank. -/

noncomputable section

open Set Metric

namespace Nuttall.DeficitI

/-- The sharp cancellation of one speed factor in curvature times
arclength leaves a single reciprocal of the center speed. Bound it
using the actual B derivative lower estimate. -/
theorem d8NativeEndpoint_shortBudget_of_uniform
    {A : ℂ} {F : ℂ → ℂ} {R S dlo dhi K C₁ ρ : ℝ}
    (D : PhysicalEndpointInverseCertificate A F R S dlo dhi K)
    (hS : 0 ≤ S) (hdhi : 0 < dhi) (hC : 0 ≤ C₁) (hρ : 0 ≤ ρ) :
    let M := K/((8/9 : ℝ)*dlo)^3;
    (2*M/((7/8 : ℝ)*‖D.Z₁ 0‖)^2) * (((9/8 : ℝ)*‖D.Z₁ 0‖)*(C₁*ρ)) ≤
      3*M*dhi*C₁*ρ := by
  intro M
  let n := ‖D.Z₁ 0‖
  have hn : 0 < n := (inv_pos.mpr hdhi).trans_le D.centerSpeedLower
  have hm : 0 ≤ M := (norm_nonneg (D.Z₂ 0)).trans (D.secondBound 0 (mem_closedBall_self hS))
  have hnD : 1 ≤ dhi*n := by
    calc
      1 = dhi*dhi⁻¹ := (mul_inv_cancel₀ hdhi.ne').symm
      _ ≤ dhi*n := mul_le_mul_of_nonneg_left D.centerSpeedLower hdhi.le
  have hN : 1/n ≤ dhi := (div_le_iff₀ hn).2 hnD
  have hw : 0 ≤ C₁*ρ := mul_nonneg hC hρ
  change (2*M/((7/8 : ℝ)*n)^2) * (((9/8 : ℝ)*n)*(C₁*ρ)) ≤ 3*M*dhi*C₁*ρ
  calc
    _ = (144/49 : ℝ)*M*(C₁*ρ)*(1/n) := by
      have h : (7/8 : ℝ)*n ≠ 0 := mul_ne_zero (by norm_num) hn.ne'
      field_simp [h,hn.ne'] <;> ring
    _ ≤ (144/49 : ℝ)*M*(C₁*ρ)*dhi :=
      mul_le_mul_of_nonneg_left hN (mul_nonneg (mul_nonneg (by norm_num) hm) hw)
    _ = (144/49 : ℝ)*(M*dhi*(C₁*ρ)) := by ring
    _ ≤ 3*(M*dhi*(C₁*ρ)) :=
      mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg (mul_nonneg hm hdhi.le) hw)
    _ = 3*M*dhi*C₁*ρ := by ring

/-- This explicit radius is selected using only the fixed numerical
constants. The same value works for both physical endpoint charts. -/
def d8NativeEndpoint_shortRadius (ρmax C₁ dlo dhi K : ℝ) : ℝ :=
  min ρmax (1/(1+3*(K/((8/9 : ℝ)*dlo)^3)*dhi*C₁))

theorem d8NativeEndpoint_shortRadius_admissible
    {ρmax C₁ dlo dhi K : ℝ} (hρmax : 0 < ρmax) (hdhi : 0 ≤ dhi) (hC : 0 ≤ C₁)
    (hM : 0 ≤ K/((8/9 : ℝ)*dlo)^3) :
    0 < d8NativeEndpoint_shortRadius ρmax C₁ dlo dhi K ∧
      d8NativeEndpoint_shortRadius ρmax C₁ dlo dhi K ≤ ρmax ∧
      ∀ ρ ∈ Ioc 0 (d8NativeEndpoint_shortRadius ρmax C₁ dlo dhi K),
        3*(K/((8/9 : ℝ)*dlo)^3)*dhi*C₁*ρ ≤ 1 := by
  let c := 3*(K/((8/9 : ℝ)*dlo)^3)*dhi*C₁
  have hc : 0 ≤ c :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hM) hdhi) hC
  have hc' : 0 < 1+c := by linarith only [hc]
  refine ⟨lt_min hρmax (div_pos zero_lt_one hc'),min_le_left _ _,?_⟩
  intro ρ hρ
  have hR : ρ ≤ 1/(1+c) := hρ.2.trans (min_le_right _ _)
  change c*ρ ≤ 1
  calc
    c*ρ ≤ (1+c)*ρ := mul_le_mul_of_nonneg_right (by linarith only [hc]) hρ.1.le
    _ = ρ*(1+c) := mul_comm _ _
    _ ≤ 1 := (le_div_iff₀ hc').1 hR

end Nuttall.DeficitI
