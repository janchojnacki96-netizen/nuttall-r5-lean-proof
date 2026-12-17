import Nuttall.DeficitIIFirstModeEndpointNegativeModelTube
import Nuttall.DeficitILensModelSupportOriginalSource
import Mathlib.Tactic

namespace Nuttall.DeficitII
open Complex Set Metric Nuttall.DeficitI CurvedRoot LensCommonCollar PhysicalCutClearance SzegoLocalTubeBound
open LensActualEndpointSupport LensEndpointAngles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000

/-- All three pieces of the exact stopped endpoint model stay in the same
logarithm tube, with only transverse width used on the parallel piece. -/
theorem firstMode_endpoint_modelSupport_logDomain_of_transverse_atlas
    {Q : Scales} {A l : ℂ} {Lc F F₁ F₂ : ℂ → ℂ}
    {σ dlo dhi : ℝ} (D : PhysicalEndpointInverseCertificate A Lc Q.R Q.S dlo dhi Q.K)
    (C : Chart Q A F F₁ F₂ D.Z D.Z₁ σ)
    {a b d ρ M Xr L η B K rExit rEnd : ℝ} {χ : ℝ → ℝ} {W : Set ℂ}
    (HS : SzegoLocalTubeData a b Xr L η B K χ (deriv χ) (firstModeLog d)
      (physicalCutTube (curvedCut b χ) (M*ρ)) (firstModeLogDomain d) W)
    (hAxis : ∀ t ∈ Icc 0 Q.S, D.Z (-(t:ℂ)) ∈ curvedCut b χ)
    (side : Bool) (hρ : 0 < ρ) (hSmall : 2*Q.c₁ ≤ Q.C₁) (hExit₀ : 0 < rExit)
    (hExit : rExit ≤ Q.C₁*ρ) (hEnd : 2*(Q.C₁*ρ) ≤ rEnd) (hDisk : rEnd ≤ Q.S)
    (hTube : Q.V*(2*Q.C₁) < M)
    (hl : l ∈ modelSupport ρ Q.c₁ Q.C₁ rExit rEnd side) :
    D.Z l ∈ firstModeLogDomain d := by
  have hc : 0 < Q.C₁ := (by linarith only [Q.c₁_pos] : 0 < 2*Q.c₁).trans_le hSmall
  have hRe : l.re ≤ 0 :=
    (modelSupport_re_le_neg_half_norm side hρ Q.c₁_pos hc hSmall hExit₀ l hl).trans
      (neg_nonpos.mpr (div_nonneg (norm_nonneg _) (by norm_num)))
  have hDiskL := (modelSupport_connected_disk_guards side hρ Q.c₁_pos hc hSmall
    hExit₀ hExit hEnd hDisk).1 hl
  have hIm : |l.im| ≤ 2*(Q.C₁*ρ) := by
    change l ∈ ((lensRay side '' Icc rExit (Q.C₁*ρ)) ∪
      (lensTransition ρ Q.c₁ Q.C₁ side '' Icc (Q.C₁*ρ) (2*(Q.C₁*ρ)))) ∪
      (lensHorizontal (Q.c₁*ρ) side '' Icc (2*(Q.C₁*ρ)) rEnd) at hl
    rcases hl with (⟨t,ht,rfl⟩|⟨t,ht,rfl⟩)|⟨t,ht,rfl⟩
    · have hEq : lensRay side t = lensPoint t side (Real.pi/3) := by
        simp [lensRay,lensRayDir,lensPoint,Complex.exp_ofReal_mul_I]
      rw [hEq]
      exact (Complex.abs_im_le_norm _).trans
        ((lensPoint_norm _ _ _ (hExit₀.le.trans ht.1)).le.trans
          (ht.2.trans (by linarith only [mul_nonneg hc.le hρ.le])))
    · unfold lensTransition
      exact (Complex.abs_im_le_norm _).trans
        ((lensPoint_norm _ _ _ ((mul_nonneg hc.le hρ.le).trans ht.1)).le.trans ht.2)
    · rw [lensHorizontal_im]
      have hW : Q.c₁*ρ ≤ 2*(Q.C₁*ρ) := by
        nlinarith only [mul_le_mul_of_nonneg_right hSmall hρ.le, mul_nonneg Q.c₁_pos.le hρ.le]
      have hm : 0 ≤ Q.c₁*ρ := mul_nonneg Q.c₁_pos.le hρ.le
      cases side <;> simpa [lensHeight,abs_of_nonneg hm] using hW
  have hWidth : Q.V*|l.im| < M*ρ := by
    calc
      _ ≤ Q.V*(2*(Q.C₁*ρ)) := mul_le_mul_of_nonneg_left hIm Q.V_pos.le
      _ = (Q.V*(2*Q.C₁))*ρ := by ring
      _ < _ := mul_lt_mul_of_pos_right hTube hρ
  exact firstMode_endpoint_negative_model_logDomain_of_transverse_width D C HS hAxis hDiskL.1 hRe hWidth

end
end Nuttall.DeficitII
