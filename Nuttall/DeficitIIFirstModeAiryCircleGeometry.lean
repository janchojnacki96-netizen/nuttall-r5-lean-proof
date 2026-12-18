import Nuttall.DeficitIIVerticalPhaseDecay
import Nuttall.DeficitIAiryActualTrueWedgePhaseCap
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Metric
open Nuttall.DeficitI
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.LowerEndpointGraph
open Nuttall.DeficitI.LensCommonCollar

noncomputable section

set_option autoImplicit false

def firstModeAiryDecay (Q : Scales) : ℝ :=
  (1/480:ℝ)/(Q.U*Q.V)^(3/2:ℝ)

/-- The literal chart gives the lower model
    radius, the slit condition, and the signed
    phase cap in the actual same-radius wedge.

    The reference vertical phase is B5,
    including negative a. -/
theorem firstMode_circle_geometry_signed
    {Q : Scales} {w : ℂ}
    {L F F₁ F₂ : ℂ → ℂ}
    {χ : ℝ → ℝ}
    {a b u h R lam ε σ dlo dhi ρ : ℝ}
    (hσ : σ = 1 ∨ σ = -1)
    (D : PhysicalEndpointInverseCertificate
      (exteriorPhaseRayPoint a b σ 0)
      L Q.R Q.S dlo dhi Q.K)
    (C : Chart Q
      (exteriorPhaseRayPoint a b σ 0)
      F F₁ F₂ D.Z D.Z₁ σ)
    (hU : Q.U = (10/9:ℝ)*dhi)
    (hρ : 0 < ρ)
    (hρR : 2*ρ ≤ Q.R)
    (hρS : Q.U*(2*ρ) ≤ Q.S)
    (hρ₁ : 2*ρ ≤ 1)
    (hu : 1/2 ≤ u)
    (hu' : u ≤ 2)
    (hh : 0 ≤ h)
    (hh' : h ≤ 2)
    (hR : 1 ≤ R)
    (hb : 1 ≤ b)
    (hb3 : b ≤ 3)
    (he : 0 < ε)
    (hemax : ε ≤ 1/100)
    (ha : a = u-h)
    (hab : |a| ≤ 20*ε^3)
    (hb₂ : b^2 = 4*u*h)
    (hs : R = u+h)
    (hlam : lam = h*(2/R+ε)) :
    let A := exteriorPhaseRayPoint a b σ 0
    let φ := fun z : ℂ =>
      phaseWithRoot a u h R lam ε z
        (curvedRoot a b χ z)
    (∀ l ∈ closedBall (0:ℂ) Q.S ∩
        Complex.slitPlane,
      φ (D.Z l) = -(4/3:ℂ)*l^(3/2:ℂ)) →
    (∀ s ∈ Icc 0 Q.S,
      D.Z (-(s:ℂ)) ∈ curvedCut b χ) →
    ‖w-A‖ = ρ →
    w ∉ curvedCut b χ →
    F w ∈ Complex.slitPlane ∧
    Q.V⁻¹*ρ ≤ ‖F w‖ ∧
    (physicalSameRadiusExitWedge
      F A ((σ:ℂ)*I) σ (2*ρ) w →
      (φ w).re ≤
        -(firstModeAiryDecay Q*
          ε*ρ^(3/2:ℝ))) := by

  intro A φ hBranch hAxis hw hOff

  have hb0 : 0 < b :=
    zero_lt_one.trans_le hb

  have hS : 0 ≤ Q.S :=
    (Q.t₀_pos.trans
      (Q.t₀_lt_t₁.trans Q.t₁_lt_S)).le

  have hMap (z : ℂ)
      (hz : ‖z-A‖ ≤ 2*ρ) :
      z ∈ closedBall A Q.R ∧
      F z ∈ closedBall (0:ℂ) Q.S := by

    have hzR : z ∈ closedBall A Q.R := by
      rw [mem_closedBall,dist_eq_norm]
      exact hz.trans hρR

    refine ⟨hzR,?_⟩

    rw [mem_closedBall,dist_zero_right]

    exact
      (C.forward_norm_le_dist_tip hzR).trans
        ((mul_le_mul_of_nonneg_left
          hz Q.U_pos.le).trans hρS)

  have hSlit {z : ℂ}
      (hzR : z ∈ closedBall A Q.R)
      (hzS : F z ∈ closedBall (0:ℂ) Q.S)
      (hzOff : z ∉ curvedCut b χ) :
      F z ∈ Complex.slitPlane := by

    rw [Complex.mem_slitPlane_iff]

    by_contra! H

    let s := -(F z).re

    have hs0 : 0 ≤ s :=
      neg_nonneg.mpr H.1

    have hNeg : F z = -(s:ℂ) := by
      apply Complex.ext
      · simp [s,Complex.neg_re]
      · simp [H.2]

    have hsS : s ∈ Icc 0 Q.S := by

      refine ⟨hs0,?_⟩

      have H' := hzS

      rwa [mem_closedBall,dist_zero_right,
        hNeg,norm_neg,
        Complex.norm_of_nonneg hs0] at H'

    exact hzOff
      (by
        simpa only [←hNeg,C.left z hzR hzS]
          using hAxis s hsS)

  obtain ⟨hwR,hwS⟩ :=
    hMap w (by rw [hw]; linarith)

  have hwSlit :=
    hSlit hwR hwS hOff

  have H :=
    C.distortion 0 (mem_closedBall_self hS)
      (F w) hwS

  rw [D.zero,C.left w hwR hwS,
    hw,sub_zero] at H

  have hLower : Q.V⁻¹*ρ ≤ ‖F w‖ := by

    have H' : ρ/Q.V ≤ ‖F w‖ :=
      (div_le_iff₀ Q.V_pos).2
        (by simpa only [mul_comm] using H)

    simpa only [div_eq_mul_inv,mul_comm]
      using H'

  refine ⟨hwSlit,hLower,?_⟩

  intro hWedge

  rcases hWedge with
    ⟨t,ht,hRad,hθ,hZero⟩

  let η : ℂ := (σ:ℂ)*I
  let v := A+t•η

  have hη : ‖η‖ = 1 := by
    rcases hσ with H | H <;>
      simp [η,H,Complex.norm_mul]

  have hv : v =
      exteriorPhaseRayPoint a b σ t := by

    simp only [v,A,η,Complex.real_smul,
      exteriorPhaseRayPoint]

    push_cast <;> ring

  have hvRadius : ‖v-A‖ = t := by

    rw [hv]

    exact exteriorPhaseRayPoint_dist_tip
      hσ ht.1.le

  obtain ⟨hvR,hvS⟩ :=
    hMap v (by rw [hvRadius]; exact ht.2.le)

  have hvOff : v ∉ curvedCut b χ := by

    intro H

    have hy := H.1

    have hvi : v.im = σ*(b+t) := by
      rw [hv]
      simp [exteriorPhaseRayPoint,
        Complex.mul_im]

    rw [hvi] at hy

    rcases hσ with Hσ | Hσ

    · rw [Hσ,one_mul] at hy
      linarith only [hy.2,ht.1]

    · rw [Hσ,neg_one_mul] at hy
      linarith only [hy.1,ht.1]

  have hvSlit := hSlit hvR hvS hvOff

  have Hw :=
    hBranch (F w) ⟨hwS,hwSlit⟩

  rw [C.left w hwR hwS] at Hw

  have Hv :=
    hBranch (F v) ⟨hvS,hvSlit⟩

  rw [C.left v hvR hvS] at Hv

  have hVertical :
      (φ v).re ≤
        -(1/480:ℝ)*ε*
          min (t^(3/2:ℝ)) t := by

    rw [hv]

    change
      (phaseWithRoot a u h R lam ε
        (exteriorPhaseRayPoint a b σ t)
        (curvedRoot a b χ
          (exteriorPhaseRayPoint a b σ t))).re
        ≤ _

    rw [curvedRoot_eq_exteriorPhaseRoot_on_ray
      hb0 ht.1 hσ]

    calc
      _ ≤ -(ε/480)*
            min (t^(3/2:ℝ)) t :=
        exteriorPhysicalPhase_decay_signed
          hu hu' hh hh' hR hb hb3
          he.le hemax ha hab hb₂ hs
          hlam hσ ht.1.le

      _ = _ := by ring

  have hNeg : (φ v).re < 0 := by

    apply hVertical.trans_lt

    exact mul_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos
        (by norm_num) he)
      (lt_min
        (Real.rpow_pos_of_pos ht.1 _)
        ht.1)

  have hComp :=
    d7_true_shift_phase_re_le_matching_reference
      hσ
      (Complex.slitPlane_ne_zero hwSlit)
      (Complex.slitPlane_ne_zero hvSlit)
      hRad.symm hθ.le hZero.le Hw Hv hNeg

  have hBelow :=
    actual_circle_matched_outward_parameter_lower
      D C hU hρ hρR hρS hη ht hw hRad

  exact
    d7_same_radius_reference_cap
      hρ Q.U_pos Q.V_pos
      (by norm_num : 0 ≤ (1/480:ℝ))
      he.le hBelow
      (ht.2.le.trans hρ₁)
      hComp hVertical

end
end Nuttall.DeficitII
