import Nuttall.DeficitILensActualCircleExitWedge
import Nuttall.DeficitILensActualCircleShiftDistortion
import Nuttall.DeficitIAiryTrueShiftPhaseCompare
import Nuttall.DeficitICurvedRootExteriorPhaseRay

/-! Actual D7 phase gate for the *varying* same-radius exit wedge.
The chart, true vertical, actual curved root and physical phase
are shared. This does not change the Airy P or its jump table. -/
namespace Nuttall.DeficitI

open Complex Set Metric
open Nuttall.DeficitI.CurvedRoot Nuttall.DeficitI.LowerEndpointGraph
open Nuttall.DeficitI.LensCommonCollar

noncomputable section

set_option autoImplicit false

/-- The actual, signed, positive-exponential D7 exit phase cap on
the canonical same-radius wedge. The two branch identities are
supplied by the *one* principal slit-disk theorem on D, not by
independent exterior and interior analytic continuations. The
reference phase is literally exteriorPhysicalPhase on the real
vertical parameter t, so its previously proved B bound applies.
The denominator in κ is exactly the existing C51 budget. -/
theorem actual_d7_phase_cap_on_true_wedge
    {q : Scales} {w : ℂ} {L F F₁ F₂ : ℂ→ℂ} {χ : ℝ→ℝ}
    {a b u h R lam ε σ dlo dhi ρ u₀ U₀ b₀ B₀ : ℝ}
    (hσ : σ=1 ∨ σ= -1)
    (D : PhysicalEndpointInverseCertificate (exteriorPhaseRayPoint a b σ 0)
      L q.R q.S dlo dhi q.K)
    (C : Chart q (exteriorPhaseRayPoint a b σ 0) F F₁ F₂ D.Z D.Z₁ σ)
    (hU : q.U=(10/9:ℝ)*dhi) (hρ : 0<ρ)
    (hρR : 2*ρ≤q.R) (hρS : q.U*(2*ρ)≤q.S) (hρ₁ : 2*ρ≤1)
    (hu₀ : 0<u₀) (hu : u₀≤u) (hh : 0≤h) (hR : 0<R)
    (hε : 0<ε) (ha₀ : 0≤a) (hb₀ : 0<b₀) (hb : b₀≤b)
    (hB : b≤B₀) (hU₀ : u+h+a≤U₀)
    (ha : a=u-h) (hb₂ : b^2=4*u*h) (hs : R=u+h)
    (hLam : lam=h*(2/R+ε)) :
    let A := exteriorPhaseRayPoint a b σ 0
    let η := (σ:ℂ)*Complex.I
    let φ := fun z : ℂ => phaseWithRoot a u h R lam ε z (curvedRoot a b χ z)
    let κ := exteriorRayDecayCoeff u₀ U₀ b₀ B₀/(q.U*q.V)^(3/2:ℝ)
    (∀ l∈closedBall (0:ℂ) q.S ∩ Complex.slitPlane,
      φ (D.Z l)= -(4/3:ℂ)*l^(3/2:ℂ)) →
    (∀ r∈Icc 0 q.S, D.Z (-(r:ℂ))∈curvedCut b χ) →
    ‖w-A‖=ρ → F w∈Complex.slitPlane →
    physicalSameRadiusExitWedge F A η σ (2*ρ) w →
    (φ w).re≤ -(κ*ε*ρ^(3/2:ℝ)) := by
  intro A η φ κ hBranch hAxis hw hWSlit hShift
  rcases hShift with ⟨t,ht,hRad,hθ,hZero⟩
  let v := A+t•η
  have hη : ‖η‖=1 := by rcases hσ with he|he <;> simp [η,he,Complex.norm_mul]
  have hv : v=exteriorPhaseRayPoint a b σ t := by
    simp only [v,A,η,Complex.real_smul,exteriorPhaseRayPoint]
    push_cast <;> ring
  have hvRadius : ‖v-A‖=t := by
    rw [hv]
    exact exteriorPhaseRayPoint_dist_tip hσ ht.1.le
  have hb' := hb₀.trans_le hb
  have hvOff : v∉curvedCut b χ := by
    intro Hv
    have H := Hv.1
    have hvi : v.im=σ*(b+t) := by
      rw [hv]
      simp [exteriorPhaseRayPoint,Complex.mul_im]
    rw [hvi] at H
    rcases hσ with he|he
    · rw [he,one_mul] at H
      linarith only [H.2,ht.1]
    · rw [he,neg_one_mul] at H
      linarith only [H.1,ht.1]
  have hwR : w∈closedBall A q.R := by
    rw [mem_closedBall,dist_eq_norm,hw]
    linarith only [hρ,hρR]
  have hvR : v∈closedBall A q.R := by rw [mem_closedBall,dist_eq_norm,hvRadius]; exact ht.2.le.trans hρR
  have hwS : F w∈closedBall (0:ℂ) q.S := by
    rw [mem_closedBall,dist_zero_right]
    have H := C.forward_norm_le_dist_tip hwR
    rw [hw] at H
    exact H.trans ((mul_le_mul_of_nonneg_left (by linarith only [hρ]) q.U_pos.le).trans hρS)
  have hvS : F v∈closedBall (0:ℂ) q.S := by
    rw [mem_closedBall,dist_zero_right,show ‖F v‖=‖F w‖ from hRad]
    simpa only [mem_closedBall,dist_zero_right] using hwS
  have hvSlit : F v∈Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    by_contra! H
    let r := -(F v).re
    have hr : 0≤r := neg_nonneg.mpr H.1
    have hNeg : F v= -(r:ℂ) := by
      apply Complex.ext
      · simp [r,Complex.neg_re]
      · simp [H.2]
    have hrs : r∈Icc 0 q.S := by
      refine ⟨hr,?_⟩
      have H' := hvS
      rwa [mem_closedBall,dist_zero_right,hNeg,norm_neg,Complex.norm_of_nonneg hr] at H'
    exact hvOff (by simpa only [←hNeg,C.left v hvR hvS] using hAxis r hrs)
  have Hw := hBranch (F w) ⟨hwS,hWSlit⟩
  rw [C.left w hwR hwS] at Hw
  have Hv := hBranch (F v) ⟨hvS,hvSlit⟩
  rw [C.left v hvR hvS] at Hv
  have hVertical :
      (φ v).re≤ -(exteriorRayDecayCoeff u₀ U₀ b₀ B₀)*ε*min (t^(3/2:ℝ)) t := by
    rw [hv]
    change (phaseWithRoot a u h R lam ε (exteriorPhaseRayPoint a b σ t)
      (curvedRoot a b χ (exteriorPhaseRayPoint a b σ t))).re ≤ _
    rw [curvedRoot_eq_exteriorPhaseRoot_on_ray hb' ht.1 hσ]
    exact exteriorPhysicalPhase_decay hu₀ hu hh hR hε.le ha₀ hσ hb₀ hb hB hU₀
      ha hb₂ hs hLam ht.1.le
  have hκ₀ : 0<exteriorRayDecayCoeff u₀ U₀ b₀ B₀ := by
    have hB₀ : 0≤B₀ := (hb'.trans_le hB).le
    exact exteriorRayDecayCoeff_pos hu₀ hb₀ hB₀
  have hNeg : (φ v).re<0 :=
    hVertical.trans_lt (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hκ₀) hε)
      (lt_min (Real.rpow_pos_of_pos ht.1 _) ht.1))
  have hComp := d7_true_shift_phase_re_le_matching_reference hσ
    (Complex.slitPlane_ne_zero hWSlit) (Complex.slitPlane_ne_zero hvSlit)
    hRad.symm hθ.le hZero.le Hw Hv hNeg
  have hBelow := actual_circle_matched_outward_parameter_lower D C hU hρ hρR hρS hη ht hw hRad
  exact d7_same_radius_reference_cap hρ q.U_pos q.V_pos hκ₀.le hε.le hBelow
    (ht.2.le.trans hρ₁) hComp hVertical

end

#print axioms Nuttall.DeficitI.actual_d7_phase_cap_on_true_wedge

end Nuttall.DeficitI
