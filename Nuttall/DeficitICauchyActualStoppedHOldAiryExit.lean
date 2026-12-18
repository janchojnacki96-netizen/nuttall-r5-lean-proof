import Nuttall.DeficitIAiryActualPairedCircleTrace
import Nuttall.DeficitILensActualCircleExitWedge

/-! Cancellation of the old auxiliary outgoing Airy ray inside the
actual upper endpoint disk. The same shifted parametrix, not a
new contour or a reselected normalization, equals the fixed
upper-right analytic formula on an ordinary planar neighborhood. -/

noncomputable section

namespace Nuttall.DeficitI

open Complex Set Filter Metric
open Nuttall.DeficitI.LensCommonCollar Nuttall.DeficitI.OuterLog
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.Airy Nuttall.DeficitI.Airy.Saddle
open scoped Matrix Topology

set_option autoImplicit false

/-- The exact adjacent-sector algebra holds at the *same nearby*
model argument. Here the lift identity, not a ray-side limit, is
what determines the shear coefficient. -/
theorem d7_physical_upperRight_eq_shifted_lowerRight
    (N : Matˣ) (d : ℝ) (w ζ : ℂ) (θ q : ℝ) (φ : ℂ)
    (hPhase : -(4/3:ℂ)*d7PolarPower ‖ζ‖ θ (3/2)=(q:ℂ)*φ) :
    d7PhysicalParametrix N (actualD7HalfWeightUnit d w) .upperRight ζ θ =
      d7PhysicalParametrix N (actualD7HalfWeightUnit d w) .lowerRight ζ θ *
        d7ExitShear (d7ExitCoefficient (Complex.exp (weightLog d w)) φ q) := by
  let g := weightLog d w
  let t := Complex.exp (g/2)
  let B := (N:Mat)*(d7Weight t)*d7B0Inverse ζ θ
  let D := d7Tail ζ θ t
  let Di := d7TailInverse ζ θ t
  let J := Ray.positive.jump
  let A := physicalAiryMatrix ζ Ray.positive.minusSide
  have ht : t≠0 := Complex.exp_ne_zero _
  have hf : t^2=Complex.exp g := by
    dsimp [t]
    rw [pow_two,←Complex.exp_add]
    congr 1
    ring
  have hJ : Di*J*D=d7ExitShear (d7ExitCoefficient (Complex.exp g) φ q) :=
    d7_exit_tail_jump ζ θ t (Complex.exp g) φ q ht hf hPhase
  have hDi : D*Di=1 := (d7Tail_inverse_pair ζ θ t ht).1
  have hp (S : Sector) :
      d7PhysicalParametrix N (actualD7HalfWeightUnit d w) S ζ θ =
        B*physicalAiryMatrix ζ S*D := by
    change ((N:Mat)*d7Weight t*d7B0Inverse ζ θ*physicalAiryMatrix ζ S)*
      d7RightInverse ζ θ*d7WeightInverse t = _
    simp only [B,D,d7Tail,mul_assoc]
  rw [hp .upperRight,hp .lowerRight,←hJ]
  change B*physicalAiryMatrix ζ Ray.positive.plusSide*D=B*A*D*(Di*J*D)
  rw [physicalAiryMatrix_jump ζ Ray.positive]
  calc
    B*(A*J)*D=B*A*(D*Di)*J*D := by rw [hDi,mul_one]; simp only [mul_assoc]
    _=B*A*D*(Di*J*D) := by simp only [mul_assoc]

/-- Translate the true phase identity L^{3/2} to the exact scaled
polar expression in the existing exit-shear algebra. -/
theorem d7_scaled_polar_three_halves (q : ℝ) (hq : 0<q) {l : ℂ} (hl : l≠0) :
    d7PolarPower ‖((q^(2/3:ℝ):ℝ):ℂ)*l‖ l.arg (3/2)=(q:ℂ)*l^(3/2:ℂ) := by
  have hn : 0<‖l‖ := norm_pos_iff.mpr hl
  have hArg : l.arg∈Ioc (-Real.pi) Real.pi :=
    ⟨Complex.neg_pi_lt_arg _,Complex.arg_le_pi _⟩
  have hpow : l^(3/2:ℂ)=d7PolarPower ‖l‖ l.arg (3/2) := by
    have h := d7_polar_cpow ‖l‖ l.arg (3/2) hn hArg
    rw [show ((3/2:ℝ):ℂ)=(3/2:ℂ) by norm_num] at h
    have he : (‖l‖:ℂ)*d7Phase l.arg=l := Complex.norm_mul_exp_arg_mul_I l
    rwa [he] at h
  have hs : 0<q^(2/3:ℝ) := Real.rpow_pos_of_pos hq _
  have hsPow : (q^(2/3:ℝ))^(3/2:ℝ)=q := by
    rw [← Real.rpow_mul hq.le]
    norm_num
  rw [hpow,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs]
  unfold d7PolarPower
  rw [Real.mul_rpow hs.le hn.le,hsPow,Complex.ofReal_mul,mul_assoc]

set_option maxHeartbeats 1200000 in
/-- Across the old auxiliary positive chart ray the actual shifted
upper P is one and the same analytic-sector formula. The sole
directional gate is strict negative argument of the matched true
vertical at the same nonzero model radius. No claim at the pivot
or at the true outward ray is made. -/
theorem actualD7UpperCircleValue_eventually_eq_upperRightAtOldExit
    {q ρ a b d dlo dhi : ℝ} {χ : ℝ→ℝ} {L F F₁ F₂ φ : ℂ→ℂ} {w : ℂ}
    (Q : Scales)
    (D : PhysicalEndpointInverseCertificate (cartPoint a b) L Q.R Q.S dlo dhi Q.K)
    (C : Chart Q (cartPoint a b) F F₁ F₂ D.Z D.Z₁ 1)
    (hq : 0<q) (hdhi : 0<dhi) (hInner : 0<‖w-cartPoint a b‖)
    (hDisk : ‖w-cartPoint a b‖<ρ) (hρR : 2*ρ≤Q.R) (hρS : Q.U*(2*ρ)≤Q.S)
    (hSmall : Q.K*(2*ρ)≤Q.V⁻¹/8)
    (hOld : (F w).arg=0) (hModel : F w∈ball (0:ℂ) Q.S) (hPos : 0<(F w).re)
    (hTrueNeg : ∀ t∈Ioo 0 (2*ρ), ‖F (cartPoint a b+t•I)‖=‖F w‖ →
      (F (cartPoint a b+t•I)).arg<0)
    (hBranch : ∀ l∈closedBall (0:ℂ) Q.S ∩ slitPlane, φ (D.Z l)= -(4/3:ℂ)*l^(3/2:ℂ)) :
    (fun z => actualD7UpperCircleValue q ρ a b d χ (deriv χ) F φ z) =ᶠ[𝓝 w]
      (fun z =>
        d7PhysicalParametrix (actualD7OuterUnit a b d χ (deriv χ) z)
          (actualD7HalfWeightUnit d z) .upperRight (((q^(2/3:ℝ):ℝ):ℂ)*F z) (F z).arg) := by
  classical
  let A := cartPoint a b
  let r := ‖w-A‖
  let X (t : ℝ) := A+t•I
  have hrρ : 2*r≤2*ρ := by change 2*‖w-A‖≤2*ρ; linarith only [hDisk]
  obtain ⟨τ,hτC,hτ⟩ := actual_circle_continuous_same_radius_anchor D C hdhi
    (show 0<r from hInner) (hrρ.trans hρR)
    ((mul_le_mul_of_nonneg_left hrρ Q.U_pos.le).trans hρS)
    ((mul_le_mul_of_nonneg_left hrρ Q.K_nonneg).trans hSmall)
    Complex.norm_I (show ‖w-A‖=r from rfl)
  have hAt := hτ.self_of_nhds
  have hRefNeg : (F (X (τ w))).arg<0 :=
    hTrueNeg _ ⟨hAt.1.1,hAt.1.2.trans_le hrρ⟩ hAt.2
  have hR₀ : X (τ w)∈closedBall A Q.R := by
    rw [mem_closedBall,dist_eq_norm,show X (τ w)-A=(τ w)•I by simp [X],
      norm_smul,Real.norm_eq_abs,abs_of_pos hAt.1.1,Complex.norm_I,mul_one]
    exact (hAt.1.2.trans_le hrρ).le.trans hρR
  have hRefNe : F (X (τ w))≠0 := by
    intro h
    rw [h,Complex.arg_zero] at hRefNeg
    exact (lt_irrefl _ hRefNeg)
  have hRefSlit : F (X (τ w))∈slitPlane := Complex.mem_slitPlane_iff_arg.mpr
    ⟨ne_of_lt (hRefNeg.trans Real.pi_pos),hRefNe⟩
  have hw : w∈ball A Q.R := by
    rw [mem_ball,dist_eq_norm]
    linarith only [hDisk,hInner,hρR]
  have hFc := (C.forward w (ball_subset_closedBall hw)).1.continuousAt
  have hSlit : F w∈slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hPos)
  have hArg : ContinuousAt (fun z => (F z).arg) w :=
    (Complex.continuousAt_arg hSlit).comp hFc
  have hX : Continuous X := continuous_const.add (continuous_id.smul continuous_const)
  have hXτ : Tendsto (fun z => X (τ z)) (𝓝 w) (𝓝 (X (τ w))) :=
    hX.continuousAt.tendsto.comp hτC.tendsto
  have hFτ : Tendsto (fun z => F (X (τ z))) (𝓝 w) (𝓝 (F (X (τ w)))) :=
    ((C.forward _ hR₀).1.continuousAt.tendsto).comp hXτ
  have hArgRef : ContinuousAt (fun z => (F (X (τ z))).arg) w :=
    (Complex.continuousAt_arg hRefSlit).tendsto.comp hFτ
  have hGap : 0<(F w).arg-(F (X (τ w))).arg := by rw [hOld]; linarith only [hRefNeg]
  have hGun : ∀ᶠ z in 𝓝 w, 0<(F z).arg-(F (X (τ z))).arg :=
    (hArg.sub hArgRef).tendsto.eventually (Ioi_mem_nhds hGap)
  have hAngle : (F w).arg∈Ioo (-(2*Real.pi/3)) (2*Real.pi/3) := by
    rw [hOld]; constructor <;> linarith only [Real.pi_pos]
  have hAngleN : ∀ᶠ z in 𝓝 w, (F z).arg∈Ioo (-(2*Real.pi/3)) (2*Real.pi/3) :=
    hArg.tendsto.eventually (isOpen_Ioo.mem_nhds hAngle)
  have hModelN : ∀ᶠ z in 𝓝 w, F z∈ball (0:ℂ) Q.S :=
    hFc.tendsto.eventually (isOpen_ball.mem_nhds hModel)
  have hSlitN : ∀ᶠ z in 𝓝 w, F z∈slitPlane :=
    hFc.tendsto.eventually (Complex.isOpen_slitPlane.mem_nhds hSlit)
  filter_upwards [hτ,hGun,hAngleN,hModelN,hSlitN,isOpen_ball.mem_nhds hw] with z htz hzG hzA hzM hzS hzR
  have hM : F z∈closedBall (0:ℂ) Q.S := ball_subset_closedBall hzM
  have hφ : φ z= -(4/3:ℂ)*(F z)^(3/2:ℂ) := by
    simpa only [C.left z (ball_subset_closedBall hzR) hM] using hBranch (F z) ⟨hM,hzS⟩
  have hζ := d7_scaled_polar_three_halves q hq (Complex.slitPlane_ne_zero hzS)
  have hPhase :
      -(4/3:ℂ)*d7PolarPower ‖((q^(2/3:ℝ):ℝ):ℂ)*F z‖ (F z).arg (3/2)=(q:ℂ)*φ z := by
    rw [hζ,hφ]; ring
  change d7ShiftExit (decide (physicalSameRadiusExitWedge F A I 1 (2*ρ) z))
    (d7PhysicalParametrix (actualD7OuterUnit a b d χ (deriv χ) z)
      (actualD7HalfWeightUnit d z) (d7CircleTableSector (F z).arg)
        (((q^(2/3:ℝ):ℝ):ℂ)*F z) (F z).arg)
    (d7ExitCoefficient (Complex.exp (weightLog d z)) (φ z) q) = _
  by_cases hs : (F z).arg<0
  · have hW : physicalSameRadiusExitWedge F A I 1 (2*ρ) z := by
      refine ⟨τ z,⟨htz.1.1,htz.1.2.trans_le hrρ⟩,htz.2,?_,?_⟩
      · simpa only [one_mul] using sub_pos.mp hzG
      · simpa only [one_mul] using hs
    have hP := d7_physical_upperRight_eq_shifted_lowerRight
      (actualD7OuterUnit a b d χ (deriv χ) z) d z _ _ q (φ z) hPhase
    have hDec : decide (physicalSameRadiusExitWedge F A I 1 (2*ρ) z)=true := by simp [hW]
    simpa only [d7CircleTableSector,if_neg hzA.1.not_gt,if_pos hs,hDec,d7ShiftExit,if_true] using
      hP.symm
  · have hW : ¬ physicalSameRadiusExitWedge F A I 1 (2*ρ) z := by
      rintro ⟨t,ht,hEq,hLess,hEnd⟩
      exact hs (by simpa only [one_mul] using hEnd)
    simp [d7CircleTableSector,hzA.1.not_gt,hs,hzA.2,hW,d7ShiftExit]

end Nuttall.DeficitI
