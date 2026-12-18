import Nuttall.DeficitIIActualSaddleRoom
import Nuttall.DeficitIISaddlePhysicalRadialEstimates
import Nuttall.DeficitIISaddlePhysicalCenterError
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Metric

noncomputable section

set_option autoImplicit false

/-- Uniform D13 displacement for every
    supplied actual stationary root.

    No new scalar saddle is selected.
    D25/D30/D31 control the actual H. -/
theorem a49_uniform_actual_stationary_shift
    (A B : ℝ)
    (hA : 0 ≤ A)
    (hB : 0 < B) :

    ∃ εmax > 0,

    ∀ {e lam : ℝ}
      (S : TempoA16Saddle e lam)
      (z : ℂ),

      0 < e →
      e ≤ 1 →
      e < εmax →

      |S.a| ≤ A*e^3 →

      (7/16:ℝ)*‖z‖ ≤
        ‖((B*e:ℝ):ℂ)‖ →

      z*tempoSaddleH
        S.a S.b S.u S.h S.R e (z^2) =
          ((B*e:ℝ):ℂ) →

      let xstar := (c18W S.a S.b z).re

      (3/2)*B^2*e^3 ≤ xstar-S.a ∧

      xstar-S.a ≤ 3*B^2*e^3 := by

  obtain ⟨r,hr,N,hN,hLip⟩ :=
    d31_joint_multiplier_lipschitz

  let L := d25JointSize B A
  let K := 16*B/7
  let C := 2*N*L
  let D := d30ImagBudget A

  let E :=
    tempoSaddleImagBudget
      B K (N*K^3) C D

  have hL : 0 < L := by
    unfold L d25JointSize
    exact
      (show 0 < 16*B/7 by positivity).trans_le
        (le_max_right _ _)

  have hK : 0 < K := by
    unfold K
    positivity

  have hC : 0 ≤ C := by
    unfold C
    positivity

  have hD : 0 ≤ D := by
    dsimp [D,d30ImagBudget,
      d30GeomSize,tempoA16L]
    positivity

  have hE : 0 ≤ E := by
    dsimp [E,tempoSaddleImagBudget]
    positivity

  let εmax :=
    min ((min r (1/6:ℝ))/L)
      (B^2/(2*(E+1)))

  have hεmax : 0 < εmax :=
    lt_min
      (div_pos
        (lt_min hr (by norm_num)) hL)
      (by positivity)

  -- Literal value at the joint base point.

  have hsqrt :
      Real.sqrt (2*(2:ℝ)) = 2 := by

    rw [show (2:ℝ)*2 = 2^2 by norm_num,
      Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]

  have hbase :
      tempoJointH tempoJointBase = 1 := by

    have H := tempoJointH_literal 0 2 1 1 2 0 0

    rw [tempoSaddleH_limit_value] at H

    simpa [tempoJointBase,hsqrt] using H

  refine ⟨εmax,hεmax,?_⟩

  intro e lam S z he he1 hs ha hz hstat

  have hLe : L*e < min r (1/6:ℝ) := by

    have H :=
      (lt_div_iff₀ hL).mp
        (hs.trans_le (min_le_left _ _))

    simpa only [mul_comm] using H

  have hSize : L*e < min r 1 :=
    lt_min
      (hLe.trans_le (min_le_left _ _))
      (hLe.trans_le
        ((min_le_right _ _).trans (by norm_num)))

  have hLe1 : L*e < 1 :=
    hSize.trans_le (min_le_right _ _)

  let P := c18Params S.a S.b S.u S.h S.R e

  let H :=
    tempoSaddleH S.a S.b S.u S.h S.R e

  have hzero :
      (7/16:ℝ)*‖(0:ℂ)‖ ≤
        ‖((B*e:ℝ):ℂ)‖ := by

    rw [norm_zero,mul_zero]
    exact norm_nonneg _

  -- Both points belong to the same joint ball.

  have hJoint₀ :=
    (d25_physical_joint_ball
      (B:=B) (C:=A) (r:=r) (z:=(0:ℂ))
      S hB.le he.le he1 hA ha
      hzero hSize).1

  have hJointZ :=
    (d25_physical_joint_ball
      (B:=B) (C:=A) (r:=r)
      S hB.le he.le he1 hA ha
      hz hSize).2

  change (P,(0:ℂ)) ∈
    ball tempoJointBase r at hJoint₀

  change (P,z^2) ∈
    ball tempoJointBase r at hJointZ

  -- Quantitative distance of the actual
  -- center multiplier from its limit.

  have hSize₀ :
      L*e < min (2*L*e) 1 :=
    lt_min
      (by nlinarith only [mul_pos hL he])
      hLe1

  have hNear₀ :=
    (d25_physical_joint_ball
      (B:=B) (C:=A)
      (r:=2*L*e) (z:=(0:ℂ))
      S hB.le he.le he1 hA ha
      hzero hSize₀).1

  change (P,(0:ℂ)) ∈
    ball tempoJointBase (2*L*e) at hNear₀

  have hH₀ :
      tempoJointH (P,0) = H 0 :=
    tempoJointH_literal
      S.a S.b S.u S.h S.R e 0

  have hHz :
      tempoJointH (P,z^2) = H (z^2) :=
    tempoJointH_literal
      S.a S.b S.u S.h S.R e (z^2)

  have hCenter :
      ‖H 0-1‖ ≤ C*e := by

    have J :=
      hLip (P,0) hJoint₀
        tempoJointBase (mem_ball_self hr)

    rw [hH₀,hbase] at J

    calc
      _ ≤ N*dist (P,(0:ℂ)) tempoJointBase := J
      _ ≤ N*(2*L*e) :=
        mul_le_mul_of_nonneg_left
          (mem_ball.mp hNear₀).le hN.le
      _ = C*e := by
        unfold C
        ring

  -- Exact radial difference at fixed S.

  have hRad :
      dist (P,z^2) (P,(0:ℂ)) = ‖z^2‖ := by

    rw [Prod.dist_eq,dist_self,
      dist_zero_right,
      max_eq_right (norm_nonneg _)]

  have hDiff :
      ‖H (z^2)-H 0‖ ≤ N*‖z^2‖ := by

    have J :=
      hLip (P,z^2) hJointZ
        (P,0) hJoint₀

    rw [hHz,hH₀,hRad] at J

    exact J

  -- D30: actual quadratic imaginary error.

  have hGeom :
      d30GeomSize A*e ≤ 1/6 := by

    have J : d30GeomSize A ≤ L :=
      le_max_left _ _

    exact
      (mul_le_mul_of_nonneg_right J he.le).trans
        (hLe.trans_le (min_le_right _ _)).le

  have hImCenter :
      |(H 0).im-e| ≤ D*e^2 :=
    d30_physical_center_im_error
      S he.le he1 hA ha hGeom

  have hzK : ‖z‖ ≤ K*e := by

    have J := hz

    rw [Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (mul_pos hB he)] at J

    unfold K

    linarith only [J]

  -- D13: use the SAME stationary equation.

  have hIm :
      |(z^2).im+2*B^2*e^3| ≤ E*e^4 :=
    tempoSaddle_im_square_expansion H
      hB.le he.le he1
      hK.le hN.le hC hD
      hzK hDiff hCenter hImCenter hstat

  have hErr : E*e ≤ B^2/2 := by

    have J :=
      (lt_div_iff₀
        (show 0 < 2*(E+1) by positivity)).mp
        (hs.trans_le (min_le_right _ _))

    nlinarith only [J,he.le]

  -- A46: exact physical horizontal displacement.

  exact a46_actual_stationary_shift
    S z he hB hErr hIm

end
end Nuttall.DeficitII
