import Nuttall.DeficitIICentralParameterLimit
import Nuttall.DeficitIISaddleCommonPhase
import Nuttall.DeficitIISaddleBranchStability
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Metric Filter
open scoped Topology

noncomputable section

def d25JointSize (B C : ℝ) : ℝ :=
  max (3*tempoA16L+C+3) (16*B/7)

/-- The literal C18 coordinates and their square
lift belong to the same prescribed joint ball.

The last hypothesis on z is exactly the
quantitative size receipt from D9. -/
theorem d25_physical_joint_ball
    {e lam B C r : ℝ}
    (S : TempoA16Saddle e lam)
    {z : ℂ}
    (hB : 0 ≤ B)
    (he : 0 ≤ e)
    (he1 : e ≤ 1)
    (hC : 0 ≤ C)
    (ha : |S.a| ≤ C*e^3)
    (hz : (7/16 : ℝ)*‖z‖ ≤
      ‖((B*e : ℝ) : ℂ)‖)
    (hsize : d25JointSize B C*e < min r 1) :

    let x := (c18Params S.a S.b S.u S.h S.R e,z)

    x ∈ ball tempoJointBase r ∧
      c18Square x ∈ ball tempoJointBase r := by

  intro x

  let L := 3*tempoA16L+C+3

  have hL : 0 ≤ L := by
    dsimp [L,tempoA16L]
    positivity

  have hdist := a18_saddle_dist_le S he he1 hC ha

  have hcoord :=
    (dist_pi_le_iff (mul_nonneg hL he)).mp hdist

  have hcast (i : Fin 7) :
      dist ((a18Parameters S i : ℝ) : ℂ)
        ((a18P0 i : ℝ) : ℂ) ≤ L*e := by
    rw [Complex.isometry_ofReal.dist_eq]
    exact hcoord i

  have hb : |S.b-2| ≤ L*e := by
    simpa [a18Parameters,a18P0,Real.dist_eq]
      using hcoord 1

  -- The only additional coordinate in C18.
  have hsqrt :
      |Real.sqrt (2*S.b)-2| ≤ |S.b-2| := by

    have hs := Real.sq_sqrt
      (show 0 ≤ 2*S.b by
        linarith only [S.b_pos])

    have hid :
        (Real.sqrt (2*S.b)-2)*
          (Real.sqrt (2*S.b)+2) =
            2*(S.b-2) := by
      nlinarith only [hs]

    have H := congrArg abs hid

    simp only [abs_mul,
      abs_of_nonneg
        (show 0 ≤ Real.sqrt (2*S.b)+2 by positivity),
      abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      at H

    have H' := mul_le_mul_of_nonneg_left
      (show 2 ≤ Real.sqrt (2*S.b)+2 by
        linarith only [Real.sqrt_nonneg (2*S.b)])
      (abs_nonneg (Real.sqrt (2*S.b)-2))

    nlinarith only [H,H']

  have hparam :
      dist (c18Params S.a S.b S.u S.h S.R e)
        tempoJointBase.1 ≤ L*e := by

    apply (dist_pi_le_iff
      (mul_nonneg hL he)).mpr

    intro i

    fin_cases i
    · simpa [c18Params,tempoJointBase,
        a18Parameters,a18P0] using hcast 0
    · simpa [c18Params,tempoJointBase,
        a18Parameters,a18P0] using hcast 1
    · simpa [c18Params,tempoJointBase,
        a18Parameters,a18P0] using hcast 2
    · simpa [c18Params,tempoJointBase,
        a18Parameters,a18P0] using hcast 3
    · simpa [c18Params,tempoJointBase,
        a18Parameters,a18P0] using hcast 4
    · simpa [c18Params,tempoJointBase,
        a18Parameters,a18P0] using hcast 6
    · have H :
          dist ((Real.sqrt (2*S.b) : ℝ) : ℂ)
            ((2 : ℝ) : ℂ) ≤ L*e := by
        rw [Complex.isometry_ofReal.dist_eq,
          Real.dist_eq]
        exact hsqrt.trans hb
      simpa [c18Params,tempoJointBase] using H

  have hzsize : ‖z‖ ≤ (16*B/7)*e := by
    rw [Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hB he)] at hz
    linarith only [hz]

  have hzD : ‖z‖ ≤ d25JointSize B C*e :=
    hzsize.trans
      (mul_le_mul_of_nonneg_right
        (le_max_right _ _) he)

  have hpD :
      dist x.1 tempoJointBase.1 ≤
        d25JointSize B C*e :=
    hparam.trans
      (mul_le_mul_of_nonneg_right
        (le_max_left _ _) he)

  have hrSize : d25JointSize B C*e < r :=
    hsize.trans_le (min_le_left _ _)

  have hz1 : ‖z‖ ≤ 1 :=
    hzD.trans
      (hsize.le.trans (min_le_right _ _))

  have hz2 : ‖z^2‖ ≤ ‖z‖ := by
    rw [Complex.norm_pow]
    nlinarith only [
      mul_nonneg (norm_nonneg z)
        (sub_nonneg.mpr hz1)]

  constructor

  · change (x.1,z) ∈
      ball (tempoJointBase.1,(0:ℂ)) r
    rw [mem_ball,Prod.dist_eq,dist_zero_right]
    exact max_lt
      (hpD.trans_lt hrSize)
      (hzD.trans_lt hrSize)

  · change (x.1,z^2) ∈
      ball (tempoJointBase.1,(0:ℂ)) r
    rw [mem_ball,Prod.dist_eq,dist_zero_right]
    exact max_lt
      (hpD.trans_lt hrSize)
      (hz2.trans_lt (hzD.trans_lt hrSize))

/-- Uniform receipt for the full real tuning box.

No new scalar saddle or small-root parametrization
is selected. Every literal A16 saddle and every
D9-sized root satisfies the same ball inclusion. -/
theorem eventually_d25_physical_joint_ball
    (t₀ M B r : ℝ)
    (hM : 0 ≤ M)
    (hB : 0 < B)
    (hr : 0 < r) :
    ∀ᶠ q : ℕ in atTop,
      ∀ (hq : 0 < q) (e lam : ℝ),

      let e₀ := tempoPhysicalEps q hq t₀

      |e-e₀| ≤ (M+1)*e₀^3 →

      |lam-(1+e₀*tempoA16CentralU e₀)| ≤
        10/(q:ℝ) →

      0 < e ∧ e ≤ 1 ∧
      Nonempty (TempoA16Saddle e lam) ∧

      ∀ (S : TempoA16Saddle e lam) (z : ℂ),
        (7/16 : ℝ)*‖z‖ ≤
          ‖((B*e : ℝ) : ℂ)‖ →

        let x :=
          (c18Params S.a S.b S.u S.h S.R e,z)

        |S.a| ≤ tempoA16Band M*e^3 ∧
        x ∈ ball tempoJointBase r ∧
        c18Square x ∈ ball tempoJointBase r := by

  let C := tempoA16Band M
  let D := d25JointSize B C

  have hL : 0 < tempoA16L := by
    unfold tempoA16L
    positivity

  have hC : 0 ≤ C := by
    dsimp [C,tempoA16Band]
    positivity

  have hD : 0 < D := by
    unfold D d25JointSize
    exact (show 0 < 3*tempoA16L+C+3
      by positivity).trans_le (le_max_left _ _)

  have hδ : 0 < min r 1/(2*D) :=
    div_pos (lt_min hr zero_lt_one)
      (by positivity)

  filter_upwards [
    eventually_tempo_physicalEps_small t₀
      (show (0:ℝ)<1/12 by norm_num),
    eventually_tempo_physicalEps_small t₀
      (show 0<1/(8*tempoA16L) by positivity),
    eventually_tempo_physicalEps_small t₀
      (show 0<1/(2*(M+1)) by positivity),
    eventually_tempo_physicalEps_small t₀ hδ,
    eventually_tempo_mesh_le_cubic t₀]
    with q hs hLs hMs hDs hmesh

  intro hq e lam e₀ hclose hlam

  have he₀ : 0 < e₀ :=
    tempo_physicalEps_pos q hq t₀

  have he₀s : e₀ ≤ 1/12 := (hs hq).le

  have he₀1 : e₀ ≤ 1 :=
    he₀s.trans (by norm_num)

  have hm : e₀ < 1/(2*(M+1)) := hMs hq

  have hm1 : (M+1)*e₀ ≤ 1/2 := by
    have H := (lt_div_iff₀
      (show 0<2*(M+1) by positivity)).mp hm
    nlinarith only [H]

  have heSq : e₀^2 ≤ e₀ := by
    nlinarith only [mul_nonneg he₀.le
      (sub_nonneg.mpr he₀1)]

  have hm2 : (M+1)*e₀^2 ≤ 1/2 :=
    (mul_le_mul_of_nonneg_left heSq
      (by positivity)).trans hm1

  have hgap : (M+1)*e₀^3 ≤ e₀/2 := by
    have H := mul_le_mul_of_nonneg_right hm2 he₀.le
    nlinarith only [H]

  have heLo : e₀ ≤ 2*e := by
    linarith only [(abs_le.mp hclose).1,hgap]

  have heHi : e ≤ 2*e₀ := by
    linarith only [(abs_le.mp hclose).2,hgap,he₀.le]

  have he : 0 < e := by linarith only [heLo,he₀]
  have he1 : e ≤ 1 := by linarith only [heHi,he₀s]

  have he₀L : e₀*tempoA16L ≤ 1/8 := by
    have H : e₀ < 1/(8*tempoA16L) := hLs hq
    have J := (lt_div_iff₀
      (show 0<8*tempoA16L by positivity)).mp H
    nlinarith only [J]

  have heL : e*tempoA16L ≤ 1/4 := by
    have H := mul_le_mul_of_nonneg_right heHi hL.le
    nlinarith only [H,he₀L]

  let v₀ := tempoA16CentralU e₀
  let v := tempoA16CentralU e

  have hv₀ := tempoA16_central_spec he₀.le
    (he₀L.trans (by norm_num))

  have hv := tempoA16_central_spec he.le heL

  have hv₀pos : 0 ≤ v₀ := by
    linarith only [hv₀.1.1]

  have hnear :
      |lam-(1+e₀*v₀)| ≤ e₀^3 :=
    hlam.trans (hmesh hq)

  have hp := pow_le_pow_left₀ he₀.le he₀s 3

  have hv₀up := mul_le_mul he₀s hv₀.1.2
    hv₀pos (by norm_num : (0:ℝ) ≤ 1/12)

  have hlam0 : 0 < lam := by
    linarith only [(abs_le.mp hnear).1,hp,
      mul_nonneg he₀.le hv₀pos]

  have hlam1 : lam ≤ 4/3 := by
    linarith only [(abs_le.mp hnear).2,hp,hv₀up]

  have hmove := tempoA16_central_lambda_move
    he.le he1 hv.1 hv₀.1 hv.2 hv₀.2

  have hLamNear :
      |lam-(1+e*v)| ≤
        (1+(2+4*tempoA16L)*(M+1))*e₀^3 := by

    calc
      _ = |(lam-(1+e₀*v₀))+
            ((1+e₀*v₀)-(1+e*v))| := by
        congr 1 <;> ring
      _ ≤ |lam-(1+e₀*v₀)|+
            |(1+e₀*v₀)-(1+e*v)| :=
        abs_add_le _ _
      _ ≤ e₀^3+
          (2+4*tempoA16L)*((M+1)*e₀^3) := by
        rw [abs_sub_comm (1+e₀*v₀)]
        exact add_le_add hnear
          (hmove.trans
            (mul_le_mul_of_nonneg_left hclose
              (by positivity)))
      _ = _ := by ring

  have hsize : D*e < min r 1 := by
    have H : e₀ < min r 1/(2*D) := hDs hq
    have J := (lt_div_iff₀
      (show 0<2*D by positivity)).mp H
    have K := mul_le_mul_of_nonneg_left heHi hD.le
    nlinarith only [J,K]

  refine ⟨he,he1,
    tempoA16_exists_saddle he.le heL hlam0 hlam1,?_⟩

  intro S z hz

  have ha :
      |S.a| ≤ C*e^3 := by

    calc
      _ ≤ 9*|(lam-(1+e*v))| :=
        tempoA16_saddle_central_bound he S hv.1 hv.2
      _ ≤ 9*((1+(2+4*tempoA16L)*(M+1))*e₀^3) :=
        mul_le_mul_of_nonneg_left hLamNear (by norm_num)
      _ ≤ 9*((1+(2+4*tempoA16L)*(M+1))*(2*e)^3) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ he₀.le heLo 3)
            (by positivity))
          (by norm_num)
      _ = C*e^3 := by
        unfold C tempoA16Band
        ring

  exact ⟨ha,d25_physical_joint_ball S
    hB.le he.le he1 hC ha hz hsize⟩

end
end Nuttall.DeficitII
