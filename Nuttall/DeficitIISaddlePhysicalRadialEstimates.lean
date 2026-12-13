import Nuttall.DeficitIIPhysicalJointNeighborhood
import Nuttall.DeficitIISaddleRealActionError
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Metric Filter
open scoped Topology

noncomputable section

/-- One Lipschitz constant for the actual
joint multiplier, including simultaneous
variation of the physical parameters. -/
theorem d31_joint_multiplier_lipschitz :
    ∃ r > 0, ∃ N > 0,
      ∀ x ∈ ball tempoJointBase r,
      ∀ y ∈ ball tempoJointBase r,
        ‖tempoJointH x-tempoJointH y‖ ≤
          N*dist x y := by

  have hd :=
    tempoJointH_analytic.hasStrictFDerivAt

  obtain ⟨N,hN⟩ := hd.isBigO_sub.bound

  obtain ⟨r,hr,hball⟩ :=
    Metric.eventually_nhds_iff_ball.mp hN

  refine ⟨r,hr,max N 1,?_ ,?_⟩

  · exact zero_lt_one.trans_le (le_max_right _ _)

  · intro x hx y hy

    have hxy :
        (x,y) ∈
          ball (tempoJointBase,tempoJointBase) r := by
      rw [mem_ball,Prod.dist_eq]
      exact max_lt (mem_ball.mp hx)
        (mem_ball.mp hy)

    have H := hball (x,y) hxy

    change
      ‖tempoJointH x-tempoJointH y‖ ≤
        N*‖x-y‖ at H

    rw [dist_eq_norm]

    exact H.trans
      (mul_le_mul_of_nonneg_right
        (le_max_left _ _) (norm_nonneg _))

/-- The actual physical multiplier and the exact
D20 radial remainder data, uniformly throughout
the real D25 tuning box. -/
theorem d31_physical_radial_estimates
    (t₀ M B : ℝ)
    (hM : 0 ≤ M)
    (hB : 0 < B) :
    ∃ C > 0, ∃ N > 0, ∃ M0 > 0,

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

          let H :=
            tempoSaddleH S.a S.b S.u S.h S.R e

          let x :=
            (c18Params S.a S.b S.u S.h S.R e,z^2)

          ‖H 0-1‖ ≤ C*e ∧

          ‖H (z^2)-H 0‖ ≤ N*‖z^2‖ ∧

          tempoJointH x =
            tempoJointH (x.1,0)+x.2*tempoJointH1 x ∧

          tempoJointJ x =
            (2/3 : ℂ)*tempoJointH (x.1,0)+
              x.2*tempoJointJ1 x ∧

          ‖d20JointCorrection x‖ ≤ M0 := by

  obtain ⟨rH,hrH,N,hN,hLip⟩ :=
    d31_joint_multiplier_lipschitz

  obtain ⟨rJ,hrJ,M0,hM0,hJ⟩ :=
    d20_joint_action_data

  let L := tempoA16Band M
  let T := d25JointSize B L

  have hL : 0 ≤ L := by
    dsimp [L,tempoA16Band,tempoA16L]
    positivity

  have hT : 0 < T := by
    unfold T d25JointSize
    exact (show 0 < 3*tempoA16L+L+3
      by positivity).trans_le (le_max_left _ _)

  let ρ := min rH (min rJ (1/(2*T)))

  have hρ : 0 < ρ :=
    lt_min hrH (lt_min hrJ (by positivity))

  have hρH : ρ ≤ rH := min_le_left _ _

  have hρJ : ρ ≤ rJ :=
    (min_le_right _ _).trans (min_le_left _ _)

  have hρT : ρ ≤ 1/(2*T) :=
    (min_le_right _ _).trans (min_le_right _ _)

  -- Exact central value of D13.
  have hsqrt : Real.sqrt (2*(2:ℝ)) = 2 := by
    rw [show (2:ℝ)*2 = 2^2 by norm_num,
      Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]

  have hbase : tempoJointH tempoJointBase = 1 := by
    have H := tempoJointH_literal 0 2 1 1 2 0 0
    rw [tempoSaddleH_limit_value] at H
    simpa [tempoJointBase,hsqrt] using H

  refine ⟨2*N*T,by positivity,N,hN,M0,hM0,?_⟩

  filter_upwards [
    eventually_d25_physical_joint_ball
      t₀ M B ρ hM hB hρ]
    with q H25

  intro hq e lam e₀ hclose hlam

  obtain ⟨he,he1,hS,hAll⟩ :=
    H25 hq e lam hclose hlam

  refine ⟨he,he1,hS,?_⟩

  intro S z hz H x

  let P := c18Params S.a S.b S.u S.h S.R e

  -- Both points are on the same physical chart.
  obtain ⟨hband,hcenter,_⟩ :=
    hAll S (0:ℂ) (by simp <;> positivity)

  obtain ⟨_,_,hx⟩ := hAll S z hz

  change (P,(0:ℂ)) ∈
    ball tempoJointBase ρ at hcenter

  change x ∈ ball tempoJointBase ρ at hx

  -- Extract small epsilon from the actual
  -- fifth coordinate of c18Params.
  have hpar : dist P tempoJointBase.1 < ρ := by
    have H' := hcenter
    change (P,(0:ℂ)) ∈
      ball (tempoJointBase.1,(0:ℂ)) ρ at H'
    rw [mem_ball,Prod.dist_eq] at H'
    exact (le_max_left _ _).trans_lt H'

  have heρ : e < ρ := by
    have H' :=
      (dist_pi_lt_iff hρ).mp hpar (5:Fin 7)
    change dist (e:ℂ) (0:ℂ) < ρ at H'
    rw [dist_zero_right,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos he] at H'
    exact H'

  have hTe : T*e < 1 := by
    have H' :=
      (lt_div_iff₀
        (show 0 < 2*T by positivity)).mp
        (heρ.trans_le hρT)
    nlinarith only [H']

  -- Reuse D25 with a quantitative radius,
  -- rather than repeating its coordinate proof.
  have hsize :
      T*e < min (2*T*e) 1 :=
    lt_min (by nlinarith only [mul_pos hT he]) hTe

  have hsmall :=
    (d25_physical_joint_ball
      (B:=B) (C:=L) (r:=2*T*e) (z:=(0:ℂ))
      S hB.le he.le he1 hL hband
      (by simp <;> positivity) hsize).1

  change (P,(0:ℂ)) ∈
    ball tempoJointBase (2*T*e) at hsmall

  have hdist :
      dist (P,(0:ℂ)) tempoJointBase ≤ 2*T*e :=
    (mem_ball.mp hsmall).le

  have hcH :
      (P,(0:ℂ)) ∈ ball tempoJointBase rH :=
    ball_subset_ball hρH hcenter

  have hxH : x ∈ ball tempoJointBase rH :=
    ball_subset_ball hρH hx

  have hxJ : x ∈ ball tempoJointBase rJ :=
    ball_subset_ball hρJ hx

  have hHc : tempoJointH (P,0) = H 0 :=
    tempoJointH_literal
      S.a S.b S.u S.h S.R e 0

  have hHx : tempoJointH x = H (z^2) :=
    tempoJointH_literal
      S.a S.b S.u S.h S.R e (z^2)

  -- First required estimate: full complex H(0).
  have hc :=
    hLip (P,0) hcH tempoJointBase
      (mem_ball_self hrH)

  rw [hHc,hbase] at hc

  have hnear : ‖H 0-1‖ ≤ (2*N*T)*e := by
    calc
      _ ≤ N*dist (P,(0:ℂ)) tempoJointBase := hc
      _ ≤ N*(2*T*e) :=
        mul_le_mul_of_nonneg_left hdist hN.le
      _ = _ := by ring

  -- Second required estimate: exact radial
  -- difference at fixed physical parameters.
  have hdRad : dist x (P,(0:ℂ)) = ‖z^2‖ := by
    change dist (P,z^2) (P,(0:ℂ)) = _
    rw [Prod.dist_eq,dist_self,dist_zero_right,
      max_eq_right (norm_nonneg _)]

  have hdiff := hLip x hxH (P,0) hcH

  rw [hHx,hHc,hdRad] at hdiff

  exact ⟨hnear,hdiff,hJ x hxJ⟩

end
end Nuttall.DeficitII
