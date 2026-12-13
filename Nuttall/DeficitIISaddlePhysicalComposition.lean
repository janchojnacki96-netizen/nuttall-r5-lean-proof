import Nuttall.DeficitIISaddleStationaryIdentification
import Nuttall.DeficitIISaddlePhysicalRadialEstimates
import Nuttall.DeficitIISaddlePhysicalCenterError
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Metric Filter
open Nuttall.DeficitI.PhaseGraphSlope
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedRoot
open scoped Topology

noncomputable section

/-- Uniform physical stationary branch and its
literal fifth-order real action error.

All radii and error constants are selected
before the physical rank and tuning parameters. -/
theorem d33_physical_saddle_composition
    (t₀ M B : ℝ)
    (hM : 0 ≤ M)
    (hB : 0 < B)
    (α : ℂ)
    (hα : α^2 = I) :

    ∃ r > 0, r ≤ 1 ∧
    ∃ s > 0, s < r ∧
    ∃ N > 0, ∃ E ≥ 0,

      ∀ᶠ q : ℕ in atTop,
        ∀ (hq : 0 < q) (e lam : ℝ),

        let e₀ := tempoPhysicalEps q hq t₀

        |e-e₀| ≤ (M+1)*e₀^3 →

        |lam-(1+e₀*tempoA16CentralU e₀)| ≤
          10/(q:ℝ) →

        0 < e ∧ e ≤ 1 ∧
        Nonempty (TempoA16Saddle e lam) ∧

        ∀ S : TempoA16Saddle e lam,

          let H :=
            tempoSaddleH S.a S.b S.u S.h S.R e

          C18Disk S.a S.b S.u S.h S.R
            lam e r α ∧

          (∀ t ∈ ball (0:ℂ) r,
            ‖deriv H t‖ ≤ N) ∧

          ∀ χ : ℝ → ℝ,

          ∃! z : ℂ,
            z ∈ closedBall (0:ℂ) s ∧

            z*H (z^2) = ((B*e:ℝ):ℂ) ∧

            (7/16:ℝ)*‖z‖ ≤ ‖((B*e:ℝ):ℂ)‖ ∧

            let w := c18W S.a S.b z

            S.a < w.re ∧
            S.b < w.im ∧

            ‖w-cartPoint S.a S.b‖ < r^2 ∧

            c18ActualLift S.a S.b χ w = z ∧

            curvedRoot S.a S.b χ w =
              c18T S.b z ∧

            curvedRoot S.a S.b χ w *
              phaseM S.u S.h S.R e w =
                ((B*e:ℝ):ℂ) ∧

            |(c18LiteralPhi
                S.a S.b S.u S.h S.R lam e χ w -
                  ((B*e:ℝ):ℂ)*w).re +
              B*e*(S.a+(2/3)*B^2*e^3)|
                ≤ E*e^5 := by

  -- D31: radial estimates and exact
  -- remainder coefficient, uniformly.
  obtain ⟨C,hC,N₀,hN₀,M₀,hM₀,H31⟩ :=
    d31_physical_radial_estimates t₀ M B hM hB

  let D := d30ImagBudget (tempoA16Band M)
  let K := 16*B/7

  have hD : 0 ≤ D := by
    dsimp [D,d30ImagBudget,d30GeomSize,
      tempoA16Band,tempoA16L]
    positivity

  have hK : 0 < K := by
    dsimp [K]
    positivity

  -- Exact central value of the joint multiplier.
  have hsqrt : Real.sqrt (2*(2:ℝ)) = 2 := by
    rw [show (2:ℝ)*2 = 2^2 by norm_num,
      Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]

  have hbase : tempoJointH tempoJointBase = 1 := by
    have H := tempoJointH_literal 0 2 1 1 2 0 0
    rw [tempoSaddleH_limit_value] at H
    simpa [tempoJointBase,hsqrt] using H

  obtain ⟨rN,hrN,N,hN,hDer⟩ :=
    tempoSaddle_common_multiplier_bounds
      tempoJointH tempoJointBase.1
      (show AnalyticAt ℂ tempoJointH
        (tempoJointBase.1,0) from tempoJointH_analytic)
      (show tempoJointH (tempoJointBase.1,0) = 1
        from hbase)

  obtain ⟨rC,hrC,hrC1,hDisk⟩ :=
    c18_common_physical_disk

  let r := min rC rN

  have hr : 0 < r := lt_min hrC hrN
  have hrC' : r ≤ rC := min_le_left _ _
  have hrN' : r ≤ rN := min_le_right _ _
  have hr1 : r ≤ 1 := hrC'.trans hrC1

  -- A fixed closed inverse disk inside C18.
  let s := min (r/2) (1/(48*N))

  have hs : 0 < s :=
    lt_min (by positivity) (by positivity)

  have hsr : s < r :=
    (min_le_left _ _).trans_lt
      (by linarith only [hr])

  have hs1 : s ≤ 1 := hsr.le.trans hr1

  have hguard : 3*N*s^2 ≤ 1/16 := by

    have J :=
      (le_div_iff₀
        (show 0 < 48*N by positivity)).mp
        (show s ≤ 1/(48*N) from min_le_right _ _)

    have hs2 : s^2 ≤ s := by
      nlinarith only [
        mul_nonneg hs.le (sub_nonneg.mpr hs1)]

    have L := mul_le_mul_of_nonneg_left hs2
      (show 0 ≤ 3*N by positivity)

    nlinarith only [J,L]

  let U := C+N*K^2
  let V := D+N*K^2

  have hU : 0 < U := by
    dsimp [U]
    positivity

  have hV : 0 < V := by
    dsimp [V]
    positivity

  -- D25 with a radius small enough for all
  -- remaining D32 quantitative guards.
  let ρ := min r
    (min ((7/16)*s/B)
      (min (1/(4*U)) (1/(2*V))))

  have hρ : 0 < ρ :=
    lt_min hr
      (lt_min (by positivity)
        (lt_min (by positivity) (by positivity)))

  have hρr : ρ ≤ r := min_le_left _ _

  have hρimage : ρ ≤ (7/16)*s/B :=
    (min_le_right _ _).trans (min_le_left _ _)

  have hρU : ρ ≤ 1/(4*U) :=
    (min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))

  have hρV : ρ ≤ 1/(2*V) :=
    (min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))

  -- Literal D20 budget, with D31's difference
  -- constant N₀, not D14's derivative constant N.
  let E :=
    M₀*K^5+(B/3)*
      tempoSaddleImagBudget B K (N₀*K^3) C D

  have hE : 0 ≤ E := by
    dsimp [E,tempoSaddleImagBudget]
    positivity

  refine ⟨r,hr,hr1,s,hs,hsr,N,hN,E,hE,?_⟩

  filter_upwards [
    H31,
    eventually_d30_physical_center_im_error
      t₀ M B hM hB,
    eventually_d25_physical_joint_ball
      t₀ M B ρ hM hB hρ]
    with q H31' H30 H25

  intro hq e lam e₀ hclose hlam

  obtain ⟨he,he1,hS,hAll25⟩ :=
    H25 hq e lam hclose hlam

  obtain ⟨_,_,_,hAll30⟩ :=
    H30 hq e lam hclose hlam

  obtain ⟨_,_,_,hAll31⟩ :=
    H31' hq e lam hclose hlam

  refine ⟨he,he1,hS,?_⟩

  intro S H

  let P := c18Params S.a S.b S.u S.h S.R e

  have hzero :
      (7/16:ℝ)*‖(0:ℂ)‖ ≤ ‖((B*e:ℝ):ℂ)‖ := by
    rw [norm_zero,mul_zero]
    exact norm_nonneg _

  obtain ⟨_,hp0,_⟩ := hAll25 S 0 hzero

  have hpDist : dist P tempoJointBase.1 < ρ := by
    change (P,(0:ℂ)) ∈
      ball (tempoJointBase.1,(0:ℂ)) ρ at hp0
    rw [mem_ball,Prod.dist_eq] at hp0
    exact (le_max_left _ _).trans_lt hp0

  -- Actual physical epsilon is a coordinate
  -- of the same joint point.
  have heρ : e < ρ := by
    have J :=
      (dist_pi_lt_iff hρ).mp hpDist (5:Fin 7)
    change dist (e:ℂ) (0:ℂ) < ρ at J
    rw [dist_zero_right,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos he] at J
    exact J

  have hpNorm : ‖P-tempoJointBase.1‖ < ρ := by
    rwa [dist_eq_norm] at hpDist

  have himage : B*e ≤ (7/16)*s := by
    have J :=
      (lt_div_iff₀ hB).mp
        (heρ.trans_le hρimage)
    nlinarith only [J]

  have hUsmall : U*e ≤ 1/4 := by
    have J :=
      (lt_div_iff₀
        (show 0 < 4*U by positivity)).mp
        (heρ.trans_le hρU)
    nlinarith only [J]

  have hVsmall : V*e ≤ 1/2 := by
    have J :=
      (lt_div_iff₀
        (show 0 < 2*V by positivity)).mp
        (heρ.trans_le hρV)
    nlinarith only [J]

  -- C18 on the actual A16 scalar saddle.
  have hsum : S.R = S.u+S.h := by
    linarith only [S.u_eq]

  have disk₀ :=
    hDisk S.a S.b S.u S.h S.R lam e α
      (hpNorm.trans_le (hρr.trans hrC'))
      hα (by linarith only [S.u_lower]) S.b_pos (by linarith only [S.R_box.1])
      S.a_eq S.b_eq hsum
      (a18_lambda_eq S he.le)

  have hsub :
      ball (0:ℂ) r ⊆ ball (0:ℂ) rC :=
    ball_subset_ball hrC'

  have disk :
      C18Disk S.a S.b S.u S.h S.R lam e r α :=
    ⟨fun t ht => disk₀.multiplier t (hsub ht),
     fun t ht => disk₀.factor_sector t (hsub ht),
     fun z hz => disk₀.sheets z (hsub hz),
     fun z hz => disk₀.derivative z (hsub hz),
     fun z hz => disk₀.radial z (hsub hz)⟩

  have hEq :
      (fun t : ℂ => tempoJointH (P,t)) = H :=
    funext
      (tempoJointH_literal
        S.a S.b S.u S.h S.R e)

  have hder (t : ℂ) (ht : t ∈ ball (0:ℂ) r) :
      ‖deriv H t‖ ≤ N := by

    rw [← hEq]

    exact
      (hDer P
        (hpNorm.trans_le (hρr.trans hrN'))
        t (ball_subset_ball hrN' ht)).2.2

  have hcenter : ‖H 0-1‖ ≤ C*e :=
    (hAll31 S 0 hzero).1

  have him : |(H 0).im-e| ≤ D*e^2 :=
    hAll30 S

  refine ⟨disk,hder,?_⟩

  intro χ

  -- D32 constructs the unique small stationary
  -- coordinate on the actual curved sheet.
  obtain ⟨z,⟨hz,hstat,hsize,hright,htop,
      hmove,hLift,hRoot,hStation⟩,huniq⟩ :=
    d32_stationary_branch_identification
      χ hB he he1 S.b_pos hr hr1 hs hsr
      hC.le hD hN.le disk
      hcenter him hder hguard himage
      hUsmall hVsmall

  let w := c18W S.a S.b z

  have hzK : ‖z‖ ≤ K*e := by
    have J := hsize
    rw [Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (mul_pos hB he)] at J
    dsimp [K]
    linarith only [J]

  -- Evaluate the D31 remainder data at precisely
  -- the D32 root, not an independently chosen z.
  obtain ⟨_,hdiff,hHfactor,hJfactor,hcoef⟩ :=
    hAll31 S z hsize

  have hsolve :
      2/S.R = 1+e*(Real.log S.u+1-
        (9/4-2*Real.log 2)) := by
    simpa only [tempoSaddleC] using S.solve

  have h20 :=
    d20_physical_real_action_error
      (B:=B) (K:=K) (M:=N₀)
      (C:=C) (D:=D) (M0:=M₀)
      (χ:=χ) (w:=w)
      hr hr1 hα (by linarith only [S.u_lower]) S.h_pos S.b_pos
      S.a_eq S.b_eq hsolve disk
      hright htop.le hmove
      hB.le he.le he1 hK.le
      hN₀.le hC.le hD hM₀.le

  -- This is the essential physical identification.
  dsimp only at h20
  rw [hLift] at h20

  have herr :=
    h20 hzK hcenter him hdiff hstat
      hHfactor hJfactor hcoef

  refine ⟨z,⟨hz,hstat,hsize,hright,htop,
    hmove,hLift,hRoot,hStation,herr⟩,?_⟩

  intro y hy

  obtain ⟨hyb,hys,hySize,hyR,hyI,
    hyMove,hyLift,hyRoot,hyStation,_⟩ := hy

  exact huniq y ⟨hyb,hys,hySize,hyR,hyI,
    hyMove,hyLift,hyRoot,hyStation⟩

end
end Nuttall.DeficitII
