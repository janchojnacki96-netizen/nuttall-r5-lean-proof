import Nuttall.DeficitIISaddleBranchStability
import Nuttall.DeficitIISaddlePhysicalPhaseReceipt
import Nuttall.DeficitIISaddleCommonMultiplier
import Nuttall.DeficitIISaddleCurvature
import Nuttall.DeficitIISaddleGaussian
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Metric
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.AnalyticEndpointChart
open Nuttall.DeficitI.PhaseGraphSlope

noncomputable section

/-- The stationary equation selects the lower
right quadrant of the regular saddle coordinate. -/
private theorem d32_stationary_sector
    {z V : ℂ} {c : ℝ}
    (hc : 0 < c)
    (hV : ‖V-1‖ ≤ 1/4)
    (hi : 0 < V.im)
    (hstat : z*V = (c:ℂ)) :
    0 < z.re ∧ z.im < 0 ∧
      -z.im < z.re := by

  have hrV := (Complex.abs_re_le_norm (V-1)).trans hV
  have hiV := (Complex.abs_im_le_norm (V-1)).trans hV

  rw [Complex.sub_re,Complex.one_re] at hrV
  rw [Complex.sub_im,Complex.one_im,sub_zero] at hiV

  have hRe : 0 < V.re := by
    linarith only [(abs_le.mp hrV).1]

  have horder : V.im < V.re := by
    linarith only [
      (abs_le.mp hrV).1,(abs_le.mp hiV).2]

  have hR := congrArg Complex.re hstat
  have hI := congrArg Complex.im hstat

  simp only [Complex.mul_re,Complex.ofReal_re] at hR
  simp only [Complex.mul_im,Complex.ofReal_im] at hI

  have hzr : 0 < z.re := by
    by_contra! hn

    have H := mul_nonpos_of_nonpos_of_nonneg
      hn hi.le

    have hzi : 0 ≤ z.im := by
      by_contra! hj
      have J := mul_neg_of_neg_of_pos hj hRe
      linarith only [H,J,hI]

    have H1 := mul_nonpos_of_nonpos_of_nonneg
      hn hRe.le
    have H2 := mul_nonneg hzi hi.le

    linarith only [H1,H2,hR,hc]

  have hzi : z.im < 0 := by
    by_contra! hn
    have H := mul_pos hzr hi
    have J := mul_nonneg hn hRe.le
    linarith only [H,J,hI]

  have hsector : -z.im < z.re := by
    by_contra! hn

    have H := mul_le_mul_of_nonneg_right
      hn hRe.le

    have J := mul_lt_mul_of_pos_left
      horder hzr

    nlinarith only [H,J,hI]

  exact ⟨hzr,hzi,hsector⟩

/-- The unique small D9 solution is the actual
C18 stationary point, on the selected curved
root sheet.

No independent choice of saddle or square root. -/
theorem d32_stationary_branch_identification
    {a b u h R lam e B C D N r s : ℝ}
    {α : ℂ}
    (χ : ℝ → ℝ)
    (hB : 0 < B)
    (he : 0 < e)
    (he1 : e ≤ 1)
    (hb : 0 < b)
    (hr : 0 < r)
    (hr1 : r ≤ 1)
    (hs : 0 < s)
    (hsr : s < r)
    (hC : 0 ≤ C)
    (hD : 0 ≤ D)
    (hN : 0 ≤ N)
    (disk : C18Disk a b u h R lam e r α) :

    let H := tempoSaddleH a b u h R e
    let K := 16*B/7

    ‖H 0-1‖ ≤ C*e →
    |(H 0).im-e| ≤ D*e^2 →

    (∀ t ∈ ball (0:ℂ) r,
      ‖deriv H t‖ ≤ N) →

    3*N*s^2 ≤ 1/16 →
    B*e ≤ (7/16)*s →

    (C+N*K^2)*e ≤ 1/4 →
    (D+N*K^2)*e ≤ 1/2 →

    ∃! z : ℂ,
      z ∈ closedBall (0:ℂ) s ∧
      z*H (z^2) = ((B*e:ℝ):ℂ) ∧
      (7/16:ℝ)*‖z‖ ≤ ‖((B*e:ℝ):ℂ)‖ ∧

      let w := c18W a b z

      a < w.re ∧
      b < w.im ∧
      ‖w-cartPoint a b‖ < r^2 ∧
      c18ActualLift a b χ w = z ∧
      curvedRoot a b χ w = c18T b z ∧
      curvedRoot a b χ w *
        phaseM u h R e w = ((B*e:ℝ):ℂ) := by

  intro H K hcenter him hder hguard
    himage hU hV

  have hK : 0 ≤ K := by
    dsimp [K]
    positivity

  have hCsmall : C*e ≤ 1/4 := by
    have J := mul_nonneg
      (mul_nonneg hN (sq_nonneg K)) he.le
    nlinarith only [hU,J]

  have h0 : (1/2:ℝ) ≤ ‖H 0‖ := by
    have J := norm_sub_le (H 0) (H 0-1)
    rw [show H 0-(H 0-1)=1 by ring,norm_one] at J
    linarith only [J,hcenter,hCsmall]

  have hnorm (v : ℂ)
      (hv : v ∈ closedBall (0:ℂ) s) :
      ‖v‖ ≤ s := by
    simpa only [mem_closedBall,dist_zero_right]
      using hv

  have hsqball (v : ℂ)
      (hv : v ∈ closedBall (0:ℂ) s) :
      v^2 ∈ ball (0:ℂ) r := by

    have hv1 := (hnorm v hv).trans
      (hsr.le.trans hr1)

    rw [mem_ball,dist_zero_right,Complex.norm_pow]

    have J : ‖v‖^2 ≤ ‖v‖ := by
      nlinarith only [
        mul_nonneg (norm_nonneg v)
          (sub_nonneg.mpr hv1)]

    exact J.trans_lt ((hnorm v hv).trans_lt hsr)

  have hAnalytic (v : ℂ)
      (hv : v ∈ closedBall (0:ℂ) s) :
      AnalyticAt ℂ H (v^2) :=
    disk.multiplier _ (hsqball v hv)

  -- Reuse D14's uniform radial difference.
  have hloc (v : ℂ)
      (hv : v ∈ closedBall (0:ℂ) s) :
      ‖H (v^2)-H 0‖ ≤ N*‖v‖^2 := by

    have J := tempoSaddle_uniform_H_difference
      H hr (hsqball v hv)
      (fun t ht =>
        ⟨disk.multiplier t ht,hder t ht⟩)

    simpa only [Complex.norm_pow] using J

  -- Quantitative D9 chart guard on the
  -- smaller closed disk.
  have hnear (v : ℂ)
      (hv : v ∈ closedBall (0:ℂ) s) :
      ‖tempoSaddleMapDeriv H v-H 0‖ ≤
        (1/8:ℝ)*‖H 0‖ := by

    have hprod :
        ‖v*(deriv H (v^2)*(2*v))‖ ≤
          2*N*‖v‖^2 := by

      simp only [norm_mul,
        show ‖(2:ℂ)‖=2 by norm_num]

      calc
        _ ≤ ‖v‖*(N*(2*‖v‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right
              (hder _ (hsqball v hv))
              (by positivity))
            (norm_nonneg v)
        _ = _ := by ring

    unfold tempoSaddleMapDeriv

    rw [show H (v^2)+
        v*(deriv H (v^2)*(2*v))-H 0 =
          (H (v^2)-H 0)+
            v*(deriv H (v^2)*(2*v))
        by ring]

    calc
      _ ≤ ‖H (v^2)-H 0‖+
          ‖v*(deriv H (v^2)*(2*v))‖ :=
        norm_add_le _ _
      _ ≤ N*‖v‖^2+2*N*‖v‖^2 :=
        add_le_add (hloc v hv) hprod
      _ = 3*N*‖v‖^2 := by ring
      _ ≤ 3*N*s^2 :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀
            (norm_nonneg v) (hnorm v hv) 2)
          (by positivity)
      _ ≤ 1/16 := hguard
      _ ≤ _ := by linarith only [h0]

  have hw :
      ‖((B*e:ℝ):ℂ)‖ ≤ (7/16:ℝ)*s := by
    rw [Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (mul_pos hB he)]
    exact himage

  obtain ⟨z,⟨hz,hstat,hsize⟩,huniq⟩ :=
    tempoSaddle_small_branch H s hs
      h0 hAnalytic hnear ((B*e:ℝ):ℂ) hw

  change z*H (z^2) = ((B*e:ℝ):ℂ) at hstat

  have hzK : ‖z‖ ≤ K*e := by
    have J := hsize
    rw [Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (mul_pos hB he)] at J
    dsimp [K]
    linarith only [J]

  have hmul :=
    tempoSaddle_multiplier_at_saddle
      he.le he1 hK hN hzK
      (hloc z hz) hcenter him

  have hVs : ‖H (z^2)-1‖ ≤ 1/4 :=
    hmul.1.trans hU

  have hVi : 0 < (H (z^2)).im := by

    have J :=
      mul_le_mul_of_nonneg_right hV he.le

    nlinarith only [(abs_le.mp hmul.2).1,J,he]

  obtain ⟨hzr,hzi,hzs⟩ :=
    d32_stationary_sector
      (mul_pos hB he) hVs hVi hstat

  have hz2re : 0 < (z^2).re := by
    rw [pow_two,Complex.mul_re]
    have J := mul_pos
      (show 0 < z.re+z.im by linarith only [hzs])
      (show 0 < z.re-z.im by linarith only [hzr,hzi])
    nlinarith only [J]

  have hz2im : (z^2).im < 0 := by
    rw [pow_two,Complex.mul_im]
    nlinarith only [mul_neg_of_pos_of_neg hzr hzi]

  let w := c18W a b z

  have hright : a < w.re := by
    change a < (cartPoint a b+I*z^2).re
    rw [Complex.add_re,cartPoint_re,Complex.I_mul_re]
    linarith only [hz2im]

  have htop : b < w.im := by
    change b < (cartPoint a b+I*z^2).im
    rw [Complex.add_im,cartPoint_im,Complex.I_mul_im]
    linarith only [hz2re]

  have ht : c18LocalT a b w = z^2 := by
    unfold c18LocalT
    dsimp only [w,c18W]
    rw [show cartPoint a b+I*z^2-cartPoint a b =
      I*z^2 by ring,← mul_assoc]
    rw [show -I*I=1 by
      rw [neg_mul,← pow_two,Complex.I_sq,neg_neg]]
    simp

  have hsector :
      |(c18Factor b (c18LocalT a b w)).im| <
        (c18Factor b (c18LocalT a b w)).re := by
    rw [ht]
    exact disk.factor_sector _ (hsqball z hz)

  obtain ⟨hActualSq,hActualRe,_,_,_,hActualT⟩ :=
    c18_actual_lift_receipt
      a b χ w hb hright htop.le hsector

  have hLift : c18ActualLift a b χ w = z :=
    c12_positive_square_unique
      _ _ hActualRe hzr (hActualSq.trans ht)

  have hRoot :
      curvedRoot a b χ w = c18T b z := by
    calc
      _ = c18T b (c18ActualLift a b χ w) :=
        hActualT.symm
      _ = _ := by rw [hLift]

  have hmove : ‖w-cartPoint a b‖ < r^2 := by

    rw [show w-cartPoint a b=I*z^2 by
      dsimp [w,c18W]; ring]

    rw [norm_mul,Complex.norm_I,one_mul,
      Complex.norm_pow]

    exact (sq_lt_sq₀ (norm_nonneg z) hr.le).mpr
      ((hnorm z hz).trans_lt hsr)

  have hwform :
      w = (a:ℂ)+(b:ℂ)*I+I*z^2 := by
    dsimp [w,c18W,cartPoint]
    ring

  have hLiteralStation :
      curvedRoot a b χ w*phaseM u h R e w =
        ((B*e:ℝ):ℂ) := by

    rw [hRoot,hwform,← hstat]
    dsimp [c18T,c18Factor,H,tempoSaddleH]
    ring

  refine ⟨z,⟨hz,hstat,hsize,hright,htop,
    hmove,hLift,hRoot,hLiteralStation⟩,?_⟩

  intro y hy
  exact huniq y ⟨hy.1,hy.2.1,hy.2.2.1⟩

end
end Nuttall.DeficitII
