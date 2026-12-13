import Nuttall.DeficitIPhysicalChartQuantitativeInverse
import Nuttall.DeficitIEndpointChartUniformInput
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Metric
open Nuttall.DeficitI
open Nuttall.DeficitI.PhaseGraphSlope
open Nuttall.DeficitI.EndpointPositivity
open Nuttall.DeficitI.AnalyticEndpointChart

noncomputable section

set_option autoImplicit false

/-- One quantitative inverse radius for both actual
    signed endpoints and every admissible physical saddle.

    The multiplier inputs are exactly A19's receipts.
    No graph identification or positivity of a is used. -/
theorem a20_uniform_signed_endpoint_inverse :
    ∃ r > 0, ∃ s > 0,
    ∃ dlo > 0, ∃ dhi > 0, ∃ K > 0,
    ∀ {a b u h R e σ : ℝ},
      1 ≤ b → b ≤ 3 →
      1 ≤ R → e ≤ 1 →
      (σ = 1 ∨ σ = -1) →

      let A := endpointPoint a b σ
      let B₀ := endpointFactor b σ

      let m := fun z : ℂ =>
        phaseM u h R e (A+z)

      let H := endpointH
        (2*(A-(a:ℂ))) B₀ m

      let κ := (σ:ℂ)*(Real.pi:ℂ)*I
      let L := chartL H κ

      AnalyticOnNhd ℂ m (ball 0 (1/16)) →

      (∀ z ∈ ball (0:ℂ) (1/16),
        ‖m z‖ ≤ 8*(2/R+e)) →

      (2/27:ℝ) ≤ (H 0).re →

      (∀ z ∈ closedBall (0:ℂ) r,
        0 < (chartQ H z).re) ∧

      Nonempty
        (PhysicalEndpointInverseCertificate
          A L r s dlo dhi K) := by

  -- All constants are chosen before the physical saddle.

  let rH : ℝ := 1/16
  let KH : ℝ := 240
  let c₀ : ℝ := 1/27

  let rL := min (rH/2)
    (c₀/(2*(1+(3/2)*(KH/(rH/4)))))

  let B := rL * max 1 ((3/2)*KH)
  let K := 2*B/(rL/4)^2

  let dlo := c₀^2
  let dhi := B/(rL/4)

  let r := min (rL/2) (dlo/(9*K))
  let s := (7/8)*dlo*r/2

  have hrH : 0 < rH := by norm_num [rH]
  have hKH : 0 ≤ KH := by norm_num [KH]
  have hc₀ : 0 < c₀ := by norm_num [c₀]

  have hrL : 0 < rL :=
    lt_min (half_pos hrH)
      (div_pos hc₀ (by positivity))

  have hB : 0 < B := by
    unfold B
    exact mul_pos hrL
      (zero_lt_one.trans_le (le_max_left _ _))

  have hK : 0 < K := by
    unfold K
    positivity

  have hdlo : 0 < dlo := by
    unfold dlo
    positivity

  have hdhi : 0 < dhi := by
    unfold dhi
    positivity

  have hr : 0 < r :=
    lt_min (half_pos hrL)
      (div_pos hdlo (by positivity))

  have hs : 0 < s := by
    unfold s
    positivity

  refine ⟨r,hr,s,hs,dlo,hdlo,dhi,hdhi,K,hK,?_⟩

  intro a b u h R e σ hb hb₃ hR he hσ
    A B₀ m H κ L hm hmb hH₀

  have hb₀ : 0 < b :=
    zero_lt_one.trans_le hb

  -- Exact physical tip root: both signs.

  have hc :
      2*(A-(a:ℂ)) =
        ((2*σ*b:ℝ):ℂ)*I := by
    apply Complex.ext
    · simp [A,endpointPoint,Complex.mul_re]
    · simp [A,endpointPoint,Complex.mul_im]
      <;> ring

  have hcN :
      ‖2*(A-(a:ℂ))‖ = 2*b := by
    rw [hc,norm_mul,Complex.norm_I,
      mul_one,Complex.norm_real]
    rcases hσ with E | E <;>
      simp [E,abs_of_nonneg hb₀.le]

  have hBsq :
      B₀^2 = 2*(A-(a:ℂ)) := by
    rw [hc]
    rcases hσ with E | E <;>
      apply Complex.ext <;>
      simp [B₀,endpointFactor,E,pow_two,
        Complex.mul_re,Complex.mul_im] <;>
      nlinarith only [Real.sq_sqrt hb₀.le]

  obtain ⟨hRa,hRb⟩ :=
    endpointRoot_disk
      (r:=rH) (bmax:=3)
      hb₀ hb₃
      (by dsimp [rH]; linarith)
      hcN hBsq

  have hMcap : 8*(2/R+e) ≤ 24 := by
    have J : 2/R ≤ 2 :=
      (div_le_iff₀
        (zero_lt_one.trans_le hR)).2
        (by linarith)
    linarith only [J,he]

  have hHa :
      AnalyticOnNhd ℂ H (ball 0 rH) := by
    intro z hz
    exact (hRa z hz).mul (hm z hz)

  have hHb (z : ℂ)
      (hz : z ∈ ball (0:ℂ) rH) :
      ‖H z‖ ≤ KH := by
    change
      ‖rootFactor
        (2*(A-(a:ℂ))) B₀ z * m z‖ ≤ KH

    rw [norm_mul]

    calc
      _ ≤ (1+3*(3:ℝ))*24 :=
        mul_le_mul
          (hRb z hz)
          ((hmb z hz).trans hMcap)
          (norm_nonneg _) (by norm_num)
      _ = KH := by norm_num [KH]

  have hH₀' : 2*c₀ ≤ (H 0).re := by
    dsimp only [c₀]
    linarith only [hH₀]

  have hκ : Complex.exp (-κ) = -1 := by
    rcases hσ with E | E <;>
      simp [κ,E,Complex.exp_neg_pi_mul_I,
        Complex.exp_pi_mul_I]

  -- Existing Part I forward chart on the fixed disk.

  obtain ⟨_,hLa₀,hQa,hLb₀⟩ :=
    endpointChartL_disk
      hrH hKH hc₀ hHa hHb hH₀' hκ

  have hLa :
      AnalyticOnNhd ℂ L (ball 0 rL) :=
    hLa₀

  have hLb (z : ℂ)
      (hz : z ∈ ball (0:ℂ) rL) :
      ‖L z‖ ≤ B :=
    hLb₀ z hz

  have hHpos : 0 < (H 0).re :=
    (by norm_num : (0:ℝ) < 2/27).trans_le hH₀

  obtain ⟨_,hL0,hLd,_⟩ :=
    endpoint_chart_local κ
      (hHa 0 (mem_ball_self hrH)) hHpos

  -- Quantitative lower center derivative.

  have hQr : c₀ ≤ (chartQ H 0).re := by
    rw [chartQ_zero,
      show (2:ℂ) = ((2:ℝ):ℂ) by norm_num,
      Complex.div_ofReal_re]
    change (1/27 : ℝ) ≤ (H 0).re / 2
    linarith only [hH₀]

  have hQn : c₀ ≤ ‖chartQ H 0‖ :=
    hQr.trans (Complex.re_le_norm _)

  have hQne : chartQ H 0 ≠ 0 :=
    norm_pos_iff.mp (hc₀.trans_le hQn)

  have hcub :
      (chartScale H κ 0)^3 =
        -(chartQ H 0) := by
    unfold chartScale
    rw [← Complex.exp_nat_mul _ 3,
      show ((3:ℕ):ℂ) *
        ((Complex.log (chartQ H 0)-κ)/3) =
        Complex.log (chartQ H 0)+(-κ)
        by ring,
      Complex.exp_add,
      Complex.exp_log hQne,hκ]
    ring

  have hDcube :
      ‖deriv L 0‖^3 =
        ‖chartQ H 0‖^2 := by
    change
      ‖deriv (chartL H κ) 0‖^3 = _
    rw [hLd.deriv,← norm_pow,
      show ((chartScale H κ 0)^2)^3 =
        ((chartScale H κ 0)^3)^2 by ring,
      hcub,norm_pow,norm_neg]

  have hDlo : dlo ≤ ‖deriv L 0‖ := by
    by_contra! hfail

    have hn₁ : ‖deriv L 0‖ ≤ 1 :=
      hfail.le.trans (by norm_num [dlo,c₀])

    have hn₂ : ‖deriv L 0‖^2 ≤ 1 :=
      (pow_le_pow_left₀
        (norm_nonneg _) hn₁ 2).trans_eq
          (one_pow 2)

    have hn₃ :
        ‖deriv L 0‖^3 ≤ ‖deriv L 0‖ := by
      nlinarith only [
        mul_le_mul_of_nonneg_left
          hn₂ (norm_nonneg (deriv L 0))]

    have hC : dlo ≤ ‖deriv L 0‖^3 := by
      rw [hDcube]
      exact (sq_le_sq₀
        hc₀.le (norm_nonneg _)).mpr hQn

    exact
      (not_lt_of_ge (hC.trans hn₃)) hfail

  -- Cauchy estimates on the same forward chart.

  have hDhi : ‖deriv L 0‖ ≤ dhi := by
    have J :=
      endpointCauchyEstimate
        hrL hLa hLb 1
        (mem_closedBall_self (half_pos hrL).le)

    simpa [dhi,iteratedDeriv_one] using J

  have hL₂ (z : ℂ)
      (hz : z ∈ closedBall (0:ℂ) (rL/2)) :
      ‖deriv (deriv L) z‖ ≤ K := by
    simpa [K,iteratedDeriv_succ,
      iteratedDeriv_one] using
        endpointCauchyEstimate
          hrL hLa hLb 2 hz

  have hsub :
      closedBall (0:ℂ) r ⊆
        closedBall 0 (rL/2) :=
    closedBall_subset_closedBall
      (min_le_left _ _)

  have houter :
      closedBall (0:ℂ) (rL/2) ⊆
        ball 0 rL :=
    closedBall_subset_ball
      (by linarith only [hrL])

  -- Uniform 1/9 derivative variation,
  -- exactly the existing inverse constructor's input.

  have hF (z : ℂ)
      (hz : z ∈ closedBall (0:ℂ) r) :
      AnalyticAt ℂ L z ∧
      ‖deriv (deriv L) z‖ ≤ K ∧
      ‖deriv L z-deriv L 0‖ ≤
        (1/9)*‖deriv L 0‖ := by

    have hchange :=
      (convex_closedBall (0:ℂ) r).norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun w hw =>
            ((hLa.deriv w
              (houter (hsub hw))).differentiableAt.hasDerivAt).hasDerivWithinAt)
          (fun w hw => hL₂ w (hsub hw))
          (mem_closedBall_self hr.le) hz

    have hzN : ‖z‖ ≤ r := by
      simpa only [
        mem_closedBall,dist_zero_right] using hz

    have hstep : K*‖z‖ ≤ dlo/9 := by
      have J :=
        (le_div_iff₀
          (show 0 < 9*K by positivity)).mp
          (hzN.trans (min_le_right _ _))

      apply (le_div_iff₀
        (by norm_num : (0:ℝ) < 9)).2

      calc
        (K*‖z‖)*9 = ‖z‖*(9*K) := by ring
        _ ≤ dlo := J

    have hDstep :
        dlo/9 ≤ (1/9:ℝ)*‖deriv L 0‖ := by
      calc
        dlo/9 = (1/9:ℝ)*dlo := by ring
        _ ≤ _ :=
          mul_le_mul_of_nonneg_left
            hDlo (by norm_num)

    refine ⟨hLa z (houter (hsub hz)),
      hL₂ z (hsub hz),?_⟩

    exact
      (by simpa using hchange :
        ‖deriv L z-deriv L 0‖ ≤ K*‖z‖).trans
        (hstep.trans hDstep)

  -- Construct the actual physical inverse.
  -- No separately postulated inverse germ.

  exact ⟨
    fun z hz => hQa z (houter (hsub hz)),
    physicalEndpointInverse_of_forward
      (A:=A) hr hdlo hL0 hDlo hDhi hF⟩

end
end Nuttall.DeficitII

#print axioms Nuttall.DeficitII.a20_uniform_signed_endpoint_inverse
