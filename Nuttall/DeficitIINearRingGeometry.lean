import Nuttall.DeficitIISaddleTransitionMass
import Nuttall.DeficitIISaddlePhysicalPhaseReceipt
import Nuttall.DeficitIICentralPhaseDecay
import Nuttall.DeficitIILiteralMassBudget
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Metric
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.PhaseGraphSlope
open Nuttall.DeficitI.AnalyticEndpointChart

noncomputable section

/-- The actual complement of C19 inside
the upper transition region outside C12. -/
def c39UpperNearBand
    (q : ℕ)
    (e b V B r₀ ystar : ℝ) : Set ℝ :=
  (Ioc b (b+e^2*V) ∩
    {y : ℝ |
      |(y-b)/e^2-B^2| < r₀}) ∩
    (c14Window q ystar ∪
      c14Window q (-ystar))ᶜ

/-- Exact coverage, with no lost boundary. -/
theorem c39_upper_transition_partition
    (q : ℕ)
    (e b V B r₀ ystar : ℝ) :

    Ioc b (b+e^2*V) ∩
      (c14Window q ystar ∪
        c14Window q (-ystar))ᶜ =

      c19RemoteBand q e b V B r₀ ystar ∪
        c39UpperNearBand q e b V B r₀ ystar := by

  ext y

  by_cases H :
      r₀ ≤ |(y-b)/e^2-B^2|

  · simp [c19RemoteBand,c39UpperNearBand,
      H,not_lt_of_ge H]

  · simp [c19RemoteBand,c39UpperNearBand,
      H,lt_of_not_ge H]

/-- Outside the TRUE C12 window,
q times the squared distance to the
actual saddle is at least 1/s. -/
theorem c39_ring_gap_scale
    (q : ℕ)
    (e b V B r₀ ystar y : ℝ)
    (hq : 0 < q)
    (hy : y ∈
      c39UpperNearBand q e b V B r₀ ystar) :

    1/c13Scale (q:ℝ) ≤
      (q:ℝ)*(y-ystar)^2 := by

  have hNotBoth :
      y ∉ c14Window q ystar ∪
        c14Window q (-ystar) :=
    hy.2

  have hNot : y ∉ c14Window q ystar :=
    fun H => hNotBoth (Or.inl H)

  have hdist :
      c13Width (q:ℝ) < |y-ystar| := by

    by_contra! H

    apply hNot

    change
      ystar-c13Width (q:ℝ) ≤ y ∧
        y ≤ ystar+c13Width (q:ℝ)

    obtain ⟨H₁,H₂⟩ := abs_le.mp H

    exact ⟨by linarith only [H₁],
      by linarith only [H₂]⟩

  have hqR : 0 < (q:ℝ) := by
    exact_mod_cast hq

  have hω : 0 < c13Width (q:ℝ) :=
    c13_width_pos hqR

  calc
    _ = (q:ℝ)*(c13Scale (q:ℝ))^4 :=
      (c15_scale_four hq).symm

    _ = (q:ℝ)*(c13Width (q:ℝ))^2 := by
      unfold c13Width
      ring

    _ ≤ (q:ℝ)*|y-ystar|^2 :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀
          hω.le hdist.le 2)
        hqR.le

    _ = _ := by rw [sq_abs]

/-- Every segment joining a near-ring
point to the actual saddle stays in
the same physical transition strip. -/
theorem c39_ring_segment_in_strip
    (q : ℕ)
    (e b V B r₀ ystar y : ℝ)

    (hy : y ∈
      c39UpperNearBand q e b V B r₀ ystar)

    (hstar : ystar ∈ Ioc b (b+e^2*V)) :

    Icc (min y ystar) (max y ystar) ⊆
      Ioc b (b+e^2*V) := by

  have hyI : y ∈ Ioc b (b+e^2*V) :=
    hy.1.1

  intro v hv

  exact
    ⟨(lt_min hyI.1 hstar.1).trans_le hv.1,
      hv.2.trans (max_le hyI.2 hstar.2)⟩

/-- Actual C18 lift on the WHOLE physical
upper transition strip.

In particular, this produces the lift
needed along every C20 near-ring segment.
No hypothetical replacement curve. -/
theorem c39_upper_band_lift
    {e lam : ℝ}
    (S : TempoA16Saddle e lam)
    (χ : ℝ → ℝ)
    (xstar D V K r : ℝ)
    (α : ℂ)

    (he : 0 < e)
    (he1 : e ≤ 1)
    (hD : 0 ≤ D)
    (hV : 0 ≤ V)
    (hK : 0 < K)

    (hr : 0 < r)
    (hr1 : r ≤ 1)
    (hα : α^2 = I)

    (hcap : V+D ≤ K^2)
    (hsmall : K*e < r)

    (disk :
      C18Disk S.a S.b S.u S.h S.R
        lam e r α)

    (hgap : S.a+e^6 ≤ xstar)
    (hmove : xstar-S.a ≤ D*e^3)

    -- Only the actual endpoint values
    -- are needed to identify the contour.
    (hends :
      χ (-S.b) = S.a ∧ χ S.b = S.a) :

    ∀ y ∈ Ioc S.b (S.b+e^2*V),

      let w := correctionPoint S.b xstar e χ y

      let z := c18ActualLift S.a S.b χ w

      let H := tempoSaddleH
        S.a S.b S.u S.h S.R e

      w = cartPoint xstar y ∧

      z ∈ ball (0:ℂ) r ∧

      0 < z.re ∧ z.im < 0 ∧
      |z.im| ≤ z.re ∧

      ‖z‖ ≤ K*e ∧

      z^2 =
        ((y-S.b:ℝ):ℂ) -
          I*((xstar-S.a:ℝ):ℂ) ∧

      c18LiteralPhi
        S.a S.b S.u S.h S.R lam e χ w =
          I*z^3*radialJ H (z^2) +
            c18Period lam ∧

      curvedRoot S.a S.b χ w *
        phaseM S.u S.h S.R e w =
          z*H (z^2) := by

  intro y hy w z H

  have hu : 0 < S.u := by
    linarith only [S.u_lower]

  have hsolve :
      2/S.R =
        1+e*(Real.log S.u+1-
          (9/4-2*Real.log 2)) := by
    simpa only [tempoSaddleC] using S.solve

  have hlo : χ (-S.b)+e^6 ≤ xstar := by
    rwa [hends.1]

  have hhi : χ S.b+e^6 ≤ xstar := by
    rwa [hends.2]

  have hyPos : 0 < y :=
    S.b_pos.trans hy.1

  have hpt : w = cartPoint xstar y :=
    correctionPoint_eq_vertical_outside
      S.b_pos.le hlo hhi
      (by rw [abs_of_pos hyPos]; exact hy.1)

  have hright : S.a < xstar := by
    linarith only [hgap,pow_pos he 6]

  have he3 : e^3 ≤ e^2 := by
    calc
      _ = e^2*e := by ring
      _ ≤ e^2*1 :=
        mul_le_mul_of_nonneg_left
          he1 (sq_nonneg e)
      _ = _ := mul_one _

  have hmove2 :
      xstar-S.a ≤ D*e^2 :=
    hmove.trans
      (mul_le_mul_of_nonneg_left he3 hD)

  have hdist :
      ‖w-cartPoint S.a S.b‖ ≤
        (V+D)*e^2 := by

    rw [hpt]

    have E :=
      c23_cart_distance S.a xstar y S.b

    rw [abs_of_nonneg
      (sub_nonneg.mpr hright.le),
      abs_of_nonneg
        (sub_nonneg.mpr hy.1.le)] at E

    nlinarith only [E,hmove2,hy.2]

  have hdistK :
      ‖w-cartPoint S.a S.b‖ ≤ (K*e)^2 := by

    calc
      _ ≤ (V+D)*e^2 := hdist
      _ ≤ K^2*e^2 :=
        mul_le_mul_of_nonneg_right
          hcap (sq_nonneg e)
      _ = _ := by ring

  have hdistR :
      ‖w-cartPoint S.a S.b‖ < r^2 :=
    hdistK.trans_lt
      ((sq_lt_sq₀
        (mul_nonneg hK.le he.le)
        hr.le).mpr hsmall)

  have hwre : S.a < w.re := by
    rw [hpt,cartPoint_re]
    exact hright

  have hwim : S.b ≤ w.im := by
    rw [hpt,cartPoint_im]
    exact hy.1.le

  obtain ⟨hzball,hzr,hzi,hzs,
    hzsq,_,hRadial⟩ :=
    c18_literal_point
      S.a S.b S.u S.h S.R lam e r
      α χ w
      hr hr1 hα hu S.h_pos S.b_pos
      S.a_eq S.b_eq hsolve disk
      hwre hwim hdistR

  have hNorm :
      ‖z‖^2 = ‖w-cartPoint S.a S.b‖ := by

    rw [← norm_pow,hzsq]

    simp [c18LocalT,norm_mul]

  have hzCap : ‖z‖ ≤ K*e := by

    apply (sq_le_sq₀
      (norm_nonneg _)
      (mul_nonneg hK.le he.le)).mp

    rw [hNorm]

    exact hdistK

  have hLocal :
      c18LocalT S.a S.b w =
        ((y-S.b:ℝ):ℂ) -
          I*((xstar-S.a:ℝ):ℂ) := by

    rw [hpt]

    apply Complex.ext <;>
      simp [c18LocalT,cartPoint,
        Complex.mul_re,Complex.mul_im] <;> ring

  have hr2 : r^2 ≤ r := by
    nlinarith only [
      mul_nonneg hr.le
        (sub_nonneg.mpr hr1)]

  have htball :
      c18LocalT S.a S.b w ∈
        ball (0:ℂ) r := by

    rw [Metric.mem_ball,dist_zero_right]

    have E :
        ‖c18LocalT S.a S.b w‖ =
          ‖w-cartPoint S.a S.b‖ := by
      simp [c18LocalT,norm_mul]

    rw [E]

    exact hdistR.trans_le hr2

  have hsector :=
    disk.factor_sector _ htball

  obtain ⟨_,_,_,_,hWz,hT⟩ :=
    c18_actual_lift_receipt
      S.a S.b χ w
      S.b_pos hwre hwim hsector

  -- Exact literal multiplier on the
  -- actual lift, not a phase approximation.
  have hJet :
      curvedRoot S.a S.b χ w *
        phaseM S.u S.h S.R e w =
          z*H (z^2) := by

    calc
      _ =
        c18T S.b z *
          phaseM S.u S.h S.R e
            (c18W S.a S.b z) := by
        rw [hT,hWz]

      _ = _ := by
        unfold H c18T c18Factor
          c18W tempoSaddleH cartPoint
        ring

  exact ⟨hpt,hzball,hzr,hzi,hzs,
    hzCap,hzsq.trans hLocal,
    hRadial,hJet⟩

end
end Nuttall.DeficitII
