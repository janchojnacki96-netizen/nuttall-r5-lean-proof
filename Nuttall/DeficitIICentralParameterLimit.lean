import Nuttall.DeficitIIFiveRankGeometry
import Nuttall.DeficitIPhysicalCutClearance
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Set Filter Metric
open Nuttall.DeficitI.RightStripBoundary
open scoped Topology

noncomputable section

set_option autoImplicit false

def a18P0 : PhaseParameterVector :=
  ![0,2,1,1,2,1,0]

def a18Parameters {e lam : ℝ}
    (S : TempoA16Saddle e lam) :
    PhaseParameterVector :=
  ![S.a,S.b,S.u,S.h,S.R,lam,e]

theorem a18_lambda_eq {e lam : ℝ}
    (S : TempoA16Saddle e lam)
    (he : 0 ≤ e) :
    lam = S.h*(2/S.R+e) := by
  have hR : 0 < S.R := by
    linarith [S.R_box.1]
  have hd : 0 < 2+e*S.R := by positivity
  have H := (eq_div_iff hd.ne').mp S.h_eq
  apply mul_right_cancel₀ hR.ne'
  calc
    lam*S.R = S.h*(2+e*S.R) := H.symm
    _ = _ := by
      field_simp [hR.ne'] <;> ring

theorem a18_b_le_R {e lam : ℝ}
    (S : TempoA16Saddle e lam) :
    S.b ≤ S.R := by
  have hR : 0 < S.R := by
    linarith [S.R_box.1]
  have H : S.R^2 = S.b^2+S.a^2 := by
    have hsum : S.R = S.u+S.h := by linarith only [S.u_eq]
    calc
      S.R^2 = (S.u+S.h)^2 := congrArg (fun x : ℝ => x^2) hsum
      _ = 4*S.u*S.h+(S.u-S.h)^2 := by ring
      _ = S.b^2+S.a^2 := by rw [← S.b_eq, ← S.a_eq]
  apply (sq_le_sq₀ S.b_pos.le hR.le).mp
  nlinarith only [H,sq_nonneg S.a]

/-- All seven literal physical parameters approach P0.
    No graph assumptions and no sign condition on a. -/
theorem a18_saddle_dist_le
    {e lam C : ℝ}
    (S : TempoA16Saddle e lam)
    (he : 0 ≤ e)
    (he1 : e ≤ 1)
    (hC : 0 ≤ C)
    (ha : |S.a| ≤ C*e^3) :
    dist (a18Parameters S) a18P0 ≤
      (3*tempoA16L+C+3)*e := by

  have hR : 0 < S.R := by
    linarith [S.R_box.1]

  have hu : 0 < S.u := by
    linarith [S.u_lower]

  have hu3 : S.u ≤ 3 := by
    linarith only [
      S.u_eq,S.h_pos,S.R_box.2]

  have hh3 : S.h ≤ 3 := by
    linarith only [
      S.u_eq,hu,S.R_box.2]

  have hL : 0 ≤ tempoA16L := by
    unfold tempoA16L
    positivity

  have hlog :
      |Real.log S.u+1-tempoSaddleC|
        ≤ tempoA16L := by

    have hl := Real.log_le_log
      (by norm_num : (0:ℝ)<1/2)
      S.u_lower

    have hh := Real.log_le_log hu hu3

    unfold tempoA16L
    apply abs_le.mpr
    constructor
    · linarith only [
        hl,neg_abs_le (Real.log (1/2)),
        neg_abs_le (1-tempoSaddleC),
        abs_nonneg (Real.log 3)]
    · linarith only [
        hh,le_abs_self (Real.log 3),
        le_abs_self (1-tempoSaddleC),
        abs_nonneg (Real.log (1/2))]

  have hRdiff :
      |S.R-2| ≤ 3*tempoA16L*e := by

    have H := (div_eq_iff hR.ne').mp S.solve

    have E :
        2-S.R =
          S.R*(e*(Real.log S.u+1-tempoSaddleC)) := by
      nlinarith only [H]

    rw [abs_sub_comm S.R 2,E,abs_mul,abs_mul,
      abs_of_pos hR,abs_of_nonneg he]

    calc
      _ ≤ 3*(e*tempoA16L) :=
        mul_le_mul S.R_box.2
          (mul_le_mul_of_nonneg_left hlog he)
          (by positivity) (by norm_num)
      _ = _ := by ring

  have he3 : e^3 ≤ e := by
    have H := (sq_le_sq₀ he
      (by norm_num : (0:ℝ) ≤ 1)).mpr he1
    have J := mul_le_mul_of_nonneg_right H he
    nlinarith only [J]

  have ha' : |S.a| ≤ C*e :=
    ha.trans (mul_le_mul_of_nonneg_left he3 hC)

  have hRabs := abs_le.mp hRdiff
  have haabs := abs_le.mp ha'

  have hudiff :
      |S.u-1| ≤ (3*tempoA16L+C)*e/2 := by
    apply abs_le.mpr
    constructor <;>
      linarith only [
        S.u_eq,S.a_eq,
        hRabs.1,hRabs.2,haabs.1,haabs.2]

  have hhdiff :
      |S.h-1| ≤ (3*tempoA16L+C)*e/2 := by
    apply abs_le.mpr
    constructor <;>
      linarith only [
        S.u_eq,S.a_eq,
        hRabs.1,hRabs.2,haabs.1,haabs.2]

  have hbR := a18_b_le_R S

  have hsq :
      S.R^2 = S.b^2+S.a^2 := by
    have hsum : S.R = S.u+S.h := by linarith only [S.u_eq]
    calc
      S.R^2 = (S.u+S.h)^2 := congrArg (fun x : ℝ => x^2) hsum
      _ = 4*S.u*S.h+(S.u-S.h)^2 := by ring
      _ = S.b^2+S.a^2 := by rw [← S.b_eq, ← S.a_eq]

  have hRb : S.R-S.b ≤ |S.a| := by
    apply (sq_le_sq₀
      (sub_nonneg.mpr hbR) (abs_nonneg _)).mp
    rw [sq_abs]
    nlinarith only [
      hsq,
      mul_nonneg S.b_pos.le
        (sub_nonneg.mpr hbR)]

  have hbdiff :
      |S.b-2| ≤ (3*tempoA16L+C)*e := by
    apply abs_le.mpr
    constructor <;>
      linarith only [
        hRabs.1,hRabs.2,hbR,hRb,ha']

  have hlam :
      lam-1 = -S.a/S.R+e*S.h := by
    calc
      lam-1 = S.h*(2/S.R+e)-1 :=
        congrArg (fun x : ℝ => x-1) (a18_lambda_eq S he)
      _ = _ := by
        field_simp [hR.ne'] <;> nlinarith only [S.u_eq,S.a_eq]

  have hlamdiff :
      |lam-1| ≤ (C+3)*e := by

    rw [hlam]

    calc
      _ ≤ |-S.a/S.R|+|e*S.h| :=
        abs_add_le _ _
      _ = |S.a|/S.R+e*S.h := by
        rw [abs_div,abs_neg,abs_of_pos hR,
          abs_mul,abs_of_nonneg he,
          abs_of_pos S.h_pos]
      _ ≤ |S.a|+e*3 :=
        add_le_add
          (div_le_self (abs_nonneg _)
            (by linarith [S.R_box.1]))
          (mul_le_mul_of_nonneg_left hh3 he)
      _ ≤ _ := by
        linarith only [ha']

  have hA := mul_nonneg hC he
  have hB := mul_nonneg hL he

  apply (dist_pi_le_iff
    (show 0 ≤ (3*tempoA16L+C+3)*e
      by positivity)).mpr

  intro i
  fin_cases i <;>
    simp [a18Parameters,a18P0,Real.dist_eq,
      abs_of_nonneg he] <;>
    linarith only [
      ha',hbdiff,hudiff,hhdiff,
      hRdiff,hlamdiff,hA,hB,he]

end
end Nuttall.DeficitII

#print axioms Nuttall.DeficitII.a18_lambda_eq
#print axioms Nuttall.DeficitII.a18_b_le_R
#print axioms Nuttall.DeficitII.a18_saddle_dist_le
