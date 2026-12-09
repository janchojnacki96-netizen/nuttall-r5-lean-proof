import Nuttall.LimitTwoGammaTrapezoid
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Stirling

/-! Logarithmic trapezoid errors for the Gauss product on a fixed
complex sector separated from the negative real axis. -/
namespace Nuttall.LimitTwo

open Complex Set MeasureTheory Filter
open scoped Topology Interval

private theorem translated_slit_of_sector {w : ℂ} {η u : ℝ}
    (hη : 0<η) (hη₁ : η≤1) (hw : (2*η-1)*‖w‖ ≤ w.re)
    (hW : w≠0) (hu : 0≤u) : w+(u:ℂ) ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  by_cases hi : w.im=0
  · left
    rw [Complex.add_re,Complex.ofReal_re]
    have hn : ‖w‖=|w.re| := by
      have E : w=(w.re:ℂ) := Complex.ext rfl (by simpa using hi)
      calc
        ‖w‖ = ‖(w.re:ℂ)‖ := congrArg norm E
        _ = |w.re| := by rw [Complex.norm_real,Real.norm_eq_abs]
    have hPos : 0<‖w‖ := norm_pos_iff.mpr hW
    by_contra! h
    have hre : w.re≤0 := by linarith only [h,hu]
    rw [abs_of_nonpos hre] at hn
    have H : 0 < (2*η)*‖w‖ := by positivity
    linarith only [hw,hn,H]
  · right
    simpa only [Complex.add_im,Complex.ofReal_im,add_zero] using hi

noncomputable def gammaLogSectorLocalError (w : ℂ) (k : ℕ) : ℂ :=
  ∫ u : ℝ in 0..1, (u:ℂ)*(1-(u:ℂ))*(-(w+Complex.ofReal ((k:ℝ)+u))⁻¹^2)

private theorem complex_log_shifted_first {w : ℂ} {k u : ℝ}
    (H : w+Complex.ofReal (k+u) ∈ slitPlane) :
    HasDerivAt (fun v : ℝ => Complex.log (w+Complex.ofReal (k+v))) (w+Complex.ofReal (k+u))⁻¹ u := by
  have J := ((hasDerivAt_id (u:ℂ)).const_add (k:ℂ)).const_add w
  have D := (Complex.hasDerivAt_log (by simpa [Complex.ofReal_add, add_assoc] using H)).comp (u:ℂ) J
  convert D.comp_ofReal using 1 <;> simp [Complex.ofReal_add,Function.comp_def,add_assoc]

private theorem complex_log_shifted_second {w : ℂ} {k u : ℝ}
    (H : w+Complex.ofReal (k+u) ∈ slitPlane) :
    HasDerivAt (fun v : ℝ => (w+Complex.ofReal (k+v))⁻¹) (-(w+Complex.ofReal (k+u))⁻¹^2) u := by
  have J := ((hasDerivAt_id (u:ℂ)).const_add (k:ℂ)).const_add w
  have H' : w+((k:ℂ)+(u:ℂ)) ≠ 0 := by
    simpa [Complex.ofReal_add] using slitPlane_ne_zero H
  convert (J.inv H').comp_ofReal using 1 <;>
    simp [Complex.ofReal_add,add_assoc,div_eq_mul_inv,inv_pow]

/-- Each Gauss-product cell carries an exact signed trapezoid error. -/
theorem gammaLogSectorLocalError_identity {w : ℂ} {η : ℝ}
    (hη : 0<η) (hη₁ : η≤1) (hw : (2*η-1)*‖w‖ ≤ w.re)
    (hW : w≠0) (k : ℕ) :
    (Complex.log (w+(k:ℂ))+Complex.log (w+((k+1:ℕ):ℂ)))/2-
      (∫ u : ℝ in 0..1, Complex.log (w+Complex.ofReal ((k:ℝ)+u))) =
        (2:ℂ)⁻¹*gammaLogSectorLocalError w k := by
  let f (u : ℝ) := Complex.log (w+Complex.ofReal ((k:ℝ)+u))
  let df (u : ℝ) := (w+Complex.ofReal ((k:ℝ)+u))⁻¹
  let ddf (u : ℝ) := -(w+Complex.ofReal ((k:ℝ)+u))⁻¹^2
  have HS (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) : w+Complex.ofReal ((k:ℝ)+u) ∈ slitPlane :=
    translated_slit_of_sector (u:=(k:ℝ)+u) hη hη₁ hw hW (add_nonneg (by positivity) hu.1)
  have H₁ (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) : HasDerivAt f (df u) u :=
    complex_log_shifted_first (w:=w) (k:=(k:ℝ)) (u:=u) (HS u hu)
  have H₂ (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) : HasDerivAt df (ddf u) u :=
    complex_log_shifted_second (w:=w) (k:=(k:ℝ)) (u:=u) (HS u hu)
  have HC : ContinuousOn ddf (Icc (0:ℝ) 1) := by
    unfold ddf
    apply ContinuousOn.neg
    apply ContinuousOn.pow
    apply ContinuousOn.inv₀ (by fun_prop)
    intro u hu
    exact slitPlane_ne_zero (HS u hu)
  simpa [f,ddf,gammaLogSectorLocalError,Complex.ofReal_add,Nat.cast_succ] using
    complex_trapezoid_exact H₁ H₂ HC


/-- Summable bound on the actual shifted-log trapezoid errors.
The bound telescopes when summed over consecutive cells. -/
theorem gammaLogSectorLocalError_norm_le {w : ℂ} {η : ℝ}
    (hη : 0<η) (hη₁ : η≤1) (hw : (2*η-1)*‖w‖ ≤ w.re)
    (hW : w≠0) (k : ℕ) :
    ‖gammaLogSectorLocalError w k‖ ≤
      (1/(4*η))*((‖w‖+(k:ℝ))⁻¹-(‖w‖+(k:ℝ)+1)⁻¹) := by
  let c := ‖w‖+(k:ℝ)
  let G (u : ℝ) : ℂ := (u:ℂ)*(1-(u:ℂ))*(-(w+Complex.ofReal ((k:ℝ)+u))⁻¹^2)
  let H (u : ℝ) : ℝ := (1/(4*η))*(c+u)⁻¹^2
  have hc : 0<c := add_pos_of_pos_of_nonneg (norm_pos_iff.mpr hW) (by positivity)
  have hG : ContinuousOn G (uIcc (0:ℝ) 1) := by
    have HQ : ContinuousOn (fun u : ℝ => w+Complex.ofReal ((k:ℝ)+u)) (uIcc (0:ℝ) 1) := by fun_prop
    have HN (u : ℝ) (hu : u∈uIcc (0:ℝ) 1) : w+Complex.ofReal ((k:ℝ)+u) ≠ 0 := by
      rw [uIcc_of_le zero_le_one] at hu
      exact slitPlane_ne_zero (translated_slit_of_sector hη hη₁ hw hW (add_nonneg (by positivity) hu.1))
    have HP : ContinuousOn (fun u : ℝ => (u:ℂ)*(1-(u:ℂ))) (uIcc 0 1) := by fun_prop
    exact HP.mul (((HQ.inv₀ HN).pow 2).neg)
  have hH₁ : ContinuousOn (fun u : ℝ => c+u) (uIcc (0:ℝ) 1) := by fun_prop
  have hH₂ (u : ℝ) (hu : u∈uIcc (0:ℝ) 1) : c+u ≠ 0 := by
    rw [uIcc_of_le zero_le_one] at hu
    exact (add_pos_of_pos_of_nonneg hc hu.1).ne'
  have hH : ContinuousOn H (uIcc (0:ℝ) 1) :=
    ((hH₁.inv₀ hH₂).pow 2).const_mul _
  have hMajor (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) : ‖G u‖ ≤ H u := by
    let z := w+Complex.ofReal ((k:ℝ)+u)
    have hu' : 0 ≤ (k:ℝ)+u := add_nonneg (by positivity) hu.1
    have hZ : Real.sqrt η*(c+u) ≤ ‖z‖ := by
      simpa [z,c,add_assoc] using gamma_sector_translate_norm_lower hu' hη.le hη₁ hw
    have hcu : 0<c+u := add_pos_of_pos_of_nonneg hc hu.1
    have hB : 0 < Real.sqrt η*(c+u) := mul_pos (Real.sqrt_pos.mpr hη) hcu
    have hZ₀ : 0 < ‖z‖ := hB.trans_le hZ
    have Hquad : u*(1-u) ≤ 1/4 := by nlinarith only [sq_nonneg (u-1/2)]
    have hNorm : ‖G u‖ = (u*(1-u))*(‖z‖⁻¹)^2 := by
      unfold G
      rw [show (1:ℂ)-(u:ℂ)=((1-u:ℝ):ℂ) by push_cast; ring]
      rw [norm_mul,norm_mul,norm_neg,norm_pow,norm_inv,Complex.norm_real,Complex.norm_real,
        Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hu.1,abs_of_nonneg (sub_nonneg.mpr hu.2)]
    have hI : ‖z‖⁻¹ ≤ (Real.sqrt η*(c+u))⁻¹ :=
      inv_le_inv₀ hZ₀ hB |>.mpr hZ
    calc
      _ = _ := hNorm
      _ ≤ (1/4)*((Real.sqrt η*(c+u))⁻¹)^2 := by
        apply mul_le_mul Hquad (pow_le_pow_left₀ (by positivity) hI 2) (by positivity) (by norm_num)
      _ = H u := by
        unfold H
        simp only [mul_inv_rev,mul_pow,inv_pow,Real.sq_sqrt hη.le]
        ring
  have hI : (∫ u : ℝ in 0..1, (c+u)⁻¹^2) = c⁻¹-(c+1)⁻¹ := by
    have HH (u : ℝ) (hu : u∈uIcc (0:ℝ) 1) :
        HasDerivAt (fun u : ℝ => -(c+u)⁻¹) ((c+u)⁻¹^2) u := by
      convert (((hasDerivAt_id u).const_add c).inv (hH₂ u hu)).neg using 1 <;>
        simp [div_eq_mul_inv,inv_pow]
      funext v
      rfl
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt HH ((hH₁.inv₀ hH₂).pow 2).intervalIntegrable]
    ring_nf
  change ‖∫ u : ℝ in 0..1, G u‖ ≤ _
  apply (intervalIntegral.norm_integral_le_integral_norm (by norm_num)).trans
  apply (intervalIntegral.integral_mono_on (by norm_num) (hG.norm.intervalIntegrable)
    hH.intervalIntegrable hMajor).trans_eq
  unfold H
  rw [intervalIntegral.integral_const_mul,hI]


noncomputable def gammaLogSectorPrimitive (w : ℂ) : ℂ :=
  w*Complex.log w-w

private theorem gammaLogSectorPrimitive_hasDerivAt {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt gammaLogSectorPrimitive (Complex.log z) z := by
  have H := ((hasDerivAt_id z).mul (Complex.hasDerivAt_log hz)).sub (hasDerivAt_id z)
  convert H using 1
  · rfl
  · simp [mul_inv_cancel₀ (slitPlane_ne_zero hz)]

private theorem gammaLogSectorCellIntegral {w : ℂ} {η : ℝ}
    (hη : 0<η) (hη₁ : η≤1) (hw : (2*η-1)*‖w‖ ≤ w.re)
    (hW : w≠0) (k : ℕ) :
    (∫ u : ℝ in 0..1, Complex.log (w+Complex.ofReal ((k:ℝ)+u))) =
      gammaLogSectorPrimitive (w+((k+1:ℕ):ℂ))-gammaLogSectorPrimitive (w+(k:ℂ)) := by
  have HS (u : ℝ) (hu : u∈uIcc (0:ℝ) 1) : w+Complex.ofReal ((k:ℝ)+u) ∈ slitPlane := by
    rw [uIcc_of_le zero_le_one] at hu
    exact translated_slit_of_sector hη hη₁ hw hW (add_nonneg (by positivity) hu.1)
  have HH (u : ℝ) (hu : u∈uIcc (0:ℝ) 1) :
      HasDerivAt (fun u : ℝ => gammaLogSectorPrimitive (w+Complex.ofReal ((k:ℝ)+u)))
        (Complex.log (w+Complex.ofReal ((k:ℝ)+u))) u := by
    have J := ((hasDerivAt_id (u:ℂ)).const_add (k:ℂ)).const_add w
    have H' := (gammaLogSectorPrimitive_hasDerivAt (by
      simpa [Complex.ofReal_add,add_assoc] using HS u hu)).comp (u:ℂ) J
    convert H'.comp_ofReal using 1 <;> simp [Complex.ofReal_add,Function.comp_def,add_assoc]
  have hCont : ContinuousOn (fun u : ℝ => Complex.log (w+Complex.ofReal ((k:ℝ)+u))) (uIcc (0:ℝ) 1) := by
    intro u hu
    exact (complex_log_shifted_first (w:=w) (k:=(k:ℝ)) (u:=u) (HS u hu)).continuousAt.continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt HH hCont.intervalIntegrable]
  simp [Complex.ofReal_add,Nat.cast_succ]

/-- Exact finite logarithmic Gauss-product sum, with both half-weight
endpoints and actual signed remainder. No asymptotic is assumed. -/
theorem gammaLogSectorSum_exact {w : ℂ} {η : ℝ}
    (hη : 0<η) (hη₁ : η≤1) (hw : (2*η-1)*‖w‖ ≤ w.re)
    (hW : w≠0) (n : ℕ) :
    (∑ k ∈ Finset.range (n+1), Complex.log (w+(k:ℂ))) =
      gammaLogSectorPrimitive (w+(n:ℂ))-gammaLogSectorPrimitive w+
      (Complex.log w+Complex.log (w+(n:ℂ)))/2+
      (2:ℂ)⁻¹*(∑ k ∈ Finset.range n, gammaLogSectorLocalError w k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ (n:=n+1),ih,Finset.sum_range_succ]
    have H := gammaLogSectorLocalError_identity hη hη₁ hw hW n
    rw [gammaLogSectorCellIntegral hη hη₁ hw hW n] at H
    linear_combination H


/-- Absolute summability of the true Gauss-sector error with its
uniform inverse-radius estimate. -/
theorem gammaLogSectorLocalError_summable {w : ℂ} {η : ℝ}
    (hη : 0<η) (hη₁ : η≤1) (hw : (2*η-1)*‖w‖ ≤ w.re) (hW : w≠0) :
    Summable (gammaLogSectorLocalError w) ∧
      ‖∑' k : ℕ, gammaLogSectorLocalError w k‖ ≤ (1/(4*η))*‖w‖⁻¹ := by
  let A := 1/(4*η)
  let r := ‖w‖
  have hA : 0 ≤ A := by unfold A; positivity
  have hr : 0 < r := norm_pos_iff.mpr hW
  have hTel (n : ℕ) :
      (∑ k ∈ Finset.range n, ((r+(k:ℝ))⁻¹-(r+(k:ℝ)+1)⁻¹)) =
        r⁻¹-(r+(n:ℝ))⁻¹ := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ,ih,Nat.cast_succ,← add_assoc]; ring
  have H (n : ℕ) :
      ∑ k ∈ Finset.range n, ‖gammaLogSectorLocalError w k‖ ≤ A*r⁻¹ := calc
    _ ≤ ∑ k ∈ Finset.range n, A*((r+(k:ℝ))⁻¹-(r+(k:ℝ)+1)⁻¹) :=
      Finset.sum_le_sum fun k _ => gammaLogSectorLocalError_norm_le hη hη₁ hw hW k
    _ = A*(r⁻¹-(r+(n:ℝ))⁻¹) := by rw [← Finset.mul_sum,hTel]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) hA
  have Hnorm := summable_of_sum_range_le (fun k => norm_nonneg (gammaLogSectorLocalError w k)) H
  exact ⟨Hnorm.of_norm, (norm_tsum_le_tsum_norm Hnorm).trans
     (Real.tsum_le_of_sum_range_le (fun k => norm_nonneg (gammaLogSectorLocalError w k)) H)⟩

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.gammaLogSectorLocalError_identity
#print axioms Nuttall.LimitTwo.gammaLogSectorLocalError_norm_le
#print axioms Nuttall.LimitTwo.gammaLogSectorSum_exact
#print axioms Nuttall.LimitTwo.gammaLogSectorLocalError_summable
