import Nuttall.DeficitILensCommonCollar
import Nuttall.DeficitILensEndpointActualExit
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic

/-! At a regular physical circle point, the one actual inverse chart
already used for the lips supplies its branch clearance. No global
identification of a lens region or a jump of H is asserted. -/
namespace Nuttall.DeficitI

open Complex Set Metric Filter
open Nuttall.DeficitI.LensCommonCollar Nuttall.DeficitI.LensEndpointAngles
open Nuttall.DeficitI.LensEndpointActualExit
open scoped Topology

noncomputable section

set_option autoImplicit false

/-- Uniform local forward bound from the actual same-chart field.
The radius hypothesis at the single circle point is non-strict. -/
theorem LensCommonCollar.Chart.forward_norm_le_dist_tip
    {q : Scales} {A w : ℂ} {F F₁ F₂ Z Z₁ : ℂ→ℂ} {σ : ℝ}
    (C : Chart q A F F₁ F₂ Z Z₁ σ) (hw : w∈closedBall A q.R) :
    ‖F w‖≤q.U*‖w-A‖ := by
  have hR : 0≤q.R := ((mul_pos q.V_pos (q.t₀_pos.trans q.t₀_lt_t₁)).trans q.physical_clearance).le
  have hS : 0≤q.S := (q.t₀_pos.trans (q.t₀_lt_t₁.trans q.t₁_lt_S)).le
  have hF₀ := C.right 0 (mem_closedBall_self hS)
  rw [C.zero] at hF₀
  have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx => ((C.forward x hx).1).hasDerivWithinAt)
    (fun x hx => (C.forward x hx).2.1)
    (convex_closedBall A q.R) (mem_closedBall_self hR) hw
  simpa only [hF₀,sub_zero] using H

/-- A fixed positive chart radius admits a strict logarithmic
radius eventually; the earlier closed-circle point estimate does
not itself claim that its surrounding disk lies in the chart. -/
theorem eventually_log_radius_lt_chart_radius {R : ℝ} (hR : 0<R) :
    ∀ᶠ n : ℕ in atTop, 1/(Real.log (n:ℝ))^2<R := by
  let L := 1+R⁻¹
  obtain ⟨N,hN⟩ := exists_nat_gt (Real.exp L)
  refine eventually_atTop.2 ⟨N,?_⟩
  intro n hn
  have hnr : (N:ℝ)≤n := by exact_mod_cast hn
  have hnExp : Real.exp L<(n:ℝ) := hN.trans_le hnr
  have hlog := Real.log_lt_log (Real.exp_pos L) hnExp
  rw [Real.log_exp] at hlog
  have hInv : 0<R⁻¹ := inv_pos.mpr hR
  have h1 : 1<Real.log (n:ℝ) := by dsimp [L] at hlog; linarith only [hlog,hInv]
  have h0 : 0<Real.log (n:ℝ) := zero_lt_one.trans h1
  have hLi : R⁻¹<Real.log (n:ℝ) := by dsimp [L] at hlog; linarith only [hlog]
  have hRlog : 1<R*Real.log (n:ℝ) := by
    have H := mul_lt_mul_of_pos_left hLi hR
    rw [mul_inv_cancel₀ hR.ne'] at H
    exact H
  have hlogSq : Real.log (n:ℝ)<(Real.log (n:ℝ))^2 := by
    nlinarith only [mul_pos h0 (sub_pos.mpr h1)]
  apply (div_lt_iff₀ (sq_pos_of_pos h0)).2
  exact hRlog.trans (mul_lt_mul_of_pos_left hlogSq hR)

/-- The two vertices are the actual first exits on the same
inverse chart. Excluding these and the actual negative-axis cut
removes both lip thresholds and the principal-log cut, at
either physical tip. Nothing is assumed about a final global
piecewise sector label. -/
theorem actual_regular_circle_chart_guards
    {q : Scales} {A w : ℂ} {L F F₁ F₂ : ℂ→ℂ} {σ dlo dhi ρ : ℝ} {Cut : Set ℂ}
    (D : PhysicalEndpointInverseCertificate A L q.R q.S dlo dhi q.K)
    (C : Chart q A F F₁ F₂ D.Z D.Z₁ σ)
    (hU : q.U=(10/9:ℝ)*dhi) (hdhi : 0<dhi) (hC₁ : 2*dhi≤q.C₁)
    (hρ : 0<ρ) (hρR : ρ≤q.R) (hCutρ : q.C₁*ρ≤q.S)
    (hCircle : ‖w-A‖=ρ)
    (hAxis : ∀ t∈Icc 0 q.S, D.Z (-(t:ℂ))∈Cut) (hOffCut : w∉Cut)
    (rExit : Bool→ℝ)
    (hExit : ∀ j, rExit j∈Icc 0 (q.C₁*ρ) ∧ ‖D.Z (lensRay j (rExit j))-A‖=ρ)
    (hOffExit : ∀ j, w ≠ D.Z (lensRay j (rExit j))) :
    ‖F w‖<q.C₁*ρ ∧ F w∈Complex.slitPlane ∧
      (F w).arg≠2*Real.pi/3 ∧ (F w).arg≠ -(2*Real.pi/3) ∧
      ContinuousAt (fun z => (F z).arg) w := by
  have hW : w∈closedBall A q.R := by
    rw [mem_closedBall,dist_eq_norm,hCircle]
    exact hρR
  have hb := C.forward_norm_le_dist_tip hW
  rw [hCircle] at hb
  have hUC : q.U<q.C₁ := by rw [hU]; linarith only [hdhi,hC₁]
  have hRad : ‖F w‖<q.C₁*ρ := hb.trans_lt (mul_lt_mul_of_pos_right hUC hρ)
  have hModel : F w∈closedBall (0:ℂ) q.S := by
    rw [mem_closedBall,dist_zero_right]
    exact hRad.le.trans hCutρ
  have hInv : D.Z (F w)=w := C.left w hW hModel
  have hSlit : F w∈Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    by_contra! H
    let t := -(F w).re
    have ht₀ : 0≤t := neg_nonneg.mpr H.1
    have hT : F w= -(t:ℂ) := by
      apply Complex.ext
      · simp [t,Complex.neg_re]
      · simp [H.2]
    have ht : t∈Icc 0 q.S := by
      refine ⟨ht₀,?_⟩
      have h := hRad.le.trans hCutρ
      rwa [hT,norm_neg,Complex.norm_of_nonneg ht₀] at h
    exact hOffCut (by simpa only [←hT,hInv] using hAxis t ht)
  have hNo (j : Bool) :
      (F w).arg ≠ (if j then 2*Real.pi/3 else -(2*Real.pi/3)) := by
    intro H
    let r := ‖F w‖
    have hRay : lensRay j r=F w := by
      unfold lensRay lensRayDir r
      rw [lensRay_angle,←H]
      exact Complex.norm_mul_exp_arg_mul_I _
    obtain ⟨r₀,_,_,_,_,_,_,_,hUnique⟩ :=
      physical_lens_ray_first_exit D j hdhi hC₁ hρ hCutρ
    have hr := hUnique r ⟨norm_nonneg _,hRad.le.trans hCutρ⟩
      (by rw [hRay,hInv,hCircle])
    have hrExit := hUnique (rExit j)
      ⟨(hExit j).1.1,(hExit j).1.2.trans hCutρ⟩ (hExit j).2
    have hR : r=rExit j := hr.trans hrExit.symm
    exact hOffExit j (by rw [←hR,hRay,hInv])
  exact ⟨hRad,hSlit,by simpa using hNo true,by simpa using hNo false,
    (Complex.continuousAt_arg hSlit).comp (C.forward w hW).1.continuousAt⟩

end

#print axioms Nuttall.DeficitI.LensCommonCollar.Chart.forward_norm_le_dist_tip
#print axioms Nuttall.DeficitI.eventually_log_radius_lt_chart_radius
#print axioms Nuttall.DeficitI.actual_regular_circle_chart_guards

end Nuttall.DeficitI
