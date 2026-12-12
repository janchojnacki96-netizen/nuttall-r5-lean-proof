import Nuttall.DeficitIPhysicalUpperVerticalGaugePhase
import Nuttall.DeficitIPhysicalUpperVerticalPhaseTrace
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Nuttall.DeficitISzegoPhysicalTube

/-! The selected physical G, not merely the difference of its two
sheets, has one finite common value at a regular upper vertical point. -/
namespace Nuttall.DeficitI

open Complex Filter Set
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.LowerEndpointGraph
open Nuttall.DeficitI.PhysicalPhaseAdapter
open Nuttall.DeficitI.LocalGDerivative
open scoped Topology
noncomputable section

theorem physical_upper_regular_G_branches_analytic
    {a b u h R lam eps t : ℝ} {χ : ℝ → ℝ}
    (hb : 0 < b) (hu : 0 < u) (ht : 0 < t)
    (ha : a = u-h) (hb₂ : b^2 = 4*u*h)
    (hχ : ContinuousOn χ (Icc (-b) b)) (hendL : χ (-b) = a) (hendR : χ b = a)
    (hRight : ∀ y ∈ Ioo (-b) b, a < χ y) :
    AnalyticAt ℂ (fun w => localG u h R lam eps w
      (rootSheet a u w (curvedRoot a b χ w))) (cartPoint a (b+t)) ∧
    AnalyticAt ℂ (fun w => localG u h R lam eps w
      (rootSheet a u w (-curvedRoot a b χ w))) (cartPoint a (b+t)) := by
  let w₀ := cartPoint a (b+t)
  let T := curvedRoot a b χ
  let p : ℂ → ℂ := fun w => rootSheet a u w (T w)
  let m : ℂ → ℂ := fun w => rootSheet a u w (-T w)
  have hPoint : exteriorPhaseRayPoint a b 1 t = w₀ := by
    apply Complex.ext <;> simp [exteriorPhaseRayPoint,w₀,Complex.mul_im,Complex.mul_re]
  have hSame : T w₀ = exteriorPhaseRoot a b 1 w₀ := by
    have hEv := (physical_upper_vertical_phase_common_nhds (a:=a) (b:=b) (u:=u)
      (h:=h) (R:=R) (lam:=lam) (ε:=eps) (t:=t) hb hu ht hχ hendL hendR hRight).1
    have hm : w₀ ∈ {z : ℂ | curvedRoot a b χ z = exteriorPhaseRoot a b 1 z} :=
      mem_of_mem_nhds (s := {z : ℂ | curvedRoot a b χ z = exteriorPhaseRoot a b 1 z}) hEv
    exact hm
  obtain ⟨r,s,hr,hs,hprod,hp,hsheet,hP,hSum,hW⟩ :=
    upperVertical_actual_root_radii (a:=a) (b:=b) hu hb ht.le ha hb₂
  have hp₀ : p w₀ = (r:ℂ)*(-I) := by
    change rootSheet a u w₀ (T w₀) = _
    rw [hSame]
    simpa only [hPoint] using hp
  have hm₀ : m w₀ = (s:ℂ)*(-I) := by
    change rootSheet a u w₀ (-T w₀) = _
    rw [hSame]
    simpa only [hPoint] using hsheet
  have hoff : w₀ ∉ curvedCut b χ := by
    intro H
    have H' := H.1.2
    change (cartPoint a (b+t)).im ≤ b at H'
    rw [cartPoint_im] at H'
    linarith
  have hOpen : IsOpen (curvedCut b χ)ᶜ := (curvedCut_closed hχ).isOpen_compl
  have hT : AnalyticAt ℂ T w₀ := by
    have hDiff : DifferentiableOn ℂ T (curvedCut b χ)ᶜ := fun w hw =>
      ((curvedRoot_holomorphic hb hχ hendL hendR hRight) w hw).differentiableWithinAt
    exact hDiff.analyticOnNhd hOpen w₀ hoff
  have hpc : AnalyticAt ℂ p w₀ := by
    unfold p rootSheet
    fun_prop
  have hmc : AnalyticAt ℂ m w₀ := by
    unfold m rootSheet
    fun_prop
  have hCompose {p₁ : ℂ → ℂ} {x : ℝ} (hp₁ : AnalyticAt ℂ p₁ w₀)
      (hx : 0 < x) (hval : p₁ w₀ = (x:ℂ)*(-I)) :
      AnalyticAt ℂ (fun w => localG u h R lam eps w (p₁ w)) w₀ := by
    have hpSlit : p₁ w₀ ∈ slitPlane := by
      apply Complex.mem_slitPlane_iff.mpr
      right
      rw [hval]
      simpa [Complex.mul_im] using neg_ne_zero.mpr hx.ne'
    have hpOne : 1-p₁ w₀ ∈ slitPlane := by
      apply Complex.mem_slitPlane_iff.mpr
      left
      rw [hval]
      simp [Complex.mul_re,Complex.sub_re]
    have hlogP : AnalyticAt ℂ (fun z => Complex.log (p₁ z)) w₀ := hp₁.clog hpSlit
    have hlogOne : AnalyticAt ℂ (fun z => Complex.log (1-p₁ z)) w₀ :=
      (analyticAt_const.sub hp₁).clog hpOne
    unfold localG
    fun_prop
  exact ⟨hCompose hpc hr hp₀,hCompose hmc hs hm₀⟩

theorem physical_upper_regular_G_analytic
    {a b u h R lam eps t : ℝ} {χ : ℝ → ℝ}
    (hb : 0 < b) (hu : 0 < u) (ht : 0 < t)
    (ha : a = u-h) (hb₂ : b^2 = 4*u*h)
    (hχ : ContinuousOn χ (Icc (-b) b)) (hendL : χ (-b) = a) (hendR : χ b = a)
    (hRight : ∀ y ∈ Ioo (-b) b, a < χ y) :
    AnalyticAt ℂ (fun w => localG u h R lam eps w
      (rootSheet a u w (curvedRoot a b χ w))) (cartPoint a (b+t)) := by
  exact (physical_upper_regular_G_branches_analytic hb hu ht ha hb₂ hχ hendL hendR hRight).1

theorem physical_upper_regular_phase_analytic
    {a b u h R lam eps t : ℝ} {χ : ℝ → ℝ}
    (hb : 0 < b) (hu : 0 < u) (ht : 0 < t)
    (ha : a = u-h) (hb₂ : b^2 = 4*u*h)
    (hχ : ContinuousOn χ (Icc (-b) b)) (hendL : χ (-b) = a) (hendR : χ b = a)
    (hRight : ∀ y ∈ Ioo (-b) b, a < χ y) :
    AnalyticAt ℂ (fun w => phaseWithRoot a u h R lam eps w (curvedRoot a b χ w))
      (cartPoint a (b+t)) := by
  obtain ⟨hp,hm⟩ := physical_upper_regular_G_branches_analytic (R:=R) (lam:=lam) (eps:=eps)
    hb hu ht ha hb₂ hχ hendL hendR hRight
  exact hp.sub hm

theorem physical_upper_regular_exit_coefficient_analytic
    {a b u h R lam eps t : ℝ} {χ : ℝ → ℝ}
    (hb : 0 < b) (hu : 0 < u) (ht : 0 < t)
    (ha : a = u-h) (hb₂ : b^2 = 4*u*h)
    (hχ : ContinuousOn χ (Icc (-b) b)) (hendL : χ (-b) = a) (hendR : χ b = a)
    (hRight : ∀ y ∈ Ioo (-b) b, a < χ y)
    {d q : ℝ} (hd : 0 < d) (hClear : 128 < d*a) :
    AnalyticAt ℂ (fun w => Complex.exp (OuterLog.weightLog d w)*
      Complex.exp ((q:ℂ)*phaseWithRoot a u h R lam eps w (curvedRoot a b χ w)))
      (cartPoint a (b+t)) := by
  have hLog : AnalyticAt ℂ (OuterLog.weightLog d) (cartPoint a (b+t)) := by
    apply SzegoPhysicalTube.weightLog_analyticOnNhd_physical_domain hd
    change 128 < d*(cartPoint a (b+t)).re
    rw [cartPoint_re]
    exact hClear
  have hPhi := physical_upper_regular_phase_analytic (R:=R) (lam:=lam) (eps:=eps)
    hb hu ht ha hb₂ hχ hendL hendR hRight
  exact hLog.cexp.mul (analyticAt_const.mul hPhi).cexp

theorem physical_upper_regular_G_continuous
    {a b u h R lam eps t : ℝ} {χ : ℝ → ℝ}
    (hb : 0 < b) (hu : 0 < u) (ht : 0 < t)
    (ha : a = u-h) (hb₂ : b^2 = 4*u*h)
    (hχ : ContinuousOn χ (Icc (-b) b)) (hendL : χ (-b) = a) (hendR : χ b = a)
    (hRight : ∀ y ∈ Ioo (-b) b, a < χ y) :
    ContinuousAt (fun w => localG u h R lam eps w
      (rootSheet a u w (curvedRoot a b χ w))) (cartPoint a (b+t)) := by
  exact (physical_upper_regular_G_analytic hb hu ht ha hb₂ hχ hendL hendR hRight).continuousAt

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.physical_upper_regular_G_continuous
#print axioms Nuttall.DeficitI.physical_upper_regular_G_analytic
#print axioms Nuttall.DeficitI.physical_upper_regular_G_branches_analytic
#print axioms Nuttall.DeficitI.physical_upper_regular_phase_analytic
#print axioms Nuttall.DeficitI.physical_upper_regular_exit_coefficient_analytic
