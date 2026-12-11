import Nuttall.DeficitIPhysicalTipVerticalAnchor
import Nuttall.DeficitIPhysicalPhaseExteriorRay

/-! The chart's selected curved root and the published exterior ray
root agree on a genuine neighborhood of the regular upward vertical.
This gives the exact common physical phase trace from either side;
it is not a claim about S or the jump of the Cauchy row. -/
namespace Nuttall.DeficitI

open Complex Filter Metric Set
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.VerticalRoot
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.LowerEndpointGraph
open scoped Topology
noncomputable section

theorem physical_curvedRoot_square_radicand
    {a b : ℝ} {χ : ℝ → ℝ} {z : ℂ}
    (hP : z ≠ cartPoint a b) (hM : z ≠ cartPoint a (-b)) :
    curvedRoot a b χ z ^ 2 = radicand a b z := by
  rw [curvedRoot_square hP hM]
  have hI : (I*(b:ℂ))^2 = -(b:ℂ)^2 := by rw [mul_pow,Complex.I_sq] <;> ring
  calc
    _ = (z-(a:ℂ))^2-(I*(b:ℂ))^2 := by unfold cartPoint; push_cast; ring
    _ = _ := by rw [hI]; unfold radicand; ring

theorem physical_upper_vertical_phase_common_nhds
    {a b u h R lam ε t : ℝ} {χ : ℝ → ℝ}
    (hb : 0 < b) (hu : 0 < u) (ht : 0 < t)
    (hχ : ContinuousOn χ (Icc (-b) b)) (hendL : χ (-b) = a) (hendR : χ b = a)
    (hRight : ∀ y ∈ Ioo (-b) b, a < χ y) :
    let w := cartPoint a (b+t)
    (∀ᶠ z in 𝓝 w, curvedRoot a b χ z = exteriorPhaseRoot a b 1 z) ∧
    ContinuousAt (fun z => phaseWithRoot a u h R lam ε z (curvedRoot a b χ z)) w := by
  intro w
  let T := curvedRoot a b χ
  let B := exteriorPhaseRoot a b 1
  let E := fun z => -radicand a b z
  have hEx : exteriorPhaseRayPoint a b 1 t = w := by
    apply Complex.ext <;> simp [exteriorPhaseRayPoint,w,Complex.mul_im,Complex.mul_re]
  have hwIm : b < w.im := by simp [w,ht]
  have hwCut : w ∉ curvedCut b χ := fun hz => (not_lt_of_ge hwIm.le) hz.1.2
  have hP : w ≠ cartPoint a b := by
    intro he
    have he' := congrArg Complex.im he
    rw [cartPoint_im] at he'
    linarith
  have hM : w ≠ cartPoint a (-b) := by
    intro he
    have hEq := congrArg Complex.im he
    rw [cartPoint_im] at hEq
    linarith
  have hpT : 0 < (T w).im :=
    (physicalTip_curvedRoot_upper_vertical_anchor (χ := χ) hb ht).2
  have hBval : B w = I*(Real.sqrt (t*(2*b+t)):ℂ) := by
    change exteriorPhaseRoot a b 1 w = _
    rw [← hEx,exteriorPhaseRoot_ray (Or.inl rfl) hb ht.le] <;> simp
  have hpB : 0 < (B w).im := by
    rw [hBval]
    simpa [Complex.mul_im] using Real.sqrt_pos.2
      (mul_pos ht (by linarith : 0 < 2*b+t))
  have hAnchor : T w = B w := by
    have hTs : T w^2=radicand a b w := physical_curvedRoot_square_radicand hP hM
    have hBs : B w^2=radicand a b w := exteriorPhaseRoot_sq (Or.inl rfl) w
    have hz : (T w-B w)*(T w+B w)=0 := by linear_combination hTs - hBs
    rcases mul_eq_zero.mp hz with he | he
    · exact sub_eq_zero.mp he
    · have hh : T w = -B w := eq_neg_of_add_eq_zero_left he
      rw [hh,Complex.neg_im] at hpT
      linarith
  have hEc : ContinuousAt E w := by unfold E radicand; fun_prop
  have hE : E w = ((t*(2*b+t):ℝ):ℂ) := by
    apply Complex.ext <;>
      simp [E,radicand,w,cartPoint,pow_two,Complex.mul_re,Complex.mul_im] <;> ring
  have hER : 0 ≤ (E w).re := by
    rw [hE,Complex.ofReal_re]
    positivity
  have hBC : ContinuousAt B w := by
    have he := Complex.continuousAt_cpow_const_of_re_pos (w:=((1/2:ℝ):ℂ))
      (Or.inl hER) (by norm_num)
    exact continuousAt_const.mul (he.comp (f := E) hEc)
  have hTC : ContinuousAt T w :=
    ((curvedRoot_holomorphic hb hχ hendL hendR hRight) w hwCut).continuousAt
  have hSum₀ : T w+B w ≠ 0 := by
    intro he
    have h := congrArg Complex.im he
    rw [Complex.add_im,Complex.zero_im] at h
    linarith
  have hSum : ∀ᶠ z in 𝓝 w, T z+B z ≠ 0 :=
    (hTC.add hBC).eventually_ne hSum₀
  have hImLim : Tendsto Complex.im (𝓝 w) (𝓝 w.im) :=
    Complex.continuous_im.continuousAt
  have hy : ∀ᶠ z in 𝓝 w, b < z.im :=
    hImLim.eventually (Ioi_mem_nhds hwIm)
  have hEq : ∀ᶠ z in 𝓝 w, T z = B z := by
    filter_upwards [hSum,hy] with z hsum hIm
    have hzP : z ≠ cartPoint a b := by
      intro he
      rw [he,cartPoint_im] at hIm
      exact (lt_irrefl _ hIm)
    have hzM : z ≠ cartPoint a (-b) := by
      intro he
      rw [he,cartPoint_im] at hIm
      linarith
    have hTs : T z^2=radicand a b z := physical_curvedRoot_square_radicand hzP hzM
    have hBs : B z^2=radicand a b z := exteriorPhaseRoot_sq (Or.inl rfl) z
    have hx : (T z-B z)*(T z+B z)=0 := by linear_combination hTs - hBs
    exact sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_right hsum)
  refine ⟨hEq,?_⟩
  have hc : ContinuousAt (exteriorPhysicalPhase a b u h R lam ε 1) w := by
    rw [← hEx]
    exact exteriorPhysicalPhase_continuousAt_ray hu hb ht.le (Or.inl rfl)
  apply hc.congr_of_eventuallyEq
  exact hEq.mono fun z hz => by
    unfold exteriorPhysicalPhase
    change phaseWithRoot a u h R lam ε z (T z) = phaseWithRoot a u h R lam ε z (B z)
    rw [hz]

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.physical_curvedRoot_square_radicand
#print axioms Nuttall.DeficitI.physical_upper_vertical_phase_common_nhds
