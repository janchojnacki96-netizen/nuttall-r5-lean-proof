import Nuttall.DeficitIActualRegularAuxiliaryAiryAxisPhysicalAdmission
import Nuttall.DeficitIActualInternalAiryInterfacesReflection
import Nuttall.DeficitILensEndpointActualExit

namespace Nuttall.DeficitI
open Complex Set Metric LensCommonCollar LensEndpointAngles
open scoped ComplexConjugate

/-- Canonical argument and slit-plane admission for a nonzero
model point of a selected artificial oblique. -/
theorem actual_auxiliary_oblique_model_argument
    (bank : Bool) {t : ℝ} (ht : 0<t) {l : ℂ}
    (h : l=actualInternalAiryDirection (actualAuxAiryDirection (some bank))*(t:ℂ)) :
    l∈Complex.slitPlane ∧ l.arg=(if bank then 2*Real.pi/3 else -(2*Real.pi/3)) := by
  have hE : l=cauchyAiryLensDirection bank*(t:ℂ) := h
  have ha : l.arg=(if bank then 2*Real.pi/3 else -(2*Real.pi/3)) := by
    have hRay : lensRay bank t=lensPoint t bank (Real.pi/3) := by
      simp [lensRay,lensRayDir,lensPoint,Complex.exp_ofReal_mul_I]
    rw [hE,LensEndpointActualExit.airyDirection_mul_eq_lensRay,hRay,
      lensPoint_arg t bank (Real.pi/3) ht (div_pos Real.pi_pos (by norm_num)) le_rfl,lensRay_angle]
  refine ⟨Complex.mem_slitPlane_iff_arg.mpr ⟨?_,?_⟩,ha⟩
  · rw [ha]
    have hp := Real.pi_pos
    cases bank <;> simp only [Bool.false_eq_true,if_false,if_true] <;> linarith
  · rw [hE]
    exact mul_ne_zero (norm_ne_zero_iff.mp (by rw [cauchyAiryLensDirection_unit]; norm_num))
      (Complex.ofReal_ne_zero.mpr ht.ne')

/-- At a lower admitted point the actual upper reflected forward
coordinate is on the common same-model ball. No fabricated second
chart or argument equality is used. -/
theorem actual_auxiliary_lower_reflected_model_admission
    {Q : Scales} {A B w : ℂ}
    {FU FU₁ FU₂ FL FL₁ FL₂ ZU ZU₁ ZL ZL₁ : ℂ→ℂ}
    (CU : Chart Q A FU FU₁ FU₂ ZU ZU₁ 1)
    (CL : Chart Q B FL FL₁ FL₂ ZL ZL₁ (-1))
    (hInv : ∀ l∈ball (0:ℂ) Q.S, ZL (conj l)=conj (ZU l))
    (hW : w∈closedBall B Q.R) (hL : FL w∈ball (0:ℂ) Q.S) :
    FU (conj w)=conj (FL w) ∧ FU (conj w)∈ball (0:ℂ) Q.S := by
  have hSwap : ∀ l∈ball (0:ℂ) Q.S, ZU (conj l)=conj (ZL l) := by
    intro l hl
    have hn : conj l∈ball (0:ℂ) Q.S := by
      simpa only [mem_ball,dist_zero_right,Complex.norm_conj] using hl
    have hb := congrArg conj (hInv (conj l) hn)
    simpa only [Complex.conj_conj] using hb.symm
  have hw : conj (conj w)∈closedBall B Q.R := by simpa only [Complex.conj_conj] using hW
  have hm : FL (conj (conj w))∈ball (0:ℂ) Q.S := by simpa only [Complex.conj_conj] using hL
  have he := actual_forward_chart_conj_of_common_model_inverse CL CU hSwap hw hm
  have hh : FU (conj w)=conj (FL w) := by
    simpa only [Complex.conj_conj] using he
  refine ⟨hh,?_⟩
  rw [hh]
  simpa only [mem_ball,dist_zero_right,Complex.norm_conj] using hL

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_auxiliary_oblique_model_argument
#print axioms Nuttall.DeficitI.actual_auxiliary_lower_reflected_model_admission
