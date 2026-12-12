import Nuttall.DeficitITruncatedDeformation
import Nuttall.DeficitIHomogeneousRow

/-! D1 moments on the upward physical source: only spin the finite
middle segment from Re w = a to K. No individual ray moment is zero. -/
namespace Nuttall.DeficitI

open Set MeasureTheory Polynomial Complex
open Nuttall.DeficitI.TruncatedDeformation Nuttall.DeficitI.HomogeneousRow
open scoped Interval
noncomputable section

/-- One height variable for K and both upward tails. Endpoints carry zero mass. -/
def physicalMomentPoint (a b : ℝ) (χ : ℝ → ℝ) (y : ℝ) : ℂ :=
  if y ∈ Ioo (-b) b then cartPoint (χ y) y else cartPoint a y

def physicalMomentTangent (b : ℝ) (χ' : ℝ → ℝ) (y : ℝ) : ℂ :=
  if y ∈ Ioo (-b) b then (χ' y : ℂ)+I else I

/-- The unnormalized source in D7 uses volume and the actual contour tangent. -/
def physicalMomentDensity (a b : ℝ) (χ χ' : ℝ → ℝ) (P : Polynomial ℂ)
    (ω : ℂ → ℂ) (y : ℝ) : ℂ :=
  let w := physicalMomentPoint a b χ y
  physicalMomentTangent b χ' y * P.eval w * ω w

def normalizedStraightMoment (ω : ℂ → ℂ) (a : ℝ) (j : ℕ) : ℂ :=
  (1/(2*Real.pi) : ℝ) • ∫ y : ℝ, (cartPoint a y)^j * ω (cartPoint a y)

/-- The finite step is the same endpoint/FTC deformation, now without
the Cauchy denominator. It only needs interior derivative control. -/
theorem physicalMoment_middle_eq_vertical
    {a b : ℝ} {χ χ' : ℝ → ℝ} {F A : ℂ → ℂ} {U : Set ℂ}
    (hb : 0 ≤ b) (hχ : ContinuousOn χ (Icc (-b) b))
    (hends : χ (-b) = a ∧ χ b = a)
    (hd : ∀ y ∈ Ioo (-b) b, HasDerivAt χ (χ' y) y)
    (hU₁ : ∀ y ∈ Icc (-b) b, cartPoint (χ y) y ∈ U)
    (hU₂ : ∀ y ∈ Icc (-b) b, cartPoint a y ∈ U)
    (hA : ∀ z ∈ U, HasDerivAt A (F z) z)
    (hI₁ : IntervalIntegrable (fun y => F (cartPoint (χ y) y)*((χ' y:ℂ)+I)) volume (-b) b)
    (hI₂ : IntervalIntegrable (fun y => F (cartPoint a y)*I) volume (-b) b) :
    (∫ y in (-b)..b, F (cartPoint (χ y) y)*((χ' y:ℂ)+I)) =
      ∫ y in (-b)..b, F (cartPoint a y)*I := by
  have hle : -b ≤ b := by linarith
  have hAc : ContinuousOn A U :=
    fun z hz => (hA z hz).continuousAt.continuousWithinAt
  have hC₁ : ContinuousOn (fun y => cartPoint (χ y) y) (Icc (-b) b) := by
    unfold cartPoint
    exact (Complex.continuous_ofReal.comp_continuousOn hχ).add
      (continuousOn_const.mul Complex.continuous_ofReal.continuousOn)
  have hC₂ : Continuous (cartPoint a) := by
    unfold cartPoint
    fun_prop
  have H₁ := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f := A ∘ fun y => cartPoint (χ y) y) hle
    (hAc.comp hC₁ hU₁)
    (fun y hy => (hA _ (hU₁ y (Ioo_subset_Icc_self hy))).comp (h := fun t => cartPoint (χ t) t) y (graph_hasDerivAt (χ := χ) (hd y hy))) hI₁
  have H₂ := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle
    (hAc.comp hC₂.continuousOn hU₂)
    (fun y hy => (hA _ (hU₂ y (Ioo_subset_Icc_self hy))).comp y (vertical_hasDerivAt a y)) hI₂
  simp only [H₁,H₂,Function.comp_apply,hends.1,hends.2]

private theorem moment_piecewise_integrable_eq
    {a b : ℝ} {f g : ℝ → ℂ} (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b) (hg : Integrable g)
    (hEq : (∫ y in a..b, f y) = ∫ y in a..b, g y) :
    Integrable ((Ioo a b).piecewise f g) ∧
      (∫ y, (Ioo a b).piecewise f g y) = ∫ y, g y := by
  let s := Ioo a b
  have hfi : IntegrableOn f s :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab (by finiteness) (by finiteness)).mp hf
  have hgi : IntegrableOn g sᶜ := hg.integrableOn
  have he : (∫ y in s, f y) = ∫ y in s, g y := by
    simpa only [s, intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo] using hEq
  constructor
  · rw [← Set.indicator_add_compl_eq_piecewise]
    exact (hfi.integrable_indicator measurableSet_Ioo).add
      (hgi.integrable_indicator measurableSet_Ioo.compl)
  · rw [integral_piecewise measurableSet_Ioo hfi hgi,he,
      integral_add_compl measurableSet_Ioo hg]

/-- D1 straight-line moments are evaluated at c=d*a, so the undisplaced
tails and the central vertical piece have exactly the same x=a. -/
theorem physicalMoment_line_eq_finite_sum
    {a : ℝ} {p : ℕ} {ω : ℂ → ℂ} (c : Fin p → ℂ) (j : ℕ)
    (hMono : ∀ k : Fin p, Integrable (fun y : ℝ =>
      (cartPoint a y)^(j+k.val)*ω (cartPoint a y))) :
    let F (z : ℂ) := z^j*(kernelPolynomial c).eval z*ω z
    Integrable (fun y => F (cartPoint a y)*I) ∧
      (1/(2*Real.pi) : ℝ) • (∫ y, F (cartPoint a y)) =
        ∑ k : Fin p, c k*normalizedStraightMoment ω a (j+k.val) := by
  intro F
  let f (k : Fin p) (y : ℝ) :=
    c k*((cartPoint a y)^(j+k.val)*ω (cartPoint a y))
  have hfi (k : Fin p) : Integrable (f k) := (hMono k).const_mul (c k)
  have hEq (y : ℝ) : F (cartPoint a y) = ∑ k, f k y := by
    unfold F f
    rw [kernelPolynomial_eval, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    rw [pow_add]
    ring
  have hF : Integrable (fun y => F (cartPoint a y)) := by
    simp_rw [hEq]
    exact integrable_finsetSum _ (fun k _ => hfi k)
  constructor
  · exact hF.mul_const _
  · simp_rw [hEq]
    rw [integral_finsetSum _ (fun k _ => hfi k), Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro k _
    simp [f,normalizedStraightMoment,integral_const_mul,
      Algebra.smul_def,mul_left_comm]

/-- The D7 hMom input, on the actual finite graph and upward tails, is recovered
from the D1 kernel equations and the finite endpoint FTC. The remaining inputs
are analytic regularity/integrability for the actual weight, not extra
orthogonality assumptions. -/
theorem physicalMoment_hMom_of_D1
    {a b : ℝ} {p : ℕ} {χ χ' : ℝ → ℝ} {ω : ℂ → ℂ}
    (hb : 0 ≤ b) (hχ : ContinuousOn χ (Icc (-b) b))
    (hends : χ (-b) = a ∧ χ b = a)
    (hderiv : ∀ y ∈ Ioo (-b) b, HasDerivAt χ (χ' y) y)
    (c : Fin p → ℂ)
    (hKer : (Matrix.of fun i k : Fin p => normalizedStraightMoment ω a (i.val+k.val)).mulVec c = 0)
    (hReg : ∀ j < p,
      let F (z : ℂ) := z^j*(kernelPolynomial c).eval z*ω z
      (∀ k : Fin p, Integrable (fun y : ℝ =>
        (cartPoint a y)^(j+k.val)*ω (cartPoint a y))) ∧
      IntervalIntegrable (fun y => F (cartPoint (χ y) y)*((χ' y:ℂ)+I)) volume (-b) b ∧
      ∃ (U : Set ℂ) (A : ℂ → ℂ), (∀ y ∈ Icc (-b) b, cartPoint (χ y) y ∈ U) ∧
        (∀ y ∈ Icc (-b) b, cartPoint a y ∈ U) ∧
        ∀ z ∈ U, HasDerivAt A (F z) z) :
    ∀ j < p,
      let γ := physicalMomentPoint a b χ
      let g := physicalMomentDensity a b χ χ' (kernelPolynomial c) ω
      Integrable (fun y => (γ y)^j*g y) ∧ (∫ y, (γ y)^j*g y) = 0 := by
  intro j hj γ g
  let F (w : ℂ) := w^j*(kernelPolynomial c).eval w*ω w
  let f (y : ℝ) := F (cartPoint (χ y) y)*((χ' y:ℂ)+I)
  let v (y : ℝ) := F (cartPoint a y)*I
  obtain ⟨hmono,hFi,U,A,hU₁,hU₂,hA⟩ := hReg j hj
  obtain ⟨hvi,hVert⟩ := physicalMoment_line_eq_finite_sum c j hmono
  have hKernel : ∑ k : Fin p, c k*normalizedStraightMoment ω a (j+k.val) = 0 := by
    simpa [Matrix.mulVec_apply_eq_sum,mul_comm] using congrFun hKer (⟨j,hj⟩ : Fin p)
  rw [hKernel] at hVert
  have hscale : ((1/(2*Real.pi) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (div_ne_zero one_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero))
  have hv0 : (∫ y, v y) = 0 := by
    change (∫ y, F (cartPoint a y)*I) = 0
    rw [integral_mul_const]
    have hz : (∫ y, F (cartPoint a y)) = 0 := by
      rw [Algebra.smul_def] at hVert
      exact (mul_eq_zero.mp hVert).resolve_left hscale
    rw [hz,zero_mul]
  have hEq : (∫ y in (-b)..b, f y) = ∫ y in (-b)..b, v y :=
    physicalMoment_middle_eq_vertical hb hχ hends hderiv hU₁ hU₂ hA hFi hvi.intervalIntegrable
  have hv := moment_piecewise_integrable_eq (show -b ≤ b by linarith) hFi hvi hEq
  have he (y : ℝ) : (γ y)^j*g y = (Ioo (-b) b).piecewise f v y := by
    by_cases hy : y ∈ Ioo (-b) b <;>
      simp [γ,g,physicalMomentDensity,physicalMomentPoint,physicalMomentTangent,hy,
        Set.piecewise,f,v,F] <;> ring
  simp_rw [he]
  exact ⟨hv.1,hv.2.trans hv0⟩

end
end Nuttall.DeficitI
#print axioms Nuttall.DeficitI.physicalMoment_middle_eq_vertical
#print axioms Nuttall.DeficitI.physicalMoment_line_eq_finite_sum
#print axioms Nuttall.DeficitI.physicalMoment_hMom_of_D1
