import Nuttall.LimitTwoMellinTailLine
import Nuttall.LimitTwoActualIntegratedCorrection

/-! Exact (11.1) at one frozen evaluation point. The mode mask is
applied after all physical differentiations and tail integrations.
This module does not estimate the shifted contour or moving saddle. -/
namespace Nuttall.LimitTwo
open Complex MeasureTheory Filter Set Matrix
open scoped BigOperators

/-- The actual inverse-power symbol for a retained finite set of
indices. The full symbol is obtained for S=range(q+1). -/
noncomputable def frozenThetaInverseSymbol (S : Finset ℕ) (q : ℕ) (t : ℝ) (z : ℂ) : ℂ :=
  ∑ l ∈ S, (thetaDifferentialCoefficient q t l:ℂ)*(z⁻¹)^l

noncomputable def frozenThetaModeTerm (q a l n : ℕ) (t : ℝ) : ℝ :=
  if l ≤ a then thetaDifferentialCoefficient q t l * iteratedDeriv (a-l) (W5.phiSummand n) t
  else thetaIntegratedCoefficient q a t (l-a)*tailIterate (W5.phiSummand n) (l-a) t

private theorem integratedCoefficient_eq_differential_mul_sign {q a l : ℕ} (h : a ≤ l) (t : ℝ) :
    thetaIntegratedCoefficient q a t (l-a) = (-1:ℝ)^(l-a)*thetaDifferentialCoefficient q t l := by
  unfold thetaIntegratedCoefficient
  have E : a+(l-a)=l := by omega
  rw [pow_succ,pow_add,E]
  have H : ((-1:ℝ)^a)*((-1:ℝ)^a)=1 := by rw [← mul_pow]; simp
  calc
    _ = (((-1:ℝ)^a)*((-1:ℝ)^a))*((-1:ℝ)^(l-a)*thetaDifferentialCoefficient q t l) := by ring
    _ = _ := by rw [H,one_mul]

private theorem line_power_cancel_of_le (z : ℂ) (hz : z ≠ 0) {a l : ℕ} (h : l ≤ a) :
    z^a*(z⁻¹)^l = z^(a-l) := by
  have E : z^a=z^(a-l)*z^l := by rw [← pow_add,show a-l+l=a by omega]
  rw [E,mul_assoc,← mul_pow,mul_inv_cancel₀ hz,one_pow,mul_one]

private theorem line_power_cancel_of_ge (z : ℂ) (hz : z ≠ 0) {a l : ℕ} (h : a ≤ l) :
    z^a*(z⁻¹)^l = (z⁻¹)^(l-a) := by
  have E : (z⁻¹)^l=(z⁻¹)^a*(z⁻¹)^(l-a) := by rw [← pow_add,show a+(l-a)=l by omega]
  rw [E,← mul_assoc,← mul_pow,mul_inv_cancel₀ hz,one_pow,one_mul]

/-- The full frozen expression is the normalized symbol of the
same monic Wronskian operator as the critical family, not a newly
chosen polynomial. The Jacobi identification is separate. -/
theorem full_frozenThetaInverseSymbol_eq_criticalJet {q : ℕ} {t : ℝ}
    (hH : wronskian (psi (2*q)) q t ≠ 0) {z : ℂ} (hz : z ≠ 0) :
    z^q*frozenThetaInverseSymbol (Finset.range (q+1)) q t z =
      z^q-∑ i : Fin q,
        (((hankelJet q (psi (2*q)) t)⁻¹ *ᵥ hankelJetNext q (psi (2*q)) t) i:ℂ)*z^i.val := by
  let U := (hankelJet q (psi (2*q)) t)⁻¹ *ᵥ hankelJetNext q (psi (2*q)) t
  have E (j : Fin q) : (thetaDifferentialCoefficient q t (j.val+1):ℂ) = -(U j.rev:ℂ) := by
    have H := criticalSymbol_reversed_coefficient q t hH j
    change -(U j.rev) = _ at H
    unfold thetaDifferentialCoefficient
    rw [dite_eq_right (by omega),dite_eq_left (by have := j.isLt; omega),
      show (⟨j.val+1-1,by have := j.isLt; omega⟩ : Fin q)=j by apply Fin.ext; change j.val+1-1=j.val; omega,
      show j.val+1+1=j.val+2 by omega,pow_add]
    norm_num only [neg_one_sq,mul_one]
    rw [← H,Complex.ofReal_neg]
  unfold frozenThetaInverseSymbol
  rw [Finset.sum_range_succ',mul_add,thetaDifferentialCoefficient_zero]
  simp only [pow_zero,Complex.ofReal_one,mul_one]
  rw [sub_eq_add_neg,add_comm _ (z^q),Finset.mul_sum,← Fin.sum_univ_eq_sum_range,← Finset.sum_neg_distrib]
  congr 1
  conv_rhs => rw [← Equiv.sum_comp Fin.revPerm]
  apply Finset.sum_congr rfl
  intro i _
  change z^q*((thetaDifferentialCoefficient q t (i.val+1):ℂ)*(z⁻¹)^(i.val+1)) =
    -((U i.rev:ℂ)*z^i.rev.val)
  have h : i.val+1 ≤ q := i.isLt
  have hi : q-(i.val+1)=i.rev.val := by rw [Fin.val_rev]
  rw [E i]
  calc
    _ = -(U i.rev:ℂ)*(z^q*(z⁻¹)^(i.val+1)) := by ring
    _ = _ := by rw [line_power_cancel_of_le z hz h,hi,neg_mul]

private theorem lineTime_weight_integrable {σ : ℝ} {A : ℂ → ℂ}
    (hc : Continuous (fun y => A (mellinLinePoint σ y)))
    (hA : Complex.VerticalIntegrable A σ) (t : ℝ) :
    Integrable (fun y => A (mellinLinePoint σ y)*
      Complex.exp (mellinLinePoint σ y*(t:ℂ))) := by
  have hE : Continuous (fun y => Complex.exp (mellinLinePoint σ y*(t:ℂ))) :=
    ((continuous_mellinLinePoint σ).mul continuous_const).cexp
  refine (hA.norm.const_mul (Real.exp (σ*t))).mono' (hc.mul hE).aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  change ‖A (mellinLinePoint σ y)*Complex.exp (mellinLinePoint σ y*(t:ℂ))‖ ≤
    Real.exp (σ*t)*‖A (mellinLinePoint σ y)‖
  simp only [norm_mul,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero,mellinLinePoint_re]
  rw [mul_comm]

private noncomputable def frozenThetaModeFactorAtIndex (Z : ℝ) (q a l : ℕ) (t : ℝ) (z : ℂ) : ℂ :=
  if l ≤ a then (thetaDifferentialCoefficient q t l:ℂ)*(z^(a-l)*mellinModeFactor Z z)
  else (thetaIntegratedCoefficient q a t (l-a):ℂ)*mellinIntegratedModeFactor Z (l-a) z

private theorem frozenThetaModeFactorAtIndex_eq (Z : ℝ) (q a l : ℕ) (t : ℝ) {z : ℂ} (hz : z ≠ 0) :
    frozenThetaModeFactorAtIndex Z q a l t z =
      z^a*((thetaDifferentialCoefficient q t l:ℂ)*(z⁻¹)^l)*mellinModeFactor Z z := by
  by_cases h : l ≤ a
  · rw [frozenThetaModeFactorAtIndex,ite_eq_left h]
    have E := line_power_cancel_of_le z hz h
    rw [← E]
    ring
  · have H : a ≤ l := by omega
    rw [frozenThetaModeFactorAtIndex,ite_eq_right h,integratedCoefficient_eq_differential_mul_sign H t]
    unfold mellinIntegratedModeFactor
    have E : (-1:ℂ)^(l-a)*(-z⁻¹)^(l-a)=(z⁻¹)^(l-a) := by rw [← mul_pow,neg_one_mul,neg_neg]
    push_cast
    calc
      _ = (thetaDifferentialCoefficient q t l:ℂ)*(((-1:ℂ)^(l-a)*(-z⁻¹)^(l-a))*
          mellinModeFactor Z z) := by ring
      _ = _ := by rw [E,← line_power_cancel_of_ge z hz H]; ring

private theorem frozenThetaModeFactorAtIndex_inverse {σ : ℝ} (hσ : σ < 0) {n : ℕ} (hn : 0 < n)
    (q a l : ℕ) (t : ℝ) :
    mellinLineTimeIntegral σ (frozenThetaModeFactorAtIndex ((n:ℝ)^2*Real.pi) q a l t) 0 t =
      (frozenThetaModeTerm q a l n t:ℂ) := by
  let Z : ℝ := (n:ℝ)^2*Real.pi
  by_cases h : l ≤ a
  · rw [frozenThetaModeTerm,ite_eq_left h,Complex.ofReal_mul,
      ← mellinLineTimeIntegral_phiSummand_realDeriv hn (show σ < 5 by linarith)]
    unfold mellinLineTimeIntegral frozenThetaModeFactorAtIndex
    simp only [ite_eq_left h,pow_zero,one_mul]
    rw [show (fun y : ℝ => ((thetaDifferentialCoefficient q t l:ℂ)*
        (mellinLinePoint σ y^(a-l)*mellinModeFactor Z (mellinLinePoint σ y)))*
        Complex.exp (mellinLinePoint σ y*(t:ℂ))) =
      fun y => (thetaDifferentialCoefficient q t l:ℂ)*
        (mellinLinePoint σ y^(a-l)*mellinModeFactor Z (mellinLinePoint σ y)*
          Complex.exp (mellinLinePoint σ y*(t:ℂ))) from funext fun y => mul_assoc _ _ _]
    rw [integral_const_mul,Complex.real_smul,Complex.real_smul]
    ring
  · rw [frozenThetaModeTerm,ite_eq_right h,Complex.ofReal_mul,
      ← mellinLineTimeIntegral_phiSummand_tailIterate hn hσ]
    unfold mellinLineTimeIntegral frozenThetaModeFactorAtIndex
    simp only [ite_eq_right h,pow_zero,one_mul,mul_assoc]
    rw [integral_const_mul,Complex.real_smul,Complex.real_smul]
    ring

private theorem frozenThetaModeFactorAtIndex_integrable {σ Z : ℝ} (hσ : σ < 0) (hZ : 0 < Z)
    (q a l : ℕ) (t : ℝ) :
    Integrable (fun y => frozenThetaModeFactorAtIndex Z q a l t (mellinLinePoint σ y)*
      Complex.exp (mellinLinePoint σ y*(t:ℂ))) := by
  by_cases h : l ≤ a
  · simp only [frozenThetaModeFactorAtIndex,ite_eq_left h,mul_assoc]
    have hc := ((continuous_mellinLinePoint σ).pow (a-l)).mul
      (continuous_mellinModeFactor_on_line hZ (show σ < 5 by linarith))
    have hA := mellinModeFactor_vertical_pow_integrable hZ (show σ < 5 by linarith) (a-l)
    simpa only [mul_assoc] using (lineTime_weight_integrable hc hA t).const_mul
      (thetaDifferentialCoefficient q t l:ℂ)
  · simp only [frozenThetaModeFactorAtIndex,ite_eq_right h,mul_assoc]
    have hc := continuous_mellinIntegratedModeFactor_on_line hσ hZ (l-a)
    have hA := mellinIntegratedModeFactor_vertical_pow_integrable hσ hZ (l-a) 0
    exact (lineTime_weight_integrable hc
      (by simpa only [pow_zero,one_mul] using hA) t).const_mul _

/-- At a fixed mode and evaluation point, the differential and
upper-tail terms of the physical operator are exactly the inverse
Mellin integral of z^a times the frozen inverse-power symbol. -/
theorem frozenThetaMode_eq_mellinLine {σ : ℝ} (hσ : σ < 0) {n : ℕ} (hn : 0 < n)
    (S : Finset ℕ) (q a : ℕ) (t : ℝ) :
    Complex.ofReal (∑ l ∈ S, frozenThetaModeTerm q a l n t) =
      mellinLineTimeIntegral σ
        (fun z => z^a*frozenThetaInverseSymbol S q t z*mellinModeFactor ((n:ℝ)^2*Real.pi) z) 0 t := by
  let Z : ℝ := (n:ℝ)^2*Real.pi
  have hZ : 0 < Z := by unfold Z; positivity
  let T := frozenThetaModeFactorAtIndex Z q a
  have hE (y : ℝ) :
      (mellinLinePoint σ y)^a*frozenThetaInverseSymbol S q t (mellinLinePoint σ y)*
        mellinModeFactor Z (mellinLinePoint σ y) =
        ∑ l ∈ S, T l t (mellinLinePoint σ y) := by
    unfold frozenThetaInverseSymbol
    rw [Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro l _
    exact (frozenThetaModeFactorAtIndex_eq Z q a l t (linePoint_ne_zero hσ y)).symm
  rw [Complex.ofReal_sum]
  simp_rw [← frozenThetaModeFactorAtIndex_inverse hσ hn q a _ t]
  unfold mellinLineTimeIntegral
  simp only [pow_zero,one_mul]
  let f (l : ℕ) (y : ℝ) :=
    T l t (mellinLinePoint σ y)*Complex.exp (mellinLinePoint σ y*(t:ℂ))
  have HE : (fun y : ℝ => (mellinLinePoint σ y)^a*
      frozenThetaInverseSymbol S q t (mellinLinePoint σ y)*mellinModeFactor Z (mellinLinePoint σ y)*
        Complex.exp (mellinLinePoint σ y*(t:ℂ))) = fun y => ∑ l ∈ S, f l y := by
    funext y
    rw [hE,Finset.sum_mul]
  change (∑ l ∈ S, (1/(2*Real.pi):ℝ) • ∫ y, f l y) =
    (1/(2*Real.pi):ℝ) • ∫ y : ℝ, (mellinLinePoint σ y)^a*
      frozenThetaInverseSymbol S q t (mellinLinePoint σ y)*mellinModeFactor Z (mellinLinePoint σ y)*
        Complex.exp (mellinLinePoint σ y*(t:ℂ))
  rw [HE,integral_finsetSum S (fun l _ => frozenThetaModeFactorAtIndex_integrable hσ hZ q a l t),
    Finset.smul_sum]

/-- Original order-a near selection, made only at the final evaluation
point, including strict inequality at the common near/far boundary. -/
noncomputable def maskedNearThetaMode (S : Finset ℕ) (q a n : ℕ) (t δ : ℝ) : ℝ :=
  if 0 < n ∧ |Real.log ((Real.pi*Real.exp (4*t)*(n:ℝ)^2)/((a:ℝ)*(2/Real.pi)))| < δ then
    ∑ l ∈ S, frozenThetaModeTerm q a l n t
  else 0

/-- Exact near-mode (11.1). A varying indicator is never differentiated. -/
theorem maskedNearThetaMode_eq_mellinLine {σ : ℝ} (hσ : σ < 0)
    (S : Finset ℕ) (q a n : ℕ) (t δ : ℝ) :
    (maskedNearThetaMode S q a n t δ:ℂ) =
      if 0 < n ∧ |Real.log ((Real.pi*Real.exp (4*t)*(n:ℝ)^2)/((a:ℝ)*(2/Real.pi)))| < δ then
        mellinLineTimeIntegral σ
          (fun z => z^a*frozenThetaInverseSymbol S q t z*mellinModeFactor ((n:ℝ)^2*Real.pi) z) 0 t
      else 0 := by
  unfold maskedNearThetaMode
  split
  next h => exact frozenThetaMode_eq_mellinLine hσ h.1 S q a t
  next _ => simp

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.frozenThetaMode_eq_mellinLine
#print axioms Nuttall.LimitTwo.maskedNearThetaMode_eq_mellinLine

#print axioms Nuttall.LimitTwo.full_frozenThetaInverseSymbol_eq_criticalJet
