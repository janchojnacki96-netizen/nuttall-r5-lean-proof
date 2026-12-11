import Nuttall.DeficitIPhysicalHomogeneousY
import Nuttall.DeficitIPhysicalYUSTipRow
import Nuttall.DeficitIPhysicalTipHRowNorm
import Nuttall.DeficitIPhysicalOuterTipQuarter
import Nuttall.DeficitIAiryPhysicalTipInverse
import Nuttall.DeficitIAiryLowerReflection

/-! A pointwise cap on the actual local H=S*P⁻¹, using the genuine
outer, B₀, shifted-exit and reflected sector factors. Bounds are
for fixed q only; no assertion about global Cauchy representation. -/
namespace Nuttall.DeficitI

open Complex
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedQuarterRoot
open Nuttall.DeficitI.OuterLog
open Nuttall.DeficitI.JumpAlgebra
open Nuttall.DeficitI.LowerEndpointGraph
open Nuttall.DeficitI.OuterModel
open Nuttall.DeficitI.OuterPhysicalPrefactor
open Nuttall.DeficitI.Airy
open Nuttall.DeficitI.Airy.Saddle
open scoped ComplexConjugate Matrix Matrix.Norms.Operator
noncomputable section

def physicalTipOuterUnit (dinf γ D : ℂ) (hi : dinf ≠ 0) (hg : γ ≠ 0) (hD : D ≠ 0) :
    Matˣ :=
  ⟨outerModel dinf γ D,outerModelInv dinf γ D,
    (outerModel_inverse dinf γ D hi hg hD).1,(outerModel_inverse dinf γ D hi hg hD).2⟩

def physicalTipHalfWeightUnit (d : ℝ) (w : ℂ) : Matˣ :=
  let t := Complex.exp (weightLog d w / 2)
  let h := gauge_inverse t (Complex.exp_ne_zero _)
  ⟨gaugeInv t,gauge t,h.2,h.1⟩

/-- For lower=true the exact local parametrix uses the reflected upper
model of the manuscript. The region used for the lower lens shear in
S is independent of the outgoing upper shear used in P. -/
theorem physicalTip_H_halfPower_bound
    {n q : ℕ} (c₀ : Fin n → ℂ) {a b d τ : ℝ} {χ : ℝ → ℝ}
    {w ℓ G φ φUpper dinf D z : ℂ} {θ c M : ℝ} (sector : Sector)
    (lower inside : Bool) (region : Option Bool)
    (hb : 0 < b) (hc : 0 < c) (hz : z ≠ 0)
    (hi : dinf ≠ 0) (hg : curvedGamma a b χ (if lower then conj w else w) ≠ 0) (hD : D ≠ 0)
    {I₀ D₀ B₁ B₂ Aminus Aplus V CE CF CT CA CFI : ℝ}
    (hI₀ : ‖dinf‖ ≤ I₀) (hIi : ‖dinf⁻¹‖ ≤ I₀)
    (hD₀ : ‖D‖ ≤ D₀) (hDi : ‖D⁻¹‖ ≤ D₀)
    (hY₁ : ‖physicalHomogeneousY c₀ a b χ q τ d w 0‖ ≤ B₁)
    (hY₂ : ‖physicalHomogeneousY c₀ a b χ q τ d w 1‖ ≤ B₂)
    (hGm : ‖Complex.exp (-((q:ℂ)*(G-ℓ/2)))‖ ≤ Aminus)
    (hGp : ‖Complex.exp ((q:ℂ)*(G-ℓ/2))‖ ≤ Aplus)
    (hV : ‖(Complex.exp (weightLog d w))⁻¹ * Complex.exp (-((q:ℂ)*φ))‖ ≤ V)
    (hE : ‖if inside then
        d7ExitShear (-d7ExitCoefficient
          (Complex.exp (weightLog d (if lower then conj w else w))) φUpper (q:ℝ))
        else (1:Mat)‖ ≤ CE)
    (hF : ‖(physicalTipHalfWeightUnit d (if lower then conj w else w) : Mat)‖ ≤ CF)
    (hT : ‖d7Right z θ‖ ≤ CT)
    (hA : ‖(physicalAiryMatrix z sector)⁻¹‖ ≤ CA)
    (hFi : ‖(↑(physicalTipHalfWeightUnit d (if lower then conj w else w))⁻¹ : Mat)‖ ≤ CFI) :
    let A := cartPoint a (if !lower then b else -b)
    let r := ‖w-A‖
    let wM := if lower then conj w else w
    let N := physicalTipOuterUnit dinf (curvedGamma a b χ wM) D hi hg hD
    let F := physicalTipHalfWeightUnit d wM
    let f := Complex.exp (weightLog d w)
    let fM := Complex.exp (weightLog d wM)
    let Pu := d7ShiftExit inside (d7PhysicalParametrix N F sector z θ)
      (d7ExitCoefficient fM φUpper (q:ℝ))
    let P := if lower then d7Reflection false Pu else Pu
    let Y := physicalHomogeneousY c₀ a b χ q τ d w
    let S := physicalYUSRow region q ℓ G f φ (Y 0) (Y 1)
    let W := B₁*Aminus+B₂*Aplus*(V+1)
    let CB := 2*d7B0GrowthConstant c M
    let CN := 2*I₀*D₀*Real.sqrt (Real.sqrt (3*b))
    0 < r → r ≤ b → c*r ≤ ‖z‖ → ‖z‖ ≤ M →
      ‖Matrix.replicateRow (Fin 1) (Matrix.vecMul S P⁻¹)‖ ≤
        (W*CE*CF*CT*CA*CB*CFI*CN)/r^(1/2:ℝ) := by
  intro A r wM N F f fM Pu P Y S W CB CN hr hrb hzlo hzhi
  let E := if inside then d7ExitShear (-d7ExitCoefficient fM φUpper (q:ℝ)) else (1:Mat)
  let T := d7Right z θ
  let Ai := (physicalAiryMatrix z sector)⁻¹
  let B := d7B0 z θ
  let Fi := (↑F⁻¹ : Mat)
  let Ni := (↑N⁻¹ : Mat)
  let Pi := E*((F:Mat)*T*Ai*B*Fi*Ni)
  have hpair := d7PhysicalParametrix_inverse_pair_tip N F sector z θ hz
  have hpair' : Pu*Pi = 1 ∧ Pi*Pu = 1 :=
    d7ShiftExit_inverse_pair_tip inside (d7PhysicalParametrix N F sector z θ) _
      (d7ExitCoefficient fM φUpper (q:ℝ)) hpair
  have hInvU : Pu⁻¹ = Pi := Matrix.inv_eq_left_inv hpair'.2
  have hInvL : (d7Reflection false Pu)⁻¹ = d7Reflection false Pi :=
    Matrix.inv_eq_left_inv (by rw [← d7Reflection_mul,hpair'.2,d7Reflection_one])
  have hPinorm : ‖P⁻¹‖ = ‖Pi‖ := by
    cases lower
    · change ‖Pu⁻¹‖ = _
      rw [hInvU]
    · change ‖(d7Reflection false Pu)⁻¹‖ = _
      rw [hInvL,d7Reflection_norm]
  have hB : ‖B‖ ≤ CB/r^(1/4:ℝ) :=
    d7B0_forward_chart_bound z θ r c M hr hc hzlo hzhi
  have hDistance : ‖wM-cartPoint a b‖ = r := by
    cases lower
    · rfl
    · change ‖conj w-cartPoint a b‖ = ‖w-cartPoint a (-b)‖
      rw [← show conj (cartPoint a (-b)) = cartPoint a b by rw [conj_cartPoint,neg_neg],
        ← map_sub,Complex.norm_conj]
  have hN : ‖Ni‖ ≤ CN/r^(1/4:ℝ) := by
    have hrM : 0 < ‖wM-cartPoint a b‖ := by rwa [hDistance]
    have hbM : ‖wM-cartPoint a b‖ ≤ b := by rwa [hDistance]
    have H := physicalOuterInv_near_tip_quarter (upper := true) (w := wM) (χ := χ)
      hb hI₀ hIi hD₀ hDi hrM hbM
    change ‖Ni‖ ≤ CN/‖wM-cartPoint a b‖^(1/4:ℝ) at H
    rwa [hDistance] at H
  have hW : ‖S 0‖+‖S 1‖ ≤ W :=
    physicalYUSRow_norm_sum_le hY₁ hY₂ hGm hGp hV
  let L : Mat := E*(F:Mat)*T*Ai
  have hL : ‖L‖ ≤ CE*CF*CT*CA := by
    calc
      ‖L‖ ≤ ‖E*(F:Mat)*T‖*‖Ai‖ := Matrix.linfty_opNorm_mul _ _
      _ ≤ (‖E*(F:Mat)‖*‖T‖)*‖Ai‖ :=
        mul_le_mul_of_nonneg_right (Matrix.linfty_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ ((‖E‖*‖(F:Mat)‖)*‖T‖)*‖Ai‖ := by
        gcongr
        exact Matrix.linfty_opNorm_mul _ _
      _ ≤ _ := by
        have hE' : ‖E‖ ≤ CE := hE
        have hF' : ‖(F:Mat)‖ ≤ CF := hF
        have hT' : ‖T‖ ≤ CT := hT
        have hAi : ‖Ai‖ ≤ CA := hA
        have hCE : 0 ≤ CE := (norm_nonneg _).trans hE'
        have hCF : 0 ≤ CF := (norm_nonneg _).trans hF'
        have hCT : 0 ≤ CT := (norm_nonneg _).trans hT'
        have hEF := mul_le_mul hE' hF' (norm_nonneg _) hCE
        have hEFT := mul_le_mul hEF hT' (norm_nonneg _) (mul_nonneg hCE hCF)
        exact mul_le_mul hEFT hAi (norm_nonneg _) (mul_nonneg (mul_nonneg hCE hCF) hCT)
  have hPi : Pi = L*B*Fi*Ni := by simp only [Pi,L,mul_assoc]
  have hPbound : ‖P⁻¹‖ ≤ (CE*CF*CT*CA)*(CB/r^(1/4:ℝ))*CFI*(CN/r^(1/4:ℝ)) := by
    rw [hPinorm,hPi]
    calc
      _ ≤ ‖L*B*Fi‖*‖Ni‖ := Matrix.linfty_opNorm_mul _ _
      _ ≤ (‖L*B‖*‖Fi‖)*‖Ni‖ :=
        mul_le_mul_of_nonneg_right (Matrix.linfty_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ ((‖L‖*‖B‖)*‖Fi‖)*‖Ni‖ := by
        gcongr
        exact Matrix.linfty_opNorm_mul _ _
      _ ≤ _ := by
        have hFi' : ‖Fi‖ ≤ CFI := hFi
        have hL₀ : 0 ≤ CE*CF*CT*CA := (norm_nonneg _).trans hL
        have hB₀ : 0 ≤ CB/r^(1/4:ℝ) := (norm_nonneg _).trans hB
        have hFi₀ : 0 ≤ CFI := (norm_nonneg _).trans hFi'
        have hLB := mul_le_mul hL hB (norm_nonneg _) hL₀
        have hLBF := mul_le_mul hLB hFi' (norm_nonneg _) (mul_nonneg hL₀ hB₀)
        exact mul_le_mul hLBF hN (norm_nonneg _) (mul_nonneg (mul_nonneg hL₀ hB₀) hFi₀)
  refine ((physicalTip_row_mul_norm_le S P⁻¹).trans
    (mul_le_mul hW hPbound (norm_nonneg _) ((add_nonneg (norm_nonneg _) (norm_nonneg _)).trans hW))).trans_eq ?_
  rw [show (1/2:ℝ) = 1/4+1/4 by norm_num,Real.rpow_add hr]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.physicalTip_H_halfPower_bound
