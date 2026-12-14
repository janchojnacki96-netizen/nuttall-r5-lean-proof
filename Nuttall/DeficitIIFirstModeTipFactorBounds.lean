import Nuttall.DeficitIPhysicalTipHActual
import Nuttall.DeficitIIFirstModeStoppedRow
import Nuttall.DeficitIIFirstModeJoinedTipSource

namespace Nuttall.DeficitII
open Nuttall.DeficitI
open Complex Set TruncatedDeformation CurvedRoot CurvedQuarterRoot OuterModel
open SzegoRegularizedTrace SzegoInfinity LowerEndpointGraph Airy Airy.Saddle
open OuterLog OuterReflection OuterPhysicalPrefactor PhysicalPhaseAdapter HomogeneousRow LensCommonCollar
open MeasureTheory
open scoped ComplexConjugate Matrix Matrix.Norms.Operator
noncomputable section

set_option maxHeartbeats 3200000

/-- For lower=true the exact local parametrix uses the reflected upper
model of the manuscript. The region used for the lower lens shear in
S is independent of the outgoing upper shear used in P. -/
theorem firstMode_tip_generic_halfPower_bound
    {q : ℕ} {a b : ℝ} {χ : ℝ → ℝ}
    {w ℓ G φ φUpper dinf D z Y₁ Y₂ f fM : ℂ} (F : Matˣ) {θ c M : ℝ} (sector : Sector)
    (lower inside : Bool) (region : Option Bool)
    (hb : 0 < b) (hc : 0 < c) (hz : z ≠ 0)
    (hi : dinf ≠ 0) (hg : curvedGamma a b χ (if lower then conj w else w) ≠ 0) (hD : D ≠ 0)
    {I₀ D₀ B₁ B₂ Aminus Aplus V CE CF CT CA CFI : ℝ}
    (hI₀ : ‖dinf‖ ≤ I₀) (hIi : ‖dinf⁻¹‖ ≤ I₀)
    (hD₀ : ‖D‖ ≤ D₀) (hDi : ‖D⁻¹‖ ≤ D₀)
    (hY₁ : ‖Y₁‖ ≤ B₁)
    (hY₂ : ‖Y₂‖ ≤ B₂)
    (hGm : ‖Complex.exp (-((q:ℂ)*(G-ℓ/2)))‖ ≤ Aminus)
    (hGp : ‖Complex.exp ((q:ℂ)*(G-ℓ/2))‖ ≤ Aplus)
    (hV : ‖f⁻¹ * Complex.exp (-((q:ℂ)*φ))‖ ≤ V)
    (hE : ‖if inside then
        d7ExitShear (-d7ExitCoefficient
          fM φUpper (q:ℝ))
        else (1:Mat)‖ ≤ CE)
    (hF : ‖(F : Mat)‖ ≤ CF)
    (hT : ‖d7Right z θ‖ ≤ CT)
    (hA : ‖(physicalAiryMatrix z sector)⁻¹‖ ≤ CA)
    (hFi : ‖(↑F⁻¹ : Mat)‖ ≤ CFI) :
    let A := cartPoint a (if !lower then b else -b)
    let r := ‖w-A‖
    let wM := if lower then conj w else w
    let N := physicalTipOuterUnit dinf (curvedGamma a b χ wM) D hi hg hD
    let Pu := d7ShiftExit inside (d7PhysicalParametrix N F sector z θ)
      (d7ExitCoefficient fM φUpper (q:ℝ))
    let P := if lower then d7Reflection false Pu else Pu
    let S := physicalYUSRow region q ℓ G f φ Y₁ Y₂
    let W := B₁*Aminus+B₂*Aplus*(V+1)
    let CB := 2*d7B0GrowthConstant c M
    let CN := 2*I₀*D₀*Real.sqrt (Real.sqrt (3*b))
    0 < r → r ≤ b → c*r ≤ ‖z‖ → ‖z‖ ≤ M →
      ‖Matrix.replicateRow (Fin 1) (Matrix.vecMul S P⁻¹)‖ ≤
        (W*CE*CF*CT*CA*CB*CFI*CN)/r^(1/2:ℝ) := by
  intro A r wM N Pu P S W CB CN hr hrb hzlo hzhi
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


/-- The source estimate has exactly the normalization of B11 and
therefore controls the second physical Y component without any
change of contour, density, coefficient or orientation. -/
theorem firstModeY₂_eq_joined_source
    (q p : ℕ) (a b d ε : ℝ) (χ : ℝ→ℝ) (c : Fin p→ℂ) (w : ℂ) :
    firstModeY₂ q p a b d ε χ c w =
      (2*(Real.pi:ℂ)*I)⁻¹ *
        (∫ y, firstModeSourceDensity q p a b d ε χ c y /
          (physicalMomentPoint a b χ y-w)) := by
  rw [firstModeY₂,cauchySourceTransform,cauchyArcCauchyScale]
  simp [Complex.ofReal_mul,one_div] <;> rfl

/-- Literal lens row in the weight-polymorphic YUS normalization. -/
theorem firstMode_lensRow_eq_tipYUS
    (region : Option Bool) (q p : ℕ) (a b u h R lam d ε : ℝ)
    (χ : ℝ→ℝ) (c : Fin p→ℂ) (ell w : ℂ) :
    let G := localG u h R lam ε w (rootSheet a u w (curvedRoot a b χ w))
    let φ := phaseWithRoot a u h R lam ε w (curvedRoot a b χ w)
    firstModeLensRow region q p a b u h R lam d ε χ c ell w =
      physicalYUSRow region q ell G (firstModePrefactor d w) φ
        ((kernelPolynomial c).eval w) (firstModeY₂ q p a b d ε χ c w) := by
  intro G φ
  let U := firstModeNormalizedRow q p a b u h R lam d ε χ c ell w
  let E := physicalMellinOuterExponential a b u h R lam ε (q:ℝ) χ ell w
  let g := (q:ℂ)*(G-ell/2)
  let f := firstModePrefactor d w
  let α := physicalSLensCoefficient region q f φ
  have hE : E=Complex.exp g := by
    unfold E physicalMellinOuterExponential g G rootSheet
    simp only [Complex.ofReal_natCast]
  have hU₁ : U.1=(kernelPolynomial c).eval w*Complex.exp (-g) := by
    change (kernelPolynomial c).eval w/E=_
    rw [hE,Complex.exp_neg,div_eq_mul_inv]
  have hU₂ : U.2=firstModeY₂ q p a b d ε χ c w*Complex.exp g := by
    change firstModeY₂ q p a b d ε χ c w*E=_
    rw [hE]
  obtain ⟨hS₁,hS₂⟩ := physicalYUSRow_entries region q ell G f φ
    ((kernelPolynomial c).eval w) (firstModeY₂ q p a b d ε χ c w)
  funext i
  fin_cases i
  · change U.1+U.2*α=physicalYUSRow region q ell G f φ _ _ 0
    rw [hU₁,hU₂]
    exact hS₁.symm
  · change U.2=physicalYUSRow region q ell G f φ _ _ 1
    rw [hU₂]
    exact hS₂.symm

end
end Nuttall.DeficitII
