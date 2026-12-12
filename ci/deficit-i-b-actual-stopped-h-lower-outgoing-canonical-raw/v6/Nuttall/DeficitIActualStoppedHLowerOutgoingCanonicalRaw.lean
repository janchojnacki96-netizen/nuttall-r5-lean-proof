import Nuttall.DeficitIActualD7UpperRegularOutgoingValue
import Nuttall.DeficitIPhysicalLowerRegularExitP
import Nuttall.DeficitIPhysicalLowerDiskLensExterior
import Nuttall.DeficitIMellinActualLensRowIdentity
import Nuttall.DeficitIPhysicalUpperVerticalGSum

namespace Nuttall.DeficitI
open Complex Set Filter Metric MeasureTheory TruncatedDeformation HomogeneousRow
open CurvedRoot CurvedQuarterRoot OuterLog OuterModel SzegoInfinity SzegoRegularizedTrace
open SzegoLocalTubeBound LowerEndpointGraph PhysicalPhaseAdapter LocalGDerivative Airy Airy.Saddle
open LensCommonCollar
open scoped Topology Matrix ComplexConjugate
noncomputable section

set_option maxHeartbeats 3600000 in
/-- Literal lower stopped H agrees with the old outgoing raw matrix.
Only P is reflected; the row uses the original coef (not conjugated),
its actual lower phase and the original upperVerticalGConstant. -/
theorem actual_stopped_H_lower_outgoing_eq_canonical_raw
    {q p : ℕ} (hq : 0 < q) (τ : ℝ) (hX : 0 < Real.pi*Real.exp (4*τ))
    (coef : Fin p → ℂ)
    {a b u h R lam ρ r s dlo dhi K : ℝ} {χ : ℝ → ℝ} {Lchart : ℂ → ℂ}
    (D : PhysicalEndpointInverseCertificate (cartPoint a b) Lchart r s dlo dhi K)
    (E : Bool → CauchyLensEndpointAssemblyData) (Q : Scales) (F : Bool → ℂ → ℂ)
    (hRight : ∀ y∈Ioo (-b) b, a≤χ y) (hu : 0<u) (hb : 0<b) {w : ℂ} :
    let ε := (mellinW q (Real.pi*Real.exp (4*τ)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let ell := upperVerticalGConstant a u h R lam ε
    let chart := fun z => Lchart (z-cartPoint a b)
    let ζ := fun l : ℂ => (((q:ℝ)^(2/3:ℝ):ℝ):ℂ)*l
    let f := fun z => Complex.exp (weightLog d z)
    let φ := fun z => phaseWithRoot a u h R lam ε z (curvedRoot a b χ z)
    let G := fun z => localG u h R lam ε z (rootSheet a u z (curvedRoot a b χ z))
    let Fplus := fun l => Matrix.diagonal (![Complex.exp (weightLog d (D.Z l)/2),
      Complex.exp (-(weightLog d (D.Z l)/2))]:Fin 2 → ℂ)
    let Fminus := fun l => Matrix.diagonal (![Complex.exp (-(weightLog d (D.Z l)/2)),
      Complex.exp (weightLog d (D.Z l)/2)]:Fin 2 → ℂ)
    let N := fun l => outerModel (szegoInfinity a b χ (deriv χ) (weightLog d))
      (curvedGamma a b χ (D.Z l)) (szegoFunction a b χ (deriv χ) (weightLog d) (D.Z l))
    let P₀ := fun l => N l*Fplus l*d7B0Inverse (ζ l) (ζ l).arg*
      physicalAiryMatrix (ζ l) .lowerRight*d7RightInverse (ζ l) (ζ l).arg*Fminus l
    let Y := physicalHomogeneousY coef a b χ q τ d
    let Ll := fun x : ℂ => conj (Lchart (conj x))
    let S := fun z : ℂ =>
      Matrix.replicateRow (Fin 1) (physicalYUSRow
        (physicalLowerDiskLensRegion (Ll (z-cartPoint a (-b))))
        q ell (G z) (f z) (φ z) (Y z 0) (Y z 1))
    128≤d*a →
    128≤d*(conj w).re →
    w.im < -b →
    ‖w-(E false).chart.tip‖ < (E false).ρ →
    (E true).ρ ≤ ‖w-(E true).chart.tip‖ →
    F true (conj w)=chart (conj w) → D.Z (chart (conj w))=conj w →
    F false w=conj (F true (conj w)) →
    0<(chart (conj w)).re → (chart (conj w)).im < 0 →
    (physicalSameRadiusExitWedge (F true) (cartPoint a b) I 1 (2*ρ) (conj w) ↔ (conj w).re<a) →
    Matrix.replicateRow (Fin 1) (d8ActualStoppedH E Q F q p a b u h R lam d ε ρ χ coef ell w).ofLp =
      S w*(physicalLowerRegularExitP a (fun z => P₀ (chart z))
        (fun z => d7ExitCoefficient (f z) (φ z) (q:ℝ)) w)⁻¹ := by
  intro ε d ell chart ζ f φ G Fplus Fminus N P₀ Y Ll S
    hCut hClear hw hIn hOut hF hBack hLower hRe hIm hWedge
  have hLowerRe : 0 < (F false w).re := by
    rw [hLower,hF,Complex.conj_re]
    exact hRe
  have hArgRange := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hLowerRe))
  have hNotL : ¬ (F false w).arg < -(2*Real.pi/3) := by
    linarith only [hArgRange.1,Real.pi_pos]
  have hNotU : ¬ 2*Real.pi/3 < (F false w).arg := by
    linarith only [hArgRange.2,Real.pi_pos]
  have hTag : endpointCircleLensRegion false (F false w)=none := by
    simp only [endpointCircleLensRegion,if_neg hNotU,if_neg hNotL]
  have hXl : conj (w-cartPoint a (-b))=conj w-cartPoint a b := by
    apply Complex.ext <;> simp [Complex.sub_re,Complex.sub_im,cartPoint_re,cartPoint_im]
  have hLL : Ll (w-cartPoint a (-b)) = F false w := by
    dsimp only [Ll,chart] at hF ⊢
    rw [hXl,hLower,hF]
  have hTagOld : physicalLowerDiskLensRegion (Ll (w-cartPoint a (-b)))=none := by
    rw [hLL]
    exact physicalLowerDiskLensRegion_eq_none_of_re_pos hLowerRe
  have hU := actualD7UpperCircleValue_eq_regular_outgoing_formula (ε:=ε) (d:=d) (ρ:=ρ)
    (u:=u) (h:=h) (R:=R) (lam:=lam) (χ:=χ) hq D (F true) hF hBack hRe hIm hWedge
  have hqR : 0<(q:ℝ) := by exact_mod_cast hq
  have hd : 0<d := mul_pos (mul_pos (by norm_num) hqR)
    (inv_pos.mpr (mellinW_spec hq hX).1)
  let coeff := fun z => d7ExitCoefficient (f z) (φ z) (q:ℝ)
  let upperBase := fun z => P₀ (chart z)
  have hUpperHeight : b<(conj w).im := by rw [Complex.conj_im]; linarith only [hw]
  have hPReflect :=
    physicalLowerRegularExitP_height_reflection (q:=(q:ℝ)) (a:=a) (h:=h) (R:=R) (lam:=lam)
      (eps:=ε) (χ:=χ) hu hb hUpperHeight hd hClear upperBase
  change physicalLowerRegularExitP a upperBase coeff (conj (conj w)) =
    d7Reflection false (d7ShiftExit (decide ((conj w).re<a)) (upperBase (conj w)) (coeff (conj w))) at hPReflect
  rw [Complex.conj_conj] at hPReflect
  change actualD7UpperCircleValue (q:ℝ) ρ a b d χ (deriv χ) (F true) φ (conj w) =
      d7ShiftExit (decide ((conj w).re<a)) (upperBase (conj w)) (coeff (D.Z (chart (conj w)))) at hU
  rw [hBack] at hU
  have hSq : OuterReflection.lowerParametrixReflection
      (actualD7UpperCircleValue (q:ℝ) ρ a b d χ (deriv χ) (F true) φ) w =
      physicalLowerRegularExitP a upperBase coeff w := by
    rw [hPReflect,←hU]
    simp [OuterReflection.lowerParametrixReflection,d7Reflection,d7ReflectionGauge,d7EntryConj]
  have hS := actualMellin_lensRow_eq_rawYUSRow (u:=u) (h:=h) (R:=R) (lam:=lam)
    hq τ hX coef hRight hCut none ell w
  rw [d8ActualStoppedH_inside E Q F q p a b u h R lam d ε ρ χ coef ell false hIn hOut]
  simp only [Bool.false_eq_true,if_false,hTag,WithLp.ofLp_toLp]
  change Matrix.replicateRow (Fin 1)
      ((physicalMellinLensRow none q p a b u h R lam d ε χ coef ell w) ᵥ*
        (OuterReflection.lowerParametrixReflection
          (actualD7UpperCircleValue (q:ℝ) ρ a b d χ (deriv χ) (F true) φ) w)⁻¹) = _
  rw [hSq,hS]
  dsimp only [S]
  rw [hTagOld]
  ext i j
  simp [Matrix.replicateRow,Matrix.vecMul,Matrix.mul_apply,dotProduct,G,f,φ,Y,upperBase,coeff,ε,d] <;> rfl

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_stopped_H_lower_outgoing_eq_canonical_raw
