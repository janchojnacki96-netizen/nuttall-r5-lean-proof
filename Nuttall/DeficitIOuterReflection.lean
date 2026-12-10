import Nuttall.DeficitIOuterModel
import Nuttall.DeficitISzegoInfinity
import Nuttall.DeficitIOuterLog
import Nuttall.DeficitIRightStripGlobalGraphRegular
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Nuttall.DeficitICurvedCauchyDeformation
import Nuttall.DeficitILowerEndpointGraph
import Nuttall.DeficitIRightStripGlobalGraphEnds

/-! Reflection across the real axis of the physical outer model.
This does not identify the two banks at one and the same cut point. -/
namespace Nuttall.DeficitI.OuterReflection

open Complex Set
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedQuarterRoot
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.BranchCompatibility
open Nuttall.DeficitI.CurvedCauchyDeformation
open Nuttall.DeficitI.CurvedCauchyAnalytic
open Nuttall.DeficitI.SzegoRegularizedTrace
open Nuttall.DeficitI.SzegoInfinity
open Filter MeasureTheory
open Nuttall.DeficitI.EndpointNegativeRay
open Nuttall.DeficitI.LowerEndpointGraph
open Nuttall.DeficitI.RightStripPhase
open Nuttall.DeficitI.RightStripBoundary
open Nuttall.DeficitI.RightStripGlobalGraph
open Nuttall.DeficitI.RightStripGlobalGraphEnds
open Nuttall.DeficitI.JumpAlgebra
open Nuttall.DeficitI.OuterModel
open scoped ComplexConjugate Matrix Topology Interval

noncomputable section

/-- Inverse-conjugation preserves the principal argument even on
the negative real axis. Conjugation alone would not have this property. -/
theorem principalLog_inv_conj (z : ℂ) :
    Complex.log ((conj z)⁻¹) = -conj (Complex.log z) := by
  apply Complex.ext
  · simp [Complex.log_re,Real.log_inv]
  · simp only [Complex.log_im,Complex.neg_im,Complex.conj_im,neg_neg]
    rw [Complex.arg_inv,Complex.arg_conj]
    by_cases h : z.arg = Real.pi
    · simp [h]
    · have h' : -z.arg ≠ Real.pi := by
        intro he
        have H := Complex.neg_pi_lt_arg z
        linarith only [he,H]
      simp [h,h']

private theorem principalQuarter_inv_conj (z : ℂ) :
    principalQuarter ((conj z)⁻¹) = (conj (principalQuarter z))⁻¹ := by
  unfold principalQuarter
  rw [principalLog_inv_conj,← Complex.exp_conj,← Complex.exp_neg]
  congr 1
  simp [Complex.conj_ofNat,neg_div]

private theorem bridgeQuarter_inv_conj (z : ℂ) :
    bridgeQuarter ((conj z)⁻¹) = (conj (bridgeQuarter z))⁻¹ := by
  have H : -((conj z)⁻¹) = (conj (-z))⁻¹ := by simp
  unfold bridgeQuarter
  rw [H,principalLog_inv_conj,← Complex.exp_conj,← Complex.exp_neg]
  congr 1
  simp only [map_div₀,map_add,map_mul,Complex.conj_ofReal,Complex.conj_I,Complex.conj_ofNat]
  ring

private theorem neg_mem_height {b y : ℝ} (h : y ∈ Ioo (-b) b) : -y ∈ Ioo (-b) b :=
  ⟨by linarith only [h.2],by linarith only [h.1]⟩

private theorem neg_mem_closed_height {b y : ℝ} (h : y ∈ Icc (-b) b) : -y ∈ Icc (-b) b :=
  ⟨by linarith only [h.2],by linarith only [h.1]⟩

theorem boundaryRePhase_even_height {a b u h R lam ε x y : ℝ}
    (hu : 0 < u) (hb : 0 < b) (hy : y ∈ Ioo (-b) b) :
    boundaryRePhase a b u h R lam ε x (-y) =
      boundaryRePhase a b u h R lam ε x y := by
  by_cases h0 : y = 0
  · simp [h0]
  have hw : (cartPoint x y).im ∈ Ioo (-b) b := by simpa only [cartPoint_im] using hy
  have hwy : (cartPoint x (-y)).im ∈ Ioo (-b) b := by
    simpa only [cartPoint_im] using neg_mem_height hy
  unfold boundaryRePhase
  rw [closedRightStripPhase_eq hwy,closedRightStripPhase_eq hw,
    rightStripPhase_re_eq_local,rightStripPhase_re_eq_local,← conj_cartPoint,
    rightLocalPhase_conj hu hb hw (by simpa only [cartPoint_im] using h0),Complex.conj_re]

/-- The actual completed D5 level graph is even in its physical height.
Only the already established uniqueness of the real phase zero is used. -/
theorem closedZeroCoordinate_even_height {C E X : ℝ} (hE : 0 ≤ E)
    (hX : RightAnchor C E X) {p : PhaseParameterVector} (hp : p ∈ saddleParamDomain C E) :
    let χ := closedZeroCoordinate (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) X
    ∀ y ∈ Icc (-p 1) (p 1), χ (-y) = χ y := by
  intro χ y hy
  obtain ⟨d,hA,_,_⟩ := saddleParamDomain_inputs hE hp
  have haX : p 0<X := by linarith only [hA,hX.1,endpointRMax_pos C]
  have hy' := neg_mem_closed_height hy
  by_cases h : y = -(p 1) ∨ y = p 1
  · rcases h with hl | hr
    · have E₀ : χ (p 1) = p 0 := by
        simpa only [one_mul] using
          closedZeroCoordinate_tip (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) X 1 (Or.inl rfl)
      have E₁ : χ (-(p 1)) = p 0 := by
        simpa only [neg_one_mul] using
          closedZeroCoordinate_tip (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) X (-1) (Or.inr rfl)
      rw [hl,neg_neg,E₀,E₁]
    · have E₀ : χ (p 1) = p 0 := by
        simpa only [one_mul] using
          closedZeroCoordinate_tip (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) X 1 (Or.inl rfl)
      have E₁ : χ (-(p 1)) = p 0 := by
        simpa only [neg_one_mul] using
          closedZeroCoordinate_tip (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) X (-1) (Or.inr rfl)
      rw [hr,E₀,E₁]
  · have hi : y∈Ioo (-p 1) (p 1) := ⟨lt_of_le_of_ne hy.1 (fun e => h (Or.inl e.symm)),
      lt_of_le_of_ne hy.2 (fun e => h (Or.inr e))⟩
    have hi' := neg_mem_height hi
    have E₀ : χ y = _ := closedZeroCoordinate_eq_interior hi
    have E₁ : χ (-y) = _ := closedZeroCoordinate_eq_interior hi'
    rw [E₁]
    symm
    obtain ⟨hx,H⟩ := zeroCoordinate_spec d haX hi (hX.2 _ hp _ hy)
    have hpX : p 0 < χ y := by rw [E₀]; exact hx.1
    have H' : boundaryRePhase (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) (χ y) y = 0 := by
      rwa [E₀]
    exact (zeroCoordinate_eq_iff d haX hi' (hX.2 _ hp _ hy') hpX).mpr
      ((boundaryRePhase_even_height d.u_pos d.b_pos hi).trans H')

private theorem leftPatch_conj_iff {b : ℝ} {χ : ℝ → ℝ} {w : ℂ}
    (hχ : ∀ y ∈ Icc (-b) b, χ (-y) = χ y) :
    conj w ∈ leftPatch b χ ↔ w ∈ leftPatch b χ := by
  change (-w.im ∈ Ioo (-b) b ∧ w.re<χ (-w.im)) ↔ (w.im ∈ Ioo (-b) b ∧ w.re<χ w.im)
  constructor
  · intro H
    have hy : w.im ∈ Ioo (-b) b := by simpa only [neg_neg] using neg_mem_height H.1
    exact ⟨hy,by simpa only [hχ _ ⟨hy.1.le,hy.2.le⟩] using H.2⟩
  · intro H
    exact ⟨neg_mem_height H.1,by simpa only [hχ _ ⟨H.1.1.le,H.1.2.le⟩] using H.2⟩

private theorem cutRatio_conj {a b : ℝ} {w : ℂ} :
    cutRatio a b (conj w) = (conj (cutRatio a b w))⁻¹ := by
  simp [cutRatio,inv_div,conj_cartPoint]

theorem curvedGamma_conj_eq_inv_conj {a b : ℝ} {χ : ℝ → ℝ} {w : ℂ}
    (hχ : ∀ y ∈ Icc (-b) b, χ (-y) = χ y) :
    curvedGamma a b χ (conj w) = (conj (curvedGamma a b χ w))⁻¹ := by
  classical
  by_cases h : w∈leftPatch b χ
  · rw [curvedGamma,ite_eq_left ((leftPatch_conj_iff hχ).mpr h),
      curvedGamma,ite_eq_left h,cutRatio_conj,bridgeQuarter_inv_conj]
  · rw [curvedGamma,ite_eq_right (fun H => h ((leftPatch_conj_iff hχ).mp H)),
      curvedGamma,ite_eq_right h,cutRatio_conj,principalQuarter_inv_conj]

theorem curvedRoot_conj {a b : ℝ} {χ : ℝ → ℝ} {w : ℂ}
    (hχ : ∀ y ∈ Icc (-b) b, χ (-y) = χ y)
    (hA : w ≠ cartPoint a b) (hB : w ≠ cartPoint a (-b)) :
    curvedRoot a b χ (conj w) = conj (curvedRoot a b χ w) := by
  let Z := conj (curvedGamma a b χ w)
  have hZ : Z ≠ 0 := by
    intro H
    exact curvedGamma_ne_zero a b χ w (by simpa [Z] using congrArg conj H)
  have hb' : conj w-cartPoint a b ≠ 0 := by
    intro H
    apply hB
    have E := congrArg conj (sub_eq_zero.mp H)
    simpa only [Complex.conj_conj,conj_cartPoint] using E
  have hpow : Z^4 = (conj w-cartPoint a (-b))/(conj w-cartPoint a b) := by
    unfold Z
    rw [← map_pow,curvedGamma_fourth hA hB]
    simp [cutRatio,conj_cartPoint]
  have HE := (eq_div_iff hb').mp hpow
  unfold curvedRoot
  rw [curvedGamma_conj_eq_inv_conj hχ]
  simp only [map_mul,map_sub,map_pow,conj_cartPoint,neg_neg]
  change (conj w-cartPoint a (-b))*(Z⁻¹)^2 = (conj w-cartPoint a b)*Z^2
  rw [← HE]
  field_simp [hZ]

/-- Oddness of the derivative follows from the actual equality near
each interior source point, not from behavior at the endpoints. -/
theorem derivative_odd_of_even_height {b : ℝ} {χ χ' : ℝ → ℝ}
    (hχ : ∀ y ∈ Icc (-b) b, χ (-y) = χ y)
    (hD : ∀ y ∈ Ioo (-b) b, HasDerivAt χ (χ' y) y)
    {y : ℝ} (hy : y ∈ Ioo (-b) b) :
    χ' (-y) = -χ' y := by
  have H := (hD (-y) (neg_mem_height hy)).comp y (hasDerivAt_neg' y)
  have he : (fun t => χ (-t)) =ᶠ[𝓝 y] χ := by
    filter_upwards [isOpen_Ioo.mem_nhds hy] with t ht
    exact hχ t ⟨ht.1.le,ht.2.le⟩
  have hH := (H.congr_of_eventuallyEq he.symm).unique (hD y hy)
  linarith only [hH]

private theorem sourcePoint_conj {b : ℝ} {χ : ℝ → ℝ} {y : ℝ}
    (hχ : ∀ y ∈ Icc (-b) b, χ (-y) = χ y)
    (hy : y ∈ Icc (-b) b) :
    cartPoint (χ (-y)) (-y) = conj (cartPoint (χ y) y) := by
  rw [hχ y hy,conj_cartPoint]

/-- At reflected points of the same physical upward plus bank the
trace is conjugated. This is a consequence of the existing trace
formula, not a second proof of its cut jump. -/
theorem plusTrace_conj_height {a b y : ℝ} {χ : ℝ → ℝ}
    (hb : 0 < b) (hχ : ∀ y ∈ Icc (-b) b, χ (-y) = χ y)
    (hχ' : ∀ y ∈ Ioo (-b) b, a < χ y)
    (hy : y ∈ Ioo (-b) b) :
    plusTrace a b χ (-y) = conj (plusTrace a b χ y) := by
  have hy' := neg_mem_height hy
  rw [plusTrace_eq hb hy (hχ' _ hy),plusTrace_eq hb hy' (hχ' _ hy'),
    sourcePoint_conj hχ ⟨hy.1.le,hy.2.le⟩,
    stripRoot_conj (by simpa only [cartPoint_im] using hy),map_neg]

private theorem reflected_curvedPlusDensity
    {a b y : ℝ} {χ χ' : ℝ → ℝ} {w : ℂ} (hb : 0 < b)
    (hχ : ∀ y ∈ Icc (-b) b, χ (-y) = χ y)
    (hpos : ∀ y ∈ Ioo (-b) b, a < χ y)
    (hodd : χ' (-y) = -χ' y) (hy : y ∈ Ioo (-b) b) :
    curvedPlusDensity a b χ χ' (conj w) (-y) =
      -conj (curvedPlusDensity a b χ χ' w y) := by
  unfold curvedPlusDensity
  rw [sourcePoint_conj hχ ⟨hy.1.le,hy.2.le⟩,plusTrace_conj_height hb hχ hpos hy,hodd]
  simp only [map_mul,map_inv₀,map_sub,map_add,Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_neg]
  ring

private theorem reflected_weightedNumerator
    {a b y : ℝ} {χ χ' : ℝ → ℝ} {g : ℂ → ℂ} (hb : 0 < b)
    (hχ : ∀ y ∈ Icc (-b) b, χ (-y) = χ y)
    (hpos : ∀ y ∈ Ioo (-b) b, a < χ y)
    (hodd : χ' (-y) = -χ' y) (hy : y ∈ Ioo (-b) b)
    (hg : g (conj (cartPoint (χ y) y)) = conj (g (cartPoint (χ y) y))) :
    szegoWeightedNumerator a b χ χ' g (-y) =
      -conj (szegoWeightedNumerator a b χ χ' g y) := by
  unfold szegoWeightedNumerator curvedCauchyNumerator
  rw [sourcePoint_conj hχ ⟨hy.1.le,hy.2.le⟩,hg,plusTrace_conj_height hb hχ hpos hy,hodd]
  simp only [map_mul,map_inv₀,map_add,Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_neg]
  ring

/-- Substitution y↦−y in the upward parametrization swaps source
points and contributes the sign already present in the reflected
density. Restricting to the interior avoids artificial endpoint values. -/
private theorem intervalIntegral_reflected_conj {b : ℝ} (hb : 0 ≤ b) {F G : ℝ → ℂ}
    (h : ∀ y ∈ Ioo (-b) b, F (-y) = -conj (G y)) :
    (∫ y in (-b)..b, F y) = -conj (∫ y in (-b)..b, G y) := by
  have H : (∫ y in (-b)..b, F (-y)) = ∫ y in (-b)..b, F y := by
    rw [intervalIntegral.integral_comp_neg,neg_neg]
  rw [← H]
  calc
    _ = ∫ y in (-b)..b, -conj (G y) :=
      intervalIntegral.integral_congr_Ioo_of_le (by linarith) h
    _ = _ := by
      rw [intervalIntegral.integral_neg]
      exact congrArg Neg.neg (Complex.conjLIE.toLinearIsometry.intervalIntegral_comp_comm G)

private theorem cauchyNormalizer_conj :
    conj ((2:ℂ)*(Real.pi:ℂ)*I) = -((2:ℂ)*(Real.pi:ℂ)*I) := by
  simp [Complex.conj_ofNat]

/-- The actual Szegő exponent respects Schwarz reflection. The
conjugation sign of 2πi cancels the reflected numerator sign. -/
theorem szegoExponent_conj {a b : ℝ} {χ χ' : ℝ → ℝ} {g : ℂ → ℂ} {w : ℂ}
    (hb : 0 < b) (hχ : ∀ y ∈ Icc (-b) b, χ (-y) = χ y)
    (hpos : ∀ y ∈ Ioo (-b) b, a < χ y)
    (hodd : ∀ y ∈ Ioo (-b) b, χ' (-y) = -χ' y)
    (hg : ∀ y ∈ Ioo (-b) b,
      g (conj (cartPoint (χ y) y)) = conj (g (cartPoint (χ y) y)))
    (hA : w ≠ cartPoint a b) (hB : w ≠ cartPoint a (-b)) :
    szegoExponent a b χ χ' g (conj w) = conj (szegoExponent a b χ χ' g w) := by
  let F (z : ℂ) (y : ℝ) := g (cartPoint (χ y) y)*curvedPlusDensity a b χ χ' z y
  have E : (∫ y in (-b)..b, F (conj w) y) = -conj (∫ y in (-b)..b, F w y) := by
    apply intervalIntegral_reflected_conj hb.le
    intro y hy
    rw [show F (conj w) (-y) =
      g (cartPoint (χ (-y)) (-y))*curvedPlusDensity a b χ χ' (conj w) (-y) from rfl,
      sourcePoint_conj hχ ⟨hy.1.le,hy.2.le⟩, hg _ hy,
      reflected_curvedPlusDensity hb hχ hpos (hodd _ hy) hy]
    simp [F]
  unfold szegoExponent
  rw [curvedRoot_conj hχ hA hB]
  change conj (curvedRoot a b χ w)*((∫ y in (-b)..b, F (conj w) y)/(2*(Real.pi:ℂ)*I)) =
    conj (curvedRoot a b χ w*((∫ y in (-b)..b, F w y)/(2*(Real.pi:ℂ)*I)))
  rw [E,map_mul,map_div₀,cauchyNormalizer_conj,div_neg,neg_div]

/-- The defining normalization exponent at infinity is real. This
uses the actual minus sign in its definition. -/
theorem szegoExponentInfinity_conj_eq {a b : ℝ} {χ χ' : ℝ → ℝ} {g : ℂ → ℂ}
    (hb : 0 < b) (hχ : ∀ y ∈ Icc (-b) b, χ (-y) = χ y)
    (hpos : ∀ y ∈ Ioo (-b) b, a < χ y)
    (hodd : ∀ y ∈ Ioo (-b) b, χ' (-y) = -χ' y)
    (hg : ∀ y ∈ Ioo (-b) b,
      g (conj (cartPoint (χ y) y)) = conj (g (cartPoint (χ y) y))) :
    conj (szegoExponentInfinity a b χ χ' g) = szegoExponentInfinity a b χ χ' g := by
  let F := szegoWeightedNumerator a b χ χ' g
  have H : (∫ y in (-b)..b, F y) = -conj (∫ y in (-b)..b, F y) :=
    intervalIntegral_reflected_conj hb.le (fun _ hy =>
      reflected_weightedNumerator hb hχ hpos (hodd _ hy) hy (hg _ hy))
  unfold szegoExponentInfinity
  change conj (-(∫ y in (-b)..b, F y)/(2*(Real.pi:ℂ)*I)) =
    -(∫ y in (-b)..b, F y)/(2*(Real.pi:ℂ)*I)
  have H' : conj (∫ y in (-b)..b, F y) = -(∫ y in (-b)..b, F y) := by
    simpa only [neg_neg] using (congrArg Neg.neg H).symm
  rw [map_div₀,map_neg,cauchyNormalizer_conj,div_neg,neg_div,neg_neg,H']

theorem szegoInfinity_positive_real {a b : ℝ} {χ χ' : ℝ → ℝ} {g : ℂ → ℂ}
    (hb : 0 < b) (hχ : ∀ y ∈ Icc (-b) b, χ (-y) = χ y)
    (hpos : ∀ y ∈ Ioo (-b) b, a < χ y)
    (hodd : ∀ y ∈ Ioo (-b) b, χ' (-y) = -χ' y)
    (hg : ∀ y ∈ Ioo (-b) b,
      g (conj (cartPoint (χ y) y)) = conj (g (cartPoint (χ y) y))) :
    ∃ r : ℝ, 0 < r ∧ szegoInfinity a b χ χ' g = (r:ℂ) := by
  let z := szegoExponentInfinity a b χ χ' g
  have H : conj z = z := szegoExponentInfinity_conj_eq hb hχ hpos hodd hg
  have H₀ : z.im = 0 := by
    have H' := congrArg Complex.im H
    rw [Complex.conj_im] at H'
    linarith only [H']
  have Hz : z = (z.re:ℂ) := by
    apply Complex.ext
    · simp
    · simp [H₀]
  refine ⟨Real.exp z.re,Real.exp_pos _,?_⟩
  change Complex.exp z = _
  calc
    _ = Complex.exp (z.re:ℂ) := congrArg Complex.exp Hz
    _ = _ := (Complex.ofReal_exp _).symm

/-- The basis change in N₀ swaps the diagonal entries on conjugation;
there is no extra σ₃ gauge with the restored physical labels. -/
theorem outer0_inv_conj (z : ℂ) :
    outer0 ((conj z)⁻¹) = (outer0 z).map conj := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [outer0,outerBasis,outerBasisInv,gaugeInv,Complex.conj_I,Complex.conj_ofNat] <;> ring_nf

private theorem gaugeInv_entryConj (z : ℂ) :
    (gaugeInv z).map conj = gaugeInv (conj z) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gaugeInv]

private theorem gauge_entryConj (z : ℂ) :
    (JumpAlgebra.gauge z).map conj = JumpAlgebra.gauge (conj z) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [JumpAlgebra.gauge]

theorem outerModel_entryConj (dinf z d : ℂ) :
    outerModel (conj dinf) ((conj z)⁻¹) (conj d) = (outerModel dinf z d).map conj := by
  unfold outerModel
  rw [Matrix.map_mul (f:=conj),Matrix.map_mul (f:=conj),gaugeInv_entryConj,gauge_entryConj,
    outer0_inv_conj]

/-- The actual outer model at an off-cut reflected point. No
same-point or cross-bank identification is asserted. -/
def reflectedOuterModelData (a b : ℝ) (χ χ' : ℝ → ℝ) (g : ℂ → ℂ) (w : ℂ) : Mat2 :=
  outerModel (szegoInfinity a b χ χ' g) (curvedGamma a b χ w) (szegoFunction a b χ χ' g w)

theorem outerModel_at_conj {a b : ℝ} {χ χ' : ℝ → ℝ} {g : ℂ → ℂ} {w : ℂ}
    (hb : 0 < b) (hχ : ∀ y ∈ Icc (-b) b, χ (-y) = χ y)
    (hpos : ∀ y ∈ Ioo (-b) b, a < χ y)
    (hD : ∀ y ∈ Ioo (-b) b, HasDerivAt χ (χ' y) y)
    (hg : ∀ y ∈ Ioo (-b) b,
      g (conj (cartPoint (χ y) y)) = conj (g (cartPoint (χ y) y)))
    (hA : w ≠ cartPoint a b) (hB : w ≠ cartPoint a (-b)) :
    reflectedOuterModelData a b χ χ' g (conj w) =
      (reflectedOuterModelData a b χ χ' g w).map conj := by
  have hodd : ∀ y ∈ Ioo (-b) b, χ' (-y) = -χ' y :=
    fun _ hy => derivative_odd_of_even_height hχ hD hy
  have hInf : conj (szegoInfinity a b χ χ' g) = szegoInfinity a b χ χ' g := by
    unfold szegoInfinity
    rw [← Complex.exp_conj,szegoExponentInfinity_conj_eq hb hχ hpos hodd hg]
  have hw : szegoFunction a b χ χ' g (conj w) = conj (szegoFunction a b χ χ' g w) := by
    unfold szegoFunction
    rw [szegoExponent_conj hb hχ hpos hodd hg hA hB,Complex.exp_conj]
  unfold reflectedOuterModelData
  rw [curvedGamma_conj_eq_inv_conj hχ,hw,← outerModel_entryConj,hInf]

/-- The manuscript chooses the lower parametrix by entrywise reflection
of the upper one after restoring the upward orientation. -/
def lowerParametrixReflection (P : ℂ → Mat2) (w : ℂ) : Mat2 := (P (conj w)).map conj

theorem lowerParametrixReflection_at_conj (P : ℂ → Mat2) (w : ℂ) :
    lowerParametrixReflection P (conj w) = (P w).map conj := by
  unfold lowerParametrixReflection
  rw [Complex.conj_conj]

/-- Reflection transports the upper exit correction using conjugation
of its scalar coefficient. The matching lemma in C can therefore use
plain entrywise conjugation as soon as the physical coefficient is
identified (including any integer phase period). -/
theorem lowerParametrixReflection_upper_correction
    (P : ℂ → Mat2) (F : ℂ → ℂ) (inside : ℂ → Bool) (w : ℂ) :
    lowerParametrixReflection (fun z => if inside z then P z*upper (F z) else P z) (conj w) =
      if inside w then (P w).map conj*upper (conj (F w)) else (P w).map conj := by
  rw [lowerParametrixReflection_at_conj]
  by_cases h : inside w = true
  · rw [ite_eq_left h,ite_eq_left h,Matrix.map_mul (f:=conj)]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [upper]
  · rw [ite_eq_right h,ite_eq_right h]

open Nuttall.DeficitI.OuterLog
open Nuttall.DeficitI.OuterWeight
open Nuttall.DeficitI.RightStripGlobalGraphRegular

private theorem arg_ne_pi_of_normClose {z : ℂ} (hz : ‖z-1‖ ≤ 1/2) :
    z.arg ≠ Real.pi := by
  have H := Complex.re_le_norm (1-z)
  rw [Complex.sub_re,Complex.one_re,norm_sub_rev] at H
  exact (Complex.arg_lt_pi_iff.mpr (Or.inl (by linarith only [H,hz]))).ne

private theorem gammaRatio_conj_of_re_pos {v : ℂ} (hv : 0 < v.re) :
    gammaRatio (conj v) = conj (gammaRatio v) := by
  have harg : v.arg ≠ Real.pi := (Complex.arg_lt_pi_iff.mpr (Or.inl hv.le)).ne
  have he :
      (conj v+((5/4:ℝ):ℂ)-1/2)*Complex.log (conj v)-conj v =
        conj ((v+((5/4:ℝ):ℂ)-1/2)*Complex.log v-v) := by
    simp [Complex.log_conj _ harg,Complex.conj_ofNat]
  unfold gammaRatio
  rw [he,Complex.exp_conj]
  simp [← Complex.Gamma_conj,Complex.conj_ofNat]

/-- The actual full-theta logarithmic prefactor satisfies Schwarz
reflection wherever its existing right Mellin guard holds. Each
correction Log is treated on its own branch near 1. -/
theorem weightLog_conj_of_scaled_clearance {d : ℝ} {w : ℂ}
    (hd : 0 < d) (hw : 128 ≤ d*w.re) :
    weightLog d (conj w) = conj (weightLog d w) := by
  have hRe : 0 < w.re := by
    by_contra! H
    exact (by norm_num : ¬ (128:ℝ) ≤ 0) (hw.trans (mul_nonpos_of_nonneg_of_nonpos hd.le H))
  have harg : w.arg ≠ Real.pi := (Complex.arg_lt_pi_iff.mpr (Or.inl hRe.le)).ne
  obtain ⟨_,hr,hz,hg⟩ := physical_factor_data hd hw
  have Hr : ratFactor d (conj w) = conj (ratFactor d w) := by simp [ratFactor]
  have Hz : zetaFactor d (conj w) = conj (zetaFactor d w) := by
    simp [zetaFactor,← riemannZeta_conj,Complex.conj_ofNat]
  have Hg : gammaFactor d (conj w) = conj (gammaFactor d w) := by
    have H : ((d:ℂ)*(conj w))/4 = conj (((d:ℂ)*w)/4) := by simp [Complex.conj_ofNat]
    have Hv : 0 < (((d:ℂ)*w)/4).re := by
      rw [show (4:ℂ)=((4:ℝ):ℂ) by norm_num,Complex.div_ofReal_re,Complex.mul_re]
      simp only [Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
      positivity
    simpa only [gammaFactor,H] using gammaRatio_conj_of_re_pos Hv
  unfold weightLog correctionLog
  rw [Hr,Hz,Hg,Complex.log_conj _ harg,Complex.log_conj _ (arg_ne_pi_of_normClose hr),
    Complex.log_conj _ (arg_ne_pi_of_normClose hz),Complex.log_conj _ (arg_ne_pi_of_normClose hg)]
  simp [Complex.conj_ofNat]

/-- Actual outer hNl for the C circle transfer, at the reflected
physical point. The source branch is fixed by the given Mellin
clearance; no off-tube value of g is used in the scalar integral. -/
theorem actualPhysicalOuterModel_at_conj {C E X d : ℝ} (hE : 0 ≤ E)
    (hX : RightAnchor C E X) {p : PhaseParameterVector} (hp : p ∈ saddleParamDomain C E)
    (hd : 0 < d) (hda : 128 ≤ d*(p 0)) {w : ℂ} :
    let χ := closedZeroCoordinate (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) X
    w ∉ curvedCut (p 1) χ →
    reflectedOuterModelData (p 0) (p 1) χ (deriv χ) (weightLog d) (conj w) =
      (reflectedOuterModelData (p 0) (p 1) χ (deriv χ) (weightLog d) w).map conj := by
  intro χ hw
  obtain ⟨P,ha,_,_⟩ := saddleParamDomain_inputs hE hp
  have haX : p 0 < X := by linarith only [ha,hX.1,endpointRMax_pos C]
  have hPos (y : ℝ) (hy : y ∈ Ioo (-p 1) (p 1)) : p 0 < χ y := by
    rw [show χ y = _ from closedZeroCoordinate_eq_interior hy]
    exact (zeroCoordinate_spec P haX hy (hX.2 _ hp y ⟨hy.1.le,hy.2.le⟩)).1.1
  have hD (y : ℝ) (hy : y ∈ Ioo (-p 1) (p 1)) : HasDerivAt χ (deriv χ y) y :=
    (closedZeroCoordinate_analyticAt P haX (hX.2 _ hp) hy).differentiableAt.hasDerivAt
  have hA : w ≠ cartPoint (p 0) (p 1) := by
    intro he
    apply hw
    rw [he]
    change (cartPoint (p 0) (p 1)).im ∈ Icc (-p 1) (p 1) ∧
      (cartPoint (p 0) (p 1)).re = χ (cartPoint (p 0) (p 1)).im
    rw [cartPoint_re,cartPoint_im]
    exact ⟨⟨by linarith only [P.b_pos],le_rfl⟩,by
      symm
      simpa only [one_mul] using
        closedZeroCoordinate_tip (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) X 1 (Or.inl rfl)⟩
  have hB : w ≠ cartPoint (p 0) (-p 1) := by
    intro he
    apply hw
    rw [he]
    change (cartPoint (p 0) (-p 1)).im ∈ Icc (-p 1) (p 1) ∧
      (cartPoint (p 0) (-p 1)).re = χ (cartPoint (p 0) (-p 1)).im
    rw [cartPoint_re,cartPoint_im]
    exact ⟨⟨le_rfl,by linarith only [P.b_pos]⟩,by
      symm
      simpa only [neg_one_mul] using
        closedZeroCoordinate_tip (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) X (-1) (Or.inr rfl)⟩
  refine outerModel_at_conj P.b_pos (closedZeroCoordinate_even_height hE hX hp)
    hPos hD ?_ hA hB
  intro y hy
  apply weightLog_conj_of_scaled_clearance hd
  rw [cartPoint_re]
  exact hda.trans (mul_le_mul_of_nonneg_left (hPos y hy).le hd.le)

end
end Nuttall.DeficitI.OuterReflection
