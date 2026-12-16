import Nuttall.DeficitIIFirstModeD9Y2NontipEnvelope
import Nuttall.DeficitIIFirstModeNonrealScalarEnvelope
import Nuttall.DeficitIIFirstModeExteriorAnalytic

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Nuttall.DeficitI TruncatedDeformation
open CurvedRoot LensCommonCollar LowerEndpointGraph SzegoLocalTubeBound HomogeneousRow PhysicalPhaseAdapter
open scoped Topology Matrix
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

/-- All three exact lens-row labels admit a single ambient coefficient
bound on a nonreal endpoint circle point, including old-source contacts.
The normalized gauge is controlled on both algebraic sheets. -/
theorem firstMode_fixed_lens_rows_local_caps_of_physical_Y2
    {q p : ℕ} {a b u h R lam d ε : ℝ} {χ χ₂ : ℝ → ℝ} (c : Fin p → ℂ) (ell : ℂ)
    (hb : 0<b) (hu : 0<u) (hd : 0<d)
    (hχ : ContinuousOn χ (Icc (-b) b)) (hEnds : χ (-b)=a ∧ χ b=a)
    (hRight : ∀ y∈Ioo (-b) b, a<χ y)
    (hDX : ∀ y∈Ioo (-b) b, HasDerivAt χ (deriv χ y) y)
    (hDC : ContinuousOn (deriv χ) (Ioo (-b) b))
    (hD₂ : ∀ y∈Ioo (-b) b, HasDerivAt (deriv χ) (χ₂ y) y)
    (hI : Integrable (firstModeSourceDensity q p a b d ε χ c))
    {w₀ : ℂ} (hDom : w₀∈firstModeLogDomain d) (hIm : w₀.im≠0)
    (hA : w₀≠cartPoint a b) (hB : w₀≠cartPoint a (-b)) :
    ∃ B ≥ 0, ∀ᶠ z in 𝓝 w₀, z∉range (physicalMomentPoint a b χ) →
      ∀ tag : Option Bool,
        ‖firstModeLensRow tag q p a b u h R lam d ε χ c ell z 0‖+
        ‖firstModeLensRow tag q p a b u h R lam d ε χ c ell z 1‖ ≤ B := by
  let f := firstModePrefactor d
  let P := (kernelPolynomial c).eval
  let Y := firstModeY₂ q p a b d ε χ c
  let E := physicalMellinOuterExponential a b u h R lam ε (q:ℝ) χ ell
  let φ := fun z => phaseWithRoot a u h R lam ε z (curvedRoot a b χ z)
  obtain ⟨A,hAn,hY⟩ :=
    firstModeY₂_local_envelope_off_source_at_nontip c hb hd hχ hEnds hRight hDX hDC hD₂ hI hDom.1 hA hB
  obtain ⟨Am,Ap,R₀,Φ,hG⟩ :=
    firstMode_regular_disk_nonreal_scalar_caps (h:=h) (R:=R) (lam:=lam) (ε:=ε) (χ:=χ)
      q ell w₀ hu hb hIm hA hB
  have hf : ContinuousAt (fun z => (f z)⁻¹) w₀ := by
    have hne : firstModePrefactor d w₀≠0 := by
      rw [←exp_firstModeLog hDom]
      exact Complex.exp_ne_zero _
    exact ((firstModePrefactor_analyticAt_B18 hd hDom.1).inv hne).continuousAt
  have hp : Continuous P := (kernelPolynomial c).continuous
  let F := ‖(f w₀)⁻¹‖+1
  let Q := ‖P w₀‖+1
  let W := F * Real.exp (‖(q:ℂ)‖*max Φ 0)
  let T := A*max Ap 0
  let B := Q*max Am 0+T*W+T
  have hF : ∀ᶠ z in 𝓝 w₀, ‖(f z)⁻¹‖ ≤ F :=
    (hf.norm.eventually (Iio_mem_nhds (by dsimp only [F]; linarith))).mono
      (fun _ hz => hz.le)
  have hP : ∀ᶠ z in 𝓝 w₀, ‖P z‖ ≤ Q :=
    (hp.continuousAt.norm.eventually (Iio_mem_nhds (by dsimp only [Q]; linarith))).mono
      (fun _ hz => hz.le)
  have hBn : 0 ≤ B := by dsimp [B,T,W,Q,F]; positivity
  refine ⟨B,hBn,?_⟩
  filter_upwards [hY,hG,hF,hP] with z hzY hzG hzF hzP hzOff tag
  have hSc := hzG false
  have hE : ‖E z‖ ≤ max Ap 0 := by
    apply le_trans _ (le_max_left Ap 0)
    simpa only [E,physicalMellinOuterExponential,Complex.ofReal_natCast,rootSheet,if_false,Bool.false_eq_true] using hSc.2.1
  have hEi : ‖(E z)⁻¹‖ ≤ max Am 0 := by
    apply le_trans _ (le_max_left Am 0)
    simpa only [E,physicalMellinOuterExponential,Complex.ofReal_natCast,rootSheet,if_false,Bool.false_eq_true,Complex.exp_neg] using hSc.1
  have hφ : ‖φ z‖ ≤ max Φ 0 := by
    apply le_trans _ (le_max_left Φ 0)
    simpa only [φ,if_false,Bool.false_eq_true] using hSc.2.2.2
  have hT : ‖Y z*E z‖ ≤ T := by
    rw [norm_mul]
    exact mul_le_mul (hzY hzOff) hE (norm_nonneg _) hAn
  have hW : ‖physicalSLensCoefficient tag q (f z) (φ z)‖ ≤ W := by
    have hEn : ‖Complex.exp (-((q:ℂ)*φ z))‖  ≤  Real.exp (‖(q:ℂ)‖*max Φ 0) := by
      rw [Complex.norm_exp]
      apply Real.exp_le_exp.mpr
      calc
        _  ≤  ‖-((q:ℂ)*φ z)‖ := (le_abs_self _).trans (Complex.abs_re_le_norm _)
        _ = ‖(q:ℂ)‖*‖φ z‖ := by rw [norm_neg,norm_mul]
        _  ≤  _ := mul_le_mul_of_nonneg_left hφ (norm_nonneg _)
    have hβ : ‖(f z)⁻¹*Complex.exp (-((q:ℂ)*φ z))‖ ≤ W := by
      rw [norm_mul]
      exact mul_le_mul hzF hEn (norm_nonneg _) (by dsimp [F]; positivity)
    cases tag with
    | none => simpa [physicalSLensCoefficient] using (show 0 ≤ W from by dsimp [W,F]; positivity)
    | some side => cases side <;> simpa [physicalSLensCoefficient] using hβ
  have h₀ : ‖P z/E z‖ ≤ Q*max Am 0 := by
    rw [div_eq_mul_inv,norm_mul]
    exact mul_le_mul hzP hEi (norm_nonneg _) (by dsimp [Q]; positivity)
  change ‖P z/E z+Y z*E z*physicalSLensCoefficient tag q (f z) (φ z)‖+‖Y z*E z‖ ≤ B
  calc
    _  ≤  (‖P z/E z‖+‖Y z*E z*physicalSLensCoefficient tag q (f z) (φ z)‖)+‖Y z*E z‖ :=
      add_le_add (norm_add_le _ _) le_rfl
    _  ≤  B := by
      rw [norm_mul]
      exact add_le_add (add_le_add h₀ (mul_le_mul hT hW (norm_nonneg _) (by dsimp [T]; positivity))) hT

end
end Nuttall.DeficitII
