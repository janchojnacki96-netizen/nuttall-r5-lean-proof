import Nuttall.DeficitIIFirstModeStoppedRow
import Nuttall.DeficitIIFirstModeRegularDiskScalarCaps
import Nuttall.DeficitIPhysicalYUSTipRow

namespace Nuttall.DeficitII
open Complex Set Filter Nuttall.DeficitI TruncatedDeformation HomogeneousRow
open PhysicalPhaseAdapter CurvedRoot LowerEndpointGraph OuterLog OuterWeight
open scoped Topology Matrix
noncomputable section

/-- The actual first-mode lens normalization is the shared algebraic
Y–U–S identity with the actual first-mode source and prefactor. -/
theorem firstMode_lensRow_eq_YUSRow
    (region : Option Bool) (q p : ℕ) (a b u h R lam d ε : ℝ)
    (χ : ℝ → ℝ) (c : Fin p → ℂ) (ell w : ℂ) :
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
  let Y₁ := (kernelPolynomial c).eval w
  let Y₂ := firstModeY₂ q p a b d ε χ c w
  have hE : E=Complex.exp g := by
    unfold E physicalMellinOuterExponential g G rootSheet
    simp only [Complex.ofReal_natCast]
  have hU₁ : U.1=Y₁*Complex.exp (-g) := by
    change Y₁/E=_
    rw [hE,Complex.exp_neg,div_eq_mul_inv]
  have hU₂ : U.2=Y₂*Complex.exp g := by
    change Y₂*E=_
    rw [hE]
  obtain ⟨hS₁,hS₂⟩ := physicalYUSRow_entries region q ell G f φ Y₁ Y₂
  funext i
  fin_cases i
  · change U.1+U.2*α=physicalYUSRow region q ell G f φ Y₁ Y₂ 0
    rw [hU₁,hU₂]
    exact hS₁.symm
  · change U.2=physicalYUSRow region q ell G f φ Y₁ Y₂ 1
    rw [hU₂]
    exact hS₂.symm

/-- Common bound for all three actual lens tags. Neither continuity
of the lens tag nor equality of the source banks is needed. -/
theorem firstMode_lensRow_local_cap_of_source
    (q p : ℕ) {a b u h R lam d ε : ℝ} {χ : ℝ → ℝ}
    (c : Fin p → ℂ) (ell w₀ : ℂ)
    (hu : 0 < u) (hb : 0 < b) (hd : 0 < d)
    (hIm : w₀.im ≠ 0) (hA : w₀ ≠ cartPoint a b) (hB : w₀ ≠ cartPoint a (-b))
    (hClear : 128 < d*w₀.re) (hLog : w₀ ∈ firstModeLogDomain d)
    (hY : ∃ J : ℝ, ∀ᶠ w in 𝓝 w₀, w ∉ range (physicalMomentPoint a b χ) →
      ‖firstModeY₂ q p a b d ε χ c w‖ ≤ J) :
    ∃ B : ℝ, ∀ᶠ w in 𝓝 w₀, w ∉ range (physicalMomentPoint a b χ) →
      ∀ tag : Option Bool,
        let S := firstModeLensRow tag q p a b u h R lam d ε χ c ell w
        ‖S 0‖+‖S 1‖ ≤ B := by
  obtain ⟨J,hJ⟩ := hY
  obtain ⟨Am,Ap,R₀, Φ,hCaps⟩ :=
    firstMode_regular_disk_scalar_caps (h:=h) (R:=R) (lam:=lam) (ε:=ε) (χ:=χ)
      q ell w₀ hu hb hd hIm hA hB hClear
  let Y₁ := fun w => (kernelPolynomial c).eval w
  let P := ‖Y₁ w₀‖+1
  have hPoly : ContinuousAt (fun w => ‖Y₁ w‖) w₀ :=
    ((Polynomial.continuous (kernelPolynomial c)).continuousAt).norm
  have hYP : ∀ᶠ w in 𝓝 w₀, ‖Y₁ w‖ < P :=
    hPoly.eventually (Iio_mem_nhds (by dsimp only [P]; linarith))
  let C := ‖firstModeLog d w₀‖+1
  have hLogA := firstModeLog_analyticOnNhd hd w₀ hLog
  have hLA : ∀ᶠ w in 𝓝 w₀, ‖firstModeLog d w‖ < C :=
    hLogA.continuousAt.norm.eventually (Iio_mem_nhds (by dsimp only [C]; linarith))
  have hDom : ∀ᶠ w in 𝓝 w₀, w ∈ firstModeLogDomain d := by
    obtain ⟨hS,hR,hG⟩ := hLog
    obtain ⟨hRat,hGam⟩ := firstMode_factors_analyticAt hd hS
    have eS : ∀ᶠ w in 𝓝 w₀, w ∈ slitPlane := Complex.isOpen_slitPlane.mem_nhds hS
    have eR : ∀ᶠ w in 𝓝 w₀, ratFactor d w ∈ slitPlane :=
      hRat.continuousAt.tendsto.eventually (Complex.isOpen_slitPlane.mem_nhds hR)
    have eG : ∀ᶠ w in 𝓝 w₀, gammaFactor d w ∈ slitPlane :=
      hGam.continuousAt.tendsto.eventually (Complex.isOpen_slitPlane.mem_nhds hG)
    filter_upwards [eS,eR,eG] with w hw hr hg
    exact ⟨hw,hr,hg⟩
  let D := Real.exp C * Real.exp ((q:ℝ)*Φ)
  refine ⟨P*Am+J*Ap*(D+1),?_⟩
  filter_upwards [hJ,hYP,hCaps,hLA,hDom] with w hwJ hwP hwC hwL hwD
  intro hoff tag S
  obtain ⟨hAm,hAp,_,hΦ⟩ := hwC false
  let φ := phaseWithRoot a u h R lam ε w (curvedRoot a b χ w)
  have hF : ‖(firstModePrefactor d w)⁻¹‖ ≤ Real.exp C := by
    rw [← exp_firstModeLog hwD,← Complex.exp_neg,Complex.norm_exp]
    exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (by simpa only [norm_neg] using hwL.le))
  have hX : ‖Complex.exp (-((q:ℂ)*φ))‖ ≤ Real.exp ((q:ℝ)*Φ) := by
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (by
      rw [norm_neg,norm_mul,Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left hΦ (by positivity)))
  have hD : ‖(firstModePrefactor d w)⁻¹ * Complex.exp (-((q:ℂ)*φ))‖ ≤ D := by
    rw [norm_mul]
    exact mul_le_mul hF hX (norm_nonneg _) (Real.exp_pos _).le
  have hS : S = _ :=
    firstMode_lensRow_eq_YUSRow tag q p a b u h R lam d ε χ c ell w
  rw [hS]
  exact physicalYUSRow_norm_sum_le hwP.le (hwJ hoff) hAm hAp hD

end
end Nuttall.DeficitII
