import Nuttall.DeficitICauchyActualStoppedH
import Nuttall.DeficitIPhysicalVerticalY2LocalEnvelope
import Nuttall.DeficitIMellinActualExteriorFixedHAnalytic
import Nuttall.DeficitIPhysicalCurvedGOffCut

namespace Nuttall.DeficitI
open Complex Set Filter Metric MeasureTheory TruncatedDeformation CurvedRoot CurvedQuarterRoot
open PhysicalCutClearance SzegoLocalTubeBound OuterLog PhysicalPhaseAdapter LowerEndpointGraph
open HomogeneousRow LensCommonCollar
open scoped Topology Matrix
noncomputable section

set_option maxHeartbeats 2200000 in
/-- At any regular original exterior-ray point, true stopped H is
locally bounded off the original source. The ordinary selector is
the checked literal raw-none receipt, while the local Y₂ bound is
the exact two-bank physical Mellin one (including reflected lower
source). No artificial analyticity of Y₂ through the ray is used. -/
theorem actual_stopped_H_ambient_of_raw_none_on_regular_exterior_ray
    (E : Bool→CauchyLensEndpointAssemblyData) (Q : Scales) (F : Bool→ℂ→ℂ)
    {q p : ℕ} (hq : 0<q) (τ : ℝ) (hX : 0<Real.pi*Real.exp (4*τ)) (coef : Fin p→ℂ)
    {a b u h R lam dTube Xr Δ Kmax ρ M L η B G y : ℝ} {χ : ℝ→ℝ}
    {U V W : Set ℂ}
    (hρ : 0≤ρ) (hb : 0<b) (hu : 0<u)
    (HT : PhysicalCutTubeClearance a Δ Kmax dTube ρ M 128 (curvedCut b χ))
    (HS : SzegoLocalTubeData a b Xr L η B G χ (deriv χ) (weightLog dTube) U V W)
    (hχ : ContinuousOn χ (Icc (-b) b)) (hEnds : χ (-b)=a ∧ χ b=a)
    (hRight : ∀ s∈Ioo (-b) b, a<χ s)
    (hEven : ∀ s∈Ioo (-b) b, χ (-s)=χ s)
    (hDeriv : ∀ s∈Ioo (-b) b, HasDerivAt χ (deriv χ s) s)
    (hy : b<y ∨ y< -b) (ell : ℂ) (j : Fin 2) :
    let ε := (mellinW q (Real.pi*Real.exp (4*τ)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let w := cartPoint a y
    let H := d8ActualStoppedH E Q F q p a b u h R lam d ε ρ χ coef ell
    dTube=d → 128<d*a →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial coef)
      (scaledMellinWeight q τ d)) →
    H =ᶠ[𝓝 w] d8ActualMellinLipRawRow q p a b u h R lam d ε χ coef ell none →
    ∃ C ≥ 0, ∀ᶠ z in 𝓝 w, z∉range (physicalMomentPoint a b χ) → ‖(H z).ofLp j‖≤C := by
  intro ε d w H hdEq hda hg hLiteral
  have hqR : 0<(q:ℝ) := by exact_mod_cast hq
  have hd : 0<d := mul_pos (mul_pos (by norm_num) hqR) (inv_pos.mpr (mellinW_spec hq hX).1)
  have hwY : w.im=y := cartPoint_im _ _
  have hwCut : w∉curvedCut b χ := by
    intro hm
    have hh := hm.1
    rw [hwY] at hh
    rcases hy with h|h
    · exact (not_le_of_gt h) hh.2
    · exact (not_le_of_gt h) hh.1
  have hwIm : w.im≠0 := by
    rw [hwY]
    rcases hy with h|h
    · exact (hb.trans h).ne'
    · exact (h.trans (neg_lt_zero.mpr hb)).ne
  have HT' : PhysicalCutTubeClearance a Δ Kmax d ρ M 128 (curvedCut b χ) := hdEq ▸ HT
  have HS' : SzegoLocalTubeData a b Xr L η B G χ (deriv χ) (weightLog d) U V W := hdEq ▸ HS
  have hG := (actual_curvedG_and_phase_analytic_nonreal_off_cut
    (u:=u) (h:=h) (R:=R) (lam:=lam) (ε:=ε) hb hu hχ hEnds.1 hEnds.2 hRight hwCut hwIm).1
  have hN := actual_mellin_outerModelInv_entry_analyticAt_off_cut hd hρ HT' HS' hwCut
  let N := physicalMellinOuterModelInv a b d χ
  let g := fun z => (q:ℂ)*(localG u h R lam ε z (rootSheet a u z (curvedRoot a b χ z))-ell/2)
  let φ := fun z => LowerEndpointGraph.phaseWithRoot a u h R lam ε z (curvedRoot a b χ z)
  let Y := physicalHomogeneousY coef a b χ q τ d
  let P := kernelPolynomial coef
  let A := fun z => (P.eval z)*Complex.exp (-(g z))*N z 0 j
  let B' := fun z => Complex.exp (g z)*N z 1 j
  have hgc : ContinuousAt g w := continuousAt_const.mul (hG.continuousAt.sub continuousAt_const)
  have hng : ContinuousAt (fun z => -(g z)) w := by
    have hNeg : ContinuousAt (fun z : ℂ => -z) (g w) := continuous_neg.continuousAt
    exact hNeg.comp hgc
  have hA : ContinuousAt A w := (P.continuous.continuousAt.mul hng.cexp).mul (hN 0 j).continuousAt
  have hB : ContinuousAt B' w := hgc.cexp.mul (hN 1 j).continuousAt
  let CA := ‖A w‖+1
  let CB := ‖B' w‖+1
  have hAB : ∀ᶠ z in 𝓝 w, ‖A z‖≤CA :=
    (hA.norm.tendsto.eventually (Iio_mem_nhds (by dsimp only [CA]; linarith))).mono
      fun _ hz => le_of_lt hz
  have hBB : ∀ᶠ z in 𝓝 w, ‖B' z‖≤CB :=
    (hB.norm.tendsto.eventually (Iio_mem_nhds (by dsimp only [CB]; linarith))).mono
      fun _ hz => hz.le
  have hFar : ∀ᶠ z in 𝓝 w, z.im ∉ Ioo (-b) b := by
    have him : Tendsto Complex.im (𝓝 w) (𝓝 w.im) := Complex.continuous_im.continuousAt
    rcases hy with h|h
    · have hB : b<w.im := hwY.symm ▸ h
      exact (him.eventually (Ioi_mem_nhds hB)).mono (fun _ hz hh => (not_le_of_gt hz) hh.2.le)
    · have hB : w.im< -b := hwY.symm ▸ h
      exact (him.eventually (Iio_mem_nhds hB)).mono (fun _ hz hh => (not_le_of_gt hz) hh.1.le)
  have hY : ∃ CY : ℝ, ∀ᶠ z in 𝓝 w, z.re≠a → ‖Y z 1‖≤CY := by
    rcases hy with hy|hy
    · exact physical_upper_vertical_Y₂_local_envelope hq coef τ hX hb hχ hEnds hy hda hg
    · exact physical_lower_vertical_Y₂_local_envelope hq coef τ hX hb hχ hEnds hEven hDeriv hy hda hg
  obtain ⟨CY,hYC⟩ := hY
  refine ⟨CA+(max 0 CY)*CB,by dsimp only [CA,CB]; positivity,?_⟩
  filter_upwards [hLiteral,hAB,hBB,hFar,hYC] with z hEq ha hbb hzy hyb
  intro hz
  have hzRe : z.re≠a := by
    intro he
    apply hz
    refine ⟨z.im,?_⟩
    simp only [physicalMomentPoint,if_neg hzy]
    apply Complex.ext
    · rw [cartPoint_re,he]
    · exact cartPoint_im _ _
  have hS := actualMellin_lensRow_eq_rawYUSRow
    (u:=u) (h:=h) (R:=R) (lam:=lam) hq τ hX coef (fun y hy => (hRight y hy).le) hda.le none ell z
  have hXY : (H z).ofLp j = A z+Y z 1*B' z := by
    rw [hEq]
    change (physicalMellinLensRow none q p a b u h R lam d ε χ coef ell z ᵥ* N z) j=_
    rw [hS]
    simp only [Matrix.vecMul,dotProduct,Fin.sum_univ_two]
    have hEnt := physicalYUSRow_entries none q ell
      (localG u h R lam ε z (rootSheet a u z (curvedRoot a b χ z)))
      (Complex.exp (weightLog d z)) (φ z) (Y z 0) (Y z 1)
    rw [hEnt.1,hEnt.2]
    simp only [physicalSLensCoefficient,mul_zero,add_zero,A,B',g,Y,P,physicalHomogeneousY_first]
    ring
  rw [hXY]
  calc
    ‖A z+Y z 1*B' z‖ ≤ ‖A z‖+‖Y z 1*B' z‖ := norm_add_le _ _
    _ = ‖A z‖+‖Y z 1‖*‖B' z‖ :=
      congrArg (fun x : ℝ => ‖A z‖+x) (Complex.norm_mul (Y z 1) (B' z))
    _ ≤ _ := add_le_add ha (mul_le_mul ((hyb hzRe).trans (le_max_right _ _)) hbb
      (norm_nonneg _) (le_max_left _ _))

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_stopped_H_ambient_of_raw_none_on_regular_exterior_ray
