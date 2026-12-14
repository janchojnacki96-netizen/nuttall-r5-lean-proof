import Nuttall.DeficitIIFirstModeShortVerticalBanks
import Nuttall.DeficitIIFirstModeTipFactorBounds
import Nuttall.DeficitIIFirstModeExteriorAnalytic
import Nuttall.DeficitIPhysicalCurvedGOffCut

namespace Nuttall.DeficitII
open Nuttall.DeficitI
open Complex Set Filter Metric MeasureTheory TruncatedDeformation CurvedRoot CurvedQuarterRoot
open PhysicalCutClearance SzegoLocalTubeBound OuterLog PhysicalPhaseAdapter LowerEndpointGraph
open HomogeneousRow LensCommonCollar
open scoped Topology Matrix
noncomputable section

set_option maxHeartbeats 2200000 in
/-- Local majorant at an actual original exterior ray. The literal
first-mode source has two ordinary bank limits (B49), and the other
factors are continuous at the same nonreal point. No extension of the
Cauchy transform through its source is assumed. -/
theorem firstMode_stopped_H_ambient_at_regular_exterior_ray
    (stop : D10ActualStoppedContour)
    {q p : ℕ} (coef : Fin p→ℂ)
    {a b u h R lam d ε Xr ρ L η B G y : ℝ} {χ : ℝ→ℝ}
    {U V W : Set ℂ}
    (hu : 0<u) (hd : 0<d)
    (HS : SzegoLocalTubeData a b Xr L η B G χ (deriv χ) (firstModeLog d) U V W)
    (hy : b<y ∨ y< -b) (ell : ℂ) (j : Fin 2) :
    let w := cartPoint a y
    let H := firstModeStoppedH stop q p a b u h R lam d ε ρ χ coef ell
    Integrable (firstModeSourceDensity q p a b d ε χ coef) →
    H =ᶠ[𝓝 w] firstModeLipRawRow q p a b u h R lam d ε χ coef ell none →
    ∃ C ≥ 0, ∀ᶠ z in 𝓝 w, z∉range (physicalMomentPoint a b χ) → ‖(H z).ofLp j‖≤C := by
  intro w H hg hLiteral
  have hb := HS.graph.height_pos
  have hχ := HS.graph.graph_cont
  have hEnds := And.intro HS.graph.left_end HS.graph.right_end
  have hRight : ∀ s∈Ioo (-b) b, a<χ s := fun s hs => (HS.graph.graph_value s hs).1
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
  have hG := (actual_curvedG_and_phase_analytic_nonreal_off_cut
    (u:=u) (h:=h) (R:=R) (lam:=lam) (ε:=ε) hb hu hχ hEnds.1 hEnds.2 hRight hwCut hwIm).1
  have hN := firstModeOuterModelInv_analyticAt_signed HS hwCut
  let N := firstModeOuterModelInv a b d χ
  let g := fun z => (q:ℂ)*(localG u h R lam ε z (rootSheet a u z (curvedRoot a b χ z))-ell/2)
  let φ := fun z => LowerEndpointGraph.phaseWithRoot a u h R lam ε z (curvedRoot a b χ z)
  let Y := firstModeY₂ q p a b d ε χ coef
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
  obtain ⟨side,t,ht,hside⟩ : ∃ (side : Bool) (t : ℝ), 0<t ∧ y=(if side then b+t else -b-t) := by
    rcases hy with h|h
    · exact ⟨true,y-b,by linarith only [h],by simp <;> ring⟩
    · exact ⟨false,-b-y,by linarith only [h],by simp <;> ring⟩
  have hBanks := firstMode_vertical_Y₂_ordinary_banks
    (q:=q) (t:=t) coef side hb hd ht hχ hEnds hg
  have hW : w=cartPoint a (if side then b+t else -b-t) := by dsimp [w]; rw [hside]
  obtain ⟨YW,YE,hYW,hYE,_⟩ := hBanks
  have hYW' : Tendsto Y (𝓝[{z : ℂ | z.re<a}] w) (𝓝 YW) := by rw [hW]; exact hYW
  have hYE' : Tendsto Y (𝓝[{z : ℂ | a<z.re}] w) (𝓝 YE) := by rw [hW]; exact hYE
  have hWB : ∀ᶠ z in 𝓝 w, z.re<a → ‖Y z‖≤‖YW‖+1 := by
    apply eventually_nhdsWithin_iff.mp
    exact (hYW'.norm.eventually (Iio_mem_nhds (by linarith))).mono
      (fun z hz => le_of_lt hz)
  have hEB : ∀ᶠ z in 𝓝 w, a<z.re → ‖Y z‖≤‖YE‖+1 := by
    apply eventually_nhdsWithin_iff.mp
    exact (hYE'.norm.eventually (Iio_mem_nhds (by linarith))).mono
      (fun z hz => le_of_lt hz)
  have hY : ∃ CY : ℝ, ∀ᶠ z in 𝓝 w, z.re≠a → ‖Y z‖≤CY := by
    refine ⟨max (‖YW‖+1) (‖YE‖+1),?_⟩
    filter_upwards [hWB,hEB] with z hLeft hRight
    intro hz
    rcases lt_or_gt_of_ne hz with hl|hr
    · exact (hLeft hl).trans (le_max_left _ _)
    · exact (hRight hr).trans (le_max_right _ _)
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
  have hS := firstMode_lensRow_eq_tipYUS none q p a b u h R lam d ε χ coef ell z
  have hXY : (H z).ofLp j = A z+Y z*B' z := by
    rw [hEq]
    change (firstModeLensRow none q p a b u h R lam d ε χ coef ell z ᵥ* N z) j=_
    rw [hS]
    simp only [Matrix.vecMul_apply_eq_sum,Fin.sum_univ_two]
    have hEnt := physicalYUSRow_entries none q ell
      (localG u h R lam ε z (rootSheet a u z (curvedRoot a b χ z)))
      (firstModePrefactor d z) (φ z) (P.eval z) (Y z)
    rw [hEnt.1,hEnt.2]
    simp only [physicalSLensCoefficient,mul_zero,add_zero,A,B',g,Y,P]
    ring
  rw [hXY]
  calc
    ‖A z+Y z*B' z‖ ≤ ‖A z‖+‖Y z*B' z‖ := norm_add_le _ _
    _ = ‖A z‖+‖Y z‖*‖B' z‖ :=
      congrArg (fun x : ℝ => ‖A z‖+x) (Complex.norm_mul (Y z) (B' z))
    _ ≤ _ := add_le_add ha (mul_le_mul ((hyb hzRe).trans (le_max_right _ _)) hbb
      (norm_nonneg _) (le_max_left _ _))

end
end Nuttall.DeficitII

