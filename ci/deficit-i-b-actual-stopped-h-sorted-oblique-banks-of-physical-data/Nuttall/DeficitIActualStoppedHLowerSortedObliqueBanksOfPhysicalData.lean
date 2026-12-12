import Nuttall.DeficitIActualStoppedHSortedObliqueCommonOrdinary
import Nuttall.DeficitIActualInternalAiryInterfacesReflection

namespace Nuttall.DeficitI
open Complex Set Filter Metric MeasureTheory CurvedRoot TruncatedDeformation
  PhysicalCutClearance SzegoLocalTubeBound SzegoPhysicalTube
  LensCommonCollar LensPhysicalOrientation LensHorizontalOverlap LowerEndpointGraph
  HomogeneousRow PhysicalPhaseAdapter OuterLog
open scoped Topology ComplexConjugate
noncomputable section

set_option maxHeartbeats 4800000 in
/-- The actual lower physical oblique has common ordinary sorted
banks. Only the model side argument is conjugated, with the
canonical same-chart reflection; lower S and H keep the actual c. -/
theorem actual_stopped_H_lower_sorted_oblique_banks_of_physical_data
    (E : Bool→CauchyLensEndpointAssemblyData) (Q : Scales)
    (F F₁ F₂ : Bool→ℂ→ℂ) {q p : ℕ} (hq : 0<q) (τ : ℝ)
    (hX : 0<Real.pi*Real.exp (4*τ))
    (a b u h R lam ρ : ℝ) (χ : ℝ→ℝ) (c : Fin p→ℂ)
    {Xr δ Kmax M L η B G₀ dlo dhi K : ℝ} {U V W : Set ℂ}
    {Lchart : ℂ→ℂ} {w : ℂ} {ZL ZL₁ : ℂ→ℂ}
    (D : PhysicalEndpointInverseCertificate (cartPoint a b) Lchart Q.R Q.S dlo dhi K)
    (CU : Chart Q (cartPoint a b) (F true) (F₁ true) (F₂ true) D.Z D.Z₁ 1)
    (CL : Chart Q (cartPoint a (-b)) (F false) (F₁ false) (F₂ false) ZL ZL₁ (-1))
    (hInv : ∀ l∈ball (0:ℂ) Q.S, ZL (conj l)=conj (D.Z l))
    (hu : 0<u) (hρ : 0≤ρ)
    (hw : conj w∈ball (cartPoint a b) Q.R)
    (hModel : F true (conj w)∈ball (0:ℂ) Q.S) (hSlit : F true (conj w)∈slitPlane)
    (hρR : 2*ρ≤Q.R) (hρS : Q.U*(2*ρ)≤Q.S)
    (hIn : ‖w-(E false).chart.tip‖<(E false).ρ)
    (hOther : (E true).ρ<‖w-(E true).chart.tip‖)
    (hKU : conj w∉curvedCut b χ) (hOffU : conj w∉range (physicalMomentPoint a b χ))
    (hIm : w.im≠0) (hEven : ∀ y∈Icc (-b) b, χ (-y)=χ y)
    (hqLam : (q:ℝ)*lam=(p:ℝ)) (bank : Bool)
    (hAngle : (F false w).arg=(if bank then 2*Real.pi/3 else -(2*Real.pi/3)))
    (hTipL : (E false).chart.tip=cartPoint a (-b)) (hRadL : (E false).ρ=ρ)
    (M₀ : Bool→D8StoppedLipParent→CauchyAnalyticSource) (RR : D8StoppedArcRefinement M₀)
    {L' : Bool→ℂ→ℂ} {r' S' dlo' dhi' K' : Bool→ℝ}
    (DD : ∀ t, PhysicalEndpointInverseCertificate (E t).chart.tip (L' t)
      (r' t) (S' t) (dlo' t) (dhi' t) (K' t))
    (hSame : (DD false).Z=ZL)
    (hC₁ : 2*dhi' false≤Q.C₁) (hDhi : 0<dhi' false)
    (hR' : (E false).ρ≤r' false) (hS' : 0≤S' false)
    (hF' : ∀ z, F false z=L' false (z-(E false).chart.tip))
    (hFS : F false w∈ball (0:ℂ) (S' false))
    {m : ℕ} (X : Fin m→ℝ→ℝ) (i : Fin m) {lo hi : ℝ}
    (hy : w.im∈Ioo lo hi) (hx : w.re=X i w.im)
    (hCont : ∀ e, ContinuousOn (X e) (Ioo lo hi))
    (hOrd : ∀ y∈Ioo lo hi, StrictMono (fun e => X e y)) :
    let ε := (mellinW q (Real.pi*Real.exp (4*τ)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let ell := upperVerticalGConstant a u h R lam ε
    let H := d8ActualStoppedH E Q F q p a b u h R lam d ε ρ χ c ell
    PhysicalCutTubeClearance a δ Kmax d ρ M 128 (curvedCut b χ) →
    SzegoLocalTubeData a b Xr L η B G₀ χ (deriv χ) (weightLog d) U V W →
    128≤d*a → 128<d*w.re →
    Integrable (physicalMomentDensity a b χ (deriv χ)
      (kernelPolynomial (fun j => conj (c j))) (scaledMellinWeight q τ d)) →
    (∀ l∈closedBall (0:ℂ) Q.S ∩ slitPlane,
       phaseWithRoot a u h R lam ε (D.Z l) (curvedRoot a b χ (D.Z l)) =
         -(4/3:ℂ)*Complex.exp ((3/2:ℂ)*Complex.log l)) →
    (∀ z∈(⋃ e, d8AugmentedHeightParentCarrier E M₀ RR DD Q.C₁ b χ e),
      z.im∈Ioo lo hi → ∃ e, z.re=X e z.im) →
    ∀ k : Fin 2, ∃ v : ℂ,
      Tendsto (fun z => (H z).ofLp k) (𝓝[{z : ℂ | z.re<X i z.im}] w) (𝓝 v) ∧
      Tendsto (fun z => (H z).ofLp k) (𝓝[{z : ℂ | X i z.im<z.re}] w) (𝓝 v) := by
  intro ε d ell H HT HS hDa hClear hInt hPhase hFib k
  have hRefl := actual_forward_chart_conj_of_common_model_inverse CU CL hInv
    (ball_subset_closedBall hw) hModel
  have hNotPi : (F true (conj w)).arg≠Real.pi := (Complex.mem_slitPlane_iff_arg.mp hSlit).1
  have hA : (F true (conj w)).arg=(if !bank then 2*Real.pi/3 else -(2*Real.pi/3)) := by
    rw [hRefl,Complex.arg_conj,if_neg hNotPi] at hAngle
    cases bank <;> simp only [Bool.not_false,Bool.not_true,Bool.false_eq_true,if_true,if_false] at hAngle ⊢ <;>
      linarith only [hAngle]
  obtain ⟨J,hJ,hEq,_⟩ := d8ActualStoppedH_lowerOblique_common_strict_face_germ E Q F F₁ F₂
    hq τ hX a b u h R lam ρ χ c D CU CL hInv hu hρ hw hModel hSlit hρR hρS hIn hOther hKU hOffU hIm
    hEven hqLam (!bank) hA HT HS hDa hClear hInt hPhase
  have hRho : ‖w-cartPoint a (-b)‖<ρ := by simpa only [←hTipL,←hRadL] using hIn
  have hWL : w∈closedBall (cartPoint a (-b)) Q.R := by
    rw [mem_closedBall,dist_eq_norm]
    exact hRho.le.trans (by linarith only [hρR,hρ])
  have hFC : ContinuousAt (F false) w := (CL.forward w hWL).1.continuousAt
  have hSlitL : F false w∈slitPlane := by
    rw [hRefl]
    rcases (Complex.mem_slitPlane_iff.mp hSlit) with hr|hi
    · exact Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa only [Complex.conj_re] using hr))
    · exact Complex.mem_slitPlane_iff.mpr (Or.inr (by simpa only [Complex.conj_im,neg_ne_zero] using hi))
  have hRhoN : ∀ᶠ z : ℂ in 𝓝 w, ‖z-(E false).chart.tip‖<(E false).ρ :=
    ((continuous_id.sub continuous_const).norm.continuousAt.tendsto).eventually (Iio_mem_nhds hIn)
  have hM := hFC.tendsto.eventually (isOpen_ball.mem_nhds hFS)
  have hGuard : ∀ᶠ z : ℂ in 𝓝 w, z∈closedBall (E false).chart.tip (E false).ρ ∧
      F false z∈closedBall (0:ℂ) (S' false) ∧ F false z=L' false (z-(E false).chart.tip) := by
    filter_upwards [hRhoN,hM] with z hz hm
    exact ⟨by rw [mem_closedBall,dist_eq_norm]; exact hz.le,ball_subset_closedBall hm,hF' z⟩
  have hB := actual_stopped_H_sorted_oblique_common_ordinary E Q F q p a b u h R lam d ε ρ χ c ell
    M₀ RR DD Q.C₁ false bank X i hy hx hCont hOrd hDhi hC₁ hR' hS' hFib hGuard
    ((Complex.continuousAt_arg hSlitL).comp hFC) hAngle J k (hJ k).continuousAt hEq
  exact ⟨J w k,hB true,hB false⟩

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_stopped_H_lower_sorted_oblique_banks_of_physical_data
