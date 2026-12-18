import Nuttall.DeficitIActualStoppedHSortedObliqueCommonOrdinary

namespace Nuttall.DeficitI
open Complex Set Filter Metric MeasureTheory CurvedRoot TruncatedDeformation
  PhysicalCutClearance SzegoLocalTubeBound SzegoPhysicalTube
  LensCommonCollar LensPhysicalOrientation LensHorizontalOverlap LowerEndpointGraph
  HomogeneousRow PhysicalPhaseAdapter OuterLog
open scoped Topology ComplexConjugate
noncomputable section

set_option maxHeartbeats 4500000 in
/-- The actual upper physical oblique has common ordinary sorted
banks on the same strict sides. The holomorphic germ is obtained
from the literal H and true phase; it is not a supplied bank value. -/
theorem actual_stopped_H_upper_sorted_oblique_banks_of_physical_data
    (E : Bool→CauchyLensEndpointAssemblyData) (Q : Scales)
    (F F₁ F₂ : Bool→ℂ→ℂ) {q p : ℕ} (hq : 0<q) (τ : ℝ)
    (hX : 0<Real.pi*Real.exp (4*τ))
    (a b u h R lam ρ : ℝ) (χ : ℝ→ℝ) (c : Fin p→ℂ) (ell : ℂ)
    {Xr δ Kmax M L η B G₀ dlo dhi K : ℝ} {U V W : Set ℂ}
    {Lchart : ℂ→ℂ} {w : ℂ}
    (D : PhysicalEndpointInverseCertificate (cartPoint a b) Lchart Q.R Q.S dlo dhi K)
    (C : Chart Q (cartPoint a b) (F true) (F₁ true) (F₂ true) D.Z D.Z₁ 1)
    (hu : 0<u) (hρ : 0≤ρ)
    (hw : w∈ball (cartPoint a b) Q.R) (hModel : F true w∈ball (0:ℂ) Q.S)
    (hSlit : F true w∈slitPlane)
    (hρR : 2*ρ≤Q.R) (hρS : Q.U*(2*ρ)≤Q.S)
    (hIn : ‖w-(E true).chart.tip‖<(E true).ρ)
    (hOther : (E false).ρ<‖w-(E false).chart.tip‖)
    (hK : w∉curvedCut b χ) (hOff : w∉range (physicalMomentPoint a b χ))
    (hIm : w.im≠0) (upper : Bool)
    (hAngle : (F true w).arg=(if upper then 2*Real.pi/3 else -(2*Real.pi/3)))
    (M₀ : Bool→D8StoppedLipParent→CauchyAnalyticSource) (RR : D8StoppedArcRefinement M₀)
    {L' : Bool→ℂ→ℂ} {r' S' dlo' dhi' K' : Bool→ℝ}
    (DD : ∀ t, PhysicalEndpointInverseCertificate (E t).chart.tip (L' t)
      (r' t) (S' t) (dlo' t) (dhi' t) (K' t))
    (hC₁ : 2*dhi' true≤Q.C₁) (hDhi : 0<dhi' true)
    (hR' : (E true).ρ≤r' true) (hS' : 0≤S' true)
    (hF' : ∀ z, F true z=L' true (z-(E true).chart.tip))
    (hFS : F true w∈ball (0:ℂ) (S' true))
    {m : ℕ} (X : Fin m→ℝ→ℝ) (i : Fin m) {lo hi : ℝ}
    (hy : w.im∈Ioo lo hi) (hx : w.re=X i w.im)
    (hCont : ∀ e, ContinuousOn (X e) (Ioo lo hi))
    (hOrd : ∀ y∈Ioo lo hi, StrictMono (fun e => X e y)) :
    let ε := (mellinW q (Real.pi*Real.exp (4*τ)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let H := d8ActualStoppedH E Q F q p a b u h R lam d ε ρ χ c ell
    PhysicalCutTubeClearance a δ Kmax d ρ M 128 (curvedCut b χ) →
    SzegoLocalTubeData a b Xr L η B G₀ χ (deriv χ) (weightLog d) U V W →
    128≤d*a → 128<d*w.re →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
      (scaledMellinWeight q τ d)) →
    (∀ l∈closedBall (0:ℂ) Q.S ∩ slitPlane,
       phaseWithRoot a u h R lam ε (D.Z l) (curvedRoot a b χ (D.Z l)) =
         -(4/3:ℂ)*Complex.exp ((3/2:ℂ)*Complex.log l)) →
    (∀ z∈(⋃ e, d8AugmentedHeightParentCarrier E M₀ RR DD Q.C₁ b χ e),
      z.im∈Ioo lo hi → ∃ e, z.re=X e z.im) →
    ∀ k : Fin 2, ∃ v : ℂ,
      Tendsto (fun z => (H z).ofLp k) (𝓝[{z : ℂ | z.re<X i z.im}] w) (𝓝 v) ∧
      Tendsto (fun z => (H z).ofLp k) (𝓝[{z : ℂ | X i z.im<z.re}] w) (𝓝 v) := by
  intro ε d H HT HS hDa hClear hInt hPhase hFib k
  obtain ⟨J,hJ,hEq,_⟩ := d8ActualStoppedH_upperOblique_common_strict_face_germ E Q F F₁ F₂
    hq τ hX a b u h R lam ρ χ c ell D C hu hρ hw hModel hSlit hρR hρS hIn hOther hK hOff hIm
    upper hAngle HT HS hDa hClear hInt hPhase
  have hFC : ContinuousAt (F true) w := (C.forward w (ball_subset_closedBall hw)).1.continuousAt
  have hRhoN : ∀ᶠ z : ℂ in 𝓝 w, ‖z-(E true).chart.tip‖<(E true).ρ :=
    ((continuous_id.sub continuous_const).norm.continuousAt.tendsto).eventually (Iio_mem_nhds hIn)
  have hM := hFC.tendsto.eventually (isOpen_ball.mem_nhds hFS)
  have hGuard : ∀ᶠ z : ℂ in 𝓝 w, z∈closedBall (E true).chart.tip (E true).ρ ∧
      F true z∈closedBall (0:ℂ) (S' true) ∧ F true z=L' true (z-(E true).chart.tip) := by
    filter_upwards [hRhoN,hM] with z hz hm
    exact ⟨by rw [mem_closedBall,dist_eq_norm]; exact hz.le,ball_subset_closedBall hm,hF' z⟩
  have hB := actual_stopped_H_sorted_oblique_common_ordinary E Q F q p a b u h R lam d ε ρ χ c ell
    M₀ RR DD Q.C₁ true upper X i hy hx hCont hOrd hDhi hC₁ hR' hS' hFib hGuard
    ((Complex.continuousAt_arg hSlit).comp hFC) hAngle J k (hJ k).continuousAt hEq
  exact ⟨J w k,hB true,hB false⟩

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_stopped_H_upper_sorted_oblique_banks_of_physical_data
