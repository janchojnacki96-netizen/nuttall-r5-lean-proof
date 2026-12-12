import Nuttall.DeficitICauchyActualStoppedHLowerObliqueModel
import Nuttall.DeficitIPhysicalLowerObliqueActualHHolomorphicGerm
import Mathlib.Topology.ExtendFrom

namespace Nuttall.DeficitI

open Complex Set Filter Metric MeasureTheory TruncatedDeformation HomogeneousRow
open LensCommonCollar LensHorizontalOverlap
open CurvedRoot LowerEndpointGraph PhysicalPhaseAdapter
open OuterLog PhysicalCutClearance SzegoLocalTubeBound
open scoped Topology Matrix ComplexConjugate

noncomputable section

set_option autoImplicit false

set_option maxHeartbeats 2800000 in
/-- The true lower strict faces carry the same analytic germ of the
literal lower-coefficient row. Only the canonical parametrix is
reflected when identifying the row. The result retains the fixed
upper level and does not assign a value on the artificial seam. -/
theorem d8ActualStoppedH_lowerOblique_common_strict_face_germ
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
    (hqLam : (q:ℝ)*lam=(p:ℝ)) (upper : Bool)
    (hAngle : (F true (conj w)).arg=(if upper then 2*Real.pi/3 else -(2*Real.pi/3))) :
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
    ∃ J : ℂ→Fin 2→ℂ,
      (∀ j, AnalyticAt ℂ (fun z => J z j) w) ∧
      (∀ᶠ z in 𝓝 w, ∀ side : Bool, physicalUpperObliqueOpenSide upper side (conj (F false z)) →
        (H z).ofLp = J z) ∧
      ∀ (side : Bool) (S : Set ℂ),
        (∀ᶠ z in 𝓝[S] w, physicalUpperObliqueOpenSide upper side (conj (F false z))) →
        ∀ j : Fin 2,
          Tendsto (fun z => (H z).ofLp j) (𝓝[S] w) (𝓝 (J w j)) ∧
          (w∈closure S → extendFrom S (fun z => (H z).ofLp j) w=J w j) := by
  intro ε d ell H HT HS hDa hClear hInt hPhase
  have hqR : 0<(q:ℝ) := by exact_mod_cast hq
  have hd : 0<d := mul_pos (mul_pos (by norm_num) hqR) (inv_pos.mpr (mellinW_spec hq hX).1)
  have hUclosed : conj w∈closedBall (cartPoint a b) Q.R := ball_subset_closedBall hw
  have hBack : D.Z (F true (conj w))=conj w :=
    CU.left (conj w) hUclosed (ball_subset_closedBall hModel)
  have hReflect : F false w=conj (F true (conj w)) :=
    actual_forward_chart_conj_of_common_model_inverse CU CL hInv hUclosed hModel
  have hCenter : conj (cartPoint a b)=cartPoint a (-b) := by
    apply Complex.ext <;> simp [cartPoint_re,cartPoint_im]
  have hNorm : conj (conj w-cartPoint a b)=w-cartPoint a (-b) := by
    rw [map_sub,Complex.conj_conj,hCenter]
  have hwL : w∈ball (cartPoint a (-b)) Q.R := by
    rw [mem_ball,dist_eq_norm,←hNorm,Complex.norm_conj]
    simpa only [mem_ball,dist_eq_norm] using hw
  have hF : AnalyticAt ℂ (F false) w := by
    apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
    filter_upwards [isOpen_ball.mem_nhds hwL] with z hz
    exact (CL.forward z (ball_subset_closedBall hz)).1.differentiableAt
  have hRight : ∀ y∈Ioo (-b) b, a≤χ y := fun y hy => (HS.graph.graph_value y hy).1.le
  have hLiteral := d8ActualStoppedH_lowerOblique_eq_canonical_on_strict_sides E Q F F₁ F₂
    hq τ hX a b u h R lam ρ χ c CU CL hInv hw hModel hSlit hρR hρS hIn hOther hRight upper hAngle hDa
  have hImU : (D.Z (F true (conj w))).im≠0 := by
    intro hz
    rw [hBack,Complex.conj_im] at hz
    exact hIm (by linarith only [hz])
  have hClearU : 128<d*(D.Z (F true (conj w))).re := by
    simpa only [hBack,Complex.conj_re] using hClear
  obtain ⟨A,hA,hEqA⟩ := physical_lower_oblique_actual_H_holomorphic_germ c
    (a:=a) (b:=b) (u:=u) (h:=h) (R:=R) (lam:=lam) (eps:=ε) (τ:=τ)
    hq hu hd hρ HT HS D hModel hSlit
    (by rwa [hBack]) (by rwa [hBack]) hImU hClearU hEven hInt upper (p:ℤ)
    (by simpa only [Int.cast_natCast] using hqLam) hAngle hPhase
  rw [←hReflect] at hA hEqA
  let J := fun (z : ℂ) (j : Fin 2) => A (F false z) 0 j
  have hJ (j : Fin 2) : AnalyticAt ℂ (fun z => J z j) w := (hA 0 j).comp hF
  have hEq : ∀ᶠ z in 𝓝 w, ∀ side : Bool, physicalUpperObliqueOpenSide upper side (conj (F false z)) →
      (H z).ofLp=J z := by
    filter_upwards [hLiteral,hF.continuousAt.tendsto.eventually hEqA] with z hz hAz
    intro side hSide
    have hM : Matrix.replicateRow (Fin 1) (H z).ofLp = A (F false z) :=
      (hz side hSide).trans (hAz side hSide).symm
    funext j
    change (H z).ofLp j = A (F false z) 0 j
    exact congrArg (fun m : Matrix (Fin 1) (Fin 2) ℂ => m 0 j) hM
  refine ⟨J,hJ,hEq,?_⟩
  intro side S hS j
  have hFlt : (fun z => J z j) =ᶠ[𝓝[S] w] (fun z => (H z).ofLp j) := by
    filter_upwards [hEq.filter_mono (nhdsWithin_le_nhds (s:=S)),hS] with z hz hzs
    exact (congrFun (hz side hzs) j).symm
  have hLim : Tendsto (fun z => (H z).ofLp j) (𝓝[S] w) (𝓝 (J w j)) :=
    ((hJ j).continuousAt.continuousWithinAt.tendsto).congr' hFlt
  exact ⟨hLim, fun hc => extendFrom_eq hc hLim⟩

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.d8ActualStoppedH_lowerOblique_common_strict_face_germ
