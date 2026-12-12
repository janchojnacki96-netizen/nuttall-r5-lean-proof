import Nuttall.DeficitICauchyActualStoppedHUpperObliqueModel
import Nuttall.DeficitIPhysicalUpperObliqueHolomorphicGerm
import Mathlib.Topology.ExtendFrom

namespace Nuttall.DeficitI

open Complex Set Filter Metric MeasureTheory TruncatedDeformation HomogeneousRow
open LensCommonCollar LensHorizontalOverlap
open CurvedRoot LowerEndpointGraph PhysicalPhaseAdapter
open OuterLog PhysicalCutClearance SzegoLocalTubeBound
open scoped Topology Matrix

noncomputable section

set_option autoImplicit false

set_option maxHeartbeats 2800000 in
/-- At an upper interior oblique, the two actual strict faces of the
single stopped row have one holomorphic germ, in physical coordinates.
A face need only eventually lie on the indicated strict angular side;
an extension value is asserted only from a closure point of that
face. The literal value of stopped H on the artificial seam is unused. -/
theorem d8ActualStoppedH_upperOblique_common_strict_face_germ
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
    (hAngle : (F true w).arg=(if upper then 2*Real.pi/3 else -(2*Real.pi/3))) :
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
    ∃ J : ℂ→Fin 2→ℂ,
      (∀ j, AnalyticAt ℂ (fun z => J z j) w) ∧
      (∀ᶠ z in 𝓝 w, ∀ side : Bool, physicalUpperObliqueOpenSide upper side (F true z) →
        (H z).ofLp = J z) ∧
      ∀ (side : Bool) (S : Set ℂ),
        (∀ᶠ z in 𝓝[S] w, physicalUpperObliqueOpenSide upper side (F true z)) →
        ∀ j : Fin 2,
          Tendsto (fun z => (H z).ofLp j) (𝓝[S] w) (𝓝 (J w j)) ∧
          (w∈closure S → extendFrom S (fun z => (H z).ofLp j) w=J w j) := by
  intro ε d H HT HS hDa hClear hInt hPhase
  have hqR : 0<(q:ℝ) := by exact_mod_cast hq
  have hd : 0<d := mul_pos (mul_pos (by norm_num) hqR) (inv_pos.mpr (mellinW_spec hq hX).1)
  have hF : AnalyticAt ℂ (F true) w := by
    apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
    filter_upwards [isOpen_ball.mem_nhds hw] with z hz
    exact (C.forward z (ball_subset_closedBall hz)).1.differentiableAt
  have hBack : D.Z (F true w)=w := C.left w (ball_subset_closedBall hw) (ball_subset_closedBall hModel)
  have hRight : ∀ y∈Ioo (-b) b, a≤χ y := fun y hy => (HS.graph.graph_value y hy).1.le
  have hL := d8ActualStoppedH_upperOblique_eq_canonical_on_strict_sides E Q F F₁ F₂
    hq τ hX a b u h R lam ρ χ c ell C hw hModel hSlit hρR hρS hIn hOther hRight upper hAngle hDa
  obtain ⟨A,hA,hEqA⟩ := physical_upper_oblique_actual_H_holomorphic_germ c
    (a:=a) (b:=b) (u:=u) (h:=h) (R:=R) (lam:=lam) (eps:=ε) (τ:=τ)
    hq hu hd hρ HT HS D hModel hSlit
    (by rwa [hBack]) (by rwa [hBack]) (by rwa [hBack]) (by rwa [hBack])
    hInt upper ell hAngle hPhase
  let J := fun (z : ℂ) (j : Fin 2) => A (F true z) 0 j
  have hJ (j : Fin 2) : AnalyticAt ℂ (fun z => J z j) w := (hA 0 j).comp hF
  have hEq : ∀ᶠ z in 𝓝 w, ∀ side : Bool, physicalUpperObliqueOpenSide upper side (F true z) →
      (H z).ofLp=J z := by
    filter_upwards [hL,hF.continuousAt.tendsto.eventually hEqA] with z hz hAz
    intro side hSide
    have hM : Matrix.replicateRow (Fin 1) (H z).ofLp = A (F true z) :=
      (hz side hSide).trans (hAz side hSide).symm
    funext j
    change (H z).ofLp j = A (F true z) 0 j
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

#print axioms Nuttall.DeficitI.d8ActualStoppedH_upperOblique_common_strict_face_germ
