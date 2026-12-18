import Nuttall.DeficitIPhysicalUpperLowerRightPAnalytic
import Nuttall.DeficitIPhysicalUpperVerticalPDet
import Nuttall.DeficitIPhysicalUpperExitHAnalyticBridge
import Nuttall.DeficitIPhysicalUpperRegularGContinuity
import Nuttall.DeficitIPhysicalY2OffSourceHolomorphic
import Nuttall.DeficitIPhysicalUpperRegularNeighborhoodCoverage
import Nuttall.DeficitIPhysicalYUSTipRow
import Mathlib.Analysis.Analytic.Polynomial

/-! Actual fixed-side H branches are analytic in the strict halves
of a single small physical neighborhood. The unshifted P formula is
the literal same lower-right model; only the actual West branch has
the upper exit shear. A seam value is deliberately not selected here. -/
namespace Nuttall.DeficitI
open Complex Filter Metric Set MeasureTheory TruncatedDeformation HomogeneousRow
open Nuttall.DeficitI.CurvedRoot Nuttall.DeficitI.CurvedQuarterRoot
open Nuttall.DeficitI.OuterLog Nuttall.DeficitI.OuterModel
open Nuttall.DeficitI.SzegoInfinity Nuttall.DeficitI.SzegoRegularizedTrace
open Nuttall.DeficitI.SzegoLocalTubeBound Nuttall.DeficitI.PhysicalCutClearance
open Nuttall.DeficitI.LowerEndpointGraph Nuttall.DeficitI.PhysicalPhaseAdapter
open Nuttall.DeficitI.LocalGDerivative Nuttall.DeficitI.Airy Nuttall.DeficitI.Airy.Saddle
open scoped Topology Matrix
noncomputable section

set_option maxHeartbeats 1800000 in
theorem physical_upper_regular_H_strict_branches_analytic
    {n q : ℕ} (c₀ : Fin n → ℂ) (hq : 0 < q) (τ : ℝ)
    (hX : 0 < Real.pi*Real.exp (4*τ))
    {a b u h R lam t Xr δ Kmax ρ M L η B G₀ r s dlo dhi K : ℝ}
    {χ : ℝ → ℝ} {U V W : Set ℂ} {Lchart : ℂ → ℂ} {l₀ : ℂ}
    (Z : PhysicalEndpointInverseCertificate (cartPoint a b) Lchart r s dlo dhi K)
    (hu : 0 < u) (ht : 0 < t) (ha : a = u-h) (hb₂ : b^2 = 4*u*h)
    (hl₀ : l₀ ∈ ball (0:ℂ) s) (hRe : 0 < l₀.re) (hIm : l₀.im < 0)
    (hVert : Z.Z l₀=cartPoint a (b+t))
    (hL : AnalyticAt ℂ Lchart (cartPoint a (b+t)-cartPoint a b))
    (hρ : 0 ≤ ρ) :
    let X := Real.pi*Real.exp (4*τ)
    let eps := (mellinW q X hq hX)⁻¹
    let d := 4*(q:ℝ)*eps
    let P := kernelPolynomial c₀
    let ω := scaledMellinWeight q τ d
    let w₀ := cartPoint a (b+t)
    let chart := fun z => Lchart (z-cartPoint a b)
    let ζ := fun l : ℂ => (((q:ℝ)^(2/3:ℝ):ℝ):ℂ)*l
    let Glog := fun z => weightLog d z
    let f := fun z => Complex.exp (Glog z)
    let Φ := fun z => phaseWithRoot a u h R lam eps z (curvedRoot a b χ z)
    let G := fun z => localG u h R lam eps z (rootSheet a u z (curvedRoot a b χ z))
    let ell := upperVerticalGConstant a u h R lam eps
    let Fplus := fun l => Matrix.diagonal (![Complex.exp (Glog (Z.Z l)/2),
      Complex.exp (-(Glog (Z.Z l)/2))]:Fin 2 → ℂ)
    let Fminus := fun l => Matrix.diagonal (![Complex.exp (-(Glog (Z.Z l)/2)),
      Complex.exp (Glog (Z.Z l)/2)]:Fin 2 → ℂ)
    let N := fun l => outerModel (szegoInfinity a b χ (deriv χ) (weightLog d))
      (curvedGamma a b χ (Z.Z l)) (szegoFunction a b χ (deriv χ) (weightLog d) (Z.Z l))
    let P₀ := fun l => N l*Fplus l*d7B0Inverse (ζ l) (ζ l).arg*
      physicalAiryMatrix (ζ l) .lowerRight*d7RightInverse (ζ l) (ζ l).arg*Fminus l
    let Cexit := fun z => d7ExitCoefficient (f z) (Φ z) (q:ℝ)
    let Y := physicalHomogeneousY c₀ a b χ q τ d
    let Urow := fun z : ℂ =>
      Matrix.replicateRow (Fin 1) (physicalYUSRow none q ell (G z) (f z) (Φ z) (Y z 0) (Y z 1))
    let branch := fun inside z => Urow z*(d7ShiftExit inside (P₀ (chart z)) (Cexit z))⁻¹
    PhysicalCutTubeClearance a δ Kmax d ρ M 128 (curvedCut b χ) →
    SzegoLocalTubeData a b Xr L η B G₀ χ (deriv χ) (weightLog d) U V W →
    128 < d*a →
    Integrable (physicalMomentDensity a b χ (deriv χ) P ω) →
    ∃ ε₀ > 0, ∀ i j, AnalyticOnNhd ℂ (fun z => branch true z i j)
        (ball w₀ ε₀ ∩ {z : ℂ | z.re<a}) ∧
      AnalyticOnNhd ℂ (fun z => branch false z i j)
        (ball w₀ ε₀ ∩ {z : ℂ | a<z.re}) := by
  intro X eps d P ω w₀ chart ζ Glog f Φ G ell Fplus Fminus N P₀ Cexit Y Urow branch HT HS hClear hg
  have hqR : 0 < (q:ℝ) := by exact_mod_cast hq
  have heps : 0 < eps := inv_pos.mpr (mellinW_spec hq hX).1
  have hd : 0 < d := mul_pos (mul_pos (by norm_num) hqR) heps
  have hb := HS.graph.height_pos
  have hχ := HS.graph.graph_cont
  have hendL := HS.graph.left_end
  have hendR := HS.graph.right_end
  have hR (y : ℝ) (hy : y ∈ Ioo (-b) b) := (HS.graph.graph_value y hy).1
  have hB : l₀ ∈ closedBall (0:ℂ) s := ball_subset_closedBall hl₀
  have hChart0 : chart w₀=l₀ := by
    have E := (Z.right l₀ hB).2
    rw [hVert] at E
    exact E
  let A := cartPoint a b
  let shift : ℂ → ℂ := fun z => z-A
  have hShift : AnalyticAt ℂ shift w₀ := by
    have hi : AnalyticAt ℂ (fun z : ℂ => z) w₀ := analyticAt_id
    have hk : AnalyticAt ℂ (fun _ : ℂ => A) w₀ := analyticAt_const
    exact hi.sub hk
  have hL' : AnalyticAt ℂ Lchart (shift w₀) := hL
  have hChart : AnalyticAt ℂ chart w₀ := by
    change AnalyticAt ℂ (Lchart ∘ shift) w₀
    exact hL'.comp hShift
  have hOff : Z.Z l₀ ∉ curvedCut b χ := by
    rw [hVert]
    intro H
    have H' := H.1.2
    rw [cartPoint_im] at H'
    linarith
  have hClear₀ : 128 < d*(Z.Z l₀).re := by rw [hVert,cartPoint_re]; exact hClear
  have hArow (i j : Fin 2) : AnalyticAt ℂ (fun z => P₀ (chart z) i j) w₀ := by
    have hA := physical_upper_lowerRight_P_entry_analyticAt hd hρ hqR HT HS Z hB hRe
      hOff hClear₀ i j
    have H : AnalyticAt ℂ (fun l => P₀ l i j) (chart w₀) := by rw [hChart0]; exact hA
    exact H.comp hChart
  have hG : AnalyticAt ℂ G w₀ :=
    physical_upper_regular_G_analytic hb hu ht ha hb₂ hχ hendL hendR hR
  have hC : AnalyticAt ℂ Cexit w₀ :=
    physical_upper_regular_exit_coefficient_analytic hb hu ht ha hb₂ hχ hendL hendR hR hd hClear
  have hζ : ζ l₀ ≠ 0 := by
    apply mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hqR _).ne')
    intro E
    rw [E,Complex.zero_re] at hRe
    exact lt_irrefl _ hRe
  have hDet : (P₀ (chart w₀)).det ≠ 0 := by
    rw [hChart0]
    exact physical_upper_vertical_unshifted_P_det_ne_zero hζ
  have hNonzero : ∀ᶠ z in 𝓝 w₀, (P₀ (chart z)).det ≠ 0 := by
    have hc : ContinuousAt (fun z => (P₀ (chart z)).det) w₀ := by
      simp only [Matrix.det_fin_two]
      exact (((hArow 0 0).mul (hArow 1 1)).sub ((hArow 0 1).mul (hArow 1 0))).continuousAt
    exact hc.eventually_ne hDet
  have hMat : ∀ᶠ z in 𝓝 w₀, ∀ i j : Fin 2, AnalyticAt ℂ (fun w => P₀ (chart w) i j) z := by
    rw [Filter.eventually_all]
    intro i
    rw [Filter.eventually_all]
    intro j
    exact (hArow i j).eventually_analyticAt
  have hHeight : ∀ᶠ z : ℂ in 𝓝 w₀, b<z.im := by
    have h₀ : b<w₀.im := by change b<(cartPoint a (b+t)).im; rw [cartPoint_im]; linarith
    have hI : Tendsto Complex.im (𝓝 w₀) (𝓝 w₀.im) := Complex.continuous_im.continuousAt
    exact hI.eventually (Ioi_mem_nhds h₀)
  have hLocal : ∀ᶠ z in 𝓝 w₀, z.re≠a →
      ∀ inside i j, AnalyticAt ℂ (fun w => branch inside w i j) z := by
    filter_upwards [hMat,hNonzero,hG.eventually_analyticAt,hC.eventually_analyticAt,hHeight]
      with z hPz hdet hGz hCz hy
    intro hne inside i j
    have hoff : z ∉ range (physicalMomentPoint a b χ) := by
      rintro ⟨y,he⟩
      have hi := congrArg Complex.im he
      rw [physicalMomentPoint_im] at hi
      have hn : y ∉ Ioo (-b) b := fun h => (not_lt_of_ge (le_of_lt (hy.trans_eq hi.symm))) h.2
      have hr := congrArg Complex.re he
      rw [physicalMomentPoint,if_neg hn,cartPoint_re] at hr
      exact hne hr.symm
    have hY₁ : AnalyticAt ℂ (fun w => Y w 0) z := by
      change AnalyticAt ℂ (fun w => physicalHomogeneousY c₀ a b χ q τ d w 0) z
      simp_rw [physicalHomogeneousY_first]
      exact (AnalyticOnNhd.eval_polynomial (𝕜:=ℂ) P) z (Set.mem_univ z)
    have hY₂ : AnalyticAt ℂ (fun w => Y w 1) z := by
      have hO := (physicalMomentPoint_positive_clearance hb hχ ⟨hendL,hendR⟩ hoff)
      obtain ⟨δ',hd',hgap⟩ := hO
      rw [analyticAt_iff_eventually_differentiableAt]
      filter_upwards [ball_mem_nhds z (show 0<δ' from hd')] with w hw
      have hwOff : w ∉ range (physicalMomentPoint a b χ) := by
        rintro ⟨y,hy⟩
        have h := hgap y
        rw [hy] at h
        exact (not_lt_of_ge h) (by simpa only [mem_ball,dist_eq_norm] using hw)
      exact (physicalY2_hasDerivAt_off_actual_source c₀ hb hχ ⟨hendL,hendR⟩ hwOff hg).differentiableAt
    let gau := fun z => (q:ℂ)*(G z-ell/2)
    have hGau : AnalyticAt ℂ gau z := analyticAt_const.mul (hGz.sub analyticAt_const)
    have hS (i : Fin 1) (j : Fin 2) : AnalyticAt ℂ (fun w => Urow w i j) z := by
      have he (w : ℂ) := physicalYUSRow_entries none q ell (G w) (f w) (Φ w) (Y w 0) (Y w 1)
      fin_cases j
      · have H (w : ℂ) : Urow w i 0=Y w 0*Complex.exp (-gau w) := by
          simpa [Urow,gau,physicalSLensCoefficient,Matrix.replicateRow] using (he w).1
        have ha : AnalyticAt ℂ (fun w : ℂ => Y w 0*Complex.exp (-gau w)) z :=
          hY₁.mul hGau.neg.cexp
        have hEq : (fun w : ℂ => Y w 0*Complex.exp (-gau w)) =ᶠ[𝓝 z]
            (fun w : ℂ => Urow w i 0) := Filter.Eventually.of_forall (fun w => (H w).symm)
        exact ha.congr hEq
      · have H (w : ℂ) : Urow w i 1=Y w 1*Complex.exp (gau w) := by
          simpa [Urow,gau,Matrix.replicateRow] using (he w).2
        have ha : AnalyticAt ℂ (fun w : ℂ => Y w 1*Complex.exp (gau w)) z :=
          hY₂.mul hGau.cexp
        have hEq : (fun w : ℂ => Y w 1*Complex.exp (gau w)) =ᶠ[𝓝 z]
            (fun w : ℂ => Urow w i 1) := Filter.Eventually.of_forall (fun w => (H w).symm)
        exact ha.congr hEq
    exact upper_exit_H_entry_analyticAt_on_strict_side inside hS hPz hCz hdet i j
  obtain ⟨ε₀,hε,hNear⟩ := Metric.eventually_nhds_iff_ball.mp hLocal
  refine ⟨ε₀,hε,?_⟩
  intro i j
  constructor
  · exact fun z hz => hNear z hz.1 (ne_of_lt hz.2) true i j
  · exact fun z hz => hNear z hz.1 (ne_of_gt hz.2) false i j

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.physical_upper_regular_H_strict_branches_analytic
