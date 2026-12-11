import Nuttall.DeficitIMellinPhysicalWeightedSource
import Nuttall.DeficitICauchyRayMellinFarField
import Mathlib.Tactic

/-! Apply the established D7 far-field bound to the actual indexed
Mellin source. All moments and both tails use the same orientation. -/
namespace Nuttall.DeficitI

open Complex MeasureTheory Set Filter Polynomial
open Nuttall.DeficitI.TruncatedDeformation Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.SzegoLocalTubeBound Nuttall.DeficitI.SzegoPhysicalTube
open Nuttall.DeficitI.PhysicalCutClearance Nuttall.DeficitI.OuterLog
open Nuttall.DeficitI.HomogeneousRow
open scoped Topology

noncomputable section

set_option autoImplicit false

/-- Transfer the existing polynomial-weighted raw strip estimates to
the exact physical exponential. The strict clearance permits a
neighborhood at every point of the closed strip. -/
theorem physicalMellinExpWeight_weighted_strip
    {q : ℕ} (hq : 0<q) (j : ℕ) (P : Polynomial ℂ)
    (t a : ℝ) {r : ℝ} (hr : 0<r) (hX : 0<Real.pi*Real.exp (4*t)) :
    let ε := (mellinW q (Real.pi*Real.exp (4*t)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    128<d*(a-r) →
    let F (z : ℂ) := z^j*P.eval z*physicalMellinExpWeight q d ε z
    AnalyticOnNhd ℂ F {z : ℂ | |z.re-a|≤r} ∧
      ∃ A : ℝ, 0≤A ∧
        ∀ z : ℂ, |z.re-a|≤r → 1≤|z.im| → ‖F z‖≤A/|z.im|^2 := by
  intro ε d hClear F
  have hε : 0<ε := inv_pos.mpr (mellinW_spec hq hX).1
  have hqR : 0<(q:ℝ) := by exact_mod_cast hq
  have hd : 0<d := mul_pos (mul_pos (by norm_num) hqR) hε
  let Raw (z : ℂ) := z^j*P.eval z*scaledMellinWeight q t d z
  let S := {z : ℂ | |z.re-a|≤r}
  let U := {z : ℂ | 128<d*z.re}
  have hU : IsOpen U := isOpen_lt continuous_const (continuous_const.mul Complex.continuous_re)
  have hSub : S⊆U := by
    intro z hz
    have hz' : |z.re-a|≤r := hz
    have hZ : a-r≤z.re := by linarith only [(abs_le.mp hz').1]
    exact hClear.trans_le (mul_le_mul_of_nonneg_left hZ hd.le)
  have hraw : AnalyticOnNhd ℂ Raw S ∧
      ∃ A : ℝ, 0≤A ∧ ∀ z∈S, 1≤|z.im| → ‖Raw z‖≤A/|z.im|^2 := by
    have hOne : 1<d*(a-r) := (by norm_num : (1:ℝ)<128).trans hClear
    simpa only [Raw,S,Set.mem_ofPred_eq,Complex.ofReal_re] using
      cauchyRay_scaledMellinWeight_weighted_strip P j q t (o:=(a:ℂ)) hd hr
        (by simpa only [Complex.ofReal_re] using hOne)
  obtain ⟨hAnal,A,hA,hBound⟩ := hraw
  have hEq (z : ℂ) (hz : z∈U) : Raw z=F z := by
    have hz' : 128<d*z.re := hz
    exact congrArg (fun ωz : ℂ => z^j*P.eval z*ωz)
      (scaledMellinWeight_eq_physical_exp (w:=z) hq t hX hz'.le)
  refine ⟨?_,A,hA,?_⟩
  · intro z hz
    apply (hAnal z hz).congr
    filter_upwards [hU.mem_nhds (hSub hz)] with w hw
    exact hEq w hw
  · intro z hz hy
    exact (congrArg norm (hEq z (hSub hz))).symm.le.trans (hBound z hz hy)

private theorem actual_upward_tail_carrier_subset {a b : ℝ} {χ : ℝ→ℝ}
    (hends : χ (-b)=a ∧ χ b=a) :
    cauchyD7VerticalRays a b ⊆ range (physicalMomentPoint a b χ) := by
  rw [physicalMomentPoint_range_eq hends]
  intro z hz
  right
  rcases hz with ⟨s,hs,rfl⟩ | ⟨s,hs,rfl⟩
  · have hs₀ : (0:ℝ) ≤ s := hs
    have he : cauchySeparatedLine (cauchyD7VerticalPoint a b) I s=cartPoint a (b+s) := by
      unfold cauchySeparatedLine cauchyD7VerticalPoint cartPoint
      push_cast <;> ring
    rw [he]
    exact ⟨cartPoint_re _ _,Or.inr (by rw [cartPoint_im]; linarith only [hs₀])⟩
  · have hs₀ : (0:ℝ) ≤ s := hs
    have he : cauchySeparatedLine (cauchyD7VerticalPoint a (-b)) (-I) s=cartPoint a (-b-s) := by
      unfold cauchySeparatedLine cauchyD7VerticalPoint cartPoint
      push_cast <;> ring
    rw [he]
    exact ⟨cartPoint_re _ _,Or.inl (by rw [cartPoint_im]; linarith only [hs₀])⟩

/-- The real physical row has the D7 order p+1 at infinity away
from the exact upward source. Constants may depend on the fixed
inputs and row. Only the moments with j<p are zero. -/
theorem actual_mellin_source_D7_farField
    {q : ℕ} (hq : 0<q) (t : ℝ) (hX : 0<Real.pi*Real.exp (4*t))
    {a b Xr δ L M : ℝ} {χ : ℝ→ℝ} {p : ℕ} (c : Fin p → ℂ) :
    let ε := (mellinW q (Real.pi*Real.exp (4*t)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let ρ := 1/(Real.log (q:ℝ))^2
    let Kmax := Xr+endpointRMax (9/4-2*Real.log 2)
    let U := physicalCutTube (curvedCut b χ) (M*ρ)
    let γ := physicalMomentPoint a b χ
    let g := physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
      (physicalMellinExpWeight q d ε)
    PhysicalCutTubeClearance a δ Kmax d ρ M 128 (curvedCut b χ) →
    SzegoLocalTubeData a b Xr L (δ/2) (physicalSzegoDerivativeCap δ)
      (physicalSzegoValueCap δ Kmax) χ (deriv χ) (weightLog d)
      U (physicalWeightLogDomain d) (physicalSzegoGuard a) →
    (∀ j < p, Integrable (fun y => (γ y)^j*g y) ∧ (∫ y, (γ y)^j*g y)=0) →
    ∃ R K : ℝ, 0<R ∧ 0≤K ∧ ∀ w : ℂ, R≤‖w‖ → w∉range γ →
      ‖cauchyArcCauchyScale 1*cauchySourceTransform volume γ g w‖≤K/‖w‖^(p+1) := by
  intro ε d ρ Kmax U γ g HT HS hMom
  let S := Ioo (-b) b
  let μ₀ : Measure ℝ := volume.restrict S
  let ω := physicalMellinExpWeight q d ε
  let F (z : ℂ) := z^p*(kernelPolynomial c).eval z*ω z
  let gp (y : ℝ) := (γ y)^p*g y
  let A := cauchyArcCauchyScale 1
  let B (w : ℂ) := A*cauchySourceTransform μ₀ γ gp w
  let R₀ := max 1 (2*Kmax)
  let K₀ := 2*‖A‖*(∫ y, ‖gp y‖ ∂μ₀)
  have he := And.intro HS.graph.left_end HS.graph.right_end
  have hχ := HS.graph.graph_cont
  have hγ : Continuous γ := physicalMomentPoint_continuous hχ he
  have hRays : cauchyD7VerticalRays a b⊆range γ := actual_upward_tail_carrier_subset he
  have hε : 0<ε := inv_pos.mpr (mellinW_spec hq hX).1
  have hqR : 0<(q:ℝ) := by exact_mod_cast hq
  have hd : 0<d := mul_pos (mul_pos (by norm_num) hqR) hε
  have hρ : 0≤ρ := by dsimp only [ρ]; positivity
  have hPos := mul_nonneg hd.le hρ
  have hA : 128<d*a := by nlinarith only [HT.guarded_disk_margin,hPos]
  have hGI (j : ℕ) : Integrable (fun y => (γ y)^j*g y) :=
    physicalMellin_weightedSource_integrable_of_tube hq t hX c HT HS j
  have hRow (w : ℂ) (hw : w∉range γ) (j : ℕ) :
      Integrable (fun y => (γ y)^j*g y/(γ y-w)) :=
    integrable_physicalMoment_div_of_off_source hχ he (hGI j) hw
  have hR₀ : 0<R₀ := (by norm_num : (0:ℝ)<1).trans_le (le_max_left _ _)
  have hK₀ : 0≤ K₀ := mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg _))
    (integral_nonneg fun _ => norm_nonneg _)
  have hMid : ∀ᵐ y ∂μ₀, ‖γ y‖≤Kmax := by
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=S) measurableSet_Ioo] with y hy
    have hy' : y∈Ioo (-b) b := hy
    have hcut : cartPoint (χ y) y∈curvedCut b χ :=
      ⟨by simpa only [cartPoint_im] using Ioo_subset_Icc_self hy',
        by simp only [cartPoint_re,cartPoint_im]⟩
    simpa only [γ,physicalMomentPoint,if_pos hy'] using (HT.cut_geometry.pointwise _ hcut).2.2
  have hB (w : ℂ) (hw : R₀≤‖w‖) :
      ‖B w‖≤K₀/‖w‖ :=
    (cauchyD7_boundedContribution_farField (μ:=μ₀) (γ:=γ) (g:=gp) (M:=Kmax) (w:=w)
      hγ.measurable (hGI p).integrableOn
      hMid (hR₀.trans_le hw) ((le_max_right _ _).trans hw)).2
  have hSplit (w : ℂ) (hw : w∉range γ) :
      A*cauchySourceTransform volume γ gp w=B w+cauchyD7UpwardVerticalTails a b F w := by
    have hWhole := physicalMoment_weighted_integral_tail_split (a:=a) (b:=b) (χ:=χ)
      (χ':=deriv χ) (P:=kernelPolynomial c) (ω:=ω) HS.graph.height_pos p w (hRow w hw p)
    have hMiddle :
        cauchySourceTransform μ₀ γ gp w =
          ∫ y in S, F (cartPoint (χ y) y)*(((deriv χ y:ℝ):ℂ)+I)/(cartPoint (χ y) y-w) := by
      unfold cauchySourceTransform μ₀
      apply setIntegral_congr_fun measurableSet_Ioo
      intro y hy
      have hy' : y∈Ioo (-b) b := hy
      simp only [gp,γ,g,F,physicalMomentPoint,physicalMomentDensity,physicalMomentTangent,
        if_pos hy'] <;> ring
    have hv (y : ℝ) : cartPoint a y=cauchyD7VerticalPoint a y := by
      unfold cartPoint cauchyD7VerticalPoint
      ring
    change (∫ y, gp y/(γ y-w)) = _ at hWhole
    rw [←hMiddle] at hWhole
    simp only [hv] at hWhole
    change A*(∫ y, gp y/(γ y-w)) = _
    rw [hWhole]
    unfold B cauchyD7UpwardVerticalTails cauchyD7UpwardUpper cauchyD7UpwardLower A
    ring
  let r := (d*a-128)/(2*d)
  have hr : 0<r := div_pos (sub_pos.mpr hA) (by positivity)
  have hDr : d*r=(d*a-128)/2 := by dsimp [r]; field_simp [hd.ne'] <;> ring
  have hClear : 128<d*(a-r) := by nlinarith only [hA,hDr]
  obtain ⟨hStrip,Ks,hKs,hEst⟩ :=
    physicalMellinExpWeight_weighted_strip hq p (kernelPolynomial c) t a hr hX hClear
  obtain ⟨Rt,Kt,hRt,hKt,hTail⟩ :=
    cauchyD7_upwardVerticalTails_farField_of_strip (b:=b) (F:=F) hr hKs hStrip hEst
  have hTail' : ∃ R K : ℝ, 0<R ∧ 0≤K ∧ ∀ w : ℂ, R≤‖w‖ →
      w∉cauchyD7VerticalRays a b →
      ‖cauchyD7UpwardVerticalTails a b F w‖≤K/‖w‖ :=
    ⟨Rt,‖A‖*Kt,hRt,mul_nonneg (norm_nonneg _) hKt,fun w hw hw' => (hTail w hw hw').2⟩
  exact cauchyD7_globalMoments_farField_of_tail_split hR₀ hK₀ hRays hMom
    (fun w _ hw j _ => hRow w hw j) (fun w hw _ => hB w hw)
      (fun w _ hw => hSplit w hw) hTail'

end

#print axioms Nuttall.DeficitI.physicalMellinExpWeight_weighted_strip
#print axioms Nuttall.DeficitI.actual_mellin_source_D7_farField

end Nuttall.DeficitI
