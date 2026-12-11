import Nuttall.DeficitIMellinActualLensRowIdentity
import Nuttall.DeficitIPhysicalCurvedGOffCut
import Nuttall.DeficitIPhysicalY2OffSourceHolomorphic
import Nuttall.DeficitIMellinPhysicalWeightedSource

/-! A common regular-arc row S, not a claimed trace at the nodes.
The open-sector label is still selected by the actual opened
lens, independently of the Airy exit-shift choice. -/
namespace Nuttall.DeficitI

open Complex Set Filter MeasureTheory
open Nuttall.DeficitI.HomogeneousRow Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.OuterLog Nuttall.DeficitI.LowerEndpointGraph
open Nuttall.DeficitI.PhysicalPhaseAdapter Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.RightStripBoundary Nuttall.DeficitI.PhysicalCutClearance
open Nuttall.DeficitI.SzegoLocalTubeBound Nuttall.DeficitI.SzegoPhysicalTube
open scoped Topology Matrix

noncomputable section

set_option autoImplicit false

/-- The actual C row S with the one fixed physical sector label
is continuous through a regular circle point, using the existing
B actual Y₂ derivative, not another Cauchy operator. A label
known constant in an open sector then uses this same S on both
sides of the circle. -/
theorem actual_mellin_lensRow_continuousAt_regular_circle
    {q p : ℕ} (hq : 0<q) (hq₁ : 1<q) (t : ℝ) (hX : 0<Real.pi*Real.exp (4*t))
    {a b u h R lam Xr δ L M σ : ℝ} {χ : ℝ→ℝ}
    (c : Fin p→ℂ) (region : Option Bool) (ell : ℂ) {w : ℂ}
    (hσ : σ=1 ∨ σ= -1) :
    let ε := (mellinW q (Real.pi*Real.exp (4*t)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let ρ := 1/(Real.log (q:ℝ))^2
    let Kmax := Xr+endpointRMax (9/4-2*Real.log 2)
    let U := physicalCutTube (curvedCut b χ) (M*ρ)
    PhaseData a b u h R lam ε →
    PhysicalCutTubeClearance a δ Kmax d ρ M 128 (curvedCut b χ) →
    SzegoLocalTubeData a b Xr L (δ/2) (physicalSzegoDerivativeCap δ)
      (physicalSzegoValueCap δ Kmax) χ (deriv χ) (weightLog d)
      U (physicalWeightLogDomain d) (physicalSzegoGuard a) →
    ρ<b → ‖w-cartPoint a (σ*b)‖=ρ → w∉range (physicalMomentPoint a b χ) →
    ContinuousAt (physicalMellinLensRow region q p a b u h R lam d ε χ c ell) w := by
  intro ε d ρ Kmax U DP HT HS hρb hCircle hOff
  let z₀ := cartPoint a (σ*b)
  have hχc := HS.graph.graph_cont
  have hL := HS.graph.left_end
  have hR := HS.graph.right_end
  have hχ (y : ℝ) (hy : y∈Ioo (-b) b) : a<χ y := (HS.graph.graph_value y hy).1
  have hχl (y : ℝ) (hy : y∈Ioo (-b) b) : a≤χ y := (hχ y hy).le
  have hEnds : χ (-b)=a ∧ χ b=a := ⟨hL,hR⟩
  have hCut : w∉curvedCut b χ := by
    intro H
    apply hOff
    rw [physicalMomentPoint_range_eq hEnds]
    exact Or.inl H
  have hε : 0<ε := inv_pos.mpr (mellinW_spec hq hX).1
  have hq₀ : 0<(q:ℝ) := by exact_mod_cast hq
  have hd : 0<d := mul_pos (mul_pos (by norm_num) hq₀) hε
  have hqR : (1:ℝ)<q := by exact_mod_cast hq₁
  have hρ : 0<ρ := div_pos zero_lt_one (sq_pos_of_pos (Real.log_pos hqR))
  have hda : (128:ℝ)≤d*a := HT.guarded_disk_margin.le.trans
    (mul_le_mul_of_nonneg_left (by linarith only [DP.a_nonneg,hρ]) hd.le)
  have hIm : w.im≠0 := by
    intro h
    have H := Complex.abs_im_le_norm (w-z₀)
    rw [Complex.sub_im,show z₀.im=σ*b from cartPoint_im _ _,h,zero_sub,abs_neg,
      show ‖w-z₀‖=ρ from hCircle] at H
    have h' : |σ*b|=b := by
      rw [abs_mul,abs_of_pos DP.b_pos]
      rcases hσ with hS|hS <;> simp [hS]
    rw [h'] at H
    exact (not_le_of_gt hρb) H
  have hwClear : (128:ℝ)<d*w.re := by
    have H := Complex.abs_re_le_norm (w-z₀)
    rw [Complex.sub_re,show z₀.re=a from cartPoint_re _ _,
      show ‖w-z₀‖=ρ from hCircle] at H
    have hRw : a/2-ρ≤w.re := by linarith only [(abs_le.mp H).1,DP.a_nonneg]
    exact HT.guarded_disk_margin.trans_le (mul_le_mul_of_nonneg_left hRw hd.le)
  let G (z : ℂ) := localG u h R lam ε z (rootSheet a u z (curvedRoot a b χ z))
  let φ (z : ℂ) := phaseWithRoot a u h R lam ε z (curvedRoot a b χ z)
  let f (z : ℂ) := Complex.exp (weightLog d z)
  let Y (z : ℂ) := physicalHomogeneousY c a b χ q t d z
  let S (z : ℂ) := physicalYUSRow region q ell (G z) (f z) (φ z) (Y z 0) (Y z 1)
  let g (z : ℂ) := (q:ℂ)*(G z-ell/2)
  let α (z : ℂ) := physicalSLensCoefficient region q (f z) (φ z)
  obtain ⟨hGa,hφa⟩ := actual_curvedG_and_phase_analytic_nonreal_off_cut
    (h:=h) (R:=R) (lam:=lam) (ε:=ε) DP.b_pos DP.u_pos hχc hL hR hχ hCut hIm
  have hGc : ContinuousAt G w := hGa.continuousAt
  have hφ : ContinuousAt φ w := hφa.continuousAt
  have hf : ContinuousAt f w := (weightLog_hasDerivAt hd hwClear.le).continuousAt.cexp
  have hfi : ContinuousAt (fun z => (f z)⁻¹) w := hf.inv₀ (Complex.exp_ne_zero _)
  have hEp : ContinuousAt (fun z => Complex.exp (g z)) w := by unfold g; fun_prop
  have hEm : ContinuousAt (fun z => Complex.exp (-g z)) w := by unfold g; fun_prop
  have hPhaseExp : ContinuousAt (fun z => Complex.exp (-((q:ℂ)*φ z))) w := by fun_prop
  have hα : ContinuousAt α w := by
    cases region with
    | none => exact continuousAt_const
    | some v =>
      cases v
      · exact hfi.mul hPhaseExp
      · exact (hfi.mul hPhaseExp).neg
  have hNum := actualMellin_rawDensity_eq_physicalDensity hq t hX c hχl hda
  have hInt : Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
      (scaledMellinWeight q t d)) := by
    rw [hNum]
    simpa only [pow_zero,one_mul] using
      physicalMellin_weightedSource_integrable_of_tube hq t hX c HT HS 0
  have hY₁ : ContinuousAt (fun z => Y z 0) w := by
    simpa only [Y,physicalHomogeneousY_first] using (kernelPolynomial c).continuous.continuousAt
  have hY₂ : ContinuousAt (fun z => Y z 1) w :=
    (physicalY2_hasDerivAt_off_actual_source c DP.b_pos hχc hEnds hOff hInt).continuousAt
  have hComp₁ : (fun z => S z 0) =
      (fun z => Y z 0*Complex.exp (-g z)+(Y z 1*Complex.exp (g z))*α z) := by
    funext z
    exact (physicalYUSRow_entries region q ell (G z) (f z) (φ z) (Y z 0) (Y z 1)).1
  have hComp₂ : (fun z => S z 1) = (fun z => Y z 1*Complex.exp (g z)) := by
    funext z
    exact (physicalYUSRow_entries region q ell (G z) (f z) (φ z) (Y z 0) (Y z 1)).2
  have hS : ContinuousAt S w := by
    apply continuousAt_pi.2
    intro i
    fin_cases i
    · change ContinuousAt (fun z => S z 0) w
      rw [hComp₁]
      exact (hY₁.mul hEm).add ((hY₂.mul hEp).mul hα)
    · change ContinuousAt (fun z => S z 1) w
      rw [hComp₂]
      exact hY₂.mul hEp
  have hSame : physicalMellinLensRow region q p a b u h R lam d ε χ c ell=S := by
    funext z
    exact actualMellin_lensRow_eq_rawYUSRow hq t hX c hχl hda region ell z
  rwa [hSame]

end

#print axioms Nuttall.DeficitI.actual_mellin_lensRow_continuousAt_regular_circle

end Nuttall.DeficitI
