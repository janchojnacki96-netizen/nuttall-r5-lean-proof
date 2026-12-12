import Nuttall.DeficitIMellinPhysicalVerticalMoments
import Nuttall.DeficitICauchyRayScaledMellinAdapter
import Nuttall.DeficitIPhysicalMomentPrimitive
import Nuttall.DeficitISzegoLocalTubeBound
import Nuttall.DeficitISzegoPhysicalTube
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

/-! The analytic and L¹ inputs for the existing physical D1 source
deformation, and its application on the same B42 cut. -/
namespace Nuttall.DeficitI

open Complex MeasureTheory Set Filter Polynomial
open Nuttall.DeficitI.OuterLog Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.RightStripGlobalGraphEnds Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.SzegoLocalTubeBound Nuttall.DeficitI.SzegoPhysicalTube
open Nuttall.DeficitI.PhysicalCutClearance Nuttall.DeficitI.HomogeneousRow
open scoped Interval

noncomputable section

set_option autoImplicit false

def physicalMellinExpWeight (q : ℕ) (d ε : ℝ) (w : ℂ) : ℂ :=
  Complex.exp (weightLog d w-(q:ℂ)*physicalMellinPotential ε w)

private theorem thin_mellin_strip {d a : ℝ} (hd : 0<d) (hda : 1<d*a) :
    ∃ r : ℝ, 0<r ∧ 1<d*(a-r) := by
  let r := (d*a-1)/(2*d)
  have hr : 0<r := div_pos (sub_pos.mpr hda) (by positivity)
  have hDr : d*r=(d*a-1)/2 := by dsimp [r]; field_simp [hd.ne'] <;> ring
  exact ⟨r,hr,by nlinarith only [hda,hDr]⟩

private theorem raw_mellin_analyticAt {d : ℝ} (hd : 0<d)
    (q : ℕ) (t : ℝ) {w : ℂ} (hw : 1<d*w.re) :
    AnalyticAt ℂ (scaledMellinWeight q t d) w := by
  obtain ⟨r,hr,hcr⟩ := thin_mellin_strip hd hw
  obtain ⟨hF,_⟩ :=
    cauchyRay_scaledMellinWeight_weighted_strip (1:Polynomial ℂ) 0 q t (o:=w) hd hr hcr
  have h0 : w∈{z : ℂ | |z.re-w.re|≤r} := by
    simpa only [mem_setOf_eq,sub_self,abs_zero] using hr.le
  simpa only [pow_zero,Polynomial.eval_one,one_mul] using hF w h0

/-- On the open B42 half-plane, the exact weight identity transfers
analytic regularity of the raw weight to the physical potential. -/
theorem physicalMellinExpWeight_differentiableOn {q : ℕ} (hq : 0<q)
    (t : ℝ) (hX : 0<Real.pi*Real.exp (4*t)) :
    let ε := (mellinW q (Real.pi*Real.exp (4*t)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    DifferentiableOn ℂ (physicalMellinExpWeight q d ε) {w : ℂ | 128<d*w.re} := by
  intro ε d
  have hε : 0<ε := inv_pos.mpr (mellinW_spec hq hX).1
  have hqR : 0<(q:ℝ) := by exact_mod_cast hq
  have hd : 0<d := mul_pos (mul_pos (by norm_num) hqR) hε
  have H : DifferentiableOn ℂ (scaledMellinWeight q t d) {w : ℂ | 128<d*w.re} := by
    intro w hw
    exact (raw_mellin_analyticAt hd q t
      ((by norm_num : (1:ℝ)<128).trans (show 128<d*w.re from hw))).differentiableAt.differentiableWithinAt
  apply H.congr
  intro w hw
  exact (scaledMellinWeight_eq_physical_exp (w:=w) hq t hX
    (show 128<d*w.re from hw).le).symm

private theorem raw_mellin_straight_monomial_integrable
    {a d : ℝ} (hd : 0<d) (hda : 1<d*a) (q j : ℕ) (t : ℝ) :
    Integrable (fun y : ℝ => (cartPoint a y)^j*scaledMellinWeight q t d (cartPoint a y)) := by
  obtain ⟨r,hr,hcr⟩ := thin_mellin_strip hd hda
  let F (w : ℂ) := w^j*scaledMellinWeight q t d w
  let f (y : ℝ) := F (cartPoint a y)
  obtain ⟨HF,⟨A,hA,hTail⟩⟩ :=
    cauchyRay_scaledMellinWeight_weighted_strip (1:Polynomial ℂ) j q t (o:=(a:ℂ))
      hd hr (by simpa only [Complex.ofReal_re] using hcr)
  have Hf : AnalyticOnNhd ℂ F {z : ℂ | |z.re-(a:ℂ).re|≤r} := by
    simpa only [F,Polynomial.eval_one,mul_one] using HF
  have hm (y : ℝ) : cartPoint a y∈{z : ℂ | |z.re-(a:ℂ).re|≤r} := by
    simpa only [mem_setOf_eq,cartPoint_re,Complex.ofReal_re,sub_self,abs_zero] using hr.le
  have hp (y : ℝ) (hy : 1≤|y|) : ‖f y‖≤A/|y|^2 := by
    have H := hTail (cartPoint a y) (hm y) (by simpa only [cartPoint_im] using hy)
    simpa only [f,F,Polynomial.eval_one,mul_one,cartPoint_im] using H
  have hγ : Continuous (cartPoint a) := by unfold cartPoint; fun_prop
  have hc : Continuous f :=
    continuous_iff_continuousAt.mpr (fun y => (Hf _ (hm y)).continuousAt.comp hγ.continuousAt)
  obtain ⟨B,hB⟩ := (isCompact_Icc (a:=(-1:ℝ)) (b:=1)).exists_bound_of_continuousOn hc.continuousOn
  have hB₀ : 0≤B := (norm_nonneg _).trans (hB 0 (by norm_num : (0:ℝ)∈Icc (-1) 1))
  let K := 2*max A B
  have hInt : Integrable (fun y : ℝ => K*(1+y^2)⁻¹) := integrable_inv_one_add_sq.const_mul K
  refine hInt.mono' hc.aestronglyMeasurable (ae_of_all _ fun y => ?_)
  by_cases hy : 1≤|y|
  · have hY : 1≤y^2 := by
      have E := pow_le_pow_left₀ (show (0:ℝ)≤1 by norm_num) hy 2
      simpa only [one_pow,sq_abs] using E
    calc
      ‖f y‖ ≤ A/|y|^2 := hp y hy
      _ = A/y^2 := by rw [sq_abs]
      _ ≤ K*(1+y^2)⁻¹ := by
        rw [←div_eq_mul_inv]
        apply (div_le_div_iff₀ (zero_lt_one.trans_le hY) (by positivity)).2
        have h₁ : A≤A*y^2 := by simpa using mul_le_mul_of_nonneg_left hY hA
        have h₂ : (2*A)*y^2≤K*y^2 := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (le_max_left A B) (by norm_num)) (sq_nonneg _)
        nlinarith only [h₁,h₂]
  · have hyy : |y|≤1 := (lt_of_not_ge hy).le
    have hyB : y∈Icc (-1:ℝ) 1 := abs_le.mp hyy
    have hY : y^2≤1 := by
      have E := pow_le_pow_left₀ (abs_nonneg y) hyy 2
      simpa only [one_pow,sq_abs] using E
    calc
      ‖f y‖ ≤ B := hB y hyB
      _ ≤ K*(1+y^2)⁻¹ := by
        rw [←div_eq_mul_inv]
        apply (le_div_iff₀ (by positivity)).2
        have h₁ := mul_le_mul_of_nonneg_left (show (1:ℝ)+y^2≤2 by linarith only [hY]) hB₀
        have h₂ : 2*B≤K := mul_le_mul_of_nonneg_left (le_max_right A B) (by norm_num)
        nlinarith only [h₁,h₂]

theorem physical_mellin_straight_monomial_integrable {q : ℕ} (hq : 0<q)
    (j : ℕ) (t a : ℝ) (hX : 0<Real.pi*Real.exp (4*t)) :
    let ε := (mellinW q (Real.pi*Real.exp (4*t)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    128≤d*a →
      Integrable (fun y : ℝ => (cartPoint a y)^j*physicalMellinExpWeight q d ε (cartPoint a y)) := by
  intro ε d hA
  have hε : 0<ε := inv_pos.mpr (mellinW_spec hq hX).1
  have hqR : 0<(q:ℝ) := by exact_mod_cast hq
  have hd : 0<d := mul_pos (mul_pos (by norm_num) hqR) hε
  refine (raw_mellin_straight_monomial_integrable hd
    ((by norm_num : (1:ℝ)<128).trans_le hA) q j t).congr ?_
  filter_upwards with y
  have hWy : 128≤d*(cartPoint a y).re := by simpa only [cartPoint_re] using hA
  have hW : scaledMellinWeight q t d (cartPoint a y)=
      physicalMellinExpWeight q d ε (cartPoint a y) :=
    scaledMellinWeight_eq_physical_exp (w:=cartPoint a y) hq t hX hWy
  exact congrArg (fun v : ℂ => (cartPoint a y)^j*v) hW

theorem physicalVerticalMellinMoment_eq_normalizedStraightMoment
    (q j : ℕ) (a d ε : ℝ) :
    physicalVerticalMellinMoment q j a d ε=
      normalizedStraightMoment (physicalMellinExpWeight q d ε) a j := by
  have h (y : ℝ) : LimitTwo.mellinLinePoint a y=cartPoint a y := by
    unfold LimitTwo.mellinLinePoint cartPoint
    rw [mul_comm (y:ℂ) Complex.I]
  simp only [physicalVerticalMellinMoment,normalizedStraightMoment,physicalMellinExpWeight,h]

/-- The guarded disk controls the vertical Mellin axis at any
nonnegative radius. It does not choose the radius. -/
theorem strict_mellin_axis_clearance_of_nonneg_radius
    {a δ Kmax d ρ M : ℝ} {K : Set ℂ}
    (HT : PhysicalCutTubeClearance a δ Kmax d ρ M 128 K)
    (hd : 0 ≤ d) (hρ : 0 ≤ ρ) : 128 < d*a := by
  have hPos := mul_nonneg hd hρ
  nlinarith only [HT.guarded_disk_margin,hPos]

/-- A zero of the literal Wronskian gives an annihilating row on
the actual graph and its two vertical rays. Only the graph data
and the Mellin half-plane margin enter the deformation argument. -/
theorem actual_mellin_graph_hMom_of_wronskian_zero
    {q : ℕ} (hq : 0<q) (p : ℕ) (t : ℝ)
    (hX : 0<Real.pi*Real.exp (4*t)) {a b Xr L : ℝ} {χ : ℝ → ℝ} :
    let ε := (mellinW q (Real.pi*Real.exp (4*t)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    128 < d*a →
    SzegoRegularizedTrace.SzegoData a b Xr L 1 χ (deriv χ) (fun z : ℂ => z) univ →
    wronskian (psi (2*q)) p t=0 →
      ∃ c : Fin p → ℂ, c≠0 ∧
        ∀ j < p,
          let γ := physicalMomentPoint a b χ
          let g := physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
            (physicalMellinExpWeight q d ε)
          Integrable (fun y => (γ y)^j*g y) ∧ (∫ y, (γ y)^j*g y)=0 := by
  intro ε d hA HG hZero
  let ω := physicalMellinExpWeight q d ε
  have hε : 0<ε := inv_pos.mpr (mellinW_spec hq hX).1
  have hqR : 0<(q:ℝ) := by exact_mod_cast hq
  have hd : 0<d := mul_pos (mul_pos (by norm_num) hqR) hε
  have Hdet := (wronskian_eq_zero_iff_physical_vertical_det_eq_zero hq p t a hX hA.le).mp hZero
  have HM : (Matrix.of fun i j : Fin p => physicalVerticalMellinMoment q (i.val+j.val) a d ε) =
      Matrix.of (fun i j : Fin p => normalizedStraightMoment ω a (i.val+j.val)) := by
    ext i j
    change physicalVerticalMellinMoment q (i.val+j.val) a d ε =
      normalizedStraightMoment ω a (i.val+j.val)
    exact physicalVerticalMellinMoment_eq_normalizedStraightMoment q (i.val+j.val) a d ε
  rw [HM] at Hdet
  obtain ⟨c,hc,hKer⟩ := right_kernel_of_det_zero _ Hdet
  have hb := HG.height_pos
  have haX : a≤Xr := by
    have h0 : (0:ℝ)∈Ioo (-b) b := ⟨neg_lt_zero.mpr hb,hb⟩
    exact (HG.graph_value 0 h0).1.le.trans (HG.graph_value 0 h0).2
  have hχRect (y : ℝ) (hy : y∈Icc (-b) b) : χ y∈Icc a Xr := by
    by_cases hl : y= -b
    · rw [hl,HG.left_end]
      exact ⟨le_rfl,haX⟩
    by_cases hr : y=b
    · rw [hr,HG.right_end]
      exact ⟨le_rfl,haX⟩
    have hy' : y∈Ioo (-b) b :=
      ⟨lt_of_le_of_ne hy.1 (Ne.symm hl),lt_of_le_of_ne hy.2 hr⟩
    have H := HG.graph_value y hy'
    exact ⟨H.1.le,H.2⟩
  refine ⟨c,hc,physicalMoment_hMom_of_D1 hb.le HG.graph_cont
      ⟨HG.left_end,HG.right_end⟩ HG.graph_deriv c hKer ?_⟩
  intro j hj F
  let V := {z : ℂ | 128<d*z.re}
  have hω : DifferentiableOn ℂ ω V := physicalMellinExpWeight_differentiableOn hq t hX
  have hP : DifferentiableOn ℂ (kernelPolynomial c).eval V :=
    fun _ _ => (kernelPolynomial c).differentiableAt.differentiableWithinAt
  have hF : DifferentiableOn ℂ F V := ((differentiableOn_id.pow j).mul hP).mul hω
  have hPath (y : ℝ) (hy : y∈Icc (-b) b) : cartPoint (χ y) y∈V := by
    change 128<d*(cartPoint (χ y) y).re
    rw [cartPoint_re]
    exact hA.trans_le (mul_le_mul_of_nonneg_left (hχRect y hy).1 hd.le)
  have hD : 0<d/128 := by positivity
  have hDA : 1<(d/128)*a := by nlinarith only [hA]
  have hF' : DifferentiableOn ℂ F {z : ℂ | 1<(d/128)*z.re} := by
    apply hF.mono
    intro z hz
    change 1<(d/128)*z.re at hz
    change 128<d*z.re
    nlinarith only [hz]
  refine ⟨fun k => physical_mellin_straight_monomial_integrable hq (j+k.val) t a hX hA.le,
    physicalMoment_graph_intervalIntegrable (a:=a) hb.le HG.graph_cont
      HG.graph_deriv_cont HG.graph_deriv_bound hPath hF.continuousOn,?_⟩
  exact physicalMoment_primitive_of_rightHalfPlane hD hDA haX hb.le hχRect hF'

/-- A D1 zero gives a genuine annihilating row for the actual B42
upward source (the finite graph and both tails together). The proof
uses the existing finite-middle deformation, with its hReg supplied
from the physical exponential weight and the same HT/HS. -/
theorem actual_mellin_tube_hMom_of_wronskian_zero
    {q : ℕ} (hq : 0<q) (p : ℕ) (t : ℝ)
    (hX : 0<Real.pi*Real.exp (4*t)) {a b u h R Xr δ L M : ℝ} :
    let X := Real.pi*Real.exp (4*t)
    let lam := (p:ℝ)/(q:ℝ)
    let ε := (mellinW q X hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let ρ := 1/(Real.log (q:ℝ))^2
    let χ := closedZeroCoordinate a b u h R lam ε Xr
    let Kmax := Xr+endpointRMax (9/4-2*Real.log 2)
    let U := physicalCutTube (curvedCut b χ) (M*ρ)
    PhysicalCutTubeClearance a δ Kmax d ρ M 128 (curvedCut b χ) →
    SzegoLocalTubeData a b Xr L (δ/2) (physicalSzegoDerivativeCap δ)
      (physicalSzegoValueCap δ Kmax) χ (deriv χ) (weightLog d)
      U (physicalWeightLogDomain d) (physicalSzegoGuard a) →
    wronskian (psi (2*q)) p t=0 →
      ∃ c : Fin p → ℂ, c≠0 ∧
        ∀ j < p,
          let γ := physicalMomentPoint a b χ
          let g := physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
            (physicalMellinExpWeight q d ε)
          Integrable (fun y => (γ y)^j*g y) ∧ (∫ y, (γ y)^j*g y)=0 := by
  intro X lam ε d ρ χ Kmax U HT HS hZero
  have hε : 0<ε := inv_pos.mpr (mellinW_spec hq hX).1
  have hqR : 0<(q:ℝ) := by exact_mod_cast hq
  have hd : 0<d := mul_pos (mul_pos (by norm_num) hqR) hε
  have hρ : 0≤ρ := by dsimp only [ρ]; positivity
  exact actual_mellin_graph_hMom_of_wronskian_zero
    (a:=a) (b:=b) (Xr:=Xr) (L:=L) (χ:=χ) hq p t hX
    (strict_mellin_axis_clearance_of_nonneg_radius HT hd.le hρ) HS.graph hZero

end

#print axioms Nuttall.DeficitI.physicalMellinExpWeight_differentiableOn
#print axioms Nuttall.DeficitI.physical_mellin_straight_monomial_integrable
#print axioms Nuttall.DeficitI.strict_mellin_axis_clearance_of_nonneg_radius
#print axioms Nuttall.DeficitI.actual_mellin_graph_hMom_of_wronskian_zero
#print axioms Nuttall.DeficitI.actual_mellin_tube_hMom_of_wronskian_zero

end Nuttall.DeficitI
