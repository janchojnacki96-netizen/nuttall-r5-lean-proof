import Nuttall.DeficitIMellinPhysicalMomentRegularity
import Nuttall.DeficitIPhysicalMomentSourceGeometry
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-!
Weighted integrability for the same physical Mellin source through
j=p, including the coefficient which is not an annihilating moment.
The tail split uses the original real heights and upward tangents.
-/
namespace Nuttall.DeficitI

open Complex MeasureTheory Set Filter
open Nuttall.DeficitI.TruncatedDeformation Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.SzegoLocalTubeBound Nuttall.DeficitI.SzegoPhysicalTube
open Nuttall.DeficitI.PhysicalCutClearance Nuttall.DeficitI.OuterLog
open Nuttall.DeficitI.HomogeneousRow
open scoped Interval

noncomputable section

set_option autoImplicit false

/-- The actual B42 source has every fixed polynomial moment in L¹.
In particular j=p is covered without asserting its vanishing. -/
theorem physicalMellin_weightedSource_integrable_of_tube
    {q : ℕ} (hq : 0<q) (t : ℝ) (hX : 0<Real.pi*Real.exp (4*t))
    {a b Xr δ L M : ℝ} {χ : ℝ→ℝ} {p : ℕ} (c : Fin p → ℂ) :
    let ε := (mellinW q (Real.pi*Real.exp (4*t)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let ρ := 1/(Real.log (q:ℝ))^2
    let Kmax := Xr+endpointRMax (9/4-2*Real.log 2)
    let U := physicalCutTube (curvedCut b χ) (M*ρ)
    PhysicalCutTubeClearance a δ Kmax d ρ M 128 (curvedCut b χ) →
    SzegoLocalTubeData a b Xr L (δ/2) (physicalSzegoDerivativeCap δ)
      (physicalSzegoValueCap δ Kmax) χ (deriv χ) (weightLog d)
      U (physicalWeightLogDomain d) (physicalSzegoGuard a) →
    ∀ j : ℕ,
      let γ := physicalMomentPoint a b χ
      let g := physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
        (physicalMellinExpWeight q d ε)
      Integrable (fun y => (γ y)^j*g y) := by
  intro ε d ρ Kmax U HT HS j γ g
  let ω := physicalMellinExpWeight q d ε
  let F (z : ℂ) := z^j*(kernelPolynomial c).eval z*ω z
  let f (y : ℝ) := F (cartPoint (χ y) y)*(((deriv χ y:ℝ):ℂ)+I)
  let v (y : ℝ) := F (cartPoint a y)*I
  let S := Ioo (-b) b
  let V := {z : ℂ | 128<d*z.re}
  have hε : 0<ε := inv_pos.mpr (mellinW_spec hq hX).1
  have hqR : 0<(q:ℝ) := by exact_mod_cast hq
  have hd : 0<d := mul_pos (mul_pos (by norm_num) hqR) hε
  have hρ : 0≤ρ := by dsimp only [ρ]; positivity
  have hPos := mul_nonneg hd.le hρ
  have hA : 128<d*a := by nlinarith only [HT.guarded_disk_margin,hPos]
  have hω : DifferentiableOn ℂ ω V := physicalMellinExpWeight_differentiableOn hq t hX
  have hP : DifferentiableOn ℂ (kernelPolynomial c).eval V :=
    fun _ _ => (kernelPolynomial c).differentiableAt.differentiableWithinAt
  have hF : DifferentiableOn ℂ F V := ((differentiableOn_id.pow j).mul hP).mul hω
  have hPath (y : ℝ) (hy : y∈Icc (-b) b) : cartPoint (χ y) y∈V := by
    have hCut : cartPoint (χ y) y∈curvedCut b χ :=
      ⟨by simpa only [cartPoint_im] using hy,by simp only [cartPoint_re,cartPoint_im]⟩
    exact hA.trans_le (mul_le_mul_of_nonneg_left (HT.cut_geometry.pointwise _ hCut).1 hd.le)
  have hMid : IntervalIntegrable f volume (-b) b :=
    physicalMoment_graph_intervalIntegrable (a:=a) HS.graph.height_pos.le HS.graph.graph_cont
      HS.graph.graph_deriv_cont HS.graph.graph_deriv_bound hPath hF.continuousOn
  have hMono (k : Fin p) :
      Integrable (fun y : ℝ => (cartPoint a y)^(j+k.val)*ω (cartPoint a y)) :=
    physical_mellin_straight_monomial_integrable hq (j+k.val) t a hX hA.le
  have hVert : Integrable v := (physicalMoment_line_eq_finite_sum c j hMono).1
  have hbb : -b≤b := by linarith only [HS.graph.height_pos]
  have hFi : IntegrableOn f S :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hbb (by finiteness) (by finiteness)).mp hMid
  have hVi : IntegrableOn v Sᶜ := hVert.integrableOn
  have hBoth : Integrable (S.piecewise f v) := by
    rw [←Set.indicator_add_compl_eq_piecewise]
    exact (hFi.integrable_indicator measurableSet_Ioo).add
      (hVi.integrable_indicator measurableSet_Ioo.compl)
  refine hBoth.congr (ae_of_all _ fun y => ?_)
  by_cases hy : y∈Ioo (-b) b <;>
    simp [γ,g,physicalMomentDensity,physicalMomentPoint,physicalMomentTangent,
      hy,S,Set.piecewise,f,v,F] <;> ring

/-- At a fixed off-source point the genuine Cauchy denominators
preserve L¹ for every weighted moment already integrable. -/
theorem integrable_physicalMoment_div_of_off_source
    {a b : ℝ} {χ : ℝ→ℝ} {f : ℝ→ℂ} {w : ℂ}
    (hχ : ContinuousOn χ (Icc (-b) b)) (hends : χ (-b)=a ∧ χ b=a)
    (hf : Integrable f) (hw : w∉range (physicalMomentPoint a b χ)) :
    Integrable (fun y => f y/(physicalMomentPoint a b χ y-w)) := by
  obtain ⟨η,hη,hgap⟩ := physicalMomentPoint_gap_off_range hχ hends hw
  have hγ := physicalMomentPoint_continuous hχ hends
  have hm : AEStronglyMeasurable (fun y => f y/(physicalMomentPoint a b χ y-w)) volume :=
    by
      simpa only [div_eq_mul_inv,Pi.mul_def,Pi.inv_apply,Pi.sub_apply] using
        hf.aestronglyMeasurable.mul ((hγ.sub continuous_const).measurable.inv.aestronglyMeasurable)
  refine (hf.norm.const_mul η⁻¹).mono' hm (ae_of_all _ fun y => ?_)
  rw [norm_div]
  calc
    _ ≤ ‖f y‖/η := div_le_div_of_nonneg_left (norm_nonneg _) hη (hgap y)
    _ = η⁻¹*‖f y‖ := by rw [div_eq_mul_inv,mul_comm]

/-- Literal decomposition of the weighted source Cauchy integral.
Endpoints belong to the closed parameter pieces and have zero mass.
Both vertical terms retain the upward factor i, including the lower
tail; an outside Cauchy scale can be multiplied through afterwards. -/
theorem physicalMoment_weighted_integral_tail_split
    {a b : ℝ} {χ χ' : ℝ→ℝ} {P : Polynomial ℂ} {ω : ℂ→ℂ}
    (hb : 0<b) (j : ℕ) (w : ℂ) :
    let γ := physicalMomentPoint a b χ
    let g := physicalMomentDensity a b χ χ' P ω
    let F (z : ℂ) := z^j*P.eval z*ω z
    let J (y : ℝ) := (γ y)^j*g y/(γ y-w)
    Integrable J →
      (∫ y, J y) =
        (∫ y in Ioo (-b) b, F (cartPoint (χ y) y)*((χ' y:ℂ)+I)/(cartPoint (χ y) y-w)) +
          ((∫ y in Ioi b, I*F (cartPoint a y)/(cartPoint a y-w)) +
            (∫ y in Iio (-b), I*F (cartPoint a y)/(cartPoint a y-w))) := by
  intro γ g F J hJ
  let S := Ioo (-b) b
  have hComp : Sᶜ=Ici b∪Iic (-b) := by
    ext y
    change (¬ (-b<y ∧ y<b)) ↔ b≤y ∨ y≤ -b
    constructor
    · intro hn
      rcases le_or_gt y (-b) with hl|hl
      · exact Or.inr hl
      · exact Or.inl (le_of_not_gt (fun hr => hn ⟨hl,hr⟩))
    · rintro (h|h) ⟨hl,hr⟩
      · exact (not_lt_of_ge h) hr
      · exact (not_lt_of_ge h) hl
  have hDis : Disjoint (Ici b) (Iic (-b)) := by
    apply Set.disjoint_left.2
    intro y hy hny
    have h₁ : b≤y := hy
    have h₂ : y≤ -b := hny
    linarith only [hb,h₁,h₂]
  have H := integral_add_compl (s:=S) measurableSet_Ioo hJ
  rw [hComp,setIntegral_union hDis measurableSet_Iic hJ.integrableOn hJ.integrableOn] at H
  have hMiddle :
      (∫ y in S, J y) =
        ∫ y in S, F (cartPoint (χ y) y)*((χ' y:ℂ)+I)/(cartPoint (χ y) y-w) := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro y hy
    have hy' : y∈Ioo (-b) b := hy
    simp only [J,γ,g,F,physicalMomentPoint,physicalMomentDensity,physicalMomentTangent,if_pos hy'] <;> ring
  have hTail (y : ℝ) (hy : y∉Ioo (-b) b) :
      J y = I*F (cartPoint a y)/(cartPoint a y-w) := by
    simp only [J,γ,g,F,physicalMomentPoint,physicalMomentDensity,physicalMomentTangent,if_neg hy] <;> ring
  have hUp : (∫ y in Ici b, J y) = ∫ y in Ioi b, I*F (cartPoint a y)/(cartPoint a y-w) := by
    rw [integral_Ici_eq_integral_Ioi]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro y hy
    exact hTail y (fun h => (not_lt_of_ge (mem_Ioi.mp hy).le) h.2)
  have hDown : (∫ y in Iic (-b), J y) = ∫ y in Iio (-b), I*F (cartPoint a y)/(cartPoint a y-w) := by
    rw [integral_Iic_eq_integral_Iio]
    apply setIntegral_congr_fun measurableSet_Iio
    intro y hy
    exact hTail y (fun h => (not_lt_of_ge (mem_Iio.mp hy).le) h.1)
  rw [hMiddle,hUp,hDown] at H
  exact H.symm

end

#print axioms Nuttall.DeficitI.physicalMellin_weightedSource_integrable_of_tube
#print axioms Nuttall.DeficitI.integrable_physicalMoment_div_of_off_source
#print axioms Nuttall.DeficitI.physicalMoment_weighted_integral_tail_split

end Nuttall.DeficitI
