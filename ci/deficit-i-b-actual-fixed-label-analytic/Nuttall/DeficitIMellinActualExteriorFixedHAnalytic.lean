import Nuttall.DeficitIMellinActualFixedLabelSAnalytic
import Nuttall.DeficitIPhysicalUpperLowerRightPAnalytic

namespace Nuttall.DeficitI
open Complex Set MeasureTheory HomogeneousRow TruncatedDeformation CurvedRoot CurvedQuarterRoot
open SzegoLocalTubeBound SzegoRegularizedTrace SzegoInfinity PhysicalCutClearance OuterLog OuterModel
open scoped Matrix Topology
noncomputable section

/-- Literal exterior N-inverse entries are analytic off K. This
uses the checked analytic direct N and its exact determinant 1,
rather than a matrix inverse on an unverified domain. -/
theorem actual_mellin_outerModelInv_entry_analyticAt_off_cut
    {a b Xr δ Kmax d ρ M L η B G : ℝ} {χ : ℝ→ℝ} {U V W : Set ℂ}
    (hd : 0<d) (hρ : 0≤ρ)
    (HT : PhysicalCutTubeClearance a δ Kmax d ρ M 128 (curvedCut b χ))
    (HS : SzegoLocalTubeData a b Xr L η B G χ (deriv χ) (weightLog d) U V W)
    {w : ℂ} (hoff : w∉curvedCut b χ) (i j : Fin 2) :
    AnalyticAt ℂ (fun z => physicalMellinOuterModelInv a b d χ z i j) w := by
  let Dinf := szegoInfinity a b χ (deriv χ) (weightLog d)
  let T := fun z => curvedGamma a b χ z
  let D := fun z => szegoFunction a b χ (deriv χ) (weightLog d) z
  let N := fun z => outerModel Dinf (T z) (D z)
  let Q := fun z => !![N z 1 1,-N z 0 1;-N z 1 0,N z 0 0]
  have hAdj (z : ℂ) : physicalMellinOuterModelInv a b d χ z=Q z := by
    have hi := szegoInfinity_ne_zero a b χ (deriv χ) (weightLog d)
    have hg : T z≠0 := curvedGamma_ne_zero a b χ z
    have hdz : D z≠0 := Complex.exp_ne_zero _
    have hI := (outerModel_inverse Dinf (T z) (D z) hi hg hdz).2
    have hh := outerModel_det Dinf (T z) (D z) hi hg hdz
    change (N z).det=1 at hh
    rw [Matrix.det_fin_two] at hh
    have hQ : N z*Q z=1 := by
      ext k l
      fin_cases k <;> fin_cases l <;>
        simp [Q,Matrix.mul_apply,dotProduct,Fin.sum_univ_two,Matrix.one_fin_two]
        <;> nlinarith only [hh]
    change outerModelInv Dinf (T z) (D z)=Q z
    calc
      _ = outerModelInv Dinf (T z) (D z)*(N z*Q z) := by rw [hQ,mul_one]
      _ = (outerModelInv Dinf (T z) (D z)*N z)*Q z := by rw [mul_assoc]
      _ = _ := by rw [show outerModelInv Dinf (T z) (D z)*N z=1 from hI,one_mul]
  have hN (i j : Fin 2) : AnalyticAt ℂ (fun z => N z i j) w :=
    physical_upper_outerN_entry_analyticAt hd hρ HT HS hoff i j
  simp_rw [hAdj]
  fin_cases i <;> fin_cases j
  · exact hN 1 1
  · exact (hN 0 1).neg
  · exact (hN 1 0).neg
  · exact hN 0 0

/-- Interior analytic receipt for each literal canonical EXTERIOR
H label. A geometric band chooses the label; using the intrinsic
row and exact N⁻¹ thereafter does not depend on that band's chart
or native parameter. -/
theorem actual_mellin_exterior_fixed_label_H_entry_analyticAt_nonreal_off_source
    {q p : ℕ} (hq : 0<q) (τ : ℝ) (hX : 0<Real.pi*Real.exp (4*τ)) (c : Fin p→ℂ)
    {a b u h R lam dTube Xr Δ Kmax ρ M L η B G : ℝ} {χ : ℝ→ℝ} {w : ℂ}
    {U V W : Set ℂ}
    (hρ : 0≤ρ) (hb : 0<b) (hu : 0<u)
    (HT : PhysicalCutTubeClearance a Δ Kmax dTube ρ M 128 (curvedCut b χ))
    (HS : SzegoLocalTubeData a b Xr L η B G χ (deriv χ) (weightLog dTube) U V W)
    (hχ : ContinuousOn χ (Icc (-b) b)) (hEnds : χ (-b)=a ∧ χ b=a)
    (hRight : ∀ y∈Ioo (-b) b, a<χ y)
    (hSource : w∉range (physicalMomentPoint a b χ)) (hIm : w.im≠0)
    (region : Option Bool) (ell : ℂ) :
    let ε := (mellinW q (Real.pi*Real.exp (4*τ)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    dTube=d → 128≤d*a → 128<d*w.re →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
      (scaledMellinWeight q τ d)) →
    ∀ j : Fin 2, AnalyticAt ℂ
      (fun z => (physicalMellinLensRow region q p a b u h R lam d ε χ c ell z
        ᵥ* physicalMellinOuterModelInv a b d χ z) j) w := by
  intro ε d hdEq ha hClear hg j
  have hqR : 0<(q:ℝ) := by exact_mod_cast hq
  have hd : 0<d := mul_pos (mul_pos (by norm_num) hqR) (inv_pos.mpr (mellinW_spec hq hX).1)
  have hCut : w∉curvedCut b χ := by
    intro H
    apply hSource
    rw [physicalMomentPoint_range_eq hEnds]
    exact Or.inl H
  have HS' : SzegoLocalTubeData a b Xr L η B G χ (deriv χ) (weightLog d) U V W := hdEq ▸ HS
  have HT' : PhysicalCutTubeClearance a Δ Kmax d ρ M 128 (curvedCut b χ) := hdEq ▸ HT
  have hS := actual_mellin_fixed_lensRow_entry_analyticAt_nonreal_off_source hq τ hX c
    hb hu hχ hEnds hRight hSource hIm region ell ha hClear hg
  have hN := actual_mellin_outerModelInv_entry_analyticAt_off_cut hd hρ HT' HS' hCut
  simp only [Matrix.vecMul,dotProduct,Fin.sum_univ_two]
  exact ((hS 0).mul (hN 0 j)).add ((hS 1).mul (hN 1 j))

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_mellin_outerModelInv_entry_analyticAt_off_cut
#print axioms Nuttall.DeficitI.actual_mellin_exterior_fixed_label_H_entry_analyticAt_nonreal_off_source
