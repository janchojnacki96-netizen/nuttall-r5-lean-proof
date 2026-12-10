import Nuttall.DeficitIPhysicalMomentContour
import Mathlib.Analysis.Complex.HasPrimitives

/-! The same half-plane clearance which defines the physical Mellin weight
gives one primitive on a disk containing both finite middle paths. -/
namespace Nuttall.DeficitI
open Set Metric MeasureTheory Complex
open Nuttall.DeficitI.TruncatedDeformation
open scoped Interval
noncomputable section

/-- A compact vertical rectangle strictly inside a right half-plane
fits in a disk inside that same half-plane. -/
theorem physicalMoment_box_subset_ball_in_halfPlane
    {c a M b : ℝ} (hca : c < a) (haM : a ≤ M)
    (_hb : 0 ≤ b) :
    ∃ L R : ℝ,
      {z : ℂ | z.re ∈ Icc a M ∧ z.im ∈ Icc (-b) b} ⊆ ball (L:ℂ) R ∧
      ball (L:ℂ) R ⊆ {z : ℂ | c < z.re} := by
  let δ := a-c
  let L := M+1+(b^2+1)/δ
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hquot : 0 ≤ (b^2+1)/δ := div_nonneg (by positivity) hδ.le
  have hL : M < L := by dsimp [L]; linarith
  have hL' : c < L := hca.trans (haM.trans_lt hL)
  have hprod : δ*(L-a) = δ*(M+1-a)+(b^2+1) := by
    calc
      _ = δ*(M+1-a)+δ*((b^2+1)/δ) := by dsimp only [L]; ring
      _ = _ := by field_simp
  have hSq : (L-a)^2+b^2 < (L-c)^2 := by
    have hpositive : 0 ≤ δ*(M+1-a) := mul_nonneg hδ.le (by linarith)
    have he : (L-c)^2 = (L-a)^2+2*(δ*(L-a))+δ^2 := by dsimp [δ]; ring
    rw [he,hprod]
    nlinarith only [hpositive,sq_nonneg δ,sq_nonneg b]
  refine ⟨L,L-c,?_,?_⟩
  · intro z hz
    have hx : z.re ∈ Icc a M := hz.1
    have hy : |z.im| ≤ b := abs_le.mpr hz.2
    have hdx : |z.re-L| ≤ L-a :=
      abs_le.mpr ⟨by linarith only [hx.1],by linarith only [hx.2,hL,haM]⟩
    have hex : (z.re-L)^2 ≤ (L-a)^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hdx 2
    have hey : z.im^2 ≤ b^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hy 2
    have hs : ‖z-(L:ℂ)‖^2 < (L-c)^2 := by
      rw [Complex.sq_norm,Complex.normSq_apply]
      simp only [Complex.sub_re,Complex.ofReal_re,Complex.sub_im,Complex.ofReal_im,sub_zero]
      nlinarith only [hex,hey,hSq]
    rw [mem_ball,dist_eq_norm]
    nlinarith only [hs,norm_nonneg (z-(L:ℂ)),sub_pos.mpr hL']
  · intro z hz
    have hh : ‖z-(L:ℂ)‖ < L-c := by simpa [mem_ball,dist_eq_norm] using hz
    have hr := (abs_le.mp (Complex.abs_re_le_norm (z-(L:ℂ)))).1
    simp only [Complex.sub_re,Complex.ofReal_re] at hr
    change c < z.re
    linarith

/-- Directly supplies the primitive component of `hReg` for any of the
physical moment functions, once its standard half-plane analyticity is supplied. -/
theorem physicalMoment_primitive_of_rightHalfPlane
    {d a b M : ℝ} {χ : ℝ → ℝ} {F : ℂ → ℂ}
    (hd : 0 < d) (ha : 1 < d*a) (haM : a ≤ M) (hb : 0 ≤ b)
    (hχ : ∀ y ∈ Icc (-b) b, χ y ∈ Icc a M)
    (hF : DifferentiableOn ℂ F {z : ℂ | 1 < d*z.re}) :
    ∃ (U : Set ℂ) (A : ℂ → ℂ), (∀ y ∈ Icc (-b) b, cartPoint (χ y) y ∈ U) ∧
      (∀ y ∈ Icc (-b) b, cartPoint a y ∈ U) ∧
      ∀ z ∈ U, HasDerivAt A (F z) z := by
  have hc : 1/d < a := (div_lt_iff₀ hd).mpr (by simpa only [mul_comm] using ha)
  obtain ⟨L,R,hbox,hball⟩ := physicalMoment_box_subset_ball_in_halfPlane hc haM hb
  have hdisk : ball (L:ℂ) R ⊆ {z : ℂ | 1 < d*z.re} := by
    intro z hz
    have hz' : 1/d < z.re := hball hz
    change 1 < d*z.re
    simpa only [mul_comm] using (div_lt_iff₀ hd).mp hz'
  obtain ⟨A,hA⟩ := (hF.mono hdisk).isExactOn_ball
  refine ⟨ball (L:ℂ) R,A,?_,?_,hA⟩
  · intro y hy
    exact hbox (by simpa only [mem_ofPred_eq,cartPoint_re,cartPoint_im] using And.intro (hχ y hy) hy)
  · intro y hy
    have hy' : a ∈ Icc a M ∧ y ∈ Icc (-b) b := ⟨⟨le_rfl,haM⟩,hy⟩
    exact hbox (by simpa only [mem_ofPred_eq,cartPoint_re,cartPoint_im] using hy')

/-- A bounded continuous interior graph slope is enough for the finite
moment density to be L¹; no endpoint slope or limiting value is used. -/
theorem physicalMoment_graph_intervalIntegrable
    {a b L : ℝ} {χ χ' : ℝ → ℝ} {F : ℂ → ℂ} {U : Set ℂ}
    (hb : 0 ≤ b)
    (hχ : ContinuousOn χ (Icc (-b) b))
    (hχc : ContinuousOn χ' (Ioo (-b) b))
    (hχ' : ∀ y ∈ Ioo (-b) b, |χ' y| ≤ L)
    (hU : ∀ y ∈ Icc (-b) b, cartPoint (χ y) y ∈ U)
    (hF : ContinuousOn F U) :
    IntervalIntegrable (fun y => F (cartPoint (χ y) y)*((χ' y:ℂ)+I)) volume (-b) b := by
  have hle : -b ≤ b := by linarith
  have hχcont : ContinuousOn (fun y => cartPoint (χ y) y) (Icc (-b) b) := by
    unfold cartPoint
    exact (Complex.continuous_ofReal.comp_continuousOn hχ).add
      (continuousOn_const.mul Complex.continuous_ofReal.continuousOn)
  have hFC : ContinuousOn (fun y => F (cartPoint (χ y) y)) (Icc (-b) b) :=
    hF.comp hχcont hU
  apply (intervalIntegrable_iff_integrableOn_Ioo_of_le hle (by finiteness) (by finiteness)).mpr
  have hFi : IntegrableOn (fun y => F (cartPoint (χ y) y)) (Ioo (-b) b) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hle (by finiteness) (by finiteness)).mp
      (hFC.intervalIntegrable_of_Icc hle)
  have ht : ContinuousOn (fun y => (χ' y:ℂ)+I) (Ioo (-b) b) :=
    (Complex.continuous_ofReal.comp_continuousOn hχc).add continuousOn_const
  refine hFi.mul_bdd (ht.aestronglyMeasurable measurableSet_Ioo) (c := L+1) ?_
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=-b) (b:=b))] with y hy
  calc
    _ ≤ ‖(χ' y:ℂ)‖+‖I‖ := norm_add_le _ _
    _ ≤ L+1 := by
      rw [Complex.norm_real,Real.norm_eq_abs,Complex.norm_I]
      linarith only [hχ' y hy]

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.physicalMoment_box_subset_ball_in_halfPlane
#print axioms Nuttall.DeficitI.physicalMoment_primitive_of_rightHalfPlane
#print axioms Nuttall.DeficitI.physicalMoment_graph_intervalIntegrable
