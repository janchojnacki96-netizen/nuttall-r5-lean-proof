import Nuttall.DeficitIMellinActualExteriorTails
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Actual D1 vertical source densities, including the source with
j=p, are L² on their two real unit-speed ray parameterizations.
This is an operator input, not the boundary trace of the RHP row. -/
namespace Nuttall.DeficitI

open Complex Set Filter MeasureTheory
open Nuttall.DeficitI.TruncatedDeformation Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.PhysicalCutClearance Nuttall.DeficitI.HomogeneousRow
open scoped Topology ENNReal

noncomputable section

set_option autoImplicit false

/-- On either complete actual vertical ray, the physical height
density has square-integrable norm from the half-width strip alone.
Its height tangent is `I` on both rays; orientation reversal for the
lower ray is a separate arclength operation. -/
theorem actual_mellin_whole_vertical_ray_density_memLp_of_strip_margin
    {q : ℕ} (hq : 0<q) (t : ℝ) (hX : 0<Real.pi*Real.exp (4*t))
    {a b : ℝ} {p : ℕ} {χ : ℝ→ℝ}
    (c : Fin p → ℂ) (j : ℕ) (hb : 0≤b) {σ : ℝ} (hσ : σ=1 ∨ σ= -1) :
    let ε := (mellinW q (Real.pi*Real.exp (4*t)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    0 < a/2 → 128 < d*(a-a/2) →
    MemLp (fun s : ℝ =>
      let y := σ*(b+s)
      (physicalMomentPoint a b χ y)^j *
        physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
          (physicalMellinExpWeight q d ε) y) 2 (volume.restrict (Ioi (0:ℝ))) := by
  intro ε d ha hClear
  let Z (s : ℝ) := physicalMellinTailPoint a b σ 0 s
  let W := physicalMellinExpWeight q d ε
  let F (z : ℂ) := z^j*(kernelPolynomial c).eval z*W z
  have hStrip : AnalyticOnNhd ℂ F {z : ℂ | |z.re-a|≤a/2} ∧
    ∃ A : ℝ, 0≤A ∧ ∀ z : ℂ, |z.re-a|≤a/2 → 1≤|z.im| → ‖F z‖≤A/|z.im|^2 :=
    physicalMellinExpWeight_weighted_strip hq j (kernelPolynomial c) t a ha hX hClear
  obtain ⟨hHol,A,hA,hEst⟩ := hStrip
  have hRe (s : ℝ) : (Z s).re=a := by simp [Z,physicalMellinTailPoint,cartPoint_re]
  have hS (s : ℝ) : |(Z s).re-a|≤a/2 := by rw [hRe,sub_self,abs_zero]; exact ha.le
  let g (s : ℝ) := I*F (Z s)
  have hZ : Continuous Z := by unfold Z physicalMellinTailPoint cartPoint; fun_prop
  have hg : Continuous g := continuous_iff_continuousAt.mpr fun s => by
    have H := (hHol (Z s) (hS s)).continuousAt
    exact continuousAt_const.mul (H.comp hZ.continuousAt)
  have hL : MemLp g 2 (volume.restrict (Ioi (1:ℝ))) := by
    apply (physicalMellin_inv_tail_memLp A (by norm_num : (0:ℝ)<1)).mono' hg.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(1:ℝ)))] with s hs
    have hs₁ : 1<s := hs
    have hpos : 0<s := zero_lt_one.trans hs₁
    have him : |(Z s).im|=b+s := physicalMellinTailPoint_abs_im hb hpos.le hσ
    have hbs : 1≤b+s := by linarith only [hs₁,hb]
    have hsSq : s≤(b+s)^2 := by
      nlinarith only [hb,mul_nonneg (by linarith only [hbs] : 0≤b+s) (by linarith only [hbs] : 0≤b+s-1)]
    calc
      ‖g s‖ = ‖F (Z s)‖ := by simp [g,norm_mul]
      _ ≤ A/|(Z s).im|^2 := hEst _ (hS s) (by rwa [him])
      _ ≤ A/s := by rw [him]; exact div_le_div_of_nonneg_left hA hpos hsSq
  have hGsq : Continuous (fun s => ‖g s‖^2) := (hg.norm.pow 2)
  have hC : IntegrableOn (fun s => ‖g s‖^2) (Icc (0:ℝ) 1) volume := hGsq.integrableOn_Icc
  have hT : IntegrableOn (fun s => ‖g s‖^2) (Ioi (1:ℝ)) volume :=
    (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hL
  have hAll : IntegrableOn (fun s => ‖g s‖^2) (Ioi (0:ℝ)) volume := by
    apply (hC.union hT).mono_set
    intro s hs
    exact (le_or_gt s 1).elim (fun h => Or.inl ⟨(mem_Ioi.mp hs).le,h⟩) Or.inr
  have hLp : MemLp g 2 (volume.restrict (Ioi (0:ℝ))) :=
    (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mpr hAll
  apply (memLp_congr_ae ?_).mp hLp
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with s hs
  let y := σ*(b+s)
  have hY : y∉Ioo (-b) b := by
    intro h
    have hAabs : |y|≤b := abs_le.mpr ⟨h.1.le,h.2.le⟩
    have he : |y|=b+s := by
      have hCoord := physicalMellinTailPoint_abs_im (a:=a) (x:=0) hb (mem_Ioi.mp hs).le hσ
      simpa only [physicalMellinTailPoint,cartPoint_im,y] using hCoord
    rw [he] at hAabs
    linarith only [hAabs,mem_Ioi.mp hs]
  change g s = (physicalMomentPoint a b χ y)^j *
    physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c) W y
  have hz : Z s=cartPoint a y := by simp [Z,y,physicalMellinTailPoint]
  simp only [physicalMomentDensity,physicalMomentPoint,physicalMomentTangent,hY,if_false,g,F,hz] <;> ring

/-- Any nonnegative physical tube radius supplies the same strip
margin; in particular this uses a cubic radius directly, without a
second tube or a comparison with the old logarithmic square. -/
theorem actual_mellin_whole_vertical_ray_density_memLp_of_nonneg_radius
    {q : ℕ} (hq : 0<q) (t : ℝ) (hX : 0<Real.pi*Real.exp (4*t))
    {a b δ Kmax M ρ : ℝ} {p : ℕ} {χ : ℝ→ℝ}
    (c : Fin p → ℂ) (j : ℕ) (hb : 0≤b) {σ : ℝ} (hσ : σ=1 ∨ σ= -1) :
    let ε := (mellinW q (Real.pi*Real.exp (4*t)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    0 ≤ ρ →
    PhysicalCutTubeClearance a δ Kmax d ρ M 128 (curvedCut b χ) →
    MemLp (fun s : ℝ =>
      let y := σ*(b+s)
      (physicalMomentPoint a b χ y)^j *
        physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
          (physicalMellinExpWeight q d ε) y) 2 (volume.restrict (Ioi (0:ℝ))) := by
  intro ε d hρ HT
  have hε : 0<ε := inv_pos.mpr (mellinW_spec hq hX).1
  have hqR : 0<(q:ℝ) := by exact_mod_cast hq
  have hd : 0<d := mul_pos (mul_pos (by norm_num) hqR) hε
  have ha : 0<a/2 := by
    by_contra! h
    have H : d*(a/2-ρ)≤0 := mul_nonpos_of_nonneg_of_nonpos hd.le (by linarith only [h,hρ])
    linarith only [H,HT.guarded_disk_margin]
  have hClear : 128<d*(a-a/2) := by
    nlinarith only [HT.guarded_disk_margin,mul_nonneg hd.le hρ]
  exact actual_mellin_whole_vertical_ray_density_memLp_of_strip_margin
    (a:=a) (b:=b) (χ:=χ) hq t hX c j hb hσ ha hClear

/-- The literal height-density from D1, written in positive outward
arclength, is in L² on each complete open vertical ray. The tangent
in the height-density is +I on both rays. When using an oriented
arclength integral on the lower ray one still uses the old reversal. -/
theorem actual_mellin_whole_vertical_ray_density_memLp
    {q : ℕ} (hq : 0<q) (t : ℝ) (hX : 0<Real.pi*Real.exp (4*t))
    {a b δ Kmax M : ℝ} {p : ℕ} {χ : ℝ→ℝ}
    (c : Fin p → ℂ) (j : ℕ) (hb : 0≤b) {σ : ℝ} (hσ : σ=1 ∨ σ= -1) :
    let ε := (mellinW q (Real.pi*Real.exp (4*t)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let ρ := 1/(Real.log (q:ℝ))^2
    PhysicalCutTubeClearance a δ Kmax d ρ M 128 (curvedCut b χ) →
    MemLp (fun s : ℝ =>
      let y := σ*(b+s)
      (physicalMomentPoint a b χ y)^j *
        physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
          (physicalMellinExpWeight q d ε) y) 2 (volume.restrict (Ioi (0:ℝ))) := by
  intro ε d ρ HT
  have hρ : 0≤ρ := by dsimp only [ρ]; positivity
  exact actual_mellin_whole_vertical_ray_density_memLp_of_nonneg_radius
    (a:=a) (b:=b) (δ:=δ) (Kmax:=Kmax) (M:=M) (ρ:=ρ) (χ:=χ) hq t hX c j hb hσ hρ HT

end

#print axioms Nuttall.DeficitI.actual_mellin_whole_vertical_ray_density_memLp_of_strip_margin
#print axioms Nuttall.DeficitI.actual_mellin_whole_vertical_ray_density_memLp_of_nonneg_radius
#print axioms Nuttall.DeficitI.actual_mellin_whole_vertical_ray_density_memLp

end Nuttall.DeficitI
