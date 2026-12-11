import Nuttall.DeficitIMellinActualExteriorFixedHAnalytic
import Nuttall.DeficitIMellinActualOuterLipHContinuity
import Nuttall.DeficitIRealSeamMorera

namespace Nuttall.DeficitI
open Complex Set MeasureTheory HomogeneousRow TruncatedDeformation CurvedRoot
open SzegoLocalTubeBound PhysicalCutClearance OuterLog
open scoped Matrix Topology
noncomputable section

set_option maxHeartbeats 1300000 in
/-- The literal fixed-label exterior H entry is analytic at real
points too, wherever the true original source is absent and Mellin
clearance is strict. Use ordinary phase/gauge continuation and the
two *same* nonreal branches, not an arbitrary extension of a limit. -/
theorem actual_mellin_exterior_fixed_label_H_entry_analyticAt_off_source
    {q p : ℕ} (hq : 0<q) (τ : ℝ) (hX : 0<Real.pi*Real.exp (4*τ)) (c : Fin p→ℂ)
    {a b u h R lam dTube Xr Δ Kmax ρ M L η B G : ℝ} {χ : ℝ→ℝ} {w : ℂ}
    {U V W : Set ℂ}
    (hρ : 0≤ρ) (hb : 0<b) (hu : 0<u) (hh : 0<h)
    (ha : a=u-h) (hb₂ : b^2=4*u*h) (hDegree : (q:ℝ)*lam=(p:ℝ))
    (HT : PhysicalCutTubeClearance a Δ Kmax dTube ρ M 128 (curvedCut b χ))
    (HS : SzegoLocalTubeData a b Xr L η B G χ (deriv χ) (weightLog dTube) U V W)
    (hχ : ContinuousOn χ (Icc (-b) b)) (hEnds : χ (-b)=a ∧ χ b=a)
    (hRight : ∀ y∈Ioo (-b) b, a<χ y)
    (hSource : w∉range (physicalMomentPoint a b χ))
    (region : Option Bool) (ell : ℂ) :
    let ε := (mellinW q (Real.pi*Real.exp (4*τ)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    dTube=d → 128≤d*a → 128<d*w.re →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
      (scaledMellinWeight q τ d)) →
    ∀ j : Fin 2, AnalyticAt ℂ
      (fun z => (physicalMellinLensRow region q p a b u h R lam d ε χ c ell z
        ᵥ* physicalMellinOuterModelInv a b d χ z) j) w := by
  intro ε d hdEq hClearA hClear hg j
  have hqR : 0<(q:ℝ) := by exact_mod_cast hq
  have hd : 0<d := mul_pos (mul_pos (by norm_num) hqR) (inv_pos.mpr (mellinW_spec hq hX).1)
  let O : Set ℂ := (range (physicalMomentPoint a b χ))ᶜ ∩ {z : ℂ | 128<d*z.re}
  let H := fun z => physicalMellinLensRow region q p a b u h R lam d ε χ c ell z
    ᵥ* physicalMellinOuterModelInv a b d χ z
  let Hⱼ := fun z : ℂ => H z j
  have hO : IsOpen O := (physicalMomentPoint_isClosed_range hχ hEnds).isOpen_compl.inter
    (isOpen_lt continuous_const (continuous_const.mul Complex.continuous_re))
  have hw : w∈O := ⟨hSource,hClear⟩
  have hC : ContinuousOn Hⱼ O := by
    intro z hz
    have hn : z∉range (physicalMomentPoint a b χ) := hz.1
    have hCut : z∉curvedCut b χ := by
      intro e
      apply hn
      rw [physicalMomentPoint_range_eq hEnds]
      exact Or.inl e
    have hA : 128<d*z.re := hz.2
    have hH : ContinuousAt H z :=
      actual_mellin_outer_lip_fixed_label_H_continuousAt hq c τ hX ell region
        hu hh hb hρ ha hb₂ hDegree hχ hEnds hRight hCut hn HT HS hdEq hClearA hA.le hg
    exact ((continuous_apply j).continuousAt.comp hH).continuousWithinAt
  have hAt (z : ℂ) (hz : z∈O) (hzI : z.im≠0) : AnalyticAt ℂ Hⱼ z := by
    exact actual_mellin_exterior_fixed_label_H_entry_analyticAt_nonreal_off_source
      (h:=h) (R:=R) (lam:=lam) hq τ hX c hρ hb hu HT HS hχ hEnds hRight
      hz.1 hzI region ell hdEq hClearA hz.2 hg j
  have hLower : DifferentiableOn ℂ Hⱼ (O ∩ {z : ℂ | z.im<0}) := by
    intro z hz
    exact (hAt z hz.1 (show z.im ≠ 0 from (show z.im<0 from hz.2).ne)).differentiableAt.differentiableWithinAt
  have hUpper : DifferentiableOn ℂ Hⱼ (O ∩ {z : ℂ | 0<z.im}) := by
    intro z hz
    exact (hAt z hz.1 (show z.im ≠ 0 from (show 0<z.im from hz.2).ne')).differentiableAt.differentiableWithinAt
  exact (differentiableOn_of_continuous_real_seam hO hC hLower hUpper).analyticOnNhd hO w hw

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_mellin_exterior_fixed_label_H_entry_analyticAt_off_source
