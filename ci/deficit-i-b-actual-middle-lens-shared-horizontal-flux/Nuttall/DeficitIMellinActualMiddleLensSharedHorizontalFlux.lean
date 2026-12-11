import Nuttall.DeficitIMellinActualOuterLipHContinuity
import Nuttall.DeficitICauchyFiniteFaceFlux
import Mathlib.Topology.ExtendFrom

namespace Nuttall.DeficitI
open Complex Filter Set MeasureTheory HomogeneousRow TruncatedDeformation CurvedRoot
open PhysicalCutClearance OuterLog SzegoLocalTubeBound
open scoped Topology Matrix Interval
noncomputable section

set_option maxHeartbeats 1100000 in
/-- Matched horizontal artificial slice through the same literal left
or right middle lens face. Use its actual ordinary fixed-label row
at every off-K point; the unique K crossing is a measure-zero point
of this horizontal integral. The slice is permitted to lie at height
zero, since this invokes branch-free ordinary H, not nonreal G. -/
theorem actual_mellin_middle_lens_shared_horizontal_flux
    {q p : ℕ} (hq : 0<q) (τ : ℝ) (hX : 0<Real.pi*Real.exp (4*τ)) (c : Fin p→ℂ)
    {a b u h R lam dTube Xr δ Kmax ρ M L η B Gcap y s t : ℝ} {χ : ℝ→ℝ}
    {U V W Below Above : Set ℂ}
    (hu : 0<u) (hh : 0<h) (hb : 0<b) (hρ : 0<ρ)
    (ha : a=u-h) (hb₂ : b^2=4*u*h) (hDegree : (q:ℝ)*lam=(p:ℝ))
    (hy : y∈Ioo (-b+ρ) (b-ρ))
    (hLeft : a≤χ y-ρ)
    (HT : PhysicalCutTubeClearance a δ Kmax dTube ρ M 128 (curvedCut b χ))
    (HS : SzegoLocalTubeData a b Xr L η B Gcap χ (deriv χ) (weightLog dTube) U V W)
    (ell w : ℂ) (leftLens : Bool)
    (hPanel : ∀ x∈uIcc s t,
      if leftLens then x∈Icc (χ y-ρ) (χ y) else x∈Icc (χ y) (χ y+ρ))
    (hBelow : ∀ x∈uIcc s t, (x:ℂ)+(y:ℂ)*I∈closure Below)
    (hAbove : ∀ x∈uIcc s t, (x:ℂ)+(y:ℂ)*I∈closure Above) :
    let ε := (mellinW q (Real.pi*Real.exp (4*τ)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let H := fun z => physicalMellinLensRow (some leftLens) q p a b u h R lam d ε χ c ell z
      ᵥ* physicalMellinOuterModelInv a b d χ z
    dTube=d → 128≤d*a →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
      (scaledMellinWeight q τ d)) →
    ∀ j : Fin 2,
      graphHorizontal (fun z => extendFrom Below (fun u => H u j) z/(z-w)) y s t =
      graphHorizontal (fun z => extendFrom Above (fun u => H u j) z/(z-w)) y s t := by
  intro ε d H hdEq hClearA hg j
  have hqR : 0<(q:ℝ) := by exact_mod_cast hq
  have hd : 0<d := mul_pos (mul_pos (by norm_num) hqR) (inv_pos.mpr (mellinW_spec hq hX).1)
  have hy' : y∈Ioo (-b) b := ⟨by linarith only [hy.1,hρ],by linarith only [hy.2,hρ]⟩
  have hχ := HS.graph.graph_cont
  have hEnds := And.intro HS.graph.left_end HS.graph.right_end
  have hRight (r : ℝ) (hr : r∈Ioo (-b) b) : a<χ r := (HS.graph.graph_value r hr).1
  have hAE : ∀ᵐ x : ℝ ∂volume, x≠χ y := by
    rw [ae_iff]
    simpa only [not_not,setOf_eq_eq_singleton] using
      (measure_singleton (μ:=volume) (χ y))
  unfold graphHorizontal
  apply intervalIntegral.integral_congr_ae
  filter_upwards [hAE] with x hne hx
  have hx' : x∈uIcc s t := uIoc_subset_uIcc hx
  let z := (x:ℂ)+(y:ℂ)*I
  have hzr : z.re=x := by simp [z,Complex.mul_re]
  have hzi : z.im=y := by simp [z,Complex.mul_im]
  have hCut : z∉curvedCut b χ := by
    intro e
    exact hne (by simpa only [hzr,hzi] using e.2)
  have hOff : z∉range (physicalMomentPoint a b χ) := by
    rw [physicalMomentPoint_range_eq hEnds]
    rintro (e|e)
    · exact hCut e
    · have he := e.2
      rw [hzi] at he
      rcases he with g|g
      · exact (not_le_of_gt hy'.1) g
      · exact (not_le_of_gt hy'.2) g
  have hA : a≤z.re := by
    rw [hzr]
    have h := hPanel x hx'
    cases leftLens
    · exact (hRight y hy').le.trans h.1
    · exact hLeft.trans h.1
  have HC : ContinuousAt H z :=
    actual_mellin_outer_lip_fixed_label_H_continuousAt hq c τ hX ell (some leftLens)
      hu hh hb hρ.le ha hb₂ hDegree hχ hEnds hRight hCut hOff HT HS hdEq hClearA
      (hClearA.trans (mul_le_mul_of_nonneg_left hA hd.le)) hg
  have HC' : ContinuousAt (fun u => H u j) z := (continuous_apply j).continuousAt.comp HC
  have hB := extendFrom_eq (hBelow x hx') HC'.continuousWithinAt
  have hA' := extendFrom_eq (hAbove x hx') HC'.continuousWithinAt
  change extendFrom Below (fun u => H u j) z/(z-w) =
    extendFrom Above (fun u => H u j) z/(z-w)
  rw [hB,hA']

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_mellin_middle_lens_shared_horizontal_flux
