import Nuttall.DeficitILensCommonCollar
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Dynamics.Ergodic.MeasurePreserving

/-! Reflect a chosen endpoint chart itself, rather than identify it
with a separately chosen opposite endpoint. All scale and radial
parameters are kept literally unchanged. -/

noncomputable section

open Complex Metric Set Filter MeasureTheory
open scoped Topology ComplexConjugate
open Nuttall.DeficitI.LensCommonCollar Nuttall.DeficitI.LensHorizontalOverlap

namespace Nuttall.DeficitI

def d8ConjugateChartFn (f : ℂ → ℂ) (z : ℂ) : ℂ := conj (f (conj z))

private theorem d8ConjChart_involutive (z : ℂ) : conj (conj z) = z := star_star z

private theorem d8ConjChart_deriv {f : ℂ → ℂ} {z d : ℂ}
    (h : HasDerivAt f d (conj z)) :
    HasDerivAt (d8ConjugateChartFn f) (conj d) z := by
  have hC : Tendsto (fun v : ℂ => conj v) (𝓝 z) (𝓝 (conj z)) :=
    Complex.continuous_conj.continuousAt.tendsto
  have H := (hasDerivAt_iff_tendsto.mp h).comp hC
  apply hasDerivAt_iff_tendsto.mpr
  refine H.congr' ?_
  filter_upwards with v
  simp only [Function.comp_apply, d8ConjugateChartFn, smul_eq_mul]
  have h₁ : ‖conj v - conj z‖ = ‖v-z‖ := by
    rw [← (starRingEnd ℂ).map_sub, Complex.norm_conj]
  have h₂ : conj (f (conj v) - f (conj z) - (conj v - conj z)*d) =
      conj (f (conj v)) - conj (f (conj z)) - (v-z)*conj d := by
    simp only [map_sub,map_mul,d8ConjChart_involutive]
  rw [h₁, ← h₂, Complex.norm_conj]

private theorem d8ConjChart_mem_closedBall {z A : ℂ} {R : ℝ} :
    conj z ∈ closedBall A R ↔ z ∈ closedBall (conj A) R := by
  have h : dist (conj z) A = dist z (conj A) := by
    simpa only [d8ConjChart_involutive] using Complex.dist_conj_conj z (conj A)
  simp only [mem_closedBall, h]

private theorem d8ConjChart_mem_model {z : ℂ} {S : ℝ} :
    conj z ∈ closedBall (0 : ℂ) S ↔ z ∈ closedBall (0 : ℂ) S := by
  simpa only [map_zero] using (d8ConjChart_mem_closedBall (z := z) (A := 0) (R := S))

/-- A single actual chart supplies its own conjugate reference chart.
Neither of the separately chosen endpoint charts is identified with
the other, and all the forward/inverse and distortion caps are the
same fields of the same scale object. -/
theorem d8Chart_conjugate
    {q : Scales} {A : ℂ} {F F₁ F₂ Z Z₁ : ℂ → ℂ} {σ : ℝ}
    (D : Chart q A F F₁ F₂ Z Z₁ σ) :
    Chart q (conj A) (d8ConjugateChartFn F) (d8ConjugateChartFn F₁)
      (d8ConjugateChartFn F₂) (d8ConjugateChartFn Z) (d8ConjugateChartFn Z₁) (-σ) := by
  constructor
  · rcases D.sign with hs | hs
    · exact Or.inr (by rw [hs])
    · exact Or.inl (by rw [hs,neg_neg])
  · rw [d8ConjugateChartFn,map_zero,D.zero]
  · intro p hp
    change conj (F (conj (conj (Z (conj p))))) = p
    rw [d8ConjChart_involutive,D.right _ (d8ConjChart_mem_model.mpr hp),d8ConjChart_involutive]
  · intro z hz hF
    have hF' : F (conj z) ∈ closedBall (0 : ℂ) q.S :=
      d8ConjChart_mem_model.mp hF
    change conj (Z (conj (conj (F (conj z))))) = z
    rw [d8ConjChart_involutive,D.left _ (d8ConjChart_mem_closedBall.mpr hz) hF',d8ConjChart_involutive]
  · intro z hz
    obtain ⟨h₁,hU,h₂,hK⟩ := D.forward _ (d8ConjChart_mem_closedBall.mpr hz)
    refine ⟨d8ConjChart_deriv h₁, ?_, d8ConjChart_deriv h₂, ?_⟩
    · simpa only [d8ConjugateChartFn,Complex.norm_conj] using hU
    · simpa only [d8ConjugateChartFn,Complex.norm_conj] using hK
  · intro p hp
    obtain ⟨hD,hI⟩ := D.inverse _ (d8ConjChart_mem_model.mpr hp)
    refine ⟨d8ConjChart_deriv hD,?_⟩
    change conj (Z₁ (conj p)) = (conj (F₁ (conj (conj (Z (conj p))))))⁻¹
    rw [d8ConjChart_involutive,hI,map_inv₀]
  · intro p hp v hv
    have H := D.distortion _ (d8ConjChart_mem_model.mpr hp) _ (d8ConjChart_mem_model.mpr hv)
    simpa only [d8ConjugateChartFn,← (starRingEnd ℂ).map_sub,Complex.norm_conj] using H
  · intro p hp
    have H := D.relativeFirst _ (d8ConjChart_mem_model.mpr hp)
    simpa only [d8ConjugateChartFn,map_zero,← (starRingEnd ℂ).map_sub,Complex.norm_conj] using H
  · simpa only [d8ConjugateChartFn,map_zero,Complex.norm_conj,Complex.conj_im,neg_mul_neg]
      using D.centerVertical
  · simpa only [d8ConjugateChartFn,map_zero,Complex.norm_conj] using D.verticalTarget

/-- The real negative chart ray is preserved point by point, with
exactly the same inward radial parameter. -/
theorem d8ConjChart_negativeAxis (Z : ℂ → ℂ) (t : ℝ) :
    d8ConjugateChartFn Z (-(t : ℂ)) = conj (Z (-(t : ℂ))) := by
  simp [d8ConjugateChartFn]

theorem d8GraphPoint_reflectHeight (x : ℝ → ℝ) (y : ℝ) :
    graphPoint (fun s => x (-s)) (-y) = conj (graphPoint x y) := by
  apply Complex.ext <;> simp [graphPoint,Complex.mul_re,Complex.mul_im]

theorem d8ConjChart_axisGraph {q : Scales} {Z : ℂ → ℂ} {χ : ℝ → ℝ}
    (hχ : ∀ t ∈ Icc q.t₀ q.t₁, graphPoint χ (Z (-(t : ℂ))).im = Z (-(t : ℂ))) :
    ∀ t ∈ Icc q.t₀ q.t₁,
      graphPoint (fun y => χ (-y)) (d8ConjugateChartFn Z (-(t : ℂ))).im =
        d8ConjugateChartFn Z (-(t : ℂ)) := by
  intro t ht
  rw [d8ConjChart_negativeAxis,Complex.conj_im,d8GraphPoint_reflectHeight]
  exact congrArg (starRingEnd ℂ) (hχ t ht)

/-- Reflection changes the order of the height parameter, not its
Lebesgue density. The signed derivative is stated independently. -/
theorem d8ReflectHeight_volume :
    MeasurePreserving (fun y : ℝ => -y) volume volume := by
  refine ⟨measurable_id.neg, ?_⟩
  simpa only [neg_one_mul,inv_neg,inv_one,abs_neg,abs_one,ENNReal.ofReal_one,one_smul] using
    Real.map_volume_mul_left (a := (-1 : ℝ)) (by norm_num)

theorem d8ReflectHeight_hasDerivAt (y : ℝ) :
    HasDerivAt (fun s : ℝ => -s) (-1) y := (hasDerivAt_id' y).neg

end Nuttall.DeficitI
