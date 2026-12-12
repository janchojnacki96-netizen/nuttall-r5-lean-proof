import Nuttall.DeficitILensCommonCollar
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral

/-! Local real height inverse of the actual horizontal model line.
The globally selected section uses only the open certified model disk.
Its local jets follow from the checked chart; no turning arc is used. -/

noncomputable section

open Complex Set Metric Function Filter
open scoped Topology
open Nuttall.DeficitI.LensCommonCollar Nuttall.DeficitI.LensHorizontalOverlap

namespace Nuttall.DeficitI

def d8HorizontalModel (ℓ u : ℝ) : ℂ := (u : ℂ)+(ℓ : ℂ)*Complex.I

def d8HorizontalModelZone (q : Scales) (ℓ : ℝ) : Set ℝ :=
  d8HorizontalModel ℓ ⁻¹' ball (0 : ℂ) q.S

def d8HorizontalModelHeight (Z : ℂ → ℂ) (ℓ u : ℝ) : ℝ :=
  (Z (d8HorizontalModel ℓ u)).im

def d8HorizontalLevelAbscissa (q : Scales) (Z : ℂ → ℂ) (ℓ y : ℝ) : ℝ :=
  (Z (d8HorizontalModel ℓ
    (invFunOn (d8HorizontalModelHeight Z ℓ) (d8HorizontalModelZone q ℓ) y))).re

set_option backward.isDefEq.respectTransparency false in
/-- The chosen graph section is analytic at every physical height
attained on the open certified model line, and it occupies the true
chart level on a whole neighborhood of that height. -/
theorem d8HorizontalLevelAbscissa_local
    {q : Scales} {A : ℂ} {F F₁ F₂ Z Z₁ : ℂ → ℂ} {σ ℓ u : ℝ}
    (D : Chart q A F F₁ F₂ Z Z₁ σ) (hu : u ∈ d8HorizontalModelZone q ℓ) :
    let y := d8HorizontalModelHeight Z ℓ u
    let g := d8HorizontalLevelAbscissa q Z ℓ
    AnalyticAt ℝ g y ∧ graphPoint g y = Z (d8HorizontalModel ℓ u) ∧
      ((fun t => (F (graphPoint g t)).im) =ᶠ[𝓝 y] fun _ => ℓ) := by
  intro y g
  let L := d8HorizontalModel ℓ
  let S := d8HorizontalModelZone q ℓ
  let H := d8HorizontalModelHeight Z ℓ
  let P (t : ℝ) := (Z (L t)).re
  let j := invFunOn H S
  have hLa (t : ℝ) : AnalyticAt ℝ L t :=
    (Complex.ofRealCLM.analyticAt t).add analyticAt_const
  have hLc : Continuous L := by
    dsimp only [L,d8HorizontalModel]
    exact Complex.continuous_ofReal.add continuous_const
  have hOpen : IsOpen S := isOpen_ball.preimage hLc
  have hZ : DifferentiableOn ℂ Z (ball (0 : ℂ) q.S) := fun t ht =>
    (D.inverse t (ball_subset_closedBall ht)).1.differentiableAt.differentiableWithinAt
  have hu' : L u ∈ ball (0 : ℂ) q.S := hu
  have hZa : AnalyticAt ℝ Z (L u) :=
    (hZ.analyticAt (isOpen_ball.mem_nhds hu')).restrictScalars (𝕜 := ℝ)
  have hZaL : AnalyticAt ℝ (fun t => Z (L t)) u := hZa.comp (hLa u)
  have hHa : AnalyticAt ℝ H u := (Complex.imCLM.analyticAt _).comp hZaL
  have hPa : AnalyticAt ℝ P u := (Complex.reCLM.analyticAt _).comp hZaL
  have hLD : HasDerivAt L 1 u := by
    have H₀ : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 u := by
      simpa only [Complex.ofReal_one] using (hasDerivAt_id' u).ofReal_comp
    exact H₀.add_const ((ℓ : ℂ)*Complex.I)
  have hHD : HasDerivAt H (Z₁ (L u)).im u := by
    have H₀ : HasDerivAt (Z ∘ L) (Z₁ (L u)) u := by
      simpa only [mul_one] using
        (D.inverse (L u) (ball_subset_closedBall hu')).1.comp u hLD
    change HasDerivAt (⇑Complex.imCLM ∘ Z ∘ L) (Z₁ (L u)).im u
    exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt u H₀
  have hHne : deriv H u ≠ 0 := by
    rw [hHD.deriv]
    intro he
    have ht := D.vertical (ball_subset_closedBall hu')
    rw [he,mul_zero] at ht
    exact (not_le_of_gt q.my_pos) ht
  have hInj : InjOn H S := by
    intro s hs t ht he
    have hs' : L s ∈ closedBall (0 : ℂ) q.S := ball_subset_closedBall hs
    have ht' : L t ∈ closedBall (0 : ℂ) q.S := ball_subset_closedBall ht
    have hIm : (L s).im = (L t).im := by simp [L,d8HorizontalModel,Complex.mul_im]
    have hEq := D.model_line_height_injective hs' ht' hIm he
    simpa [L,d8HorizontalModel,Complex.mul_re] using congrArg Complex.re hEq
  have hLeft : LeftInvOn j H S := hInj.leftInvOn_invFunOn
  have hJ₀ : j y = u := hLeft hu
  let I := hHa.hasStrictDerivAt.localInverse H (deriv H u) u hHne
  have hIa : AnalyticAt ℝ I y := hHa.analyticAt_localInverse hHne
  have hI₀ : I y = u := (hHa.hasStrictDerivAt.eventually_left_inverse hHne).self_of_nhds
  have hIR : ∀ᶠ t in 𝓝 y, H (I t) = t :=
    hHa.hasStrictDerivAt.eventually_right_inverse hHne
  have hIn : ∀ᶠ t in 𝓝 y, I t ∈ S := by
    have hs : S ∈ 𝓝 (I y) := hI₀.symm ▸ hOpen.mem_nhds hu
    exact hIa.continuousAt.tendsto.eventually hs
  have hJEq : j =ᶠ[𝓝 y] I := by
    filter_upwards [hIn,hIR] with t ht hRt
    exact (congrArg j hRt.symm).trans (hLeft ht)
  have hJa : AnalyticAt ℝ j y := hIa.congr hJEq.symm
  have hGa : AnalyticAt ℝ g y := by
    have hP' : AnalyticAt ℝ P (j y) := hJ₀.symm ▸ hPa
    exact hP'.comp hJa
  have hGraph (t : ℝ) (ht : H (j t) = t) : graphPoint g t = Z (L (j t)) := by
    apply Complex.ext
    · simp [graphPoint,Complex.mul_re] <;> rfl
    · simpa [graphPoint,Complex.mul_im,H,d8HorizontalModelHeight,L] using ht.symm
  have hExact : graphPoint g y = Z (L u) := by
    have hy : H (j y) = y := congrArg H hJ₀
    exact (hGraph y hy).trans (congrArg (fun z => Z (L z)) hJ₀)
  refine ⟨hGa,hExact,?_⟩
  filter_upwards [hJEq,hIn,hIR] with t hEq hIt hHt
  have htS : j t ∈ S := hEq.symm ▸ hIt
  have htH : H (j t) = t := by rw [hEq]; exact hHt
  have hp : L (j t) ∈ closedBall (0 : ℂ) q.S := ball_subset_closedBall htS
  change (F (graphPoint g t)).im = ℓ
  rw [hGraph t htH,D.right _ hp]
  simp [L,d8HorizontalModel,Complex.mul_im]

end Nuttall.DeficitI
