import Nuttall.DeficitIMellinActualOuterLipHContinuity
import Nuttall.DeficitICauchyFiniteFaceFlux
import Mathlib.Analysis.Normed.Group.Bounded

namespace Nuttall.DeficitI
open Complex Filter Set MeasureTheory HomogeneousRow TruncatedDeformation CurvedRoot
open PhysicalCutClearance OuterLog SzegoLocalTubeBound
open scoped Topology Matrix Interval
noncomputable section

set_option maxHeartbeats 1200000 in
/-- A shrinking horizontal excision near an ordinary exterior turn
has zero limiting flux even if it crosses the actual opened lip.
The cap takes an arbitrary physical sector label among the three
literal opened exterior H branches; all share a uniform bound on
one compact regular box. It does not require a common bank
limit across a true jump or identify the global selector. -/
theorem actual_mellin_exterior_turn_shrinking_horizontal_flux
    {ι : Type*} {l : Filter ι}
    {q p : ℕ} (hq : 0<q) (τ : ℝ) (hX : 0<Real.pi*Real.exp (4*τ)) (c : Fin p→ℂ)
    {a b u h R lam dTube Xr δ Kmax ρ M L η B Gcap : ℝ} {χ : ℝ→ℝ}
    {U V W Q : Set ℂ}
    (hu : 0<u) (hh : 0<h) (hb : 0<b) (hρ : 0≤ρ)
    (ha : a=u-h) (hb₂ : b^2=4*u*h) (hDegree : (q:ℝ)*lam=(p:ℝ))
    (HT : PhysicalCutTubeClearance a δ Kmax dTube ρ M 128 (curvedCut b χ))
    (HS : SzegoLocalTubeData a b Xr L η B Gcap χ (deriv χ) (weightLog dTube) U V W)
    (ell w : ℂ) (σ : ι→ℂ→Option Bool) (hComp : IsCompact Q) (hw : w∉Q)
    (hOff : ∀ z∈Q, z∉range (physicalMomentPoint a b χ))
    {xL xR y : ι→ℝ} {x₀ : ℝ}
    (hL : Tendsto xL l (𝓝 x₀)) (hR : Tendsto xR l (𝓝 x₀))
    (hFit : ∀ᶠ i in l, ∀ x∈uIoc (xL i) (xR i), (x:ℂ)+(y i:ℂ)*I∈Q) :
    let ε := (mellinW q (Real.pi*Real.exp (4*τ)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let H := fun r z => physicalMellinLensRow r q p a b u h R lam d ε χ c ell z
      ᵥ* physicalMellinOuterModelInv a b d χ z
    dTube=d → 128≤d*a → (∀ z∈Q, 128≤d*z.re) →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
      (scaledMellinWeight q τ d)) →
    ∀ j : Fin 2,
      Tendsto (fun i => graphHorizontal (fun z => H (σ i z) z j/(z-w)) (y i) (xL i) (xR i))
        l (𝓝 0) := by
  intro ε d H hdEq hA hQclear hg j
  have hχ := HS.graph.graph_cont
  have hEnds := And.intro HS.graph.left_end HS.graph.right_end
  have hRight (s : ℝ) (hs : s∈Ioo (-b) b) : a<χ s := (HS.graph.graph_value s hs).1
  let F : Option Bool→ℂ→ℂ := fun r z => H r z j/(z-w)
  have hH (r : Option Bool) : ContinuousOn (fun z => H r z j) Q := by
    intro z hz
    have hCut : z∉curvedCut b χ := by
      intro he
      apply hOff z hz
      rw [physicalMomentPoint_range_eq hEnds]
      exact Or.inl he
    have hc : ContinuousAt (H r) z :=
      actual_mellin_outer_lip_fixed_label_H_continuousAt hq c τ hX ell r
        hu hh hb hρ ha hb₂ hDegree hχ hEnds hRight hCut (hOff z hz)
        HT HS hdEq hA (hQclear z hz) hg
    exact ((continuous_apply j).continuousAt.comp hc).continuousWithinAt
  have hF (r : Option Bool) : ContinuousOn (F r) Q :=
    (hH r).div (continuous_id.continuousOn.sub continuousOn_const)
      (fun z hz => sub_ne_zero.mpr (fun e => hw (e ▸ hz)))
  obtain ⟨C₀,hC₀⟩ := hComp.exists_bound_of_continuousOn' (hF none)
  obtain ⟨C₁,hC₁⟩ := hComp.exists_bound_of_continuousOn' (hF (some true))
  obtain ⟨C₂,hC₂⟩ := hComp.exists_bound_of_continuousOn' (hF (some false))
  let C := max C₀ (max C₁ C₂)
  have hCap (r : Option Bool) (z : ℂ) (hz : z∈Q) : ‖F r z‖≤C := by
    cases r with
    | none => exact (hC₀ z hz).trans (le_max_left _ _)
    | some t =>
        cases t with
        | false => exact (hC₂ z hz).trans ((le_max_right _ _).trans (le_max_right _ _))
        | true => exact (hC₁ z hz).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hB : ∀ᶠ i in l, ‖graphHorizontal (fun z => F (σ i z) z) (y i) (xL i) (xR i)‖
      ≤ C*|xR i-xL i| := by
    filter_upwards [hFit] with i hi
    unfold graphHorizontal
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    exact hCap _ _ (hi x hx)
  have hWidth : Tendsto (fun i => C*|xR i-xL i|) l (𝓝 (0:ℝ)) := by
    simpa only [sub_self,abs_zero,mul_zero] using tendsto_const_nhds.mul (hR.sub hL).abs
  apply Metric.tendsto_nhds.mpr
  intro e he
  filter_upwards [hB,hWidth.eventually (Iio_mem_nhds he)] with i hbi hei
  rw [dist_zero_right]
  exact hbi.trans_lt hei

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_mellin_exterior_turn_shrinking_horizontal_flux
