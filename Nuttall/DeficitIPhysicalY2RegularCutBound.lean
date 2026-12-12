import Nuttall.DeficitIPhysicalY2RegularCutSplit

/-! Physical Y₂, fixed q, at a regular interior K point. The only
detour input is ordinary off-path analyticity on the specified neighborhood. -/
namespace Nuttall.DeficitI
open Complex Set Filter MeasureTheory TruncatedDeformation
open scoped Interval Topology
noncomputable section

theorem physicalY2_regular_cut_locally_bounded
    {a b c η δ : ℝ} {χ χ' χ'' : ℝ → ℝ} {P : Polynomial ℂ} {ω : ℂ → ℂ}
    {U V : Set ℂ} (hη : 0 < η) (hδ : 0 < δ)
    (hLower : -b < c-η) (hUpper : c+η < b)
    (hχ : ∀ y ∈ Icc (c-η) (c+η), HasDerivAt χ (χ' y) y)
    (hχ' : ContinuousOn χ' (Icc (c-η) (c+η)))
    (hχ'' : ∀ y ∈ Ioo (c-η) (c+η), HasDerivAt χ' (χ'' y) y)
    (hU : IsOpen U) (hV : IsOpen V) (hVU : V ⊆ U)
    (hCenter : cartPoint (χ c) c ∈ V)
    (hF : AnalyticOnNhd ℂ (fun z => P.eval z * ω z) U)
    (hFace : {z : ℂ | z.im ∈ Icc (c-η) (c+η) ∧
      z.re ∈ Icc (χ z.im) (χ z.im+δ)} ⊆ U)
    (hg : Integrable (physicalMomentDensity a b χ χ' P ω)) :
    let L := c-η
    let R := c+η
    let Q := fun y => χ y+δ
    let F := fun z : ℂ => P.eval z * ω z
    let K := fun (w z : ℂ) => F z/(z-w)
    let k : ℂ := (2*(Real.pi:ℂ)*I)⁻¹
    let T := fun w : ℂ => k*(graphHorizontal (K w) L (χ L) (Q L) -
      graphHorizontal (K w) R (χ R) (Q R) + graphUpward (K w) L R Q χ')
    AnalyticOnNhd ℂ T V →
    ∃ M : ℝ, ∀ᶠ w : ℂ in 𝓝 (cartPoint (χ c) c),
      |w.im-c| ≤ η/2 → w.re < Q w.im → w.re ≠ χ w.im →
      Integrable (fun y => physicalMomentDensity a b χ χ' P ω y /
        (physicalMomentPoint a b χ y-w)) →
      ‖k*(∫ y, physicalMomentDensity a b χ χ' P ω y /
        (physicalMomentPoint a b χ y-w))‖ ≤ M := by
  intro L R Q F K k T hT
  have hab : c-η ≤ c+η := by linarith
  have hDQ : ∀ y ∈ Icc (c-η) (c+η), HasDerivAt Q (χ' y) y :=
    fun y hy => (hχ y hy).add_const δ
  have B := graphStrip_regular_bank_extensions hab hχ hDQ hχ' hχ' hχ'' hχ''
    (fun y _ => lt_add_of_pos_right (χ y) hδ) hU hF hFace hVU hT
  let w₀ := cartPoint (χ c) c
  let kTail := (2/η)/(2*Real.pi) *
    (∫ y in (Ioc (c-η) (c+η))ᶜ, ‖physicalMomentDensity a b χ χ' P ω y‖)
  have hTail : 0 ≤ kTail := by
    unfold kTail
    exact mul_nonneg (by positivity) (integral_nonneg fun _ => norm_nonneg _)
  have hTc : ContinuousAt (fun w => ‖T w‖) w₀ :=
    (hT w₀ hCenter).continuousAt.norm
  have hFc : ContinuousAt (fun w => ‖T w-F w‖) w₀ :=
    (B.2.1 w₀ hCenter).continuousAt.norm
  have hTnear : ∀ᶠ w in 𝓝 w₀, ‖T w‖ < ‖T w₀‖+1 :=
    hTc.eventually (Iio_mem_nhds (by linarith))
  have hFnear : ∀ᶠ w in 𝓝 w₀, ‖T w-F w‖ < ‖T w₀-F w₀‖+1 :=
    hFc.eventually (Iio_mem_nhds (by linarith))
  refine ⟨max (‖T w₀‖+1) (‖T w₀-F w₀‖+1)+kTail, ?_⟩
  filter_upwards [hV.mem_nhds hCenter,hTnear,hFnear] with w hw hTw hFw
  intro hh hRight hNe hRow
  have ht := (physicalY2_split_at_regular_height hη hh hg hRow).2
  rw [physicalY2_regular_cut_split hη hLower hUpper hRow]
  apply (norm_add_le _ _).trans
  refine add_le_add ?_ ht
  rcases lt_or_gt_of_ne hNe with hWest | hEast
  · have hEq : k * graphUpward (K w) L R χ χ' = T w := B.2.2.1 w hw hWest
    change ‖k * graphUpward (K w) L R χ χ'‖ ≤ _
    rw [hEq]
    exact hTw.le.trans (le_max_left _ _)
  · have hl : c-η < w.im := by linarith [(abs_le.mp hh).1]
    have hr : w.im < c+η := by linarith [(abs_le.mp hh).2]
    have hEq : k * graphUpward (K w) L R χ χ' = T w - F w :=
      B.2.2.2 w hw hl hr hEast hRight
    change ‖k * graphUpward (K w) L R χ χ'‖ ≤ _
    rw [hEq]
    exact hFw.le.trans (le_max_right _ _)

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.physicalY2_regular_cut_locally_bounded
