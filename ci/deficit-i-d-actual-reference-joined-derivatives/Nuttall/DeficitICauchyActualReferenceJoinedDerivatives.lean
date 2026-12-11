import Nuttall.DeficitICauchyActualReferenceTameFromChart

/-! Canonical first and second derivatives of the actual joined
reference banks throughout the closed fixed window. The stated
numeric derivative caps alone are not used to infer differentiability. -/

noncomputable section

open Complex Set Filter
open scoped Topology
open Nuttall.DeficitI.LensCommonCollar Nuttall.DeficitI.LensHorizontalOverlap
open Nuttall.DeficitI.LensGlobalBlend

namespace Nuttall.DeficitI

/-- Public blend calculus plus the actual jets at nearby interior
heights suffice. At the two seams use the full-neighborhood verified
physical joins, not a differentiability assumption on a piecewise if. -/
theorem d8JoinedPhysical_hasDerivAt_pair_on
    {l r a w ρ B K : ℝ} {χ x : ℝ → ℝ}
    (right : Bool) (hw : 0 < w) (hla : l < a) (har : a+w < r)
    (hX : ∀ y ∈ Icc l r, D8RealJetBoundAt x (deriv x) (deriv (deriv x) y) y B K)
    (hC : ∀ y ∈ Icc l r, D8RealJetBoundAt χ (deriv χ) (deriv (deriv χ) y) y B K) :
    let G := joinedPhysical l r a w ρ right χ x
    ∀ y ∈ Icc l r, HasDerivAt G (deriv G y) y ∧
      HasDerivAt (deriv G) (deriv (deriv G) y) y := by
  intro G y hy
  have hA : a < r := by linarith only [hw,har]
  by_cases hl : y ≤ l
  · have he : G =ᶠ[𝓝 y] x := by
      filter_upwards [Iio_mem_nhds (hl.trans_lt hla)] with t ht
      exact joinedPhysical_eq_left right hw hA ht.le
    have HX := hX y hy
    exact ⟨(HX.localDerivative.self_of_nhds.congr_of_eventuallyEq he.symm).differentiableAt.hasDerivAt,
      (HX.next.congr_of_eventuallyEq he.deriv.symm).differentiableAt.hasDerivAt⟩
  · have hly : l < y := lt_of_not_ge hl
    by_cases hr : r ≤ y
    · have he : G =ᶠ[𝓝 y] (fun t => χ t+sideSign right*ρ) := by
        filter_upwards [Ioi_mem_nhds (har.trans_le hr)] with t ht
        exact joinedPhysical_eq_right right hw hla ht.le
      have H := hC y hy
      have hD : deriv G =ᶠ[𝓝 y] deriv χ := he.deriv.trans <|
        H.localDerivative.mono fun t ht => (ht.add_const _).deriv
      exact ⟨((H.localDerivative.self_of_nhds.add_const _).congr_of_eventuallyEq
        he.symm).differentiableAt.hasDerivAt,
        (H.next.congr_of_eventuallyEq hD.symm).differentiableAt.hasDerivAt⟩
    · have hyr : y < r := lt_of_not_ge hr
      have hn : Ioo l r ∈ 𝓝 y := Ioo_mem_nhds hly hyr
      have he : G =ᶠ[𝓝 y] physicalBlend a w ρ right χ x := by
        filter_upwards [hn] with t ht
        simp [G,joinedPhysical,not_le_of_gt ht.1,not_le_of_gt ht.2]
      have H (t : ℝ) (ht : t ∈ Icc l r) :=
        physicalBlend_jet (a := a) (ρ := ρ)
          (χDD := deriv (deriv χ)) (xDD := deriv (deriv x)) right hw
          (hC t ht).localDerivative.self_of_nhds (hX t ht).localDerivative.self_of_nhds
          (hC t ht).next (hX t ht).next
      have hD : deriv G =ᶠ[𝓝 y] physicalBlendD a w ρ right χ x (deriv χ) (deriv x) :=
        he.deriv.trans <| hn.mono fun t ht => (H t ⟨ht.1.le,ht.2.le⟩).1.deriv
      exact ⟨((H y hy).1.congr_of_eventuallyEq he.symm).differentiableAt.hasDerivAt,
        ((H y hy).2.congr_of_eventuallyEq hD.symm).differentiableAt.hasDerivAt⟩

theorem d8ActualReference_windowHasDerivAt
    {q : Scales} {A : ℂ} {F F₁ F₂ Z Z₁ : ℂ → ℂ}
    (D : Chart q A F F₁ F₂ Z Z₁ (-1)) {χ : ℝ → ℝ}
    (hχ : ∀ t ∈ Icc q.t₀ q.t₁, graphPoint χ (Z (-(t : ℂ))).im = Z (-(t : ℂ)))
    {ρ : ℝ} (hρ : ρ ∈ Ioc 0 q.ρmax) (right : Bool) :
    let w := d8AxisFixedWidth q
    let y₀ := (Z (-(q.t₀ : ℂ))).im
    let l := y₀+w
    let a := y₀+2*w
    let r := y₀+4*w
    let x := d8ActualOldHorizontalBank q Z false right ρ
    let G := joinedPhysical l r a w ρ right χ x
    ∀ y ∈ Icc l r, HasDerivAt G (deriv G y) y ∧
      HasDerivAt (deriv G) (deriv (deriv G) y) y := by
  intro w y₀ l a r x G
  have hw' := d8AxisFixedWidth_admissible q
  have hGuard := d8Chart_axisWidthGuard D hw'.1 hw'.2
  simp only [neg_neg,one_mul] at hGuard
  have H := d8ActualReference_windowJetData D hχ hρ
  exact d8JoinedPhysical_hasDerivAt_pair_on right hw'.1 hGuard.2.1 hGuard.2.2.1
    (fun y hy => by
      cases right
      · exact (H y hy).2.2.2.1
      · exact (H y hy).2.2.1)
    (fun y hy => (H y hy).2.2.2.2)

end Nuttall.DeficitI
