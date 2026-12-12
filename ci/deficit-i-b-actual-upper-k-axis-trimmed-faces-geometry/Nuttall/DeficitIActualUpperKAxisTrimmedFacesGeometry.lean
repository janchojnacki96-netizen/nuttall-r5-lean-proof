import Nuttall.DeficitILensCommonCollar
import Nuttall.DeficitITruncatedDeformation

namespace Nuttall.DeficitI
open Complex Set Filter Metric TruncatedDeformation LensCommonCollar LensHorizontalOverlap
open scoped Topology
noncomputable section

/-- An actual upper regular K center has a nonempty closed horizontal
trim on both sides in any common chart neighborhood: heights remain
strictly inside the same axis band, and the left edge stays to the
right of the old source line. This is physical geometry only. -/
theorem actual_upper_K_axis_neighborhood_contains_both_trimmed_faces
    {q : Scales} {a b y : ℝ} {χ : ℝ→ℝ} {Z : ℂ→ℂ} {O : Set ℂ}
    (hO : IsOpen O) (hk : cartPoint (χ y) y∈O)
    (hχ : ContinuousOn χ (Icc (-b) b)) (hy : y∈Ioo (-b) b)
    (hRight : a<χ y)
    (hY : y∈Ioo (min (Z (-(q.t₀:ℂ))).im (Z (-(q.t₁:ℂ))).im)
      (max (Z (-(q.t₀:ℂ))).im (Z (-(q.t₁:ℂ))).im)) :
    ∃ e α β : ℝ, 0<e ∧ α<y ∧ y<β ∧
      Icc α β⊆Ioo (-b) b ∧
      Icc α β⊆Ioo (min (Z (-(q.t₀:ℂ))).im (Z (-(q.t₁:ℂ))).im)
        (max (Z (-(q.t₀:ℂ))).im (Z (-(q.t₁:ℂ))).im) ∧
      (∀ s∈Icc α β, a<χ s-e) ∧
      ∀ s∈Icc α β, ∀ x∈Icc (χ s-e) (χ s+e), cartPoint x s∈O := by
  let k := cartPoint (χ y) y
  let A := min (Z (-(q.t₀:ℂ))).im (Z (-(q.t₁:ℂ))).im
  let B := max (Z (-(q.t₀:ℂ))).im (Z (-(q.t₁:ℂ))).im
  obtain ⟨r,hr,hBall⟩ := Metric.isOpen_iff.mp hO k hk
  let e := min (r/4) ((χ y-a)/4)
  have he : 0<e := lt_min (by linarith only [hr]) (by linarith only [hRight])
  have hχy : ContinuousAt χ y := hχ.continuousAt (Icc_mem_nhds hy.1 hy.2)
  have hχN : ∀ᶠ s : ℝ in 𝓝 y, |χ s-χ y|<e := by
    apply (hχy.tendsto.eventually (Ioo_mem_nhds (show χ y-e<χ y by linarith only [he])
      (show χ y<χ y+e by linarith only [he]))).mono
    intro s hs
    exact abs_lt.mpr ⟨by linarith only [hs.1],by linarith only [hs.2]⟩
  have hN : ∀ᶠ s : ℝ in 𝓝 y, s∈Ioo (-b) b ∧ s∈Ioo A B ∧ |χ s-χ y|<e := by
    have hn₁ : ∀ᶠ s : ℝ in 𝓝 y, s ∈ Ioo (-b) b := Ioo_mem_nhds hy.1 hy.2
    have hn₂ : ∀ᶠ s : ℝ in 𝓝 y, s ∈ Ioo A B := Ioo_mem_nhds hY.1 hY.2
    exact hn₁.and (hn₂.and hχN)
  obtain ⟨δ,hδ,hδB⟩ := Metric.eventually_nhds_iff_ball.mp hN
  let θ := min (δ/2) (r/4)
  have hθ : 0<θ := lt_min (by linarith only [hδ]) (by linarith only [hr])
  let α := y-θ
  let β := y+θ
  have hθδ : θ<δ := (min_le_left _ _).trans_lt (by linarith only [hδ])
  have hθr : θ≤r/4 := min_le_right _ _
  have hFit (s : ℝ) (hs : s∈Icc α β) : |s-y|≤θ ∧ s∈Ioo (-b) b ∧ s∈Ioo A B ∧ |χ s-χ y|<e := by
    have hsD : |s-y|≤θ := abs_le.mpr
      ⟨by have h := hs.1; change y-θ≤s at h; linarith only [h],
       by have h := hs.2; change s≤y+θ at h; linarith only [h]⟩
    have hsB : s∈ball y δ := by
      rw [mem_ball,Real.dist_eq]
      exact hsD.trans_lt hθδ
    exact ⟨hsD,hδB s hsB⟩
  refine ⟨e,α,β,he,by dsimp [α]; linarith only [hθ],by dsimp [β]; linarith only [hθ],
    fun s hs => (hFit s hs).2.1,fun s hs => (hFit s hs).2.2.1,?_,?_⟩
  · intro s hs
    have hL := (abs_lt.mp (hFit s hs).2.2.2).1
    have he' : e≤(χ y-a)/4 := min_le_right _ _
    linarith only [hL,he',hRight]
  · intro s hs x hx
    apply hBall
    have hX : |x-χ s|≤e := abs_le.mpr ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
    have hX' : |x-χ y|≤|x-χ s|+|χ s-χ y| := by
      have H := abs_add_le (x-χ s) (χ s-χ y)
      rwa [sub_add_sub_cancel] at H
    have he' : e≤r/4 := min_le_left _ _
    have hBds : |x-χ y|+|s-y|<r := by
      linarith only [hX,hX',(hFit s hs).2.2.2,(hFit s hs).1.trans hθr,he',hr]
    rw [mem_ball,dist_eq_norm]
    have hEq : cartPoint x s-k = ((x-χ y:ℝ):ℂ)+((s-y:ℝ):ℂ)*I := by
      unfold k cartPoint
      push_cast
      ring
    rw [hEq]
    apply (norm_add_le _ _).trans_lt
    simpa only [Complex.norm_real,Real.norm_eq_abs,norm_mul,Complex.norm_I,mul_one] using hBds

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_upper_K_axis_neighborhood_contains_both_trimmed_faces
