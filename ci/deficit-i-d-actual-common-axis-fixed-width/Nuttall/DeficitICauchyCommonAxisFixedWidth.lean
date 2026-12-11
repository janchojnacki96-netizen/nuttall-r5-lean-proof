import Nuttall.DeficitILensCommonCollar

/-! A fixed-width guard inside the actual common inward-height band.
The two horizontal banks at one tip use the same axis chart. Different
tips with the same scales use the same width without identifying their
physical heights. -/

noncomputable section

open Set
open Nuttall.DeficitI.LensCommonCollar

namespace Nuttall.DeficitI

def d8AxisHeightSlack (q : Scales) : ℝ := q.my*(q.t₁-q.t₀)

theorem d8AxisHeightSlack_pos (q : Scales) : 0 < d8AxisHeightSlack q :=
  mul_pos q.my_pos (sub_pos.mpr q.t₀_lt_t₁)

def d8AxisFixedWidth (q : Scales) : ℝ := d8AxisHeightSlack q/8

/-- Any width using at most one eighth of the certified physical height
slack is admissible. Inward height u uses physical y=(-σ)u; the layout
does not reverse the upper chart accidentally. -/
theorem d8Chart_axisWidthGuard
    {q : Scales} {A : ℂ} {F F₁ F₂ Z Z₁ : ℂ → ℂ} {σ w : ℝ}
    (D : Chart q A F F₁ F₂ Z Z₁ σ) (hw : 0 < w) (hW : 8*w ≤ d8AxisHeightSlack q) :
    let η := -σ
    let y₀ := (Z (-(q.t₀ : ℂ))).im
    let y₁ := (Z (-(q.t₁ : ℂ))).im
    let u₀ := η*y₀
    let u₁ := η*y₁
    let l := u₀+w
    let a := u₀+2*w
    let r := u₀+4*w
    u₀ < l ∧ l < a ∧ a+w < r ∧ r < u₁ ∧ 4*w ≤ u₁-r ∧
      (∀ u ∈ Icc l r, η*u ∈ axisHeights q Z) := by
  intro η y₀ y₁ u₀ u₁ l a r
  have hT : q.t₀ ≤ q.t₁ := q.t₀_lt_t₁.le
  have hd₀ : q.t₀ ∈ Icc q.t₀ q.t₁ := ⟨le_rfl,hT⟩
  have hd₁ : q.t₁ ∈ Icc q.t₀ q.t₁ := ⟨hT,le_rfl⟩
  have hΔ : d8AxisHeightSlack q ≤ u₁-u₀ := by
    have H := D.axisHeight_increment hd₀ hd₁ hT
    change d8AxisHeightSlack q ≤ η*(y₁-y₀) at H
    rw [mul_sub] at H
    exact H
  have hl : u₀ < l := by dsimp only [l]; linarith only [hw]
  have hla : l < a := by dsimp only [l,a]; linarith only [hw]
  have har : a+w < r := by dsimp only [a,r]; linarith only [hw]
  have hr : r < u₁ := by dsimp only [r]; linarith only [hw,hW,hΔ]
  have hmargin : 4*w ≤ u₁-r := by dsimp only [r]; linarith only [hW,hΔ]
  refine ⟨hl,hla,har,hr,hmargin,?_⟩
  intro u hu
  have hu₀ : u₀ ≤ u := hl.le.trans hu.1
  have hu₁ : u ≤ u₁ := hu.2.trans hr.le
  rw [D.axisHeights_eq_uIcc]
  change η*u ∈ uIcc y₀ y₁
  rcases D.sign with hs | hs
  · have hu₀' : -y₀ ≤ u := by simpa [u₀,η,hs] using hu₀
    have hu₁' : u ≤ -y₁ := by simpa [u₁,η,hs] using hu₁
    have hy : y₁ ≤ y₀ := by linarith only [hu₀',hu₁']
    rw [uIcc_of_ge hy]
    have hη : η*u = -u := by simp [η,hs]
    rw [hη]
    exact ⟨by linarith only [hu₁'],by linarith only [hu₀']⟩
  · have hu₀' : y₀ ≤ u := by simpa [u₀,η,hs] using hu₀
    have hu₁' : u ≤ y₁ := by simpa [u₁,η,hs] using hu₁
    rw [uIcc_of_le (hu₀'.trans hu₁')]
    have hη : η*u = u := by simp [η,hs]
    rw [hη]
    exact ⟨hu₀',hu₁'⟩

theorem d8AxisFixedWidth_admissible (q : Scales) :
    0 < d8AxisFixedWidth q ∧ 8*d8AxisFixedWidth q ≤ d8AxisHeightSlack q := by
  have hW : 0 < d8AxisFixedWidth q := div_pos (d8AxisHeightSlack_pos q) (by norm_num)
  exact ⟨hW,(show 8*d8AxisFixedWidth q = d8AxisHeightSlack q by unfold d8AxisFixedWidth; ring).le⟩

end Nuttall.DeficitI
