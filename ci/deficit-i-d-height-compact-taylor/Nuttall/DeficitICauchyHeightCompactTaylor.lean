import Nuttall.DeficitICauchyArcGeometry
import Mathlib.Topology.ContinuousOn

/-! Exact local Taylor jets for the height method. A clamp supplies
measurable representatives, but is the identity on the whole physical
support; its own derivatives are never used to set the tangent. -/

noncomputable section

open Set

namespace Nuttall.DeficitI

def d8HeightClamp (a b y : ℝ) : ℝ := max a (min b y)

theorem d8HeightClamp_mem {a b : ℝ} (hab : a ≤ b) (y : ℝ) :
    d8HeightClamp a b y ∈ Icc a b :=
  ⟨le_max_left _ _,max_le hab (min_le_left _ _)⟩

theorem d8HeightClamp_eq {a b y : ℝ} (hy : y ∈ Icc a b) :
    d8HeightClamp a b y = y := by
  rw [d8HeightClamp,min_eq_right hy.2,max_eq_right hy.1]

theorem d8HeightClamp_comp_continuous {a b : ℝ} {g : ℝ → ℝ}
    (hab : a ≤ b) (hg : ContinuousOn g (Icc a b)) :
    Continuous (fun y => g (d8HeightClamp a b y)) := by
  have hc : Continuous (d8HeightClamp a b) := by
    unfold d8HeightClamp
    fun_prop
  exact hg.comp_continuous hc (d8HeightClamp_mem hab)

/-- The checked sharp arc estimate applies verbatim to a real height
graph after the shift y=a+x. Both orders t<s and s<t are preserved. -/
theorem d8HeightGraph_realTaylor
    {a b k : ℝ} {g g₁ : ℝ → ℝ}
    (h₀ : ∀ u ∈ Icc a b, HasDerivAt g (g₁ u) u)
    (h₁ : ∀ u ∈ Icc a b, HasDerivAt g₁ (deriv g₁ u) u)
    (hk : ∀ u ∈ Icc a b, |deriv g₁ u| ≤ k)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    |g₁ t-g₁ s| ≤ k*|t-s| ∧ |g t-g s-(t-s)*g₁ s| ≤ k*(t-s)^2/2 := by
  let G (x : ℝ) : ℂ := (g (a+x) : ℂ)
  let V (x : ℝ) : ℂ := (g₁ (a+x) : ℂ)
  let A (x : ℝ) : ℂ := ((deriv g₁ (a+x) : ℝ) : ℂ)
  have hRange {x : ℝ} (hx : x ∈ Icc 0 (b-a)) : a+x ∈ Icc a b := by
    exact ⟨le_add_of_nonneg_right hx.1,by linarith only [hx.2]⟩
  have hShift (x : ℝ) : HasDerivAt (fun y : ℝ => a+y) 1 x :=
    (hasDerivAt_id' x).const_add a
  have hG (x : ℝ) (hx : x ∈ Icc 0 (b-a)) : HasDerivAt G (V x) x := by
    have H := ((h₀ (a+x) (hRange hx)).comp x (hShift x)).ofReal_comp
    simpa only [Function.comp_apply,G,V,mul_one] using H
  have hV (x : ℝ) (hx : x ∈ Icc 0 (b-a)) : HasDerivAt V (A x) x := by
    have H := ((h₁ (a+x) (hRange hx)).comp x (hShift x)).ofReal_comp
    simpa only [Function.comp_apply,V,A,mul_one] using H
  have hA (x : ℝ) (hx : x ∈ Icc 0 (b-a)) : ‖A x‖ ≤ k := by
    simpa only [A,Complex.norm_real,Real.norm_eq_abs] using hk (a+x) (hRange hx)
  have hs' : s-a ∈ Icc 0 (b-a) := ⟨sub_nonneg.mpr hs.1,sub_le_sub_right hs.2 a⟩
  have ht' : t-a ∈ Icc 0 (b-a) := ⟨sub_nonneg.mpr ht.1,sub_le_sub_right ht.2 a⟩
  have H := cauchyArc_taylor_bounds hs' ht' hG hV hA
  have harg₁ : a+(s-a) = s := by ring
  have harg₂ : a+(t-a) = t := by ring
  have harg₃ : t-a-(s-a) = t-s := by ring
  simp only [G,V,harg₁,harg₂,harg₃] at H
  have hcast₁ : (g₁ t : ℂ)-(g₁ s : ℂ) = ((g₁ t-g₁ s : ℝ) : ℂ) := by
    push_cast <;> rfl
  have hcast₂ : (g t : ℂ)-(g s : ℂ)-((t-s : ℝ) : ℂ)*(g₁ s : ℂ) =
      ((g t-g s-(t-s)*g₁ s : ℝ) : ℂ) := by
    push_cast <;> rfl
  simpa only [hcast₁,hcast₂,Complex.norm_real,Real.norm_eq_abs] using H

end Nuttall.DeficitI
