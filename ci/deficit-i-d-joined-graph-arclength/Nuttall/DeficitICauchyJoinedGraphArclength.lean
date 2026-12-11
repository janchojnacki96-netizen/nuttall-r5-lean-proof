import Nuttall.DeficitICauchyArclengthParam
import Nuttall.DeficitILensGlobalBlend
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! True finite arclength on the guarded lens graph. A signed height
parameter selects the direction of traversal without changing the
physical graph, its measure, or its actual guards. -/

namespace Nuttall.DeficitI

open Complex Set
open Nuttall.DeficitI.LensHorizontalOverlap Nuttall.DeficitI.LensGlobalBlend

noncomputable section

def d8GuardedGraphPoint (g : ℝ → ℝ) (η y₀ t : ℝ) : ℂ :=
  graphPoint g (y₀+η*t)

def d8GuardedGraphVelocity (g : ℝ → ℝ) (η y₀ t : ℝ) : ℂ :=
  (η : ℂ) * (((deriv g (y₀+η*t) : ℝ) : ℂ) + I)

def d8GuardedGraphAcceleration (g : ℝ → ℝ) (η y₀ t : ℝ) : ℂ :=
  (η : ℂ) * (((deriv (deriv g) (y₀+η*t) : ℝ) : ℂ) * (η : ℂ))

theorem d8GuardedGraphPoint_im (g : ℝ → ℝ) (η y₀ t : ℝ) :
    (d8GuardedGraphPoint g η y₀ t).im = y₀+η*t := by
  simp [d8GuardedGraphPoint,graphPoint,Complex.mul_im]

theorem d8GuardedGraphVelocity_im (g : ℝ → ℝ) (η y₀ t : ℝ) :
    (d8GuardedGraphVelocity g η y₀ t).im = η := by
  simp [d8GuardedGraphVelocity,Complex.mul_im]

private theorem d8GuardedGraph_jets {g : ℝ → ℝ} {η y₀ t : ℝ}
    (hg : ContDiffAt ℝ 2 g (y₀+η*t)) :
    HasDerivAt (d8GuardedGraphPoint g η y₀) (d8GuardedGraphVelocity g η y₀ t) t ∧
      HasDerivAt (d8GuardedGraphVelocity g η y₀) (d8GuardedGraphAcceleration g η y₀ t) t := by
  have hY : HasDerivAt (fun x : ℝ => y₀+η*x) η t := by
    simpa only [mul_one] using (((hasDerivAt_id' t).const_mul η).const_add y₀)
  have h₁ : HasDerivAt g (deriv g (y₀+η*t)) (y₀+η*t) :=
    (hg.differentiableAt (by norm_num)).hasDerivAt
  have h₂ : HasDerivAt (deriv g) (deriv (deriv g) (y₀+η*t)) (y₀+η*t) :=
    ((hg.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt
  refine ⟨?_,?_⟩
  · have hP : d8GuardedGraphPoint g η y₀ =
        (fun x : ℝ => ((g (y₀+η*x) : ℝ) : ℂ)) + (fun x : ℝ => (y₀+η*x) • I) := by
      funext x
      simp only [d8GuardedGraphPoint,graphPoint,Pi.add_apply,Complex.real_smul]
    have hV : d8GuardedGraphVelocity g η y₀ t =
        (((deriv g (y₀+η*t)*η : ℝ) : ℂ)) + η • I := by
      simp only [d8GuardedGraphVelocity,Complex.ofReal_mul,Complex.real_smul]
      ring
    rw [hP,hV]
    exact (h₁.comp t hY).ofReal_comp.add (hY.smul_const I)
  · have hV : d8GuardedGraphVelocity g η y₀ =
        η • (fun x : ℝ => (((deriv g (y₀+η*x) : ℝ) : ℂ) + I)) := by
      funext x
      simp only [d8GuardedGraphVelocity,Pi.smul_apply,Complex.real_smul]
    have hA : d8GuardedGraphAcceleration g η y₀ t =
        η • (((deriv (deriv g) (y₀+η*t)*η : ℝ) : ℂ)) := by
      simp only [d8GuardedGraphAcceleration,Complex.ofReal_mul,Complex.real_smul]
    rw [hV,hA]
    exact ((h₂.comp t hY).ofReal_comp.add_const I).const_smul η

/-- The actual guarded graph supplies the existing D arclength
constructor with regular data. The open physical height domain and
the exact guarded derivative caps are explicit, separate inputs. -/
theorem d8JoinedPhysical_graph_regular
    {χ x : ℝ → ℝ} {Y : Set ℝ} {l r a w ρ η y₀ lo b e hi B K : ℝ}
    (right : Bool) (hY : IsOpen Y) (hw : 0 < w) (hl : l < a) (hr : a+w < r)
    (he : ∀ y ∈ Y, y ≤ l → ContDiffAt ℝ 2 x y)
    (hb : ∀ y ∈ Y, y ∈ Ioo l r → ContDiffAt ℝ 2 χ y ∧ ContDiffAt ℝ 2 x y)
    (hc : ∀ y ∈ Y, r ≤ y → ContDiffAt ℝ 2 χ y)
    (hmap : MapsTo (fun t : ℝ => y₀+η*t) (Ioo lo hi) Y)
    (hη : η = 1 ∨ η = -1)
    (hlb : lo < b) (hbe : b ≤ e) (heh : e < hi) :
    let g := joinedPhysical l r a w ρ right χ x
    (∀ t ∈ Icc b e, |deriv g (y₀+η*t)| ≤ B) →
    (∀ t ∈ Icc b e, |deriv (deriv g) (y₀+η*t)| ≤ K) →
    CauchyRegularCurveData (d8GuardedGraphPoint g η y₀)
      (d8GuardedGraphVelocity g η y₀) (d8GuardedGraphAcceleration g η y₀)
      lo b e hi 1 K (B+1) := by
  intro g hB hK
  have hC : ContDiffOn ℝ 2 g Y := joinedPhysical_contDiffOn Y right hw hl hr he hb hc
  have hJ (t : ℝ) (ht : t ∈ Ioo lo hi) := d8GuardedGraph_jets (η := η) (y₀ := y₀) (t := t)
    ((hC _ (hmap ht)).contDiffAt (hY.mem_nhds (hmap ht)))
  have hV (t : ℝ) : 1 ≤ ‖d8GuardedGraphVelocity g η y₀ t‖ := by
    have H := Complex.abs_im_le_norm (d8GuardedGraphVelocity g η y₀ t)
    rw [d8GuardedGraphVelocity_im] at H
    rcases hη with h | h <;> simpa [h] using H
  have hηN : ‖(η : ℂ)‖ = 1 := by
    rcases hη with h | h <;> simp [h]
  refine ⟨hlb,hbe,heh,fun t ht => (hJ t ht).1,fun t ht => (hJ t ht).2,
    fun t _ => norm_pos_iff.mp ((by norm_num : (0:ℝ) < 1).trans_le (hV t)),
    by norm_num,fun t _ => hV t,?_,?_⟩
  · intro t ht
    change ‖(η : ℂ) * (((deriv g (y₀+η*t) : ℝ) : ℂ) + I)‖ ≤ B+1
    rw [norm_mul,hηN,one_mul]
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real,Real.norm_eq_abs,Complex.norm_I]
    exact add_le_add (hB t ht) le_rfl
  · intro t ht
    simp only [d8GuardedGraphAcceleration,norm_mul,hηN,one_mul,mul_one,
      Complex.norm_real,Real.norm_eq_abs]
    exact hK t ht

/-- No second arclength construction is made: use the established D
constructor, with exact endpoints, image, and strict signed physical
height in its true arclength coordinate. -/
theorem d8GuardedGraph_finiteArclength
    {g : ℝ → ℝ} {η y₀ lo b e hi B K : ℝ} (hη : η=1 ∨ η= -1)
    (H : CauchyRegularCurveData (d8GuardedGraphPoint g η y₀)
      (d8GuardedGraphVelocity g η y₀) (d8GuardedGraphAcceleration g η y₀)
      lo b e hi 1 K (B+1)) :
    let v := d8GuardedGraphVelocity g η y₀
    let L := cauchyCurveArclength v b e
    let γ := cauchyCurveArclengthParam (d8GuardedGraphPoint g η y₀) v b lo hi
    let T := cauchyCurveArclengthTangent v b lo hi
    CauchyBoundedCurvatureArcData γ T (2*K) L ∧
      γ '' Icc 0 L = (d8GuardedGraphPoint g η y₀) '' Icc b e ∧
      γ 0 = d8GuardedGraphPoint g η y₀ b ∧ γ L = d8GuardedGraphPoint g η y₀ e ∧
      StrictMonoOn (fun s => η*(γ s).im) (Icc 0 L) := by
  intro v L γ T
  refine ⟨by simpa using H.arclengthParam,H.arclengthParam_image,
    H.arclengthParam_endpoints.1,H.arclengthParam_endpoints.2,?_⟩
  have hη₂ : η*η=1 := by rcases hη with h | h <;> rw [h] <;> norm_num
  have hfix (t : ℝ) : η*(y₀+η*t) = η*y₀+t := by
    calc
      _ = η*y₀+(η*η)*t := by ring
      _ = _ := by rw [hη₂,one_mul]
  intro s hs t ht hst
  change η*(d8GuardedGraphPoint g η y₀ (cauchyCurveArclengthInv v b lo hi s)).im <
    η*(d8GuardedGraphPoint g η y₀ (cauchyCurveArclengthInv v b lo hi t)).im
  simp only [d8GuardedGraphPoint_im,hfix]
  linarith only [H.inverse_strictMonoOn hs ht hst]

end
end Nuttall.DeficitI
