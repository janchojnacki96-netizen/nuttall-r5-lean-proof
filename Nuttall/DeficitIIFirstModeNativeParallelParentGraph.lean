import Nuttall.DeficitIIFirstModeUpperParallelTestBudget
import Nuttall.DeficitICauchyActualStoppedLipSources
import Mathlib.Tactic

namespace Nuttall.DeficitII
open Complex Set Nuttall.DeficitI Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.LensCommonCollar Nuttall.DeficitI.LensEndpointAngles
open Nuttall.DeficitI.LensPhysicalOrientation
noncomputable section

/-- An image with an injective height parameter is a graph over its
own height, without extending analyticity or repicking the contour. -/
theorem firstMode_image_graph_of_height_injective
    (F : ℝ → ℂ) (J : Set ℝ)
    (hInj : InjOn (fun s => (F s).im) J) :
    ∃ x : ℝ → ℝ, ∀ w ∈ F '' J, w.re = x w.im := by
  classical
  let x (y : ℝ) :=
    if h : ∃ t ∈ J, (F t).im = y then
      (F (Classical.choose h)).re
    else 0
  refine ⟨x,?_⟩
  rintro _ ⟨t,ht,rfl⟩
  have hex : ∃ s ∈ J, (F s).im = (F t).im := ⟨t,ht,rfl⟩
  change (F t).re =
    (if h : ∃ s ∈ J, (F s).im = (F t).im then
      (F (Classical.choose h)).re else 0)
  rw [dif_pos hex]
  have hs := Classical.choose_spec hex
  rw [hInj hs.1 ht hs.2]

/-- Supply B200's graph input for one exact parallel parent.  The
strict signed height increment is enough for either endpoint sign;
no analytic finite-event argument or model change is needed. -/
theorem firstMode_stopped_native_parallel_parent_graph
    {q : Scales} {O : ℂ} {F F₁ F₂ Z Z₁ : ℂ → ℂ} {ω : ℝ}
    (C : Chart q O F F₁ F₂ Z Z₁ ω)
    (A : CauchyAnalyticSource)
    (j : Bool) {ρ stop : ℝ}
    (hρ : 0 < ρ) (hSmall : 2*q.c₁ ≤ q.C₁) (hStop : stop ≤ q.S)
    (hCarrier : A.closedSource =
      Z '' (lensHorizontal (q.c₁*ρ) j '' Icc (2*(q.C₁*ρ)) stop)) :
    ∃ x : ℝ → ℝ, ∀ w ∈ A.closedSource, w.re=x w.im := by
  let m := q.c₁*ρ
  let d := q.C₁*ρ
  let H := fun s => Z (lensHorizontal m j s)
  have hm : 0 < m := mul_pos q.c₁_pos hρ
  have hmd : 2*m ≤ d := by
    dsimp [m,d]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hSmall hρ.le
  have hmLt : m < 2*d := by linarith only [hm,hmd]
  have hInj : InjOn (fun t => (H t).im) (Icc (2*d) stop) := by
    intro x hx y hy hxy
    have hNo (s t : ℝ) (hs : s ∈ Icc (2*d) stop)
        (ht : t ∈ Icc (2*d) stop) (hst : s < t) (h : (H s).im=(H t).im) : False := by
      have hI := d8PhysicalParallelLens_signedHeight_increment
        C j hm.le hmLt hStop hs ht hst.le
      change q.my*(t-s) ≤ -ω*((H t).im-(H s).im) at hI
      rw [h,sub_self,mul_zero] at hI
      exact (not_le_of_gt (mul_pos q.my_pos (sub_pos.mpr hst))) hI
    rcases lt_trichotomy x y with h|h|h
    · exact (hNo x y hx hy h hxy).elim
    · exact h
    · exact (hNo y x hy hx h hxy.symm).elim
  obtain ⟨x,hx⟩ := firstMode_image_graph_of_height_injective H _ hInj
  refine ⟨x,?_⟩
  intro w hw
  apply hx w
  rw [hCarrier] at hw
  obtain ⟨u,⟨t,ht,rfl⟩,rfl⟩ := hw
  exact ⟨t,ht,rfl⟩

end
end Nuttall.DeficitII
