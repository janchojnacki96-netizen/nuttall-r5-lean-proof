import Nuttall.DeficitICauchyActualParallelFixedWindowStop
import Nuttall.DeficitICauchyActualMiddleHeightGaps

/-! Actual cross-parent incidences of the endpoint lips with the
literal stopped middle. The angular turn is controlled by radius,
not by a false premise of monotonicity in physical height. -/

noncomputable section

open Complex Set Metric
open Nuttall.DeficitI.LensCommonCollar Nuttall.DeficitI.LensHorizontalOverlap
open Nuttall.DeficitI.LensEndpointAngles Nuttall.DeficitI.LensPhysicalOrientation

namespace Nuttall.DeficitI

/-- The old collar and angular turn stay inside a physical tip
neighborhood of radius V·2C₁ρ. Every point of the actual multipart
middle stays at least δ away in projected height. This gives the
exact remaining positive margin whenever ρ is sufficiently small. -/
theorem d8ActualEarlyEndpoint_middle_gap
    {q : Scales} {A : ℂ} {F F₁ F₂ Z Z₁ : ℂ → ℂ} {σ ρ start b δ yL yU : ℝ}
    (D : Chart q A F F₁ F₂ Z Z₁ σ) (bank : Bool) (G : ℝ → ℝ)
    (hρ : 0 < ρ) (hStart : 0 ≤ start) (hCut : 2*(q.C₁*ρ) ≤ q.S)
    (hTip : A.im = b ∨ A.im = -b)
    (hBand : Icc yL yU ⊆ Icc (-b+δ) (b-δ)) :
    let d := q.C₁*ρ
    ∀ z ∈ ((Z '' (lensRay bank '' Icc start d)) ∪
      (Z '' (lensTransition ρ q.c₁ q.C₁ bank '' Icc d (2*d)))),
      ∀ y ∈ Icc yL yU, δ-q.V*(2*d) ≤ ‖graphPoint G y-z‖ := by
  intro d z hz y hy
  have hd : 0 ≤ d := mul_nonneg q.C₁_nonneg hρ.le
  have hS : 0 ≤ q.S := q.t₀_pos.le.trans (q.t₀_lt_t₁.le.trans q.t₁_lt_S.le)
  have hReach (u : ℂ) (hu : ‖u‖ ≤ 2*d) : ‖Z u-A‖ ≤ q.V*(2*d) := by
    have hu' : u ∈ closedBall (0 : ℂ) q.S := by
      rw [mem_closedBall,dist_zero_right]
      exact hu.trans hCut
    have H := D.distortion 0 (mem_closedBall_self hS) u hu'
    rw [D.zero,sub_zero] at H
    exact H.trans (mul_le_mul_of_nonneg_left hu q.V_pos.le)
  have hz' : ‖z-A‖ ≤ q.V*(2*d) := by
    rcases hz with ⟨u,⟨t,ht,rfl⟩,rfl⟩|⟨u,⟨t,ht,rfl⟩,rfl⟩
    · apply hReach
      have ht₀ : 0 ≤ t := hStart.trans ht.1
      have hN : ‖lensRay bank t‖=t := by
        unfold lensRay lensRayDir
        rw [norm_mul,Complex.norm_of_nonneg ht₀]
        simp [Complex.norm_exp,Complex.mul_re]
      rw [hN]
      linarith only [ht.2,hd]
    · apply hReach
      have ht₀ : 0 ≤ t := hd.trans ht.1
      have hN : ‖lensTransition ρ q.c₁ q.C₁ bank t‖ = t := lensPoint_norm t bank _ ht₀
      exact hN.trans_le ht.2
  have hY : δ ≤ ‖graphPoint G y-A‖ := by
    have hB := hBand hy
    have hIm : (graphPoint G y).im=y := by simp [graphPoint,Complex.mul_im]
    rcases hTip with ht|ht
    · have H := Complex.im_le_norm (A-graphPoint G y)
      rw [Complex.sub_im,ht,hIm,norm_sub_rev] at H
      linarith only [H,hB.2]
    · have H := Complex.im_le_norm (graphPoint G y-A)
      rw [Complex.sub_im,ht,hIm] at H
      linarith only [H,hB.1]
  have H := norm_sub_norm_le (graphPoint G y-A) (z-A)
  rw [sub_sub_sub_cancel_right] at H
  linarith only [H,hz',hY]

/-- Under the one fixed small-radius reach inequality, either
old-collar/turn bank is disjoint from the whole literal middle. -/
theorem d8ActualEarlyEndpoint_middle_disjoint
    {q : Scales} {A : ℂ} {F F₁ F₂ Z Z₁ : ℂ → ℂ} {σ ρ start b δ yL yU : ℝ}
    (D : Chart q A F F₁ F₂ Z Z₁ σ) (bank : Bool) (G : ℝ → ℝ)
    (hρ : 0 < ρ) (hStart : 0 ≤ start) (hCut : 2*(q.C₁*ρ) ≤ q.S)
    (hTip : A.im = b ∨ A.im = -b)
    (hBand : Icc yL yU ⊆ Icc (-b+δ) (b-δ)) (hClear : q.V*(2*(q.C₁*ρ)) < δ) :
    let d := q.C₁*ρ
    Disjoint ((Z '' (lensRay bank '' Icc start d)) ∪
      (Z '' (lensTransition ρ q.c₁ q.C₁ bank '' Icc d (2*d)))) (graphPoint G '' Icc yL yU) := by
  intro d
  apply Set.disjoint_left.mpr
  rintro z hz ⟨y,hy,rfl⟩
  have H := d8ActualEarlyEndpoint_middle_gap D bank G hρ hStart hCut hTip hBand _ hz y hy
  rw [sub_self,norm_zero] at H
  linarith only [hClear,H]

/-- A clipped parallel prefix and the other bank's literal middle
cannot meet. Its true oriented height reaches the middle only at
the one same-height seam; at that height the actual two bank
values are distinct. -/
theorem d8ActualParallel_clipped_disjoint_oppositeMiddle
    {q : Scales} {A : ℂ} {F F₁ F₂ Z Z₁ : ℂ → ℂ} {tip : Bool}
    (D : Chart q A F F₁ F₂ Z Z₁ (sideSign tip))
    {ρ : ℝ} (hρ : ρ ∈ Ioc 0 q.ρmax) (hSmall : 2*q.c₁ ≤ q.C₁) (right : Bool)
    {stop y₀ : ℝ} (hStop : stop ∈ Icc (2*(q.C₁*ρ)) q.upper)
    {G Gopp : ℝ → ℝ} {Y : Set ℝ}
    (hY : ∀ y ∈ Y, (-sideSign tip)*y₀ ≤ (-sideSign tip)*y)
    (hBank : G y₀ ≠ Gopp y₀)
    (hSeam : Z (lensHorizontal (q.c₁*ρ) (endpointLensUpper tip right) stop) = graphPoint G y₀) :
    Disjoint
      ((fun t => Z (lensHorizontal (q.c₁*ρ) (endpointLensUpper tip right) t)) ''
        Icc (2*(q.C₁*ρ)) stop)
      (graphPoint Gopp '' Y) := by
  let P (t : ℝ) := Z (lensHorizontal (q.c₁*ρ) (endpointLensUpper tip right) t)
  let η := -sideSign tip
  have hM : StrictMonoOn (fun t => η*(P t).im) (Icc (2*(q.C₁*ρ)) q.upper) :=
    d8ActualParallel_inwardHeight_strictMono D hρ hSmall right
  have hI (g : ℝ → ℝ) (y : ℝ) : (graphPoint g y).im = y := by
    simp [graphPoint,Complex.mul_im]
  have hSeam' : P stop = graphPoint G y₀ := hSeam
  apply Set.disjoint_left.mpr
  rintro z ⟨t,ht,hT⟩ ⟨y,hy,hYz⟩
  have ht' : t ∈ Icc (2*(q.C₁*ρ)) q.upper := ⟨ht.1,ht.2.trans hStop.2⟩
  have hEq : P t = graphPoint Gopp y := hT.trans hYz.symm
  have hLe : η*(P t).im ≤ η*(P stop).im := hM.monotoneOn ht' hStop ht.2
  have hGe : η*(P stop).im ≤ η*(P t).im := by
    simpa only [hSeam',hEq,hI] using hY y hy
  have ht₀ : t = stop := hM.injOn ht' hStop (le_antisymm hLe hGe)
  have hXY : graphPoint G y₀ = graphPoint Gopp y :=
    hSeam'.symm.trans ((congrArg P ht₀).symm.trans hEq)
  have hy₀ : y = y₀ := by
    simpa only [hI] using (congrArg Complex.im hXY).symm
  subst y
  exact hBank (by simpa [graphPoint,Complex.mul_re] using congrArg Complex.re hXY)

end Nuttall.DeficitI
