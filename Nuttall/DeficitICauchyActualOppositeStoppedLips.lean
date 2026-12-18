import Nuttall.DeficitICauchyActualEndpointMiddleIncidences
import Nuttall.DeficitICauchyActualClippedModelIncidences

/-! Cross-bank topology on the exactly clipped true lens lips. The
same fixed middle span is used by both banks. Model supports include
the actual native collar, turn and stopped parallel continuation. -/

noncomputable section

open Complex Set
open Nuttall.DeficitI.LensCommonCollar Nuttall.DeficitI.LensHorizontalOverlap
open Nuttall.DeficitI.LensEndpointAngles Nuttall.DeficitI.LensPhysicalOrientation
open Nuttall.DeficitI.LensActualEndpointSupport

namespace Nuttall.DeficitI

theorem d8ActualStoppedModel_disjoint_oppositeMiddle
    {q : Scales} {A : ℂ} {F F₁ F₂ Z Z₁ : ℂ → ℂ} {tip : Bool}
    (D : Chart q A F F₁ F₂ Z Z₁ (sideSign tip))
    {ρ start stop b δ l u y₀ : ℝ} (right : Bool)
    (hρ : ρ ∈ Ioc 0 q.ρmax) (hSmall : 2*q.c₁ ≤ q.C₁)
    (hStart : 0 ≤ start) (hStop : stop ∈ Icc (2*(q.C₁*ρ)) q.upper)
    (hTip : A.im = b ∨ A.im = -b)
    (hBand : Icc l u ⊆ Icc (-b+δ) (b-δ)) (hClear : q.V*(2*(q.C₁*ρ)) < δ)
    {G Gopp : ℝ → ℝ}
    (hY : ∀ y ∈ Icc l u, (-sideSign tip)*y₀ ≤ (-sideSign tip)*y)
    (hBank : G y₀ ≠ Gopp y₀)
    (hSeam : Z (lensHorizontal (q.c₁*ρ) (endpointLensUpper tip right) stop) = graphPoint G y₀) :
    Disjoint (Z '' modelSupport ρ q.c₁ q.C₁ start stop (endpointLensUpper tip right))
      (graphPoint Gopp '' Icc l u) := by
  let j := endpointLensUpper tip right
  let d := q.C₁*ρ
  have hQ : q.upper < q.S := by unfold Scales.upper; linarith only [q.t₁_lt_S]
  have hCut : 2*d ≤ q.S := hStop.1.trans (hStop.2.trans hQ.le)
  have hEarly := d8ActualEarlyEndpoint_middle_disjoint D j Gopp hρ.1 hStart hCut hTip hBand hClear
  have hParallel := d8ActualParallel_clipped_disjoint_oppositeMiddle D hρ hSmall right hStop
    hY hBank hSeam
  apply Set.disjoint_left.mpr
  rintro z ⟨w,hw,hwz⟩ hz
  rcases hw with (hF|hT)|⟨t,ht,htw⟩
  · exact Set.disjoint_left.mp hEarly (Or.inl ⟨w,hF,hwz⟩) hz
  · exact Set.disjoint_left.mp hEarly (Or.inr ⟨w,hT,hwz⟩) hz
  · exact Set.disjoint_left.mp hParallel ⟨t,ht,(congrArg Z htw).trans hwz⟩ hz

/-- The two full model/height lips, clipped on the same lower and
upper physical charts. Finite-radius hypotheses are the actual
fixed height band, first-exit-to-stop guards and a strict same-height
bank inequality on that span. No off-diagonal separation is assumed. -/
theorem d8ActualStoppedLips_opposite_disjoint
    {q : Scales} {A B : ℂ} {FU FU₁ FU₂ Z Z₁ FL FL₁ FL₂ W W₁ : ℂ → ℂ}
    {b ρ δ l u : ℝ}
    (DU : Chart q A FU FU₁ FU₂ Z Z₁ 1) (DL : Chart q B FL FL₁ FL₂ W W₁ (-1))
    (hA : A.im = b) (hB : B.im = -b) (hDepth : q.V*q.S ≤ b)
    (hρ : ρ ∈ Ioc 0 q.ρmax) (hSmall : 2*q.c₁ ≤ q.C₁)
    (hBand : Icc l u ⊆ Icc (-b+δ) (b-δ)) (hClear : q.V*(2*(q.C₁*ρ)) < δ)
    (hSpan : l ≤ u) (G : Bool → ℝ → ℝ) (rL rU stopL stopU : Bool → ℝ)
    (hStartL : ∀ right, rL right ∈ Ioc 0 (q.C₁*ρ))
    (hStartU : ∀ right, rU right ∈ Ioc 0 (q.C₁*ρ))
    (hStopL : ∀ right, stopL right ∈ Icc (2*(q.C₁*ρ)) q.upper)
    (hStopU : ∀ right, stopU right ∈ Icc (2*(q.C₁*ρ)) q.upper)
    (hSeamL : ∀ right, W (lensHorizontal (q.c₁*ρ) (endpointLensUpper false right) (stopL right)) =
      graphPoint (G right) l)
    (hSeamU : ∀ right, Z (lensHorizontal (q.c₁*ρ) (endpointLensUpper true right) (stopU right)) =
      graphPoint (G right) u)
    (hBank : ∀ y ∈ Icc l u, G true y ≠ G false y) :
    let left := fun right => W '' modelSupport ρ q.c₁ q.C₁ (rL right) (stopL right)
      (endpointLensUpper false right)
    let up := fun right => Z '' modelSupport ρ q.c₁ q.C₁ (rU right) (stopU right)
      (endpointLensUpper true right)
    let mid := fun right => graphPoint (G right) '' Icc l u
    Disjoint ((left true ∪ up true) ∪ mid true) ((left false ∪ up false) ∪ mid false) := by
  intro left up mid
  have hC : 0 < q.C₁ := by linarith only [q.c₁_pos,hSmall]
  have hS : q.upper < q.S := by unfold Scales.upper; linarith only [q.t₁_lt_S]
  have hLL : Disjoint (left true) (left false) := by
    have D := d8ActualSameTip_oppositeStoppedModel_disjoint DL hρ.1 hC hSmall
      (hStartL true).1 (hStartL false).1 (hStartL true).2 (hStartL false).2
      (hStopL true).1 (hStopL false).1 ((hStopL true).2.trans hS.le)
      ((hStopL false).2.trans hS.le)
    exact D
  have hUU : Disjoint (up true) (up false) := by
    have D := d8ActualSameTip_oppositeStoppedModel_disjoint DU hρ.1 hC hSmall
      (hStartU false).1 (hStartU true).1 (hStartU false).2 (hStartU true).2
      (hStopU false).1 (hStopU true).1 ((hStopU false).2.trans hS.le)
      ((hStopU true).2.trans hS.le)
    exact D.symm
  have hTips : 2*b ≤ ‖A-B‖ := by
    have H := Complex.im_le_norm (A-B)
    rw [Complex.sub_im,hA,hB] at H
    linarith only [H]
  have hUL (p s : Bool) : Disjoint (up p) (left s) := by
    have J := d8ActualOppositeTips_stoppedModel_gap DU DL
      (endpointLensUpper true p) (endpointLensUpper false s) hTips hDepth hρ.1 hC hSmall
      (hStartU p).1 (hStartL s).1 (hStartU p).2 (hStartL s).2
      (hStopU p).1 (hStopL s).1 (hStopU p).2 (hStopL s).2
    apply Set.disjoint_left.mpr
    intro z hz hw
    have H := J.2 z hz z hw
    rw [sub_self,norm_zero] at H
    exact (not_le_of_gt J.1) H
  have hYl : ∀ y ∈ Icc l u, (-sideSign false)*l ≤ (-sideSign false)*y := by
    intro y hy
    change -(-1:ℝ)*l ≤ -(-1:ℝ)*y
    linarith only [hy.1]
  have hYu : ∀ y ∈ Icc l u, (-sideSign true)*u ≤ (-sideSign true)*y := by
    intro y hy
    change -(1:ℝ)*u ≤ -(1:ℝ)*y
    linarith only [hy.2]
  have hBl := hBank l ⟨le_rfl,hSpan⟩
  have hBu := hBank u ⟨hSpan,le_rfl⟩
  have hL₁ : Disjoint (left true) (mid false) :=
    d8ActualStoppedModel_disjoint_oppositeMiddle (tip := false) DL true hρ hSmall
      (hStartL true).1.le (hStopL true) (Or.inr hB) hBand hClear hYl hBl (hSeamL true)
  have hL₂ : Disjoint (left false) (mid true) :=
    d8ActualStoppedModel_disjoint_oppositeMiddle (tip := false) DL false hρ hSmall
      (hStartL false).1.le (hStopL false) (Or.inr hB) hBand hClear hYl (Ne.symm hBl) (hSeamL false)
  have hU₁ : Disjoint (up true) (mid false) :=
    d8ActualStoppedModel_disjoint_oppositeMiddle (tip := true) DU true hρ hSmall
      (hStartU true).1.le (hStopU true) (Or.inl hA) hBand hClear hYu hBu (hSeamU true)
  have hU₂ : Disjoint (up false) (mid true) :=
    d8ActualStoppedModel_disjoint_oppositeMiddle (tip := true) DU false hρ hSmall
      (hStartU false).1.le (hStopU false) (Or.inl hA) hBand hClear hYu (Ne.symm hBu) (hSeamU false)
  have hM : Disjoint (mid true) (mid false) := by
    apply Set.disjoint_left.mpr
    rintro z ⟨y,hy,hyz⟩ ⟨t,ht,htz⟩
    have he := hyz.trans htz.symm
    have hyt : y = t := by simpa [graphPoint,Complex.mul_im] using congrArg Complex.im he
    subst t
    exact hBank y hy (by simpa [graphPoint,Complex.mul_re] using congrArg Complex.re he)
  apply Set.disjoint_left.mpr
  rintro z ((hZ|hZ)|hZ) ((hW|hW)|hW)
  · exact Set.disjoint_left.mp hLL hZ hW
  · exact Set.disjoint_left.mp (hUL false true) hW hZ
  · exact Set.disjoint_left.mp hL₁ hZ hW
  · exact Set.disjoint_left.mp (hUL true false) hZ hW
  · exact Set.disjoint_left.mp hUU hZ hW
  · exact Set.disjoint_left.mp hU₁ hZ hW
  · exact Set.disjoint_left.mp hL₂ hW hZ
  · exact Set.disjoint_left.mp hU₂ hW hZ
  · exact Set.disjoint_left.mp hM hZ hW

end Nuttall.DeficitI
