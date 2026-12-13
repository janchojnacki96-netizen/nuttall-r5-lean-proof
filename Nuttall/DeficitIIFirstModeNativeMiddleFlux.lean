import Nuttall.DeficitIIFirstModeNativeMiddleBand
import Nuttall.DeficitIActualNativeSortedFragmentTrimmedFaceFlux
import Nuttall.DeficitICauchyPhysicalArclengthHeightReceipts

namespace Nuttall.DeficitII

open Complex Set Filter MeasureTheory
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.LowerEndpointGraph
open Nuttall.DeficitI.LensCommonCollar
open Nuttall.DeficitI.LensHorizontalOverlap
open Nuttall.DeficitI.SzegoLocalTubeBound

open scoped Topology Matrix Interval

noncomputable section

set_option autoImplicit false

/-- The actual native child inherits increasing
    physical height from its literal parent.

    Closed-image equality alone is not used
    to infer an orientation. -/
theorem native_height_child_strictMono
    {A : CauchyAnalyticSource}
    {P V : ℝ → ℂ}
    {g : ℝ → ℝ}
    {len a b speed offset κ length : ℝ}
    (B : CauchyPhysicalGraphHeightBudget
      P g len a b speed)
    (C : CauchyNativeParentArcCell
      A P V len offset κ length) :
    StrictMonoOn
      (fun s => (A.point s).im) A.support := by

  intro s hs t ht hst

  have he :=
    B.between
      (offset+s) (C.parentParameter_mem s hs)
      (offset+t) (C.parentParameter_mem t ht)
      (by linarith only [hst])

  have hPs : A.point s=P (offset+s) :=
    C.point hs

  have hPt : A.point t=P (offset+t) :=
    C.point ht

  rw [←hPs,←hPt] at he

  by_contra! hn

  have hnon :=
    mul_nonpos_of_nonneg_of_nonpos
      B.speed_pos.le (sub_nonpos.mpr hn)

  linarith only [he,hnon,hst]

set_option maxHeartbeats 3200000 in
set_option backward.isDefEq.respectTransparency false in
/-- Literal signed native flux of one actual
    middle/splice row.

    B55 supplies the two ordinary banks.
    B15 supplies the existing lens jump.
    B34 identifies the extendFrom values.
    Part I supplies native height substitution.

    No native jump is cancelled, and neither
    completed-face continuity nor hRep is assumed. -/
theorem firstMode_native_middle_band_flux
    (G : D10ActualStoppedContour)
    {q p : ℕ}
    {a b u h R lam d ε Xr L η B K : ℝ}
    {χ : ℝ → ℝ} {U W : Set ℂ}
    (c : Fin p → ℂ) (k : Fin 2)
    (HS : SzegoLocalTubeData
      a b Xr L η B K χ (deriv χ)
      (firstModeLog d) U
      (firstModeLogDomain d) W)
    (hd : 0<d) (hu : 0<u)
    (hI : Integrable
      (firstModeSourceDensity q p a b d ε χ c))
    (right : Bool) (splice : Option Bool)
    (child : Fin
      (G.R right (Sum.inr splice)).cells.count)
    {g : ℝ → ℝ}
    {gLo gHi speed : ℝ}
    (hBudget : CauchyPhysicalGraphHeightBudget
      (G.R right (Sum.inr splice)).parentPoint
      g
      (G.R right (Sum.inr splice)).parentLength
      gLo gHi speed)
    (circle : Bool → ℝ)
    (hCircle : ∀ tip,
      circle tip=1 ∨ circle tip= -1)
    {n : ℕ}
    (X X₁ : Fin (n+2) → ℝ → ℝ)
    (label : Fin n →
      D8AugmentedHeightParent G.E G.N G.R)
    (i : Fin n)
    (inv : ℝ → ℝ)
    {lo hi l r α β : ℝ}
    (hα : lo<α) (hαβ : α<β) (hβ : β<hi)
    (hLR : l<r)
    (hXC : ∀ e, ContinuousOn (X e) (Icc α β))
    (hOrd : ∀ y∈Icc α β,
      StrictMono (fun e => X e y))
    (pole : ℂ) :

    let src : D8StoppedArcIndex G.E G.N G.R :=
      ⟨Sum.inr (right,Sum.inr splice),child⟩

    let A :=
      CauchyPhysicalNativeCells.physicalSource
        (d8StoppedArcParents G.E G.N G.R) src

    let orient :=
      d8StoppedContourOrientation circle
        (fun _ => d8StoppedLipParent_direction)
        src.1

    let mid := i.castSucc.succ
    let P := fun y => cartPoint (X mid y) y
    let s₀ := min (inv α) (inv β)
    let s₁ := max (inv α) (inv β)

    let ell :=
      upperVerticalGConstant a u h R lam ε

    let H := fun z => (firstModeStoppedH
      G q p a b u h R lam d ε (ε^8)
      χ c ell z).ofLp k

    let F := fun j : Fin (n+1) =>
      extendFrom
        (physicalHorizontalStripFace X α β j) H

    let Raw :=
      firstModeLipRawRow
        q p a b u h R lam d ε χ c ell

    let tagW := if right then some false else none
    let tagE := if right then none else some true

    let Hminus := fun s => Raw tagE (A.point s)

    let Δ := fun s =>
      firstModeLensDelta (q:ℝ) a b d χ
        (A.point s)
        (phaseWithRoot a u h R lam ε
          (A.point s) (curvedRoot a b χ (A.point s)))

    label i=Sum.inl src →

    Ioo l r⊆A.support →

    (∀ s∈Ioo l r,
      HasDerivAt A.point (A.tangent s) s) →

    ContinuousOn
      (fun s => (A.tangent s).im) (Ioo l r) →

    (∀ y∈Ioo lo hi,
      inv y∈Ioo l r ∧
      (A.point (inv y)).im=y ∧
      A.point (inv y)=P y ∧
      X₁ mid y=
        (A.tangent (inv y)).re/
          (A.tangent (inv y)).im ∧
      (A.tangent (inv y)).im≠0) →

    ContinuousOn (X₁ mid) (Icc α β) →

    (∀ y∈Icc α β, P y≠pole) →

    (∀ y∈Icc α β,
      P y∉range (physicalMomentPoint a b χ) ∧
      (P y).im≠0 ∧
      P y∈firstModeLogDomain d) →

    (∀ y∈Icc α β,
      Tendsto H
        (𝓝[{z : ℂ | z.re<X mid z.im}] (P y))
        (𝓝 ((Raw tagW (P y)).ofLp k)) ∧
      Tendsto H
        (𝓝[{z : ℂ | X mid z.im<z.re}] (P y))
        (𝓝 ((Raw tagE (P y)).ofLp k))) →

    cauchyArcCauchyScale 1 *

      (graphUpward
        (fun z => F i.castSucc z/(z-pole))
        α β (X mid) (X₁ mid) -

       graphUpward
        (fun z => F i.succ z/(z-pole))
        α β (X i.succ.castSucc)
          (X₁ i.succ.castSucc)) =

    ∫ s in s₀..s₁,
      cauchyArcCauchyScale (orient:ℂ) *
        (A.tangent s/(A.point s-pole)) *
        (d8RowMul (Hminus s) (Δ s)).ofLp k := by

  classical
  intro src A orient mid P s₀ s₁ ell H F Raw
    tagW tagE Hminus Δ
    hLabel hSupport hJet hVC hInv
    hX₁ hMiss hLocal hBanks

  let Rm := G.R right (Sum.inr splice)

  let Hplus := fun s => Raw tagW (A.point s)

  let FW := fun z => (Raw tagW z).ofLp k/(z-pole)
  let FE := fun z => (Raw tagE z).ofLp k/(z-pole)

  -- The selected native label is a height
  -- continuation, hence orientation +1.

  have hOrient : orient=1 := by
    rfl

  have hCell : CauchyNativeParentArcCell
      A Rm.parentPoint Rm.parentTangent
      Rm.parentLength (Rm.start child)
      Rm.curvature Rm.length :=
    Rm.chart child

  have hClosed : IsClosed A.support := by
    rw [hCell.support]
    exact isClosed_Icc

  have hSupportC : Icc l r⊆A.support := by
    rw [←closure_Ioo hLR.ne]
    exact closure_minimal hSupport hClosed

  have hMono :
      StrictMonoOn
        (fun s => (A.point s).im) (Icc l r) :=
    (native_height_child_strictMono
      hBudget hCell).mono hSupportC

  -- B18 yields continuity of both fixed raw
  -- branches on the compact regular trim.

  have hPC : ContinuousOn P (Icc α β) := by
    unfold P cartPoint
    exact
      (Complex.continuous_ofReal.comp_continuousOn
        (hXC mid)).add
        (continuousOn_const.mul
          Complex.continuous_ofReal.continuousOn)

  have hPCart (y : ℝ) :
      P y=(X mid y:ℂ)+(y:ℂ)*I := by
    unfold P cartPoint
    ring

  have hFC (tag : Option Bool) :
      ContinuousOn
        (fun y => (Raw tag (P y)).ofLp k/
          (P y-pole)) (Icc α β) := by

    apply ContinuousOn.div _
      (hPC.sub continuousOn_const)
      (fun y hy => sub_ne_zero.mpr (hMiss y hy))

    intro y hy

    obtain ⟨hOff,hIm,hDom⟩ := hLocal y hy

    have hA :=
      firstModeLipRawRow_analyticAt_signed
        (q:=q) (h:=h) (R:=R) (lam:=lam)
        (ε:=ε) (V:=firstModeLogDomain d)
        HS hd hu c ell tag hI
        hOff hIm (Or.inr hDom) k

    exact hA.continuousAt.comp_continuousWithinAt
      (hPC y hy)

  have hVel :
      ContinuousOn
        (fun y : ℝ => (X₁ mid y:ℂ)+I)
        (Icc α β) :=
    (Complex.continuous_ofReal.comp_continuousOn
      hX₁).add continuousOn_const

  have hC :
      ContinuousOn
        (fun y : ℝ => ((X₁ mid y:ℂ)+I)*
          (FW ((X mid y:ℂ)+(y:ℂ)*I)-
           FE ((X mid y:ℂ)+(y:ℂ)*I)))
        (Icc α β) := by

    have hh := hVel.mul ((hFC tagW).sub (hFC tagE))
    change ContinuousOn
      (fun y : ℝ => ((X₁ mid y:ℂ)+I)*
        ((Raw tagW (P y)).ofLp k / (P y-pole) -
         (Raw tagE (P y)).ofLp k / (P y-pole))) (Icc α β) at hh
    simpa only [hPCart, FW, FE] using hh

  have hIW :
      IntervalIntegrable
        (fun y : ℝ => ((X₁ mid y:ℂ)+I)*
          FW ((X mid y:ℂ)+(y:ℂ)*I))
        volume α β := by

    have hh := hVel.mul (hFC tagW)
    change ContinuousOn
      (fun y : ℝ => ((X₁ mid y:ℂ)+I)*
        ((Raw tagW (P y)).ofLp k / (P y-pole))) (Icc α β) at hh
    simpa only [hPCart,FW] using hh.intervalIntegrable_of_Icc hαβ.le

  have hIE :
      IntervalIntegrable
        (fun y : ℝ => ((X₁ mid y:ℂ)+I)*
          FE ((X mid y:ℂ)+(y:ℂ)*I))
        volume α β := by

    have hh := hVel.mul (hFC tagE)
    change ContinuousOn
      (fun y : ℝ => ((X₁ mid y:ℂ)+I)*
        ((Raw tagE (P y)).ofLp k / (P y-pole))) (Icc α β) at hh
    simpa only [hPCart,FE] using hh.intervalIntegrable_of_Icc hαβ.le

  -- B15: the literal nonzero native jump.
  -- No new matrix is chosen from the limits.

  have hJump (s : ℝ) (_ : s∈uIcc s₀ s₁) :
      Hplus s=d8RowMul (Hminus s) (1+Δ s) := by

    have hj :=
      firstMode_lipRawRow_jump
        q p a b u h R lam d ε χ c ell
        (A.point s)

    cases right
    · exact hj.1
    · exact hj.2

  -- Part I: the exact native interval and
  -- signed height substitution.

  obtain ⟨τ,hτ,hSign,hFlux⟩ :=
    actual_native_sorted_fragment_trimmed_face_flux
      G.E G.N G.R
      circle (fun _ => d8StoppedLipParent_direction)
      hCircle src Hminus Hplus Δ
      (Raw tagW) (Raw tagE) pole k
      hα hαβ hβ
      (X mid) (X₁ mid) inv
      (Or.inl hMono)
      hJet hVC hInv hC hJump hIW hIE

  -- Identify the sign returned by the generic
  -- change-of-variable theorem.

  have hAtα := hInv α ⟨hα,hαβ.trans hβ⟩

  have hs : inv α∈uIcc s₀ s₁ := by
    change inv α∈uIcc
      (min (inv α) (inv β))
      (max (inv α) (inv β))
    rw [uIcc_of_le
      ((min_le_left _ _).trans (le_max_left _ _))]
    exact ⟨min_le_left _ _,le_max_left _ _⟩

  have hDY :
      HasDerivAt
        (fun s => (A.point s).im)
        (A.tangent (inv α)).im (inv α) := by

    simpa only [Function.comp_def,
      Complex.imCLM_apply] using
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt
        (inv α) (hJet (inv α) hAtα.1)

  have hNonneg :
      0≤derivWithin
        (fun s => (A.point s).im)
        (Icc l r) (inv α) :=
    hMono.monotoneOn.derivWithin_nonneg

  rw [hDY.hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc hLR _
      (Ioo_subset_Icc_self hAtα.1))] at hNonneg

  have hτOne : τ=1 := by

    rcases hτ with ht | ht

    · exact ht

    · have he := hSign (inv α) hs
      rw [ht,neg_one_mul] at he
      linarith only [he,hNonneg]

  have hNativeFlux := hFlux (by

    intro s hs

    have ho : d8StoppedContourOrientation circle
        (fun x => d8StoppedLipParent_direction) src.fst = 1 := hOrient
    simp only [ho,hτOne,one_mul,
      zero_lt_one,ite_true,Hplus,Hminus,A,true_and])

  -- B55 -> B34:
  -- identify the ACTUAL neighboring extendFrom
  -- values with the two different raw traces.

  have hValues (y : ℝ) (hy : y∈Icc α β) :
      F i.castSucc (P y)=(Raw tagW (P y)).ofLp k ∧
      F i.succ (P y)=(Raw tagE (P y)).ofLp k := by

    obtain ⟨hW,hE⟩ := hBanks y hy

    exact native_row_sorted_edge_values
      H X i hαβ hXC hOrd hy
      ((Raw tagW (P y)).ofLp k)
      ((Raw tagE (P y)).ofLp k)
      hW hE

  have hGraphW :
      graphUpward
        (fun z => F i.castSucc z/(z-pole))
        α β (X mid) (X₁ mid) =
      graphUpward FW α β (X mid) (X₁ mid) := by

    unfold graphUpward
    apply intervalIntegral.integral_congr

    intro y hy

    have hy' : y∈Icc α β := by
      simpa only [uIcc_of_le hαβ.le] using hy

    have he := (hValues y hy').1
    rw [hPCart y] at he

    simp only [he,FW]

  have hGraphE :
      graphUpward
        (fun z => F i.succ z/(z-pole))
        α β (X mid) (X₁ mid) =
      graphUpward FE α β (X mid) (X₁ mid) := by

    unfold graphUpward
    apply intervalIntegral.integral_congr

    intro y hy

    have hy' : y∈Icc α β := by
      simpa only [uIcc_of_le hαβ.le] using hy

    have he := (hValues y hy').2
    rw [hPCart y] at he

    simp only [he,FE]

  have hIndex : i.succ.castSucc=mid :=
    Fin.ext rfl

  rw [hIndex,hGraphW,hGraphE]

  exact hNativeFlux.symm

end
end Nuttall.DeficitII
