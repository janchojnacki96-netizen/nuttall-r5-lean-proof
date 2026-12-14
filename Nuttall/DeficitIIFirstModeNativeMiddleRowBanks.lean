import Nuttall.DeficitIIFirstModeNativeMiddleBand

namespace Nuttall.DeficitII

open Complex Set Filter MeasureTheory
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.LowerEndpointGraph
open Nuttall.DeficitI.LensCommonCollar
open Nuttall.DeficitI.LensHorizontalOverlap
open Nuttall.DeficitI.LensPhysicalOrientation
open Nuttall.DeficitI.SzegoLocalTubeBound

open scoped Topology Matrix Interval

noncomputable section

set_option autoImplicit false

/-- Couple both components of the actual middle/splice traces using the exact same raw rows. -/
theorem firstMode_native_middle_band_row_banks
    (G : D10ActualStoppedContour)
    {q p : ℕ}
    {a b u h R lam d ε Xr L η B K : ℝ}
    {χ : ℝ → ℝ}
    {U W : Set ℂ}
    {Lc : Bool → ℂ → ℂ}
    {dlo dhi : Bool → ℝ}
    (D : ∀ tip,
      PhysicalEndpointInverseCertificate
        (G.E tip).chart.tip (Lc tip)
        G.Q.R G.Q.S
        (dlo tip) (dhi tip) G.Q.K)
    (c : Fin p → ℂ)
    (HS : SzegoLocalTubeData
      a b Xr L η B K χ (deriv χ)
      (firstModeLog d) U
      (firstModeLogDomain d) W)
    (hd : 0<d) (hu : 0<u)
    (hI : Integrable
      (firstModeSourceDensity q p a b d ε χ c))
    (src : D8StoppedArcIndex G.E G.N G.R)
    (right : Bool) (splice : Option Bool)
    (hParent :
      src.1=Sum.inr (right,Sum.inr splice))
    {stopL stopU : ℝ}
    {gL gc gU : ℝ → ℝ}
    {lL rL u₀ u₁ : ℝ}
    (N : D8StoppedLipLabelCarriers
      (G.N right)
      (G.E false).chart.Z
      (G.E true).chart.Z
      (ε^8) G.Q.c₁ G.Q.C₁
      stopL stopU
      (endpointLensUpper false right)
      (endpointLensUpper true right)
      gL gc gU lL rL u₀ u₁)
    (MD : D8LipMiddleData gL gc gU lL rL u₀ u₁)
    (hGraph :
      d8LipMiddleAbscissa rL u₀ gL gc gU =
        d8ActualStoppedLensMiddleAbscissa
          G.E G.Q (ε^8) χ right)
    {n : ℕ}
    (X : Fin (n+2) → ℝ → ℝ)
    (label : Fin n →
      D8AugmentedHeightParent G.E G.N G.R)
    (i : Fin n)
    (hLabel : label i=Sum.inl src)
    {lo hi α β : ℝ}
    (hα : lo<α) (hβ : β<hi)
    (hRow : ∀ y∈Ioo lo hi,
      cartPoint (X i.castSucc.succ y) y∈
        d8AugmentedHeightParentCarrier
          G.E G.N G.R D G.Q.C₁ b χ (label i)) :

    let ell :=
      upperVerticalGConstant a u h R lam ε

    let H := firstModeStoppedH G q p a b u h R lam d ε (ε^8) χ c ell

    let Raw :=
      firstModeLipRawRow
        q p a b u h R lam d ε χ c ell

    let rail :=
      d8ActualStoppedLensMiddleAbscissa
        G.E G.Q (ε^8) χ

    let mid := i.castSucc.succ

    let tagW := if right then some false else none
    let tagE := if right then none else some true

    (∀ y∈Icc α β,
      y∈Ioo (-b) b ∧ y≠0 ∧
      y∈Ioo
        (d8ActualStoppedLensSeam G.E G.Q false)
        (d8ActualStoppedLensSeam G.E G.Q true)) →

    (∀ y∈Icc α β,
      ContinuousAt (rail false) y ∧
      ContinuousAt (rail true) y ∧
      rail false y<χ y ∧ χ y<rail true y) →

    (∀ y∈Icc α β, ∀ tip,
      (G.E tip).ρ<
        ‖cartPoint (X mid y) y-
          (G.E tip).chart.tip‖) →

    (∀ y∈Icc α β,
      cartPoint (X mid y) y∈U) →

    ∀ y∈Icc α β,

      let w := cartPoint (X mid y) y

      let Δ := firstModeLensDelta
        (q:ℝ) a b d χ w
        (phaseWithRoot a u h R lam ε w
          (curvedRoot a b χ w))

      Raw tagW w = d8RowMul (Raw tagE w) (1+Δ) ∧
      ∀ k : Fin 2,
        Tendsto (fun z => (H z).ofLp k)
          (𝓝[{z : ℂ | z.re<X mid z.im}] w) (𝓝 ((Raw tagW w).ofLp k)) ∧
        Tendsto (fun z => (H z).ofLp k)
          (𝓝[{z : ℂ | X mid z.im<z.re}] w) (𝓝 ((Raw tagE w).ofLp k)) := by
  intro ell H Raw rail mid tagW tagE hRegular hRails hDisk hTube y hy w Δ
  have hBank (k : Fin 2) :=
    firstMode_native_middle_band_banks (h := h) (R := R) (lam := lam) G D c k HS hd hu hI
      src right splice hParent N MD hGraph X label i hLabel hα hβ hRow
      hRegular hRails hDisk hTube y hy
  exact ⟨(hBank 0).2.2, fun k => ⟨(hBank k).1,(hBank k).2.1⟩⟩

end
end Nuttall.DeficitII
