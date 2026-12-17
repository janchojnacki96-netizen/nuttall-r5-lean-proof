import Nuttall.DeficitIIFirstModeNativeMiddleNormalProbes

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

/-- The two normal limits and signed jump at a single point of the
actual middle/splice child, without an inverse for an entire
height interval. Only regular point data and its chart are used. -/
theorem firstMode_native_middle_normal_probes_at_point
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
    (right : Bool) (splice : Option Bool)
    (child : Fin (G.R right (Sum.inr splice)).cells.count)
    {g : ℝ → ℝ} {gLo gHi speed : ℝ}
    (hBudget : CauchyPhysicalGraphHeightBudget
      (G.R right (Sum.inr splice)).parentPoint g
      (G.R right (Sum.inr splice)).parentLength gLo gHi speed)
    (circle : Bool → ℝ) (X₁ : ℝ → ℝ)
    {l r : ℝ} (hLR : l < r)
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
    (hLabel : label i=Sum.inl (⟨Sum.inr (right,Sum.inr splice),child⟩ :
      D8StoppedArcIndex G.E G.N G.R))
    {lo hi y s : ℝ}
    (hyL : lo<y) (hyR : y<hi)
    (hRow : ∀ t∈Ioo lo hi,
      cartPoint (X i.castSucc.succ t) t∈
        d8AugmentedHeightParentCarrier
          G.E G.N G.R D G.Q.C₁ b χ (label i)) :

    let src : D8StoppedArcIndex G.E G.N G.R :=
      ⟨Sum.inr (right,Sum.inr splice),child⟩

    let A := CauchyPhysicalNativeCells.physicalSource
      (d8StoppedArcParents G.E G.N G.R) src

    let orient := d8StoppedContourOrientation circle
      (fun _ => d8StoppedLipParent_direction) src.1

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

    (y∈Ioo (-b) b ∧ y≠0 ∧
      y∈Ioo
        (d8ActualStoppedLensSeam G.E G.Q false)
        (d8ActualStoppedLensSeam G.E G.Q true)) →

    (ContinuousAt (rail false) y ∧
      ContinuousAt (rail true) y ∧
      rail false y<χ y ∧ χ y<rail true y) →

    (∀ tip,
      (G.E tip).ρ<
        ‖cartPoint (X mid y) y-
          (G.E tip).chart.tip‖) →

    (cartPoint (X mid y) y∈U) →

    Icc l r ⊆ A.support →

    (s ∈ Ioo l r ∧
      A.point s = cartPoint (X mid y) y ∧
      HasDerivAt A.point (A.tangent s) s ∧
      (A.tangent s).im ≠ 0 ∧
      (A.tangent s).re = X₁ y * (A.tangent s).im ∧
      HasDerivAt (X mid) (X₁ y) y) →

      let w := A.point s

      let Δ := firstModeLensDelta
        (q:ℝ) a b d χ w
        (phaseWithRoot a u h R lam ε w
          (curvedRoot a b χ w))

      Raw tagW w = d8RowMul (Raw tagE w) (1+Δ) ∧
      ∀ k : Fin 2,
        Tendsto (fun v => (H (openedLipPhysicalNormal w (A.tangent s)
          orient v)).ofLp k) (𝓝[>] (0:ℝ)) (𝓝 ((Raw tagW w).ofLp k)) ∧
        Tendsto (fun v => (H (openedLipPhysicalNormal w (A.tangent s)
          (-orient) v)).ofLp k) (𝓝[>] (0:ℝ)) (𝓝 ((Raw tagE w).ofLp k)) := by
  intro src A orient ell H Raw rail mid tagW tagE
    hRegular hRails hDisk hTube hSupport hData w Δ
  have he (t : ℝ) (ht : t∈Icc y y) : t=y := le_antisymm ht.2 ht.1
  have hTrace := firstMode_native_middle_band_normal_probes (h:=h) (R:=R) (lam:=lam)
    G D c HS hd hu hI right splice child hBudget circle (fun _ => s) X₁ hLR
    N MD hGraph X label i hLabel hyL hyR hRow
    (fun t ht => by rw [he t ht]; exact hRegular)
    (fun t ht => by rw [he t ht]; exact hRails)
    (fun t ht => by rw [he t ht]; exact hDisk)
    (fun t ht => by rw [he t ht]; exact hTube)
    hSupport (fun t ht => by rw [he t ht]; exact hData)
    y ⟨le_rfl,le_rfl⟩
  exact hTrace

end
end Nuttall.DeficitII
