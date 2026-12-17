import Nuttall.DeficitIIFirstModeMiddleRawBankArclengthL2
import Nuttall.DeficitIIFirstModeMiddleHeightInverseTrim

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

set_option maxHeartbeats 4800000 in
/-- Both actual middle banks, their signed jump and sided traces on
the same compact arclength trim. The height inverse is used only
through the true oriented native cell, not a change of measure. -/
theorem firstMode_native_middle_trim_L2_and_signed_traces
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
    (circle : Bool → ℝ) (inv X₁ : ℝ → ℝ)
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
    {lo hi α β : ℝ}
    (hα : lo<α) (hαβ : α≤β) (hβ : β<hi)
    (hRow : ∀ y∈Ioo lo hi,
      cartPoint (X i.castSucc.succ y) y∈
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

    Icc l r ⊆ A.support →

    (∀ y∈Icc α β, inv y ∈ Ioo l r ∧
      A.point (inv y) = cartPoint (X mid y) y ∧
      HasDerivAt A.point (A.tangent (inv y)) (inv y) ∧
      (A.tangent (inv y)).im ≠ 0 ∧
      (A.tangent (inv y)).re = X₁ y * (A.tangent (inv y)).im ∧
      HasDerivAt (X mid) (X₁ y) y) →

    let T := Icc (inv α) (inv β)
    (inv α ≤ inv β) ∧
    MemLp (fun s => Raw tagW (A.point s)) 2 (volume.restrict T) ∧
    MemLp (fun s => Raw tagE (A.point s)) 2 (volume.restrict T) ∧
    ∀ s∈T,
      let w := A.point s
      let Δ := firstModeLensDelta (q:ℝ) a b d χ w
        (phaseWithRoot a u h R lam ε w (curvedRoot a b χ w))
      Raw tagW w = d8RowMul (Raw tagE w) (1+Δ) ∧
      ∀ k : Fin 2,
        Tendsto (fun v => (H (openedLipPhysicalNormal w (A.tangent s)
          orient v)).ofLp k) (𝓝[>] (0:ℝ)) (𝓝 ((Raw tagW w).ofLp k)) ∧
        Tendsto (fun v => (H (openedLipPhysicalNormal w (A.tangent s)
          (-orient) v)).ofLp k) (𝓝[>] (0:ℝ)) (𝓝 ((Raw tagE w).ofLp k)) := by
  intro src A orient ell H Raw rail mid tagW tagE
    hRegular hRails hDisk hTube hSupport hInv T
  have hInvY (y : ℝ) (hy : y∈Icc α β) : inv y∈Ioo l r ∧ (A.point (inv y)).im=y := by
    obtain ⟨hs,hPt,_,_,_,_⟩ := hInv y hy
    exact ⟨hs,by rw [hPt,cartPoint_im]⟩
  obtain ⟨hOrd,hBack⟩ := firstMode_native_middle_height_inverse_on_trim G right splice child
    hBudget inv hαβ (fun _ hs => hSupport ⟨hs.1.le,hs.2.le⟩) hInvY
  have hNative (y : ℝ) (hy : y∈Ioo lo hi) : cartPoint (X mid y) y∈A.closedSource := by
    have hh := hRow y hy
    rw [hLabel] at hh
    exact hh
  have hCoord := actual_stopped_atlas_native_middle_row_coordinate
    G.E G.Q G.N G.R src right splice rfl N MD hGraph (X mid) hNative
  have hRail (y : ℝ) (hy : y∈Icc α β) : χ y≠X mid y := by
    have he : X mid y=rail right y := (hCoord y ⟨hα.trans_le hy.1,hy.2.trans_lt hβ⟩).2
    rw [he]
    obtain ⟨_,_,hl,hr⟩ := hRails y hy
    cases right
    · exact hl.ne.symm
    · exact hr.ne
  have hXC : ContinuousOn (X mid) (Icc α β) :=
    fun y hy => (hInv y hy).2.2.2.2.2.continuousAt.continuousWithinAt
  have hJet (s : ℝ) (hs : s∈T) : HasDerivAt A.point (A.tangent s) s := by
    obtain ⟨_,hy,he⟩ := hBack s hs
    have hj := (hInv (A.point s).im hy).2.2.1
    rwa [he] at hj
  have hGraph' (s : ℝ) (hs : s∈T) :
      (A.point s).im∈Icc α β ∧ A.point s=cartPoint (X mid (A.point s).im) (A.point s).im := by
    obtain ⟨_,hy,he⟩ := hBack s hs
    have hp := (hInv (A.point s).im hy).2.1
    rw [he] at hp
    exact ⟨hy,hp⟩
  have hLp := firstMode_native_middle_raw_bank_memLp_on_arclength_trim
    (q:=q) (h:=h) (R:=R) (lam:=lam) (ε:=ε) G HS hd hu c hI right splice child
    hXC (fun y hy => ⟨(hRegular y hy).1,(hRegular y hy).2.1⟩)
    hRail hTube hJet hGraph'
  have hTrace := firstMode_native_middle_band_normal_probes (h:=h) (R:=R) (lam:=lam)
    G D c HS hd hu hI right splice child hBudget circle inv X₁ hLR N MD hGraph
    X label i hLabel hα hβ hRow hRegular hRails hDisk hTube hSupport hInv
  refine ⟨hOrd,(hLp tagW).2,(hLp tagE).2,?_⟩
  intro s hs
  obtain ⟨_,hy,he⟩ := hBack s hs
  have hh := hTrace (A.point s).im hy
  dsimp only at hh
  change inv (A.point s).im = s at he
  rw [he] at hh
  exact hh

end
end Nuttall.DeficitII
