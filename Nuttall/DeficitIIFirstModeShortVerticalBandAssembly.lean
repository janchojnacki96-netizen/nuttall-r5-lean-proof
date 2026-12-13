import Nuttall.DeficitIIFirstModeUpperShortVerticalCommonBanks
import Nuttall.DeficitIIFirstModeLowerShortVerticalCommonBanks
import Nuttall.DeficitIIGenericArtificialEdgeFlux

namespace Nuttall.DeficitII

open Complex Set Filter Metric MeasureTheory
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.CurvedQuarterRoot
open Nuttall.DeficitI.LowerEndpointGraph
open Nuttall.DeficitI.LensCommonCollar
open Nuttall.DeficitI.LensHorizontalOverlap
open Nuttall.DeficitI.SzegoLocalTubeBound
open Nuttall.DeficitI.PhysicalCutClearance
open Nuttall.DeficitI.JumpAlgebra
open Nuttall.DeficitI.Airy
open Nuttall.DeficitI.Airy.Saddle

open scoped Topology Matrix Interval ComplexConjugate

noncomputable section

set_option autoImplicit false

-- Preserve the exact inverse fields when
-- transporting the endpoint index.

private theorem b53_inverse_cast_fields
    {A B : ℂ} {Lc : ℂ → ℂ}
    {r S dlo dhi K : ℝ}
    (e : A=B)
    (D : PhysicalEndpointInverseCertificate
      A Lc r S dlo dhi K) :
    let DD : PhysicalEndpointInverseCertificate
      B Lc r S dlo dhi K := e ▸ D
    DD.Z=D.Z ∧ DD.Z₁=D.Z₁ := by
  cases e
  exact ⟨rfl,rfl⟩

set_option maxHeartbeats 3200000 in
set_option backward.isDefEq.respectTransparency false in
/-- Both literal short original verticals.

    B49 identifies the actual sorted anchor.
    B50 handles the upper physical banks.
    B52 supplies B51's upper matrix receipt.
    B51 handles the lower physical banks.
    B34 cancels the sorted artificial flux.

    Tip and circle attachment heights are
    removed by the same event calendar. -/
theorem firstMode_short_vertical_band_before_completion
    (G : D10ActualStoppedContour)
    {q p : ℕ}
    {a b u h R lam d ε Xr L η B K r μ : ℝ}
    {χ : ℝ → ℝ} {W : Set ℂ}
    {Lc F₁ F₂ : Bool → ℂ → ℂ}
    {dlo dhi : Bool → ℝ}
    (D : ∀ tip,
      PhysicalEndpointInverseCertificate
        (G.E tip).chart.tip (Lc tip)
        G.Q.R G.Q.S
        (dlo tip) (dhi tip) G.Q.K)
    (C : ∀ tip,
      Chart G.Q (G.E tip).chart.tip
        (G.F tip) (F₁ tip) (F₂ tip)
        (D tip).Z (D tip).Z₁ (sideSign tip))
    (hInv : ∀ z∈ball (0:ℂ) G.Q.S,
      (D false).Z (conj z)=conj ((D true).Z z))
    (hTip : ∀ tip,
      (G.E tip).chart.tip=
        cartPoint a (if tip then b else -b))
    (hRad : ∀ tip, (G.E tip).ρ=ε^8)
    (hOut : ∀ tip,
      (G.E tip).o=if tip then I else -I)
    (c : Fin p → ℂ) (j : Fin 2)
    (HS : SzegoLocalTubeData
      a b Xr L η B K χ (deriv χ)
      (firstModeLog d)
      (physicalCutTube (curvedCut b χ) r)
      (firstModeLogDomain d) W)
    (hq : 0<q) (hu : 0<u)
    (hh : 0<h) (hd : 0<d)
    (ha : a=u-h) (hb₂ : b^2=4*u*h)
    (hDegree : (q:ℝ)*lam=(p:ℝ))
    (hR : 2/R=1+ε*(Real.log u+1-
      (9/4-2*Real.log 2)))
    (hI : Integrable
      (firstModeSourceDensity q p a b d ε χ c))
    (hρb : ε^8<b)
    (hTube : ε^8≤r)
    (hdhi : 0<dhi true)
    (hρR : 2*ε^8≤G.Q.R)
    (hρS : G.Q.U*(2*ε^8)≤G.Q.S)
    (hSmall : G.Q.K*(2*ε^8)≤G.Q.V⁻¹/8)
    (hμ : 0<μ)
    (hAxis :
      μ*‖(D true).Z₁ 0‖≤(-(D true).Z₁ 0).re)
    (hAngle : G.Q.K*(2*ε^8)<μ/G.Q.V)
    (tip : Bool)
    {n : ℕ}
    (X X₁ : Fin (n+2) → ℝ → ℝ)
    (label : Fin n →
      D8AugmentedHeightParent G.E G.N G.R)
    (i : Fin n)
    (hLabel : label i=Sum.inr (some (Sum.inl tip)))
    {lo hi α β : ℝ}
    (hα : lo<α) (hαβ : α<β) (hβ : β<hi)
    (hXC : ∀ e, ContinuousOn (X e) (Icc α β))
    (hOrd : ∀ y∈Icc α β,
      StrictMono (fun e => X e y))
    (hRow : ∀ y∈Ioo lo hi,
      cartPoint (X i.castSucc.succ y) y ∈
        d8AugmentedHeightParentCarrier
          G.E G.N G.R D G.Q.C₁ b χ (label i))
    (Y : Set ℝ)
    (hAvoid : Disjoint (Ioo lo hi) Y)
    (hFirstY : ((G.E tip).chart.tip).im∈Y)
    (hLastY : ((G.E tip).chart.tip+
      (G.E tip).o*((ε^8:ℝ):ℂ)).im∈Y)
    (pole : ℂ) :

    let ell :=
      upperVerticalGConstant a u h R lam ε

    let H := fun z => (firstModeStoppedH
      G q p a b u h R lam d ε (ε^8)
      χ c ell z).ofLp j

    let F := fun l : Fin (n+1) =>
      extendFrom (physicalHorizontalStripFace X α β l) H

    B19cCommonBanks H X i α β ∧

    graphUpward
      (fun z => F i.castSucc z/(z-pole))
      α β (X i.castSucc.succ) (X₁ i.castSucc.succ) -

    graphUpward
      (fun z => F i.succ z/(z-pole))
      α β (X i.succ.castSucc) (X₁ i.succ.castSucc) = 0 := by

  classical
  intro ell H F

  let mid := i.castSucc.succ

  let Hrow := fun z => (firstModeStoppedH
    G q p a b u h R lam d ε (ε^8)
    χ c ell z).ofLp

  have hb := HS.graph.height_pos

  -- Same inverse certificates as the atlas.

  have hTipU :
      (G.E true).chart.tip=cartPoint a b :=
    hTip true

  let DU : PhysicalEndpointInverseCertificate
      (cartPoint a b) (Lc true)
      G.Q.R G.Q.S (dlo true) (dhi true) G.Q.K :=
    hTipU ▸ D true

  have hDU : DU.Z=(D true).Z ∧ DU.Z₁=(D true).Z₁ :=
    b53_inverse_cast_fields hTipU (D true)

  have CU₀ : Chart G.Q (cartPoint a b)
      (G.F true) (F₁ true) (F₂ true)
      (D true).Z (D true).Z₁ 1 := by
    rw [←hTipU]
    exact C true

  have CL₀ : Chart G.Q (cartPoint a (-b))
      (G.F false) (F₁ false) (F₂ false)
      (D false).Z (D false).Z₁ (-1) := by
    rw [←show (G.E false).chart.tip=
        cartPoint a (-b) from hTip false]
    exact C false

  have CU : Chart G.Q (cartPoint a b)
      (G.F true) (F₁ true) (F₂ true)
      DU.Z DU.Z₁ 1 := by
    rw [hDU.1,hDU.2]
    exact CU₀

  have hAxisU : μ*‖DU.Z₁ 0‖≤(-DU.Z₁ 0).re := by
    simpa only [hDU.2] using hAxis

  have hTipSigned (e : Bool) :
      (G.E e).chart.tip=cartPoint a (sideSign e*b) := by
    rw [hTip e]
    cases e <;> simp [sideSign]

  have hTipK : cartPoint a b∈curvedCut b χ := by
    change (cartPoint a b).im∈Icc (-b) b ∧
      (cartPoint a b).re=χ (cartPoint a b).im
    rw [cartPoint_im,cartPoint_re,HS.graph.right_end]
    exact ⟨⟨by linarith only [hb],le_rfl⟩,rfl⟩

  -- One ordinary-bank producer for both tips.

  have hCommon (e : Bool) (t : ℝ)
      (ht : t∈Ioo 0 (ε^8)) :
      ∃ v : Row2,
        Tendsto Hrow
          (𝓝[{z : ℂ | z.re<a}]
            (cartPoint a (if e then b+t else -b-t)))
          (𝓝 v) ∧
        Tendsto Hrow
          (𝓝[{z : ℂ | a<z.re}]
            (cartPoint a (if e then b+t else -b-t)))
          (𝓝 v) := by

    cases e

    · -- LOWER: B52 -> B51.

      have hPU :=
        firstMode_upper_short_vertical_parametrix_banks
          (q:=q) (h:=h) (R:=R)
          (lam:=lam) (ε:=ε) (t:=t)
          G DU CU HS hq hu hd ht hTube hdhi
          hρR hρS hSmall hμ hAxisU hAngle

      apply firstMode_lower_short_vertical_common_banks
        (q:=q) (h:=h) (R:=R)
        (lam:=lam) (ε:=ε) (t:=t)
        (Z:=fun e => (D e).Z)
        (Z₁:=fun e => (D e).Z₁)
        G CU₀ CL₀ hInv c HS hu hh hd ha hb₂
        hDegree hR hI ht hTipSigned hRad hρb hTube
        hρR hρS hμ hAxis hAngle

      simpa only [d7ExitCoefficient,
        Complex.ofReal_natCast] using hPU.2.2

    · -- UPPER: actual opposite disk clearance.

      have hGeo :=
        actual_short_old_vertical_tube_and_forward_reflection
          (M:=1)
          G.E G.Q G.F F₁ F₂
          (fun e => (D e).Z)
          (fun e => (D e).Z₁)
          hTipSigned hRad CU₀ CL₀ hInv ht hρb
          (by norm_num) hρR hρS hμ hAxis
          hAngle hTipK

      exact firstMode_upper_short_vertical_common_banks
        (q:=q) (h:=h) (R:=R)
        (lam:=lam) (ε:=ε) (t:=t)
        G DU CU c HS hq hu hh hd ha hb₂
        hDegree hR hI ht hTipU (hRad true)
        hGeo.2.1 hTube hdhi hρR hρS
        hSmall hμ hAxisU hAngle

  -- Identify the actual sorted vertical
  -- throughout the OPEN parent height band.

  have hAnchor (s : ℝ) (hs : s∈Ioo lo hi) :
      ∃ t∈Ioo 0 (ε^8),
        cartPoint (X mid s) s=
          cartPoint a (if tip then b+t else -b-t) := by

    have hsY : s∉Y := fun he =>
      (Set.disjoint_left.mp hAvoid) hs he

    have hFirst :
        cartPoint (X mid s) s≠(G.E tip).chart.tip := by
      intro he
      have hh' : s=((G.E tip).chart.tip).im := by
        simpa only [cartPoint_im] using congrArg Complex.im he
      exact hsY (hh'.symm ▸ hFirstY)

    have hLast :
        cartPoint (X mid s) s≠
          (G.E tip).chart.tip+
            (G.E tip).o*((ε^8:ℝ):ℂ) := by
      intro he
      have hh' : s=((G.E tip).chart.tip+
          (G.E tip).o*((ε^8:ℝ):ℂ)).im := by
        simpa only [cartPoint_im] using congrArg Complex.im he
      exact hsY (hh'.symm ▸ hLastY)

    exact firstMode_short_vertical_sorted_anchor
      G D tip (hTip tip) (hOut tip) (hRad tip)
      X label i hLabel (hRow s hs) hFirst hLast

  have hEq (s : ℝ) (hs : s∈Ioo lo hi) :
      X mid s=a := by
    obtain ⟨t,ht,he⟩ := hAnchor s hs
    simpa only [cartPoint_re] using congrArg Complex.re he

  -- Transfer the ordinary half-plane banks
  -- to the exact sorted strict-side filters.

  have hBanks : B19cCommonBanks H X i α β := by

    intro y hy

    have hy' : y∈Ioo lo hi :=
      ⟨hα.trans_le hy.1,hy.2.trans_lt hβ⟩

    obtain ⟨t,ht,he⟩ := hAnchor y hy'

    have hw :
        cartPoint a y=
          cartPoint a (if tip then b+t else -b-t) := by
      calc
        _ = cartPoint (X mid y) y :=
          congrArg (fun x : ℝ => cartPoint x y)
            (hEq y hy').symm
        _ = _ := he

    obtain ⟨v,hW,hE⟩ := hCommon tip t ht

    rw [←hw] at hW hE

    let w := cartPoint a y

    have him : Tendsto Complex.im (𝓝 w) (𝓝 y) := by
      simpa only [w,cartPoint_im] using
        (Complex.continuous_im.continuousAt.tendsto :
          Tendsto Complex.im (𝓝 w) (𝓝 w.im))

    have hNear : ∀ᶠ z in 𝓝 w, X mid z.im=a :=
      (him.eventually (Ioo_mem_nhds hy'.1 hy'.2)).mono
        (fun z hz => hEq z.im hz)

    have hWest :
        𝓝[{z : ℂ | z.re<X mid z.im}] w ≤
        𝓝[{z : ℂ | z.re<a}] w := by

      refine le_inf nhdsWithin_le_nhds ?_
      rw [Filter.le_principal_iff]

      filter_upwards [
        hNear.filter_mono nhdsWithin_le_nhds,
        (self_mem_nhdsWithin :
          ∀ᶠ z : ℂ in
            𝓝[{z : ℂ | z.re<X mid z.im}] w,
              z.re<X mid z.im)]
        with z hz hs

      change z.re<a
      simpa only [hz] using hs

    have hEast :
        𝓝[{z : ℂ | X mid z.im<z.re}] w ≤
        𝓝[{z : ℂ | a<z.re}] w := by

      refine le_inf nhdsWithin_le_nhds ?_
      rw [Filter.le_principal_iff]

      filter_upwards [
        hNear.filter_mono nhdsWithin_le_nhds,
        (self_mem_nhdsWithin :
          ∀ᶠ z : ℂ in
            𝓝[{z : ℂ | X mid z.im<z.re}] w,
              X mid z.im<z.re)]
        with z hz hs

      change a<z.re
      simpa only [hz] using hs

    rw [show X i.castSucc.succ y=a from hEq y hy']

    exact ⟨v j,
      ((tendsto_pi_nhds.mp hW) j).mono_left hWest,
      ((tendsto_pi_nhds.mp hE) j).mono_left hEast⟩

  -- B34: identical physical edge, identical
  -- upward orientation, zero artificial flux.

  exact ⟨hBanks,
    native_row_sorted_artificial_edge_flux_zero
      H X X₁ i hαβ hXC hOrd pole hBanks⟩

end
end Nuttall.DeficitII
