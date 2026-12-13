import Nuttall.DeficitIIFirstModeSignedKBankGauges
import Nuttall.DeficitIIFirstModeOldKInsideTransfer
import Nuttall.DeficitIIFirstModeInsideKCircleLabels
import Nuttall.DeficitIIFirstModeExteriorKLabels
import Nuttall.DeficitIIGenericArtificialEdgeFlux
import Nuttall.DeficitIActualKSortedStrictSideFilters
import Nuttall.DeficitIActualAugmentedOrderedHeightBand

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
open Nuttall.DeficitI.JumpAlgebra
open Nuttall.DeficitI.Airy
open Nuttall.DeficitI.Airy.Saddle
open Nuttall.DeficitI.OuterReflection

open scoped Topology Matrix Interval ComplexConjugate

noncomputable section

set_option autoImplicit false

private theorem b48_inverse_cast_fields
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

set_option maxHeartbeats 4200000 in
set_option backward.isDefEq.respectTransparency false in
/-- Complete artificial old-K edge cancellation
    on a regular sorted height band.

    Circle contacts, endpoint heights and
    selector seams belong to the deleted calendar.

    No completed face or global hRep is assumed. -/
theorem firstMode_oldK_band_before_completion
    (G : D10ActualStoppedContour)
    {q p : ℕ}
    {a b u h R lam d ε Xr L η B K : ℝ}
    {χ χ₂ : ℝ → ℝ} {U V W : Set ℂ}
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
    (hZ : ∀ tip, (G.E tip).chart.Z=(D tip).Z)
    (hTip : ∀ tip,
      (G.E tip).chart.tip=
        cartPoint a (if tip then b else -b))
    (hRad : ∀ tip, (G.E tip).ρ=ε^8)
    (hAxis : ∀ tip r, r∈Icc 0 G.Q.S →
      (D tip).Z (-(r:ℂ))∈curvedCut b χ)
    (hSingle : ∀ tip : Bool, ∃ v : ℂ,
      curvedCut b χ ∩
        {z : ℂ | ‖z-cartPoint a
          (if tip then b else -b)‖=ε^8}={v})
    (c : Fin p → ℂ) (j : Fin 2)
    (hq : 0<q) (hu : 0<u)
    (hh : 0<h) (hd : 0<d)
    (ha : a=u-h) (hb₂ : b^2=4*u*h)
    (hDegree : (q:ℝ)*lam=(p:ℝ))
    (hR : 2/R=1+ε*(Real.log u+1-
      (9/4-2*Real.log 2)))
    (HS : SzegoLocalTubeData
      a b Xr L η B K χ (deriv χ)
      (firstModeLog d) U
      (firstModeLogDomain d) W)
    (hI : Integrable
      (firstModeSourceDensity q p a b d ε χ c))
    (hDX : ∀ s∈Ioo (-b) b,
      HasDerivAt χ (deriv χ s) s)
    (hDC : ContinuousOn (deriv χ) (Ioo (-b) b))
    (hD₂ : ∀ s∈Ioo (-b) b,
      HasDerivAt (deriv χ) (χ₂ s) s)
    (hEven : ∀ s∈Ioo (-b) b, χ (-s)=χ s)
    (hρb : ε^8<b)
    (hdhi : 0<dhi true)
    (hρR : 2*ε^8≤G.Q.R)
    (hρS : G.Q.U*(2*ε^8)≤G.Q.S)
    (hSmall : G.Q.K*(2*ε^8)≤G.Q.V⁻¹/8)
    (hWidth : 2*G.Q.c₁≤G.Q.C₁)
    (hSeam :
      d8ActualStoppedLensSeam G.E G.Q false≤
      d8ActualStoppedLensSeam G.E G.Q true)
    {n : ℕ}
    (X X₁ : Fin (n+2) → ℝ → ℝ)
    (label : Fin n →
      D8AugmentedHeightParent G.E G.N G.R)
    (i : Fin n)
    (hLabel : label i=Sum.inr none)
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
    (hEndY : -b∈Y ∧ b∈Y)
    (hSeamY : ∀ tip,
      d8ActualStoppedLensSeam G.E G.Q tip∈Y)
    (hCircleY : ∀ tip z, z∈curvedCut b χ →
      ‖z-(G.E tip).chart.tip‖=(G.E tip).ρ →
      z.im∈Y)
    (hMiddle : ∀ y∈Icc α β,
      y∈Ioo
        (d8ActualStoppedLensSeam G.E G.Q false)
        (d8ActualStoppedLensSeam G.E G.Q true) →
      let rail := d8ActualStoppedLensMiddleAbscissa
        G.E G.Q (ε^8) χ
      ContinuousAt (rail false) y ∧
      ContinuousAt (rail true) y ∧
      rail false y<χ y ∧ χ y<rail true y)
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

  let φ := fun z =>
    phaseWithRoot a u h R lam ε z
      (curvedRoot a b χ z)

  let PU := firstModeUpperCircleValue
    (q:ℝ) (ε^8) a b d χ (G.F true) φ

  have hρ : 0<ε^8 := by
    rw [←hRad true]
    exact (G.E true).ρ_pos

  have hqR : 0<(q:ℝ) := by exact_mod_cast hq

  have hb := HS.graph.height_pos
  have hEnds := And.intro HS.graph.left_end HS.graph.right_end

  -- The atlas certificates remain unchanged.
  -- B45 requires a cartPoint-indexed upper certificate.

  have hTipU :
      (G.E true).chart.tip=cartPoint a b :=
    hTip true

  let DU : PhysicalEndpointInverseCertificate
      (cartPoint a b) (Lc true)
      G.Q.R G.Q.S (dlo true) (dhi true) G.Q.K :=
    hTipU ▸ D true

  have hDU : DU.Z=(D true).Z ∧ DU.Z₁=(D true).Z₁ :=
    b48_inverse_cast_fields hTipU (D true)

  have CU : Chart G.Q (cartPoint a b)
      (G.F true) (F₁ true) (F₂ true)
      DU.Z DU.Z₁ 1 := by
    rw [hDU.1,hDU.2,←hTipU]
    exact C true

  have hAxisU : ∀ r∈Icc 0 G.Q.S,
      DU.Z (-(r:ℂ))∈curvedCut b χ := by
    simpa only [hDU.1] using hAxis true

  have Cphys (tip : Bool) :
      Chart G.Q (cartPoint a (if tip then b else -b))
        (G.F tip) (F₁ tip) (F₂ tip)
        (D tip).Z (D tip).Z₁
        (if tip then 1 else -1) := by
    rw [←hTip tip]
    exact C tip

  have hTipIm (tip : Bool) :
      (G.E tip).chart.tip.im=sideSign tip*b := by
    rw [hTip tip,cartPoint_im]
    cases tip <;> simp [sideSign]

  have hUpper (s : ℝ) (hs : s∈Ioo (-b) b)
      (hNear : ‖cartPoint (χ s) s-cartPoint a b‖<ε^8) :
      FirstModeKParametrixBanks PU a b d χ s :=
    firstMode_upper_inside_K_parametrix_banks
      (V:=V) (φ:=φ)
      G DU CU hqR hd HS hs hρ hdhi
      hρR hρS hSmall hAxisU (hSingle true) hNear

  have hCenter :
      conj (cartPoint a (-b))=cartPoint a b := by
    apply Complex.ext <;>
      simp [cartPoint_re,cartPoint_im]

  have hSep : 2*b≤
      ‖(G.E true).chart.tip-(G.E false).chart.tip‖ := by

    have he :
        ((G.E true).chart.tip-
          (G.E false).chart.tip).im=2*b := by
      rw [hTip true,hTip false]
      simp only [if_true,Bool.false_eq_true,if_false,
        Complex.sub_im,cartPoint_im]
      ring

    rw [←he]
    exact (le_abs_self _).trans (Complex.abs_im_le_norm _)

  have hDisks (z : ℂ) :
      ¬ (‖z-(G.E true).chart.tip‖<(G.E true).ρ ∧
         ‖z-(G.E false).chart.tip‖<(G.E false).ρ) := by

    rintro ⟨hU,hL⟩

    rw [hRad true] at hU
    rw [hRad false] at hL

    have ht := norm_sub_le
      ((G.E true).chart.tip-z)
      ((G.E false).chart.tip-z)

    rw [show ((G.E true).chart.tip-z)-
        ((G.E false).chart.tip-z)=
          (G.E true).chart.tip-(G.E false).chart.tip by ring,
      norm_sub_rev (G.E true).chart.tip z,
      norm_sub_rev (G.E false).chart.tip z] at ht

    linarith only [ht,hSep,hU,hL,hρb]

  have hY (y : ℝ) (hy : y∈Icc α β) :
      y∈Ioo lo hi :=
    ⟨hα.trans_le hy.1,hy.2.trans_lt hβ⟩

  have hGraph (y : ℝ) (hy : y∈Ioo lo hi) :
      y∈Icc (-b) b ∧ X mid y=χ y := by

    have he := hRow y hy
    rw [hLabel] at he

    change cartPoint (X mid y) y∈curvedCut b χ at he

    simpa only [curvedCut,mem_setOf_eq,
      cartPoint_im,cartPoint_re] using he

  have hBanks : B19cCommonBanks H X i α β := by

    intro y hy

    let k := cartPoint (χ y) y

    have hNY : y∉Y := fun he =>
      (Set.disjoint_left.mp hAvoid) (hY y hy) he

    have hg := hGraph y (hY y hy)

    have hyI : y∈Ioo (-b) b :=
      ⟨lt_of_le_of_ne hg.1.1
          (fun he => hNY (he ▸ hEndY.1)),
       lt_of_le_of_ne hg.1.2
          (fun he => hNY (he.symm ▸ hEndY.2))⟩

    have hkK : k∈curvedCut b χ := by
      change k.im∈Icc (-b) b ∧ k.re=χ k.im
      simp only [k,cartPoint_re,cartPoint_im]
      exact ⟨hg.1,True.intro⟩

    -- Circle contacts are calendar events,
    -- never regular points of this band.

    have hCircle (tip : Bool) :
        ‖k-(G.E tip).chart.tip‖≠(G.E tip).ρ := by
      intro he
      apply hNY
      simpa only [k,cartPoint_im] using
        hCircleY tip k hkK he

    -- B43: the genuine opened row at THIS height.

    have hOpened :=
      firstMode_K_opened_row_ordinary_core_jump
        (q:=q) (ε:=ε) (V:=V)
        c HS hu hh hd ha hb₂
        hDegree hR hDX hDC hD₂ hI hyI

    have hInside (tip : Bool)
        (hIn : ‖k-(G.E tip).chart.tip‖<(G.E tip).ρ)
        (hOther : (G.E (!tip)).ρ<
          ‖k-(G.E (!tip)).chart.tip‖)
        (hP : FirstModeKParametrixBanks
          (if tip then PU else lowerParametrixReflection PU)
          a b d χ y) :
        ∃ v : Row2,
          Tendsto Hrow (𝓝[betweenCuts a b χ] k) (𝓝 v) ∧
          Tendsto Hrow (𝓝[rightPatch a b χ] k) (𝓝 v) := by

      have hNear :
          ‖k-cartPoint a (if tip then b else -b)‖<ε^8 := by
        simpa only [hTip tip,hRad tip] using hIn

      obtain ⟨hLW,hLE⟩ :=
        firstMode_inside_K_circle_labels
          tip (Cphys tip) hρ hρR hρS hb
          hEnds HS.graph.graph_cont (hAxis tip)
          hyI hNear (hSingle tip)

      exact firstMode_stopped_inside_K_common_banks_of_labels
        (q:=q) (y:=y) (ε:=ε)
        G c ell tip hIn hOther hLW hLE hP hOpened

    have hCommon :
        ∃ v : Row2,
          Tendsto Hrow (𝓝[betweenCuts a b χ] k) (𝓝 v) ∧
          Tendsto Hrow (𝓝[rightPatch a b χ] k) (𝓝 v) := by

      by_cases hL :
          ‖k-(G.E false).chart.tip‖<(G.E false).ρ

      · -- LOWER disk: reflect only the upper P.

        have hOther :
            (G.E true).ρ<‖k-(G.E true).chart.tip‖ :=
          lt_of_le_of_ne
            (le_of_not_gt (fun he => hDisks k ⟨he,hL⟩))
            (hCircle true).symm

        have hyM : -y∈Ioo (-b) b :=
          ⟨by linarith only [hyI.2],
           by linarith only [hyI.1]⟩

        have hConj :
            conj k=cartPoint (χ (-y)) (-y) := by
          apply Complex.ext
          · simp only [k,Complex.conj_re,cartPoint_re,
              hEven y hyI]
          · simp only [k,Complex.conj_im,cartPoint_im]

        have hNearM :
            ‖cartPoint (χ (-y)) (-y)-cartPoint a b‖<ε^8 := by
          rw [←hConj,←hCenter,←map_sub,Complex.norm_conj]
          simpa only [hTip false,hRad false,
            Bool.false_eq_true,if_false] using hL

        have hPL :=
          firstMode_lower_K_reflected_parametrix_banks
            (V:=V) HS hd hyI hEven PU
            (hUpper (-y) hyM hNearM)

        exact hInside false hL hOther hPL

      by_cases hU :
          ‖k-(G.E true).chart.tip‖<(G.E true).ρ

      · -- UPPER disk.

        have hOther :
            (G.E false).ρ<‖k-(G.E false).chart.tip‖ :=
          lt_of_le_of_ne (le_of_not_gt hL)
            (hCircle false).symm

        have hNear : ‖k-cartPoint a b‖<ε^8 := by
          simpa only [hTipU,hRad true] using hU

        exact hInside true hU hOther (hUpper y hyI hNear)

      -- EXTERIOR: B44 + B47.

      have hOut (tip : Bool) :
          (G.E tip).ρ<‖k-(G.E tip).chart.tip‖ := by
        cases tip
        · exact lt_of_le_of_ne (le_of_not_gt hL)
            (hCircle false).symm
        · exact lt_of_le_of_ne (le_of_not_gt hU)
            (hCircle true).symm

      have hYL :
          y≠d8ActualStoppedLensSeam G.E G.Q false :=
        fun he => hNY (he.symm ▸ hSeamY false)

      have hYU :
          y≠d8ActualStoppedLensSeam G.E G.Q true :=
        fun he => hNY (he.symm ▸ hSeamY true)

      obtain ⟨hLW,hLE⟩ :=
        firstMode_exterior_K_outer_labels
          (a:=a) (ρ:=ε^8)
          G D C hZ hTipIm hAxis
          HS.graph.graph_cont hρ hWidth hSeam
          hyI hYL hYU (hMiddle y hy)

      have hRaw :=
        firstMode_K_outer_raw_common_banks
          (q:=q) (ε:=ε) (V:=V)
          c ell HS hyI hOpened

      exact firstMode_stopped_exterior_K_common_banks_of_labels
        (q:=q) (y:=y) (ε:=ε)
        G c ell hOut hLW hLE hRaw

    -- The SAME sorted old-K edge.
    -- No newly chosen point or bank.

    have hNear : X mid =ᶠ[𝓝 y] χ := by
      filter_upwards [
        Ioo_mem_nhds (hY y hy).1 (hY y hy).2]
        with t ht
      exact (hGraph t ht).2

    have hw : cartPoint (X mid y) y=k := by
      rw [hg.2]

    obtain ⟨hWest,hEast⟩ :=
      actual_K_sorted_strict_side_filters
        (X:=X mid)
        (Swest:={z : ℂ | z.re<X mid z.im})
        (Seast:={z : ℂ | X mid z.im<z.re})
        hyI (HS.graph.graph_value y hyI).1
        hNear (fun _ hz => hz) (fun _ hz => hz)

    obtain ⟨v,hW,hE⟩ := hCommon

    refine ⟨v j,?_,?_⟩

    · rw [hw]
      exact ((tendsto_pi_nhds.mp hW) j).mono_left hWest

    · rw [hw]
      exact ((tendsto_pi_nhds.mp hE) j).mono_left hEast

  -- B34: cancellation before completing cells.

  exact ⟨hBanks,
    native_row_sorted_artificial_edge_flux_zero
      H X X₁ i hαβ hXC hOrd pole hBanks⟩

end
end Nuttall.DeficitII
