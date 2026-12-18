import Nuttall.DeficitIIFirstModeReflectedObliqueActual
import Nuttall.DeficitIIFirstModeLowerObliqueFlux

namespace Nuttall.DeficitII

open Complex Set Filter Metric MeasureTheory
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.LowerEndpointGraph
open Nuttall.DeficitI.LensCommonCollar
open Nuttall.DeficitI.SzegoLocalTubeBound
open Nuttall.DeficitI.SzegoPhysicalTube
open Nuttall.DeficitI.PhysicalCutClearance
open Nuttall.DeficitI.LensEndpointAngles
open Nuttall.DeficitI.LensEndpointActualExit

open scoped Topology Matrix BigOperators
  ComplexConjugate Interval

noncomputable section

set_option autoImplicit false

/-- Transport only the dependent center index.
    The actual inverse and its first jet do not change. -/
private theorem b28_inverse_cast_fields
    {A B : ℂ} {Lc : ℂ → ℂ}
    {r S dlo dhi K : ℝ}
    (hAB : A=B)
    (D : PhysicalEndpointInverseCertificate
      A Lc r S dlo dhi K) :
    let D' : PhysicalEndpointInverseCertificate
        B Lc r S dlo dhi K := hAB ▸ D
    D'.Z=D.Z ∧ D'.Z₁=D.Z₁ := by
  cases hAB
  exact ⟨rfl,rfl⟩

set_option maxHeartbeats 2600000 in
set_option backward.isDefEq.respectTransparency false in
/-- B27 on the actual positive oblique of the lower
    disk, followed by B19c on the original band.

    Neither the row nor the boundary orientation
    is reflected. -/
theorem firstMode_reflected_positiveOblique_sorted_flux_zero
    (G : D10ActualStoppedContour)
    {q p : ℕ}
    {a b u h R lam d ε Xr L η B K r : ℝ}
    {χ : ℝ → ℝ} {W : Set ℂ}
    {Lc : Bool → ℂ → ℂ}
    {dlo dhi : Bool → ℝ}
    {FU₁ FU₂ FL₁ FL₂ : ℂ → ℂ}
    (D : ∀ tip,
      PhysicalEndpointInverseCertificate
        (G.E tip).chart.tip (Lc tip)
        G.Q.R G.Q.S (dlo tip) (dhi tip) G.Q.K)
    (CU : Chart G.Q (cartPoint a b)
      (G.F true) FU₁ FU₂
      (D true).Z (D true).Z₁ 1)
    (CL : Chart G.Q (cartPoint a (-b))
      (G.F false) FL₁ FL₂
      (D false).Z (D false).Z₁ (-1))
    (hInvNear : ∀ᶠ l in 𝓝 (0:ℂ),
      (D false).Z (conj l)=conj ((D true).Z l))
    (c : Fin p → ℂ) (ell : ℂ) (k : Fin 2)
    (hq : 0 < q) (hd : 0 < d) (hu : 0 < u)
    (HS : SzegoLocalTubeData
      a b Xr L η B K χ (deriv χ)
      (firstModeLog d)
      (physicalCutTube (curvedCut b χ) r)
      (firstModeLogDomain d) W)
    (hI : Integrable
      (firstModeSourceDensity q p a b d ε χ c))
    (hEven : ∀ y ∈ Icc (-b) b, χ (-y)=χ y)
    (hTipU : (G.E true).chart.tip=cartPoint a b)
    (hTipL : (G.E false).chart.tip=cartPoint a (-b))
    (hRad : ∀ tip : Bool, (G.E tip).ρ=ε^8)
    (hTube : ε^8 ≤ r)
    (hρR : 2*ε^8 ≤ G.Q.R)
    (hρS : G.Q.U*(2*ε^8) ≤ G.Q.S)
    (hCut : G.Q.C₁*(G.E false).ρ ≤ G.Q.S)
    (hBranch :
      ∀ l ∈ closedBall (0:ℂ) G.Q.S ∩ slitPlane,
        phaseWithRoot a u h R lam ε
          ((D true).Z l)
          (curvedRoot a b χ ((D true).Z l)) =
            -(4/3:ℂ)*l^(3/2:ℂ))
    {n : ℕ}
    (X X₁ X₂ : Fin (n+2) → ℝ → ℝ)
    (label : Fin n →
      D8AugmentedHeightParent G.E G.N G.R)
    (i : Fin n)
    (hLabel : label i =
      Sum.inr (some (Sum.inr (false,some true))))
    {lo hi α β : ℝ}
    (hα : lo < α) (hαβ : α < β) (hβ : β < hi)
    (hJet : ∀ e y, y ∈ Ioo lo hi →
      HasDerivAt (X e) (X₁ e y) y ∧
      HasDerivAt (X₁ e) (X₂ e y) y)
    (hOrd : ∀ y ∈ Ioo lo hi,
      StrictMono (fun e => X e y))
    (hRow : ∀ y ∈ Ioo lo hi,
      cartPoint (X i.castSucc.succ y) y ∈
        d8AugmentedHeightParentCarrier
          G.E G.N G.R D G.Q.C₁ b χ (label i))
    (hRegular : ∀ y ∈ Icc α β,
      let z := cartPoint (X i.castSucc.succ y) y
      ‖z-(G.E false).chart.tip‖ < (G.E false).ρ ∧
      z ∉ range (physicalMomentPoint a b χ) ∧
      z.im ≠ 0)
    (pole : ℂ)
    (htop : pole.im ≠ β)
    (hbottom : pole.im ≠ α)
    (hEdge : ∀ e, pole.re ≠ X e pole.im) :
    let H := fun z => (firstModeStoppedH
      G q p a b u h R lam d ε (ε^8)
      χ c ell z).ofLp k
    let F := fun j : Fin (n+1) =>
      extendFrom (physicalHorizontalStripFace X α β j) H
    (∀ j, ContinuousOn (F j)
      (physicalClosedHorizontalStripFace X α β j)) →
    (∀ j, DifferentiableOn ℂ (F j)
      (physicalHorizontalStripFace X α β j)) →
    (∀ j, EqOn (F j) H
      (physicalHorizontalStripFace X α β j)) →
    B19cCommonBanks H X i α β ∧
    graphUpward
      (fun z => F i.castSucc z/(z-pole))
      α β (X i.castSucc.succ) (X₁ i.castSucc.succ) -
    graphUpward
      (fun z => F i.succ z/(z-pole))
      α β (X i.succ.castSucc) (X₁ i.succ.castSucc) = 0 := by

  classical
  intro H F hClosed hOpen hSame

  have hY (y : ℝ) (hy : y ∈ Icc α β) :
      y ∈ Ioo lo hi :=
    ⟨hα.trans_le hy.1,hy.2.trans_lt hβ⟩

  -- B27 expects cartPoint-indexed certificates.
  -- Transport indices, not the physical charts.

  let DU : PhysicalEndpointInverseCertificate
      (cartPoint a b) (Lc true)
      G.Q.R G.Q.S (dlo true) (dhi true) G.Q.K :=
    hTipU ▸ D true

  let DL : PhysicalEndpointInverseCertificate
      (cartPoint a (-b)) (Lc false)
      G.Q.R G.Q.S (dlo false) (dhi false) G.Q.K :=
    hTipL ▸ D false

  have hDU : DU.Z=(D true).Z ∧
      DU.Z₁=(D true).Z₁ :=
    b28_inverse_cast_fields hTipU (D true)

  have hDL : DL.Z=(D false).Z ∧
      DL.Z₁=(D false).Z₁ :=
    b28_inverse_cast_fields hTipL (D false)

  have CU' : Chart G.Q (cartPoint a b)
      (G.F true) FU₁ FU₂ DU.Z DU.Z₁ 1 := by
    simpa only [hDU.1,hDU.2] using CU

  have CL' : Chart G.Q (cartPoint a (-b))
      (G.F false) FL₁ FL₂ DL.Z DL.Z₁ (-1) := by
    simpa only [hDL.1,hDL.2] using CL

  have hInvNear' : ∀ᶠ l in 𝓝 (0:ℂ),
      DL.Z (conj l)=conj (DU.Z l) := by
    simpa only [hDU.1,hDL.1] using hInvNear

  have hBranch' :
      ∀ l ∈ closedBall (0:ℂ) G.Q.S ∩ slitPlane,
        phaseWithRoot a u h R lam ε (DU.Z l)
          (curvedRoot a b χ (DU.Z l)) =
            -(4/3:ℂ)*l^(3/2:ℂ) := by
    simpa only [hDU.1] using hBranch

  have hTipK : cartPoint a (-b) ∈ curvedCut b χ := by
    refine ⟨?_,?_⟩
    · rw [cartPoint_im]
      exact ⟨le_rfl,by linarith only [HS.graph.height_pos]⟩
    · simp [cartPoint_re,cartPoint_im,
        HS.graph.left_end]

  have hTipSrc :
      cartPoint a (-b) ∈ range
        (physicalMomentPoint a b χ) := by
    rw [physicalMomentPoint_range_eq
      ⟨HS.graph.left_end,HS.graph.right_end⟩]
    exact Or.inl hTipK

  -- Actual physical edge -> B27 -> both banks.

  have hBanks : B19cCommonBanks H X i α β := by

    intro y hy

    let z := cartPoint (X i.castSucc.succ y) y

    obtain ⟨hzIn,hzSrc,hzIm⟩ := hRegular y hy

    change z ∉ range (physicalMomentPoint a b χ) at hzSrc

    have hzCarrier := hRow y (hY y hy)

    rw [hLabel] at hzCarrier

    change z ∈ d8InternalAiryUnitAxis
      (D false) (cauchyAiryLensDirection true)
      G.Q.C₁ (G.E false).ρ at hzCarrier

    obtain ⟨⟨t,ht,htz⟩,_⟩ := hzCarrier

    change (D false).Z
      (cauchyAiryLensDirection true*(t:ℂ))=z at htz

    have htpos : 0 < t := by
      by_contra! hn
      have ht0 : t=0 := le_antisymm hn ht.1
      have he : z=cartPoint a (-b) := by
        calc
          z = (D false).Z
              (cauchyAiryLensDirection true*(t:ℂ)) :=
            htz.symm
          _ = cartPoint a (-b) := by
            rw [ht0,Complex.ofReal_zero,mul_zero,
              (D false).zero,hTipL]
      exact hzSrc (he.symm ▸ hTipSrc)

    have htM :
        cauchyAiryLensDirection true*(t:ℂ) ∈
          closedBall (0:ℂ) G.Q.S := by
      rw [mem_closedBall,dist_zero_right,norm_mul,
        cauchyAiryLensDirection_unit,one_mul,
        Complex.norm_of_nonneg ht.1]
      exact ht.2.trans hCut

    have hForward :
        G.F false z =
          cauchyAiryLensDirection true*(t:ℂ) := by
      rw [←htz]
      exact CL.right _ htM

    have hAngle :
        (G.F false z).arg=2*Real.pi/3 := by
      rw [hForward,airyDirection_mul_eq_lensRay,
        lensRay,Complex.arg_real_mul _ htpos,
        lensRayDir,lensRay_angle]
      simp only [if_true]
      rw [Complex.exp_mul_I]
      apply Complex.arg_cos_add_sin_mul_I
      constructor <;> linarith only [Real.pi_pos]

    have hAt : AnalyticAt ℂ H z :=
      firstModeStoppedH_lower_positiveOblique_analyticAt
        (q:=q) (h:=h) (R:=R) (lam:=lam) (ε:=ε)
        G DU DL CU' CL' hInvNear'
        c ell hq hd hu HS hI hEven
        hTipL hRad hTube hρR hρS hBranch'
        hzIn hzSrc hzIm hAngle k

    exact ⟨H z,
      hAt.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
      hAt.continuousAt.tendsto.mono_left nhdsWithin_le_nhds⟩

  -- Consume the existing physical band jets.

  have hDX (e : Fin (n+2)) (y : ℝ)
      (hy : y ∈ Icc α β) :
      HasDerivAt (X e) (X₁ e y) y :=
    (hJet e y (hY y hy)).1

  have hCX₁ (e : Fin (n+2)) :
      ContinuousOn (X₁ e) (Icc α β) :=
    fun y hy =>
      (hJet e y (hY y hy)).2.continuousAt.continuousWithinAt

  have hDX₂ (e : Fin (n+2)) (y : ℝ)
      (hy : y ∈ Ioo α β) :
      HasDerivAt (X₁ e) (X₂ e y) y :=
    (hJet e y (hY y (Ioo_subset_Icc_self hy))).2

  have hFlux :=
    b19c_trimmed_band_flux_without_edge
      X X₁ X₂ H i pole hαβ
      hDX hCX₁ hDX₂
      (fun y hy => hOrd y (hY y hy))
      hBanks htop hbottom hEdge
      hClosed hOpen hSame

  exact ⟨hBanks,hFlux.1⟩

end
end Nuttall.DeficitII
