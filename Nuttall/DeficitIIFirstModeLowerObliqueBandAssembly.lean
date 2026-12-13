import Nuttall.DeficitIIFirstModeLowerObliqueGerm
import Nuttall.DeficitIIGenericArtificialEdgeFlux
import Nuttall.DeficitIActualAugmentedSortedBandWithSquareWalls
import Nuttall.DeficitILensEndpointActualExit
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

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

open scoped Topology Matrix BigOperators Interval

noncomputable section

set_option autoImplicit false

set_option maxHeartbeats 1800000 in
set_option backward.isDefEq.respectTransparency false in
/-- Actual lower oblique of the upper stopped disk.

    Produce both ordinary banks and zero edge flux
    BEFORE completing either adjacent face.

    B20 supplies the literal common germ.
    B34 supplies the independent edge cancellation.

    The original B23 theorem remains unchanged. -/
theorem firstMode_lowerOblique_band_before_completion
    (G : D10ActualStoppedContour)
    {q p : ℕ}
    {a b u h R lam d ε Xr L η B K r : ℝ}
    {χ : ℝ → ℝ} {W : Set ℂ}
    {Lc : Bool → ℂ → ℂ}
    {dlo dhi : Bool → ℝ}
    {F₁ F₂ : ℂ → ℂ}
    (D : ∀ tip,
      PhysicalEndpointInverseCertificate
        (G.E tip).chart.tip (Lc tip)
        G.Q.R G.Q.S
        (dlo tip) (dhi tip) G.Q.K)
    (C : Chart G.Q (cartPoint a b)
      (G.F true) F₁ F₂
      (D true).Z (D true).Z₁ 1)
    (c : Fin p → ℂ) (ell : ℂ) (k : Fin 2)
    (hq : 0 < q)
    (hd : 0 < d)
    (hu : 0 < u)
    (HS : SzegoLocalTubeData
      a b Xr L η B K χ (deriv χ)
      (firstModeLog d)
      (physicalCutTube (curvedCut b χ) r)
      (firstModeLogDomain d) W)
    (hI : Integrable
      (firstModeSourceDensity q p a b d ε χ c))
    (hTip : (G.E true).chart.tip=cartPoint a b)
    (hRad : ∀ tip : Bool, (G.E tip).ρ=ε^8)
    (hTube : ε^8 ≤ r)
    (hρR : 2*ε^8 ≤ G.Q.R)
    (hρS : G.Q.U*(2*ε^8) ≤ G.Q.S)
    (hCut : G.Q.C₁*(G.E true).ρ ≤ G.Q.S)
    (hBranch :
      ∀ l ∈ closedBall (0:ℂ) G.Q.S ∩ slitPlane,
        phaseWithRoot a u h R lam ε
          ((D true).Z l)
          (curvedRoot a b χ ((D true).Z l)) =
            -(4/3:ℂ)*l^(3/2:ℂ))
    {n : ℕ}
    (X X₁ : Fin (n+2) → ℝ → ℝ)
    (label : Fin n →
      D8AugmentedHeightParent G.E G.N G.R)
    (i : Fin n)
    (hLabel : label i =
      Sum.inr (some (Sum.inr (true,some false))))
    {lo hi α β : ℝ}
    (hα : lo < α)
    (hαβ : α < β)
    (hβ : β < hi)
    (hDX : ∀ e y, y ∈ Ioo lo hi →
      HasDerivAt (X e) (X₁ e y) y)
    (hOrd : ∀ y ∈ Ioo lo hi,
      StrictMono (fun e => X e y))
    (hRow : ∀ y ∈ Ioo lo hi,
      cartPoint (X i.castSucc.succ y) y ∈
        d8AugmentedHeightParentCarrier
          G.E G.N G.R D G.Q.C₁ b χ (label i))
    (hRegular : ∀ y ∈ Icc α β,
      let z := cartPoint (X i.castSucc.succ y) y
      ‖z-(G.E true).chart.tip‖ < (G.E true).ρ ∧
      (G.E false).ρ < ‖z-(G.E false).chart.tip‖ ∧
      z ∉ range (physicalMomentPoint a b χ) ∧
      z.im ≠ 0)
    (pole : ℂ) :

    let H := fun z => (firstModeStoppedH
      G q p a b u h R lam d ε (ε^8)
      χ c ell z).ofLp k

    let F := fun j : Fin (n+1) =>
      extendFrom (physicalHorizontalStripFace X α β j) H

    B19cCommonBanks H X i α β ∧

    graphUpward
      (fun z => F i.castSucc z/(z-pole))
      α β (X i.castSucc.succ) (X₁ i.castSucc.succ) -

    graphUpward
      (fun z => F i.succ z/(z-pole))
      α β (X i.succ.castSucc) (X₁ i.succ.castSucc) = 0 := by

  classical
  intro H F

  have hY (y : ℝ) (hy : y ∈ Icc α β) :
      y ∈ Ioo lo hi :=
    ⟨hα.trans_le hy.1,hy.2.trans_lt hβ⟩

  -- The genuine endpoint belongs to the source.

  have hTipK : cartPoint a b ∈ curvedCut b χ := by
    refine ⟨?_,?_⟩
    · rw [cartPoint_im]
      exact ⟨by linarith only [HS.graph.height_pos],
        le_rfl⟩
    · simp [cartPoint_re,cartPoint_im,
        HS.graph.right_end]

  have hTipSrc :
      cartPoint a b ∈ range
        (physicalMomentPoint a b χ) := by
    rw [physicalMomentPoint_range_eq
      ⟨HS.graph.left_end,HS.graph.right_end⟩]
    exact Or.inl hTipK

  -- Recover B20 admission from the actual
  -- typed geometric edge.

  have hPoints (y : ℝ) (hy : y ∈ Icc α β) :
      B20LowerObliquePoint G a b χ
        (cartPoint (X i.castSucc.succ y) y) := by

    let z := cartPoint (X i.castSucc.succ y) y

    obtain ⟨hIn,hOther,hSrc,hIm⟩ :=
      hRegular y hy

    have hCarrier := hRow y (hY y hy)

    rw [hLabel] at hCarrier

    change z ∈ d8InternalAiryUnitAxis
      (D true) (cauchyAiryLensDirection false)
      G.Q.C₁ (G.E true).ρ at hCarrier

    obtain ⟨⟨t,ht,htz⟩,_⟩ := hCarrier

    change
      (D true).Z
        (cauchyAiryLensDirection false*(t:ℂ))=z
      at htz

    -- The tip is excluded by actual source
    -- exclusion, so the model radius is positive.

    have htpos : 0 < t := by
      by_contra! hn

      have ht0 : t=0 :=
        le_antisymm hn ht.1

      have he : z=cartPoint a b := by
        calc
          z = (D true).Z
              (cauchyAiryLensDirection false*(t:ℂ)) :=
            htz.symm
          _ = cartPoint a b := by
            rw [ht0,Complex.ofReal_zero,mul_zero,
              (D true).zero,hTip]

      apply hSrc
      change z ∈ range (physicalMomentPoint a b χ)
      exact he.symm ▸ hTipSrc

    have htM :
        cauchyAiryLensDirection false*(t:ℂ) ∈
          closedBall (0:ℂ) G.Q.S := by

      rw [mem_closedBall,dist_zero_right,norm_mul,
        cauchyAiryLensDirection_unit,one_mul,
        Complex.norm_of_nonneg ht.1]

      exact ht.2.trans hCut

    have hForward :
        G.F true z =
          cauchyAiryLensDirection false*(t:ℂ) := by
      rw [←htz]
      exact C.right _ htM

    have hAngle :
        (G.F true z).arg= -(2*Real.pi/3) := by

      rw [hForward,airyDirection_mul_eq_lensRay,
        lensRay,Complex.arg_real_mul _ htpos,
        lensRayDir,lensRay_angle]

      simp only [Bool.false_eq_true,if_false]

      rw [Complex.exp_mul_I]

      apply Complex.arg_cos_add_sin_mul_I

      constructor <;> linarith only [Real.pi_pos]

    exact ⟨hIn,hOther,hSrc,hIm,hAngle⟩

  -- B20 supplies ordinary banks WITHOUT
  -- any completed-face assumptions.

  have hBanks : B19cCommonBanks H X i α β :=
    (firstMode_lowerOblique_analytic_and_banks
      G C c ell hq hd hu HS hI
      hTip hRad hTube hρR hρS hBranch).2
        n X i α β k hPoints

  -- Restrict the original graph geometry
  -- to the compact trim.

  have hXC (e : Fin (n+2)) :
      ContinuousOn (X e) (Icc α β) :=
    fun y hy =>
      (hDX e y (hY y hy)).continuousAt.continuousWithinAt

  have hOC (y : ℝ) (hy : y ∈ Icc α β) :
      StrictMono (fun e => X e y) :=
    hOrd y (hY y hy)

  -- B34 identifies the two extendFrom values
  -- and cancels their weighted physical flux.

  exact ⟨hBanks,
    native_row_sorted_artificial_edge_flux_zero
      H X X₁ i hαβ hXC hOC pole hBanks⟩

end
end Nuttall.DeficitII
