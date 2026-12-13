import Nuttall.DeficitIIFirstModeLowerObliqueGerm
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
/-- Erase the actual lower oblique of the upper
    disk from one existing sorted trimmed band.

    B20 supplies the common banks.
    B19c supplies the weighted flux cancellation. -/
theorem firstMode_lowerOblique_sorted_flux_zero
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
        G.Q.R G.Q.S (dlo tip) (dhi tip) G.Q.K)
    (C : Chart G.Q (cartPoint a b)
      (G.F true) F₁ F₂
      (D true).Z (D true).Z₁ 1)
    (c : Fin p → ℂ) (ell : ℂ) (k : Fin 2)
    (hq : 0 < q) (hd : 0 < d) (hu : 0 < u)
    (HS : SzegoLocalTubeData
      a b Xr L η B K χ (deriv χ)
      (firstModeLog d)
      (physicalCutTube (curvedCut b χ) r)
      (firstModeLogDomain d) W)
    (hI : Integrable
      (firstModeSourceDensity q p a b d ε χ c))
    (hTip : (G.E true).chart.tip = cartPoint a b)
    (hRad : ∀ tip : Bool, (G.E tip).ρ = ε^8)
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
    (X X₁ X₂ : Fin (n+2) → ℝ → ℝ)
    (label : Fin n →
      D8AugmentedHeightParent G.E G.N G.R)
    (i : Fin n)
    (hLabel : label i =
      Sum.inr (some (Sum.inr (true,some false))))
    {lo hi α β : ℝ}
    (hα : lo < α) (hαβ : α < β) (hβ : β < hi)
    (hJet : ∀ e y, y ∈ Ioo lo hi →
      HasDerivAt (X e) (X₁ e y) y ∧
      HasDerivAt (X₁ e) (X₂ e y) y)
    (hOrd : ∀ y ∈ Ioo lo hi,
      StrictMono (fun e => X e y))
    (hRows : ∀ j y, y ∈ Ioo lo hi →
      cartPoint (X j.castSucc.succ y) y ∈
        d8AugmentedHeightParentCarrier
          G.E G.N G.R D G.Q.C₁ b χ (label j))
    (hRegular : ∀ y ∈ Icc α β,
      let z := cartPoint (X i.castSucc.succ y) y
      ‖z-(G.E true).chart.tip‖ < (G.E true).ρ ∧
      (G.E false).ρ < ‖z-(G.E false).chart.tip‖ ∧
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

  -- Recover the genuine model angle from the
  -- actual typed atlas label, not a new curve.

  have hPoints (y : ℝ) (hy : y ∈ Icc α β) :
      B20LowerObliquePoint G a b χ
        (cartPoint (X i.castSucc.succ y) y) := by

    let z := cartPoint (X i.castSucc.succ y) y

    obtain ⟨hIn,hOther,hSrc,hIm⟩ := hRegular y hy

    have hCarrier := hRows i y (hY y hy)

    rw [hLabel] at hCarrier

    change z ∈ d8InternalAiryUnitAxis
      (D true) (cauchyAiryLensDirection false)
      G.Q.C₁ (G.E true).ρ at hCarrier

    obtain ⟨⟨t,ht,htz⟩,_⟩ := hCarrier

    change
      (D true).Z
        (cauchyAiryLensDirection false*(t:ℂ)) = z
      at htz

    have htpos : 0 < t := by
      by_contra! hn
      have ht0 : t=0 := le_antisymm hn ht.1
      have he : z=cartPoint a b := by
        calc
          z = (D true).Z
              (cauchyAiryLensDirection false*(t:ℂ)) :=
            htz.symm
          _ = cartPoint a b := by
            rw [ht0,Complex.ofReal_zero,mul_zero,
              (D true).zero,hTip]
      apply hSrc
      rw [he]
      exact hTipSrc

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
        (G.F true z).arg = -(2*Real.pi/3) := by
      rw [hForward,airyDirection_mul_eq_lensRay,
        lensRay,Complex.arg_real_mul _ htpos,
        lensRayDir,lensRay_angle]
      simp only [Bool.false_eq_true,if_false]
      rw [Complex.exp_mul_I]
      apply Complex.arg_cos_add_sin_mul_I
      constructor <;> linarith only [Real.pi_pos]

    exact ⟨hIn,hOther,hSrc,hIm,hAngle⟩

  -- The checked B20 common germ supplies both banks.

  have hBanks : B19cCommonBanks H X i α β :=
    (firstMode_lowerOblique_analytic_and_banks
      G C c ell hq hd hu HS hI
      hTip hRad hTube hρR hρS hBranch).2
        n X i α β k hPoints

  -- Restrict the original sorted atlas jets
  -- to the compact trim.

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

  -- Exact reuse of B19c: no new integration
  -- or finite boundary summation proof.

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

#print axioms Nuttall.DeficitII.firstMode_lowerOblique_sorted_flux_zero
