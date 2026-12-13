import Nuttall.DeficitIIFirstModeReflectedUpperObliqueGerm
import Nuttall.DeficitIIFirstModeReflectedObliqueFlux
import Nuttall.DeficitIActualSortedStrictFaceAvoidsInternalOblique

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

set_option maxHeartbeats 3200000 in
set_option backward.isDefEq.respectTransparency false in
/-- Erase the final reflected oblique from one
    actual sorted trimmed physical band.

    B30 supplies the common analytic germ.
    Actual edge isolation supplies strict banks.
    B19c supplies the weighted flux cancellation.

    The literal seam value is never used. -/
theorem firstMode_reflected_negativeOblique_sorted_flux_zero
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
    (hTipL : (G.E false).chart.tip=cartPoint a (-b))
    (hRad : ∀ tip : Bool, (G.E tip).ρ=ε^8)
    (hTube : ε^8 ≤ r)
    (hρR : 2*ε^8 ≤ G.Q.R)
    (hρS : G.Q.U*(2*ε^8) ≤ G.Q.S)
    (hCut : G.Q.C₁*(G.E false).ρ ≤ G.Q.S)
    (hdhi : 0 < dhi false)
    (hC₁ : 2*dhi false ≤ G.Q.C₁)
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
      Sum.inr (some (Sum.inr (false,some false))))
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
    (hFib :
      ∀ z ∈ ⋃ j, d8AugmentedHeightParentCarrier
        G.E G.N G.R D G.Q.C₁ b χ j,
        z.im ∈ Ioo lo hi →
          ∃ e, z.re=X e z.im)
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

  let mid := i.castSucc.succ

  have hY (y : ℝ) (hy : y ∈ Icc α β) :
      y ∈ Ioo lo hi :=
    ⟨hα.trans_le hy.1,hy.2.trans_lt hβ⟩

  have hCont (e : Fin (n+2)) :
      ContinuousOn (X e) (Ioo lo hi) :=
    fun y hy =>
      (hJet e y hy).1.continuousAt.continuousWithinAt

  have hρ : 0 < ε^8 := by
    rw [←hRad false]
    exact (G.E false).ρ_pos

  have hRho : (G.E false).ρ ≤ G.Q.R := by
    rw [hRad false]
    linarith only [hρ,hρR]

  have hSpos : 0 < G.Q.S :=
    G.Q.t₀_pos.trans
      (G.Q.t₀_lt_t₁.trans G.Q.t₁_lt_S)

  -- B30 uses the same inverse functions directly.
  -- No dependent-center transport is needed.

  have hInv :=
    physicalEndpointInverse_reflection_on_common_ball
      (D true) (D false) hSpos hInvNear

  have hb := HS.graph.height_pos

  have hEnds : χ (-b)=a ∧ χ b=a :=
    ⟨HS.graph.left_end,HS.graph.right_end⟩

  have hTipKU : cartPoint a b ∈ curvedCut b χ := by
    refine ⟨?_,?_⟩
    · rw [cartPoint_im]
      exact ⟨by linarith only [hb],le_rfl⟩
    · simp [cartPoint_re,cartPoint_im,hEnds.2]

  have hTipKL : cartPoint a (-b) ∈ curvedCut b χ := by
    refine ⟨?_,?_⟩
    · rw [cartPoint_im]
      exact ⟨le_rfl,by linarith only [hb]⟩
    · simp [cartPoint_re,cartPoint_im,hEnds.1]

  have hTipSrc :
      cartPoint a (-b) ∈ range
        (physicalMomentPoint a b χ) := by
    rw [physicalMomentPoint_range_eq hEnds]
    exact Or.inl hTipKL

  have hCenter :
      conj (cartPoint a (-b))=cartPoint a b := by
    apply Complex.ext <;>
      simp [cartPoint_re,cartPoint_im,
        Complex.conj_re,Complex.conj_im]

  have hNorm (z : ℂ) :
      ‖conj z-cartPoint a b‖ =
        ‖z-cartPoint a (-b)‖ := by
    rw [←hCenter,←map_sub,Complex.norm_conj]

  have hDomain (z A : ℂ)
      (hA : A ∈ curvedCut b χ)
      (hz : ‖z-A‖ < ε^8) :
      z ∈ firstModeLogDomain d := by
    apply HS.tube_subset
    change infDist z (curvedCut b χ) < r
    have H := infDist_le_dist_of_mem (x:=z) hA
    rw [dist_eq_norm] at H
    exact (H.trans_lt hz).trans_le hTube

  -- Both charts use the same physical radius.

  have hAdmit
      {A : ℂ} {T T₁ T₂ Z Z₁ : ℂ → ℂ} {σ : ℝ}
      (C : Chart G.Q A T T₁ T₂ Z Z₁ σ)
      {z : ℂ} (hz : ‖z-A‖ < ε^8) :
      z ∈ ball A G.Q.R ∧
      T z ∈ ball (0:ℂ) G.Q.S := by

    have hzR : z ∈ ball A G.Q.R := by
      rw [mem_ball,dist_eq_norm]
      linarith only [hz,hρ,hρR]

    refine ⟨hzR,?_⟩

    rw [mem_ball,dist_zero_right]

    exact (C.forward_norm_le_dist_tip
      (ball_subset_closedBall hzR)).trans_lt
        ((mul_lt_mul_of_pos_left
          (show ‖z-A‖ < 2*ε^8 by
            linarith only [hz,hρ])
          G.Q.U_pos).trans_le hρS)

  have hBanks : B19cCommonBanks H X i α β := by

    intro y hy

    let w := cartPoint (X mid y) y

    obtain ⟨hIn,hSrc,hIm⟩ := hRegular y hy

    change w ∉ range (physicalMomentPoint a b χ) at hSrc

    have hDisk : ‖w-cartPoint a (-b)‖ < ε^8 := by
      simpa only [hTipL,hRad] using hIn

    have hDiskU : ‖conj w-cartPoint a b‖ < ε^8 := by
      rw [hNorm]
      exact hDisk

    obtain ⟨hw,hModel⟩ := hAdmit CL hDisk
    obtain ⟨hv,hModelU⟩ := hAdmit CU hDiskU

    have hCutU : conj w ∉ curvedCut b χ := by
      intro hz
      apply hSrc
      rw [physicalMomentPoint_range_eq hEnds]
      apply Or.inl
      change (conj w).im ∈ Icc (-b) b ∧
        (conj w).re=χ (conj w).im at hz
      rw [Complex.conj_im,Complex.conj_re] at hz
      have hyw : w.im ∈ Icc (-b) b :=
        ⟨by linarith only [hz.1.2],
         by linarith only [hz.1.1]⟩
      exact ⟨hyw,by simpa only [hEven _ hyw] using hz.2⟩

    -- Exact atlas label -> actual negative model ray.

    have hCarrier := hRow y (hY y hy)

    rw [hLabel] at hCarrier

    change w ∈ d8InternalAiryUnitAxis
      (D false) (cauchyAiryLensDirection false)
      G.Q.C₁ (G.E false).ρ at hCarrier

    obtain ⟨⟨t,ht,htw⟩,_⟩ := hCarrier

    change (D false).Z
      (cauchyAiryLensDirection false*(t:ℂ))=w at htw

    have htpos : 0 < t := by
      by_contra! hn
      have ht0 : t=0 := le_antisymm hn ht.1
      have he : w=cartPoint a (-b) := by
        calc
          w = (D false).Z
              (cauchyAiryLensDirection false*(t:ℂ)) :=
            htw.symm
          _ = cartPoint a (-b) := by
            rw [ht0,Complex.ofReal_zero,mul_zero,
              (D false).zero,hTipL]
      exact hSrc (he.symm ▸ hTipSrc)

    have htM :
        cauchyAiryLensDirection false*(t:ℂ) ∈
          closedBall (0:ℂ) G.Q.S := by
      rw [mem_closedBall,dist_zero_right,norm_mul,
        cauchyAiryLensDirection_unit,one_mul,
        Complex.norm_of_nonneg ht.1]
      exact ht.2.trans hCut

    have hForward :
        G.F false w =
          cauchyAiryLensDirection false*(t:ℂ) := by
      rw [←htw]
      exact CL.right _ htM

    have hAngle :
        (G.F false w).arg= -(2*Real.pi/3) := by
      rw [hForward,airyDirection_mul_eq_lensRay,
        lensRay,Complex.arg_real_mul _ htpos,
        lensRayDir,lensRay_angle]
      simp only [Bool.false_eq_true,if_false]
      rw [Complex.exp_mul_I]
      apply Complex.arg_cos_add_sin_mul_I
      constructor <;> linarith only [Real.pi_pos]

    -- B30: common germ, NOT literal seam continuity.

    obtain ⟨A,hA,hEq⟩ :=
      firstModeStoppedH_lower_negativeOblique_common_germ
        G CU CL hInv c ell hq hd hu HS hI hEven
        hv hModelU hCutU
        (hDomain (conj w) (cartPoint a b)
          hTipKU hDiskU)
        (hDomain w (cartPoint a (-b))
          hTipKL hDisk)
        hSrc hIm hIn hAngle hBranch

    have hy' : w.im ∈ Ioo lo hi := by
      rw [show w.im=y from cartPoint_im _ _]
      exact hY y hy

    have hw' : w.re=X mid w.im := by
      simp only [w,cartPoint_re,cartPoint_im]

    -- The forward-chart identity needed for
    -- isolation is DERIVED, not assumed.

    have hDiskN : ∀ᶠ z in 𝓝 w,
        ‖z-(G.E false).chart.tip‖ <
          (G.E false).ρ :=
      ((show Continuous (fun z : ℂ =>
        ‖z-(G.E false).chart.tip‖) by fun_prop).continuousAt.tendsto).eventually
          (Iio_mem_nhds hIn)

    have hGuard : ∀ᶠ z in 𝓝 w,
        z ∈ closedBall (G.E false).chart.tip
          (G.E false).ρ ∧
        G.F false z ∈ closedBall (0:ℂ) G.Q.S ∧
        G.F false z =
          Lc false (z-(G.E false).chart.tip) := by

      filter_upwards [hDiskN] with z hz

      have hzDisk : ‖z-cartPoint a (-b)‖ < ε^8 := by
        simpa only [hTipL,hRad] using hz

      obtain ⟨hzR,hzM⟩ := hAdmit CL hzDisk

      have hBack :
          (D false).Z (G.F false z)=z :=
        CL.left z (ball_subset_closedBall hzR)
          (ball_subset_closedBall hzM)

      have he :=
        ((D false).right (G.F false z)
          (ball_subset_closedBall hzM)).2

      rw [hBack] at he

      exact ⟨
        mem_closedBall.mpr
          (by simpa only [dist_eq_norm] using hz.le),
        ball_subset_closedBall hzM,
        he.symm⟩

    -- Keep physical WEST/EAST orientation.

    let side (west : Bool) : Set ℂ :=
      {z | if west then z.re<X mid z.im
        else X mid z.im<z.re}

    have hBank (west : Bool) :
        Tendsto H (𝓝[side west] w) (𝓝 (A w k)) := by

      have hOff : ∀ᶠ z in 𝓝[side west] w,
          (G.F false z).arg ≠ -(2*Real.pi/3) := by

        simpa only [side,Bool.false_eq_true,if_false] using
          actual_sorted_strict_face_eventually_avoids_chart_oblique
            G.E G.F G.N G.R D G.Q.C₁ b χ
            false false west X mid hy' hw'
            hCont hOrd hdhi hC₁ hRho hSpos.le
            hFib hGuard

      have hAgree :
          (fun z => A z k) =ᶠ[𝓝[side west] w] H := by

        filter_upwards [
          hOff,
          hEq.filter_mono
            (nhdsWithin_le_nhds (s:=side west))]
          with z hz he

        exact (congrFun (he hz) k).symm

      exact ((hA k).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds).congr' hAgree

    exact ⟨A w k,
      by simpa only [side,if_true] using hBank true,
      by simpa only [side,Bool.false_eq_true,if_false]
        using hBank false⟩

  -- Original physical jets on the compact trim.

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

  -- Exact B19c reuse: same pole, same band,
  -- same orientation and same completed faces.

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
