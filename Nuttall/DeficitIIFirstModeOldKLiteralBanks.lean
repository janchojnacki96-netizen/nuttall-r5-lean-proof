import Nuttall.DeficitIIFirstModeD10
import Nuttall.DeficitID10ActualWronskianPhysicalBandsOfRadius
import Nuttall.DeficitIIFirstModeAnalytic
import Nuttall.DeficitIPhysicalY2RegularCutDetourLocalContinuity
import Nuttall.DeficitIActualKOrdinaryLiteralY2
import Nuttall.DeficitISzegoActualKBankTraces
import Nuttall.DeficitIActualKSortedStrictSideFilters
import Nuttall.DeficitIActualAugmentedOrderedHeightBand
import Mathlib.Analysis.Analytic.Polynomial

namespace Nuttall.DeficitII

open Complex Set Filter Metric MeasureTheory
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.HomogeneousRow
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.CurvedQuarterRoot
open Nuttall.DeficitI.LowerEndpointGraph
open Nuttall.DeficitI.SzegoLocalTubeBound
open Nuttall.DeficitI.SzegoRegularizedTrace
open Nuttall.DeficitI.SzegoInfinity

open scoped Topology Interval Matrix

noncomputable section

set_option autoImplicit false

set_option maxHeartbeats 3200000 in
set_option backward.isDefEq.respectTransparency false in
/-- Literal first-mode Y2 banks on regular old K.

    The detour is chosen inside the actual
    principal slit plane, not the old positive
    real-part Mellin domain.

    The signed jump is WEST minus EAST = P*omega. -/
theorem firstModeY₂_regular_K_ordinary_banks
    {q p : ℕ}
    {a b d ε y : ℝ}
    {χ χ₂ : ℝ → ℝ}
    (c : Fin p → ℂ)
    (hd : 0 < d)
    (hy : y ∈ Ioo (-b) b)
    (hχ : ContinuousOn χ (Icc (-b) b))
    (hEnds : χ (-b)=a ∧ χ b=a)
    (hDX : ∀ t ∈ Ioo (-b) b,
      HasDerivAt χ (deriv χ t) t)
    (hDC : ContinuousOn (deriv χ) (Ioo (-b) b))
    (hD₂ : ∀ t ∈ Ioo (-b) b,
      HasDerivAt (deriv χ) (χ₂ t) t)
    (hI : Integrable
      (firstModeSourceDensity q p a b d ε χ c))
    (hkSlit : cartPoint (χ y) y ∈ slitPlane) :

    let k := cartPoint (χ y) y

    let Y₂ := firstModeY₂ q p a b d ε χ c

    let ω := firstModeWeight q d ε

    let P := kernelPolynomial c

    ∃ Yp : ℂ,
      Tendsto Y₂
        (𝓝[betweenCuts a b χ] k) (𝓝 Yp) ∧

      Tendsto Y₂
        (𝓝[rightPatch a b χ] k)
        (𝓝 (Yp-P.eval k*ω k)) := by

  intro k Y₂ ω P

  -- A signed analytic neighborhood of the
  -- actual source point.

  obtain ⟨r,hr,hBall⟩ :=
    Metric.eventually_nhds_iff_ball.mp
      (Complex.isOpen_slitPlane.mem_nhds hkSlit)

  let δ := r/4

  have hδ : 0 < δ := by
    dsimp only [δ]
    positivity

  have hχy : ContinuousAt χ y :=
    (hχ y (Ioo_subset_Icc_self hy)).continuousAt
      (Icc_mem_nhds hy.1 hy.2)

  have hNear :
      ∀ᶠ t in 𝓝 y, |χ t-χ y| < δ/4 := by

    have hc :
        ContinuousAt (fun t => |χ t-χ y|) y :=
      (hχy.sub continuousAt_const).abs

    have ht :
        Tendsto (fun t => |χ t-χ y|)
          (𝓝 y) (𝓝 (0:ℝ)) := by
      simpa only [sub_self,abs_zero] using hc.tendsto

    exact ht.eventually
      (Iio_mem_nhds
        (show 0 < δ/4 by positivity))

  obtain ⟨s,hs,hSmall⟩ :=
    Metric.eventually_nhds_iff_ball.mp hNear

  let η₀ := min (min (y+b) (b-y)/2) δ
  let η := min η₀ (s/2)

  have hη₀ : 0 < η₀ := by
    dsimp only [η₀]
    exact lt_min
      (div_pos
        (lt_min (by linarith only [hy.1])
          (by linarith only [hy.2]))
        (by norm_num))
      hδ

  have hη : 0 < η :=
    lt_min hη₀ (by positivity)

  have hηL : η ≤ (y+b)/2 := calc
    η ≤ η₀ := min_le_left _ _
    _ ≤ min (y+b) (b-y)/2 := min_le_left _ _
    _ ≤ (y+b)/2 :=
      div_le_div_of_nonneg_right
        (min_le_left _ _) (by norm_num)

  have hηR : η ≤ (b-y)/2 := calc
    η ≤ η₀ := min_le_left _ _
    _ ≤ min (y+b) (b-y)/2 := min_le_left _ _
    _ ≤ (b-y)/2 :=
      div_le_div_of_nonneg_right
        (min_le_right _ _) (by norm_num)

  have hηδ : η ≤ δ :=
    (min_le_left _ _).trans (min_le_right _ _)

  have hLower : -b < y-η := by
    linarith only [hηL,hy.1]

  have hUpper : y+η < b := by
    linarith only [hηR,hy.2]

  have hInterior :
      Icc (y-η) (y+η) ⊆ Ioo (-b) b :=
    fun t ht =>
      ⟨hLower.trans_le ht.1,
        ht.2.trans_lt hUpper⟩

  have hSmall' :
      ∀ t ∈ Icc (y-η) (y+η),
        |χ t-χ y| < δ/4 := by

    intro t ht
    apply hSmall t

    rw [Metric.mem_ball,Real.dist_eq]

    have hdist : |t-y| ≤ η :=
      abs_le.mpr
        ⟨by linarith only [ht.1],
         by linarith only [ht.2]⟩

    exact hdist.trans_lt
      ((min_le_right η₀ (s/2)).trans_lt
        (by linarith only [hs]))

  -- The entire small detour face is contained
  -- in the same analytic slit domain.

  have hFace :
      {z : ℂ |
        z.im ∈ Icc (y-η) (y+η) ∧
        z.re ∈ Icc (χ z.im) (χ z.im+δ)}
        ⊆ slitPlane := by

    intro z hz

    apply hBall z

    rw [Metric.mem_ball,dist_eq_norm]

    have hdev := abs_lt.mp (hSmall' _ hz.1)

    have hre :
        |z.re-χ y| < δ+δ/4 := by
      apply abs_lt.mpr
      constructor
      · linarith only [hz.2.1,hdev.1,hδ]
      · linarith only [hz.2.2,hdev.2]

    have him : |z.im-y| ≤ δ := by
      apply abs_le.mpr
      constructor <;>
        linarith only [hz.1.1,hz.1.2,hηδ]

    have hn :=
      Complex.norm_le_abs_re_add_abs_im (z-k)

    rw [Complex.sub_re,Complex.sub_im,
      show k.re=χ y from cartPoint_re _ _,
      show k.im=y from cartPoint_im _ _] at hn

    dsimp only [δ] at hre him

    linarith only [hn,hre,him,hr]

  -- Analyticity of the literal FIRST weight.
  -- No Dirichlet series or positive-a guard.

  have hF :
      AnalyticOnNhd ℂ
        (fun z => P.eval z*ω z) slitPlane := by

    intro z hz

    have hP :
        AnalyticAt ℂ (fun w => P.eval w) z :=
      (AnalyticOnNhd.eval_polynomial (𝕜:=ℂ) P)
        z (Set.mem_univ z)

    exact hP.mul
      (firstModeWeight_analyticOnNhd_slitPlane
        hd q ε z hz)

  -- Existing three-edge analytic detour.

  obtain ⟨V,hV,hVk,hT⟩ :=
    physical_regular_cut_detour_analytic_of_local_continuity
      hη hδ
      (hχ.mono
        (hInterior.trans Ioo_subset_Icc_self))
      (hDC.mono hInterior)
      hSmall' hF.continuousOn hFace

  obtain ⟨v,hv,hvBall⟩ :=
    Metric.eventually_nhds_iff_ball.mp
      (physicalY2_regular_cut_detour_clearance
        hη hδ hSmall')

  let U := V ∩ slitPlane ∩ ball k v

  have hU : IsOpen U :=
    (hV.inter Complex.isOpen_slitPlane).inter
      isOpen_ball

  have hkU : k ∈ U :=
    ⟨⟨hVk,hkSlit⟩,mem_ball_self hv⟩

  have hUSlit : U ⊆ slitPlane :=
    fun _ hz => hz.1.2

  have hUV : U ⊆ V :=
    fun _ hz => hz.1.1

  have hBand :
      U ⊆ {w : ℂ |
        |w.im-y| < η/2 ∧ w.re < χ w.im+δ} := by

    intro w hw

    have hh := hvBall w hw.2

    exact ⟨hh.1,hh.2.1⟩

  let l := y-η
  let r₁ := y+η
  let Q := fun t => χ t+δ

  let K := fun (w z : ℂ) =>
    P.eval z*ω z/(z-w)

  let N := (2*(Real.pi:ℂ)*I)⁻¹

  let T := fun w : ℂ => N*(
    graphHorizontal (K w) l (χ l) (Q l) -
    graphHorizontal (K w) r₁ (χ r₁) (Q r₁) +
    graphUpward (K w) l r₁ Q (deriv χ))

  let C := fun w : ℂ => N*(
    ∫ t in (Ioc l r₁)ᶜ,
      physicalMomentDensity a b χ (deriv χ)
        P ω t/(physicalMomentPoint a b χ t-w))

  let E := fun w => T w+C w

  have hg :
      Integrable
        (physicalMomentDensity
          a b χ (deriv χ) P ω) :=
    hI

  have hT' : AnalyticOnNhd ℂ T U :=
    hT.mono hUV

  obtain ⟨hE,hEm,hYa,hYb⟩ :=
    physicalY2_regular_cut_full_bank_extensions
      hη hδ hLower hUpper hχ hEnds
      (fun t ht => hDX t (hInterior ht))
      (hDC.mono hInterior)
      (fun t ht =>
        hD₂ t (hInterior (Ioo_subset_Icc_self ht)))
      Complex.isOpen_slitPlane hUSlit hBand
      hF hFace hg hT'

  have hReorder :
      (fun w => (T w-P.eval w*ω w)+C w) =
        fun w => E w-P.eval w*ω w := by

    funext w
    unfold E
    ring

  have hEm' :
      AnalyticOnNhd ℂ
        (fun w => E w-P.eval w*ω w) U := by

    change AnalyticOnNhd ℂ
      (fun w => (T w-P.eval w*ω w)+C w) U
      at hEm

    rwa [hReorder] at hEm

  have hZ :
      AnalyticOnNhd ℂ (fun _ : ℂ => (0:ℂ)) U :=
    fun _ _ => analyticAt_const

  -- Genuine ordinary filters, excluding the
  -- ENTIRE original physical source.

  have hBanks :=
    actual_K_ordinary_literal_Y2_of_full_extensions
      (E:=E) (C:=fun _ => 0)
      hEnds hU hkU hE hEm' hZ

      (fun w hw hW hOff => by
        simpa only [E,add_zero]
          using hYa w hw hW hOff)

      (fun w hw hW hOff => by
        have hh := hYb w hw hW hOff
        change _=(T w-P.eval w*ω w)+C w at hh
        rw [show (T w-P.eval w*ω w)+C w =
          E w-P.eval w*ω w from
            congrFun hReorder w] at hh
        simpa only [add_zero] using hh)

  have hLiteral :
      Y₂ = fun w : ℂ =>
        (2*(Real.pi:ℂ)*I)⁻¹ *
          (∫ t,
            physicalMomentDensity a b χ (deriv χ)
              P ω t/(physicalMomentPoint a b χ t-w)) := by

    funext w

    simp [Y₂,firstModeY₂,
      firstModeSourceDensity,P,ω,
      cauchySourceTransform,cauchyArcCauchyScale,
      one_div]

  refine ⟨E k,?_⟩

  rw [hLiteral]

  simpa only [add_zero] using hBanks

set_option maxHeartbeats 1800000 in
set_option backward.isDefEq.respectTransparency false in
/-- Literal Y2 and Szego receipts on the SAME
    actual sorted old-K edge.

    Neither a neighboring face completion
    nor continuity of H across K is assumed. -/
theorem firstMode_oldK_sorted_literal_banks
    (G : D10ActualStoppedContour)
    {q p : ℕ}
    {a b d ε Xr L η B K : ℝ}
    {χ χ₂ : ℝ → ℝ} {U V W : Set ℂ}
    {Lc : Bool → ℂ → ℂ}
    {dlo dhi : Bool → ℝ}
    (D : ∀ tip,
      PhysicalEndpointInverseCertificate
        (G.E tip).chart.tip (Lc tip)
        G.Q.R G.Q.S
        (dlo tip) (dhi tip) G.Q.K)
    (c : Fin p → ℂ)
    (hd : 0 < d)
    (HS : SzegoLocalTubeData
      a b Xr L η B K χ (deriv χ)
      (firstModeLog d) U
      (firstModeLogDomain d) W)
    (hI : Integrable
      (firstModeSourceDensity q p a b d ε χ c))
    (hDX : ∀ t ∈ Ioo (-b) b,
      HasDerivAt χ (deriv χ t) t)
    (hDC : ContinuousOn (deriv χ) (Ioo (-b) b))
    (hD₂ : ∀ t ∈ Ioo (-b) b,
      HasDerivAt (deriv χ) (χ₂ t) t)
    {n : ℕ}
    (X : Fin (n+2) → ℝ → ℝ)
    (label : Fin n →
      D8AugmentedHeightParent G.E G.N G.R)
    (i : Fin n)
    (hLabel : label i=Sum.inr none)
    {lo hi α β : ℝ}
    (hα : lo < α)
    (hβ : β < hi)
    (hRow : ∀ y ∈ Ioo lo hi,
      cartPoint (X i.castSucc.succ y) y ∈
        d8AugmentedHeightParentCarrier
          G.E G.N G.R D G.Q.C₁ b χ (label i))
    (hEndsY : ∀ y ∈ Icc α β,
      y ≠ -b ∧ y ≠ b) :

    let Y₂ := firstModeY₂ q p a b d ε χ c

    let ω := firstModeWeight q d ε

    let Dz := szegoFunction a b χ (deriv χ)
      (firstModeLog d)

    ∀ y ∈ Icc α β,

      let w := cartPoint (X i.castSucc.succ y) y

      let west :=
        𝓝[{z : ℂ | z.re<X i.castSucc.succ z.im}] w

      let east :=
        𝓝[{z : ℂ | X i.castSucc.succ z.im<z.re}] w

      ∃ Yp Dp Dm : ℂ,

        Tendsto Y₂ west (𝓝 Yp) ∧

        Tendsto Y₂ east
          (𝓝 (Yp-(kernelPolynomial c).eval w*ω w)) ∧

        Tendsto Dz west (𝓝 Dp) ∧

        Tendsto Dz east (𝓝 Dm) ∧

        Dp ≠ 0 ∧ Dm ≠ 0 ∧

        Dp*Dm=firstModePrefactor d w := by

  classical
  intro Y₂ ω Dz y hy w west east

  let mid := i.castSucc.succ

  have hY (t : ℝ) (ht : t ∈ Icc α β) :
      t ∈ Ioo lo hi :=
    ⟨hα.trans_le ht.1,ht.2.trans_lt hβ⟩

  -- The actual typed old-K row gives the
  -- literal graph, not merely a nearby graph.

  have hGraph (t : ℝ) (ht : t ∈ Ioo lo hi) :
      t ∈ Icc (-b) b ∧ X mid t=χ t := by

    have hh := hRow t ht

    rw [hLabel] at hh

    change cartPoint (X mid t) t ∈
      curvedCut b χ at hh

    simpa only [curvedCut,mem_setOf_eq,
      cartPoint_im,cartPoint_re] using hh

  have hyI : y ∈ Ioo (-b) b :=
    ⟨lt_of_le_of_ne
      (hGraph y (hY y hy)).1.1
      (hEndsY y hy).1.symm,

     lt_of_le_of_ne
      (hGraph y (hY y hy)).1.2
      (hEndsY y hy).2⟩

  have hx : X mid y=χ y :=
    (hGraph y (hY y hy)).2

  have hNear : X mid =ᶠ[𝓝 y] χ := by

    filter_upwards [
      Ioo_mem_nhds (hY y hy).1 (hY y hy).2]
      with t ht

    exact (hGraph t ht).2

  have hRight : a<χ y :=
    (HS.graph.graph_value y hyI).1

  let k := cartPoint (χ y) y

  have hw : w=k := by
    change cartPoint (X mid y) y =
      cartPoint (χ y) y
    rw [hx]

  have hkK : k ∈ curvedCut b χ := by
    change k.im ∈ Icc (-b) b ∧ k.re=χ k.im
    rw [show k.im=y from cartPoint_im _ _,
        show k.re=χ y from cartPoint_re _ _]
    exact ⟨Ioo_subset_Icc_self hyI,rfl⟩

  have hkLog : k ∈ firstModeLogDomain d :=
    HS.tube_subset (HS.cut_subset hkK)

  have hkSlit : k ∈ slitPlane :=
    hkLog.1

  -- Literal signed Y2 jump from the first lemma.

  obtain ⟨Yp,hYP,hYM⟩ :=
    firstModeY₂_regular_K_ordinary_banks
      (q:=q) (ε:=ε) c hd hyI
      HS.graph.graph_cont
      ⟨HS.graph.left_end,HS.graph.right_end⟩
      hDX hDC hD₂ hI hkSlit

  -- The existing general Szego theorem is
  -- instantiated with firstModeLog, not weightLog.

  let T₀ := BranchCompatibility.stripRoot a b k

  let H₀ := szegoH a b χ (deriv χ)
    (firstModeLog d) k

  let Dp := Complex.exp
    (firstModeLog d k/2+(-T₀)*H₀)

  let Dm := Complex.exp
    (firstModeLog d k/2+T₀*H₀)

  obtain ⟨hDP,hDM,hProd⟩ :=
    actual_localTube_szego_K_bank_traces HS hyI

  have hDP' :
      Tendsto Dz
        (𝓝[betweenCuts a b χ] k) (𝓝 Dp) :=
    hDP

  have hDM' :
      Tendsto Dz
        (𝓝[rightPatch a b χ] k) (𝓝 Dm) :=
    hDM

  have hProd' : Dp*Dm=firstModePrefactor d k := by

    change Dp*Dm=Complex.exp (firstModeLog d k)
      at hProd

    exact hProd.trans (exp_firstModeLog hkLog)

  -- Genuine sorted ordinary filters refine
  -- the appropriate physical K banks.

  obtain ⟨hWest,hEast⟩ :=
    actual_K_sorted_strict_side_filters
      (X:=X mid)
      (Swest:={z : ℂ | z.re<X mid z.im})
      (Seast:={z : ℂ | X mid z.im<z.re})
      hyI hRight hNear
      (fun _ hz => hz)
      (fun _ hz => hz)

  have hWest' :
      west ≤ 𝓝[betweenCuts a b χ] k := by

    change 𝓝[{z : ℂ | z.re<X mid z.im}] w ≤ _
    rw [hw]
    exact hWest

  have hEast' :
      east ≤ 𝓝[rightPatch a b χ] k := by

    change 𝓝[{z : ℂ | X mid z.im<z.re}] w ≤ _
    rw [hw]
    exact hEast

  refine ⟨Yp,Dp,Dm,?_,?_,?_,?_,?_,?_,?_⟩

  · exact hYP.mono_left hWest'

  · rw [hw]
    exact hYM.mono_left hEast'

  · exact hDP'.mono_left hWest'

  · exact hDM'.mono_left hEast'

  · exact Complex.exp_ne_zero _

  · exact Complex.exp_ne_zero _

  · rw [hw]
    exact hProd'

end
end Nuttall.DeficitII
