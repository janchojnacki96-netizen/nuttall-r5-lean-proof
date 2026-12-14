import Nuttall.DeficitIIFirstModeUpperVerticalNodeFlux
import Nuttall.DeficitIActualStoppedHGrowingPhysicalHeightAtlases
import Nuttall.DeficitIActualStoppedHCircleHorizontalCap
import Nuttall.DeficitIActualStoppedAtlasNativeCircleAndRayRows

namespace Nuttall.DeficitII

open Complex Set Filter Metric MeasureTheory
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.LowerEndpointGraph
open Nuttall.DeficitI.LensCommonCollar

open scoped Topology Interval

noncomputable section

set_option autoImplicit false

set_option maxHeartbeats 2600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Actual shrinking horizontal cap between
    the upper short old vertical and its
    adjacent right circle row.

    The height is the ORIGINAL atlas trim.
    No new angular parametrization is introduced.

    The original source is excluded a.e.,
    not pointwise at the rail endpoint. -/
theorem firstMode_upper_vertical_node_atlas_cap
    (G : D10ActualStoppedContour)
    {q p : ℕ}
    {a b u h R lam d ε T : ℝ}
    (χ : ℝ → ℝ)
    (c : Fin p → ℂ)
    {n : ℕ} (Y : Fin (n+2) → ℝ)
    {carrier : Set ℂ}
    (P : D8StoppedSquareBandCoordinates
      G.E G.N G.R Y T carrier)
    (hY : StrictMono Y)
    (i : Fin (n+1))
    (iv ic : Fin (P.m i))
    (hAdjacent : ic.val=iv.val+1)
    (src : D8StoppedArcIndex G.E G.N G.R)
    (arc : Fin 24)
    (hParent :
      src.1=Sum.inl (true,Sum.inl arc))
    (hLabelV :
      P.label i iv=Sum.inr (some (Sum.inl true)))
    (hLabelC : P.label i ic=Sum.inl src)
    (hTip : (G.E true).chart.tip=cartPoint a b)
    (hRad : (G.E true).ρ=ε^8)
    (hOut : (G.E true).o=I)
    (hEvent : Y i.succ=((G.E true).outRay 0).im)
    (hRail : ∀ y∈Ioo (Y i.castSucc) (Y i.succ),
      cartPoint (P.X i iv.castSucc.succ y) y∈
        actualOriginalVerticalDiskPiece G.E true)
    (hCircle : ∀ y∈Ioo (Y i.castSucc) (Y i.succ),
      cartPoint (P.X i ic.castSucc.succ y) y∈
        (CauchyPhysicalNativeCells.physicalSource
          (d8StoppedArcParents G.E G.N G.R)
          src).closedSource)
    (pole : ℂ)
    (hPole : (G.E true).outRay 0≠pole) :

    let w₀ := (G.E true).outRay 0
    let y := fun δ : ℝ => Y i.succ-δ
    let xL := fun δ => P.X i iv.castSucc.succ (y δ)
    let xR := fun δ => P.X i ic.castSucc.succ (y δ)

    let H := firstModeStoppedH
      G q p a b u h R lam d ε (ε^8) χ c
      (upperVerticalGConstant a u h R lam ε)

    -- Exact ambient-envelope output of B72.
    (∃ M : ℝ, 0≤M ∧
      ∀ᶠ z in 𝓝 w₀,
        z∉range (physicalMomentPoint a b χ) →
        ∀ k : Fin 2, ‖(H z).ofLp k‖≤M) →

    Tendsto xL (𝓝[>] (0:ℝ)) (𝓝 w₀.re) ∧
    Tendsto xR (𝓝[>] (0:ℝ)) (𝓝 w₀.re) ∧

    (∀ δ : ℝ, ∀ᵐ x : ℝ ∂volume,
      (x:ℂ)+(y δ:ℂ)*I∉
        range (physicalMomentPoint a b χ)) ∧

    (∀ k : Fin 2,
      Tendsto
        (fun δ : ℝ => graphHorizontal
          (fun z => (H z).ofLp k/(z-pole))
          (y δ) (xL δ) (xR δ))
        (𝓝[>] (0:ℝ)) (𝓝 0)) := by

  classical
  intro w₀ y xL xR H hEnvelope

  obtain ⟨M,hM,hBound⟩ := hEnvelope

  have hρ : 0<ε^8 := by
    rw [←hRad]
    exact (G.E true).ρ_pos

  have hw₀ : w₀=cartPoint a (b+ε^8) := by
    change (G.E true).outRay 0=_
    unfold CauchyLensEndpointAssemblyData.outRay
      cauchyCircleOutRay
    rw [hTip,hRad,hOut]
    simp [cartPoint] <;> push_cast <;> ring

  have hwRe : w₀.re=a := by
    rw [hw₀,cartPoint_re]

  have hTop : Y i.succ=b+ε^8 := by
    rw [hEvent]
    change w₀.im=b+ε^8
    rw [hw₀,cartPoint_im]

  have hGap : Y i.castSucc<Y i.succ :=
    hY (by change i.val<i.val+1; omega)

  have hZero : Tendsto (fun δ : ℝ => δ)
      (𝓝[>] (0:ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds

  have hPos :
      ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ), 0<δ :=
    self_mem_nhdsWithin

  have hBand : ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ),
      y δ∈Ioo (Y i.castSucc) (Y i.succ) := by

    filter_upwards [
      hPos,
      hZero.eventually
        (Iio_mem_nhds (sub_pos.mpr hGap))]
      with δ hp hg

    change Y i.castSucc<Y i.succ-δ ∧
      Y i.succ-δ<Y i.succ

    constructor <;> linarith only [hp,hg]

  -- Exact physical vertical rail.

  have hRailCoord (t : ℝ)
      (ht : t∈Ioo (Y i.castSucc) (Y i.succ)) :
      P.X i iv.castSucc.succ t=a := by

    obtain ⟨s,hs,he⟩ := hRail t ht

    have hr := congrArg Complex.re he

    simpa [hTip,hOut,Complex.add_re,
      Complex.mul_re,cartPoint_re] using hr.symm

  have hL :
      Tendsto xL (𝓝[>] (0:ℝ)) (𝓝 w₀.re) := by

    rw [hwRe]

    apply tendsto_const_nhds.congr'

    filter_upwards [hBand] with δ hδ

    exact (hRailCoord (y δ) hδ).symm

  -- Exact sphere membership from the native
  -- dependent source index, not a new curve.

  have hSphere :=
    actual_stopped_atlas_native_circle_row_sphere
      G.E G.N G.R src true arc hParent
      (P.X i ic.castSucc.succ) hCircle

  have hSquare : ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ),
      (xR δ-a)^2=2*ε^8*δ-δ^2 := by

    filter_upwards [hBand] with δ hδ

    have hs := congrArg (fun v : ℝ => v^2)
      (hSphere (y δ) hδ)

    simp only [hTip,hRad,Complex.sq_norm,
      Complex.normSq_apply,Complex.sub_re,
      Complex.sub_im,cartPoint_re,cartPoint_im]
      at hs

    change (xR δ-a)*(xR δ-a)+
      (y δ-b)*(y δ-b)=(ε^8)^2 at hs

    have hy : y δ-b=ε^8-δ := by
      dsimp only [y]
      rw [hTop]
      ring

    rw [hy] at hs
    nlinarith only [hs]

  -- The horizontal width tends to zero,
  -- including at the horizontal tangency.

  have hR :
      Tendsto xR (𝓝[>] (0:ℝ)) (𝓝 w₀.re) := by

    rw [hwRe]
    apply Metric.tendsto_nhds.mpr
    intro e he

    have hp : 0<2*ε^8 := by positivity

    have he₂ : 0<e^2 := by positivity

    filter_upwards [
      hSquare,
      hZero.eventually
        (Iio_mem_nhds (div_pos he₂ hp))]
      with δ hs hd

    rw [Real.dist_eq]

    by_contra! hn

    have hh : e^2≤(xR δ-a)^2 := by
      simpa only [sq_abs] using
        pow_le_pow_left₀ he.le hn 2

    have hm := (lt_div_iff₀ hp).mp hd

    linarith only [hh,hs,hm,sq_nonneg δ]

  have hy : Tendsto y (𝓝[>] (0:ℝ)) (𝓝 w₀.im) := by

    simpa only [y,hEvent,sub_zero] using
      (tendsto_const_nhds.sub hZero :
        Tendsto
          (fun δ : ℝ => Y i.succ-δ)
          (𝓝[>] (0:ℝ)) (𝓝 (Y i.succ-0)))

  -- Part I: every horizontal original-source
  -- fibre is a null set.

  have hOff (δ : ℝ) :
      ∀ᵐ x : ℝ ∂volume,
        (x:ℂ)+(y δ:ℂ)*I∉
          range (physicalMomentPoint a b χ) :=
    physical_horizontal_ae_off_original_source
      a b (y δ) χ

  refine ⟨hL,hR,hOff,?_⟩
  intro k

  -- Pole separation in a common neighborhood.

  let d₀ := ‖w₀-pole‖/2

  have hd₀ : 0<d₀ :=
    half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hPole))

  have hSep : ∀ᶠ z in 𝓝 w₀, d₀≤‖z-pole‖ := by

    have hc : ContinuousAt
        (fun z : ℂ => ‖z-pole‖) w₀ :=
      (continuous_id.sub continuous_const).norm.continuousAt

    exact (hc.tendsto.eventually
      (Ioi_mem_nhds
        (half_lt_self
          (norm_pos_iff.mpr
            (sub_ne_zero.mpr hPole))))).mono
      (fun _ hz => hz.le)

  obtain ⟨e,he,hBox⟩ :=
    Metric.eventually_nhds_iff_ball.mp
      (hBound.and hSep)

  have hNearL := hL.eventually
    (Ioo_mem_nhds
      (show w₀.re-e/3<w₀.re by linarith)
      (show w₀.re<w₀.re+e/3 by linarith))

  have hNearR := hR.eventually
    (Ioo_mem_nhds
      (show w₀.re-e/3<w₀.re by linarith)
      (show w₀.re<w₀.re+e/3 by linarith))

  have hNearY := hy.eventually
    (Ioo_mem_nhds
      (show w₀.im-e/3<w₀.im by linarith)
      (show w₀.im<w₀.im+e/3 by linarith))

  have hFit : ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ),
      ∀ x∈uIoc (xL δ) (xR δ),
        (x:ℂ)+(y δ:ℂ)*I∈ball w₀ e := by

    filter_upwards [hNearL,hNearR,hNearY]
      with δ hl hr ht

    intro x hx

    have hx' := uIcc_subset_Icc
      (Ioo_subset_Icc_self hl)
      (Ioo_subset_Icc_self hr)
      (uIoc_subset_uIcc hx)

    have hRe : |x-w₀.re|≤e/3 :=
      abs_le.mpr
        ⟨by linarith only [hx'.1],
         by linarith only [hx'.2]⟩

    have hIm : |y δ-w₀.im|≤e/3 :=
      abs_le.mpr
        ⟨by linarith only [ht.1],
         by linarith only [ht.2]⟩

    have hEq :
        (x:ℂ)+(y δ:ℂ)*I-w₀ =
          ((x-w₀.re:ℝ):ℂ)+
          ((y δ-w₀.im:ℝ):ℂ)*I := by

      push_cast
      linear_combination Complex.re_add_im w₀

    rw [mem_ball,dist_eq_norm,hEq]

    apply (norm_add_le _ _).trans_lt

    simpa only [Complex.norm_real,Real.norm_eq_abs,
      norm_mul,Complex.norm_I,mul_one] using
      (show |x-w₀.re|+|y δ-w₀.im|<e by
        linarith only [hRe,hIm,he])

  -- The AE version is essential:
  -- one cap endpoint lies on the old source.

  have hFlux : ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ),
      ‖graphHorizontal
        (fun z => (H z).ofLp k/(z-pole))
        (y δ) (xL δ) (xR δ)‖
          ≤(M/d₀)*|xR δ-xL δ| := by

    filter_upwards [hFit] with δ hδ

    unfold graphHorizontal

    apply intervalIntegral.norm_integral_le_of_norm_le_const_ae

    filter_upwards [hOff δ]
      with x hx hMem

    obtain ⟨hB,hDen⟩ :=
      hBox ((x:ℂ)+(y δ:ℂ)*I) (hδ x hMem)

    rw [norm_div]

    exact
      (div_le_div_of_nonneg_right
        (hB hx k) (norm_nonneg _)).trans
        (div_le_div_of_nonneg_left hM hd₀ hDen)

  have hWidth :
      Tendsto
        (fun δ => (M/d₀)*|xR δ-xL δ|)
        (𝓝[>] (0:ℝ)) (𝓝 (0:ℝ)) := by

    simpa only [sub_self,abs_zero,mul_zero] using
      tendsto_const_nhds.mul (hR.sub hL).abs

  apply Metric.tendsto_nhds.mpr
  intro e' he'

  filter_upwards [
    hFlux,
    hWidth.eventually (Iio_mem_nhds he')]
    with δ hδ hw

  rw [dist_zero_right]

  exact hδ.trans_lt hw

end
end Nuttall.DeficitII
