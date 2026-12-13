import Nuttall.DeficitIIFirstModeStoppedRow
import Nuttall.DeficitIIFirstModeSignedKCoreGauge
import Nuttall.DeficitIPhysicalY2RegularVerticalTraces
import Nuttall.DeficitIPhysicalCurvedGOffCut
import Nuttall.DeficitIActualStoppedHOldSourceSortedBankBundle
import Nuttall.DeficitIActualAugmentedOrderedHeightBand
import Mathlib.Analysis.Analytic.Polynomial

namespace Nuttall.DeficitII

open Complex Set Filter Metric MeasureTheory
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.HomogeneousRow
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.LowerEndpointGraph
open Nuttall.DeficitI.PhysicalPhaseAdapter
open Nuttall.DeficitI.JumpAlgebra
open Nuttall.DeficitI.SzegoLocalTubeBound

open scoped Topology Interval Matrix

noncomputable section

set_option autoImplicit false

set_option maxHeartbeats 2600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Both literal vertical source banks.

    The same upward physical source is used
    for both tips. No coefficient reflection
    or positive-real-part guard is needed. -/
theorem firstMode_vertical_Y₂_ordinary_banks
    {q p : ℕ} {a b d ε t : ℝ}
    {χ : ℝ → ℝ}
    (c : Fin p → ℂ)
    (tip : Bool)
    (hb : 0<b)
    (hd : 0<d)
    (ht : 0<t)
    (hχ : ContinuousOn χ (Icc (-b) b))
    (hEnds : χ (-b)=a ∧ χ b=a)
    (hI : Integrable
      (firstModeSourceDensity q p a b d ε χ c)) :

    let y := if tip then b+t else -b-t
    let k := cartPoint a y
    let Y₂ := firstModeY₂ q p a b d ε χ c
    let ω := firstModeWeight q d ε

    ∃ Yp Ym : ℂ,

      Tendsto Y₂ (𝓝[{z : ℂ | z.re<a}] k) (𝓝 Yp) ∧

      Tendsto Y₂ (𝓝[{z : ℂ | a<z.re}] k) (𝓝 Ym) ∧

      Yp-Ym=(kernelPolynomial c).eval k*ω k := by

  classical
  intro y k Y₂ ω

  let η := t/2
  let δ : ℝ := 1
  let P := kernelPolynomial c
  let F := fun z : ℂ => P.eval z*ω z

  have hη : 0<η := by
    dsimp only [η]
    linarith

  have hδ : 0<δ := by
    norm_num [δ]

  have hHeight :
      b<y-η ∨ y+η< -b := by
    cases tip
    · right
      simp only [y,η,Bool.false_eq_true,if_false]
      linarith only [ht]
    · left
      simp only [y,η,if_true]
      linarith only [ht]

  have hNoMiddle (s : ℝ)
      (hs : s∈Icc (y-η) (y+η)) :
      s∉Icc (-b) b := by
    intro hm
    rcases hHeight with h | h
    · linarith only [h,hs.1,hm.2]
    · linarith only [h,hs.2,hm.1]

  -- Entire detour lies in the slit plane:
  -- the imaginary coordinate stays nonzero.

  have hBox :
      {z : ℂ | z.im∈Icc (y-η) (y+η) ∧
        z.re∈Icc a (a+δ)} ⊆ slitPlane := by

    intro z hz
    apply Complex.mem_slitPlane_iff.mpr
    right
    intro hzero
    rcases hHeight with h | h
    · linarith only [h,hz.1.1,hzero,hb]
    · linarith only [h,hz.1.2,hzero,hb]

  have hkSlit : k∈slitPlane := by
    apply hBox
    change k.im∈Icc (y-η) (y+η) ∧
      k.re∈Icc a (a+δ)
    rw [show k.im=y from cartPoint_im _ _,
        show k.re=a from cartPoint_re _ _]
    constructor
    · constructor <;> linarith only [hη]
    · exact ⟨le_rfl,by linarith only [hδ]⟩

  have hF : AnalyticOnNhd ℂ F slitPlane := by
    intro z hz
    exact
      ((AnalyticOnNhd.eval_polynomial
        (𝕜:=ℂ) P) z (mem_univ z)).mul
        (firstModeWeight_analyticOnNhd_slitPlane
          hd q ε z hz)

  let N := (2*(Real.pi:ℂ)*I)⁻¹

  let J := fun w : ℂ => N*(
    ∫ s in (y-η)..(y+η),
      F (cartPoint a s)/(cartPoint a s-w)*I)

  let T := fun w : ℂ => N*(
    graphHorizontal (fun z => F z/(z-w))
      (y-η) a (a+δ) -
    graphHorizontal (fun z => F z/(z-w))
      (y+η) a (a+δ) +
    graphUpward (fun z => F z/(z-w))
      (y-η) (y+η) (fun _ => a+δ) (fun _ => 0))

  let B := fun w : ℂ => N*(
    ∫ s in (Ioc (y-η) (y+η))ᶜ,
      physicalMomentDensity a b χ (deriv χ)
        P ω s/(physicalMomentPoint a b χ s-w))

  have hg : Integrable
      (physicalMomentDensity a b χ (deriv χ) P ω) :=
    hI

  -- Existing weight-independent residue
  -- and continuity producers from Part I.

  have hLocal :=
    physical_regular_vertical_local_residue
      (F:=F) hη hδ Complex.isOpen_slitPlane
      (fun z hz =>
        (hF z hz).differentiableAt.differentiableWithinAt)
      hBox

  have hT : ContinuousAt T k :=
    physical_regular_vertical_detour_continuous
      hη hδ hF.continuousOn hBox

  have hB : ContinuousAt B k :=
    continuousAt_const.mul
      (physicalY2_regular_vertical_tail_continuous
        (c:=y) hb hχ hEnds hη hg)

  have hLiteral :
      Y₂ = fun w : ℂ => N*(
        ∫ s, physicalMomentDensity a b χ (deriv χ)
          P ω s/(physicalMomentPoint a b χ s-w)) := by
    funext w
    simp [Y₂,N,firstModeY₂,firstModeSourceDensity,
      P,ω,cauchySourceTransform,cauchyArcCauchyScale,
      one_div]

  -- Same literal finite-source split for
  -- the upper AND lower upward verticals.

  have hSplit (w : ℂ)
      (hw : w.im∈Ioo (y-η) (y+η))
      (hSide : w.re≠a) :
      Y₂ w=J w+B w := by

    have hOff :
        w∉range (physicalMomentPoint a b χ) := by
      rw [physicalMomentPoint_range_eq hEnds]
      rintro (hc | hr)
      · exact hNoMiddle w.im
          (Ioo_subset_Icc_self hw) hc.1
      · exact hSide hr.1

    have hInt :=
      physicalY2_integrable_off_contour
        hb hχ hEnds hg hOff

    have hle : y-η≤y+η := by
      linarith only [hη]

    have hloc :
        (∫ s in Ioc (y-η) (y+η),
          physicalMomentDensity a b χ (deriv χ)
            P ω s/(physicalMomentPoint a b χ s-w)) =
        ∫ s in (y-η)..(y+η),
          F (cartPoint a s)/(cartPoint a s-w)*I := by

      rw [intervalIntegral.integral_of_le hle]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro s hs

      have hn : s∉Ioo (-b) b :=
        fun hm => hNoMiddle s
          (Ioc_subset_Icc_self hs)
          (Ioo_subset_Icc_self hm)

      simp only [physicalMomentDensity,
        physicalMomentPoint,physicalMomentTangent,
        if_neg hn,F]

      ring

    rw [hLiteral]
    dsimp only [J,B]
    rw [←hloc,←mul_add,
      integral_add_compl measurableSet_Ioc hInt]

  have hIm : Tendsto Complex.im (𝓝 k) (𝓝 y) := by
    simpa only [k,cartPoint_im] using
      (Complex.continuous_im.continuousAt.tendsto :
        Tendsto Complex.im (𝓝 k) (𝓝 k.im))

  have hNear :
      ∀ᶠ w in 𝓝 k, w.im∈Ioo (y-η) (y+η) :=
    hIm.eventually
      (Ioo_mem_nhds
        (by linarith only [hη])
        (by linarith only [hη]))

  have hNearR : ∀ᶠ w in 𝓝 k, w.re<a+δ :=
    Complex.continuous_re.continuousAt.tendsto.eventually
      (Iio_mem_nhds (show k.re<a+δ by
        rw [show k.re=a from cartPoint_re _ _]
        linarith only [hδ]))

  let west := 𝓝[{z : ℂ | z.re<a}] k
  let east := 𝓝[{z : ℂ | a<z.re}] k

  have hW : Tendsto Y₂ west (𝓝 (T k+B k)) := by
    apply ((hT.add hB).tendsto.mono_left
      nhdsWithin_le_nhds).congr'

    filter_upwards [
      hNear.filter_mono
        (show west≤𝓝 k from nhdsWithin_le_nhds),
      (self_mem_nhdsWithin :
        ∀ᶠ z in west, z.re<a)]
      with z hz hs

    rw [hSplit z hz (ne_of_lt hs),
      show J z=T z from hLocal.1 z hs]
    rfl

  have hE : Tendsto Y₂ east
      (𝓝 (T k+B k-F k)) := by

    apply (((hT.add hB).sub
      (hF k hkSlit).continuousAt).tendsto.mono_left
        nhdsWithin_le_nhds).congr'

    filter_upwards [
      hNear.filter_mono
        (show east≤𝓝 k from nhdsWithin_le_nhds),
      hNearR.filter_mono
        (show east≤𝓝 k from nhdsWithin_le_nhds),
      (self_mem_nhdsWithin :
        ∀ᶠ z in east, a<z.re)]
      with z hz hr hs

    rw [hSplit z hz (ne_of_gt hs),
      show J z=T z-F z from
        hLocal.2 z hz.1 hz.2 hs hr]

    simp only [Pi.add_apply, Pi.sub_apply]
    ring

  refine ⟨T k+B k,T k+B k-F k,hW,hE,?_⟩

  change T k+B k-(T k+B k-F k)=F k
  ring

set_option maxHeartbeats 2000000 in
/-- Exact source jump after the literal gauge.

    Both vertical rays have the SAME upward
    orientation. The region here is none.

    No stopped-H bank equality is assumed. -/
theorem firstMode_vertical_none_row_banks
    {q p : ℕ}
    {a b u h R lam d ε t Xr L η B K : ℝ}
    {χ : ℝ → ℝ} {U V W : Set ℂ}
    (c : Fin p → ℂ)
    (tip : Bool)
    (HS : SzegoLocalTubeData
      a b Xr L η B K χ (deriv χ)
      (firstModeLog d) U V W)
    (hu : 0<u)
    (hh : 0<h)
    (hd : 0<d)
    (ht : 0<t)
    (ha : a=u-h)
    (hb₂ : b^2=4*u*h)
    (hDegree : (q:ℝ)*lam=(p:ℝ))
    (hR : 2/R=1+ε*(Real.log u+1-
      (9/4-2*Real.log 2)))
    (hI : Integrable
      (firstModeSourceDensity q p a b d ε χ c)) :

    let k := cartPoint a
      (if tip then b+t else -b-t)

    let ell :=
      upperVerticalGConstant a u h R lam ε

    let φ := fun z =>
      phaseWithRoot a u h R lam ε z
        (curvedRoot a b χ z)

    let S := firstModeLensRow none
      q p a b u h R lam d ε χ c ell

    ∃ Sp Sm : Row2,

      Tendsto S (𝓝[{z : ℂ | z.re<a}] k) (𝓝 Sp) ∧

      Tendsto S (𝓝[{z : ℂ | a<z.re}] k) (𝓝 Sm) ∧

      Sp=Sm ᵥ* upper
        (firstModePrefactor d k*
          Complex.exp ((q:ℂ)*φ k)) := by

  classical
  intro k ell φ S

  have hb := HS.graph.height_pos
  have hEnds := And.intro HS.graph.left_end HS.graph.right_end

  have hHeight : b<k.im ∨ k.im< -b := by
    change b<(cartPoint a
      (if tip then b+t else -b-t)).im ∨ _
    simp only [k,cartPoint_im]
    cases tip
    · right
      simp only [Bool.false_eq_true,if_false]
      linarith only [ht]
    · left
      simp only [if_true]
      linarith only [ht]

  have hIm : k.im≠0 := by
    intro he
    rcases hHeight with h | h <;>
      linarith only [h,he,hb]

  have hCut : k∉curvedCut b χ := by
    intro he
    rcases hHeight with h | h
    · exact h.not_ge he.1.2
    · exact h.not_ge he.1.1

  have hkSlit : k∈slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inr hIm)

  let P := kernelPolynomial c
  let ω := firstModeWeight q d ε
  let Y₂ := firstModeY₂ q p a b d ε χ c

  obtain ⟨Yp,Ym,hYP,hYM,hYJ⟩ :=
    firstMode_vertical_Y₂_ordinary_banks
      (q:=q) (t:=t) c tip hb hd ht
      HS.graph.graph_cont hEnds hI

  let T := curvedRoot a b χ

  let E := physicalMellinOuterExponential
    a b u h R lam ε (q:ℝ) χ ell

  have hG :=
    actual_curvedG_and_phase_analytic_nonreal_off_cut
      (h:=h) (R:=R) (lam:=lam) (ε:=ε)
      hb hu HS.graph.graph_cont
      HS.graph.left_end HS.graph.right_end
      (fun y hy => (HS.graph.graph_value y hy).1)
      hCut hIm

  have hE : AnalyticAt ℂ E k := by
    change AnalyticAt ℂ
      (fun z => Complex.exp
        (((q:ℝ):ℂ)*
          (localG u h R lam ε z
            (rootSheet a u z (T z))-ell/2))) k

    exact
      (analyticAt_const.mul
        (hG.1.sub analyticAt_const)).cexp'

  have hE₀ : E k≠0 :=
    Complex.exp_ne_zero _

  have hA : k≠cartPoint a b := by
    intro he
    have hi : k.im = b := by simpa only [cartPoint_im] using congrArg Complex.im he
    rcases hHeight with h | h <;>
      linarith only [h,hi,hb]

  have hB : k≠cartPoint a (-b) := by
    intro he
    have hi : k.im = -b := by simpa only [cartPoint_im] using congrArg Complex.im he
    rcases hHeight with h | h <;>
      linarith only [h,hi,hb]

  have hT :
      T k^2=(k-(a:ℂ))^2+(b:ℂ)^2 := by

    rw [show T k^2=
      (k-cartPoint a b)*(k-cartPoint a (-b)) from
        curvedRoot_square hA hB]

    unfold cartPoint
    simp only [Complex.ofReal_neg]
    linear_combination -((b:ℂ)^2)*Complex.I_sq

  -- B42 applies at this nonreal vertical point,
  -- not only at an old-K boundary point.

  let Ep := Complex.exp ((q:ℂ)*(
    localG u h R lam ε k
      (rootSheet a u k (T k))-ell/2))

  let Em := Complex.exp ((q:ℂ)*(
    localG u h R lam ε k
      (rootSheet a u k (-T k))-ell/2))

  have hEm : Em≠0 := Complex.exp_ne_zero _

  have hEp : E k=Ep := by
    simp only [E,Ep,physicalMellinOuterExponential,
      rootSheet,T,Complex.ofReal_natCast]

  have hCore :
      ω k*Ep*Em=firstModePrefactor d k :=
    firstMode_two_sheet_core_coefficient_signed
      (q:=q) (p:=p) (d:=d)
      hu hh ha hb₂ hkSlit hT hDegree hR

  have hRatio :
      Complex.exp ((q:ℂ)*φ k)=Ep/Em := by
    unfold Ep Em φ phaseWithRoot T
    rw [←Complex.exp_sub]
    congr 1
    ring

  let v := firstModePrefactor d k*
    Complex.exp ((q:ℂ)*φ k)

  have hGauge : ω k*E k*E k=v := by
    calc
      _ = (ω k*Ep*Em)*(Ep/Em) := by
        rw [hEp]
        field_simp [hEm] <;> ring
      _ = _ := by rw [hCore,←hRatio]

  have hScalar :
      (P.eval k/E k)*v=P.eval k*ω k*E k := by
    rw [←hGauge]
    field_simp [hE₀] <;> ring

  let Sp : Row2 := ![P.eval k/E k,Yp*E k]
  let Sm : Row2 := ![P.eval k/E k,Ym*E k]

  have hRow :
      S=fun z => (![P.eval z/E z,Y₂ z*E z] : Row2) := by
    funext z
    simp only [S,firstModeLensRow,firstModeNormalizedRow,
      physicalSLensCoefficient,mul_zero,add_zero,P,E,Y₂]

  have hLimits {l : Filter ℂ} {Y₀ : ℂ}
      (hl : l≤𝓝 k)
      (hY : Tendsto Y₂ l (𝓝 Y₀)) :
      Tendsto S l
        (𝓝 (![P.eval k/E k,Y₀*E k] : Row2)) := by

    rw [hRow]
    apply tendsto_pi_nhds.mpr
    intro j
    fin_cases j
    · exact
        (P.continuous.continuousAt.tendsto.mono_left hl).div
          (hE.continuousAt.tendsto.mono_left hl) hE₀
    · exact hY.mul
        (hE.continuousAt.tendsto.mono_left hl)

  refine ⟨Sp,Sm,
    hLimits nhdsWithin_le_nhds hYP,
    hLimits nhdsWithin_le_nhds hYM,?_⟩

  change Sp=Sm ᵥ* upper v
  ext j
  fin_cases j
  · simp [Sp,Sm,upper,Matrix.vecMul,dotProduct,
      Fin.sum_univ_two]
  · simp only [Sp,Sm,upper,Matrix.vecMul,dotProduct,
      Fin.sum_univ_two,Matrix.cons_val_zero,
      Matrix.cons_val_one]
    have hY : Yp=Ym+P.eval k*ω k := by
      linear_combination hYJ
    change Yp * E k = (P.eval k / E k) * v + Ym * E k * 1
    rw [mul_one,hScalar,hY]
    ring

/-- The selected sorted edge is the literal
    short original vertical, not a model axis.

    Delete its tip and its circle attachment
    before invoking the ordinary bank theorem. -/
theorem firstMode_short_vertical_sorted_anchor
    (G : D10ActualStoppedContour)
    {a b ε : ℝ} {χ : ℝ → ℝ}
    {Lc : Bool → ℂ → ℂ}
    {dlo dhi : Bool → ℝ}
    (D : ∀ tip,
      PhysicalEndpointInverseCertificate
        (G.E tip).chart.tip (Lc tip)
        G.Q.R G.Q.S
        (dlo tip) (dhi tip) G.Q.K)
    (tip : Bool)
    (hTip : (G.E tip).chart.tip=
      cartPoint a (if tip then b else -b))
    (hOut : (G.E tip).o=if tip then I else -I)
    (hRad : (G.E tip).ρ=ε^8)
    {n : ℕ}
    (X : Fin (n+2) → ℝ → ℝ)
    (label : Fin n →
      D8AugmentedHeightParent G.E G.N G.R)
    (i : Fin n)
    (hLabel : label i=
      Sum.inr (some (Sum.inl tip)))
    {y : ℝ}
    (hRow : cartPoint (X i.castSucc.succ y) y∈
      d8AugmentedHeightParentCarrier
        G.E G.N G.R D G.Q.C₁ b χ (label i))
    (hFirst : cartPoint (X i.castSucc.succ y) y≠
      (G.E tip).chart.tip)
    (hLast : cartPoint (X i.castSucc.succ y) y≠
      (G.E tip).chart.tip+(G.E tip).o*((ε^8:ℝ):ℂ)) :

    ∃ t∈Ioo 0 (ε^8),
      cartPoint (X i.castSucc.succ y) y=
        cartPoint a (if tip then b+t else -b-t) := by

  rw [hLabel] at hRow

  change cartPoint (X i.castSucc.succ y) y∈
    actualOriginalVerticalDiskPiece G.E tip at hRow

  exact actual_short_original_vertical_strict_anchor
    G.E tip hTip hOut hRad hRow hFirst hLast

end
end Nuttall.DeficitII
