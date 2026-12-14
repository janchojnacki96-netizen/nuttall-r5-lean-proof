import Nuttall.DeficitIIFirstModeStoppedMatrixInfinity
import Nuttall.DeficitIIFirstModeNativeRayBanks
import Nuttall.DeficitIMellinActualLevelParity
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Filter Metric MeasureTheory
open Nuttall.DeficitI
open Nuttall.DeficitI.HomogeneousRow
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.CurvedQuarterRoot
open Nuttall.DeficitI.LowerEndpointGraph
open Nuttall.DeficitI.PhysicalPhaseAdapter
open Nuttall.DeficitI.LensCommonCollar
open Nuttall.DeficitI.LensHorizontalOverlap
open Nuttall.DeficitI.SzegoLocalTubeBound
open Nuttall.DeficitI.SzegoRegularizedTrace
open Nuttall.DeficitI.SzegoInfinity
open Nuttall.DeficitI.OuterModel
open Nuttall.DeficitI.JumpAlgebra

open scoped Topology Matrix BigOperators

noncomputable section

set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false

/-- The calibrated vertical coefficient is
    exactly the existing upper-level one.

    Physical rank p is independent of every
    polynomial coefficient count. -/
theorem c87_calibrated_vertical_coefficient
    {q p : ℕ}
    {a b u h R lam d e : ℝ}
    {χ : ℝ → ℝ} {w : ℂ}

    (hu : 0 < u)
    (hh : 0 < h)
    (ha : a=u-h)
    (hb₂ : b^2=4*u*h)

    (hRank : (q:ℝ)*lam=(p:ℝ))

    (hR : 2/R=1+e*(Real.log u+1-
      (9/4-2*Real.log 2)))

    (hw : w∈Complex.slitPlane)

    (hT : (curvedRoot a b χ w)^2 =
      (w-(a:ℂ))^2+(b:ℂ)^2) :

    let E := physicalMellinOuterExponential
      a b u h R lam e (q:ℝ) χ
      (calibratedMellinLevel a u h R lam e) w

    firstModeWeight q d e w*E*E =

      firstModePrefactor d w *
        Complex.exp ((q:ℂ)*
          phaseWithRoot a u h R lam e w
            (curvedRoot a b χ w)) := by

  intro E

  let k := (-1:ℂ)^p

  let T := curvedRoot a b χ w

  let ellU :=
    upperVerticalGConstant a u h R lam e

  let Ep := Complex.exp ((q:ℂ)*(
    localG u h R lam e w
      (rootSheet a u w T)-ellU/2))

  let Em := Complex.exp ((q:ℂ)*(
    localG u h R lam e w
      (rootSheet a u w (-T))-ellU/2))

  have hkk : k*k=1 := by
    unfold k
    rw [←mul_pow]
    simp

  have hParity : Ep=k*E := by

    have H :=
      physicalMellinOuterExponential_upper_level
        (a := a) (b := b) (R := R) (ε := e) (χ := χ) hu hh hRank w

    simpa only [Ep,E,T,k,ellU,
      physicalMellinOuterExponential,
      rootSheet,Complex.ofReal_natCast] using H

  have hCore :
      firstModeWeight q d e w*Ep*Em =
        firstModePrefactor d w :=

    firstMode_two_sheet_core_coefficient_signed
      (q:=q) (p:=p) (d:=d)
      hu hh ha hb₂ hw hT hRank hR

  have hEm : Em≠0 :=
    Complex.exp_ne_zero _

  have hRatio :
      Complex.exp ((q:ℂ)*
        phaseWithRoot a u h R lam e w T)
      = Ep/Em := by

    unfold Ep Em phaseWithRoot
    rw [←Complex.exp_sub]
    congr 1
    ring

  calc
    _ = (k*k)*(firstModeWeight q d e w*E*E) :=
      by rw [hkk,one_mul]

    _ = firstModeWeight q d e w*(k*E)*(k*E) :=
      by ring

    _ = firstModeWeight q d e w*Ep*Ep :=
      by rw [←hParity]

    _ = (firstModeWeight q d e w*Ep*Em)*
          (Ep/Em) := by

      field_simp [hEm] <;> ring

    _ = _ := by rw [hCore,←hRatio]

/-- C87: both monic matrix banks on the
    literal upper native exterior ray.

    Native parameter s starts at the circle.
    Physical phase parameter t starts at
    the old endpoint: t=e^8+s.

    No moment determinant assumptions and
    no global Cauchy representation. -/
theorem c87_monic_upper_native_ray_banks
    (stop : D10ActualStoppedContour)
    (q n : ℕ)

    {e Xr L η B K : ℝ}

    (S : TempoA16Saddle e
      (((n+1:ℕ):ℝ)/(q:ℝ)))

    (χ : ℝ → ℝ)
    {U V W : Set ℂ}

    (HS : SzegoLocalTubeData
      S.a S.b Xr L η B K χ (deriv χ)
      (firstModeLog (4*(q:ℝ)*e)) U V W)

    (hq : 0<q)

    (hI : ∀ j : ℕ,
      Integrable (firstModeMonomialDensity
        q j S.a S.b (4*(q:ℝ)*e) e χ))

    {F₁ F₂ Z₁ : Bool → ℂ → ℂ}

    (C : Chart stop.Q (stop.E true).chart.tip
      (stop.F true) (F₁ true) (F₂ true)
      (stop.E true).chart.Z (Z₁ true) 1)

    (hTip : ∀ tip,
      (stop.E tip).chart.tip =
        cartPoint S.a
          (if tip then S.b else -S.b))

    (hRad : ∀ tip, (stop.E tip).ρ=e^8)

    (he : 0<e)

    (hρ : e^8∈Ioc 0 stop.Q.ρmax)

    (hSmall : 2 * stop.Q.c₁ ≤ stop.Q.C₁)

    (hPad :
      stop.Q.V*(stop.Q.c₁*e^8)≤
        d8AxisFixedWidth stop.Q)

    (hWidth :
      stop.Q.c₁*e^8≤
        (stop.Q.t₁-stop.Q.t₀)/2)

    (hOrder :
      d8ActualStoppedLensSeam stop.E stop.Q false≤
      d8ActualStoppedLensSeam stop.E stop.Q true)

    (s : ℝ) (hs : 0<s) :

    let d := 4*(q:ℝ)*e
    let lam := ((n+1:ℕ):ℝ)/(q:ℝ)

    let ℓ := tempoD10Functional
      q d e S.a S.b χ hI

    let A := (stop.E true).analyticSource
      (Sum.inr none)

    let w := (stop.E true).outRay s
    let t := e^8+s

    let H := c85StoppedCDMatrix
      stop q n S χ ℓ

    let Δ := firstModeVerticalDelta
      (q:ℝ) S.a S.b S.u S.h S.R
      lam d e 1 χ t

    s∈A.support ∧
    A.point s=w ∧
    A.tangent s=I ∧

    ∃ Hp Hm : Mat2,

      Tendsto H
        (𝓝[{z : ℂ | z.re<S.a}] w)
        (𝓝 Hp) ∧

      Tendsto H
        (𝓝[{z : ℂ | S.a<z.re}] w)
        (𝓝 Hm) ∧

      Hp=Hm*(1+Δ) := by

  classical

  intro d lam ℓ A w t H Δ

  let ell := calibratedMellinLevel
    S.a S.u S.h S.R lam e

  let c (i : Fin 2) :=
    c81CDCoeff ℓ n i

  let P (i : Fin 2) :=
    kernelPolynomial (c i)

  let Y₂ (i : Fin 2) :=
    firstModeY₂
      q (n+2) S.a S.b d e χ (c i)

  let ω := firstModeWeight q d e

  let E := physicalMellinOuterExponential
    S.a S.b S.u S.h S.R
    lam e (q:ℝ) χ ell

  let l (i : Fin 2) :=
    cdTempoLeftGauge ((q:ℂ)*ell/2) i i

  let Ni := firstModeOuterModelInv
    S.a S.b d χ

  let N := firstModeOuterValueB16
    S.a S.b d χ

  let v := firstModePrefactor d w *
    Complex.exp ((q:ℂ)*
      phaseWithRoot S.a S.u S.h S.R lam e w
        (curvedRoot S.a S.b χ w))

  let J := upper v

  have hqR : 0<(q:ℝ) := by exact_mod_cast hq

  have hd : 0<d := by
    unfold d
    positivity

  have hu : 0<S.u := by
    linarith only [S.u_lower]

  have ht : 0<t :=
    add_pos hρ.1 hs

  have hRank :
      (q:ℝ)*lam=((n+1:ℕ):ℝ) := by

    unfold lam
    field_simp [hqR.ne'] <;> ring

  have hR :
      2/S.R=1+e*(Real.log S.u+1-
        (9/4-2*Real.log 2)) := by

    simpa [tempoSaddleC] using S.solve

  -- Original native ray, not a new curve.
  have hwCart :
      w=cartPoint S.a (S.b+t) := by

    unfold w CauchyLensEndpointAssemblyData.outRay
      cauchyCircleOutRay

    rw [hTip true,hRad true,stop.hOut true]

    simp [cartPoint,t] <;> push_cast <;> ring

  have hwDelta :
      exteriorPhaseRayPoint S.a S.b 1 t=w := by

    rw [hwCart]

    simp [exteriorPhaseRayPoint,cartPoint,mul_comm]

  have hHeight : S.b<w.im := by
    rw [hwCart,cartPoint_im]
    linarith only [ht]

  have hIm : w.im≠0 :=
    (S.b_pos.trans hHeight).ne'

  have hCut : w∉curvedCut S.b χ := by

    intro hz
    exact hHeight.not_ge hz.1.2

  have hSlit : w∈Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inr hIm)

  have hEnds :
      χ (-S.b)=S.a ∧ χ S.b=S.a :=
    ⟨HS.graph.left_end,HS.graph.right_end⟩

  -- Actual Cauchy banks, for arbitrary
  -- coefficient count n+2.
  let west := 𝓝[{z : ℂ | z.re<S.a}] w
  let east := 𝓝[{z : ℂ | S.a<z.re}] w

  have hBanks (i : Fin 2) :

      ∃ Yp Ym : ℂ,
        Tendsto (Y₂ i) west (𝓝 Yp) ∧
        Tendsto (Y₂ i) east (𝓝 Ym) ∧
        Yp-Ym=(P i).eval w*ω w := by

    have hIc : Integrable
        (firstModeSourceDensity
          q (n+2) S.a S.b d e χ (c i)) := by

      simpa only [pow_zero,one_mul] using
        (c81_literal_source_moment
          q d e S.a S.b χ hI (c i) 0).1

    simpa only [Y₂,P,ω,west,east,
      hwCart,if_true] using

      (firstMode_vertical_Y₂_ordinary_banks
        (q:=q) (t:=t)
        (c i) true S.b_pos hd ht
        HS.graph.graph_cont hEnds hIc)

  choose Yp Ym hYP hYM hYJ using hBanks

  -- The physical exponential is analytic
  -- across this old-source ray.
  have hG :=
    actual_curvedG_and_phase_analytic_nonreal_off_cut
      (h:=S.h) (R:=S.R) (lam:=lam) (ε:=e)
      S.b_pos hu HS.graph.graph_cont
      hEnds.1 hEnds.2
      (fun y hy => (HS.graph.graph_value y hy).1)
      hCut hIm

  have hE : AnalyticAt ℂ E w := by

    change AnalyticAt ℂ
      (fun z => Complex.exp
        (((q:ℝ):ℂ)*
          (localG S.u S.h S.R lam e z
            (rootSheet S.a S.u z
              (curvedRoot S.a S.b χ z))
            -ell/2))) w

    exact (analyticAt_const.mul
      (hG.1.sub analyticAt_const)).cexp'

  have hE₀ : E w≠0 :=
    Complex.exp_ne_zero _

  have hA₀ : w≠cartPoint S.a S.b := by

    intro h

    have H := congrArg Complex.im h
    rw [cartPoint_im] at H

    linarith only [H,hHeight]

  have hB₀ : w≠cartPoint S.a (-S.b) := by

    intro h

    have H := congrArg Complex.im h
    rw [cartPoint_im] at H

    linarith only [H,hHeight,S.b_pos]

  have hT :
      (curvedRoot S.a S.b χ w)^2 =
        (w-(S.a:ℂ))^2+(S.b:ℂ)^2 := by

    rw [curvedRoot_square hA₀ hB₀]

    unfold cartPoint
    simp only [Complex.ofReal_neg]

    linear_combination
      -((S.b:ℂ)^2)*Complex.I_sq

  -- Only now use the integer PHYSICAL rank.
  -- No dependence on Fin (n+2).
  have hGauge : ω w*E w*E w=v :=

    c87_calibrated_vertical_coefficient
      (p:=n+1) hu S.h_pos S.a_eq S.b_eq
      hRank hR hSlit hT

  let U₀ (z : ℂ) : Mat2 :=
    fun i j =>
      (c81NormalizedCDRow
        q n S χ ℓ i z).ofLp j

  let Bank (Y : Fin 2→ℂ) : Mat2 :=
    fun i j => l i *
      (![ (P i).eval w/E w,
          Y i*E w ] : Row2) j

  -- Assemble actual limits of ALL four entries.
  have hULim {f : Filter ℂ}
      (hf : f≤𝓝 w)
      (Y : Fin 2→ℂ)
      (hY : ∀ i, Tendsto (Y₂ i) f (𝓝 (Y i))) :

      Tendsto U₀ f (𝓝 (Bank Y)) := by

    apply tendsto_pi_nhds.mpr
    intro i

    apply tendsto_pi_nhds.mpr
    intro j

    fin_cases j

    · change Tendsto
        (fun z => l i*((P i).eval z/E z))
        f (𝓝 (l i*((P i).eval w/E w)))

      exact tendsto_const_nhds.mul
        ((((P i).continuous.continuousAt.tendsto).mono_left hf).div
          (hE.continuousAt.tendsto.mono_left hf) hE₀)

    · change Tendsto
        (fun z => l i*(Y₂ i z*E z))
        f (𝓝 (l i*(Y i*E w)))

      exact tendsto_const_nhds.mul
        ((hY i).mul
          (hE.continuousAt.tendsto.mono_left hf))

  have hUW :=
    hULim (f:=west) nhdsWithin_le_nhds Yp hYP

  have hUE :=
    hULim (f:=east) nhdsWithin_le_nhds Ym hYM

  -- Exact source jump after the calibrated
  -- gauge. The two genuine Cauchy limits
  -- were obtained before this identity.
  have hScalar (i : Fin 2) :

      ((P i).eval w/E w)*v =
        (P i).eval w*ω w*E w := by

    rw [←hGauge]

    field_simp [hE₀] <;> ring

  have hUJ : Bank Yp=Bank Ym*J := by

    ext i j

    have hYeq :
        Yp i=Ym i+(P i).eval w*ω w := by

      linear_combination hYJ i

    fin_cases j

    · simp [Bank,J,upper,
        Matrix.mul_apply,Fin.sum_univ_two]

    · rw [Matrix.mul_apply,Fin.sum_univ_two]

      change l i*(Yp i*E w) =
        (l i*((P i).eval w/E w))*v+
          (l i*(Ym i*E w))*1

      rw [mul_one,mul_assoc (l i),
        hScalar,hYeq]

      ring

  -- B57's original geometry, without its
  -- coefficient-count restriction.
  have hTipIm (tip : Bool) :
      (stop.E tip).chart.tip.im =
        sideSign tip*S.b := by

    rw [hTip tip,cartPoint_im]

    cases tip <;> simp [sideSign]

  obtain ⟨hDisk,hTag⟩ :=
    firstMode_native_ray_none_labels
      (χ:=χ) (F₁:=F₁) (F₂:=F₂) (Z₁:=Z₁)
      (b:=S.b) (ε:=e) (s:=s)
      stop true C hRad hTipIm
      (stop.hOut true) S.b_pos hs
      hρ hSmall hPad hWidth hOrder

  have hDiskN (tip : Bool) :
      ∀ᶠ z in 𝓝 w,
        (stop.E tip).ρ<
          ‖z-(stop.E tip).chart.tip‖ := by

    have hc : Continuous
        (fun z : ℂ =>
          ‖z-(stop.E tip).chart.tip‖) :=
      (continuous_id.sub continuous_const).norm

    exact hc.continuousAt.tendsto.eventually
      (Ioi_mem_nhds (hDisk tip))

  have hEq :
      (fun z => U₀ z*Ni z) =ᶠ[𝓝 w] H := by

    filter_upwards [
      hDiskN false,hDiskN true,hTag
      ] with z h₀ h₁ hz

    have hBoth (tip : Bool) :
        (stop.E tip).ρ≤
          ‖z-(stop.E tip).chart.tip‖ := by

      cases tip
      · exact h₀.le
      · exact h₁.le

    exact (c85_stopped_matrix_eq_outer
      stop q n S χ ℓ z hBoth hz).symm

  -- The same outer inverse has a single
  -- analytic value on this ray.
  have hNi :
      Tendsto Ni (𝓝 w) (𝓝 (Ni w)) := by

    apply tendsto_pi_nhds.mpr
    intro i

    apply tendsto_pi_nhds.mpr
    intro j

    exact (firstModeOuterModelInv_analyticAt_signed
      HS hCut i j).continuousAt.tendsto

  let Hp := Bank Yp*Ni w
  let Hm := Bank Ym*Ni w

  have hHp : Tendsto H west (𝓝 Hp) :=

    (hUW.mul
      (hNi.mono_left nhdsWithin_le_nhds)
      ).congr' (hEq.filter_mono nhdsWithin_le_nhds)

  have hHm : Tendsto H east (𝓝 Hm) :=

    (hUE.mul
      (hNi.mono_left nhdsWithin_le_nhds)
      ).congr' (hEq.filter_mono nhdsWithin_le_nhds)

  -- B16's literal quantitative jump.
  -- The argument is e^8+s, not s.
  have hΔ : Δ=N w*J*Ni w-1 := by

    have H₀ :=
      firstModeVerticalDelta_eq_jump_sub_one
        (q:ℝ) S.a S.b S.u S.h S.R
        lam d e 1 χ t

    dsimp only at H₀
    rw [hwDelta] at H₀

    simpa only [Δ,N,Ni,J,v,
      Complex.ofReal_natCast] using H₀

  have hNiN : Ni w*N w=1 :=

    (outerModel_inverse
      (szegoInfinity S.a S.b χ (deriv χ)
        (firstModeLog d))
      (curvedGamma S.a S.b χ w)
      (szegoFunction S.a S.b χ (deriv χ)
        (firstModeLog d) w)
      (szegoInfinity_ne_zero _ _ _ _ _)
      (curvedGamma_ne_zero _ _ _ _)
      (Complex.exp_ne_zero _)).2

  have hJumpMat :
      Ni w*(1+Δ)=J*Ni w := by

    have hJ : 1+Δ=N w*J*Ni w := by

      rw [hΔ]
      abel

    rw [hJ]

    calc
      _ = (Ni w*N w)*J*Ni w :=
        by simp only [mul_assoc]

      _ = _ := by rw [hNiN,one_mul]

  have hJump : Hp=Hm*(1+Δ) := by

    unfold Hp Hm

    rw [hUJ]

    calc
      _ = Bank Ym*(J*Ni w) :=
        mul_assoc _ _ _

      _ = Bank Ym*(Ni w*(1+Δ)) :=
        by rw [hJumpMat]

      _ = _ := (mul_assoc _ _ _).symm

  -- Retain the native support, point and
  -- upward tangent explicitly.
  have hsSupp :
      s∈(stop.E true).support (Sum.inr none) := by

    change s∈Ioi (0:ℝ)
    exact hs

  have hsA : s∈A.support := by

    unfold A
    rw [(stop.E true).analyticSource_support]
    exact hsSupp

  have hPoint : A.point s=w :=

    (stop.E true).analyticSource_point
      (Sum.inr none) hsSupp

  have hTangent : A.tangent s=I := by

    change
      ((stop.E true).analyticSource
        (Sum.inr none)).tangent s=I

    exact ((stop.E true).analyticSource_tangent
      (Sum.inr none) hsSupp).trans (stop.hOut true)

  exact ⟨hsA,hPoint,hTangent,
    Hp,Hm,hHp,hHm,hJump⟩

end
end Nuttall.DeficitII
