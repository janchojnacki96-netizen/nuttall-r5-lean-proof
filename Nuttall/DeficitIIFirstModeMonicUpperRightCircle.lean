import Nuttall.DeficitIIFirstModeMonicCDRows
import Nuttall.DeficitIIFirstModeUpperRightCircleBanks
import Nuttall.DeficitIMellinActualLevelParity
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Filter Metric MeasureTheory
open Nuttall.DeficitI
open Nuttall.DeficitI.HomogeneousRow
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.LowerEndpointGraph
open Nuttall.DeficitI.LensCommonCollar
open Nuttall.DeficitI.LensHorizontalOverlap
open Nuttall.DeficitI.SzegoLocalTubeBound
open Nuttall.DeficitI.Airy
open Nuttall.DeficitI.Airy.Saddle

open scoped Matrix BigOperators Topology

noncomputable section

set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false

/-- The physical rank p and coefficient
    count m are deliberately independent.

    Transfer the literal first-mode lens row
    between the two existing levels. -/
theorem c86_lens_calibrated_eq_parity_upper
    {q p m : ℕ}
    {a b u h R lam d e : ℝ}
    {χ : ℝ → ℝ}
    (hu : 0 < u) (hh : 0 < h)
    (hRank : (q:ℝ)*lam = (p:ℝ))
    (c : Fin m → ℂ)
    (region : Option Bool)
    (w : ℂ) :

    firstModeLensRow region
      q m a b u h R lam d e χ c
      (calibratedMellinLevel a u h R lam e) w

    = fun j => (-1:ℂ)^p *
      firstModeLensRow region
        q m a b u h R lam d e χ c
        (upperVerticalGConstant a u h R lam e) w j := by

  let k := (-1:ℂ)^p

  have hkk : k*k = 1 := by
    unfold k
    rw [← mul_pow]
    simp

  have hk : k ≠ 0 :=
    pow_ne_zero _ (by norm_num)

  have hkInv : k⁻¹ = k := by
    calc
      _ = k⁻¹*(k*k) := by rw [hkk,mul_one]
      _ = _ := by
        rw [← mul_assoc,inv_mul_cancel₀ hk,one_mul]

  let Ec := physicalMellinOuterExponential
    a b u h R lam e (q:ℝ) χ
    (calibratedMellinLevel a u h R lam e) w

  let Eu := physicalMellinOuterExponential
    a b u h R lam e (q:ℝ) χ
    (upperVerticalGConstant a u h R lam e) w

  have hE : Eu = k*Ec :=
    physicalMellinOuterExponential_upper_level
      (χ := χ) hu hh hRank w

  have hEc : Ec = k*Eu := by
    rw [hE,← mul_assoc,hkk,one_mul]

  let V := firstModeNormalizedRow
    q m a b u h R lam d e χ c
    (upperVerticalGConstant a u h R lam e) w

  have hV :
      firstModeNormalizedRow
        q m a b u h R lam d e χ c
        (calibratedMellinLevel a u h R lam e) w
      = (k*V.1,k*V.2) := by

    apply Prod.ext

    · change
        (kernelPolynomial c).eval w/Ec =
          k*((kernelPolynomial c).eval w/Eu)

      simp only [hEc,div_eq_mul_inv,
        mul_inv_rev,hkInv]

      ring

    · change
        firstModeY₂ q m a b d e χ c w*Ec =
          k*(firstModeY₂ q m a b d e χ c w*Eu)

      rw [hEc]
      ring

  funext j

  fin_cases j <;>
    simp [firstModeLensRow,hV,V,k] <;> ring

private theorem c86_scale_vecMul
    (k : ℂ) (v : Fin 2 → ℂ) (M : Mat) :

    (fun j => k*v j) ᵥ* M =
      fun j => k*(v ᵥ* M) j := by

  funext j

  simp only [Matrix.vecMul_apply_eq_sum,
    Finset.mul_sum,mul_assoc]

/-- Transfer the SAME stopped row, including
    either Airy disk and the outer selector.

    All right-hand model factors are unchanged. -/
theorem c86_stopped_calibrated_eq_parity_upper
    (stop : D10ActualStoppedContour)
    {q p m : ℕ}
    {a b u h R lam d e ρ : ℝ}
    {χ : ℝ → ℝ}
    (hu : 0 < u) (hh : 0 < h)
    (hRank : (q:ℝ)*lam = (p:ℝ))
    (c : Fin m → ℂ)
    (w : ℂ) :

    (firstModeStoppedH
      stop q m a b u h R lam d e ρ χ c
      (calibratedMellinLevel a u h R lam e) w
      ).ofLp

    = fun j => (-1:ℂ)^p *
      (firstModeStoppedH
        stop q m a b u h R lam d e ρ χ c
        (upperVerticalGConstant a u h R lam e) w
        ).ofLp j := by

  classical

  have hModel (region : Option Bool) (M : Mat) :

      (firstModeLensRow region
        q m a b u h R lam d e χ c
        (calibratedMellinLevel a u h R lam e) w
        ᵥ* M)

      = fun j => (-1:ℂ)^p *
        (firstModeLensRow region
          q m a b u h R lam d e χ c
          (upperVerticalGConstant a u h R lam e) w
          ᵥ* M) j := by

    rw [c86_lens_calibrated_eq_parity_upper
      hu hh hRank c region w,
      c86_scale_vecMul]

  by_cases hL :
      ‖w-(stop.E false).chart.tip‖ <
        (stop.E false).ρ

  · simp only [firstModeStoppedH,
      if_pos hL, Bool.false_eq_true,if_false,
      WithLp.ofLp_toLp]

    exact hModel _ _

  · by_cases hU :
        ‖w-(stop.E true).chart.tip‖ <
          (stop.E true).ρ

    · simp only [firstModeStoppedH,
        if_neg hL,if_pos hU,if_true,
        WithLp.ofLp_toLp]

      exact hModel _ _

    · simp only [firstModeStoppedH,
        if_neg hL,if_neg hU,
        firstModeLipRawRow,WithLp.ofLp_toLp]

      exact hModel _ _

/-- C86: both calibrated monic rows on the
    SAME regular right upper-circle arc.

    The moment source is the literal C81 source.
    No moment cancellation or nonsingularity
    is needed for this local jump theorem. -/
theorem c86_monic_upper_right_circle_banks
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

    (hq : 0 < q)
    (he : 0 < e)

    (hI : ∀ j : ℕ,
      Integrable (firstModeMonomialDensity
        q j S.a S.b (4*(q:ℝ)*e) e χ))

    {F₁ F₂ Z₁ : ℂ → ℂ}

    (C : Chart stop.Q (stop.E true).chart.tip
      (stop.F true) F₁ F₂
      (stop.E true).chart.Z Z₁ 1)

    (hRad : ∀ t, (stop.E t).ρ=e^8)
    (hρR : e^8<stop.Q.R)
    (hWidth : e^8<d8AxisFixedWidth stop.Q)

    (hLower :
      (stop.E false).chart.tip.im ≤
        ((stop.E false).chart.Z
          (-(stop.Q.t₀:ℂ))).im)

    (hUpper :
      ((stop.E true).chart.Z
        (-(stop.Q.t₀:ℂ))).im ≤
          (stop.E true).chart.tip.im)

    (hOrder :
      d8ActualStoppedLensSeam stop.E stop.Q false ≤
      d8ActualStoppedLensSeam stop.E stop.Q true)

    (hSeparate : 2*e^8 <
      ‖(stop.E true).chart.tip-
        (stop.E false).chart.tip‖)

    (hUC : stop.Q.U<stop.Q.C₁)
    (hClip : stop.Q.C₁ * e^8 ≤ stop.Q.S)

    (src : D8StoppedArcIndex
      stop.E stop.N stop.R)

    (arc : Fin 24)
    (hParent :
      src.1=Sum.inl (true,Sum.inl arc))

    (X : ℝ → ℝ)
    {lo hi : ℝ}

    (hRow : ∀ y∈Ioo lo hi,
      cartPoint (X y) y ∈
        (CauchyPhysicalNativeCells.physicalSource
          (d8StoppedArcParents
            stop.E stop.N stop.R) src).closedSource)

    {w : ℂ}
    (hwY : w.im∈Ioo lo hi)
    (hX : ContinuousAt X w.im)
    (hAt : w.re=X w.im)

    (hRight :
      (stop.E true).chart.tip.re<w.re)

    (hLo : w.im ≠
      (stop.E true).chart.tip.im-(stop.E true).ρ)

    (hHi : w.im ≠
      (stop.E true).chart.tip.im+(stop.E true).ρ)

    -- First regular case: away from the
    -- original Cauchy source and angle nodes.
    (hSrc : w ∉ range
      (physicalMomentPoint S.a S.b χ))

    (hIm : w.im ≠ 0)

    (hSlit :
      stop.F true w ∈ Complex.slitPlane)

    (hPos :
      (stop.F true w).arg ≠ 2*Real.pi/3)

    (hNeg :
      (stop.F true w).arg ≠ -(2*Real.pi/3))

    (hDom :
      w ∈ firstModeLogDomain (4*(q:ℝ)*e)) :

    let d := 4*(q:ℝ)*e
    let lam := ((n+1:ℕ):ℝ)/(q:ℝ)

    let ell := calibratedMellinLevel
      S.a S.u S.h S.R lam e

    let ℓ := tempoD10Functional
      q d e S.a S.b χ hI

    let φ := fun z =>
      phaseWithRoot S.a S.u S.h S.R lam e z
        (curvedRoot S.a S.b χ z)

    let PU := firstModeUpperCircleValue
      (q:ℝ) (e^8) S.a S.b d χ
      (stop.F true) φ

    let l (i : Fin 2) :=
      cdTempoLeftGauge ((q:ℂ)*ell/2) i i

    let Sc (i : Fin 2) (z : ℂ) :=
      fun j => l i *
        firstModeLensRow
          (endpointCircleLensRegion true
            (stop.F true z))
          q (n+2) S.a S.b S.u S.h S.R
          lam d e χ (c81CDCoeff ℓ n i) ell z j

    let Hin (i : Fin 2) (z : ℂ) : D8Row :=
      WithLp.toLp 2 (Sc i z ᵥ* (PU z)⁻¹)

    let Hout (i : Fin 2) (z : ℂ) : D8Row :=
      WithLp.toLp 2
        (Sc i z ᵥ*
          firstModeOuterModelInv S.a S.b d χ z)

    -- Exactly the C85 matrix entries.
    let H (i : Fin 2) (z : ℂ) :=
      fun j => l i *
        (firstModeStoppedH
          stop q (n+2)
          S.a S.b S.u S.h S.R
          lam d e (e^8) χ
          (c81CDCoeff ℓ n i) ell z).ofLp j

    -- The retained local Airy receipts.
    ContinuousAt PU w →
    IsUnit (PU w) →

    ∀ i : Fin 2,

      Tendsto (H i)
        (𝓝[{z : ℂ | z.re<X z.im}] w)
        (𝓝 ((Hin i w).ofLp))

      ∧

      Tendsto (H i)
        (𝓝[{z : ℂ | X z.im<z.re}] w)
        (𝓝 ((Hout i w).ofLp))

      ∧

      ∀ reverse : Bool,

        let Δ := firstModeStoppedCircleJump
          stop q S.a S.b S.u S.h S.R
          lam d e χ true reverse w-1

        (if reverse then Hin i w else Hout i w) =

          d8RowMul
            (if reverse then Hout i w else Hin i w)
            (1+Δ) := by

  classical

  intro d lam ell ℓ φ PU l Sc Hin Hout H
    hPU hUnit i

  let c := c81CDCoeff ℓ n i

  let ellU := upperVerticalGConstant
    S.a S.u S.h S.R lam e

  let k := (-1:ℂ)^(n+1)

  let Su (z : ℂ) :=
    firstModeLensRow
      (endpointCircleLensRegion true
        (stop.F true z))
      q (n+2) S.a S.b S.u S.h S.R
      lam d e χ c ellU z

  let Hu (z : ℂ) :=
    (firstModeStoppedH
      stop q (n+2)
      S.a S.b S.u S.h S.R
      lam d e (e^8) χ c ellU z).ofLp

  have hqR : 0 < (q:ℝ) := by exact_mod_cast hq

  have hd : 0 < d := by
    unfold d
    positivity

  have hu : 0 < S.u := by
    linarith only [S.u_lower]

  have hRank :
      (q:ℝ)*lam = ((n+1:ℕ):ℝ) := by

    unfold lam
    field_simp [hqR.ne'] <;> ring

  -- Actual monic density is integrable.
  -- No homogeneous moment assumption.
  have hIc : Integrable
      (firstModeSourceDensity
        q (n+2) S.a S.b d e χ c) := by

    simpa only [pow_zero,one_mul] using
      (c81_literal_source_moment
        q d e S.a S.b χ hI c 0).1

  have hEnds :
      χ (-S.b)=S.a ∧ χ S.b=S.a :=
    ⟨HS.graph.left_end,HS.graph.right_end⟩

  have hCut : w ∉ curvedCut S.b χ := by

    intro hw
    apply hSrc
    rw [physicalMomentPoint_range_eq hEnds]
    exact Or.inl hw

  have hSphere :=
    actual_stopped_atlas_native_circle_row_sphere
      stop.E stop.N stop.R src true arc
      hParent X hRow

  have hCart : cartPoint (X w.im) w.im=w := by
    apply Complex.ext
    · rw [cartPoint_re,← hAt]
    · exact cartPoint_im _ _

  have hwCircle :
      ‖w-(stop.E true).chart.tip‖=e^8 := by

    have J := hSphere w.im hwY
    rw [hCart,hRad true] at J
    exact J

  have hwBall :
      w∈closedBall (stop.E true).chart.tip stop.Q.R := by

    rw [mem_closedBall,dist_eq_norm,hwCircle]
    exact hρR.le

  have hArgC :
      ContinuousAt (fun z => (stop.F true z).arg) w :=

    (Complex.continuousAt_arg hSlit).comp
      (C.forward w hwBall).1.continuousAt

  have hLabel :=
    endpointCircleLensRegion_eventually_const
      true hArgC hPos hNeg

  -- Analyticity of the actual monic Cauchy
  -- source at this regular off-source point.
  have hSu : ContinuousAt Su w := by

    apply continuousAt_pi.mpr
    intro j

    have J :=
      firstMode_fixed_lensRow_analyticAt
        (h := S.h) (R := S.R) (lam := lam)
        HS hd hu c ellU
        (endpointCircleLensRegion true
          (stop.F true w))
        hIc hSrc hIm (Or.inr hDom) j

    refine J.continuousAt.tendsto.congr' ?_

    filter_upwards [hLabel] with z hz

    simp only [Su,hz,d]

  -- Reuse the complete literal B61 producer.
  have hBanks :=
    firstMode_upper_right_circle_ordinary_banks
      (q := q) (p := n+2)
      (u := S.u) (h := S.h) (R := S.R)
      (lam := lam)

      stop c HS C

      (pow_pos he 8) hRad hρR hWidth
      hLower hUpper hOrder hSeparate
      hUC hClip src arc hParent X hRow
      hwY hX hAt hRight hLo hHi hCut
      hSu hPU hUnit

  -- Transfer its upper-level row to the
  -- calibrated C85 row, preserving parity.
  have hHScale (z : ℂ) :
      H i z = fun j => (l i*k)*Hu z j := by

    funext j

    dsimp only [H,Hu]

    rw [c86_stopped_calibrated_eq_parity_upper
      stop hu S.h_pos hRank c z]

    dsimp only [k]
    ring

  have hSScale (z : ℂ) :
      Sc i z = fun j => (l i*k)*Su z j := by

    funext j

    dsimp only [Sc,Su]

    rw [c86_lens_calibrated_eq_parity_upper
      hu S.h_pos hRank c _ z]

    dsimp only [k]
    ring

  have hBankScale (M : Mat) :

      Sc i w ᵥ* M =
        fun j => (l i*k)*(Su w ᵥ* M) j := by

    rw [hSScale w,c86_scale_vecMul]

  refine ⟨?_,?_,?_⟩

  · -- Actual western/inner boundary limit.
    apply tendsto_pi_nhds.mpr
    intro j

    have J :
        Tendsto Hu
          (𝓝[{z : ℂ | z.re<X z.im}] w)
          (𝓝 (Su w ᵥ* (PU w)⁻¹)) :=
      hBanks.1

    have T :=
      (tendsto_const_nhds (x := l i*k)).mul
        ((tendsto_pi_nhds.mp J) j)

    change Tendsto (fun z => H i z j) _
      (𝓝 ((Sc i w ᵥ* (PU w)⁻¹) j))

    rw [hBankScale]

    exact T.congr' (Eventually.of_forall
      (fun z => (congrFun (hHScale z) j).symm))

  · -- Actual eastern/outer boundary limit.
    apply tendsto_pi_nhds.mpr
    intro j

    have J :
        Tendsto Hu
          (𝓝[{z : ℂ | X z.im<z.re}] w)
          (𝓝 (Su w ᵥ*
            firstModeOuterModelInv S.a S.b d χ w)) :=
      hBanks.2.1

    have T :=
      (tendsto_const_nhds (x := l i*k)).mul
        ((tendsto_pi_nhds.mp J) j)

    change Tendsto (fun z => H i z j) _
      (𝓝 ((Sc i w ᵥ*
        firstModeOuterModelInv S.a S.b d χ w) j))

    rw [hBankScale]

    exact T.congr' (Eventually.of_forall
      (fun z => (congrFun (hHScale z) j).symm))

  · -- Algebraic B17 jump, now applied to
    -- the calibrated monic common S trace.
    obtain ⟨PV,hPV⟩ := hUnit

    have hPVinv :
        (↑PV⁻¹ : Mat)=(PU w)⁻¹ := by

      rw [Matrix.coe_units_inv,hPV]

    have hMatch :
        firstModeStoppedCircleMatching
          stop q S.a S.b S.u S.h S.R
          lam d e χ true w =
          (PV:Mat)*
            firstModeOuterModelInv S.a S.b d χ w := by

      change PU w*
        firstModeOuterModelInv S.a S.b d χ w = _

      rw [hPV]

    intro reverse
    dsimp only

    have J :=
      firstModeCircle_commonS_D9_jump
        (firstModeOuterUnit S.a S.b d χ w)
        PV (Sc i w) reverse

    dsimp only at J

    simpa only [
      Hin,Hout,
      firstModeStoppedCircleJump,
      hMatch,hPVinv,
      firstModeOuterUnit_inverse] using J

end
end Nuttall.DeficitII




