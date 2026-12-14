import Nuttall.DeficitIIFirstModeMonicOldKBanks
import Nuttall.DeficitIIFirstModeOldKInsideTransfer
import Nuttall.DeficitIIFirstModeInsideKCircleLabels
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Filter MeasureTheory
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

open scoped Topology Matrix BigOperators

noncomputable section

set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false

/-- Actual monic CD matrix on regular old K,
    strictly inside the original upper disk.

    C88 supplies the opened monic rows.
    B45 supplies the actual Airy banks.
    B46 cancels their identical core jumps.

    The physical phase rank is n+1,
    while each coefficient vector has n+2 entries.

    No moment determinant or global
    representation assumption is used. -/
theorem c89_monic_upper_inside_K_common_banks
    (stop : D10ActualStoppedContour)
    (q n : ℕ)

    {e Xr L η B K : ℝ}

    (S : TempoA16Saddle e
      (((n+1:ℕ):ℝ)/(q:ℝ)))

    (χ χ₂ : ℝ → ℝ)
    {U W : Set ℂ}

    (HS : SzegoLocalTubeData
      S.a S.b Xr L η B K χ (deriv χ)
      (firstModeLog (4*(q:ℝ)*e)) U
      (firstModeLogDomain (4*(q:ℝ)*e)) W)

    (hq : 0<q)
    (he : 0<e)

    (hI : ∀ j : ℕ,
      Integrable (firstModeMonomialDensity
        q j S.a S.b (4*(q:ℝ)*e) e χ))

    (hDX : ∀ s∈Ioo (-S.b) S.b,
      HasDerivAt χ (deriv χ s) s)

    (hDC : ContinuousOn
      (deriv χ) (Ioo (-S.b) S.b))

    (hD₂ : ∀ s∈Ioo (-S.b) S.b,
      HasDerivAt (deriv χ) (χ₂ s) s)

    -- Original physical endpoint certificate.
    {Lc F₁ F₂ : ℂ → ℂ}
    {dlo dhi : ℝ}

    (D : PhysicalEndpointInverseCertificate
      (cartPoint S.a S.b) Lc
      stop.Q.R stop.Q.S dlo dhi stop.Q.K)

    (C : Chart stop.Q
      (stop.E true).chart.tip
      (stop.F true) F₁ F₂
      (stop.E true).chart.Z D.Z₁ 1)

    (hZ :
      (stop.E true).chart.Z=D.Z)

    (hTip : ∀ tip,
      (stop.E tip).chart.tip =
        cartPoint S.a
          (if tip then S.b else -S.b))

    (hRad : ∀ tip,
      (stop.E tip).ρ=e^8)

    -- Existing B45 geometric inputs.
    (hρb : e^8<S.b)
    (hdhi : 0<dhi)
    (hρR : 2*e^8≤ stop.Q.R)
    (hρS : stop.Q.U*(2*e^8)≤ stop.Q.S)
    (hSmall :
      stop.Q.K*(2*e^8)≤ stop.Q.V⁻¹/8)

    (hAxis : ∀ r∈Icc 0 stop.Q.S,
      D.Z (-(r:ℂ))∈curvedCut S.b χ)

    (hSingle : ∃ v : ℂ,
      curvedCut S.b χ ∩
        {z : ℂ |
          ‖z-cartPoint S.a S.b‖=e^8}={v})

    -- Regular point of the ORIGINAL cut.
    {y : ℝ}
    (hy : y∈Ioo (-S.b) S.b)

    (hNear :
      ‖cartPoint (χ y) y-
        cartPoint S.a S.b‖<e^8) :

    let d := 4*(q:ℝ)*e

    let ℓ := tempoD10Functional
      q d e S.a S.b χ hI

    let k := cartPoint (χ y) y

    let H :=
      c85StoppedCDMatrix stop q n S χ ℓ

    let west :=
      𝓝[betweenCuts S.a S.b χ] k

    let east :=
      𝓝[rightPatch S.a S.b χ] k

    ∃ M : Mat2,

      Tendsto H west (𝓝 M) ∧
      Tendsto H east (𝓝 M) := by

  classical

  intro d ℓ k H west east

  let lam := ((n+1:ℕ):ℝ)/(q:ℝ)

  let ell := calibratedMellinLevel
    S.a S.u S.h S.R lam e

  let φ (z : ℂ) :=
    phaseWithRoot S.a S.u S.h S.R lam e z
      (curvedRoot S.a S.b χ z)

  let PU := firstModeUpperCircleValue
    (q:ℝ) (e^8) S.a S.b d χ
    (stop.F true) φ

  have hqR : 0<(q:ℝ) := by
    exact_mod_cast hq

  have hd : 0<d := by
    unfold d
    positivity

  have hu : 0<S.u := by
    linarith only [S.u_lower]

  have hρ : 0<e^8 :=
    pow_pos he 8

  have hRank :
      (q:ℝ)*lam=((n+1:ℕ):ℝ) := by

    unfold lam
    field_simp [hqR.ne'] <;> ring

  have hR :
      2/S.R=1+e*(Real.log S.u+1-
        (9/4-2*Real.log 2)) := by

    simpa [tempoSaddleC] using S.solve

  -- Retain the actual endpoint chart.
  have hCenter :
      (stop.E true).chart.tip =
        cartPoint S.a S.b := by

    simpa only [if_true] using hTip true

  have CU : Chart stop.Q
      (cartPoint S.a S.b)
      (stop.F true) F₁ F₂
      D.Z D.Z₁ 1 := by

    have Cfixed : Chart stop.Q (stop.E true).chart.tip
        (stop.F true) F₁ F₂ D.Z D.Z₁ 1 := by
      simpa only [hZ] using C
    exact (congrArg (fun tip => Chart stop.Q tip
      (stop.F true) F₁ F₂ D.Z D.Z₁ 1) hCenter).mp Cfixed

  have hIn :
      ‖k-(stop.E true).chart.tip‖ <
        (stop.E true).ρ := by

    rw [hCenter,hRad true]
    exact hNear

  -- Opposite disk clearance is derived,
  -- not an additional geometric premise.
  have hYgap :
      |y-S.b|<e^8 := by

    have J := Complex.abs_im_le_norm
      (k-cartPoint S.a S.b)

    rw [Complex.sub_im,
      show k.im=y from cartPoint_im _ _,
      cartPoint_im] at J

    exact J.trans_lt hNear

  have hOther :
      (stop.E false).ρ <
        ‖k-(stop.E false).chart.tip‖ := by

    have hY := (abs_lt.mp hYgap).1

    have J := Complex.im_le_norm
      (k-cartPoint S.a (-S.b))

    rw [Complex.sub_im,
      show k.im=y from cartPoint_im _ _,
      cartPoint_im] at J

    simp only [hTip false,hRad false,
      Bool.false_eq_true,if_false]

    linarith only [J,hY,hρb]

  -- Actual B46 selectors from the original
  -- negative-axis chart admission.
  obtain ⟨hLW,hLE⟩ :=
    firstMode_inside_K_circle_labels
      (ρ:=e^8)
      (χ:=χ) (y:=y)
      true CU hρ hρR hρS S.b_pos
      ⟨HS.graph.left_end,
       HS.graph.right_end⟩
      HS.graph.graph_cont
      hAxis hy hNear hSingle

  -- B45: genuine parametrix bank limits.
  -- In particular, both limiting matrices
  -- are invertible by the existing Airy proof.
  have hP :
      FirstModeKParametrixBanks
        PU S.a S.b d χ y := by

    exact
      firstMode_upper_inside_K_parametrix_banks
        (q:=(q:ℝ))
        (ρ:=e^8)
        (d:=d)
        (φ:=φ)
        (V:=firstModeLogDomain d)
        (y:=y)
        stop D CU hqR hd HS hy
        hρ hdhi hρR hρS hSmall
        hAxis hSingle hNear

  -- Both rows of the SAME C85 matrix.
  let Row (i : Fin 2) (z : ℂ) :=
    (firstModeStoppedH
      stop q (n+2)
      S.a S.b S.u S.h S.R
      lam d e (e^8) χ
      (c81CDCoeff ℓ n i) ell z).ofLp

  have hRows (i : Fin 2) :

      ∃ v : Row2,

        Tendsto (Row i) west (𝓝 v) ∧
        Tendsto (Row i) east (𝓝 v) := by

    let c := c81CDCoeff ℓ n i

    -- Actual monic density, not a
    -- homogeneous annihilator.
    have hIc : Integrable
        (firstModeSourceDensity
          q (n+2) S.a S.b d e χ c) := by

      simpa only [pow_zero,one_mul] using
        (c81_literal_source_moment
          q d e S.a S.b χ hI c 0).1

    -- C88: actual opened banks.
    -- p=n+1 and m=n+2 remain distinct.
    have hOpened :=
      c88_opened_K_calibrated_banks
        (q:=q) (p:=n+1) (m:=n+2)
        (a:=S.a) (b:=S.b)
        (u:=S.u) (h:=S.h) (R:=S.R)
        (lam:=lam) (d:=d) (e:=e)
        (V:=firstModeLogDomain d)
        (y:=y)

        c HS hu S.h_pos hd
        S.a_eq S.b_eq

        hRank hR hDX hDC hD₂ hIc hy

    -- B46: cancel the two identical
    -- weighted core jumps and transfer
    -- to the literal stopped upper branch.
    exact
      firstMode_stopped_inside_K_common_banks_of_labels
        (q:=q) (p:=n+2)
        (a:=S.a) (b:=S.b)
        (u:=S.u) (h:=S.h) (R:=S.R)
        (lam:=lam) (d:=d) (ε:=e)
        (χ:=χ) (y:=y)

        stop c ell true

        hIn hOther hLW hLE hP hOpened

  choose v hWest hEast using hRows

  -- Preserve the exact C81/C85 left gauge.
  let l (i : Fin 2) :=
    cdTempoLeftGauge ((q:ℂ)*ell/2) i i

  let M : Mat2 :=
    fun i j => l i*v i j

  refine ⟨M,?_,?_⟩

  · -- All four western matrix coordinates.
    apply tendsto_pi_nhds.mpr
    intro i

    apply tendsto_pi_nhds.mpr
    intro j

    change Tendsto
      (fun z => l i*Row i z j)
      west (𝓝 (l i*v i j))

    exact
      (tendsto_const_nhds (x:=l i)).mul
        ((tendsto_pi_nhds.mp (hWest i)) j)

  · -- All four eastern coordinates converge
    -- to exactly the SAME matrix.
    apply tendsto_pi_nhds.mpr
    intro i

    apply tendsto_pi_nhds.mpr
    intro j

    change Tendsto
      (fun z => l i*Row i z j)
      east (𝓝 (l i*v i j))

    exact
      (tendsto_const_nhds (x:=l i)).mul
        ((tendsto_pi_nhds.mp (hEast i)) j)

end
end Nuttall.DeficitII
