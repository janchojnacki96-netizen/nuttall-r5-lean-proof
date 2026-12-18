import Nuttall.DeficitICauchyActualCChartNativeFrame
import Nuttall.DeficitIIFirstModeLensForcing
import Nuttall.DeficitIISameStationaryShift
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Metric MeasureTheory
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.LensCommonCollar

open scoped BigOperators ENNReal

noncomputable section

set_option maxHeartbeats 800000

/-- C69: the two actual native upper collars.

    Retain the original inverse, exact model
    cutoff, frame constant and eighth-order
    radius. No new physical source is selected. -/
theorem c69_native_upper_collar_geometry
    (stop : D10ActualStoppedContour)
    {e lam B dlo dhi : ℝ}
    (S : TempoA16Saddle e lam)
    (z : ℂ)

    {FU Fc₁ Fc₂ : ℂ → ℂ}

    (U : PhysicalEndpointInverseCertificate
      (stop.E true).chart.tip FU
      stop.Q.R stop.Q.S dlo dhi stop.Q.K)

    (C : Chart stop.Q
      (stop.E true).chart.tip
      (stop.F true) Fc₁ Fc₂
      U.Z U.Z₁ 1)

    (he : 0 < e)
    (hB : 0 < B)

    -- Original frame construction receipts.
    (hRadius :
      (stop.E true).ρ = e^8)

    (hTip :
      (stop.E true).chart.tip =
        cartPoint S.a S.b)

    (hChartR :
      (stop.E true).chart.R = stop.Q.S)

    (hChartZ :
      (stop.E true).chart.Z = U.Z)

    (hCE :
      (stop.E true).C =
        max 1 ((9/8:ℝ)*‖U.Z₁ 0‖*stop.Q.C₁))

    (hStop : ∀ j : Bool,
      ((stop.E true).collar j).stop =
        stop.Q.C₁*e^8)

    -- Quantitative C65 displacement.
    (hVertical :
      (B^2/2)*e^2 ≤
        (c18W S.a S.b z).im-S.b)

    (hScale :
      2*stop.Q.V*stop.Q.C₁*e^6 ≤ B^2/4) :

    let E := stop.E true
    let w := c18W S.a S.b z
    let K := max 1 ((9/8:ℝ)*stop.Q.V*stop.Q.C₁)
    let δ := (B^2/4)*e^2

    let A (j : Bool) :=
      d10StoppedSource stop.E stop.N stop.R
        ⟨.inl (true,.inr (some j)),
          ⟨0,by change 0 < 1; decide⟩⟩

    -- Exact total native length.
    (∑ j : Bool,
      (volume : Measure ℝ).real (A j).support)
        = (E.collar false).len +
          (E.collar true).len ∧

    (E.collar false).len +
      (E.collar true).len ≤ 2*K*e^8 ∧

    -- Actual unit tangents, on native support.
    (∀ j s, s ∈ (A j).support →
      ‖(A j).tangent s‖ = 1) ∧

    -- Closed physical collar carriers.
    (∀ j v, v ∈ (A j).closedSource →
      ‖v-E.chart.tip‖ ≤
        stop.Q.V*stop.Q.C₁*e^8) ∧

    (∀ j v, v ∈ (A j).closedSource →
      δ ≤ ‖v-w‖) ∧

    (∀ j, w ∉ (A j).closedSource) := by

  classical
  intro E w K δ A

  change E.ρ = e^8 at hRadius
  change E.chart.tip = cartPoint S.a S.b at hTip
  change E.chart.R = stop.Q.S at hChartR
  change E.chart.Z = U.Z at hChartZ

  have hS : 0 < stop.Q.S :=
    stop.Q.t₀_pos.trans
      (stop.Q.t₀_lt_t₁.trans stop.Q.t₁_lt_S)

  have hδ : 0 < δ := by
    unfold δ
    positivity

  -- Uniform frame constant from the SAME
  -- actual inverse-chart derivative.
  have hSpeed : ‖U.Z₁ 0‖ ≤ stop.Q.V :=
    C.inverse_speed (mem_ball_self hS)

  have hFrame : E.C ≤ K := by

    change E.C =
      max 1 ((9/8:ℝ)*‖U.Z₁ 0‖*stop.Q.C₁)
      at hCE

    rw [hCE]

    exact max_le_max le_rfl
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          hSpeed (by norm_num))
        stop.Q.C₁_nonneg)

  have hLen (j : Bool) :
      (E.collar j).len ≤ K*e^8 := by

    calc
      _ ≤ E.C*E.ρ := E.len_bound j
      _ = E.C*e^8 := by rw [hRadius]
      _ ≤ _ :=
        mul_le_mul_of_nonneg_right
          hFrame (pow_nonneg he.le 8)

  -- The native frame keeps exactly one
  -- source for each original collar.
  have hSupport (j : Bool) :
      (A j).support =
        Icc 0 (E.collar j).len := by

    change
      (E.analyticSource (.inr (some j))).support
        = _

    rw [E.analyticSource_support]
    rfl

  have hMeasure (j : Bool) :
      (volume : Measure ℝ).real (A j).support =
        (E.collar j).len := by

    rw [hSupport j,
      Real.volume_real_Icc_of_le
        (E.collar j).finiteData.length_nonneg,
      sub_zero]

  have hSum :
      (∑ j : Bool,
        (volume : Measure ℝ).real (A j).support)
        =
      (E.collar false).len +
        (E.collar true).len := by

    simp only [Fintype.sum_bool,hMeasure]
    <;> ring

  have hTotal :
      (E.collar false).len +
        (E.collar true).len ≤ 2*K*e^8 := by

    linarith only [hLen false,hLen true]

  have hUnit (j : Bool) (s : ℝ)
      (hs : s ∈ (A j).support) :
      ‖(A j).tangent s‖ = 1 := by

    rw [hSupport j] at hs

    change
      ‖(E.analyticSource
        (.inr (some j))).tangent s‖ = 1

    rw [E.analyticSource_tangent
      (.inr (some j))
      (show s ∈ E.support (.inr (some j))
        from hs)]

    exact (E.collar j).finiteData.tangent_unit s hs

  -- Exact closed image of the original
  -- inverse-chart ray, including endpoints.
  have hImage (j : Bool) :
      (A j).closedSource =
        E.chart.point j ''
          Icc (E.collar j).start
            (E.collar j).stop := by

    change
      (E.analyticSource
        (.inr (some j))).closedSource = _

    exact E.collar_closedSource j

  have hDrift (j : Bool) (v : ℂ)
      (hv : v ∈ (A j).closedSource) :
      ‖v-E.chart.tip‖ ≤
        stop.Q.V*stop.Q.C₁*e^8 := by

    rw [hImage j] at hv

    obtain ⟨t,ht,rfl⟩ := hv

    have ht₀ : 0 ≤ t :=
      (E.collar j).start_mem.1.trans ht.1

    have htS : t ≤ stop.Q.S := by

      have H :=
        ht.2.trans (E.collar j).stop_mem.2

      rwa [hChartR] at H

    have htCut : t ≤ stop.Q.C₁*e^8 :=
      ht.2.trans_eq (hStop j)

    let p : ℂ :=
      cauchyAiryLensDirection j*(t:ℂ)

    have hp : ‖p‖ = t := by

      unfold p

      rw [norm_mul,cauchyAiryLensDirection_unit,
        one_mul,Complex.norm_real,
        Real.norm_eq_abs,abs_of_nonneg ht₀]

    have hDisk :
        p ∈ closedBall (0:ℂ) stop.Q.S := by

      rw [mem_closedBall,dist_zero_right,hp]

      exact htS

    have H :=
      C.distortion 0
        (mem_closedBall_self hS.le) p hDisk

    rw [C.zero,sub_zero,hp] at H

    rw [CauchyLensEndpointChart.point,hChartZ]

    calc
      _ ≤ stop.Q.V*t := H

      _ ≤ stop.Q.V*(stop.Q.C₁*e^8) :=
        mul_le_mul_of_nonneg_left
          htCut stop.Q.V_pos.le

      _ = _ := by ring

  -- The scalar guard already used in C65.
  -- No new radius comparison is required.
  have hScale' :
      stop.Q.V*stop.Q.C₁*e^6 ≤ B^2/4 := by

    have H :
        0 ≤ stop.Q.V*stop.Q.C₁*e^6 :=
      mul_nonneg
        (mul_nonneg stop.Q.V_pos.le
          stop.Q.C₁_nonneg)
        (pow_nonneg he.le 6)

    linarith only [hScale,H]

  have hDriftSmall :
      stop.Q.V*stop.Q.C₁*e^8 ≤ δ := by

    calc
      _ = (stop.Q.V*stop.Q.C₁*e^6)*e^2 :=
        by ring

      _ ≤ _ :=
        mul_le_mul_of_nonneg_right
          hScale' (sq_nonneg e)

  have hVertical' : 2*δ ≤ w.im-S.b := by

    calc
      _ = (B^2/2)*e^2 := by
        unfold δ
        ring

      _ ≤ _ := hVertical

  have hGap (j : Bool) (v : ℂ)
      (hv : v ∈ (A j).closedSource) :
      δ ≤ ‖v-w‖ := by

    have H :=
      (Complex.im_le_norm
        (v-E.chart.tip)).trans
          ((hDrift j v hv).trans hDriftSmall)

    rw [Complex.sub_im,hTip,cartPoint_im] at H

    have H' := Complex.im_le_norm (w-v)

    rw [Complex.sub_im,norm_sub_rev w v] at H'

    linarith only [hVertical',H,H']

  have hOff (j : Bool) :
      w ∉ (A j).closedSource := by

    intro hw

    have H := hGap j w hw

    rw [sub_self,norm_zero] at H

    exact (not_le_of_gt hδ) H

  exact ⟨hSum,hTotal,hUnit,
    hDrift,hGap,hOff⟩

end
end Nuttall.DeficitII
