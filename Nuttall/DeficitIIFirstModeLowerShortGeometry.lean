import Nuttall.DeficitIIFirstModeUpperParallelTestBudget
import Nuttall.DeficitIIFirstModeLensForcing
import Nuttall.DeficitICauchyActualRadialNativeCellProjections
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Metric MeasureTheory
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.LensCommonCollar
open Nuttall.DeficitI.LensEndpointAngles
open Nuttall.DeficitI.LensPhysicalOrientation
open scoped BigOperators ENNReal

noncomputable section

set_option maxHeartbeats 1000000

/-- Uniform opposite-tip room for the SAME
    actual stationary root.

    A18/D25 supplies the height of the cut.
    C65 supplies the upper saddle displacement. -/
theorem c71_uniform_lower_tip_room
    (A B : ℝ) (Q : Scales)
    (hA : 0 ≤ A) (hB : 0 < B) :

    ∃ εmax > 0,
    ∀ {e lam : ℝ}
      (S : TempoA16Saddle e lam) (z : ℂ),

      0 < e → e ≤ 1 → e < εmax →
      |S.a| ≤ A*e^3 →

      (7/16:ℝ)*‖z‖ ≤ ‖((B*e:ℝ):ℂ)‖ →

      z*tempoSaddleH
        S.a S.b S.u S.h S.R e (z^2) =
          ((B*e:ℝ):ℂ) →

      (3/2:ℝ) ≤ S.b ∧
      S.b ≤ (c18W S.a S.b z).im ∧
      2*Q.V*Q.C₁*e^8 ≤ 1 := by

  obtain ⟨r,hr,H65⟩ :=
    c65_uniform_vertical_displacement A B hA hB

  let T := 3*tempoA16L+A+3
  let P := 2*Q.V*Q.C₁

  have hT : 0 < T := by
    unfold T tempoA16L
    positivity

  have hP : 0 ≤ P :=
    mul_nonneg
      (mul_nonneg (by norm_num) Q.V_pos.le)
      Q.C₁_nonneg

  have hP' : 0 < P+1 := by linarith

  refine ⟨min r (min (1/(2*T)) (1/(P+1))),
    lt_min hr (lt_min (by positivity)
      (div_pos zero_lt_one hP')),?_⟩

  intro e lam S z he he1 hs ha hz hstat

  have hsr : e < r :=
    hs.trans_le (min_le_left _ _)

  have hsT : e < 1/(2*T) :=
    hs.trans_le
      ((min_le_right _ _).trans (min_le_left _ _))

  have hsP : e < 1/(P+1) :=
    hs.trans_le
      ((min_le_right _ _).trans (min_le_right _ _))

  have hTe : T*e ≤ 1/2 := by
    have H :=
      (lt_div_iff₀ (show 0 < 2*T by positivity)).mp hsT
    nlinarith only [H]

  have hDist :=
    a18_saddle_dist_le S he.le he1 hA ha

  have hb₀ :=
    (dist_pi_le_iff (mul_nonneg hT.le he.le)).mp
      hDist (1:Fin 7)

  have hb : |S.b-2| ≤ T*e := by
    simpa [a18Parameters,a18P0,Real.dist_eq,T]
      using hb₀

  have hbLo : (3/2:ℝ) ≤ S.b := by
    linarith only [(abs_le.mp hb).1,hTe]

  have hVertical :=
    H65 S z he he1 hsr ha hz hstat

  have hTop : S.b ≤ (c18W S.a S.b z).im := by
    have H : 0 ≤ (B^2/2)*e^2 := by positivity
    linarith only [hVertical,H]

  have h7 : e^7 ≤ 1 := by
    simpa using pow_le_pow_left₀ he.le he1 7

  have h8 : e^8 ≤ e := by
    calc
      _ = e*e^7 := by ring
      _ ≤ e*1 := mul_le_mul_of_nonneg_left h7 he.le
      _ = _ := mul_one e

  have hPe : P*e ≤ 1 := by
    have H := (lt_div_iff₀ hP').mp hsP
    nlinarith only [H,he]

  exact ⟨hbLo,hTop,
    (mul_le_mul_of_nonneg_left h8 hP).trans hPe⟩

abbrev C71LowerShortIndex
    (stop : D10ActualStoppedContour) :=
  (Σ right : Bool,
    Fin (stop.R right (.inl (false,false))
      ).cells.count) ⊕ Bool

def c71LowerShortNativeIndex
    (stop : D10ActualStoppedContour) :
    C71LowerShortIndex stop →
      D8StoppedArcIndex stop.E stop.N stop.R

  | .inl ⟨right,k⟩ =>
      ⟨.inr (right,.inl (false,false)),k⟩
  | .inr j =>
      ⟨.inl (false,.inr (some j)),
        ⟨0,by change 0 < 1; decide⟩⟩

/-- Only the two lower turns and two lower
    collars, evaluated at the UPPER saddle.

    All closed carriers remain those of stop. -/
theorem c71_native_lower_short_geometry
    (stop : D10ActualStoppedContour)
    {e lam dlo dhi : ℝ}
    (S : TempoA16Saddle e lam) (z : ℂ)
    (cut : Bool → ℝ)
    {FL Fc₁ Fc₂ : ℂ → ℂ}

    (D : PhysicalEndpointInverseCertificate
      (stop.E false).chart.tip FL
      stop.Q.R stop.Q.S dlo dhi stop.Q.K)

    (C : Chart stop.Q (stop.E false).chart.tip
      (stop.F false) Fc₁ Fc₂ D.Z D.Z₁ (-1))

    (he : 0 < e)
    (hdlo : 0 < dlo) (hdhi : 0 < dhi)
    (hRadius : (stop.E false).ρ = e^8)
    (hTip : (stop.E false).chart.tip =
      cartPoint S.a (-S.b))
    (hChartZ : (stop.E false).chart.Z = D.Z)
    (hCE : (stop.E false).C =
      max 1 ((9/8:ℝ)*‖D.Z₁ 0‖*stop.Q.C₁))
    (hStop : ∀ j,
      ((stop.E false).collar j).stop =
        stop.Q.C₁*e^8)
    (hSmall : 2*stop.Q.c₁ ≤ stop.Q.C₁)

    (hCut : ∀ right,
      cut right ∈ Icc
        (2*(stop.Q.C₁*e^8)) stop.Q.upper)

    (hLiteral : ∀ right : Bool,
      (stop.R right (.inl (false,false))
        ).StoppedRadialLiteral
          D (endpointLensUpper false right)
          false (stop.E false).ρ
          stop.Q.c₁ stop.Q.C₁ (cut right))

    -- Output of c71_uniform_lower_tip_room.
    (hRoom : (3/2:ℝ) ≤ S.b ∧
      S.b ≤ (c18W S.a S.b z).im ∧
      2*stop.Q.V*stop.Q.C₁*e^8 ≤ 1) :

    let w := c18W S.a S.b z
    let V := d8LensTurnSpeedCap dlo
    let K := max 1 ((9/8:ℝ)*stop.Q.V*stop.Q.C₁)

    let I := C71LowerShortIndex stop
    let A (i : I) :=
      d10StoppedSource stop.E stop.N stop.R
        (c71LowerShortNativeIndex stop i)

    (∀ i, volume (A i).support ≠ ∞) ∧

    (∀ i s, s ∈ (A i).support →
      ‖(A i).tangent s‖ = 1) ∧

    ((∑ i : I,
        (volume : Measure ℝ).real (A i).support)
      =
      (∑ right : Bool,
        (stop.R right (.inl (false,false))
          ).parentLength)
      + ((stop.E false).collar false).len
      + ((stop.E false).collar true).len) ∧

    (∑ i : I,
      (volume : Measure ℝ).real (A i).support)
        ≤ 2*(V*stop.Q.C₁+K)*e^8 ∧

    (∀ i v, v ∈ (A i).closedSource →
      (2:ℝ) ≤ ‖v-w‖) ∧

    (∀ i, w ∉ (A i).closedSource) := by

  classical
  intro w V K I A

  let d := stop.Q.C₁*e^8

  have hρ : 0 < e^8 := pow_pos he 8

  have hC : 0 < stop.Q.C₁ := by
    linarith only [stop.Q.c₁_pos,hSmall]

  have hd : 0 < d := mul_pos hC hρ

  have hUpper : stop.Q.upper < stop.Q.S := by
    unfold Scales.upper
    linarith only [stop.Q.t₁_lt_S]

  have hCap : 2*d < stop.Q.S :=
    ((hCut false).1.trans (hCut false).2).trans_lt
      hUpper

  have hS : 0 < stop.Q.S :=
    (show 0 < 2*d by positivity).trans hCap

  have hLit (right : Bool) :
      (stop.R right (.inl (false,false))
        ).StoppedRadialLiteral
          D (endpointLensUpper false right)
          false (e^8) stop.Q.c₁ stop.Q.C₁
          (cut right) := by
    simpa only [hRadius] using hLiteral right

  -- Exact turn length and its native sum.
  have hTurn (right : Bool) :
      let R := stop.R right (.inl (false,false))
      (∑ _ : Fin R.cells.count, R.length)
        = R.parentLength ∧
      R.parentLength ≤ V*d := by

    intro R

    let j := endpointLensUpper false right
    let ψ := fun t => D.Z
      (lensTransition (e^8)
        stop.Q.c₁ stop.Q.C₁ j t)
    let u := d8PhysicalLensTurnD
      D.Z₁ (e^8) stop.Q.c₁ stop.Q.C₁ j
    let L := cauchyCurveArclength u d (2*d)

    have HL : R.LiteralParent
        (cauchyCurveArclengthParam
          ψ u d (d/2) stop.Q.S)
        (cauchyCurveArclengthTangent
          u d (d/2) stop.Q.S)
        (d8LensSubdivisionCurvature
          dlo dhi stop.Q.K (e^8) stop.Q.C₁)
        L :=
      hLit right

    have HR := D.regular_lensTurn j
      hρ stop.Q.c₁_pos hC hSmall
      hdlo hdhi hCap

    rw [HL.parentLength]

    refine ⟨c59_literal_parent_length_sum R HL,?_⟩

    calc
      L ≤ V*(2*d-d) := HR.length_bounds.2
      _ = _ := by ring

  -- Exact native lengths, including the collars.
  have hTurnVol (right : Bool) :
      let R := stop.R right (.inl (false,false))
      (∑ k : Fin R.cells.count,
        (volume : Measure ℝ).real
          (A (.inl ⟨right,k⟩)).support)
        = R.parentLength := by

    intro R

    calc
      _ = ∑ _ : Fin R.cells.count, R.length := by
        apply Finset.sum_congr rfl
        intro k _
        exact (c59_lip_support_receipt stop
          ⟨.inr (right,.inl (false,false)),k⟩
          ).2.2.1
      _ = _ := (hTurn right).1

  have hCollarVol (j : Bool) :
      (volume : Measure ℝ).real
        (A (.inr j)).support =
          ((stop.E false).collar j).len :=
    (c59_lip_support_receipt stop
      ⟨.inl (false,.inr (some j)),
        ⟨0,by change 0 < 1; decide⟩⟩).2.2.1

  have hFrame : (stop.E false).C ≤ K := by
    rw [hCE]
    exact max_le_max le_rfl
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (C.inverse_speed (mem_ball_self hS))
          (by norm_num))
        stop.Q.C₁_nonneg)

  have hCollarLen (j : Bool) :
      ((stop.E false).collar j).len ≤ K*e^8 := by
    calc
      _ ≤ (stop.E false).C*(stop.E false).ρ :=
        (stop.E false).len_bound j
      _ ≤ _ := by
        rw [hRadius]
        exact mul_le_mul_of_nonneg_right hFrame hρ.le

  have hSum :
      (∑ i : I,
        (volume : Measure ℝ).real (A i).support)
      =
      (∑ right : Bool,
        (stop.R right (.inl (false,false))
          ).parentLength)
      + ((stop.E false).collar false).len
      + ((stop.E false).collar true).len := by
    dsimp only [I]
    rw [Fintype.sum_sum_type,Fintype.sum_sigma]
    simp only [hTurnVol,Fintype.sum_bool,hCollarVol]
    <;> ring

  have hTotal :
      (∑ i : I,
        (volume : Measure ℝ).real (A i).support)
        ≤ 2*(V*stop.Q.C₁+K)*e^8 := by
    rw [hSum,Fintype.sum_bool]
    dsimp only [d] at hTurn
    linarith only [(hTurn true).2,(hTurn false).2,
      hCollarLen true,hCollarLen false]

  -- BOTH families are contained in the image
  -- of the same lower inverse disk of radius 2*d.
  have hModel (i : I) (v : ℂ)
      (hv : v ∈ (A i).closedSource) :
      ∃ p : ℂ, ‖p‖ ≤ 2*d ∧ D.Z p = v := by

    rcases i with ⟨right,k⟩|j

    · change v ∈
        ((stop.R right (.inl (false,false))
          ).cells.source k).closedSource at hv

      have H :=
        (hLit right).source_subset_ownLiteralInterval
          (q := stop.Q) k hρ hC hdlo hdhi
          hSmall (hCut right) hv

      obtain ⟨t,ht,htv⟩ := H

      refine ⟨lensTransition (e^8)
        stop.Q.c₁ stop.Q.C₁
        (endpointLensUpper false right) t,?_,htv⟩

      have ht₀ : 0 ≤ t := hd.le.trans ht.1

      rw [show ‖lensTransition (e^8)
          stop.Q.c₁ stop.Q.C₁
          (endpointLensUpper false right) t‖ = t
        from lensPoint_norm _ _ _ ht₀]

      exact ht.2

    · change v ∈ ((stop.E false).analyticSource
        (.inr (some j))).closedSource at hv

      rw [(stop.E false).collar_closedSource j] at hv

      obtain ⟨t,ht,htv⟩ := hv

      have ht₀ : 0 ≤ t :=
        ((stop.E false).collar j).start_mem.1.trans ht.1

      have ht₁ : t ≤ d :=
        ht.2.trans_eq (hStop j)

      refine ⟨cauchyAiryLensDirection j*(t:ℂ),?_,?_⟩

      · rw [norm_mul,cauchyAiryLensDirection_unit,
          one_mul,Complex.norm_real,
          Real.norm_eq_abs,abs_of_nonneg ht₀]
        linarith only [ht₁,hd]

      · change (stop.E false).chart.Z
          (cauchyAiryLensDirection j*(t:ℂ)) = v at htv
        rwa [hChartZ] at htv

  -- One opposite-tip clearance proof for all
  -- four short lower families.
  have hGap (i : I) (v : ℂ)
      (hv : v ∈ (A i).closedSource) :
      (2:ℝ) ≤ ‖v-w‖ := by

    obtain ⟨p,hp,hpv⟩ := hModel i v hv

    have hDisk : p ∈ closedBall (0:ℂ) stop.Q.S := by
      rw [mem_closedBall,dist_zero_right]
      exact hp.trans hCap.le

    have H := C.distortion 0
      (mem_closedBall_self hS.le) p hDisk

    rw [C.zero,sub_zero,hpv] at H

    have hDrift :
        ‖v-(stop.E false).chart.tip‖ ≤ 1 := by
      calc
        _ ≤ stop.Q.V*‖p‖ := H
        _ ≤ stop.Q.V*(2*d) :=
          mul_le_mul_of_nonneg_left hp stop.Q.V_pos.le
        _ = 2*stop.Q.V*stop.Q.C₁*e^8 :=
          by dsimp [d]; ring
        _ ≤ 1 := hRoom.2.2

    have H₁ :=
      (Complex.im_le_norm
        (v-(stop.E false).chart.tip)).trans hDrift

    rw [Complex.sub_im,hTip,cartPoint_im] at H₁

    have H₂ := Complex.im_le_norm (w-v)
    rw [Complex.sub_im,norm_sub_rev w v] at H₂

    linarith only [hRoom.1,hRoom.2.1,H₁,H₂]

  have hFinite (i : I) :
      volume (A i).support ≠ ∞ := by
    rcases i with ⟨right,k⟩|j
    · exact (c59_lip_support_receipt stop
        ⟨.inr (right,.inl (false,false)),k⟩).2.1
    · exact (c59_lip_support_receipt stop
        ⟨.inl (false,.inr (some j)),
          ⟨0,by change 0 < 1; decide⟩⟩).2.1

  have hUnit (i : I) (s : ℝ)
      (hs : s ∈ (A i).support) :
      ‖(A i).tangent s‖ = 1 := by

    rcases i with ⟨right,k⟩|j

    · let R := stop.R right (.inl (false,false))
      change s ∈ (R.cells.source k).support at hs
      change ‖(R.cells.source k).tangent s‖ = 1
      rw [(R.chart k).tangent hs]
      exact (R.chart k).shortData.unit s
        ((R.chart k).support ▸ hs)

    · let E := stop.E false
      change s ∈ E.support (.inr (some j)) at hs
      change ‖(E.analyticSource
        (.inr (some j))).tangent s‖ = 1
      rw [E.analyticSource_tangent (.inr (some j)) hs]
      exact (E.collar j).finiteData.tangent_unit s hs

  refine ⟨hFinite,hUnit,hSum,hTotal,hGap,?_⟩

  intro i hi
  have H := hGap i w hi
  rw [sub_self,norm_zero] at H
  norm_num at H

end
end Nuttall.DeficitII
