import Nuttall.DeficitIIFirstModeUpperTurnGeometry
import Nuttall.DeficitIIFirstModeUpperParallelTestNorm
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set MeasureTheory Filter
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.LensCommonCollar
open Nuttall.DeficitI.LensEndpointAngles
open Nuttall.DeficitI.LensPhysicalOrientation

open scoped BigOperators ENNReal

noncomputable section

set_option maxHeartbeats 1000000

/-- Apply the verified C67 normalization
    to a finite family with unit tangents
    and a common positive clearance. -/
theorem c70_test_budget_of_length
    {ι : Type*} [Fintype ι]
    (A : ι → CauchyAnalyticSource)
    (σ : ι → ℂ)
    (w : ℂ)
    {δ L : ℝ}
    (hδ : 0 < δ)
    (hσ : ∀ i, ‖σ i‖ = 1)
    (hFinite : ∀ i, volume (A i).support ≠ ∞)
    (hUnit : ∀ i s, s ∈ (A i).support →
      ‖(A i).tangent s‖ = 1)
    (hGap : ∀ i v, v ∈ (A i).closedSource →
      δ ≤ ‖v-w‖)
    (hLength :
      (∑ i, (volume : Measure ℝ).real
        (A i).support) ≤ L) :

    ∃ hw : ∀ i, w ∉ (A i).closedSource,

      ‖c56ContourTest A σ w hw‖^2 ≤
        (4*Real.pi^2)⁻¹*(1/δ^2)*L := by

  classical

  have hw (i : ι) :
      w ∉ (A i).closedSource := by

    intro H
    have J := hGap i w H
    rw [sub_self,norm_zero] at J
    exact (not_le_of_gt hδ) J

  have hCell (i : ι) :

      (∫ s in (A i).support,
        ‖(A i).tangent s‖^2 /
          ‖(A i).point s-w‖^2)
      ≤
      (1/δ^2)*
        (volume : Measure ℝ).real
          (A i).support := by

    have H :
        (∫ s in (A i).support,
          ‖(A i).tangent s‖^2 /
            ‖(A i).point s-w‖^2)
        ≤ ∫ _s in (A i).support, 1/δ^2 := by

      apply integral_mono_of_nonneg

      · exact ae_of_all _ (fun s => by positivity)

      · exact integrableOn_const (hFinite i)

      · filter_upwards [
          ae_restrict_mem (A i).support_measurable]
          with s hs

        have hp :
            (A i).point s ∈
              (A i).closedSource :=
          subset_closure ⟨s,hs,rfl⟩

        have hd := hGap i ((A i).point s) hp

        rw [hUnit i s hs,one_pow]

        exact div_le_div_of_nonneg_left
          (by norm_num)
          (pow_pos hδ 2)
          (pow_le_pow_left₀ hδ.le hd 2)

    rw [setIntegral_const,smul_eq_mul] at H

    simpa only [mul_comm] using H

  refine ⟨hw,?_⟩

  rw [c67_contour_test_norm_sq_eq_energy
    A σ w hw hσ]

  calc
    _ ≤ (4*Real.pi^2)⁻¹ *
        (∑ i, (1/δ^2)*
          (volume : Measure ℝ).real
            (A i).support) :=

      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum
          (fun i _ => hCell i))
        (by positivity)

    _ = (4*Real.pi^2)⁻¹ *
        ((1/δ^2)*
          (∑ i, (volume : Measure ℝ).real
            (A i).support)) := by

      simp only [Finset.mul_sum]

    _ ≤ _ := by

      rw [mul_assoc]

      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left
          hLength (by positivity))
        (by positivity)

/-- Both upper turns and both original
    upper collar fibres, without padding. -/
abbrev C70UpperShortIndex
    (stop : D10ActualStoppedContour) :=
  (Σ right : Bool,
    Fin (stop.R right (.inl (true,false))
      ).cells.count) ⊕ Bool

def c70UpperShortNativeIndex
    (stop : D10ActualStoppedContour) :
    C70UpperShortIndex stop →
      D8StoppedArcIndex stop.E stop.N stop.R

  | .inl ⟨right,k⟩ =>
      ⟨.inr (right,.inl (true,false)),k⟩

  | .inr j =>
      ⟨.inl (true,.inr (some j)),
        ⟨0,by change 0 < 1; decide⟩⟩

/-- C70: the common actual upper short-arc
    test. C68 is invoked directly; C69
    supplies only its exact retained receipts. -/
theorem c70_native_upper_short_test_budget
    (stop : D10ActualStoppedContour)
    {e lam B dlo dhi : ℝ}
    (S : TempoA16Saddle e lam)
    (z : ℂ)
    (circle : Bool → ℝ)
    (cut : Bool → ℝ)

    {FU Fc₁ Fc₂ : ℂ → ℂ}

    (U : PhysicalEndpointInverseCertificate
      (stop.E true).chart.tip FU
      stop.Q.R stop.Q.S dlo dhi stop.Q.K)

    (C : Chart stop.Q
      (stop.E true).chart.tip
      (stop.F true) Fc₁ Fc₂ U.Z U.Z₁ 1)

    (hB : 0 < B)
    (he : 0 < e)
    (hdlo : 0 < dlo)
    (hdhi : 0 < dhi)

    (hRadius : (stop.E true).ρ = e^8)

    (hTip : (stop.E true).chart.tip =
      cartPoint S.a S.b)

    (hρadm : e^8 ∈ Ioc 0 stop.Q.ρmax)

    (hSmall : 2*stop.Q.c₁ ≤ stop.Q.C₁)

    (hLiteral : ∀ right : Bool,
      (stop.R right (.inl (true,false))
        ).StoppedRadialLiteral
          U (endpointLensUpper true right)
          false (stop.E true).ρ
          stop.Q.c₁ stop.Q.C₁ (cut right))

    (hVertical :
      (B^2/2)*e^2 ≤
        (c18W S.a S.b z).im-S.b)

    (hScale :
      2*stop.Q.V*stop.Q.C₁*e^6 ≤ B^2/4) :

    let w := c18W S.a S.b z
    let V := d8LensTurnSpeedCap dlo
    let K := max 1 ((9/8:ℝ)*stop.Q.V*stop.Q.C₁)
    let δ := (B^2/4)*e^2

    let A (i : C70UpperShortIndex stop) :=
      d10StoppedSource stop.E stop.N stop.R
        (c70UpperShortNativeIndex stop i)

    let σ (i : C70UpperShortIndex stop) : ℂ :=
      (d10StoppedOrientation
        (E := stop.E)
        (N := stop.N)
        (R := stop.R)
        circle
        (fun _ => d8StoppedLipParent_direction)
        (c70UpperShortNativeIndex stop i) : ℝ)

    -- Exact length outputs of C69.
    ((∑ j : Bool,
        (volume : Measure ℝ).real
          (A (.inr j)).support)
      = ((stop.E true).collar false).len +
        ((stop.E true).collar true).len) →

    (((stop.E true).collar false).len +
      ((stop.E true).collar true).len
        ≤ 2*K*e^8) →

    -- Exact tangent and clearance outputs of C69.
    (∀ j s, s ∈ (A (.inr j)).support →
      ‖(A (.inr j)).tangent s‖ = 1) →

    (∀ j v, v ∈ (A (.inr j)).closedSource →
      δ ≤ ‖v-w‖) →

    ∃ hw : ∀ i, w ∉ (A i).closedSource,

      ‖c56ContourTest A σ w hw‖^2 ≤
        (8*(V*stop.Q.C₁+K)/
          (Real.pi^2*B^4))*e^4 := by

  classical

  intro w V K δ A σ
    hCollarSum hCollarLen
    hCollarUnit hCollarGap

  -- Verified C68, separately on both banks.
  have hTurn (right : Bool) :=
    c68_native_upper_turn_geometry
      (B := B) (E := cut right)
      stop S z right U C
      hB he hdlo hdhi hRadius hTip
      hρadm hSmall (hLiteral right)
      hVertical hScale

  have hTurnLen (right : Bool) :

      (∑ k : Fin
        (stop.R right (.inl (true,false))
          ).cells.count,
        (volume : Measure ℝ).real
          (A (.inl ⟨right,k⟩)).support)
      ≤ V*stop.Q.C₁*e^8 :=

    (hTurn right).1.trans_le
      (hTurn right).2.2.1

  have hLength :

      (∑ i : C70UpperShortIndex stop,
        (volume : Measure ℝ).real
          (A i).support)
      ≤ 2*(V*stop.Q.C₁+K)*e^8 := by

    calc
      _ =
        (∑ right : Bool,
          ∑ k : Fin
            (stop.R right (.inl (true,false))
              ).cells.count,
            (volume : Measure ℝ).real
              (A (.inl ⟨right,k⟩)).support)
        +
        (∑ j : Bool,
          (volume : Measure ℝ).real
            (A (.inr j)).support) := by

        rw [Fintype.sum_sum_type,
          Fintype.sum_sigma]

      _ ≤ (∑ _ : Bool, V*stop.Q.C₁*e^8)
          + 2*K*e^8 :=

        add_le_add
          (Finset.sum_le_sum
            (fun right _ => hTurnLen right))
          (hCollarSum.trans_le hCollarLen)

      _ = _ := by
        rw [Fintype.sum_bool]
        ring

  -- Both upper radial and collar
  -- orientations are literally -1.
  have hσ (i : C70UpperShortIndex stop) :
      ‖σ i‖ = 1 := by

    have H : σ i = ((-1:ℝ):ℂ) := by
      rcases i with ⟨right,k⟩|j <;> rfl

    rw [H,Complex.norm_real,Real.norm_eq_abs]
    norm_num

  -- Existing C59 finite native supports.
  have hFinite (i : C70UpperShortIndex stop) :
      volume (A i).support ≠ ∞ := by

    rcases i with ⟨right,k⟩|j

    · exact
        (c59_lip_support_receipt stop
          ⟨.inr (right,.inl (true,false)),k⟩
          ).2.1

    · exact
        (c59_lip_support_receipt stop
          ⟨.inl (true,.inr (some j)),
            ⟨0,by change 0 < 1; decide⟩⟩
          ).2.1

  -- Turn tangents are inherited directly
  -- from the retained native shortData.
  have hUnit (i : C70UpperShortIndex stop)
      (s : ℝ) (hs : s ∈ (A i).support) :
      ‖(A i).tangent s‖ = 1 := by

    rcases i with ⟨right,k⟩|j

    · let R := stop.R right (.inl (true,false))

      change s ∈ (R.cells.source k).support at hs
      change ‖(R.cells.source k).tangent s‖ = 1

      rw [(R.chart k).tangent hs]

      exact (R.chart k).shortData.unit s
        ((R.chart k).support ▸ hs)

    · exact hCollarUnit j s hs

  have hGap (i : C70UpperShortIndex stop)
      (v : ℂ) (hv : v ∈ (A i).closedSource) :
      δ ≤ ‖v-w‖ := by

    rcases i with ⟨right,k⟩|j

    · exact (hTurn right).2.2.2.1 k v hv

    · exact hCollarGap j v hv

  have hδ : 0 < δ := by
    unfold δ
    positivity

  obtain ⟨hw,hNorm⟩ :=
    c70_test_budget_of_length
      A σ w hδ hσ hFinite
      hUnit hGap hLength

  refine ⟨hw,hNorm.trans_eq ?_⟩

  dsimp only [δ]

  field_simp [Real.pi_ne_zero,hB.ne',he.ne']
    <;> ring

end
end Nuttall.DeficitII
