import Nuttall.DeficitIIFirstModeLensForcing
import Nuttall.DeficitICauchyActualUniformOperatorGeometryInputs
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Metric
open Nuttall.DeficitI
open Nuttall.DeficitI.LensCommonCollar
open Nuttall.DeficitI.LensEndpointAngles
open Nuttall.DeficitI.LensPhysicalOrientation
open scoped BigOperators

noncomputable section

set_option maxHeartbeats 1500000

/-- Uniform cell-length constant from
the existing endpoint and radial charts. -/
def c60LengthConstant
    (dlo dhi C₁ : ℝ) : ℝ :=
  max
    (max 1 ((9/8:ℝ)*
      ((8/9:ℝ)*dlo)⁻¹*C₁))
    (max 1
      (d8LensNativeCellInverseScale
        dlo dhi C₁)⁻¹)

/-- Total lip length on the SAME stopped
native refinement.

All inputs are retained construction
receipts, not a prescribed total length. -/
theorem c60_native_lip_length_budget
    (stop : D10ActualStoppedContour)

    {FU FL : ℂ → ℂ}
    {ρ dlo dhi C₀ : ℝ}

    (U : PhysicalEndpointInverseCertificate
      (stop.E true).chart.tip FU
      stop.Q.R stop.Q.S dlo dhi stop.Q.K)

    (L : PhysicalEndpointInverseCertificate
      (stop.E false).chart.tip FL
      stop.Q.R stop.Q.S dlo dhi stop.Q.K)

    (stopL stopU : Bool → ℝ)

    (hρ : 0 < ρ)
    (hdlo : 0 < dlo)
    (hdhi : 0 < dhi)
    (hK : 0 ≤ stop.Q.K)
    (hC : 0 < stop.Q.C₁)

    (hRadius :
      ∀ tip, (stop.E tip).ρ = ρ)

    -- Actual frame construction constants.
    (hCU :
      (stop.E true).C =
        max 1 ((9/8:ℝ)*
          ‖U.Z₁ 0‖*stop.Q.C₁))

    (hCL :
      (stop.E false).C =
        max 1 ((9/8:ℝ)*
          ‖L.Z₁ 0‖*stop.Q.C₁))

    -- Retained literal radial parents.
    (hRad : ∀ bank par : Bool,

      (stop.R bank (.inl (false,par))
        ).StoppedRadialLiteral
          L (endpointLensUpper false bank)
          par ρ stop.Q.c₁ stop.Q.C₁
          (stopL bank) ∧

      (stop.R bank (.inl (true,par))
        ).StoppedRadialLiteral
          U (endpointLensUpper true bank)
          par ρ stop.Q.c₁ stop.Q.C₁
          (stopU bank))

    -- The SAME native middle refinements.
    (hMiddle : ∀ bank (j : Option Bool),
      (stop.R bank (.inr j)).length ≤ ρ)

    -- Existing global native count budget.
    (hCount :
      (Fintype.card
        (D8StoppedArcIndex
          stop.E stop.N stop.R):ℝ)
            ≤ C₀/ρ) :

    (∑ i, c59LipLength stop i) ≤

      C₀*c60LengthConstant
        dlo dhi stop.Q.C₁ := by

  let F :=
    max 1 ((9/8:ℝ)*
      ((8/9:ℝ)*dlo)⁻¹*stop.Q.C₁)

  let D :=
    max 1
      (d8LensNativeCellInverseScale
        dlo dhi stop.Q.C₁)⁻¹

  let Cℓ := c60LengthConstant
    dlo dhi stop.Q.C₁

  have hF : F ≤ Cℓ :=
    le_max_left _ _

  have hD : D ≤ Cℓ :=
    le_max_right _ _

  have hOne : 1 ≤ Cℓ :=
    (show 1 ≤ F from le_max_left _ _).trans hF

  have hCℓ : 0 ≤ Cℓ := by
    linarith only [hOne]

  have hS : 0 < stop.Q.S :=
    stop.Q.t₀_pos.trans
      (stop.Q.t₀_lt_t₁.trans
        stop.Q.t₁_lt_S)

  -- Recover collar constants from the
  -- actual inverse-chart derivative bounds.
  have hU₀ :=
    U.first_norm_le_of_mem_ball
      hdlo (mem_ball_self hS)

  have hL₀ :=
    L.first_norm_le_of_mem_ball
      hdlo (mem_ball_self hS)

  have hFrame (tip : Bool) :
      (stop.E tip).C ≤ Cℓ := by

    apply le_trans _ hF

    cases tip

    · rw [hCL]
      exact max_le_max le_rfl
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            hL₀ (by norm_num))
          hC.le)

    · rw [hCU]
      exact max_le_max le_rfl
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            hU₀ (by norm_num))
          hC.le)

  -- Existing quantitative radial-length
  -- theorem on the retained parent charts.
  have hRadial
      (bank tip par : Bool)
      (k : Fin
        (stop.R bank (.inl (tip,par))
          ).cells.count) :

      (stop.R bank (.inl (tip,par))
        ).length ≤ Cℓ*ρ := by

    apply le_trans _
      (mul_le_mul_of_nonneg_right
        hD hρ.le)

    cases tip

    · have H := (hRad bank par).1

      unfold
        CauchyPhysicalNativeArcRefinement.StoppedRadialLiteral
        at H

      exact H.radialLength_le
        k hdlo hdhi hK hρ hC

    · have H := (hRad bank par).2

      unfold
        CauchyPhysicalNativeArcRefinement.StoppedRadialLiteral
        at H

      exact H.radialLength_le
        k hdlo hdhi hK hρ hC

  -- One common length cap on every actual
  -- D8 index. Non-lip pieces contribute zero.
  have hCell
      (i : D8StoppedArcIndex
        stop.E stop.N stop.R) :

      c59LipLength stop i ≤ Cℓ*ρ := by

    rcases i with ⟨⟨tip,piece⟩|⟨bank,j⟩,k⟩

    · rcases piece with j|(_|j)

      · exact mul_nonneg hCℓ hρ.le

      · exact mul_nonneg hCℓ hρ.le

      · change
          ((stop.E tip).collar j).len
            ≤ Cℓ*ρ

        calc
          ((stop.E tip).collar j).len ≤
              (stop.E tip).C * (stop.E tip).ρ := (stop.E tip).len_bound j
          _ = (stop.E tip).C * ρ := congrArg (fun t : ℝ => (stop.E tip).C * t) (hRadius tip)
          _ ≤ Cℓ * ρ := mul_le_mul_of_nonneg_right (hFrame tip) hρ.le

    · rcases j with ⟨tip,par⟩|j

      · exact hRadial bank tip par k

      · exact (hMiddle bank j).trans
          (by
            simpa only [one_mul] using
              mul_le_mul_of_nonneg_right
                hOne hρ.le)

  -- Sum on the ORIGINAL dependent index.
  -- The factor rho cancels the 1/rho count.
  calc
    (∑ i, c59LipLength stop i) ≤
        ∑ _i : D8StoppedArcIndex
          stop.E stop.N stop.R, Cℓ*ρ :=

      Finset.sum_le_sum
        (fun i _ => hCell i)

    _ =
        (Fintype.card
          (D8StoppedArcIndex
            stop.E stop.N stop.R):ℝ)*
              (Cℓ*ρ) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

    _ ≤ (C₀/ρ)*(Cℓ*ρ) :=
      mul_le_mul_of_nonneg_right
        hCount (mul_nonneg hCℓ hρ.le)

    _ = _ := by
      change (C₀/ρ)*(Cℓ*ρ) = C₀*Cℓ
      field_simp [hρ.ne'] <;> ring

end
end Nuttall.DeficitII
