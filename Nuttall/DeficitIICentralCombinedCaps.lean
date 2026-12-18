import Nuttall.DeficitIICentralMultiplierCaps
import Nuttall.DeficitIIEndpointMultiplierCaps
import Nuttall.DeficitIICentralBranchReceipt
import Nuttall.DeficitIICentralParameterLimit
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Metric
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.RightStripBoundary
open Nuttall.DeficitI.PhaseGraphSlope

noncomputable section

/-- Combine the central band and both endpoint
collars, with common constants.

No phase decay is assumed. The actual
correctionX retains the epsilon^6 displacement. -/
theorem c26_combined_caps
    {e lam : ℝ}
    (S : TempoA16Saddle e lam)
    (χ : ℝ → ℝ)
    (xstar D J m η δ : ℝ)

    (he : 0 < e)
    (he1 : e ≤ 1)
    (hbudget : 384 * |S.a| ≤ e)

    (hD : 0 ≤ D)
    (hJ : 0 ≤ J)
    (hm : 0 < m)
    (hη : 0 < η)

    (hδ : 0 < δ)
    (hδu : δ ≤ 1/2)
    (hδdepth : 2*δ ≤ m*η)
    (hsmallCentral : e ≤ 192*m*η)

    (hmove : xstar-S.a ≤ D*e^3)
    (hsmallEnd :
      D*e^3+(J+1)*η+e^6 < 1/16)

    -- Actual signed geometry from track A.
    (hends : χ (-S.b) = S.a ∧ χ S.b = S.a)

    (hGraph : ∀ y ∈ Icc (-S.b) S.b,
      S.a ≤ χ y)

    (hLip : ∀ y ∈ Icc (-S.b) S.b,
      ∀ z ∈ Icc (-S.b) S.b,
        |χ y-χ z| ≤ J*|y-z|)

    (hdepth : ∀ y ∈ Icc (-S.b) S.b,
      m*(S.b-|y|) ≤ χ y-S.a) :

    let X := correctionX S.b xstar e χ
    let L := D+6*J+7
    let M := max (3/δ) 24

    ∀ y ∈ Icc (-S.b) S.b,
      ∀ x ∈ Icc (χ y) (X y),

        ‖phaseM S.u S.h S.R e
          (cartPoint x y)‖ ≤ M ∧

        ‖cartPoint x y-
          cartPoint S.a S.b‖ ≤ L ∧

        ‖cartPoint x y-
          cartPoint S.a (-S.b)‖ ≤ L := by

  intro X L M y hy x hx

  have hMcentral : 3/δ ≤ M :=
    le_max_left _ _

  have hMend : (24 : ℝ) ≤ M :=
    le_max_right _ _

  by_cases hcentral : η ≤ S.b-|y|

  · obtain ⟨_,hM,hA,hB⟩ :=
      c26_physical_central_caps
        S χ xstar D J m η δ
        he he1 hbudget
        hD hJ hm hη
        hδ hδu hδdepth hsmallCentral
        hmove hends.2
        (fun z hz =>
          hLip z hz S.b
            ⟨by linarith [S.b_pos],le_rfl⟩)
        hdepth
        y hy hcentral x hx

    exact ⟨hM.trans hMcentral,hA,hB⟩

  · obtain ⟨hM,hA,hB⟩ :=
      c26_physical_endpoint_caps
        S χ xstar D J η
        he he1 hbudget
        hD hJ hη
        hmove hsmallEnd
        hends hGraph hLip
        y hy (le_of_not_ge hcentral) x hx

    exact ⟨hM.trans hMend,hA,hB⟩

/-- Physical central decay with hCaps, hJet
and hCal produced by the audited adapters.

Only the actual signed graph and explicit
scalar smallness guards remain as inputs. -/
theorem c26_physical_central_decay
    {e lam : ℝ}
    (S : TempoA16Saddle e lam)
    (χ : ℝ → ℝ)
    (xstar c D J m η δ K : ℝ)

    (he : 0 < e)
    (he1 : e ≤ 1)
    (hbudget : 384 * |S.a| ≤ e)

    (hc : 0 < c)
    (hD : 0 ≤ D)
    (hJ : 0 ≤ J)
    (hm : 0 < m)
    (hη : 0 < η)
    (hK : 0 < K)

    (hδ : 0 < δ)
    (hδu : δ ≤ 1/2)
    (hδdepth : 2*δ ≤ m*η)
    (hsmallCentral : e ≤ 192*m*η)

    (hxstar : c*e^3 ≤ xstar)
    (hmove : xstar-S.a ≤ D*e^3)
    (hsmallEnd :
      D*e^3+(J+1)*η+e^6 < 1/16)

    -- Same signed cut from track A.
    (hends : χ (-S.b) = S.a ∧ χ S.b = S.a)

    (hLip : ∀ y ∈ Icc (-S.b) S.b,
      ∀ z ∈ Icc (-S.b) S.b,
        |χ y-χ z| ≤ J*|y-z|)

    (hGraph : ∀ y ∈ Icc (-S.b) S.b,
      S.a ≤ χ y ∧
      boundaryRePhase
        S.a S.b S.u S.h S.R lam e
        (χ y) y = 0 ∧
      m*(S.b-|y|) ≤ χ y-S.a)

    -- Scalar budgets of C23 and C25.
    (hrootBudget :
      (D+6*J+7)*(D*(1+1/m)) ≤ K^2)

    (hbranch :
      K*e*Real.sqrt e < 2*S.u)

    (hsmallShift :
      (max (3/δ) 24)*(D+6*J+7)*e^2 ≤
        (2*Real.log 2)*c/2)

    (hsmallClip :
      (max (3/δ) 24)*K*D*Real.sqrt e ≤
        (2*Real.log 2)*c/2) :

    ∀ y ∈ Icc (-S.b) S.b,

      (c13Action e
        (c18LiteralPhi
          S.a S.b S.u S.h S.R lam e χ)
        (correctionPoint S.b xstar e χ y)).re ≤

        -((2*Real.log 2)*c/2)*e^4 := by

  let L : ℝ := D+6*J+7
  let M : ℝ := max (3/δ) 24
  let B : ℝ := 2*Real.log 2

  have hL : 0 ≤ L := by
    unfold L
    positivity

  have hM : 0 ≤ M :=
    (show (0:ℝ) ≤ 24 by norm_num).trans
      (le_max_right _ _)

  have hB : 0 < B := by
    unfold B
    positivity

  have hu : 0 < S.u := by
    linarith only [S.u_lower]

  have hR : 0 < S.R := by
    linarith only [S.R_box.1]

  have hs : S.R = S.u+S.h := by
    linarith only [S.u_eq]

  have hl : lam = S.h*(2/S.R+e) :=
    a18_lambda_eq S he.le

  have hsolve :
      2/S.R =
        1+e*(Real.log S.u+1-
          (9/4-2*Real.log 2)) := by
    simpa only [tempoSaddleC] using S.solve

  have hxpos : 0 < xstar :=
    (mul_pos hc (pow_pos he 3)).trans_le
      hxstar

  -- Complete hCaps, by C26a/b only.
  have hCapsClosed :=
    c26_combined_caps
      S χ xstar D J m η δ
      he he1 hbudget
      hD hJ hm hη
      hδ hδu hδdepth hsmallCentral
      hmove hsmallEnd hends
      (fun y hy => (hGraph y hy).1)
      hLip
      (fun y hy => (hGraph y hy).2.2)

  have hCaps :
      ∀ y ∈ Icc (-S.b) S.b,
        ∀ x ∈ Ioo (χ y)
          (correctionX S.b xstar e χ y),

          ‖phaseM S.u S.h S.R e
            (cartPoint x y)‖ ≤ M ∧

          ‖cartPoint x y-
            cartPoint S.a S.b‖ ≤ L ∧

          ‖cartPoint x y-
            cartPoint S.a (-S.b)‖ ≤ L := by

    intro y hy x hx

    exact hCapsClosed y hy x
      (Ioo_subset_Icc_self hx)

  -- Produce hJet and hCal on the actual
  -- signed horizontal segments.
  obtain ⟨_,hJet,hCal⟩ :=
    c25_central_phase_receipt
      S.a S.b S.u S.h S.R lam e
      xstar D m L K M χ
      he hu S.h_pos S.b_pos hR
      hm hL hK
      S.a_eq S.b_eq hs hl hsolve
      hxpos hmove hrootBudget hbranch
      hGraph hCaps

  -- Existing central decay, unchanged.
  exact c23_central_decay
    S.a S.b S.u S.h S.R lam e
    xstar B c D m L K M χ
    he he1 S.b_pos hB rfl hc hm
    hD hL hK hM
    hxstar hmove hrootBudget
    hsmallShift hsmallClip
    hGraph hJet hCaps hCal

end
end Nuttall.DeficitII
