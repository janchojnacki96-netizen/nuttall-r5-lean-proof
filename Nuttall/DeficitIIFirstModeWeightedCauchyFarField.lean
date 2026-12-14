import Nuttall.DeficitIIFirstModeD7FarField
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set MeasureTheory Filter
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.HomogeneousRow

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1500000

/-- The two original infinite rays are contained
    in the actual signed moment source.

    Direct witnesses; no new contour. -/
private theorem c83_rays_subset_source
    (a b : ℝ) (χ : ℝ → ℝ) :

    cauchyD7VerticalRays a b ⊆
      range (physicalMomentPoint a b χ) := by

  intro w hw

  rcases hw with ⟨s,hs,rfl⟩ | ⟨s,hs,rfl⟩

  · have hs₀ : 0 ≤ s := hs

    refine ⟨b+s,?_⟩

    have hout : b+s ∉ Ioo (-b) b := by
      intro H
      linarith only [H.2,hs₀]

    rw [physicalMomentPoint,if_neg hout]

    unfold cartPoint cauchySeparatedLine
      cauchyD7VerticalPoint

    push_cast <;> ring

  · have hs₀ : 0 ≤ s := hs

    refine ⟨-b-s,?_⟩

    have hout : -b-s ∉ Ioo (-b) b := by
      intro H
      linarith only [H.1,hs₀]

    rw [physicalMomentPoint,if_neg hout]

    unfold cartPoint cauchySeparatedLine
      cauchyD7VerticalPoint

    push_cast <;> ring

/-- C83: far field of the actual weighted
    first-mode Cauchy source.

    The coefficient count m and the weighting
    exponent j are independent.

    No moment cancellation, determinant,
    monicity or nonsingularity is assumed. -/
theorem c83_weighted_source_farField
    {q m : ℕ}
    (hq : 0 < q)
    {d ε a b L Kmax : ℝ}
    {χ : ℝ → ℝ}

    (hd : 144 ≤ d)
    (he : 0 < ε)
    (hb : 0 < b)
    (heM : ε*(|a|+1) ≤ 2)
    (hL : 0 ≤ L)

    (hχ : ContinuousOn χ (Icc (-b) b))
    (hends : χ (-b)=a ∧ χ b=a)

    (hSlope : ∀ y ∈ Ioo (-b) b,
      |deriv χ y| ≤ L)

    (hCutSlit :
      curvedCut b χ ⊆ Complex.slitPlane)

    (hKmax : ∀ z ∈ curvedCut b χ,
      ‖z‖ ≤ Kmax)

    (c : Fin m → ℂ)
    (j : ℕ) :

    let γ := physicalMomentPoint a b χ

    let g := physicalMomentDensity a b χ (deriv χ)
      (kernelPolynomial c) (firstModeWeight q d ε)

    let gp (t : ℝ) := (γ t)^j*g t

    Integrable gp ∧

    ∃ R K : ℝ, 0 < R ∧ 0 ≤ K ∧

      ∀ w : ℂ,
        R ≤ ‖w‖ →
        w ∉ range γ →

        Integrable
          (fun t => gp t/(γ t-w)) ∧

        ‖cauchyArcCauchyScale 1 *
          cauchySourceTransform volume γ gp w‖
            ≤ K/‖w‖ := by

  intro γ g gp

  let J := Ioo (-b) b
  let μ₀ : Measure ℝ := volume.restrict J

  let ω := firstModeWeight q d ε

  let F (z : ℂ) :=
    z^j*(kernelPolynomial c).eval z*ω z

  let A := cauchyArcCauchyScale 1

  let B (w : ℂ) :=
    A*cauchySourceTransform μ₀ γ gp w

  let R₀ := max 1 (2*Kmax)

  let K₀ :=
    2*‖A‖*(∫ t, ‖gp t‖ ∂μ₀)

  -- Actual weighted L1 density from D7.
  have hI : Integrable gp :=

    firstMode_weightedSource_integrable
      hq hd he hb heM hL hχ hends
      hSlope hCutSlit c j

  have hγc : Continuous γ :=
    physicalMomentPoint_continuous hχ hends

  have hRow (w : ℂ) (hw : w ∉ range γ) :
      Integrable (fun t => gp t/(γ t-w)) :=

    integrable_physicalMoment_div_of_off_source
      hχ hends hI hw

  have hR₀ : 0 < R₀ :=
    (by norm_num : (0:ℝ) < 1).trans_le
      (le_max_left _ _)

  have hK₀ : 0 ≤ K₀ := by

    unfold K₀

    exact mul_nonneg
      (mul_nonneg (by norm_num)
        (norm_nonneg _))
      (integral_nonneg fun _ => norm_nonneg _)

  -- Compact middle: the original curved cut.
  have hMid : ∀ᵐ t ∂μ₀, ‖γ t‖ ≤ Kmax := by

    filter_upwards [
      ae_restrict_mem
        (μ := volume)
        (s := J) measurableSet_Ioo
      ] with t ht

    have ht' : t ∈ Ioo (-b) b := ht

    have hcut :
        cartPoint (χ t) t ∈ curvedCut b χ :=

      ⟨by simpa only [cartPoint_im] using
          Ioo_subset_Icc_self ht',
        by simp only [cartPoint_re,cartPoint_im]⟩

    simpa only [γ,physicalMomentPoint,if_pos ht']
      using hKmax _ hcut

  have hB (w : ℂ) (hw : R₀ ≤ ‖w‖) :
      ‖B w‖ ≤ K₀/‖w‖ :=

    (cauchyD7_boundedContribution_farField
      (μ := μ₀)
      (γ := γ) (g := gp)
      (M := Kmax) (w := w)

      hγc.measurable hI.integrableOn hMid

      (hR₀.trans_le hw)

      ((le_max_right _ _).trans hw)).2

  -- Exact decomposition of this SAME
  -- weighted density into middle and rays.
  have hSplit (w : ℂ) (hw : w ∉ range γ) :

      A*cauchySourceTransform volume γ gp w =
        B w+cauchyD7UpwardVerticalTails a b F w := by

    have hWhole :=

      physicalMoment_weighted_integral_tail_split
        (a := a) (b := b)
        (χ := χ) (χ' := deriv χ)
        (P := kernelPolynomial c) (ω := ω)

        hb j w (hRow w hw)

    have hMiddle :

        cauchySourceTransform μ₀ γ gp w =

          ∫ t in J,
            F (cartPoint (χ t) t)*
              (((deriv χ t:ℝ):ℂ)+I)/
                (cartPoint (χ t) t-w) := by

      unfold cauchySourceTransform μ₀

      apply setIntegral_congr_fun measurableSet_Ioo

      intro t ht

      have ht' : t ∈ Ioo (-b) b := ht

      simp only [gp,γ,g,F,
        physicalMomentPoint,
        physicalMomentDensity,
        physicalMomentTangent,
        if_pos ht'] <;> ring

    have hv (t : ℝ) :
        cartPoint a t =
          cauchyD7VerticalPoint a t := by

      unfold cartPoint cauchyD7VerticalPoint
      ring

    change (∫ t, gp t/(γ t-w)) = _ at hWhole

    rw [← hMiddle] at hWhole

    simp only [hv] at hWhole

    change A*(∫ t, gp t/(γ t-w)) = _

    rw [hWhole]

    unfold B cauchyD7UpwardVerticalTails
      cauchyD7UpwardUpper
      cauchyD7UpwardLower A

    ring

  -- Existing far-field producer for BOTH
  -- tails with the actual polynomial weight.
  obtain ⟨Rt,Kt,hRt,hKt,hTail⟩ :=

    firstModeWeighted_verticalTails_farField
      hq hd he hb heM j (kernelPolynomial c)

  have hRays :
      cauchyD7VerticalRays a b ⊆ range γ :=

    c83_rays_subset_source a b χ

  -- No invocation of the homogeneous
  -- global moment-cancellation theorem.
  refine ⟨hI,max R₀ Rt,K₀+Kt,
    hR₀.trans_le (le_max_left _ _),
    add_nonneg hK₀ hKt,?_⟩

  intro w hw hoff

  have hw₀ : R₀ ≤ ‖w‖ :=
    (le_max_left R₀ Rt).trans hw

  have hwt : Rt ≤ ‖w‖ :=
    (le_max_right R₀ Rt).trans hw

  have hOffRays :
      w ∉ cauchyD7VerticalRays a b :=

    fun H => hoff (hRays H)

  refine ⟨hRow w hoff,?_⟩

  change
    ‖A*cauchySourceTransform volume γ gp w‖
      ≤ (K₀+Kt)/‖w‖

  rw [hSplit w hoff]

  calc
    _ ≤ ‖B w‖+
          ‖cauchyD7UpwardVerticalTails a b F w‖ :=

      norm_add_le _ _

    _ ≤ K₀/‖w‖+Kt/‖w‖ :=

      add_le_add
        (hB w hw₀)
        (hTail w hwt hOffRays)

    _ = _ := by rw [add_div]

end
end Nuttall.DeficitII
