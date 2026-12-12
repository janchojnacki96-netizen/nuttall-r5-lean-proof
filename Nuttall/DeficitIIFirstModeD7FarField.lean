import Nuttall.DeficitIIFirstModeRayFarField
import Nuttall.DeficitIMellinPhysicalWeightedSource
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set MeasureTheory Filter
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.HomogeneousRow

noncomputable section

set_option autoImplicit false

/-- An eventual inverse-square bound suffices.
    No assumption about decay on the compact
    portion of the parameter line. -/
private theorem integrable_of_high_invSq
    {f : ℝ → ℂ} {H A : ℝ}
    (hc : Continuous f)
    (hH : 1 ≤ H)
    (hA : 0 ≤ A)
    (hTail : ∀ y : ℝ, H ≤ |y| →
      ‖f y‖ ≤ A/|y|^2) :
    Integrable f := by

  let S := Icc (-H) H

  have hsmall : IntegrableOn f S :=
    hc.continuousOn.integrableOn_Icc

  have hMajor :
      Integrable (fun y : ℝ =>
        (2*A)*(1+y^2)⁻¹) :=
    integrable_inv_one_add_sq.const_mul (2*A)

  have hlarge : IntegrableOn f Sᶜ := by

    refine hMajor.integrableOn.mono'
      hc.aestronglyMeasurable ?_

    filter_upwards
      [ae_restrict_mem
        (μ := volume)
        (s := Sᶜ) measurableSet_Icc.compl]
      with y hy

    have hyH : H ≤ |y| := by
      by_contra! H₀
      exact hy (abs_le.mp H₀.le)

    have hY : 1 ≤ y^2 := by
      have H₀ :=
        pow_le_pow_left₀
          (by norm_num : (0:ℝ) ≤ 1)
          (hH.trans hyH) 2
      simpa only [one_pow,sq_abs] using H₀

    calc
      ‖f y‖ ≤ A/|y|^2 := hTail y hyH
      _ = A/y^2 := by rw [sq_abs]
      _ ≤ (2*A)*(1+y^2)⁻¹ := by
        rw [← div_eq_mul_inv]
        apply (div_le_div_iff₀
          (zero_lt_one.trans_le hY)
          (by positivity)).2
        nlinarith only
          [mul_le_mul_of_nonneg_left hY hA]

  have H₀ : IntegrableOn f (S ∪ Sᶜ) :=
    integrableOn_union.mpr ⟨hsmall,hlarge⟩

  simpa only [Set.union_compl_self,
    integrableOn_univ] using H₀

/-- The actual signed base source has all fixed
    polynomially weighted moments in L1.

    No positivity of a, and no assertion that
    the moment of degree p vanishes. -/
theorem firstMode_weightedSource_integrable
    {q p : ℕ} (hq : 0 < q)
    {d ε a b L : ℝ}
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
    (hCutSlit : curvedCut b χ ⊆ Complex.slitPlane)
    (c : Fin p → ℂ) (j : ℕ) :
    let γ := physicalMomentPoint a b χ
    let g := physicalMomentDensity
      a b χ (deriv χ) (kernelPolynomial c)
      (firstModeWeight q d ε)
    Integrable (fun y => (γ y)^j*g y) := by

  intro γ g

  let G := firstModeWeighted
    q j d ε (kernelPolynomial c)

  let M := |a|+1
  let H := max (b+1) (max 1 (2*M))

  have hd0 : 0 < d := by linarith
  have hM : 0 ≤ M := by unfold M; positivity

  have hγc : Continuous γ :=
    physicalMomentPoint_continuous hχ hends

  have hγslit (y : ℝ) :
      γ y ∈ Complex.slitPlane := by

    by_cases hy : y ∈ Ioo (-b) b

    · apply hCutSlit
      change physicalMomentPoint a b χ y ∈ _
      rw [physicalMomentPoint,if_pos hy]
      exact
        ⟨by simpa only [cartPoint_im] using
            Ioo_subset_Icc_self hy,
          by simp only [cartPoint_re,cartPoint_im]⟩

    · have hy0 : y ≠ 0 := by
        intro h
        subst y
        exact hy ⟨by linarith, hb⟩

      change physicalMomentPoint a b χ y ∈ _
      rw [physicalMomentPoint,if_neg hy]
      exact Complex.mem_slitPlane_iff.mpr
        (Or.inr (by simpa only [cartPoint_im]
          using hy0))

  have hAnal :=
    firstModeWeighted_analyticOnNhd
      hd0 q j ε (kernelPolynomial c)

  have hGc : Continuous (fun y => G (γ y)) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    exact (hAnal _ (hγslit y)).continuousAt.comp
      hγc.continuousAt

  obtain ⟨A,hA,hBound⟩ :=
    firstModeWeighted_highStrip
      hq hd he hM heM j (kernelPolynomial c)

  have hH₁ : 1 ≤ H :=
    (le_max_left (1:ℝ) (2*M)).trans
      (le_max_right (b+1) _)

  have hTail (y : ℝ) (hy : H ≤ |y|) :
      ‖G (γ y)‖ ≤ A/|y|^2 := by

    have hyb : b < |y| :=
      (show b < b+1 by linarith).trans_le
        ((le_max_left (b+1) _).trans hy)

    have hout : y ∉ Ioo (-b) b := by
      intro h
      exact (not_lt_of_ge hyb.le) (abs_lt.mpr h)

    change
      ‖G (physicalMomentPoint a b χ y)‖ ≤ _
    rw [physicalMomentPoint,if_neg hout]

    have H₀ := hBound (cartPoint a y)
      (by
        rw [cartPoint_re]
        dsimp [M]
        linarith)
      (by
        rw [cartPoint_im]
        exact hH₁.trans hy)
      (by
        rw [cartPoint_im]
        exact (le_max_right (1:ℝ) (2*M)).trans
          ((le_max_right (b+1) _).trans hy))

    simpa only [cartPoint_im] using H₀

  have hFI : Integrable (fun y => G (γ y)) :=
    integrable_of_high_invSq hGc hH₁ hA hTail

  have htMeas :
      AEStronglyMeasurable
        (physicalMomentTangent b (deriv χ)) volume := by

    have hm : Measurable (fun y : ℝ =>
        ((deriv χ y:ℝ):ℂ)+I) :=
      (Complex.continuous_ofReal.measurable.comp
        (measurable_deriv χ)).add measurable_const

    have hh : Measurable
        ((Ioo (-b) b).piecewise (fun y : ℝ => ((deriv χ y : ℝ) : ℂ) + I)
          (fun _ : ℝ => I)) :=
      Measurable.piecewise measurableSet_Ioo hm measurable_const
    have heq : physicalMomentTangent b (deriv χ) =
        (Ioo (-b) b).piecewise (fun y : ℝ => ((deriv χ y : ℝ) : ℂ) + I)
          (fun _ => I) := by
      funext y
      by_cases hy : y ∈ Ioo (-b) b <;>
        simp [physicalMomentTangent, Set.piecewise, hy]
    exact heq.symm ▸ hh.aestronglyMeasurable

  have htBound (y : ℝ) :
      ‖physicalMomentTangent b (deriv χ) y‖
        ≤ L+1 := by

    by_cases hy : y ∈ Ioo (-b) b

    · rw [physicalMomentTangent,if_pos hy]

      calc
        _ ≤ ‖((deriv χ y:ℝ):ℂ)‖+‖I‖ :=
          norm_add_le _ _
        _ ≤ L+1 := by
          rw [Complex.norm_real,Real.norm_eq_abs,
            Complex.norm_I]
          linarith only [hSlope y hy]

    · rw [physicalMomentTangent,if_neg hy,
        Complex.norm_I]
      linarith

  refine (hFI.mul_bdd (c := L+1) htMeas
    (ae_of_all _ htBound)).congr ?_

  apply ae_of_all
  intro y

  dsimp only [G,g,firstModeWeighted,
    physicalMomentDensity,γ]

  ring

/-- The actual upward rays belong to the same
    physical source as the literal moments. -/
private theorem firstMode_rays_subset_source
    {a b : ℝ} {χ : ℝ → ℝ}
    (hends : χ (-b)=a ∧ χ b=a) :
    cauchyD7VerticalRays a b ⊆
      range (physicalMomentPoint a b χ) := by

  rw [physicalMomentPoint_range_eq hends]

  intro z hz
  right

  rcases hz with ⟨s,hs,rfl⟩ | ⟨s,hs,rfl⟩

  · have hs0 : 0 ≤ s := hs

    have H :
        cauchySeparatedLine
          (cauchyD7VerticalPoint a b) I s =
            cartPoint a (b+s) := by
      unfold cauchySeparatedLine
        cauchyD7VerticalPoint cartPoint
      push_cast <;> ring

    rw [H]
    exact ⟨cartPoint_re _ _,
      Or.inr (by rw [cartPoint_im]; linarith)⟩

  · have hs0 : 0 ≤ s := hs

    have H :
        cauchySeparatedLine
          (cauchyD7VerticalPoint a (-b)) (-I) s =
            cartPoint a (-b-s) := by
      unfold cauchySeparatedLine
        cauchyD7VerticalPoint cartPoint
      push_cast <;> ring

    rw [H]
    exact ⟨cartPoint_re _ _,
      Or.inl (by rw [cartPoint_im]; linarith)⟩

set_option maxHeartbeats 1500000 in
/-- Literal first-mode D7 far field.

    All coefficients, moments, the compact cut
    and both vertical tails are the same source.

    Only j < p are annihilating moments;
    integrability through degree p is proved. -/
theorem firstMode_source_D7_farField
    {q p : ℕ} (hq : 0 < q)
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
    (hCutSlit : curvedCut b χ ⊆ Complex.slitPlane)
    (hKmax : ∀ z ∈ curvedCut b χ, ‖z‖ ≤ Kmax)
    (c : Fin p → ℂ) :
    let γ := physicalMomentPoint a b χ
    let g := physicalMomentDensity
      a b χ (deriv χ) (kernelPolynomial c)
      (firstModeWeight q d ε)
    (∀ j < p,
      Integrable (fun y => (γ y)^j*g y) ∧
        (∫ y, (γ y)^j*g y)=0) →
    Integrable g ∧
    ∃ R K : ℝ, 0<R ∧ 0≤K ∧
      ∀ w : ℂ, R≤‖w‖ →
        w∉range γ →
        ‖cauchyArcCauchyScale 1*
          cauchySourceTransform volume γ g w‖
            ≤ K/‖w‖^(p+1) := by

  intro γ g hMom

  let S := Ioo (-b) b
  let μ₀ : Measure ℝ := volume.restrict S
  let ω := firstModeWeight q d ε
  let F (z : ℂ) := z^p*(kernelPolynomial c).eval z*ω z
  let gp (y : ℝ) := (γ y)^p*g y
  let A := cauchyArcCauchyScale 1
  let B (w : ℂ) := A*cauchySourceTransform μ₀ γ gp w
  let R₀ := max 1 (2*Kmax)
  let K₀ := 2*‖A‖*(∫ y, ‖gp y‖ ∂μ₀)

  have hγc : Continuous γ :=
    physicalMomentPoint_continuous hχ hends

  have hRays :
      cauchyD7VerticalRays a b ⊆ range γ :=
    firstMode_rays_subset_source hends

  have hGI (j : ℕ) :
      Integrable (fun y => (γ y)^j*g y) :=
    firstMode_weightedSource_integrable
      hq hd he hb heM hL hχ hends
      hSlope hCutSlit c j

  have hRow (w : ℂ) (hw : w∉range γ) (j : ℕ) :
      Integrable (fun y =>
        (γ y)^j*g y/(γ y-w)) :=
    integrable_physicalMoment_div_of_off_source
      hχ hends (hGI j) hw

  have hR₀ : 0 < R₀ :=
    (by norm_num : (0:ℝ)<1).trans_le
      (le_max_left _ _)

  have hK₀ : 0 ≤ K₀ :=
    mul_nonneg
      (mul_nonneg (by norm_num) (norm_nonneg _))
      (integral_nonneg fun _ => norm_nonneg _)

  have hMid : ∀ᵐ y ∂μ₀, ‖γ y‖ ≤ Kmax := by

    filter_upwards
      [ae_restrict_mem
        (μ := volume) (s := S) measurableSet_Ioo]
      with y hy

    have hy' : y ∈ Ioo (-b) b := hy

    have hcut : cartPoint (χ y) y ∈ curvedCut b χ :=
      ⟨by simpa only [cartPoint_im] using
          Ioo_subset_Icc_self hy',
        by simp only [cartPoint_re,cartPoint_im]⟩

    simpa only [γ,physicalMomentPoint,if_pos hy']
      using hKmax _ hcut

  have hB (w : ℂ) (hw : R₀ ≤ ‖w‖) :
      ‖B w‖ ≤ K₀/‖w‖ :=
    (cauchyD7_boundedContribution_farField
      (μ := μ₀) (γ := γ) (g := gp)
      (M := Kmax) (w := w)
      hγc.measurable (hGI p).integrableOn
      hMid (hR₀.trans_le hw)
      ((le_max_right _ _).trans hw)).2

  have hSplit (w : ℂ) (hw : w∉range γ) :
      A*cauchySourceTransform volume γ gp w =
        B w+cauchyD7UpwardVerticalTails a b F w := by

    have hWhole :=
      physicalMoment_weighted_integral_tail_split
        (a := a) (b := b) (χ := χ)
        (χ' := deriv χ)
        (P := kernelPolynomial c) (ω := ω)
        hb p w (hRow w hw p)

    have hMiddle :
        cauchySourceTransform μ₀ γ gp w =
          ∫ y in S,
            F (cartPoint (χ y) y)*
              (((deriv χ y:ℝ):ℂ)+I)/
                (cartPoint (χ y) y-w) := by

      unfold cauchySourceTransform μ₀
      apply setIntegral_congr_fun measurableSet_Ioo
      intro y hy

      have hy' : y ∈ Ioo (-b) b := hy

      simp only [gp,γ,g,F,physicalMomentPoint,
        physicalMomentDensity,physicalMomentTangent,
        if_pos hy'] <;> ring

    have hv (y : ℝ) :
        cartPoint a y = cauchyD7VerticalPoint a y := by
      unfold cartPoint cauchyD7VerticalPoint
      ring

    change (∫ y, gp y/(γ y-w)) = _ at hWhole

    rw [← hMiddle] at hWhole
    simp only [hv] at hWhole

    change A*(∫ y, gp y/(γ y-w)) = _

    rw [hWhole]

    unfold B cauchyD7UpwardVerticalTails
      cauchyD7UpwardUpper cauchyD7UpwardLower A

    ring

  have hTail :
      ∃ R K : ℝ, 0<R ∧ 0≤K ∧
        ∀ w : ℂ, R≤‖w‖ →
          w∉cauchyD7VerticalRays a b →
          ‖cauchyD7UpwardVerticalTails a b F w‖
            ≤ K/‖w‖ :=
    firstModeWeighted_verticalTails_farField
      hq hd he hb heM p (kernelPolynomial c)

  refine ⟨?_,?_⟩

  · simpa only [pow_zero,one_mul] using hGI 0

  · exact
      cauchyD7_globalMoments_farField_of_tail_split
        hR₀ hK₀ hRays hMom
        (fun w _ hw j _ => hRow w hw j)
        (fun w hw _ => hB w hw)
        (fun w _ hw => hSplit w hw)
        hTail

end
end Nuttall.DeficitII
