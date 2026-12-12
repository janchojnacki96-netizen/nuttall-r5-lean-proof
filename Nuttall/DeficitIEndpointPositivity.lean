import Nuttall.DeficitIEndpointMultiplier

namespace Nuttall.DeficitI.EndpointPositivity

open Complex Set MeasureTheory
open Nuttall.DeficitI.PhaseGraphSlope
open Nuttall.DeficitI.EndpointMultiplier
open scoped Interval

noncomputable section

def endpointTilt (σ : ℝ) (z : ℂ) : ℝ :=
  z.re - σ*z.im

theorem endpointTilt_inv (σ : ℝ) (z : ℂ) :
    endpointTilt σ z⁻¹ =
      (z.re+σ*z.im)/Complex.normSq z := by
  unfold endpointTilt
  rw [Complex.inv_re, Complex.inv_im]
  ring

/-- The actual multiplier, including Re A = 0.
The integral contributes a nonnegative amount. -/
theorem phaseM_endpoint_tilt_lower
    {u h R ε σ : ℝ} {A : ℂ}
    (hu : 0 < u)
    (hh : 0 ≤ h)
    (ha : 0 ≤ A.re)
    (hside : 0 < σ*A.im)
    (he : 0 ≤ ε) :
    (2/R)*((A.re+σ*A.im)/Complex.normSq A)
      ≤ endpointTilt σ (phaseM u h R ε A) := by

  have him0 : A.im ≠ 0 := by
    intro H
    rw [H, mul_zero] at hside
    exact (lt_irrefl _ hside)

  have habs : 0 < |A.im| :=
    abs_pos.mpr him0

  let d : ℝ := min u |A.im| / 2

  have hd : 0 < d := by
    dsimp [d]
    exact div_pos (lt_min hu habs)
      (by norm_num)

  have hdu : 2*d ≤ u := by
    dsimp [d]
    linarith [min_le_left u |A.im|]

  have hdb : 2*d ≤ |A.im| := by
    dsimp [d]
    linarith [min_le_right u |A.im|]

  let D := phaseDenom u h A

  have hD0 (t : ℝ)
      (ht : t ∈ Icc (0:ℝ) 1) :
      D t ≠ 0 := by
    intro H
    have hg : d ≤ ‖D t‖ :=
      phaseDenom_endpoint_lower
        hu hh ha hdu hdb ht
    rw [H, norm_zero] at hg
    linarith

  have hDre (t : ℝ)
      (ht : t ∈ Icc (0:ℝ) 1) :
      0 ≤ (D t).re := by
    change 0 ≤ (phaseDenom u h A t).re
    simp only [phaseDenom,
      Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    exact add_nonneg
      (mul_nonneg (sub_nonneg.mpr ht.2)
        (add_nonneg hu.le
          (mul_nonneg hh ht.1)))
      (mul_nonneg ht.1 ha)

  have hDim (t : ℝ) :
      (D t).im = t*A.im := by
    simp [D, phaseDenom, Complex.mul_im]

  have hc : ContinuousOn D
      (Icc (0:ℝ) 1) := by
    unfold D phaseDenom
    fun_prop

  have hi : IntervalIntegrable
      (fun t => (D t)⁻¹) volume 0 1 :=
    (hc.inv₀ hD0).intervalIntegrable_of_Icc
      (by norm_num)

  let W : ℂ →L[ℝ] ℝ :=
    Complex.reCLM - σ • Complex.imCLM

  have hW (z : ℂ) :
      W z = endpointTilt σ z := by
    simp [W, endpointTilt, smul_eq_mul]

  let J : ℂ :=
    ∫ t in (0:ℝ)..1, (D t)⁻¹

  have hJ : 0 ≤ endpointTilt σ J := by
    rw [← hW]
    change 0 ≤ W (∫ t in (0:ℝ)..1, (D t)⁻¹)
    rw [← W.intervalIntegral_comp_comm hi]

    apply intervalIntegral.integral_nonneg
      (by norm_num)

    intro t ht

    rw [hW, endpointTilt_inv]

    apply div_nonneg
    · apply add_nonneg (hDre t ht)
      rw [hDim,
        show σ*(t*A.im) =
          t*(σ*A.im) by ring]
      exact mul_nonneg ht.1 hside.le
    · exact Complex.normSq_nonneg _

  calc
    _ = (2/R)*endpointTilt σ A⁻¹ := by
      rw [endpointTilt_inv]
    _ ≤ (2/R)*endpointTilt σ A⁻¹ +
        ε*endpointTilt σ J :=
      le_add_of_nonneg_right
        (mul_nonneg he hJ)
    _ = _ := by
      change
        (2/R)*endpointTilt σ A⁻¹ +
          ε*endpointTilt σ J =
        endpointTilt σ
          (((2/R : ℝ):ℂ)*A⁻¹+(ε:ℂ)*J)
      simp only [endpointTilt,
        Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, add_zero]
      ring

def endpointPoint (a b σ : ℝ) : ℂ :=
  ⟨a, σ*b⟩

def endpointFactor (b σ : ℝ) : ℂ :=
  ⟨Real.sqrt b, σ*Real.sqrt b⟩

/-- Both physical endpoints, with a strictly
positive explicit lower bound. -/
theorem endpoint_B0_phaseM_lower
    {a b u h R ε σ : ℝ}
    (ha : 0 ≤ a)
    (hb : 0 < b)
    (hu : 0 < u)
    (hh : 0 ≤ h)
    (hR : 0 < R)
    (he : 0 ≤ ε)
    (hσ : σ = 1 ∨ σ = -1) :
    let A := endpointPoint a b σ
    let B₀ := endpointFactor b σ
    let C := Real.sqrt b *
      ((2/R)*((a+b)/(a^2+b^2)))
    0 < C ∧
      C ≤ (B₀*phaseM u h R ε A).re := by

  intro A B₀ C

  have hss : σ*σ = 1 := by
    rcases hσ with H | H
    · rw [H]; norm_num
    · rw [H]; norm_num

  have hσb : σ*(σ*b) = b := by
    rw [← mul_assoc, hss, one_mul]

  have hside : 0 < σ*A.im := by
    change 0 < σ*(σ*b)
    rwa [hσb]

  have hN : Complex.normSq A = a^2+b^2 := by
    rw [Complex.normSq_apply]
    change a*a+(σ*b)*(σ*b) = _
    calc
      _ = a^2+(σ*σ)*b^2 := by ring
      _ = _ := by rw [hss, one_mul]

  have hTilt :=
    phaseM_endpoint_tilt_lower
      (R := R) (A := A)
      hu hh
      (show 0 ≤ A.re from ha)
      hside he

  rw [hN] at hTilt

  change
    (2/R)*((a+σ*(σ*b))/(a^2+b^2)) ≤
      endpointTilt σ (phaseM u h R ε A)
    at hTilt

  rw [hσb] at hTilt

  have hB :
      (B₀*phaseM u h R ε A).re =
        Real.sqrt b *
          endpointTilt σ
            (phaseM u h R ε A) := by
    rw [Complex.mul_re]
    change
      Real.sqrt b*(phaseM u h R ε A).re -
        (σ*Real.sqrt b)*
          (phaseM u h R ε A).im = _
    unfold endpointTilt
    ring

  constructor
  · dsimp [C]
    have hNpos : 0 < a^2+b^2 := by positivity
    exact mul_pos
      (Real.sqrt_pos.mpr hb)
      (mul_pos (div_pos (by norm_num) hR)
        (div_pos (by linarith) hNpos))

  · rw [hB]
    exact mul_le_mul_of_nonneg_left hTilt
      (Real.sqrt_nonneg b)

theorem endpoint_B0_phaseM_re_pos
    {a b u h R ε σ : ℝ}
    (ha : 0 ≤ a)
    (hb : 0 < b)
    (hu : 0 < u)
    (hh : 0 ≤ h)
    (hR : 0 < R)
    (he : 0 ≤ ε)
    (hσ : σ = 1 ∨ σ = -1) :
    0 < (endpointFactor b σ *
      phaseM u h R ε
        (endpointPoint a b σ)).re := by

  have H := endpoint_B0_phaseM_lower
    ha hb hu hh hR he hσ

  exact H.1.trans_le H.2

#print axioms endpointTilt_inv
#print axioms phaseM_endpoint_tilt_lower
#print axioms endpoint_B0_phaseM_lower
#print axioms endpoint_B0_phaseM_re_pos

end

end Nuttall.DeficitI.EndpointPositivity

