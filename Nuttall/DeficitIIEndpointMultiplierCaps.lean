import Nuttall.DeficitIICentralPhaseDecay
import Nuttall.DeficitIISignedEndpointMultiplier
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Metric
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.PhaseGraphSlope
open Nuttall.DeficitI.EndpointPositivity

noncomputable section

/-- Both endpoint collars of the actual
correction contour lie in the signed A19a
disks. Supplies the C23/C25 hCaps inputs,
including the horizontal endpoints. -/
theorem c26_physical_endpoint_caps
    {e lam : ℝ}
    (S : TempoA16Saddle e lam)
    (χ : ℝ → ℝ)
    (xstar D J η : ℝ)

    (he : 0 < e)
    (he1 : e ≤ 1)
    (hbudget : 384*|S.a| ≤ e)
    (hD : 0 ≤ D)
    (hJ : 0 ≤ J)
    (hη : 0 < η)

    (hmove : xstar-S.a ≤ D*e^3)
    (hsmall :
      D*e^3+(J+1)*η+e^6 < 1/16)

    (hends : χ (-S.b) = S.a ∧ χ S.b = S.a)

    (hGraph : ∀ y ∈ Icc (-S.b) S.b,
      S.a ≤ χ y)

    (hLip : ∀ y ∈ Icc (-S.b) S.b,
      ∀ z ∈ Icc (-S.b) S.b,
        |χ y-χ z| ≤ J*|y-z|) :

    let X := correctionX S.b xstar e χ
    let L := D+6*J+7

    ∀ y ∈ Icc (-S.b) S.b,
      S.b-|y| ≤ η →

      ∀ x ∈ Icc (χ y) (X y),

        ‖phaseM S.u S.h S.R e
          (cartPoint x y)‖ ≤ 24 ∧

        ‖cartPoint x y-
          cartPoint S.a S.b‖ ≤ L ∧

        ‖cartPoint x y-
          cartPoint S.a (-S.b)‖ ≤ L := by

  intro X L y hy hcollar x hx

  obtain ⟨ha,_,_,hb1,hb3,_⟩ :=
    a19_saddle_box S he1 hbudget

  have hR : 0 < S.R := by
    linarith only [S.R_box.1]

  -- Select the actual nearer endpoint.
  have hsign :
      ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
        |y-σ*S.b| ≤ η := by

    by_cases H : 0 ≤ y

    · refine ⟨1,Or.inl rfl,?_⟩
      rw [one_mul,
        abs_of_nonpos (sub_nonpos.mpr hy.2)]
      rw [abs_of_nonneg H] at hcollar
      linarith only [hcollar]

    · refine ⟨-1,Or.inr rfl,?_⟩
      rw [neg_one_mul,
        abs_of_nonneg (sub_nonneg.mpr hy.1)]
      rw [abs_of_nonpos (le_of_not_ge H)]
        at hcollar
      linarith only [hcollar]

  obtain ⟨σ,hσ,hnearY⟩ := hsign

  have htipMem : σ*S.b ∈ Icc (-S.b) S.b := by
    rcases hσ with H | H
    · rw [H,one_mul]
      exact ⟨by linarith [S.b_pos],le_rfl⟩
    · rw [H,neg_one_mul]
      exact ⟨le_rfl,by linarith [S.b_pos]⟩

  have htip : χ (σ*S.b) = S.a := by
    rcases hσ with H | H
    · simpa [H] using hends.2
    · simpa [H] using hends.1

  have hχhi : χ y-S.a ≤ J*η := by
    have H := hLip y hy (σ*S.b) htipMem
    rw [htip] at H

    exact (le_abs_self _).trans
      (H.trans
        (mul_le_mul_of_nonneg_left hnearY hJ))

  have hxa : S.a ≤ x :=
    (hGraph y hy).trans hx.1

  have hDe : 0 ≤ D*e^3 := by positivity
  have hJη : 0 ≤ J*η := by positivity
  have he6 : 0 ≤ e^6 := by positivity

  -- Keep the exact epsilon^6 displacement.
  have hX :
      X y ≤ S.a+(D*e^3+J*η+e^6) := by

    change correctionX S.b xstar e χ y ≤ _
    unfold correctionX
    rw [correctionHeight_eq hy]

    apply max_le

    · linarith only [hmove,hJη,he6]
    · linarith only [hχhi,hDe]

  have hxhi : x-S.a ≤ D*e^3+J*η+e^6 := by
    linarith only [hx.2,hX]

  let w := cartPoint x y
  let A := endpointPoint S.a S.b σ

  have hAeq :
      A = cartPoint S.a (σ*S.b) := by
    apply Complex.ext <;> simp [A,endpointPoint]

  have hnear : ‖w-A‖ < (1/16 : ℝ) := by

    have H :=
      c23_cart_distance S.a x y (σ*S.b)

    rw [abs_of_nonneg (sub_nonneg.mpr hxa)] at H

    change ‖cartPoint x y-A‖ < _
    rw [hAeq]

    linarith only [H,hxhi,hnearY,hsmall]

  have hmem : w-A ∈ ball (0:ℂ) (1/16) := by
    simpa [Metric.mem_ball,dist_zero_right]
      using hnear

  -- The actual audited multiplier of A19a.
  have hA19 :=
    a19_signed_multiplier_disk
      (a := S.a) (b := S.b)
      (u := S.u) (h := S.h)
      (R := S.R) (e := e)
      S.u_lower S.h_pos.le hR he.le
      hb1 ha hσ

  have hM :
      ‖phaseM S.u S.h S.R e
        (A+(w-A))‖ ≤ 8*(2/S.R+e) :=
    hA19.2 (w-A) hmem

  rw [show A+(w-A)=w by ring] at hM

  have hR1 : 1 ≤ S.R := by
    linarith only [S.R_box.1]

  have hRate : 2/S.R ≤ 2 := by
    apply (div_le_iff₀ hR).mpr
    linarith only [hR1]

  have hxsmall : x-S.a < 1/16 := by
    linarith only [hxhi,hsmall,hη]

  refine ⟨?_,?_,?_⟩

  · change ‖phaseM S.u S.h S.R e w‖ ≤ 24
    linarith only [hM,hRate,he1]

  · have H :=
      c23_cart_distance S.a x y S.b

    rw [abs_of_nonneg (sub_nonneg.mpr hxa),
      abs_of_nonpos (sub_nonpos.mpr hy.2)] at H

    change _ ≤ D+6*J+7

    linarith only [H,hxsmall,hy.1,hb3,hD,hJ]

  · have H :=
      c23_cart_distance S.a x y (-S.b)

    rw [abs_of_nonneg (sub_nonneg.mpr hxa),
      abs_of_nonneg (sub_nonneg.mpr hy.1)] at H

    change _ ≤ D+6*J+7

    linarith only [H,hxsmall,hy.2,hb3,hD,hJ]

end
end Nuttall.DeficitII

#print axioms Nuttall.DeficitII.c26_physical_endpoint_caps
