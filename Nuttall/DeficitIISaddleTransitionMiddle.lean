import Nuttall.DeficitIISaddleTransitionDrop

namespace Nuttall.DeficitII

open Complex Set

noncomputable section

/-- Horizontal transport of the actual endpoint
phase through the common analytic multiplier. -/
theorem c17_middle_shift
    (F H : ℂ → ℂ)
    (ζ : ℝ → ℂ)
    (t d : ℝ)
    (ht : 0 < t)
    (hd : 0 ≤ d)
    (hdt : d ≤ t)
    (hroot : ∀ ξ ∈ Icc (0 : ℝ) d,
      (ζ ξ)^2 = (t : ℂ)-I*(ξ : ℂ))
    (hH : ∀ ξ ∈ Icc (0 : ℝ) d,
      ‖H ((t : ℂ)-I*(ξ : ℂ))‖ ≤ 2)
    (hder : ∀ ξ ∈ Icc (0 : ℝ) d,
      HasDerivAt
        (fun v : ℝ => F (v : ℂ))
        (ζ ξ*H ((t : ℂ)-I*(ξ : ℂ))) ξ) :
    ‖F (d : ℂ)-F 0‖ ≤
      4*Real.sqrt t*d := by

  have hbound (ξ : ℝ)
      (hξ : ξ ∈ Icc (0 : ℝ) d) :
      ‖ζ ξ*H ((t : ℂ)-I*(ξ : ℂ))‖ ≤
        4*Real.sqrt t := by

    have hn :
        ‖ζ ξ‖^2 ≤ 4*t := by

      rw [← norm_pow,hroot ξ hξ]

      calc
        _ ≤ ‖(t : ℂ)‖ + ‖I*(ξ : ℂ)‖ :=
          norm_sub_le _ _
        _ = t+ξ := by
          simp [norm_mul,
            Complex.norm_of_nonneg ht.le,
            Complex.norm_of_nonneg hξ.1]
        _ ≤ 4*t := by
          linarith only [hξ.2,hdt,ht]

    have hz :
        ‖ζ ξ‖ ≤ 2*Real.sqrt t := by

      apply (sq_le_sq₀
        (norm_nonneg _) (by positivity)).mp

      rw [mul_pow,Real.sq_sqrt ht.le]

      simpa using hn

    rw [norm_mul]

    calc
      _ ≤ (2*Real.sqrt t)*2 :=
        mul_le_mul hz (hH ξ hξ)
          (norm_nonneg _) (by positivity)
      _ = _ := by ring

  have Hdist :=
    (convex_Icc (0 : ℝ) d).
      norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun ξ hξ =>
        (hder ξ hξ).hasDerivWithinAt)
      hbound
      (show (0 : ℝ) ∈ Icc 0 d from
        ⟨le_rfl,hd⟩)
      (show d ∈ Icc 0 d from
        ⟨hd,le_rfl⟩)

  simpa [Real.norm_eq_abs,abs_of_nonneg hd]
    using Hdist

/-- Absorption into the verified signed B5
small-height exterior decay. -/
theorem c17_middle_absorb
    (base shifted : ℂ)
    (e t D V B xstar : ℝ)
    (he : 0 < e)
    (ht : 0 < t)
    (hD : 0 ≤ D)
    (hB : 0 ≤ B)
    (hx : 0 ≤ xstar)
    (hV : 3840*D ≤ V)
    (htV : V*e^2 ≤ t)

    (hB5 :
      base.re ≤
        -(e/480)*t*Real.sqrt t)

    (hshift :
      ‖shifted-base‖ ≤
        4*D*e^3*Real.sqrt t) :

    shifted.re-B*e*xstar ≤
      -(e/960)*t*Real.sqrt t := by

  have h1 :=
    mul_le_mul_of_nonneg_right
      hV (sq_nonneg e)

  have h2 :
      3840*D*e^2 ≤ t :=
    h1.trans htV

  have h3 :=
    mul_le_mul_of_nonneg_right
      h2 (show 0 ≤ e*Real.sqrt t
        by positivity)

  have hcost :
      4*D*e^3*Real.sqrt t ≤
        (e/960)*t*Real.sqrt t := by

    nlinarith only [h3]

  have hr :=
    (Complex.re_le_norm
      (shifted-base)).trans
        (hshift.trans hcost)

  rw [Complex.sub_re] at hr

  linarith only [
    hr,hB5,
    mul_nonneg (mul_nonneg hB he.le) hx]

end
end Nuttall.DeficitII

#print axioms Nuttall.DeficitII.c17_literal_multiplier_bounds
#print axioms Nuttall.DeficitII.c17_radial_error
#print axioms Nuttall.DeficitII.c17_root_caps
#print axioms Nuttall.DeficitII.c17_multiplier_signs
#print axioms Nuttall.DeficitII.c17_hessian_positive
#print axioms Nuttall.DeficitII.c17_strict_profile_drop
#print axioms Nuttall.DeficitII.c17_scaled_jets
#print axioms Nuttall.DeficitII.c17_middle_shift
#print axioms Nuttall.DeficitII.c17_middle_absorb
