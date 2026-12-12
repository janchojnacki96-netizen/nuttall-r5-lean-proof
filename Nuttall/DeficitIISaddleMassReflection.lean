import Nuttall.DeficitIISaddleWindowMass

namespace Nuttall.DeficitII

open MeasureTheory
open scoped ComplexConjugate

noncomputable section

theorem c12_vertical_reflection
    (z : ℂ) (s : ℝ) :
    c12Vertical (conj z) s =
      conj (c12Vertical z (-s)) := by
  simp [c12Vertical, Complex.conj_I]

/-- Reflection on an actual finite real window.
Both integrals have the same upward orientation. -/
theorem c12_window_reflection
    (W : ℝ)
    (hW : 0 ≤ W)
    (F G : ℝ → ℂ)
    (h : ∀ s ∈ c12Window W,
      G s = conj (F (-s))) :
    (∫ s in c12Window W, G s) =
      conj (∫ s in c12Window W, F s) := by

  have hle : -W ≤ W := by linarith

  calc
    _ = ∫ s in c12Window W,
          conj (F (-s)) :=
      setIntegral_congr_fun measurableSet_Icc h
    _ = ∫ s in (-W)..W,
          conj (F (-s)) := by
      rw [intervalIntegral.integral_of_le hle,
        c12Window, integral_Icc_eq_integral_Ioc]
    _ = ∫ s in (-W)..W, conj (F s) := by
      simpa only [neg_neg] using
        (intervalIntegral.integral_comp_neg
          (a := -W) (b := W)
          (fun s => conj (F s)))
    _ = conj (∫ s in (-W)..W, F s) :=
      intervalIntegral.intervalIntegral_conj
    _ = _ := by
      rw [intervalIntegral.integral_of_le hle,
        c12Window, integral_Icc_eq_integral_Ioc]

theorem c12_jacobian_real :
    conj
      (Complex.I /
        (2 * (Real.pi : ℂ) * Complex.I)) =
      Complex.I /
        (2 * (Real.pi : ℂ) * Complex.I) := by
  rw [c12_vertical_jacobian]
  simp only [map_inv₀, Complex.conj_ofReal]

/-- Actual lower contour mass is the conjugate
of the upper contour mass.

Only reflection of the physical density is required.
No branch equality for phi itself is postulated. -/
theorem c12_contour_reflection
    (q W : ℝ)
    (hW : 0 ≤ W)
    (f φ J : ℂ → ℂ)
    (z : ℂ)
    (hReflection : ∀ s ∈ c12Window W,
      c12OriginalWeight q f φ J
        (conj (c12Vertical z (-s))) =
      conj (c12OriginalWeight q f φ J
        (c12Vertical z (-s)))) :
    c12ContourMass q f φ J (conj z) W =
      conj (c12ContourMass q f φ J z W) := by

  unfold c12ContourMass
  apply c12_window_reflection W hW
  intro s hs

  unfold c12RawDensity

  rw [c12_vertical_reflection,
    hReflection s hs,
    map_mul, c12_jacobian_real]

/-- The lower approximation error is identical
to the upper approximation error. -/
theorem c12_reflected_mass_error
    (Ap Am mp : ℂ)
    (E : ℝ)
    (hA : Am = conj Ap)
    (hE : ‖Ap - mp‖ ≤ E) :
    ‖Am - conj mp‖ ≤ E := by
  rw [hA, ← map_sub, Complex.norm_conj]
  exact hE

end

end Nuttall.DeficitII
