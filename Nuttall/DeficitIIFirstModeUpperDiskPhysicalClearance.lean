import Nuttall.DeficitIIFirstModeUpperDiskPhysicalMargin
import Mathlib.Tactic

namespace Nuttall.DeficitII
open Complex Set Metric Nuttall.DeficitI Nuttall.DeficitI.TruncatedDeformation LensCommonCollar
noncomputable section

/-- On the exact upper saddle disk, the existing cone-label selector
agrees with the exterior label.  The enlarged cone parameter is only
used in the selector bound; the point, disk and stop do not change. -/
theorem c100_upper_actual_disk_exterior
    (stop : D10ActualStoppedContour)
    {e lam B : ℝ} (S : TempoA16Saddle e lam) (c : ℂ) (χ : ℝ → ℝ)
    {Fc₁ Fc₂ : ℂ → ℂ}
    (C : Chart stop.Q (stop.E true).chart.tip (stop.F true) Fc₁ Fc₂
      (stop.E true).chart.Z (stop.E true).chart.W 1)
    (he : 0 < e) (heSmall : e ≤ 1/48) (hB : 0 < B)
    (hTip : (stop.E true).chart.tip = cartPoint S.a S.b)
    (hUpper : ((stop.E true).chart.Z (-(stop.Q.t₀:ℂ))).im ≤ S.b)
    (hOrder : d8ActualStoppedLensSeam stop.E stop.Q false ≤
      d8ActualStoppedLensSeam stop.E stop.Q true)
    (hSmall : 2*stop.Q.c₁ ≤ stop.Q.C₁)
    (hReLo : (3/2:ℝ)*B^2*e^3 ≤ c.re-S.a)
    (hReHi : c.re-S.a ≤ 3*B^2*e^3)
    (hV : (5/7:ℝ)*B^2*e^2 ≤ c.im-S.b)
    (hScale : 2*stop.Q.V*stop.Q.C₁*e^6 ≤ B^2/4) :
    ∀ w ∈ closedBall c (B^2*e^3/4),
      d8ActualStoppedOuterLensLabel stop.E stop.Q (e^8) stop.F χ w = none := by
  obtain ⟨hRight,hShift,hVertical⟩ :=
    c98_upper_actual_disk_scalar_margin he heSmall hB le_rfl hReLo hReHi hV
  have hScale' : 2*stop.Q.V*stop.Q.C₁*e^6 ≤ ((9/8:ℝ)*B)^2/4 :=
    hScale.trans (by nlinarith only [sq_nonneg B])
  exact c97_native_upper_label_none_on_margin_disk stop S c χ C he heSmall
    (by positivity : 0 < (9/8:ℝ)*B) hTip hUpper hOrder hSmall hRight hShift
    hVertical hScale'

/-- The same saddle disk has half-gap clearance from all pieces lying
at or below the top of an endpoint circle, with no restriction on
their real parts. This does not assert such a height bound on the rays. -/
theorem c100_upper_actual_disk_gap_of_height {e B b : ℝ} {c v : ℂ}
    (he : 0 < e) (heSmall : e ≤ 1/48) (hB : 0 < B)
    (hScale : e^6 ≤ B^2/4) (hV : (5/7:ℝ)*B^2*e^2 ≤ c.im-b)
    (hv : v.im ≤ b+e^8) :
    2*(B^2*e^3/4) ≤ ‖v-c‖ := by
  have he2 : 0 ≤ e^2 := sq_nonneg e
  have hpow : e^8 ≤ B^2*e^2/4 := by
    calc
      e^8 = e^6*e^2 := by ring
      _ ≤ (B^2/4)*e^2 := mul_le_mul_of_nonneg_right hScale he2
      _ = B^2*e^2/4 := by ring
  have hn : 0 ≤ B^2*e^2 := by positivity
  have hSmall' := mul_le_mul_of_nonneg_right heSmall hn
  have hsep : 2*(B^2*e^3/4) ≤ c.im-v.im := by
    nlinarith only [hpow,hV,hv,hSmall',hn]
  have hi := (abs_le.mp (Complex.abs_im_le_norm (v-c))).1
  rw [Complex.sub_im] at hi
  linarith only [hsep,hi]

end
end Nuttall.DeficitII
