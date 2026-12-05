import Nuttall.FourierRoundedProduct
import W5.VerifiedIntervalRealSemantics

namespace Nuttall

open W5

/-- Verify a proposed grid integer noncircularly, by comparing its
allowed radius with the rational endpoints of an independent enclosure. -/
def witnessGridIntervalCheck (d a e : ℤ) (I : QInterval) : Bool :=
  decide (((a:ℚ)-(e:ℚ))/(d:ℚ) ≤ I.lo ∧
    I.hi ≤ ((a:ℚ)+(e:ℚ))/(d:ℚ))

theorem abs_witnessGridIntervalCheck {d a e : ℤ} (hd : 0 < d)
    {I : QInterval} {x : ℝ} (hx : I.ContainsReal x)
    (hc : witnessGridIntervalCheck d a e I = true) :
    |(a:ℝ)/(d:ℝ)-x| ≤ (e:ℝ)/(d:ℝ) := by
  simp only [witnessGridIntervalCheck,decide_eq_true_eq] at hc
  have hl : ((a:ℝ)-(e:ℝ))/(d:ℝ) ≤ (I.lo:ℝ) := by exact_mod_cast hc.1
  have hu : (I.hi:ℝ) ≤ ((a:ℝ)+(e:ℝ))/(d:ℝ) := by exact_mod_cast hc.2
  rw [sub_div] at hl
  rw [add_div] at hu
  exact abs_le.mpr ⟨by linarith only [hx.2,hu],by linarith only [hx.1,hl]⟩

/-- A pair of independently enclosed trigonometric coordinates certified
to one grid unit gives the two-unit starting error for the FFT twiddles. -/
theorem norm_witnessGridIntervalCheck_root {d : ℤ} (hd : 0 < d)
    (a : FourierGridPair) {I J : QInterval} {w : ℂ}
    (hI : I.ContainsReal w.re) (hJ : J.ContainsReal w.im)
    (hcheck : (witnessGridIntervalCheck d a.re 1 I &&
        witnessGridIntervalCheck d a.im 1 J) = true) :
    ‖a.decode d-w‖ ≤ 2/(d:ℝ) := by
  simp only [Bool.and_eq_true] at hcheck
  obtain ⟨hr,hi⟩ := hcheck
  have h₁ := abs_witnessGridIntervalCheck hd hI hr
  have h₂ := abs_witnessGridIntervalCheck hd hJ hi
  calc
    _ ≤ |(a.decode d-w).re|+|(a.decode d-w).im| :=
      Complex.norm_le_abs_re_add_abs_im _
    _ ≤ 1/(d:ℝ)+1/(d:ℝ) := by
      simpa only [Complex.sub_re,Complex.sub_im,FourierGridPair.decode,Int.cast_one] using
        add_le_add h₁ h₂
    _ = _ := by ring

#print axioms abs_witnessGridIntervalCheck
#print axioms norm_witnessGridIntervalCheck_root

end Nuttall
