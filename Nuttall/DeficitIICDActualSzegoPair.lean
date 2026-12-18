import Nuttall.DeficitIIFirstModeSzegoReplacement
import Nuttall.DeficitIISaddleExpansion
import Nuttall.DeficitIIActualSaddleRoom

namespace Nuttall.DeficitII
open Complex Set Nuttall.DeficitI TruncatedDeformation CurvedRoot
open SzegoLocalTubeBound SzegoRegularizedTrace
open scoped ComplexConjugate
noncomputable section
set_option autoImplicit false

/-- The selected stationary root gives a fixed quadratic-height
gap, equally for its physical node and the conjugate. No new
stationary root or adjusted vertical coordinate is selected. -/
theorem c209_actual_saddle_height_pair
    {e lam B L : ℝ} (S : TempoA16Saddle e lam) (z : ℂ)
    (he : 0 < e) (he₁ : e ≤ 1) (hB : 0 < B) (hL : 0 ≤ L)
    (hz : ‖z-((B*e:ℝ):ℂ)‖ ≤ L*e^2)
    (hsmall : L*(2*B+L)*e ≤ B^2/2) :
    let w := c18W S.a S.b z
    let r := B^2*e^2/4
    0 < r ∧ S.b+2*r ≤ |w.im| ∧ S.b+2*r ≤ |(conj w).im| := by
  intro w r
  let c : ℂ := ((B*e:ℝ):ℂ)
  have hc : ‖c‖ = B*e := by
    dsimp [c]
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hB.le he.le)]
  have he₂ : e^2 ≤ e := by nlinarith only [mul_nonneg he.le (sub_nonneg.mpr he₁)]
  have hsum : ‖z+c‖ ≤ (2*B+L)*e := by
    rw [show z+c=(z-c)+2*c by ring]
    calc
      _ ≤ ‖z-c‖+‖(2:ℂ)*c‖ := norm_add_le _ _
      _ ≤ L*e^2+2*(B*e) := by
        rw [norm_mul,hc,show ‖(2:ℂ)‖=2 by norm_num]
        exact add_le_add hz le_rfl
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left he₂ hL]
  have hsq : ‖z^2-c^2‖ ≤ (B^2/2)*e^2 := by
    rw [show z^2-c^2=(z-c)*(z+c) by ring,norm_mul]
    calc
      _ ≤ (L*e^2)*((2*B+L)*e) :=
        mul_le_mul hz hsum (norm_nonneg _) (by positivity)
      _ = (L*(2*B+L)*e)*e^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsmall (sq_nonneg _)
  have hRe := (Complex.abs_re_le_norm (z^2-c^2)).trans hsq
  have hcRe : (c^2).re=(B*e)^2 := by simp [c,pow_two,Complex.mul_re]
  rw [Complex.sub_re,hcRe] at hRe
  have hw : w.im=S.b+(z^2).re := by
    simp [w,c18W,cartPoint_im,Complex.mul_im]
  have hr : 0 < r := by dsimp [r]; positivity
  have hb : S.b+2*r ≤ w.im := by
    rw [hw]
    dsimp [r]
    nlinarith only [(abs_le.mp hRe).1]
  exact ⟨hr,hb.trans (le_abs_self _),by simpa only [Complex.conj_im,abs_neg] using hb.trans (le_abs_self _)⟩

/-- Use the C54 logarithmic replacement at the two actual
conjugate nodes and exactly the same half-gap radius. -/
theorem c209_actual_saddle_szego_pair
    {e lam B L d δ Lχ M : ℝ} (S : TempoA16Saddle e lam) (z : ℂ)
    {χ χ' : ℝ → ℝ}
    (he : 0 < e) (he₁ : e ≤ 1) (hB : 0 < B) (hL : 0 ≤ L)
    (hz : ‖z-((B*e:ℝ):ℂ)‖ ≤ L*e^2) (hsmall : L*(2*B+L)*e ≤ B^2/2)
    (hd : 0 < d) (hδ : 0 < δ) (hLχ : 0 ≤ Lχ) (hlarge : 144 ≤ d*δ)
    (hcont : ContinuousOn χ (Icc (-S.b) S.b))
    (hχ : ∀ y ∈ Ioo (-S.b) S.b, S.a < χ y)
    (hc : ContinuousOn χ' (Ioo (-S.b) S.b))
    (hder : ∀ y ∈ Ioo (-S.b) S.b, |χ' y| ≤ Lχ)
    (hsource : ∀ y ∈ Icc (-S.b) S.b, δ ≤ ‖cartPoint (χ y) y‖ ∧
      -‖cartPoint (χ y) y‖/2 ≤ χ y) :
    let w := c18W S.a S.b z
    let r := B^2*e^2/4
    let E := szegoExponent S.a S.b χ χ' (firstModeLog d)
    let E₀ := szegoExponent S.a S.b χ χ' (fun v => (7/4:ℂ)*Complex.log v)
    ∀ x : ℂ, x=w ∨ x=conj w → ‖curvedRoot S.a S.b χ x‖ ≤ M →
      ‖E x-E₀ x‖ ≤ M*(55*(Lχ+1)/(d*δ*r)) := by
  intro w r E E₀ x hx hM
  obtain ⟨hr,hw,hcw⟩ := c209_actual_saddle_height_pair S z he he₁ hB hL hz hsmall
  change 0 < r at hr
  change S.b+2*r ≤ |w.im| at hw
  change S.b+2*r ≤ |(conj w).im| at hcw
  have hg : S.b+r ≤ |x.im| := by
    rcases hx with hx|hx
    · rw [hx]
      linarith only [hr,hw]
    · rw [hx]
      linarith only [hr,hcw]
  exact (c54_szegoExponent_error S.b_pos hd hδ hLχ hr hlarge hcont hχ hc hder hsource hg).trans
    (mul_le_mul_of_nonneg_right hM (by positivity))

end
end Nuttall.DeficitII
