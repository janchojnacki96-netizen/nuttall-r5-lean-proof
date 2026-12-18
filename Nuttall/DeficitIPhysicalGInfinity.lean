import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
The scalar G conjugation is normalized at infinity without adding
principal logarithms of two large complex arguments.
-/

open Filter Complex Set
open scoped Topology

namespace Nuttall.DeficitI

/-- Rationalized physical sheet: if T(w)/w tends to 1, then wv→h. -/
theorem physical_rational_sheet_tendsto
    {l : Filter ℂ} {T : ℂ → ℂ} {a h : ℝ}
    (hi : Tendsto (fun w : ℂ => w⁻¹) l (𝓝 0))
    (hT : Tendsto (fun w => T w / w) l (𝓝 1))
    (hnz : ∀ᶠ w in l, w ≠ 0) :
    Tendsto (fun w : ℂ => w * ((2 * (h : ℂ)) / (w - (a : ℂ) + T w))) l (𝓝 (h : ℂ)) := by
  have H : Tendsto (fun w : ℂ => 1 - (a : ℂ) * w⁻¹ + T w / w) l (𝓝 (2 : ℂ)) := by
    convert (((tendsto_const_nhds (x := (1 : ℂ))).sub (hi.const_mul (a : ℂ))).add hT) using 1
    norm_num
  have L := tendsto_const_nhds (x := 2 * (h : ℂ)) |>.div H (by norm_num : (2 : ℂ) ≠ 0)
  rw [show (2 * (h : ℂ)) / 2 = (h : ℂ) by ring] at L
  apply L.congr'
  filter_upwards [hnz] with w hw
  change (2 * (h : ℂ)) / (1 - (a : ℂ) * w⁻¹ + T w / w) = _
  rw [show 1 - (a : ℂ) * w⁻¹ + T w / w = (w - (a : ℂ) + T w) / w by
    rw [add_div, sub_div, div_self hw, div_eq_mul_inv (a : ℂ) w]]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

/-- The selected quadratic sheet in manuscript §5 rationalizes before
taking infinity. The product identity itself establishes the denominator
nonzero. -/
theorem physical_rational_sheet_eq {w T : ℂ} {a u h : ℝ} (hu : 0 < u) (hh : 0 < h)
    (hT : T^2 = (w-(a:ℂ))^2 + 4*(u:ℂ)*(h:ℂ)) :
    ((a:ℂ)-w+T)/(2*(u:ℂ)) = 2*(h:ℂ)/(w-(a:ℂ)+T) := by
  have H : ((a:ℂ)-w+T)*(w-(a:ℂ)+T) = 4*(u:ℂ)*(h:ℂ) := by linear_combination hT
  have hu₀ : (u:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
  have hh₀ : (h:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  have hden : w-(a:ℂ)+T ≠ 0 := by
    intro hz
    rw [hz,mul_zero] at H
    exact (mul_ne_zero (mul_ne_zero (by norm_num) hu₀) hh₀) H.symm
  apply (div_eq_div_iff (mul_ne_zero (by norm_num) hu₀) hden).2
  rw [H]
  ring

/-- At fixed physical q the scalar conjugating factor has, after division
by w^p, limit 1. The factor (v^{-p}) is handled as ((wv)^{-p}),
so no discontinuous log branch at infinity is invoked. -/
theorem physical_expG_normalized_tendsto
    {l : Filter ℂ} {v : ℂ → ℂ} {h κ ε q lam : ℝ} {p : ℕ}
    (hh : 0 < h) (hp : q * lam = p) (hv : Tendsto v l (𝓝 0))
    (hW : Tendsto (fun w : ℂ => w * v w) l (𝓝 (h : ℂ))) :
    Tendsto
      (fun w : ℂ =>
        Complex.exp ((q : ℂ) * ((κ : ℂ) * v w + (lam : ℂ) * Complex.log (h : ℂ)
          - (ε * h : ℝ))) *
        Complex.exp ((q : ℂ) * ((2 : ℂ) - (ε : ℂ) * w) * Complex.log (1 - v w)) /
        (w * v w) ^ p)
      l (𝓝 1) := by
  have hh0 : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  have hnz : ∀ᶠ w in l, v w ∈ ({(0 : ℂ)} : Set ℂ)ᶜ := by
    have H := hW.eventually (isOpen_compl_singleton.mem_nhds (show (h : ℂ) ∈ ({(0 : ℂ)} : Set ℂ)ᶜ by simpa using hh.ne'))
    filter_upwards [H] with w hw
    exact fun hv0 => hw (by simp [Set.mem_singleton_iff.mp hv0])
  have hvNE : Tendsto v l (𝓝[≠] (0 : ℂ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hv, hnz⟩
  have hD : HasDerivAt (fun z : ℂ => Complex.log (1-z)) (-1) 0 := by
    have H := (Complex.hasDerivAt_log (z := 1 - 0) (by simp [Complex.slitPlane])).comp
      (0 : ℂ) ((hasDerivAt_id' (0 : ℂ)).const_sub 1)
    simpa [Function.comp_def] using H
  have hLog : Tendsto (fun z : ℂ => Complex.log (1-z) / z) (𝓝[≠] 0) (𝓝 (-1)) := by
    apply hD.tendsto_slope.congr'
    exact Eventually.of_forall fun z => by rw [slope_def_field, sub_zero, sub_zero, Complex.log_one, sub_zero]
  have hPre : Tendsto (fun w : ℂ => ((2 : ℂ) - (ε : ℂ) * w) * v w)
      l (𝓝 (-(ε : ℂ) * (h : ℂ))) := by
    have H := (hv.const_mul (2 : ℂ)).sub (hW.const_mul (ε : ℂ))
    refine (by simpa using H : Tendsto (fun w : ℂ => 2 * v w - (ε : ℂ) * (w * v w)) l _).congr' ?_
    exact Eventually.of_forall fun w => by ring
  have hBig : Tendsto (fun w : ℂ => ((2 : ℂ) - (ε : ℂ) * w) * Complex.log (1 - v w))
      l (𝓝 ((ε : ℂ) * (h : ℂ))) := by
    have H := hPre.mul (hLog.comp hvNE)
    refine (by simpa only [neg_mul, mul_neg, mul_one, neg_neg, Function.comp_apply] using H :
      Tendsto (fun w : ℂ => (2 - (ε : ℂ) * w) * v w * (Complex.log (1 - v w) / v w)) l _).congr' ?_
    filter_upwards [hnz] with w hw
    have hwv : v w ≠ 0 := by simpa [Set.mem_compl_iff] using hw
    field_simp [hwv]
  let L : ℂ := (lam : ℂ) * Complex.log (h : ℂ)
  have H₁ : Tendsto (fun w : ℂ => (q : ℂ) * ((κ : ℂ) * v w + L - (ε * h : ℝ)))
      l (𝓝 ((q : ℂ) * (L - (ε * h : ℝ)))) := by
    simpa using (((hv.const_mul (κ : ℂ)).add_const L).sub_const ((ε*h:ℝ):ℂ)).const_mul (q : ℂ)
  have H₂ := hBig.const_mul (q : ℂ)
  have HE := (continuous_exp.continuousAt.tendsto.comp H₁).mul
    (continuous_exp.continuousAt.tendsto.comp H₂)
  have H := HE.div (hW.pow p) (pow_ne_zero _ hh0)
  have H' : Tendsto (fun w : ℂ =>
        Complex.exp ((q : ℂ) * ((κ : ℂ) * v w + L - (ε * h : ℝ))) *
        Complex.exp ((q : ℂ) * ((2 : ℂ) - (ε : ℂ) * w) * Complex.log (1 - v w)) /
        (w * v w) ^ p) l
      (𝓝 (Complex.exp ((q : ℂ) * (L - (ε*h:ℝ))) * Complex.exp ((q : ℂ) * ((ε : ℂ) * (h : ℂ))) /
        (h : ℂ)^p)) := by
    simpa only [Function.comp_apply, mul_assoc, Pi.div_def] using H
  have hpC : (q : ℂ) * (lam : ℂ) = (p : ℂ) := by exact_mod_cast hp
  have he : (q : ℂ) * (L - (ε*h:ℝ)) + (q : ℂ) * ((ε : ℂ) * (h : ℂ)) =
        (p : ℂ) * Complex.log (h : ℂ) := by
    push_cast
    dsimp [L]
    linear_combination Complex.log (h : ℂ) * hpC
  rw [← Complex.exp_add, he, Complex.exp_nat_mul, Complex.exp_log hh0,
    div_self (pow_ne_zero _ hh0)] at H'
  exact H'

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.physical_rational_sheet_tendsto
#print axioms Nuttall.DeficitI.physical_expG_normalized_tendsto
#print axioms Nuttall.DeficitI.physical_rational_sheet_eq
