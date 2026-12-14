import Nuttall.DeficitIISaddleGaussianPhysicalReflection

namespace Nuttall.DeficitII

open Complex Set
open Nuttall.DeficitI TruncatedDeformation
open Nuttall.DeficitI.PhysicalPhaseAdapter Nuttall.DeficitI.OuterLog
open Nuttall.DeficitI.OuterWeight Nuttall.DeficitI.RightStripPhase
open scoped ComplexConjugate

noncomputable section

set_option autoImplicit false

/-- Reflect the actual action exponential without dividing by the
Dirichlet tail or assuming reflection of an unexponentiated log. -/
theorem d100_literal_action_exp_conj
    (q p : ℕ) {a b u h R lam e : ℝ} {χ : ℝ → ℝ} {w : ℂ}
    (hu : 0 < u) (hb : 0 < b) (hi : w.im ≠ 0) (hx : 0 < w.re)
    (hp : (q:ℝ)*lam = (p:ℝ))
    (hχ : ∀ t ∈ Icc (-b) b, χ (-t) = χ t)
    (ha : w ≠ cartPoint a b) (hc : w ≠ cartPoint a (-b)) :
    let φ := c18LiteralPhi a b u h R lam e χ
    Complex.exp ((q:ℂ)*c13Action e φ (conj w)) =
      conj (Complex.exp ((q:ℂ)*c13Action e φ w)) := by
  intro φ
  let G := c18LiteralG a b u h R lam e χ
  let L := orientedMellinLevel a u h R lam e
  let E : ℂ := ((2*Real.log 2*e:ℝ):ℂ)
  have hRank : (q:ℂ)*(lam:ℂ) = (p:ℂ) := by exact_mod_cast hp
  have hFactor (v : ℂ) :
      Complex.exp ((q:ℂ)*c13Action e φ v) =
        c13Gauge q p L (G v) *
          Complex.exp (-(q:ℂ)*(physicalMellinPotential e v+E*v)) := by
    unfold c13Gauge
    rw [← Complex.exp_add]
    congr 1
    change (q:ℂ)*(2*G v-physicalMellinPotential e v-
      ((L:ℂ)-(lam:ℂ)*(Real.pi:ℂ)*I)-E*v) = _
    linear_combination ((Real.pi:ℂ)*I)*hRank
  rw [hFactor, hFactor, show G (conj w) = conj (G w) from d95_literal_G_conj hu hb hi hχ ha hc,
    c13_gauge_conj, c13_potential_conj e hx, map_mul, ← Complex.exp_conj]
  have hE : conj E = E := Complex.conj_ofReal _
  simp only [map_neg, map_mul, map_add, Complex.conj_natCast, hE]

private theorem d100_cpow_real_conj {v : ℂ} (hv : 0 < v.re) (r : ℝ) :
    (conj v)^((r:ℝ):ℂ) = conj (v^((r:ℝ):ℂ)) := by
  have ha : v.arg ≠ Real.pi := fun hh =>
    (not_lt_of_ge hv.le) (Complex.arg_eq_pi_iff.mp hh).1
  rw [Complex.conj_cpow _ _ ha, Complex.conj_ofReal]

/-- The selected positive-real-part square root is preserved. This
identifies the model at the reflected center with conjugated curvature;
the physical equality of the lower Hessian is a separate question. -/
theorem d100_gauss_model_conj
    (q : ℕ) (e : ℝ) (φ : ℂ → ℂ) (w κ : ℂ)
    (hq : 0 < q) (hw : 0 < w.re) (hκ : 0 < κ.re)
    (ha : Complex.exp ((q:ℂ)*c13Action e φ (conj w)) =
      conj (Complex.exp ((q:ℂ)*c13Action e φ w))) :
    c14GaussMass q e φ (conj w) (conj κ) =
      conj (c14GaussMass q e φ w κ) := by
  let K : ℝ := 4*Real.pi*(q:ℝ)
  have hqR : (0:ℝ) < q := by exact_mod_cast hq
  have hK : 0 < K := by dsimp [K]; positivity
  have hT : 0 < ((K:ℂ)*κ).re := by
    rw [Complex.re_ofReal_mul]
    exact mul_pos hK hκ
  have hCoeff : (K:ℂ) = 4*(Real.pi:ℂ)*(q:ℂ) := by dsimp [K]; push_cast; ring
  unfold c14GaussMass
  rw [ha, ← hCoeff]
  have hP := d100_cpow_real_conj hw (7/4:ℝ)
  have hS := d100_cpow_real_conj hT (1/2:ℝ)
  rw [show (7/4:ℂ) = ((7/4:ℝ):ℂ) by norm_num, hP]
  unfold c12Half
  rw [show (1/2:ℂ) = ((1/2:ℝ):ℂ) by norm_num,
    show (K:ℂ)*conj κ = conj ((K:ℂ)*κ) by simp, hS]
  simp only [map_div₀, map_mul]

end
end Nuttall.DeficitII
