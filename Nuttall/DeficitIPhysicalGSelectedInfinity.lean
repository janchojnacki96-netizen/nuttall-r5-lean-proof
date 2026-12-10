import Nuttall.DeficitIPhysicalGInfinity
import Nuttall.DeficitICurvedRoot
import Nuttall.DeficitIPhysicalPhaseAdapter

/-! All-direction infinity limit for the actual curved-cut G of §5. -/

open Complex MeasureTheory Set Filter Bornology
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.PhysicalPhaseAdapter
open scoped Topology

namespace Nuttall.DeficitI

/-- This avoids exponentiating a difference of logarithms on uncontrolled
branches: integrality q·λ=p is used on the one principal log of v. -/
theorem physical_localG_exp_ratio
    {q lam u h R ε : ℝ} {p : ℕ} {w v : ℂ}
    (hh : 0 < h) (hp : q * lam = p) (hv : v ≠ 0) :
    Complex.exp ((q : ℂ) * localG u h R lam ε w v) / w^p =
      Complex.exp ((q : ℂ) *
        ((((2/R-ε)*u : ℝ):ℂ) * v + (lam : ℂ) * Complex.log (h : ℂ) - (ε*h:ℝ))) *
      Complex.exp ((q : ℂ) * ((2:ℂ) - (ε : ℂ) * w) * Complex.log (1-v)) / (w*v)^p := by
  have hpC : (q : ℂ) * (lam : ℂ) = (p : ℂ) := by exact_mod_cast hp
  have he : (q : ℂ) * localG u h R lam ε w v =
      (q : ℂ) * ((((2/R-ε)*u : ℝ):ℂ) * v + (lam : ℂ) * Complex.log (h : ℂ) - (ε*h:ℝ)) +
      (q : ℂ) * ((2:ℂ) - (ε : ℂ) * w) * Complex.log (1-v) - (p : ℂ) * Complex.log v := by
    simp only [localG, Complex.ofReal_mul, Complex.ofReal_log hh.le]
    linear_combination -Complex.log v * hpC
  rw [he, Complex.exp_sub, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_log hv, div_div,
    mul_pow, mul_comm (v^p)]

/-- Use the genuine curved root normalized at infinity. No directional
restriction on the target w is imposed. Constants q and p are fixed. -/
theorem physical_curvedG_exp_ratio_at_infinity
    {a b u h R lam ε q : ℝ} {χ : ℝ → ℝ} {p : ℕ}
    (hb : 0 < b) (hu : 0 < u) (hh : 0 < h)
    (hb₂ : b^2 = 4*u*h) (hp : q*lam = p)
    (hc : ContinuousOn χ (Icc (-b) b))
    (hχ : ∀ y ∈ Ioo (-b) b, a < χ y) :
    Tendsto (fun w : ℂ =>
      let v := ((a : ℂ) - w + curvedRoot a b χ w)/(2*(u:ℂ))
      Complex.exp ((q : ℂ) * localG u h R lam ε w v) / w^p)
      (cocompact ℂ) (𝓝 1) := by
  let T (w : ℂ) := curvedRoot a b χ w
  let v (w : ℂ) := ((a : ℂ) - w + T w)/(2*(u:ℂ))
  have hi : Tendsto (fun w : ℂ => w⁻¹) (cocompact ℂ) (𝓝 0) := by
    rw [← Metric.cobounded_eq_cocompact]
    exact Filter.tendsto_inv₀_cobounded
  have hNZ (z : ℂ) : ∀ᶠ w in cocompact ℂ, w ≠ z :=
    (isCompact_singleton (x := z)).compl_mem_cocompact
  have hT : Tendsto (fun w => T w / w) (cocompact ℂ) (𝓝 1) := curvedRoot_at_infinity hb hc hχ
  have hAlg : ∀ᶠ w in cocompact ℂ, v w = (2 * (h:ℂ))/(w-(a:ℂ)+T w) := by
    filter_upwards [hNZ (cartPoint a b), hNZ (cartPoint a (-b))] with w hA hB
    apply physical_rational_sheet_eq hu hh
    have H := curvedRoot_square (χ := χ) hA hB
    have hbc : (b:ℂ)^2 = 4*(u:ℂ)*(h:ℂ) := by exact_mod_cast hb₂
    dsimp [T]
    rw [H,←hbc]
    unfold cartPoint
    push_cast
    linear_combination -(b:ℂ)^2 * Complex.I_sq
  have hwv : Tendsto (fun w : ℂ => w*v w) (cocompact ℂ) (𝓝 (h:ℂ)) := by
    apply (physical_rational_sheet_tendsto (a := a) (h := h) hi hT (hNZ 0)).congr'
    exact hAlg.mono fun w hw => by
      change w * ((2 * (h:ℂ))/(w-(a:ℂ)+T w)) = w * v w
      rw [hw]
  have hv : Tendsto v (cocompact ℂ) (𝓝 0) := by
    have H : Tendsto (fun w : ℂ => w⁻¹ * (w*v w)) (cocompact ℂ) (𝓝 0) := by
      simpa using hi.mul hwv
    apply H.congr'
    filter_upwards [hNZ 0] with w hw
    rw [←mul_assoc,inv_mul_cancel₀ hw,one_mul]
  have hvNZ : ∀ᶠ w in cocompact ℂ, v w ≠ 0 := by
    have H := hwv.eventually (isOpen_compl_singleton.mem_nhds (show (h:ℂ) ∈ ({(0:ℂ)} : Set ℂ)ᶜ by
      simpa using hh.ne'))
    filter_upwards [H] with w hw h
    exact hw (by simp [h])
  apply (physical_expG_normalized_tendsto (κ := (2/R-ε)*u) (ε := ε) hh hp hv hwv).congr'
  exact hvNZ.mono fun _ hw => (physical_localG_exp_ratio (u := u) (R := R) (ε := ε) hh hp hw).symm

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.physical_localG_exp_ratio
#print axioms Nuttall.DeficitI.physical_curvedG_exp_ratio_at_infinity
