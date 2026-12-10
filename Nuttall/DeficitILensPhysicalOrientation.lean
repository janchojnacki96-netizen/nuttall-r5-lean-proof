import Nuttall.DeficitILensEndpointJoins
import Nuttall.DeficitILensHorizontalOverlap

/-!
Physical orientation in the endpoint overlap. The lemmas use only the
reciprocal derivative of the inverse chart, a short horizontal segment,
and a left-inverse identity at the point. No whole strip or regraphing
hypothesis is bundled into this adapter.
-/

namespace Nuttall.DeficitI.LensPhysicalOrientation

open Set
open Nuttall.DeficitI.LensEndpointAngles
open Nuttall.DeficitI.LensHorizontalOverlap

noncomputable section

/-- For the inward negative ray the velocity is `-Z'`. A positive
vertical margin with the tip sign `σ` gives the opposite transverse
sign `-σ` for the *forward* Airy chart. -/
theorem transverse_center_lower_of_inverse
    {σ my V : ℝ} {forwardPrime inversePrime : ℂ}
    (hInv : inversePrime = forwardPrime⁻¹)
    (hmy : 0 < my) (hV : 0 < V)
    (hIn : my ≤ -σ * (-inversePrime).im)
    (hN : ‖inversePrime‖ ≤ V) :
    my / V ^ 2 ≤ (-σ) * forwardPrime.im := by
  have hforward : forwardPrime = inversePrime⁻¹ := by rw [hInv, inv_inv]
  have hIn' : my ≤ σ * inversePrime.im := by
    simpa only [Complex.neg_im, neg_mul_neg] using hIn
  have hne : inversePrime ≠ 0 := by
    intro he
    rw [he, Complex.zero_im, mul_zero] at hIn'
    exact (not_lt_of_ge hIn') hmy
  have hsq : 0 < Complex.normSq inversePrime := Complex.normSq_pos.mpr hne
  have hsV : Complex.normSq inversePrime ≤ V ^ 2 := by
    rw [← Complex.sq_norm]
    exact (sq_le_sq₀ (norm_nonneg _) hV.le).2 hN
  rw [hforward, Complex.inv_im]
  have H : -σ * (-inversePrime.im / Complex.normSq inversePrime) =
      (σ * inversePrime.im) / Complex.normSq inversePrime := by ring
  rw [H]
  exact (div_le_div_of_nonneg_left hmy.le hsq hsV).trans
    (div_le_div_of_nonneg_right hIn' hsq.le)

/-- Extend an imaginary derivative margin on a short horizontal segment,
using a bound on the derivative of the forward derivative. -/
theorem transverse_signed_band_on_horizontal
    {fPrime fSecond : ℂ → ℂ} {w : ℂ} {σ η μ U K d : ℝ}
    (hσ : σ = 1 ∨ σ = -1)
    (hη : 0 ≤ η) (hK : 0 ≤ K) (hwidth : K * η ≤ μ / 2)
    (hCenter : μ ≤ σ * (fPrime w).im ∧ σ * (fPrime w).im ≤ U)
    (hDer : ∀ t ∈ Icc (-η) η, HasDerivAt fPrime (fSecond (w + (t : ℂ))) (w + (t : ℂ)))
    (hSecond : ∀ t ∈ Icc (-η) η, ‖fSecond (w + (t : ℂ))‖ ≤ K)
    (hd : d ∈ Icc (-η) η) :
    μ / 2 ≤ σ * (fPrime (w + (d : ℂ))).im ∧
      σ * (fPrime (w + (d : ℂ))).im ≤ U + μ / 2 := by
  let f : ℝ → ℂ := fun t => fPrime (w + (t : ℂ))
  have hreal (t : ℝ) (ht : t ∈ Icc (-η) η) :
      HasDerivAt f (fSecond (w + (t : ℂ))) t := by
    have hc : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 t := by
      simpa only [Complex.ofReal_one] using (hasDerivAt_id' t).ofReal_comp
    have hp : HasDerivAt (fun x : ℝ => w + (x : ℂ)) 1 t := hc.const_add w
    have H := (hDer t ht).comp t hp
    simpa [f, Function.comp_def] using H
  have h0 : (0 : ℝ) ∈ Icc (-η) η := ⟨neg_nonpos.mpr hη, hη⟩
  have hL : ‖f d - f 0‖ ≤ K * |d| := by
    simpa only [sub_zero, Real.norm_eq_abs] using
      (convex_Icc (-η) η).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun t ht => (hreal t ht).hasDerivWithinAt) hSecond h0 hd
  have hv : |(fPrime (w + (d : ℂ))).im - (fPrime w).im| ≤ μ / 2 := by
    calc
      _ = |(f d - f 0).im| := by simp [f, Complex.sub_im]
      _ ≤ ‖f d - f 0‖ := Complex.abs_im_le_norm _
      _ ≤ K * |d| := hL
      _ ≤ K * η := mul_le_mul_of_nonneg_left (abs_le.mpr hd) hK
      _ ≤ μ / 2 := hwidth
  exact signed_band_of_variation σ _ _ μ U hσ hCenter hv

/-- Upper model-line label for a physical side. A positive model imaginary
coordinate corresponds to the left at the upper tip and to the right at
the lower tip. Both arguments are booleans identifying physical sides. -/
def endpointLensUpper (tipUpper right : Bool) : Bool := Bool.xor tipUpper right

theorem endpointLensUpper_height (tipUpper right : Bool) (m : ℝ) :
    lensHeight m (endpointLensUpper tipUpper right) =
      (-sideSign tipUpper) * (sideSign right * m) := by
  cases tipUpper <;> cases right <;>
    simp [endpointLensUpper, Bool.xor, lensHeight, sideSign]

/-- At a physical signed level, the appropriate model horizontal line
is fixed by the sign of the tip, not by the label of the physical side. -/
theorem chartPoint_eq_lensHorizontal
    {z : ℂ} {m : ℝ} (upper : Bool)
    (hx : z.re ≤ 0) (hy : z.im = lensHeight m upper) :
    z = lensHorizontal m upper ‖z‖ := by
  have hmi : z.im ^ 2 = m ^ 2 := by
    rw [hy]
    cases upper <;> simp [lensHeight]
  have hrad : ‖z‖ ^ 2 - m ^ 2 = z.re ^ 2 := by
    rw [← hmi, Complex.sq_norm_sub_sq_im]
  apply Complex.ext
  · rw [lensHorizontal_re, hrad, Real.sqrt_sq_eq_abs, abs_of_nonpos hx, neg_neg]
  · simpa only [lensHorizontal_im] using hy

/-- A chart point close to a strictly negative real anchor stays on the
left and in a controlled interval of radii. -/
theorem chartPoint_radial_control
    {z : ℂ} {r e : ℝ} (hr : 0 ≤ r)
    (h : ‖z + (r : ℂ)‖ ≤ e) :
    z.re ≤ -r + e ∧ r - e ≤ ‖z‖ ∧ ‖z‖ ≤ r + e := by
  have hreal := (Complex.abs_re_le_norm (z + (r : ℂ))).trans h
  have hx : |z.re + r| ≤ e := by simpa only [Complex.add_re, Complex.ofReal_re] using hreal
  refine ⟨by linarith only [(abs_le.mp hx).2], ?_, ?_⟩
  · have H := norm_sub_le (z + (r : ℂ)) z
    have H' : r ≤ ‖z + (r : ℂ)‖ + ‖z‖ := by
      have hh : z + (r : ℂ) - z = (r : ℂ) := by ring
      rw [hh, Complex.norm_of_nonneg hr] at H
      exact H
    linarith only [H', h]
  · have H := norm_sub_le (z + (r : ℂ)) (r : ℂ)
    rw [add_sub_cancel_right, Complex.norm_of_nonneg hr] at H
    linarith only [H, h]

/-- Identify a physical point with the transported model horizontal
segment using only chart coordinates and the left-inverse certificate
at this point. The radial bounds select the intended piece. -/
theorem physical_mem_lensHorizontal
    {w z : ℂ} {Z : ℂ → ℂ} {m a b : ℝ} (tipUpper right : Bool)
    (hZ : Z z = w) (hx : z.re ≤ 0)
    (hy : z.im = (-sideSign tipUpper) * (sideSign right * m))
    (hrad : ‖z‖ ∈ Icc a b) :
    w ∈ (Z ∘ lensHorizontal m (endpointLensUpper tipUpper right)) '' Icc a b := by
  have hz := chartPoint_eq_lensHorizontal (endpointLensUpper tipUpper right) hx
    (hy.trans (endpointLensUpper_height tipUpper right m).symm)
  exact ⟨‖z‖, hrad, (congrArg Z hz.symm).trans hZ⟩

end
end Nuttall.DeficitI.LensPhysicalOrientation

#print axioms Nuttall.DeficitI.LensPhysicalOrientation.transverse_center_lower_of_inverse
#print axioms Nuttall.DeficitI.LensPhysicalOrientation.transverse_signed_band_on_horizontal
#print axioms Nuttall.DeficitI.LensPhysicalOrientation.endpointLensUpper_height
#print axioms Nuttall.DeficitI.LensPhysicalOrientation.chartPoint_eq_lensHorizontal
#print axioms Nuttall.DeficitI.LensPhysicalOrientation.chartPoint_radial_control
#print axioms Nuttall.DeficitI.LensPhysicalOrientation.physical_mem_lensHorizontal
