import Nuttall.LimitTwoTailAvoidance
import Nuttall.LimitTwoTailEnvelope

/-! Conditional relative tail bound for a single frozen slice.
This lemma isolates the estimates needed to apply the method to
a determinant integrand. -/
namespace Nuttall.LimitTwo
open MeasureTheory Set

theorem integral_central_lower_of_avoidance (f : ℝ → ℝ)
    {n : ℕ} (centers : Fin n → ℝ) {a b δ c : ℝ}
    (hab : a ≤ b) (hδ : 0 ≤ δ) (hcost : 2*δ*n ≤ (b-a)/2)
    (hc : 0 ≤ c) (hfi : IntegrableOn f (Icc a b))
    (hf : ∀ x ∈ Icc a b, 0 ≤ f x)
    (hminor : ∀ x ∈ Icc a b \ exclusionIntervals centers δ, c ≤ f x) :
    c*((b-a)/2) ≤ ∫ x in Icc a b, f x := by
  let G := Icc a b \ exclusionIntervals centers δ
  have hm : MeasurableSet G := measurableSet_Icc.diff
    (MeasurableSet.iUnion fun _ => measurableSet_Ioo)
  have hsub : G ⊆ Icc a b := sdiff_subset
  have hV : volume G ≠ ⊤ := ne_top_of_le_ne_top
    (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) (measure_mono hsub)
  have ht := ENNReal.toReal_mono hV (volume_avoidance_ge_half centers hab hδ hcost)
  rw [ENNReal.toReal_ofReal (by linarith : 0 ≤ (b-a)/2)] at ht
  calc
    _ ≤ c * volume.real G := mul_le_mul_of_nonneg_left ht hc
    _ = ∫ _ in G, c := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ ∫ x in G, f x := setIntegral_mono_on (integrableOn_const hV)
      (hfi.mono_set hsub) hm hminor
    _ ≤ _ := setIntegral_mono_set hfi (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx using hf x hx)
      hsub.eventuallySubset

/-- The factor A containing the polynomial leading coefficient and
the normalization of the frozen nodes cancels. No ratio is formed
when A=0. -/
theorem relative_superexp_tail_slice (f : ℝ → ℝ) {n : ℕ} (centers : Fin n → ℝ)
    {a b B δ X D A c : ℝ}
    (hab : a < b) (hδ : 0 ≤ δ) (hcost : 2*δ*n ≤ (b-a)/2)
    (hB : 1/4 ≤ B) (hX : 0 < X) (hD : 0 ≤ D) (hA : 0 < A) (hc : 0 < c)
    (hstart : 4*D*B ≤ X*Real.exp (4*B))
    (hfiC : IntegrableOn f (Icc a b)) (hfiT : IntegrableOn f (Ioi B))
    (hnonneg : ∀ u ∈ Icc a b, 0 ≤ f u)
    (hminor : ∀ u ∈ Icc a b \ exclusionIntervals centers δ, A*c ≤ f u)
    (hmajor : ∀ u ∈ Ioi B, f u ≤ A*Real.exp (D*u-X*Real.exp (4*u))) :
    (∫ u in Ioi B, f u) / (∫ u in Icc a b, f u) ≤
      Real.exp (-(3/4)*(X*Real.exp (4*B))) /
        ((3*(X*Real.exp (4*B)))*(c*((b-a)/2))) := by
  let K := X*Real.exp (4*B)
  let W := c*((b-a)/2)
  let z := Real.exp (-(3/4)*K)
  have hK : 0 < 3*K := by dsimp [K]; positivity
  have hW : 0 < W := by dsimp [W]; positivity
  have hcentral : A*W ≤ ∫ u in Icc a b, f u := by
    simpa [W, mul_assoc] using integral_central_lower_of_avoidance f centers hab.le
      hδ hcost (mul_nonneg hA.le hc.le) hfiC hnonneg hminor
  have hcentralPos := (mul_pos hA hW).trans_le hcentral
  have htail := integral_superexp_tail_le f hB hX hD hA.le hstart hfiT hmajor
  change _ ≤ z/(3*K*W)
  calc
    _ ≤ (A*z/(3*K))/(∫ u in Icc a b, f u) := div_le_div_of_nonneg_right htail hcentralPos.le
    _ ≤ (A*z/(3*K))/(A*W) := div_le_div_of_nonneg_left (by positivity) (mul_pos hA hW) hcentral
    _ = _ := by field_simp

#print axioms integral_central_lower_of_avoidance
#print axioms relative_superexp_tail_slice
end Nuttall.LimitTwo
