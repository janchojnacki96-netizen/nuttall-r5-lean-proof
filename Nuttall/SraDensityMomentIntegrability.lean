import Nuttall.SraReciprocalDensityIntegral
import Nuttall.LaplaceDensityShiftIntegrability
import Nuttall.TripleDeterminantIntegrability

namespace Nuttall

open MeasureTheory Set Filter
open scoped Topology

/-- Finite scalar moments supply all absolute integrability conditions
of the paired determinant. -/
theorem shiftedToeplitz_pos_of_density_moments {n r : ℕ} (hnr : n ≤ r)
    {f : ℝ → ℝ} (hf : Measurable f) (hzero : ∀ t≤0, f t=0)
    (hM : ∀ k : ℕ, IntegrableOn (fun t => t^k*f t) (Ioi (0:ℝ)) volume)
    (hTP : ∀ x z : Fin n → ℝ, StrictMono x → StrictMono z → (∀ i, z i < x i) →
      0 < (Matrix.of (fun i j => f (x i-z j))).det) :
    0 < (shiftedToeplitzBlock (reciprocalMoments f) r n).det := by
  let μ : Measure ℝ := volume.restrict (Ioi (0:ℝ))
  have hM' (k : ℕ) : IntegrableOn (fun t => t^k*f t) (Ici (0:ℝ)) volume := by
    simpa only [IntegrableOn,restrict_Ioi_eq_restrict_Ici] using hM k
  have hPair (i j : Fin n) : Integrable
      (fun z : ℝ × ℝ => reciprocalLeft i z.1*f (z.1+z.2)*reciprocalRight r j z.2)
      (μ.prod μ) := by
    let a := (Fin.rev i).val
    let b := r-n+j.val
    have H := (integrable_betaPairedProduct a b hf (hM' (a+b+1))).div_const
      ((a.factorial:ℝ)*b.factorial)
    simp only [← restrict_Ioi_eq_restrict_Ici] at H
    exact H.congr (Eventually.of_forall fun z => by
      dsimp [reciprocalLeft,reciprocalRight,a,b]
      ring)
  apply shiftedToeplitz_recipient_pos_of_density hnr f (reciprocalMoments f) hTP
  · intro x j
    have H := (integrable_shifted_density_pow hf hzero
      (by simpa using hM 0) (r-n+j.val) (hM _) x).div_const ((r-n+j.val).factorial:ℝ)
    simpa only [IntegrableOn,reciprocalRight,mul_div_assoc] using H
  · intro i j
    change Integrable (fun x => reciprocalLeft i x *
      (∫ y,f (x+y)*reciprocalRight r j y ∂μ)) μ
    refine (hPair i j).integral_prod_left.congr ?_
    filter_upwards with x
    change (∫ y,reciprocalLeft i x * f (x+y)*reciprocalRight r j y ∂μ) =
      reciprocalLeft i x * (∫ y,f (x+y)*reciprocalRight r j y ∂μ)
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    ring
  · let Q := Set.univ.pi fun _ : Fin n => Ioi (0:ℝ)
    have hQ : Measure.pi (fun _ : Fin n => μ) = volume.restrict Q := by
      simp only [μ,Q,MeasureTheory.volume_pi,Measure.restrict_pi_pi]
    have Hp := integrable_tripleDeterminant μ μ reciprocalLeft (reciprocalRight r)
      (fun x y => f (x+y)) hPair
    rw [hQ,Measure.prod_restrict] at Hp
    exact Hp
  · intro i j
    exact reciprocalMoments_eq_paired hnr f i j
      (integrable_betaTriangleProduct _ _ hf (hM' _))

#print axioms shiftedToeplitz_pos_of_density_moments

end Nuttall
