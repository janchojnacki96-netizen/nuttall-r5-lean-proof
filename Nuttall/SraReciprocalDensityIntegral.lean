import Nuttall.SraDoubleMomentPositivity
import Nuttall.DoubleBetaMoment
import Nuttall.ShiftedToeplitzBlock

namespace Nuttall

open MeasureTheory Set

noncomputable def reciprocalMoments (f : ℝ → ℝ) (k : ℕ) : ℝ :=
  (∫ t in Ioi (0:ℝ), t^k*f t)/(k.factorial:ℝ)

noncomputable def reciprocalLeft {n : ℕ} (i : Fin n) (x : ℝ) : ℝ :=
  x^(Fin.rev i).val / ((Fin.rev i).val.factorial:ℝ)

noncomputable def reciprocalRight {n : ℕ} (r : ℕ) (j : Fin n) (y : ℝ) : ℝ :=
  y^(r-n+j.val) / ((r-n+j.val).factorial:ℝ)

theorem reciprocalMoments_eq_paired {n r : ℕ} (hnr : n ≤ r)
    (f : ℝ → ℝ) (i j : Fin n)
    (hi : Integrable (betaTriangleProduct (Fin.rev i).val (r-n+j.val) f)
      ((volume.restrict (Ici (0:ℝ))).prod (volume.restrict (Ici (0:ℝ))))) :
    reciprocalMoments f (r+j.val-i.val) =
      ∫ x in Ioi (0:ℝ), reciprocalLeft i x *
        (∫ y in Ioi (0:ℝ), f (x+y)*reciprocalRight r j y) := by
  have E : (Fin.rev i).val+(r-n+j.val)+1 = r+j.val-i.val := by
    rw [Fin.val_rev]
    have := i.isLt
    omega
  simpa only [reciprocalMoments,reciprocalLeft,reciprocalRight,E] using
    (double_beta_moment_normalized (Fin.rev i).val (r-n+j.val) f hi).symm

/-- Two ordered density integrals give the strict sign of the reciprocal
minor under the exact total-positivity and integrability hypotheses. -/
theorem shiftedToeplitz_recipient_pos_of_density {n r : ℕ} (hnr : n ≤ r)
    (f : ℝ → ℝ) (h : ℕ → ℝ)
    (hTP : ∀ x z : Fin n → ℝ, StrictMono x → StrictMono z → (∀ i, z i < x i) →
      0 < (Matrix.of (fun i j => f (x i-z j))).det)
    (hy : ∀ x (j : Fin n), IntegrableOn
      (fun y => f (x+y)*reciprocalRight r j y) (Ioi (0:ℝ)) volume)
    (hx : ∀ i j : Fin n, IntegrableOn
      (fun x => reciprocalLeft i x*(∫ y in Ioi (0:ℝ),f (x+y)*reciprocalRight r j y))
      (Ioi (0:ℝ)) volume)
    (hi : IntegrableOn
      (fun z : (Fin n → ℝ) × (Fin n → ℝ) =>
        tripleDeterminant reciprocalLeft (reciprocalRight r) (fun x y => f (x+y)) z.1 z.2)
      ((Set.univ.pi fun _ : Fin n => Ioi (0:ℝ)) ×ˢ (Set.univ.pi fun _ : Fin n => Ioi (0:ℝ))) volume)
    (hm : ∀ i j : Fin n, h (r+j.val-i.val) =
      ∫ x in Ioi (0:ℝ),reciprocalLeft i x*(∫ y in Ioi (0:ℝ),f (x+y)*reciprocalRight r j y)) :
    0 < (shiftedToeplitzBlock h r n).det := by
  have H := doubleMoment_det_pos_of_ordered reciprocalLeft (reciprocalRight r)
    (fun x y => f (x+y)) hy hx hi
    (fun x y hxs hys hxp hyp => sra_ordered_integrand_pos (r-n) hTP x y hxs hys hxp hyp)
  have he : shiftedToeplitzBlock h r n = Matrix.of (fun i j : Fin n =>
      ∫ x in Ioi (0:ℝ),reciprocalLeft i x*(∫ y in Ioi (0:ℝ),f (x+y)*reciprocalRight r j y)) := by
    ext i j
    have hij : i.val ≤ r+j.val := by have := i.isLt; omega
    simpa only [shiftedToeplitzBlock,Matrix.of_apply,if_pos hij] using hm i j
  rwa [he]

#print axioms reciprocalMoments_eq_paired
#print axioms shiftedToeplitz_recipient_pos_of_density

end Nuttall
