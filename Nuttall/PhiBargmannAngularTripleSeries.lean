import Nuttall.PhiBargmannAngularExponential

namespace Nuttall

open scoped ENNReal

noncomputable section

variable {T : ℝ} [Fact (0 < T)]

private theorem prodSeries_hasSum_of_norm {ι κ R : Type*} [NormedRing R] [CompleteSpace R]
    {f : ι → R} {g : κ → R} {sf sg : R} (hf : HasSum f sf) (hg : HasSum g sg)
    (nf : Summable (fun i => ‖f i‖)) (ng : Summable (fun j => ‖g j‖)) :
    HasSum (fun k : ι × κ => f k.1*g k.2) (sf*sg) :=
  hf.mul hg (nf.mul_norm ng).of_norm

set_option maxHeartbeats 1500000 in
/-- The absolute triple series in the torus algebra expands the
three factors corresponding to z, w, and zw. -/
theorem bargmannAngularTripleSeries_hasSum (b d c : ℂ) :
    HasSum
      (fun z : ℕ × ℕ × ℕ =>
        bargmannAngularTaylorTerm (T:=T) b (1,0) z.1 *
           (bargmannAngularTaylorTerm d (0,1) z.2.1 *
            bargmannAngularTaylorTerm c (1,1) z.2.2))
      (NormedSpace.exp (b • bargmannAngularMode (1,0)) *
        (NormedSpace.exp (d • bargmannAngularMode (0,1)) *
          NormedSpace.exp (c • bargmannAngularMode (1,1)))) := by
  let R := C(AddCircle T × AddCircle T, ℂ)
  let f : ℕ → R := bargmannAngularTaylorTerm (T:=T) b (1,0)
  let g : ℕ → R := bargmannAngularTaylorTerm (T:=T) d (0,1)
  let h : ℕ → R := bargmannAngularTaylorTerm (T:=T) c (1,1)
  let sf : R := NormedSpace.exp (b • bargmannAngularMode (1,0))
  let sg : R := NormedSpace.exp (d • bargmannAngularMode (0,1))
  let sh : R := NormedSpace.exp (c • bargmannAngularMode (1,1))
  have Nf : Summable (fun n => ‖f n‖) := bargmannAngularTaylorTerm_norm_summable b (1,0)
  have Ng : Summable (fun n => ‖g n‖) := bargmannAngularTaylorTerm_norm_summable d (0,1)
  have Nh : Summable (fun n => ‖h n‖) := bargmannAngularTaylorTerm_norm_summable c (1,1)
  have E (w : ℂ) (i : ℤ × ℤ) := bargmannAngularTaylorTerm_hasSum (T:=T) w i
  have Hgh : HasSum (fun z : ℕ × ℕ => g z.1 * h z.2) (sg*sh) := by
    convert! prodSeries_hasSum_of_norm (R:=R) (E d (0,1)) (E c (1,1)) Ng Nh using 1
  have Nghi : Summable (fun z : ℕ × ℕ => ‖g z.1 * h z.2‖) := Ng.mul_norm Nh
  change HasSum (fun z : ℕ × ℕ × ℕ => f z.1 * (g z.2.1 * h z.2.2)) (sf*(sg*sh))
  convert! prodSeries_hasSum_of_norm (R:=R) (E b (1,0)) Hgh Nf Nghi using 1

#print axioms bargmannAngularTripleSeries_hasSum

end
end Nuttall
