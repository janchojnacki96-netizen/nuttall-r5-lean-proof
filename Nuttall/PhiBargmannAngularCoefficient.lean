import Nuttall.PhiBargmannAngularBessel

namespace Nuttall

open MeasureTheory
open scoped ENNReal

noncomputable section

variable {T : ℝ} [Fact (0 < T)]

/-- A product Fourier coefficient viewed as a continuous functional
of the angular integrand. This permits evaluating an absolutely
convergent Taylor series term by term. -/
def bargmannAngularCoefficient (i : ℤ × ℤ) : C(AddCircle T × AddCircle T, ℂ) →L[ℂ] ℂ :=
  (innerSL ℂ (bargmannAngularModeLp i)).comp
    (ContinuousMap.toLp 2 bargmannAngularMeasure ℂ)

theorem bargmannAngularCoefficient_mode (i j : ℤ × ℤ) :
    bargmannAngularCoefficient (T:=T) i (bargmannAngularMode j) = if i=j then 1 else 0 := by
  exact (orthonormal_iff_ite.mp (bargmannAngularMode_orthonormal (T:=T))) i j

/-- Only terms with the selected pair of frequencies survive. -/
theorem bargmannAngularCoefficient_hasSum {ι : Type*}
    (i : ℤ × ℤ) (freq : ι → ℤ × ℤ) (c : ι → ℂ)
    {f : C(AddCircle T × AddCircle T, ℂ)}
    (hf : HasSum (fun k => c k • bargmannAngularMode (freq k)) f) :
    HasSum (fun k => if i = freq k then c k else 0) (bargmannAngularCoefficient (T:=T) i f) := by
  let F := bargmannAngularCoefficient (T:=T) i
  have H := hf.map F.toLinearMap.toAddMonoidHom F.continuous
  convert H using 1
  · funext k
    change _ = F (c k • bargmannAngularMode (freq k))
    rw [map_smul]
    change _ = c k • bargmannAngularCoefficient (T:=T) i (bargmannAngularMode (freq k))
    rw [bargmannAngularCoefficient_mode]
    split_ifs <;> simp [smul_eq_mul]
  · rfl

#print axioms bargmannAngularCoefficient_hasSum

end
end Nuttall
