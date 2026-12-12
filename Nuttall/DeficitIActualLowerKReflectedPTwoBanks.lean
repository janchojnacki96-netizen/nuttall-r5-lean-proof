import Nuttall.DeficitIActualKOrdinaryBankReflection
import Nuttall.DeficitIAiryActualPairedCircleTrace
import Nuttall.DeficitIOuterReflection

namespace Nuttall.DeficitI
open Complex Set Filter CurvedRoot CurvedQuarterRoot TruncatedDeformation OuterLog OuterReflection
open Airy Airy.Saddle
open scoped Topology Matrix ComplexConjugate
noncomputable section

private theorem matrix_conj_continuous : Continuous (fun M : Mat => M.map conj) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact Complex.continuous_conj.comp ((continuous_apply j).comp (continuous_apply i))

private theorem d8_neg_K_conj_weighted_core (f : ℂ) :
    (d7WeightedCore f).map conj=d7WeightedCore (conj f) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [d7WeightedCore,map_neg,Complex.conj_inv]

set_option maxHeartbeats 900000 in
/-- Reflect exactly the actual P, as the lower physical stopped
selector does. The full physical west/east filters retain their
names, and the reflected jump coefficient is the lower weight,
not an independently chosen normalization or upper raw S row. -/
theorem actual_lower_K_reflected_P_two_ordinary_banks
    {q ρ a b d y : ℝ} {χ : ℝ→ℝ} {F φ : ℂ→ℂ}
    (hd : 0<d) (hy : y∈Ioo (-b) b)
    (hEven : ∀ t∈Ioo (-b) b, χ (-t)=χ t)
    (hClear : 128≤d*χ y) :
    let k := cartPoint (χ y) y
    let km := cartPoint (χ (-y)) (-y)
    let PU := actualD7UpperCircleValue q ρ a b d χ (deriv χ) F φ
    let PL := lowerParametrixReflection PU
    (∃ Pp Pm : Mat, Tendsto PU (𝓝[betweenCuts a b χ] km) (𝓝 Pp) ∧
      Tendsto PU (𝓝[rightPatch a b χ] km) (𝓝 Pm) ∧
      Pp=Pm*d7WeightedCore (Complex.exp (weightLog d km)) ∧ Pp.det≠0 ∧ Pm.det≠0) →
    ∃ Pp Pm : Mat, Tendsto PL (𝓝[betweenCuts a b χ] k) (𝓝 Pp) ∧
      Tendsto PL (𝓝[rightPatch a b χ] k) (𝓝 Pm) ∧
      Pp=Pm*d7WeightedCore (Complex.exp (weightLog d k)) ∧ Pp.det≠0 ∧ Pm.det≠0 := by
  intro k km PU PL h
  obtain ⟨Pp,Pm,hp,hm,hJ,hDp,hDm⟩ := h
  obtain ⟨hW,hE⟩ := actual_K_conj_tendsto_same_ordinary_banks (a:=a) hy hEven
  have hK : conj k=km := by
    apply Complex.ext
    · simp only [Complex.conj_re,k,km,cartPoint_re,hEven y hy]
    · simp only [Complex.conj_im,k,km,cartPoint_im]
  have hwgt : conj (Complex.exp (weightLog d km))=Complex.exp (weightLog d k) := by
    rw [←hK,weightLog_conj_of_scaled_clearance hd (by simpa only [k,cartPoint_re] using hClear),
      Complex.exp_conj,Complex.conj_conj]
  have hDet (P : Mat) (hP : P.det≠0) : (P.map conj).det≠0 := by
    have he : (P.map conj).det=conj P.det := by
      rw [Matrix.det_fin_two,Matrix.det_fin_two]
      change conj (P 0 0)*conj (P 1 1)-conj (P 0 1)*conj (P 1 0)=_
      rw [map_sub,map_mul,map_mul]
    rw [he]
    intro hz
    exact hP (by simpa only [Complex.conj_conj,map_zero] using congrArg (conj : ℂ→ℂ) hz)
  have hCp : Tendsto (fun M : Mat => M.map conj) (𝓝 Pp) (𝓝 (Pp.map conj)) :=
    matrix_conj_continuous.continuousAt
  have hCm : Tendsto (fun M : Mat => M.map conj) (𝓝 Pm) (𝓝 (Pm.map conj)) :=
    matrix_conj_continuous.continuousAt
  refine ⟨Pp.map conj,Pm.map conj,hCp.comp (hp.comp hW),hCm.comp (hm.comp hE),?_,
    hDet Pp hDp,hDet Pm hDm⟩
  rw [hJ, Matrix.map_mul (f:=conj),d8_neg_K_conj_weighted_core,hwgt]

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_lower_K_reflected_P_two_ordinary_banks
