import Nuttall.LimitTwoJacobiPhysical
import Mathlib.Analysis.Complex.RealDeriv

/-! Exact pointwise deformation of the unsigned monic Hankel symbol.
Only differentiation of its own coefficients is involved. -/
namespace Nuttall.LimitTwo

open Matrix Polynomial Filter
open scoped ContDiff Topology

private theorem jacobiMomentMonic_eq_residual (u : ℕ → ℝ) (i n : ℕ) :
    jacobiMoment u i (jacobiMomentMonic u n) =
      u (i+n) - ∑ j : Fin n, u (i+j.val)*jacobiMomentSolution u n j := by
  simp only [jacobiMomentMonic,map_sub,map_sum,jacobiMoment_X_pow,jacobiMoment_C_mul_X_pow]

private theorem jacobiMomentSolution_differentiableAt {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    {m : ℕ} {t : ℝ} (h : wronskian f m t ≠ 0) (i : Fin m) :
    DifferentiableAt ℝ (fun x => jacobiMomentSolution (fun k => iteratedDeriv k f x) m i) t := by
  let A (x : ℝ) := jacobiMomentHankel (fun k => iteratedDeriv k f x) m
  let b (x : ℝ) := jacobiMomentNext (fun k => iteratedDeriv k f x) m
  let U (x : ℝ) := (A x).updateCol i (b x)
  let U' := (jacobiMomentHankel (fun k => iteratedDeriv (k+1) f t) m).updateCol i
    (jacobiMomentNext (fun k => iteratedDeriv (k+1) f t) m)
  have hD : HasDerivAt (fun x => (A x).det) (deriv (wronskian f m) t) t :=
    ((wronskian_smooth hf m).differentiable (by simp) t).hasDerivAt
  have hU (j k : Fin m) : HasDerivAt (fun x => U x j k) (U' j k) t := by
    by_cases hk : k=i
    · subst k
      simp only [U,U',Matrix.updateCol_self,b,jacobiMomentNext]
      exact smooth_hasJetDeriv hf _ _
    · simp only [U,U',Matrix.updateCol_ne hk,A,jacobiMomentHankel]
      exact smooth_hasJetDeriv hf _ _
  have hU' := determinant_hasDerivAt_columns hU
  have hNZ : ∀ᶠ x in 𝓝 t, (A x).det ≠ 0 := hD.continuousAt.eventually_ne h
  have E : (fun x => (U x).det/(A x).det) =ᶠ[𝓝 t]
      fun x => jacobiMomentSolution (fun k => iteratedDeriv k f x) m i := by
    filter_upwards [hNZ] with x hx
    have H := congrFun (Matrix.det_smul_inv_mulVec_eq_cramer (A x) (b x)
      (isUnit_iff_ne_zero.mpr hx)) i
    rw [Matrix.cramer_apply] at H
    apply (div_eq_iff hx).mpr
    exact (by simpa only [U,Pi.smul_apply,smul_eq_mul,mul_comm,jacobiMomentSolution,A,b] using H.symm)
  exact ((hU'.div hD h).differentiableAt).congr_of_eventuallyEq E.symm

/-- Exact derivative identity of the physical critical operator symbol
on a real time line, written for smooth f and a nonzero Hankel pair. -/
theorem jacobiJetSymbol_hasDerivAt {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (n : ℕ) (t : ℝ) (h₀ : wronskian f n t ≠ 0) (h₁ : wronskian f (n+1) t ≠ 0) (z : ℂ) :
    let U (x : ℝ) (m : ℕ) := jacobiMomentSolution (fun k => iteratedDeriv k f x) m
    let p (m : ℕ) (x : ℝ) := z^m-∑ j : Fin m, (U x m j:ℂ)*z^j.val
    HasDerivAt (p (n+1))
      (((-((wronskian f (n+2) t * wronskian f n t)/(wronskian f (n+1) t)^2):ℝ):ℂ)*p n t) t := by
  intro U p
  let u := fun k => iteratedDeriv k f t
  let V := U t (n+1)
  let A := jacobiMomentHankel u (n+1)
  let V' := fun i : Fin (n+1) => deriv (fun x => U x (n+1) i) t
  let B := jacobiMoment u n (jacobiMomentMonic u n)
  let D := jacobiMoment u (n+1) (jacobiMomentMonic u (n+1))
  let E : Fin (n+1) → ℝ := Fin.lastCases 1 (fun i => -U t n i)
  have hB : B ≠ 0 := by
    unfold B
    rw [jacobiMomentMonic_boundary u n h₀]
    exact div_ne_zero h₁ h₀
  have hE (i : Fin (n+1)) : (A *ᵥ E) i=if i=Fin.last n then B else 0 := by
    have H : (A *ᵥ E) i =
        u (i.val+n)-∑ j : Fin n, u (i.val+j.val)*(U t n j) := by
      change (∑ j : Fin (n+1), u (i.val+j.val)*E j)=_
      rw [Fin.sum_univ_castSucc]
      simp only [E,Fin.lastCases_castSucc,Fin.lastCases_last,Fin.val_castSucc,Fin.val_last,mul_one,
        mul_neg,Finset.sum_neg_distrib,sub_eq_add_neg]
      ring
    rw [H,← jacobiMomentMonic_eq_residual u i.val n]
    by_cases hi : i=Fin.last n
    · subst i
      simp [B]
    · have hs : i.val < n := by
        have hh := i.isLt
        by_contra! H
        exact hi (Fin.ext (by simp; omega))
      rw [ite_eq_right hi]
      exact jacobiMomentMonic_orthogonal u n h₀ ⟨i.val,hs⟩
  have hF : ∀ᶠ x in 𝓝 t, wronskian f (n+1) x ≠ 0 :=
    (wronskian_smooth hf (n+1)).continuous.continuousAt.eventually_ne h₁
  have hV' (j : Fin (n+1)) : HasDerivAt (fun x => U x (n+1) j) (V' j) t :=
    (jacobiMomentSolution_differentiableAt hf h₁ j).hasDerivAt
  have hDiff (i : Fin (n+1)) : (A *ᵥ V') i=if i=Fin.last n then D else 0 := by
    let g (x : ℝ) := ∑ j : Fin (n+1), iteratedDeriv (i.val+j.val) f x * U x (n+1) j
    have E' : g=ᶠ[𝓝 t] iteratedDeriv (i.val+(n+1)) f := by
      filter_upwards [hF] with x hx
      have H := jacobiMomentMonic_orthogonal (fun k => iteratedDeriv k f x) (n+1) hx i
      rw [jacobiMomentMonic_eq_residual] at H
      exact (sub_eq_zero.mp H).symm
    have HG := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin (n+1))))
      (fun j _ => (smooth_hasJetDeriv hf (i.val+j.val) t).mul (hV' j))
    have HX : deriv g t = iteratedDeriv (i.val+(n+1)+1) f t := by
      rw [E'.deriv_eq,(smooth_hasJetDeriv hf _ t).deriv]
    change (∑ j : Fin (n+1), u (i.val+j.val)*V' j) = _
    have HE : (∑ j : Fin (n+1), u (i.val+j.val)*V' j) =
        u ((i.val+1)+(n+1)) - ∑ j : Fin (n+1), u ((i.val+1)+j.val)*V j := by
      have HGD := HG.deriv
      change deriv g t = ∑ j : Fin (n+1),
        (u (i.val+j.val+1)*V j+u (i.val+j.val)*V' j) at HGD
      rw [HGD] at HX
      have HX' : (∑ j : Fin (n+1), (u ((i.val+1)+j.val)*V j+u (i.val+j.val)*V' j)) =
          u ((i.val+1)+(n+1)) := by
        have HH (j : ℕ) : i.val+1+j=i.val+j+1 := by omega
        simp only [u,V,HH]
        exact HX
      rw [Finset.sum_add_distrib] at HX'
      linarith only [HX']
    rw [HE,← jacobiMomentMonic_eq_residual u (i.val+1) (n+1)]
    by_cases hi : i=Fin.last n
    · subst i
      simp [D]
    · have hsmall : i.val+1<n+1 := by
        have hh := i.isLt
        by_contra! H
        exact hi (Fin.ext (by simp; omega))
      rw [ite_eq_right hi]
      exact jacobiMomentMonic_orthogonal u (n+1) h₁ ⟨i.val+1,hsmall⟩
  have hV : V'=(D/B) • E := by
    apply (Matrix.mulVec_injective_iff_isUnit (A := A)).mpr
      ((Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr h₁))
    rw [Matrix.mulVec_smul]
    funext i
    rw [hDiff,Pi.smul_apply,smul_eq_mul,hE]
    split <;> simp [hB]
  have hCoeff : -(D/B) = -(wronskian f (n+2) t * wronskian f n t/(wronskian f (n+1) t)^2) := by
    unfold D B
    rw [jacobiMomentMonic_boundary u (n+1) h₁,jacobiMomentMonic_boundary u n h₀]
    change -(wronskian f (n+2) t/wronskian f (n+1) t/(wronskian f (n+1) t/wronskian f n t))=_
    field_simp
  have HX : (∑ i : Fin (n+1), (E i:ℂ)*z^i.val)=p n t := by
    rw [Fin.sum_univ_castSucc]
    simp only [E,Fin.lastCases_castSucc,Fin.lastCases_last,Complex.ofReal_neg,Complex.ofReal_one,
      Fin.val_castSucc,Fin.val_last,one_mul,neg_mul,Finset.sum_neg_distrib,p]
    ring
  have hP := (hasDerivAt_const t (z^(n+1))).sub
    (HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin (n+1))))
      (fun j _ => ((hV' j).ofReal_comp).mul_const (z^j.val)))
  convert hP using 1
  simp only [zero_sub,hV,Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul, mul_assoc,
    ← Finset.mul_sum,HX]
  rw [← neg_mul,← Complex.ofReal_neg,hCoeff]

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.jacobiJetSymbol_hasDerivAt
