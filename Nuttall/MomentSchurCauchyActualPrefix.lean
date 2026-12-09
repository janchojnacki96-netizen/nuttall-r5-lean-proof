import Nuttall.MomentCauchyConjugateExhaustion
import Nuttall.MomentCauchyRectangularMajorant
import Nuttall.MomentSectorActualZeroPairs
import Nuttall.MomentXiUpperTagSummability
import Nuttall.MomentXiNormalizedSeries
import Nuttall.SectorPolynomialCoefficientLimit
import Nuttall.SectorZeroProductConvergence
import Nuttall.MomentSchurCauchyXiMoment

namespace Nuttall

open Complex Filter Set Polynomial
open scoped BigOperators ComplexConjugate Topology

noncomputable def riemannCauchyRadius [Infinite RiemannUpperZeroTag] (j : ℕ) : ℝ :=
  riemannUpperTagRadius (riemannUpperTagRadiusEnumeration j)

noncomputable def riemannCauchyVariable [Infinite RiemannUpperZeroTag] (j : ℕ) : ℂ :=
  riemannUpperTagVariable (riemannUpperTagRadiusEnumeration j)

noncomputable def riemannCauchyReflect [Infinite RiemannUpperZeroTag] (j : ℕ) : ℕ :=
  riemannUpperTagRadiusEnumeration.symm (riemannUpperTagReflect (riemannUpperTagRadiusEnumeration j))

theorem riemannCauchyReflect_involutive [Infinite RiemannUpperZeroTag] :
    Function.Involutive riemannCauchyReflect := by
  intro j
  simp only [riemannCauchyReflect, Equiv.apply_symm_apply]
  rw [riemannUpperTagReflect_involutive (riemannUpperTagRadiusEnumeration j),
    Equiv.symm_apply_apply]

theorem riemannCauchyReflect_radius [Infinite RiemannUpperZeroTag] (j : ℕ) :
    riemannCauchyRadius (riemannCauchyReflect j)=riemannCauchyRadius j := by
  simp only [riemannCauchyRadius,riemannCauchyReflect,Equiv.apply_symm_apply,
    riemannUpperTagReflect_radius]

theorem riemannCauchyReflect_variable [Infinite RiemannUpperZeroTag] (j : ℕ) :
    riemannCauchyVariable (riemannCauchyReflect j)=conj (riemannCauchyVariable j) := by
  simp only [riemannCauchyVariable,riemannCauchyReflect,Equiv.apply_symm_apply]
  let p := riemannUpperTagRadiusEnumeration j
  change sectorZeroVariable ((riemannUpperZeroReflect p.val.1).re-1/2)
      (riemannUpperZeroReflect p.val.1).im =
    conj (sectorZeroVariable (p.val.1.re-1/2) p.val.1.im)
  rw [riemannUpperZeroReflect_re,riemannUpperZeroReflect_im,
    show 1-p.val.1.re-1/2=-(p.val.1.re-1/2) by ring,sectorZeroVariable_reflect]

theorem riemannCauchyRadius_pos [Infinite RiemannUpperZeroTag] (j : ℕ) :
    0<riemannCauchyRadius j := by
  let p := riemannUpperTagRadiusEnumeration j
  exact p.property.1.2.2.1.trans_le (riemannUpperTagHeight_le_radius p)

theorem norm_riemannCauchyVariable [Infinite RiemannUpperZeroTag] (j : ℕ) :
    ‖riemannCauchyVariable j‖ = (riemannCauchyRadius j ^ 2)⁻¹ :=
  norm_riemannUpperTagVariable _

theorem summable_norm_riemannCauchyVariable [Infinite RiemannUpperZeroTag] :
    Summable (fun j => ‖riemannCauchyVariable j‖) := by
  exact riemannUpperTagRadiusEnumeration.summable_iff.mpr summable_norm_riemannUpperTagVariable

theorem monotone_riemannCauchyRadius [Infinite RiemannUpperZeroTag] :
    Monotone riemannCauchyRadius := monotone_riemannUpperTagRadiusEnumeration

/-- At each strict radius gap the prefix normalization is positive
real, even without requiring every zero in the prefix to be on the line. -/
theorem riemannCauchyPrefix_product_pos [Infinite RiemannUpperZeroTag] {i : ℕ}
    (hgap : strictRadiusGap riemannCauchyRadius i) :
    ∃ c : ℝ, 0<c ∧ (c:ℂ)=∏ j ∈ Finset.range (i+1), riemannCauchyVariable j := by
  apply cauchy_prefix_conjugate_product_pos (Finset.range (i+1)) riemannCauchyReflect
    riemannCauchyReflect_involutive id riemannCauchyVariable
  · intro j hj
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le
      (cauchy_prefix_involution_closed monotone_riemannCauchyRadius hgap riemannCauchyReflect
        riemannCauchyReflect_radius j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))))
  · intro j _ H
    exact H.symm
  · intro j _
    exact riemannCauchyReflect_variable j
  · intro j _
    apply norm_pos_iff.mp
    rw [norm_riemannCauchyVariable]
    exact inv_pos.mpr (pow_pos (riemannCauchyRadius_pos j) 2)
  · intro j _ hj
    let p := riemannUpperTagRadiusEnumeration j
    have H := congrArg riemannUpperTagRadiusEnumeration hj
    have H' : riemannUpperTagReflect p=p := by
      simpa only [riemannCauchyReflect,Equiv.apply_symm_apply,p] using H
    have hre := (riemannUpperTagReflect_eq_self_iff p).mp H'
    change 0 < (sectorZeroVariable (p.val.1.re - 1/2) p.val.1.im).re
    rw [hre, sub_self]
    exact (sectorZeroVariable_on_line p.property.1.2.2.1).2

noncomputable def riemannCauchyIndices [Infinite RiemannUpperZeroTag] (i k : ℕ) : Finset ℕ :=
  Finset.range (i+1) ∪ cauchyConjugateTail riemannCauchyReflect i k

theorem monotone_riemannCauchyIndices [Infinite RiemannUpperZeroTag] (i : ℕ) :
    Monotone (riemannCauchyIndices i) := by
  intro k l h
  exact Finset.union_subset_union (fun _ hx => hx) (monotone_cauchyConjugateTail _ _ h)

theorem riemannCauchyIndices_covers [Infinite RiemannUpperZeroTag] (i j : ℕ) :
    ∃ k, j∈riemannCauchyIndices i k := by
  by_cases hj : j ≤ i
  · exact ⟨0,Finset.mem_union_left _ (Finset.mem_range.mpr (by omega))⟩
  · obtain ⟨k,hk⟩ := cauchyConjugateTail_covers riemannCauchyReflect (not_le.mp hj)
    exact ⟨k,Finset.mem_union_right _ hk⟩

noncomputable def riemannCauchyTruncatedPolynomial [Infinite RiemannUpperZeroTag] (i k : ℕ) :
    ℂ[X] := ∏ j ∈ riemannCauchyIndices i k, (1+C (riemannCauchyVariable j)*X)

noncomputable def riemannCauchyTruncatedCoeff [Infinite RiemannUpperZeroTag] (i k : ℕ) (j : ℤ) :
    ℂ := if j<0 then 0 else (riemannCauchyTruncatedPolynomial i k).coeff j.toNat

/-- Coefficientwise convergence for the actual radius-gap exhaustion,
given the normalized product identity with multiplicity tags. -/
theorem riemannCauchyTruncatedCoeff_tendsto [Infinite RiemannUpperZeroTag]
    (hxi : ∀ z : ℂ, xiNormalizedSquare z = ∏' p, (1+riemannUpperTagVariable p*z))
    (i : ℕ) (j : ℤ) :
    Tendsto (fun k => riemannCauchyTruncatedCoeff i k j) atTop (𝓝 (cauchyXiMomentCoeff j)) := by
  by_cases hj : j<0
  · simpa only [riemannCauchyTruncatedCoeff,cauchyXiMomentCoeff,ite_eq_left hj] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℂ)) atTop (𝓝 0))
  · have H := tendstoLocallyUniformlyOn_linearFactorProduct riemannCauchyVariable
      summable_norm_riemannCauchyVariable (riemannCauchyIndices i)
      (monotone_riemannCauchyIndices i) (riemannCauchyIndices_covers i)
    have HF : (fun z : ℂ => ∏' j, (1+riemannCauchyVariable j*z))=xiNormalizedSquare := by
      funext z
      exact (riemannUpperTagRadiusEnumeration.tprod_eq
        (fun p => 1+riemannUpperTagVariable p*z)).trans (hxi z).symm
    rw [HF] at H
    have HU : TendstoLocallyUniformlyOn
        (fun k => (riemannCauchyTruncatedPolynomial i k).eval) xiNormalizedSquare atTop univ := by
      simpa only [riemannCauchyTruncatedPolynomial,Polynomial.eval_prod,
        Polynomial.eval_add,Polynomial.eval_one,Polynomial.eval_mul,Polynomial.eval_C,
        Polynomial.eval_X] using H
    simpa only [riemannCauchyTruncatedCoeff,cauchyXiMomentCoeff,ite_eq_right hj] using
      tendsto_polynomial_coeff_of_locallyUniformlyOn isOpen_univ (mem_univ 0) HU
        xiNormalizedSquare_hasFPowerSeries j.toNat

#print axioms riemannCauchyPrefix_product_pos
#print axioms riemannCauchyTruncatedCoeff_tendsto

end Nuttall
