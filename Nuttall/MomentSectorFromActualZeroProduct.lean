import Nuttall.MomentSectorActualZeroPairs
import Nuttall.MomentSectorXiUniform
import Nuttall.MomentSectorZeroFactorCutoff
import Nuttall.MomentXiNormalizedSeries
import Nuttall.SectorOrbitExhaustion
import Nuttall.SectorZeroProductConvergence
import Mathlib.Basic.Denumerable

namespace Nuttall

open Complex Filter Set
open scoped BigOperators ComplexConjugate Topology

private noncomputable def riemannUpperTagSectorFactor (p : RiemannUpperZeroTag) : SectorFactor :=
  if riemannUpperTagReflect p = p then sectorZeroLineFactor p.val.1.im
  else sectorZeroPairFactor (p.val.1.re-1/2) p.val.1.im

private theorem riemannUpperTagSectorFactor_eval (p : RiemannUpperZeroTag) (z : ℂ) :
    (riemannUpperTagSectorFactor p).complexPolynomial.eval z =
      if riemannUpperTagReflect p=p then riemannUpperTagLinearEval z p
      else riemannUpperTagLinearEval z p*riemannUpperTagLinearEval z (riemannUpperTagReflect p) := by
  by_cases h : riemannUpperTagReflect p=p
  · have hre := (riemannUpperTagReflect_eq_self_iff p).mp h
    rw [riemannUpperTagSectorFactor,ite_eq_left h,ite_eq_left h,riemannUpperTagLinearEval,riemannUpperTagVariable,
      hre,sub_self,sectorZeroLineFactor_eval p.property.1.2.2.1]
  · rw [riemannUpperTagSectorFactor,ite_eq_right h,ite_eq_right h,sectorZeroPairFactor_eval p.property.1.2.2.1]
    unfold riemannUpperTagLinearEval riemannUpperTagVariable
    change _ = _*(1+sectorZeroVariable ((riemannUpperZeroReflect p.val.1).re-1/2)
      (riemannUpperZeroReflect p.val.1).im*z)
    rw [riemannUpperZeroReflect_re,riemannUpperZeroReflect_im,
      show 1-p.val.1.re-1/2 = -(p.val.1.re-1/2) by ring,sectorZeroVariable_reflect]
    rfl

private theorem riemannUpperTagSectorFactor_admissible {r : ℕ} (hr : r≤9561277002984)
    (hver : ∀ p : RiemannUpperZeroTag, p.val.1.im<3000175332800 → p.val.1.re=1/2)
    (hfree : ∀ p : RiemannUpperZeroTag, 3000175332800≤p.val.1.im →
      1/(((612:ℝ)/125)*Real.log p.val.1.im) ≤ p.val.1.re ∧
      p.val.1.re ≤ 1-1/(((612:ℝ)/125)*Real.log p.val.1.im))
    (p : RiemannUpperZeroTag) : (riemannUpperTagSectorFactor p).admissible r := by
  unfold riemannUpperTagSectorFactor
  split_ifs with h
  · exact sectorZeroLineFactor_admissible r p.property.1.2.2.1
  · have hγ : 3000175332800≤p.val.1.im := by
      by_contra! hγ
      exact h ((riemannUpperTagReflect_eq_self_iff p).mpr (hver p hγ))
    exact sectorZeroPairFactor_admissible_of_zero_free hr hγ (hfree p hγ).1 (hfree p hγ).2

/-- All analytic and literature inputs about the actual upper zeros
are visible here: absolute convergence, the normalized product
identity, the verified height cutoff and the zero-free bound.
An injective enumeration of the selected representatives is also
explicit. Under these premises no additional determinant input is needed. -/
theorem thetaMomentDeterminant_pos_of_actualUpperZeroProduct {n r : ℕ}
    (hr : 1≤r) (hr' : r≤9561277002984)
    (e : ℕ → RiemannUpperZeroTag) (he : Function.Injective e)
    (hkey : ∀ j, (e j).val.1.re ≤ (riemannUpperTagReflect (e j)).val.1.re)
    (hcover : ∀ p : RiemannUpperZeroTag, p.val.1.re ≤ (riemannUpperTagReflect p).val.1.re →
      ∃ j, e j=p)
    (hs : Summable (fun p : RiemannUpperZeroTag => ‖riemannUpperTagVariable p‖))
    (hxi : ∀ z : ℂ, xiNormalizedSquare z = ∏' p, (1+riemannUpperTagVariable p*z))
    (hver : ∀ p : RiemannUpperZeroTag, p.val.1.im<3000175332800 → p.val.1.re=1/2)
    (hfree : ∀ p : RiemannUpperZeroTag, 3000175332800≤p.val.1.im →
      1/(((612:ℝ)/125)*Real.log p.val.1.im) ≤ p.val.1.re ∧
      p.val.1.re ≤ 1-1/(((612:ℝ)/125)*Real.log p.val.1.im)) :
    0 < thetaMomentDeterminant n r := by
  classical
  let F : ℕ → SectorFactor := fun j => riemannUpperTagSectorFactor (e j)
  let S := sectorOrbitPrefix riemannUpperTagReflect e
  have heq : ∀ p : RiemannUpperZeroTag,
      p.val.1.re = (riemannUpperTagReflect p).val.1.re → riemannUpperTagReflect p=p := by
    intro p hp
    apply (riemannUpperTagReflect_eq_self_iff p).mpr
    change p.val.1.re=(riemannUpperZeroReflect p.val.1).re at hp
    rw [riemannUpperZeroReflect_re] at hp
    linarith
  have HC := tendstoLocallyUniformlyOn_linearFactorProduct riemannUpperTagVariable hs S
    (sectorOrbitPrefix_monotone _ _) (sectorOrbitPrefix_covers _ riemannUpperTagReflect_involutive
      (fun p : RiemannUpperZeroTag => p.val.1.re) e hcover)
  have HI : ∀ k (z : ℂ), (∏ j ∈ Finset.range k,(F j).complexPolynomial).eval z =
      ∏ p ∈ S k,(1+riemannUpperTagVariable p*z) := by
    intro k z
    rw [prod_sectorOrbitPrefix _ riemannUpperTagReflect_involutive
      (fun p : RiemannUpperZeroTag => p.val.1.re) heq e he hkey _ k]
    simp only [Polynomial.eval_prod,F,riemannUpperTagSectorFactor_eval,
      riemannUpperTagLinearEval,riemannUpperTagVariable]
  apply thetaMomentDeterminant_pos_of_xi_product_locallyUniformlyOn hr F
    (fun j => riemannUpperTagSectorFactor_admissible hr' hver hfree (e j)) isOpen_univ
    (mem_univ 0) ?_ xiNormalizedSquare_hasFPowerSeries
  have hf : (fun k (z : ℂ) => (∏ j ∈ Finset.range k,(F j).complexPolynomial).eval z) =
      fun k z => ∏ p ∈ S k,(1+riemannUpperTagVariable p*z) := funext (fun k => funext (HI k))
  rw [hf,show xiNormalizedSquare = fun z => ∏' p,(1+riemannUpperTagVariable p*z) from funext hxi]
  exact HC

abbrev RiemannUpperSectorRepresentative :=
  {p : RiemannUpperZeroTag //
    p.val.1.re ≤ (riemannUpperTagReflect p).val.1.re}

private noncomputable def riemannUpperRepresentative (p : RiemannUpperZeroTag) :
    RiemannUpperSectorRepresentative := by
  by_cases h : p.val.1.re ≤ (riemannUpperTagReflect p).val.1.re
  · exact ⟨p,h⟩
  · refine ⟨riemannUpperTagReflect p,?_⟩
    rw [riemannUpperTagReflect_involutive p]
    exact (lt_of_not_ge h).le

private noncomputable def riemannUpperRepresentativeCode (p : RiemannUpperZeroTag) :
    RiemannUpperSectorRepresentative × Bool :=
  (riemannUpperRepresentative p,decide (p.val.1.re ≤ (riemannUpperTagReflect p).val.1.re))

private theorem riemannUpperRepresentativeCode_injective :
    Function.Injective riemannUpperRepresentativeCode := by
  let decode : RiemannUpperSectorRepresentative × Bool → RiemannUpperZeroTag :=
    fun x => if x.2 then x.1.val else riemannUpperTagReflect x.1.val
  have H : Function.LeftInverse decode riemannUpperRepresentativeCode := by
    intro p
    by_cases h : p.val.1.re ≤ (riemannUpperTagReflect p).val.1.re
    · simp [decode,riemannUpperRepresentativeCode,riemannUpperRepresentative,h]
    · simp [decode,riemannUpperRepresentativeCode,riemannUpperRepresentative,h,
        riemannUpperTagReflect_involutive p]
  exact H.injective

/-- Only infinitude of the full actual zero set is needed to choose the
representatives. The orbit product is insensitive to the ordering. -/
noncomputable def riemannUpperSectorRepEnumeration [Infinite RiemannUpperZeroTag] :
    ℕ ≃ RiemannUpperSectorRepresentative := by
  letI : Infinite (RiemannUpperSectorRepresentative × Bool) :=
    Infinite.of_injective _ riemannUpperRepresentativeCode_injective
  letI : Infinite RiemannUpperSectorRepresentative :=
    not_finite_iff_infinite.mp (fun h => by
      letI : Finite RiemannUpperSectorRepresentative := h
      exact not_finite (RiemannUpperSectorRepresentative × Bool))
  have hi : Function.Injective
      (fun p : RiemannUpperSectorRepresentative =>
        riemannUpperTagRadiusEnumeration.symm p.val) :=
    riemannUpperTagRadiusEnumeration.symm.injective.comp Subtype.val_injective
  letI : Countable RiemannUpperSectorRepresentative := hi.countable
  exact Classical.choice inferInstance

#print axioms thetaMomentDeterminant_pos_of_actualUpperZeroProduct
#print axioms riemannUpperSectorRepEnumeration

end Nuttall
