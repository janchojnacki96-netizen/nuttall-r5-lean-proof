import Nuttall.MomentXiUpperTagVariable
import Nuttall.MomentXiUpperZeroSymmetry
import Nuttall.MomentXiZetaMultiplicity
import Nuttall.MomentSectorFactorPolynomial
import Nuttall.SectorFiniteInvolutionProduct

namespace Nuttall

open Complex
open scoped BigOperators ComplexConjugate

/-- Reflect the zero and retain its multiplicity index. -/
noncomputable def riemannUpperTagReflect (p : RiemannUpperZeroTag) :
    RiemannUpperZeroTag := by
  refine ⟨(riemannUpperZeroReflect p.val.1,p.val.2),
    riemannUpperZeroReflect_mem p.property.1,?_⟩
  have H := analyticOrderAt_riemannZeta_reflect p.property.1.1 p.property.1.2.1
  simpa only [analyticOrderNatAt,riemannUpperZeroReflect, H] using p.property.2

theorem riemannUpperTagReflect_involutive : Function.Involutive riemannUpperTagReflect := by
  intro p
  apply Subtype.ext
  exact Prod.ext (riemannUpperZeroReflect_involutive p.val.1) rfl

theorem riemannUpperTagReflect_radius (p : RiemannUpperZeroTag) :
    riemannUpperTagRadius (riemannUpperTagReflect p) = riemannUpperTagRadius p := by
  unfold riemannUpperTagRadius
  change Real.sqrt (((riemannUpperZeroReflect p.val.1).re-1/2)^2 +
    (riemannUpperZeroReflect p.val.1).im^2) = _
  rw [riemannUpperZeroReflect_re,riemannUpperZeroReflect_im]
  congr 1
  ring

theorem riemannUpperTagReflect_eq_self_iff (p : RiemannUpperZeroTag) :
    riemannUpperTagReflect p=p ↔ p.val.1.re=1/2 := by
  constructor
  · intro h
    have H := congrArg (fun q : RiemannUpperZeroTag => q.val.1.re) h
    change (riemannUpperZeroReflect p.val.1).re=p.val.1.re at H
    rw [riemannUpperZeroReflect_re] at H
    linarith
  · intro h
    apply Subtype.ext
    refine Prod.ext (Complex.ext ?_ (riemannUpperZeroReflect_im p.val.1)) rfl
    change (riemannUpperZeroReflect p.val.1).re=p.val.1.re
    rw [riemannUpperZeroReflect_re,h]
    norm_num

noncomputable def riemannUpperTagLinearEval (z : ℂ) (p : RiemannUpperZeroTag) : ℂ :=
  1+riemannUpperTagVariable p*z

/-- Each symmetric finite set of actual upper zeros, with analytic
multiplicities, has exactly the product of the linear and quadratic
factors used in the sector proof. -/
theorem riemannUpperTagProduct_grouped (S : Finset RiemannUpperZeroTag)
    (hS : ∀ p∈S, riemannUpperTagReflect p∈S) (z : ℂ) :
    (∏ p ∈ S,riemannUpperTagLinearEval z p) =
      (∏ p ∈ S.filter (fun p => p.val.1.re=1/2),
        (sectorZeroLineFactor p.val.1.im).complexPolynomial.eval z) *
      (∏ p ∈ S.filter (fun p => p.val.1.re<1/2),
        (sectorZeroPairFactor (p.val.1.re-1/2) p.val.1.im).complexPolynomial.eval z) := by
  classical
  have HK (p : RiemannUpperZeroTag) :
      p.val.1.re < (riemannUpperTagReflect p).val.1.re ↔ p.val.1.re < 1/2 := by
    change p.val.1.re < (riemannUpperZeroReflect p.val.1).re ↔ _
    rw [riemannUpperZeroReflect_re]
    constructor <;> intro H <;> linarith
  rw [prod_finset_eq_fixed_mul_paired S riemannUpperTagReflect
    riemannUpperTagReflect_involutive (fun p => p.val.1.re)
      (riemannUpperTagLinearEval z) hS]
  · simp_rw [riemannUpperTagReflect_eq_self_iff,HK]
    congr 1
    · refine Finset.prod_congr rfl ?_
      intro p hp
      have hp₀ := (Finset.mem_filter.mp hp).2
      rw [riemannUpperTagLinearEval,riemannUpperTagVariable,hp₀,sub_self,sectorZeroLineFactor_eval p.property.1.2.2.1]
    · refine Finset.prod_congr rfl ?_
      intro p hp
      rw [sectorZeroPairFactor_eval p.property.1.2.2.1]
      unfold riemannUpperTagLinearEval riemannUpperTagVariable
      change _*(1+sectorZeroVariable ((riemannUpperZeroReflect p.val.1).re-1/2)
        (riemannUpperZeroReflect p.val.1).im*z)=_
      rw [riemannUpperZeroReflect_re,riemannUpperZeroReflect_im,
        show 1-p.val.1.re-1/2 = -(p.val.1.re-1/2) by ring,sectorZeroVariable_reflect]
      rfl
  · intro p _ hp
    apply (riemannUpperTagReflect_eq_self_iff p).mpr
    change p.val.1.re=(riemannUpperZeroReflect p.val.1).re at hp
    rw [riemannUpperZeroReflect_re] at hp
    linarith

/-- The sublevel set includes every multiplicity tag at its boundary,
so a reflected pair is never cut in half. -/
noncomputable def riemannUpperTagRadiusCut (n : ℕ) : Finset RiemannUpperZeroTag := by
  classical
  have H := finite_riemannUpperStripZeroTags_below (n:ℝ)
  let Z : Set RiemannUpperZeroTag := {p | riemannUpperTagRadius p ≤ n}
  have HF : Z.Finite := by
    refine Set.Finite.of_finite_image (f:=Subtype.val) (H.subset ?_) Subtype.val_injective.injOn
    rintro _ ⟨p,hp,rfl⟩
    exact ⟨p.property,(riemannUpperTagHeight_le_radius p).trans hp⟩
  exact HF.toFinset

theorem mem_riemannUpperTagRadiusCut (p : RiemannUpperZeroTag) (n : ℕ) :
    p∈riemannUpperTagRadiusCut n ↔ riemannUpperTagRadius p≤n := by
  classical
  simp only [riemannUpperTagRadiusCut,Set.Finite.mem_toFinset,Set.mem_setOf_eq]

theorem riemannUpperTagRadiusCut_monotone : Monotone riemannUpperTagRadiusCut := by
  intro m n h p hp
  exact (mem_riemannUpperTagRadiusCut p n).mpr
    ((mem_riemannUpperTagRadiusCut p m).mp hp |>.trans (by exact_mod_cast h))

theorem riemannUpperTagRadiusCut_covers (p : RiemannUpperZeroTag) :
    ∃ n, p∈riemannUpperTagRadiusCut n := by
  obtain ⟨n,hn⟩ := exists_nat_ge (riemannUpperTagRadius p)
  exact ⟨n,(mem_riemannUpperTagRadiusCut p n).mpr hn⟩

theorem riemannUpperTagRadiusCut_reflect (n : ℕ) (p : RiemannUpperZeroTag)
    (hp : p∈riemannUpperTagRadiusCut n) : riemannUpperTagReflect p∈riemannUpperTagRadiusCut n := by
  rw [mem_riemannUpperTagRadiusCut,riemannUpperTagReflect_radius]
  exact (mem_riemannUpperTagRadiusCut p n).mp hp

#print axioms riemannUpperTagProduct_grouped
#print axioms riemannUpperTagRadiusCut_covers

end Nuttall
