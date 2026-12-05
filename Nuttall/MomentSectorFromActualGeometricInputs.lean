import Nuttall.MomentXiActualCanonicalProduct
import Nuttall.MomentSectorFromActualZeroProduct

namespace Nuttall

open Complex

/-- After identifying the canonical product, the sector positivity
row depends only on the two stated inputs about the location of
actual nontrivial zeta zeros. The product identity and infinitude
are not premises of this wrapper. -/
theorem thetaMomentDeterminant_pos_of_sector_geometric_inputs {n r : ℕ}
    (hr : 1≤r) (hr' : r≤9561277002984)
    (hver : ∀ p : RiemannUpperZeroTag, p.val.1.im<3000175332800 → p.val.1.re=1/2)
    (hfree : ∀ p : RiemannUpperZeroTag, 3000175332800≤p.val.1.im →
      1/(((612:ℝ)/125)*Real.log p.val.1.im) ≤ p.val.1.re ∧
      p.val.1.re ≤ 1-1/(((612:ℝ)/125)*Real.log p.val.1.im)) :
    0 < thetaMomentDeterminant n r := by
  letI : Infinite RiemannUpperZeroTag := infinite_riemannUpperZeroTag
  let e := riemannUpperSectorRepEnumeration
  let g (j : ℕ) : RiemannUpperZeroTag := (e j).val
  have hg : Function.Injective g := Subtype.val_injective.comp e.injective
  have hkey (j : ℕ) : (g j).val.1.re ≤ (riemannUpperTagReflect (g j)).val.1.re :=
    (e j).property
  have hcover (p : RiemannUpperZeroTag)
      (hp : p.val.1.re ≤ (riemannUpperTagReflect p).val.1.re) : ∃ j,g j=p := by
    obtain ⟨j,hj⟩ := e.surjective (⟨p,hp⟩ : RiemannUpperSectorRepresentative)
    exact ⟨j,congrArg (fun x : RiemannUpperSectorRepresentative => x.val) hj⟩
  exact thetaMomentDeterminant_pos_of_actualUpperZeroProduct hr hr' g hg
    hkey hcover summable_norm_riemannUpperTagVariable
    (congrFun xiNormalizedSquare_eq_actual_tag_tprod) hver hfree

#print axioms thetaMomentDeterminant_pos_of_sector_geometric_inputs

end Nuttall
