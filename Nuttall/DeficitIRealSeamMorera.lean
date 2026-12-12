import Nuttall.DeficitIVerticalSeamMorera

namespace Nuttall.DeficitI
open Complex Set
open scoped Topology

/-- Rotate the checked vertical Morera theorem, keeping both open
halves and the entire continuous real seam. -/
theorem differentiableOn_of_continuous_real_seam {U : Set ℂ} {f : ℂ→ℂ}
    (hU : IsOpen U) (hc : ContinuousOn f U)
    (hLo : DifferentiableOn ℂ f (U ∩ {z : ℂ | z.im<0}))
    (hHi : DifferentiableOn ℂ f (U ∩ {z : ℂ | 0<z.im})) :
    DifferentiableOn ℂ f U := by
  let R : ℂ→ℂ := fun z => z*I
  let Q : ℂ→ℂ := fun z => z*(-I)
  let V := R ⁻¹' U
  have hR : Differentiable ℂ R := differentiable_id.mul_const I
  have hQ : Differentiable ℂ Q := differentiable_id.mul_const (-I)
  have hV : IsOpen V := hU.preimage hR.continuous
  have hC : ContinuousOn (f ∘ R) V :=
    hc.comp hR.continuous.continuousOn (fun _ hz => hz)
  have hRI (z : ℂ) : (R z).im=z.re := by simp [R,Complex.mul_im]
  have hLeft : DifferentiableOn ℂ (f ∘ R) (V ∩ {z : ℂ | z.re<0}) := by
    apply hLo.comp hR.differentiableOn
    intro z hz
    exact ⟨hz.1,show (R z).im<0 from (hRI z).symm ▸ hz.2⟩
  have hRight : DifferentiableOn ℂ (f ∘ R) (V ∩ {z : ℂ | 0<z.re}) := by
    apply hHi.comp hR.differentiableOn
    intro z hz
    exact ⟨hz.1,show 0<(R z).im from (hRI z).symm ▸ hz.2⟩
  have hInv (z : ℂ) : R (Q z)=z := by
    change (z*(-I))*I=z
    rw [mul_assoc, neg_mul, I_mul_I, neg_neg, mul_one]
  have hg := differentiableOn_of_continuous_vertical_seam (a:=0) hV hC hLeft hRight
  have H : DifferentiableOn ℂ ((f ∘ R) ∘ Q) U :=
    hg.comp hQ.differentiableOn (fun z hz => show R (Q z)∈U from (hInv z).symm ▸ hz)
  have he : ((f ∘ R) ∘ Q) = f := funext fun z => by
    change f (R (Q z))=f z
    rw [hInv]
  rwa [he] at H

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.differentiableOn_of_continuous_real_seam
