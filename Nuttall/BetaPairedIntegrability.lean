import Nuttall.BetaTriangleIntegrability
import Mathlib.MeasureTheory.Group.Prod

namespace Nuttall

open MeasureTheory Set

/-- After the measure-preserving shear (x,y)↦(x,x+y), a finite scalar
moment controls each product term needed by double Andréief. -/
theorem integrable_betaPairedProduct (a b : ℕ) {f : ℝ → ℝ} (hf : Measurable f)
    (hi : IntegrableOn (fun s => s^(a+b+1)*f s) (Ici (0:ℝ)) volume) :
    Integrable (fun z : ℝ × ℝ => z.1^a*z.2^b*f (z.1+z.2))
      ((volume.restrict (Ici (0:ℝ))).prod (volume.restrict (Ici (0:ℝ)))) := by
  let μ : Measure ℝ := volume.restrict (Ici (0:ℝ))
  let V : Measure (ℝ × ℝ) := volume.prod volume
  let T : Set (ℝ × ℝ) := {z | 0 ≤ z.1 ∧ z.1 ≤ z.2}
  let Q : Set (ℝ × ℝ) := Ici (0:ℝ) ×ˢ Ici (0:ℝ)
  let e (z : ℝ × ℝ) : ℝ × ℝ := (z.1,z.1+z.2)
  have hT : MeasurableSet T :=
    (measurableSet_le measurable_const measurable_fst).inter
      (measurableSet_le measurable_fst measurable_snd)
  have hsub : T ⊆ Q := fun _ h => ⟨h.1,h.1.trans h.2⟩
  have he : e ⁻¹' T = Q := by
    ext z
    change (0≤z.1 ∧ z.1≤z.1+z.2) ↔ (0≤z.1 ∧ 0≤z.2)
    constructor <;> rintro ⟨h₁,h₂⟩ <;> exact ⟨h₁,by linarith⟩
  have hQ : μ.prod μ = V.restrict Q := by
    exact Measure.prod_restrict _ _
  have hp : MeasurePreserving e V V :=
    measurePreserving_prod_add (volume:Measure ℝ) (volume:Measure ℝ)
  have hpe : MeasurePreserving e (μ.prod μ) (V.restrict T) := by
    rw [hQ,← he]
    exact hp.restrict_preimage (s:=T) hT
  have H := integrable_betaTriangleProduct a b hf hi
  have hm : V.restrict T ≤ μ.prod μ := by
    rw [hQ]
    exact Measure.restrict_mono hsub le_rfl
  have H' : Integrable (betaTriangleProduct a b f) (V.restrict T) :=
    H.mono_measure hm
  refine (hpe.integrable_comp_of_integrable H').congr ?_
  rw [hQ]
  filter_upwards [ae_restrict_mem (measurableSet_Ici.prod measurableSet_Ici)] with z hz
  change betaTriangleProduct a b f (e z) = _
  have hæ : z.1≤z.1+z.2 := by
    have H₀ : 0≤z.2 := hz.2
    linarith
  simp only [e,betaTriangleProduct,indicator_of_mem (show z.1+z.2∈Ici z.1 from hæ),
    show z.1+z.2-z.1=z.2 by ring]

#print axioms integrable_betaPairedProduct

end Nuttall
