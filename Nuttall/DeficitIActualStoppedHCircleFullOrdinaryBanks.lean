import Nuttall.DeficitICauchyActualStoppedHCircle
import Mathlib.Topology.Instances.Matrix

namespace Nuttall.DeficitI
open Complex Set Filter Metric LensCommonCollar LensHorizontalOverlap LensPhysicalOrientation
open LensEndpointAngles TruncatedDeformation CurvedRoot PhysicalPhaseAdapter Airy Airy.Saddle
open scoped Matrix Topology ComplexConjugate Matrix.Norms.Operator
noncomputable section

set_option maxHeartbeats 2400000 in
/-- The two actual circle-face traces are ordinary full-side limits
of the single stopped H. The three ambient continuous fields are the
same S and the actual selected P⁻¹, N⁻¹ of the checked C circle.
Unlike a radial limit this applies to each incident graph face. -/
theorem actual_stopped_H_circle_full_ordinary_bank_limits
    (E : Bool → CauchyLensEndpointAssemblyData) (Q : Scales)
    (F F₁ F₂ Z₁ : Bool → ℂ → ℂ) (n p : ℕ) (a b u h R lam d ε ρ : ℝ)
    (χ : ℝ → ℝ) (c : Fin p → ℂ) (ell : ℂ) (tip : Bool) {v : ℂ}
    (C : Chart Q (E tip).chart.tip (F tip) (F₁ tip) (F₂ tip) (E tip).chart.Z (Z₁ tip) (sideSign tip))
    (hρ₀ : 0 < ρ) (hρ : ∀ i, (E i).ρ = ρ) (hρR : ρ < Q.R)
    (hWidth : ρ < d8AxisFixedWidth Q)
    (hLower : (E false).chart.tip.im ≤ ((E false).chart.Z (-(Q.t₀:ℂ))).im)
    (hUpper : ((E true).chart.Z (-(Q.t₀:ℂ))).im ≤ (E true).chart.tip.im)
    (hOrder : d8ActualStoppedLensSeam E Q false ≤ d8ActualStoppedLensSeam E Q true)
    (hSeparate : 2*ρ < ‖(E tip).chart.tip-(E (!tip)).chart.tip‖)
    (hUC : Q.U < Q.C₁) (hCutρ : Q.C₁*ρ ≤ Q.S)
    (hv : ‖v-(E tip).chart.tip‖=ρ) :
    let φ := fun w : ℂ => LowerEndpointGraph.phaseWithRoot a u h R lam ε w (curvedRoot a b χ w)
    let PU := actualD7UpperCircleValue (n:ℝ) ρ a b d χ (deriv χ) (F true) φ
    let P := if tip then PU else OuterReflection.lowerParametrixReflection PU
    let S := fun z : ℂ => physicalMellinLensRow (endpointCircleLensRegion tip (F tip z))
      n p a b u h R lam d ε χ c ell z
    let N := physicalMellinOuterModelInv a b d χ
    let H := d8ActualStoppedH E Q F n p a b u h R lam d ε ρ χ c ell
    let In := {z : ℂ | ‖z-(E tip).chart.tip‖<ρ}
    let Out := {z : ℂ | ρ<‖z-(E tip).chart.tip‖}
    ContinuousAt S v → ContinuousAt (fun z => (P z)⁻¹) v → ContinuousAt N v →
    ∀ j : Fin 2,
      Tendsto (fun z => (H z).ofLp j) (𝓝[In] v) (𝓝 ((S v ᵥ* (P v)⁻¹) j)) ∧
      Tendsto (fun z => (H z).ofLp j) (𝓝[Out] v) (𝓝 ((S v ᵥ* N v) j)) := by
  intro φ PU P S N H In Out hS hP hN j
  have hEq := d8ActualStoppedH_eventually_eq_localCircle E Q F F₁ F₂ Z₁ n p a b u h R lam d ε ρ χ c ell
    tip C hρ₀ hρ hρR hWidth hLower hUpper hOrder hSeparate hUC hCutρ hv
  have hSc (i : Fin 2) : ContinuousAt (fun z => S z i) v :=
    (continuous_apply i).continuousAt.tendsto.comp hS.tendsto
  have hProd (M : ℂ→Matrix (Fin 2) (Fin 2) ℂ) (hC : ContinuousAt M v) :
      ContinuousAt (fun z => (S z ᵥ* M z) j) v := by
    have hMc (i : Fin 2) : ContinuousAt (fun z => M z i j) v := by
      have hEntry : Continuous (fun B : Matrix (Fin 2) (Fin 2) ℂ => B i j) :=
        continuous_apply_apply i j
      change ContinuousAt ((fun B : Matrix (Fin 2) (Fin 2) ℂ => B i j) ∘ M) v
      exact hEntry.continuousAt.comp hC
    have hExpand : (fun z : ℂ => (S z ᵥ* M z) j) =
        ((fun z : ℂ => S z 0) * (fun z : ℂ => M z 0 j)) +
        ((fun z : ℂ => S z 1) * (fun z : ℂ => M z 1 j)) := by
      funext z
      simp only [Matrix.vecMul,dotProduct,Fin.sum_univ_two,Pi.add_apply,Pi.mul_apply]
    rw [hExpand]
    exact ((hSc 0).mul (hMc 0)).add ((hSc 1).mul (hMc 1))
  have hiEq : (fun z => (S z ᵥ* (P z)⁻¹) j) =ᶠ[𝓝[In] v] (fun z => (H z).ofLp j) := by
    have hs : ∀ᶠ z : ℂ in 𝓝[In] v, z∈In := self_mem_nhdsWithin
    filter_upwards [hEq.filter_mono (nhdsWithin_le_nhds (s:=In)),hs] with z hz hzi
    have hi : ‖z-(E tip).chart.tip‖<ρ := hzi
    change H z=WithLp.toLp 2 (if ‖z-(E tip).chart.tip‖<ρ then
      S z ᵥ* (P z)⁻¹ else S z ᵥ* N z) at hz
    rw [hz,if_pos hi] <;> rfl
  have hoEq : (fun z => (S z ᵥ* N z) j) =ᶠ[𝓝[Out] v] (fun z => (H z).ofLp j) := by
    have hs : ∀ᶠ z : ℂ in 𝓝[Out] v, z∈Out := self_mem_nhdsWithin
    filter_upwards [hEq.filter_mono (nhdsWithin_le_nhds (s:=Out)),hs] with z hz hzo
    have ho : ρ<‖z-(E tip).chart.tip‖ := hzo
    change H z=WithLp.toLp 2 (if ‖z-(E tip).chart.tip‖<ρ then
      S z ᵥ* (P z)⁻¹ else S z ᵥ* N z) at hz
    rw [hz,if_neg (not_lt_of_gt ho)] <;> rfl
  exact ⟨((hProd _ hP).tendsto.mono_left nhdsWithin_le_nhds).congr' hiEq,
    ((hProd _ hN).tendsto.mono_left nhdsWithin_le_nhds).congr' hoEq⟩

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_stopped_H_circle_full_ordinary_bank_limits
