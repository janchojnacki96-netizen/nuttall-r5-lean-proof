import Nuttall.DeficitICauchyActualStoppedBankRow
import Nuttall.DeficitICauchyActualStoppedHCircleBankLp

/-! One physical finite-circle input of the literal stopped-bank dispatcher.
The true common exterior sequence is reused, and the angular L² theorem
is transferred on the same native arclength rather than another frame. -/

noncomputable section

namespace Nuttall.DeficitI

open Complex Set Filter MeasureTheory
open LensCommonCollar LensHorizontalOverlap LensPhysicalOrientation LensEndpointAngles
open CurvedRoot LowerEndpointGraph OuterReflection Airy Airy.Saddle
open scoped Topology Matrix Matrix.Norms.Operator

set_option autoImplicit false

set_option maxHeartbeats 2000000 in
theorem d8ActualStoppedH_circle_input_of_ordinary
    (E : Bool → CauchyLensEndpointAssemblyData) (Q : Scales)
    (F F₁ F₂ Z₁ : Bool → ℂ → ℂ) (n p : ℕ)
    (a b u h R lam d ε ρ : ℝ) (χ : ℝ → ℝ) (c : Fin p → ℂ) (ell : ℂ)
    (tip : Bool) (circle : Bool → ℝ)
    (C : Chart Q (E tip).chart.tip (F tip) (F₁ tip) (F₂ tip) (E tip).chart.Z
      (Z₁ tip) (sideSign tip))
    (hTip : (E tip).chart.tip=d8CircleCenter a b tip) (hRad : (E tip).o=d8CircleRadial tip)
    (hρ₀ : 0 < ρ) (hρ : ∀ i, (E i).ρ=ρ) (hρR : ρ < Q.R)
    (hWidth : ρ < d8AxisFixedWidth Q)
    (hLower : (E false).chart.tip.im ≤ ((E false).chart.Z (-(Q.t₀:ℂ))).im)
    (hUpper : ((E true).chart.Z (-(Q.t₀:ℂ))).im ≤ (E true).chart.tip.im)
    (hOrder : d8ActualStoppedLensSeam E Q false ≤ d8ActualStoppedLensSeam E Q true)
    (hSeparate : 2*ρ < ‖(E tip).chart.tip-(E (!tip)).chart.tip‖)
    (hUC : Q.U < Q.C₁) (hCutρ : Q.C₁*ρ ≤ Q.S)
    (κ : ℕ → ℝ) (hκ : Tendsto κ atTop (𝓝[>] (0:ℝ))) :
    let γ := if tip then cauchyD8UpperCircle a b ρ else cauchyD8LowerCircle a b ρ
    let φ := fun w : ℂ => phaseWithRoot a u h R lam ε w (curvedRoot a b χ w)
    let PU := actualD7UpperCircleValue (n:ℝ) ρ a b d χ (deriv χ) (F true) φ
    let P := if tip then PU else lowerParametrixReflection PU
    let S := fun z : ℂ => physicalMellinLensRow (endpointCircleLensRegion tip (F tip z))
      n p a b u h R lam d ε χ c ell z
    let N := fun z : ℂ => (actualD7OuterUnit a b d χ (deriv χ) z : Mat)
    let Hloc := fun z : ℂ => if ‖z-(E tip).chart.tip‖<ρ then S z ᵥ* (P z)⁻¹ else S z ᵥ* (N z)⁻¹
    let bank (τ : ℝ) (z : ℂ) := if circle tip*τ=1 then S z ᵥ* (P z)⁻¹ else S z ᵥ* (N z)⁻¹
    let Δ := actualD7CircleDelta (n:ℝ) ρ a b d χ (F true) φ (!tip) (decide (circle tip=1))
    let Hstop := d8ActualStoppedH E Q F n p a b u h R lam d ε ρ χ c ell
    let μ : Measure ℝ := ENNReal.ofReal ρ • volume.restrict (Ico (0:ℝ) (2*Real.pi))
    (∀ i : Fin 24, ∀ᵐ s ∂volume.restrict ((E tip).support (.inl i)),
      (∀ τ : ℝ, τ=1 ∨ τ= -1 →
        Tendsto (fun r : ℝ => Hloc ((E tip).point (.inl i) s+
          ((((circle tip*τ)*r:ℝ):ℂ)*Complex.I)*(E tip).velocity (.inl i) s))
          (𝓝[>] (0:ℝ)) (𝓝 (bank τ ((E tip).point (.inl i) s)))) ∧
      bank 1 ((E tip).point (.inl i) s)=bank (-1) ((E tip).point (.inl i) s) ᵥ*
        (Δ ((E tip).point (.inl i) s)+1)) →
    MemLp (fun θ : ℝ => S (γ θ) ᵥ* (P (γ θ))⁻¹) 2 μ →
    MemLp (fun θ : ℝ => S (γ θ) ᵥ* physicalMellinOuterModelInv a b d χ (γ θ)) 2 μ →
    ∀ i : Fin 24,
      let A := (E tip).analyticSource (.inl i)
      let v (j : Bool) (s : ℝ) :=
        d8ActualStoppedCircleBankRow F circle n p a b u h R lam d ε ρ χ c ell tip j (A.point s)
      (∀ j : Bool, ∀ k : Fin 2, ∀ᵐ s ∂volume.restrict A.support,
        Tendsto (fun m => (Hstop (A.point s+
          ((((circle tip*physicalMellinBankSign j)*κ m:ℝ):ℂ)*Complex.I)*A.tangent s)).ofLp k)
          atTop (𝓝 ((v j s).ofLp k))) ∧
      MemLp (v false) 2 (volume.restrict A.support) ∧
      (∀ᵐ s ∂volume.restrict A.support, v true s=d8RowMul (v false s) (1+Δ (A.point s))) := by
  intro γ φ PU P S N Hloc bank Δ Hstop μ hLocal hIn hOut i A v
  have hf := d8ActualStoppedH_circle_sameSequence_of_local_normal E Q F F₁ F₂ Z₁
    n p a b u h R lam d ε ρ χ c ell tip circle C hρ₀ hρ hρR hWidth hLower hUpper
    hOrder hSeparate hUC hCutρ κ hκ hLocal i
  have hm := d8ActualStoppedH_circle_negativeBank_memLp (E tip) tip F n p a b u h R lam d ε ρ
    χ c ell (circle tip) hTip hRad (hρ tip) hIn hOut i
  refine ⟨?_,hm,hf.2⟩
  intro j k
  cases j
  · exact hf.1 (-1) (Or.inr rfl) k
  · exact hf.1 1 (Or.inl rfl) k

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.d8ActualStoppedH_circle_input_of_ordinary
