import Nuttall.DeficitICauchyActualStoppedDeltaBoundary

/-! Use one fixed lens rate and one prefactor for the endpoint and
middle cells of the same stopped refinement. The circle cap is used
in both circle slots. The ray rate is the physical coefficient
multiplied by the actual `ε`; it is not weakened to a lip rate. -/

noncomputable section

namespace Nuttall.DeficitI

open Complex Set MeasureTheory CurvedRoot LowerEndpointGraph
open OuterLog PhysicalCutClearance PhysicalVerticalOuterBound PhysicalVerticalJumpBound
open SzegoLocalTubeBound SzegoPhysicalTube
open scoped Matrix Matrix.Norms.Operator

set_option autoImplicit false

private theorem d8JumpExponential_mono
    {q ρ a a' B B' : ℝ}
    (hq : 0 ≤ q) (hρ : 0 ≤ ρ) (ha : a' ≤ a) (hB : B ≤ B') (hB' : 0 ≤ B') :
    (B/Real.sqrt ρ)*Real.exp (-(q*a*ρ^(3/2:ℝ))) ≤
      (B'/Real.sqrt ρ)*Real.exp (-(q*a'*ρ^(3/2:ℝ))) := by
  have hpow : 0 ≤ ρ^(3/2:ℝ) := Real.rpow_nonneg hρ _
  have hExp : Real.exp (-(q*a*ρ^(3/2:ℝ))) ≤ Real.exp (-(q*a'*ρ^(3/2:ℝ))) :=
    Real.exp_le_exp.mpr (neg_le_neg
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha hq) hpow))
  exact (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hB (Real.sqrt_nonneg ρ)) (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_left hExp (div_nonneg hB' (Real.sqrt_nonneg ρ)))

set_option maxHeartbeats 2200000 in
/-- Tags are not relabelled: collars and radial continuations use
the endpoint receipt; the three middle labels use the middle receipt.
Both conclusions concern the literal jump on the original support. -/
theorem d8ActualStoppedDelta_boundary_of_endpoint_middle_and_ray_fields
    (E : Bool → CauchyLensEndpointAssemblyData)
    (N : Bool → D8StoppedLipParent → CauchyAnalyticSource)
    (R : D8StoppedArcRefinement N)
    (circle : Bool → ℝ) (chartUpper : ℂ → ℂ)
    (q : ℕ) (a b u h r lam d ε ρ : ℝ) (χ : ℝ → ℝ)
    (cE cM cV Ac BE BM BV M : ℝ)
    {Xr L η B G : ℝ} {U V W : Set ℂ}
    (HS : SzegoLocalTubeData a b Xr L η B G χ (deriv χ) (weightLog d) U V W)
    (hu : 0 < u) (hρ : 0 < ρ) (hd : 0 < d) (hda : 128 ≤ d*a)
    (hcE : 0 < cE) (hcM : 0 < cM) (hBE : 0 ≤ BE) :
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E N R)
    let φ := fun z : ℂ => phaseWithRoot a u h r lam ε z (curvedRoot a b χ z)
    let Δ := d8ActualStoppedDelta E N R circle chartUpper q a b u h r lam d ε ρ χ
    let dom := physicalCutTube (curvedCut b χ) (M*ρ) \\ curvedCut b χ
    let cell (c₀ B₀ : ℝ) (S : CauchyAnalyticSource) : Prop :=
      AEStronglyMeasurable (fun s => d8ActualMellinLipDelta q a b u h r lam d ε χ (S.point s))
        (volume.restrict S.support) ∧
      (∀ᵐ s ∂volume.restrict S.support, S.point s ∈ dom ∧
        ‖d8ActualMellinLipDelta q a b u h r lam d ε χ (S.point s)‖ ≤
          (B₀/Real.sqrt ρ)*Real.exp (-((q:ℝ)*c₀*ρ^(3/2:ℝ))))
    let aL := min cE cM
    let BL := max BE BM
    let aV := cV*ε
    (∀ (tip : Bool) (j : Fin 24),
      AEStronglyMeasurable (fun s : ℝ =>
        actualD7CircleDelta (q:ℝ) ρ a b d χ chartUpper φ (!tip) (decide (circle tip=1))
          (((E tip).analyticSource (.inl j)).point s))
        (volume.restrict ((E tip).analyticSource (.inl j)).support)) →
    (∀ tip : Bool, ∀ j : Fin 24, ∀ᵐ s ∂volume.restrict ((E tip).support (.inl j)),
      ‖actualD7CircleDelta (q:ℝ) ρ a b d χ chartUpper φ (!tip) (decide (circle tip=1))
        ((E tip).point (.inl j) s)‖ ≤ Ac/((q:ℝ)*ρ^2)) →
    (∀ tip : Bool, ∀ t ∈ Ioi ρ,
      let σ := physicalMellinBankSign tip
      ‖physicalVerticalDelta (verticalOuterModel a b σ χ (deriv χ) (weightLog d))
        (verticalOuterModelInv a b σ χ (deriv χ) (weightLog d))
          a b u h r lam ε σ d (q:ℝ) t‖ ≤
        (BV/Real.sqrt ρ)*Real.exp (-((q:ℝ)*aV*ρ^(3/2:ℝ)))) →
    (∀ tip j : Bool, cell cE BE ((E tip).analyticSource (.inr (some j)))) →
    (∀ (bank tip par : Bool)
        (k : Fin (d8StoppedArcParents E N R (.inr (bank,.inl (tip,par)))).count),
      cell cE BE (A ⟨.inr (bank,.inl (tip,par)),k⟩)) →
    (∀ (bank : Bool) (j : Option Bool)
        (k : Fin (d8StoppedArcParents E N R (.inr (bank,.inr j))).count),
      cell cM BM (A ⟨.inr (bank,.inr j),k⟩)) →
    0 < aL ∧ 0 ≤ BL ∧
    (∀ i : D8StoppedArcIndex E N R, ∀ᵐ s ∂volume.restrict (A i).support,
      d9FourJumpBounds (q:ℝ) ρ aL aV Ac Ac BL BV ‖Δ i s‖) ∧
    (∀ i : D8StoppedArcIndex E N R,
      AEStronglyMeasurable (Δ i) (volume.restrict (A i).support)) := by
  intro A φ Δ dom cell aL BL aV hCircleM hCircle hRay hColl hRad hMid
  have hBL : 0 ≤ BL := hBE.trans (le_max_left BE BM)
  have hq : 0 ≤ (q:ℝ) := by positivity
  have monoE := d8JumpExponential_mono hq hρ.le
    (min_le_left cE cM) (le_max_left BE BM) hBL
  have monoM := d8JumpExponential_mono hq hρ.le
    (min_le_right cE cM) (le_max_right BE BM) hBL
  refine ⟨lt_min hcE hcM,hBL,?_⟩
  refine d8ActualStoppedDelta_boundary_meas_and_cases E N R circle chartUpper q a b u h r lam d ε ρ χ
    aL aV Ac BL BV HS hu hρ hd hda hCircleM (fun tip j => (hColl tip j).1) ?_
    hCircle hRay ?_ ?_
  · intro bank j k
    rcases j with ⟨tip,par⟩|j
    · exact (hRad bank tip par k).1
    · exact (hMid bank j k).1
  · intro tip j
    exact (hColl tip j).2.mono (fun _ hs => hs.2.trans monoE)
  · intro bank j k
    rcases j with ⟨tip,par⟩|j
    · exact (hRad bank tip par k).2.mono (fun _ hs => hs.2.trans monoE)
    · exact (hMid bank j k).2.mono (fun _ hs => hs.2.trans monoM)

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.d8ActualStoppedDelta_boundary_of_endpoint_middle_and_ray_fields
