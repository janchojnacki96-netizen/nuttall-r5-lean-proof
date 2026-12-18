import Nuttall.DeficitICauchyNativeCentralMiddlePaneJump
import Nuttall.DeficitIMellinActualOuterLipHContinuity
import Nuttall.DeficitICauchyPhysicalHeightOrientedFluxChange
import Nuttall.DeficitICauchyFiniteFaceFlux

namespace Nuttall.DeficitI
open Complex Set MeasureTheory Filter HomogeneousRow TruncatedDeformation CurvedRoot
open PhysicalCutClearance OuterLog SzegoLocalTubeBound
open scoped Matrix Topology Interval
noncomputable section

set_option maxHeartbeats 2100000 in
/-- The signed two-bank Cauchy flux of a genuine central native
arclength fragment is the corresponding middle graph flux divided
by 2πi. The arclength map is the exact D8 child, not a new curve;
the graph packet is required only on that same strict subinterval.
Open endpoints of the entire lip, and nonmonotone turns, are not
identified with this fragment. -/
theorem actual_central_native_fragment_literal_Cauchy_eq_graph_bank_flux
    (E : Bool→CauchyLensEndpointAssemblyData)
    (M : Bool→D8StoppedLipParent→CauchyAnalyticSource)
    (R : D8StoppedArcRefinement M) (circle : Bool→ℝ) (right : Bool)
    (i : Fin (R right (.inr none)).cells.count)
    {q p : ℕ} (hq : 0<q) (c : Fin p→ℂ) (t : ℝ)
    (hX : 0<Real.pi*Real.exp (4*t))
    {a b u h R₀ lam ρ sL sR dTube δ Kmax Xr η Bcap Gcap L Mtube : ℝ} {χ : ℝ→ℝ}
    {Tube Wdomain Guard : Set ℂ}
    (hu : 0<u) (hh : 0<h) (hb : 0<b) (hρ : 0<ρ)
    (ha : a=u-h) (hb₂ : b^2=4*u*h) (hDegree : (q:ℝ)*lam=(p:ℝ))
    (HT : PhysicalCutTubeClearance a δ Kmax dTube ρ Mtube 128 (curvedCut b χ))
    (HS : SzegoLocalTubeData a b Xr L η Bcap Gcap χ (deriv χ) (weightLog dTube) Tube Wdomain Guard)
    (z : ℂ) (k : Fin 2) (hs : sL<sR) :
    let W := R right (.inr none)
    let j : D8StoppedArcIndex E M R := ⟨.inr (right,.inr none),i⟩
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E M R) j
    let α := (A.point sL).im
    let β := (A.point sR).im
    let g := fun y => if right then χ y+ρ else χ y-ρ
    let P := fun y : ℝ => (g y:ℂ)+(y:ℂ)*I
    let ε := (mellinW q (Real.pi*Real.exp (4*t)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let ell := upperVerticalGConstant a u h R₀ lam ε
    let raw := d8ActualMellinLipRawRow q p a b u h R₀ lam d ε χ c ell
    let rPlus : Option Bool := if right then some false else none
    let rMinus : Option Bool := if right then none else some true
    let Hplus := raw rPlus
    let Hminus := raw rMinus
    let Δ := fun w => OuterPhysicalPrefactor.physicalOuterLensDelta a b d (q:ℝ) χ (deriv χ) w
      (LowerEndpointGraph.phaseWithRoot a u h R₀ lam ε w (curvedRoot a b χ w))
    let scale := cauchyArcCauchyScale ((d8StoppedContourOrientation circle (fun _ => d8StoppedLipParent_direction) j.1 : ℝ):ℂ)
    Icc sL sR ⊆ Ioo 0 W.length →
    α≤β → Icc α β⊆Ioo (-b+ρ) (b-ρ) →
    (∀ s∈Icc sL sR, (A.point s).im∈Icc α β) →
    (∀ s∈Icc sL sR, HasDerivAt A.point (A.tangent s) s) →
    ContinuousOn (fun s => (A.tangent s).im) (Icc sL sR) →
    (∀ s∈Icc sL sR, 0<(A.tangent s).im) →
    (∀ s∈Icc sL sR, A.point s=P (A.point s).im) →
    (∀ s∈Icc sL sR, deriv χ (A.point s).im=(A.tangent s).re/(A.tangent s).im) →
    ContinuousOn (deriv χ) (Icc α β) →
    (∀ y∈Icc α β, P y∉range (physicalMomentPoint a b χ)) →
    (∀ y∈Icc α β, P y≠z ∧ 128≤d*(P y).re) →
    dTube=d → 128≤d*a →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c) (scaledMellinWeight q t d)) →
    scale * (graphUpward (fun w => (Hplus w).ofLp k/(w-z)) α β g (deriv χ) -
      graphUpward (fun w => (Hminus w).ofLp k/(w-z)) α β g (deriv χ)) =
      ∫ s in sL..sR, (scale*(A.tangent s/(A.point s-z))) *
        (d8RowMul (Hminus (A.point s)) (Δ (A.point s))).ofLp k := by
  intro W j A α β g P ε d ell raw rPlus rMinus Hplus Hminus Δ scale hChild hαβ hY hBand
    hJet hVel hPos hP hSlope hχ₁ hOff hGuard hdEq hBase hg
  let FP := fun w => (Hplus w).ofLp k/(w-z)
  let FM := fun w => (Hminus w).ofLp k/(w-z)
  have hχ := HS.graph.graph_cont
  have hEnds := And.intro HS.graph.left_end HS.graph.right_end
  have hRight (y : ℝ) (hy : y∈Ioo (-b) b) : a<χ y := (HS.graph.graph_value y hy).1
  have hχC : ContinuousOn χ (Icc α β) := by
    apply hχ.mono
    intro y hy
    have H := hY hy
    exact ⟨by linarith only [H.1,hρ],by linarith only [H.2,hρ]⟩
  have hgC : ContinuousOn g (Icc α β) := by
    cases right
    · exact hχC.sub continuousOn_const
    · exact hχC.add continuousOn_const
  have hPC : ContinuousOn P (Icc α β) :=
    (Complex.continuous_ofReal.comp_continuousOn hgC).add
      (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)
  have hFC (r : Option Bool) : ContinuousOn (fun y => (raw r (P y)).ofLp k/(P y-z)) (Icc α β) := by
    apply ContinuousOn.div _ (hPC.sub continuousOn_const) (fun y hy => sub_ne_zero.mpr (hGuard y hy).1)
    intro y hy
    have hCut : P y∉curvedCut b χ := by
      intro H
      apply hOff y hy
      rw [physicalMomentPoint_range_eq hEnds]
      exact Or.inl H
    have hRawC := actual_mellin_outer_lip_fixed_label_H_continuousAt hq c t hX
      (R:=R₀) ell (w₀:=P y) r hu hh hb hρ.le ha hb₂ hDegree hχ hEnds hRight hCut (hOff y hy)
      HT HS hdEq hBase (hGuard y hy).2 hg
    have hEntry : ContinuousAt (fun w => (raw r w).ofLp k) (P y) := by
      change ContinuousAt (fun w => (physicalMellinLensRow r q p a b u h R₀ lam d ε χ c ell w
        ᵥ* physicalMellinOuterModelInv a b d χ w) k) (P y)
      exact (continuous_apply k).continuousAt.comp hRawC
    exact hEntry.comp_continuousWithinAt (hPC y hy)
  have hDC : ContinuousOn (fun y : ℝ => ((deriv χ y : ℝ) : ℂ)+I) (Icc α β) := by
    let v : ℝ → ℂ := fun y => ((deriv χ y : ℝ) : ℂ)
    have hv : ContinuousOn v (Icc α β) := Complex.continuous_ofReal.comp_continuousOn hχ₁
    exact hv.add (continuousOn_const : ContinuousOn (fun _ : ℝ => Complex.I) (Icc α β))
  have hJP : ContinuousOn (fun y => (((deriv χ y : ℝ) : ℂ)+I)*FP (P y)) (Icc α β) := hDC.mul (hFC rPlus)
  have hJM : ContinuousOn (fun y => (((deriv χ y : ℝ) : ℂ)+I)*FM (P y)) (Icc α β) := hDC.mul (hFC rMinus)
  have hF : ContinuousOn (fun y => (((deriv χ y : ℝ) : ℂ)+I)*(FP (P y)-FM (P y))) (Icc α β) :=
    hDC.mul ((hFC rPlus).sub (hFC rMinus))
  have hbanks := graphFlux_upward_bank_pair FP FM α β g (deriv χ)
    (hJP.intervalIntegrable_of_Icc hαβ) (hJM.intervalIntegrable_of_Icc hαβ)
  have hSub : uIcc sL sR=Icc sL sR := uIcc_of_le hs.le
  have hGraphInt : ContinuousOn (fun y => (((deriv χ y : ℝ) : ℂ)+I)*(FP (P y)-FM (P y)))
      ((fun s => (A.point s).im) '' uIcc sL sR) := by
    apply hF.mono
    rintro _ ⟨s,hss,rfl⟩
    exact hBand s (hSub ▸ hss)
  have hFlux := physical_height_graph_oriented_flux_change
    (F:=fun w => FP w-FM w) (x:=g) (x₁:=deriv χ)
    (fun s hss => hJet s (hSub ▸ hss)) (by rwa [hSub])
    (fun s hss => (hPos s (hSub ▸ hss)).ne')
    (fun s hss => hP s (hSub ▸ hss)) (fun s hss => hSlope s (hSub ▸ hss)) hGraphInt
  have hRaw (w : ℂ) : (Hplus w).ofLp k-(Hminus w).ofLp k =
      (d8RowMul (Hminus w) (Δ w)).ofLp k := by
    have hj := d8ActualMellinLipRawRow_jump_physicalDelta q p a b u h R₀ lam d ε χ c ell w right
    have hEq := congrArg (fun f : D8Row => f.ofLp k) hj
    change (Hplus w).ofLp k=(d8RowMul (Hminus w) (1+Δ w)).ofLp k at hEq
    simp only [d8RowMul,WithLp.ofLp_toLp,Matrix.vecMul_add,Matrix.vecMul_one,Pi.add_apply] at hEq ⊢
    rw [hEq]
    abel
  change scale*(graphUpward FP α β g (deriv χ)-graphUpward FM α β g (deriv χ)) = _
  rw [hbanks,← hFlux,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro s _
  change scale*(A.tangent s*((Hplus (A.point s)).ofLp k/(A.point s-z)-
    (Hminus (A.point s)).ofLp k/(A.point s-z))) = _
  rw [← sub_div,hRaw]
  ring

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_central_native_fragment_literal_Cauchy_eq_graph_bank_flux
