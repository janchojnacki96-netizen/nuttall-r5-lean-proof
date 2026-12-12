import Nuttall.DeficitICauchyActualStoppedHOpenCollarGerm
import Nuttall.DeficitIMellinActualNativeCollarHNormalJump
import Nuttall.DeficitICauchyActualNativeOuterLipJump

/-! The verified ordinary physical collar limits identify the same
stopped H at the two genuine signed native normal probes. The
shared positive sequence is supplied by the actual exterior-ray
receipt; the literal row jump is unchanged on the collar. -/

noncomputable section

namespace Nuttall.DeficitI

open Complex Set Filter MeasureTheory
open LensCommonCollar LensEndpointAngles LensPhysicalOrientation LensHorizontalOverlap
open scoped Topology Matrix

set_option autoImplicit false

set_option maxHeartbeats 2400000 in
theorem d8ActualStoppedH_native_collar_sequence_and_jump
    (E : Bool → CauchyLensEndpointAssemblyData) (Q : Scales)
    (F F₁ F₂ : Bool → ℂ→ℂ) (n p : ℕ) (a b u h R lam d ε ρ : ℝ)
    (χ : ℝ→ℝ) (c : Fin p→ℂ) (ell : ℂ) (tip right : Bool)
    {Lc : ℂ→ℂ} {dlo dhi : ℝ}
    (D : PhysicalEndpointInverseCertificate (E tip).chart.tip Lc Q.R Q.S dlo dhi Q.K)
    (C : Chart Q (E tip).chart.tip (F tip) (F₁ tip) (F₂ tip) D.Z D.Z₁ (sideSign tip))
    (hZ : (E tip).chart.Z=D.Z) (hF : ∀ z, F tip z=Lc (z-(E tip).chart.tip))
    (hOrder : d8ActualStoppedLensSeam E Q false≤d8ActualStoppedLensSeam E Q true)
    (hρ : ρ∈Ioc 0 Q.ρmax) (hρE : ∀ k, (E k).ρ=ρ) (hρb : ρ<b)
    (hTips : 2*b≤‖(E tip).chart.tip-(E (!tip)).chart.tip‖) (hDepth : Q.V*Q.S≤b)
    (hdhi : 0<dhi) (hC : 2*dhi≤Q.C₁)
    (hClear : Q.V*(2*(Q.C₁*ρ))<Q.my*Q.t₀)
    (κ : ℕ→ℝ) (hκ : Tendsto κ atTop (𝓝[>] (0:ℝ))) :
    let j := endpointLensUpper tip right
    let P := (E tip).collar j
    let A' := (E tip).analyticSource (.inr (some j))
    let H := d8ActualStoppedH E Q F n p a b u h R lam d ε ρ χ c ell
    let raw := d8ActualMellinLipRawRow n p a b u h R lam d ε χ c ell
    let o : ℝ := if tip then -1 else 1
    let plus (s : ℝ) := raw (if right then some false else none) (A'.point s)
    let minus (s : ℝ) := raw (if right then none else some true) (A'.point s)
    let Δ (s : ℝ) := d8ActualMellinLipDelta n a b u h R lam d ε χ (A'.point s)
    P.stop=Q.C₁*ρ →
    (∀ s∈Ioo 0 P.len, P.physicalExteriorHNormalJump n p a b u h R lam d ε χ c ell
      (E tip).chart.tip Lc tip right s) →
    (∀ i : Fin 2, ∀ᵐ s ∂volume.restrict A'.support,
      Tendsto (fun m => (H (A'.point s+((((o*1)*(κ m):ℝ):ℂ)*Complex.I)*A'.tangent s)).ofLp i)
        atTop (𝓝 ((plus s).ofLp i))) ∧
    (∀ i : Fin 2, ∀ᵐ s ∂volume.restrict A'.support,
      Tendsto (fun m => (H (A'.point s+((((o*(-1))*(κ m):ℝ):ℂ)*Complex.I)*A'.tangent s)).ofLp i)
        atTop (𝓝 ((minus s).ofLp i))) ∧
    (∀ s, plus s=d8RowMul (minus s) (1+Δ s)) := by
  intro j P A' H raw o plus minus Δ hStop hLocal
  have hSupp : A'.support=(E tip).support (.inr (some j)) := (E tip).analyticSource_support _
  have hS : ∀ᵐ s ∂volume.restrict A'.support,s∈Ioo 0 P.len := by
    rw [hSupp,← (E tip).interior_restrict_eq (.inr (some j))]
    exact ae_restrict_mem (μ:=volume) measurableSet_Ioo
  let flat := fun z : ℂ => endpointTwoLipAngularRegion tip
    (fun _ => 2*Real.pi/3) (Lc (z-(E tip).chart.tip))
  let rawPlain (g : Option Bool) (z : ℂ) : Fin 2→ℂ :=
    physicalMellinLensRow g n p a b u h R lam d ε χ c ell z
      ᵥ* physicalMellinOuterModelInv a b d χ z
  have hBoth : ∀ᵐ s ∂volume.restrict A'.support, ∀ i : Fin 2, ∀ τ : ℝ, τ=1 ∨ τ= -1 →
      Tendsto (fun m => (H (A'.point s+((((o*τ)*(κ m):ℝ):ℂ)*Complex.I)*A'.tangent s)).ofLp i)
        atTop (𝓝 ((if τ=1 then plus s else minus s).ofLp i)) := by
    filter_upwards [hS] with s hs
    intro i τ hτ
    have hClosed : s∈(E tip).support (.inr (some j)) := Ioo_subset_Icc_self hs
    have hPoint : A'.point s=P.point s := (E tip).analyticSource_point _ hClosed
    have hTan : A'.tangent s=P.velocity s := (E tip).analyticSource_tangent _ hClosed
    let probe (t : ℝ) := openedLipPhysicalNormal (P.point s) (P.velocity s) (o*τ) t
    have hPV : Tendsto probe (𝓝[>] (0:ℝ)) (𝓝 (P.point s)) :=
      openedLipPhysicalNormal_tendsto (P.point s) (P.velocity s) (o*τ)
    have hGerm : H =ᶠ[𝓝 (P.point s)] (fun z => raw (flat z) z) :=
      d8ActualStoppedH_open_collar_constantProfile_germ E Q F F₁ F₂
        n p a b u h R lam d ε ρ χ c ell tip right D C hZ hF hOrder hρ hρE hρb
        hTips hDepth hdhi hC hClear hStop s hs
    have hEq : (fun t => (H (probe t)).ofLp i) =ᶠ[𝓝[>] (0:ℝ)]
        (fun t => rawPlain (flat (probe t)) (probe t) i) := by
      filter_upwards [hPV.eventually hGerm] with t ht
      simpa only [raw,rawPlain,d8ActualMellinLipRawRow,WithLp.ofLp_toLp] using
        congrArg (fun row : D8Row => row.ofLp i) ht
    have hfPlain : Tendsto (fun t => rawPlain (flat (probe t)) (probe t))
        (𝓝[>] (0:ℝ)) (𝓝 (rawPlain (if τ=1 then (if right then some false else none)
          else (if right then none else some true)) (P.point s))) := by
      have hl := hLocal s hs
      rcases hτ with rfl|rfl
      · rw [if_pos rfl]
        exact hl.1
      · have hy : (-1:ℝ)≠1 := by norm_num
        rw [if_neg hy]
        exact hl.2.1
    have hj : Continuous (fun row : Fin 2→ℂ => row i) := continuous_apply i
    have hSκ := (Tendsto.congr' hEq.symm (hj.continuousAt.tendsto.comp hfPlain)).comp hκ
    have hLab : (rawPlain (if τ=1 then (if right then some false else none)
        else (if right then none else some true)) (P.point s) i) =
        ((if τ=1 then plus s else minus s).ofLp i) := by
      by_cases he : τ=1
      · simp only [if_pos he,plus,hPoint,rawPlain,raw,d8ActualMellinLipRawRow,WithLp.ofLp_toLp]
      · simp only [if_neg he,minus,hPoint,rawPlain,raw,d8ActualMellinLipRawRow,WithLp.ofLp_toLp]
    simpa only [Function.comp_def,probe,openedLipPhysicalNormal,hPoint,hTan,hLab] using hSκ
  refine ⟨?_,?_,?_⟩
  · intro i
    filter_upwards [hBoth] with s hs
    simpa only [if_pos rfl,ite_true] using hs i 1 (Or.inl rfl)
  · intro i
    filter_upwards [hBoth] with s hs
    have he : (-1:ℝ)≠1 := by norm_num
    simpa only [if_neg he] using hs i (-1) (Or.inr rfl)
  · intro s
    have hJ := d8ActualMellinLipRawRows_jump n p a b u h R lam d ε χ c ell (A'.point s) (!right)
    cases right <;> simpa [plus,minus,Δ] using hJ

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.d8ActualStoppedH_native_collar_sequence_and_jump
