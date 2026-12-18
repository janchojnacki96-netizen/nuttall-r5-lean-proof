import Nuttall.DeficitICauchyPhysicalHeightOrientedFluxChange
import Nuttall.DeficitICauchyFiniteFaceFlux
import Nuttall.DeficitICauchyNativeCentralMiddlePaneJump

namespace Nuttall.DeficitI
open Complex Set MeasureTheory
open scoped Interval Matrix
noncomputable section

set_option maxHeartbeats 2200000 in
/-- The literal D9 integral on a strictly trimmed height-monotone
native fragment is the upward west-minus-east face integral. The
native traversal sign and the D8 orientation occur separately and
both are removed by the physical bank swap. No statement about
graph slope continuity at an untrimmed stationary endpoint is used. -/
theorem actual_native_trimmed_face_jump_eq_upward_height_flux_ae
    {ι : Type*} (E : Bool→CauchyLensEndpointAssemblyData)
    (M : Bool→ι→CauchyAnalyticSource) (R : D8StoppedArcRefinement M)
    (circle : Bool→ℝ) (kind : Bool→ι→D8StoppedContinuationDirection)
    (hCircle : ∀ tip, circle tip=1 ∨ circle tip= -1)
    (j : D8StoppedArcIndex E M R)
    (Hminus Hplus : ℝ→D8Row) (Δ : ℝ→D8JumpMatrix)
    (west east : ℂ→D8Row) (z : ℂ) (k : Fin 2) (s₀ s₁ τ : ℝ) (hτ : τ=1 ∨ τ= -1)
    (x x₁ : ℝ→ℝ) :
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E M R) j
    let ε := d8StoppedContourOrientation circle kind j.1
    let a := (A.point s₀).im
    let b := (A.point s₁).im
    let FW := fun w => (west w).ofLp k/(w-z)
    let FE := fun w => (east w).ofLp k/(w-z)
    (if τ=1 then a ≤ b else b ≤ a) →
    (∀ s∈uIcc s₀ s₁, HasDerivAt A.point (A.tangent s) s) →
    ContinuousOn (fun s => (A.tangent s).im) (uIcc s₀ s₁) →
    (∀ s∈uIcc s₀ s₁, 0<τ*(A.tangent s).im) →
    (∀ s∈uIcc s₀ s₁, A.point s=(x (A.point s).im:ℂ)+((A.point s).im:ℂ)*I) →
    (∀ s∈uIcc s₀ s₁, x₁ (A.point s).im=(A.tangent s).re/(A.tangent s).im) →
    ContinuousOn (fun y : ℝ => ((x₁ y:ℂ)+I)*(FW ((x y:ℂ)+(y:ℂ)*I)-FE ((x y:ℂ)+(y:ℂ)*I)))
      ((fun s => (A.point s).im) '' uIcc s₀ s₁) →
    (∀ᵐ s ∂(volume : Measure ℝ), s∈uIoc s₀ s₁ → Hplus s=d8RowMul (Hminus s) (1+Δ s)) →
    (∀ᵐ s ∂(volume : Measure ℝ), s∈uIoc s₀ s₁ →
      Hplus s=(if 0<ε*τ then west (A.point s) else east (A.point s)) ∧
      Hminus s=(if 0<ε*τ then east (A.point s) else west (A.point s))) →
    IntervalIntegrable (fun y : ℝ => ((x₁ y:ℂ)+I)*FW ((x y:ℂ)+(y:ℂ)*I)) volume (min a b) (max a b) →
    IntervalIntegrable (fun y : ℝ => ((x₁ y:ℂ)+I)*FE ((x y:ℂ)+(y:ℂ)*I)) volume (min a b) (max a b) →
    (∫ s in s₀..s₁, cauchyArcCauchyScale (ε:ℂ) *
      (A.tangent s/(A.point s-z)) * (d8RowMul (Hminus s) (Δ s)).ofLp k) =
      cauchyArcCauchyScale 1 *
       (graphUpward FW (min a b) (max a b) x x₁ -
        graphUpward FE (min a b) (max a b) x x₁) := by
  intro A ε a b FW FE hOrd hJet hV hSign hP hSlope hCont hJump hBank hW hE
  have hε : ε=1 ∨ ε= -1 := d8StoppedContourOrientation_sign circle kind hCircle j.1
  have hNon (s : ℝ) (hs : s∈uIcc s₀ s₁) : (A.tangent s).im≠0 := by
    intro h0
    have h := hSign s hs
    rw [h0,mul_zero] at h
    exact (lt_irrefl _ h)
  let η : ℂ := if 0<ε*τ then 1 else -1
  have hScale : cauchyArcCauchyScale (ε:ℂ)*η = cauchyArcCauchyScale 1*(τ:ℂ) := by
    have hη : η=(ε:ℂ)*(τ:ℂ) := by
      rcases hε with he|he <;> rcases hτ with ht|ht <;> norm_num [η,he,ht]
    have hε₂ : (ε:ℂ)^2=1 := by rcases hε with he|he <;> norm_num [he]
    rw [hη]
    unfold cauchyArcCauchyScale
    calc
      _ = (ε:ℂ)^2 * (τ:ℂ) / (((2*Real.pi:ℝ):ℂ)*I) := by ring
      _ = _ := by rw [hε₂]; ring
  have hRaw (s : ℝ) (hj₀ : Hplus s=d8RowMul (Hminus s) (1+Δ s))
      (hb₀ : Hplus s=(if 0<ε*τ then west (A.point s) else east (A.point s)) ∧
        Hminus s=(if 0<ε*τ then east (A.point s) else west (A.point s))) :
      (d8RowMul (Hminus s) (Δ s)).ofLp k =
        η*((west (A.point s)).ofLp k-(east (A.point s)).ofLp k) := by
    have hj := congrArg (fun v : D8Row => v.ofLp k) hj₀
    simp only [d8RowMul,WithLp.ofLp_toLp,Matrix.vecMul_add,Matrix.vecMul_one,Pi.add_apply] at hj
    have hD : (d8RowMul (Hminus s) (Δ s)).ofLp k =
        (Hplus s).ofLp k-(Hminus s).ofLp k := by
      change (Hplus s).ofLp k=(Hminus s).ofLp k+(d8RowMul (Hminus s) (Δ s)).ofLp k at hj
      rw [hj]
      abel
    rw [hD,hb₀.1,hb₀.2]
    by_cases hη : 0<ε*τ <;> simp only [η,hη,if_true,if_false,one_mul,neg_one_mul] <;> ring
  let G := fun y : ℝ => ((x₁ y:ℂ)+I)*(FW ((x y:ℂ)+(y:ℂ)*I)-FE ((x y:ℂ)+(y:ℂ)*I))
  have hChange := physical_height_graph_oriented_flux_change
    (F:=fun w => FW w-FE w) hJet hV hNon hP hSlope hCont
  change (∫ s in s₀..s₁, A.tangent s*(FW (A.point s)-FE (A.point s))) = (∫ y in a..b, G y) at hChange
  have hEq : (∫ s in s₀..s₁, cauchyArcCauchyScale (ε:ℂ) *
      (A.tangent s/(A.point s-z)) * (d8RowMul (Hminus s) (Δ s)).ofLp k) =
      ∫ s in s₀..s₁, (cauchyArcCauchyScale (ε:ℂ)*η) *
        (A.tangent s*(FW (A.point s)-FE (A.point s))) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hJump,hBank] with s hj₀ hb₀ hs
    change cauchyArcCauchyScale (ε:ℂ) * (A.tangent s/(A.point s-z)) *
      (d8RowMul (Hminus s) (Δ s)).ofLp k =
      (cauchyArcCauchyScale (ε:ℂ)*η) * (A.tangent s*(FW (A.point s)-FE (A.point s)))
    rw [hRaw s (hj₀ hs) (hb₀ hs)]
    dsimp only [FW,FE]
    rw [← sub_div]
    ring
  have hOrient : (τ:ℂ)*(∫ y in a..b, G y) =
      ∫ y in min a b..max a b, G y := by
    rcases hτ with ht|ht
    · have h' : a ≤ b := by simpa only [ht,if_true] using hOrd
      rw [ht,min_eq_left h',max_eq_right h',Complex.ofReal_one,one_mul]
    · have h' : b ≤ a := by
        have hn : τ≠1 := by rw [ht]; norm_num
        simpa only [if_neg hn] using hOrd
      rw [ht,min_eq_right h',max_eq_left h',Complex.ofReal_neg,Complex.ofReal_one,neg_one_mul]
      exact (intervalIntegral.integral_symm a b).symm
  have hPair := graphFlux_upward_bank_pair FW FE (min a b) (max a b) x x₁ hW hE
  rw [hEq,intervalIntegral.integral_const_mul,hScale,hChange,mul_assoc,hOrient]
  exact congrArg (fun q : ℂ => cauchyArcCauchyScale 1*q) hPair.symm

set_option maxHeartbeats 1500000 in
theorem actual_native_trimmed_face_jump_eq_upward_height_flux
    {ι : Type*} (E : Bool→CauchyLensEndpointAssemblyData)
    (M : Bool→ι→CauchyAnalyticSource) (R : D8StoppedArcRefinement M)
    (circle : Bool→ℝ) (kind : Bool→ι→D8StoppedContinuationDirection)
    (hCircle : ∀ tip, circle tip=1 ∨ circle tip= -1)
    (j : D8StoppedArcIndex E M R)
    (Hminus Hplus : ℝ→D8Row) (Δ : ℝ→D8JumpMatrix)
    (west east : ℂ→D8Row) (z : ℂ) (k : Fin 2) (s₀ s₁ τ : ℝ) (hτ : τ=1 ∨ τ= -1)
    (x x₁ : ℝ→ℝ) :
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E M R) j
    let ε := d8StoppedContourOrientation circle kind j.1
    let a := (A.point s₀).im
    let b := (A.point s₁).im
    let FW := fun w => (west w).ofLp k/(w-z)
    let FE := fun w => (east w).ofLp k/(w-z)
    (if τ=1 then a ≤ b else b ≤ a) →
    (∀ s∈uIcc s₀ s₁, HasDerivAt A.point (A.tangent s) s) →
    ContinuousOn (fun s => (A.tangent s).im) (uIcc s₀ s₁) →
    (∀ s∈uIcc s₀ s₁, 0<τ*(A.tangent s).im) →
    (∀ s∈uIcc s₀ s₁, A.point s=(x (A.point s).im:ℂ)+((A.point s).im:ℂ)*I) →
    (∀ s∈uIcc s₀ s₁, x₁ (A.point s).im=(A.tangent s).re/(A.tangent s).im) →
    ContinuousOn (fun y : ℝ => ((x₁ y:ℂ)+I)*(FW ((x y:ℂ)+(y:ℂ)*I)-FE ((x y:ℂ)+(y:ℂ)*I)))
      ((fun s => (A.point s).im) '' uIcc s₀ s₁) →
    (∀ s∈uIcc s₀ s₁, Hplus s=d8RowMul (Hminus s) (1+Δ s)) →
    (∀ s∈uIcc s₀ s₁,
      Hplus s=(if 0<ε*τ then west (A.point s) else east (A.point s)) ∧
      Hminus s=(if 0<ε*τ then east (A.point s) else west (A.point s))) →
    IntervalIntegrable (fun y : ℝ => ((x₁ y:ℂ)+I)*FW ((x y:ℂ)+(y:ℂ)*I)) volume (min a b) (max a b) →
    IntervalIntegrable (fun y : ℝ => ((x₁ y:ℂ)+I)*FE ((x y:ℂ)+(y:ℂ)*I)) volume (min a b) (max a b) →
    (∫ s in s₀..s₁, cauchyArcCauchyScale (ε:ℂ) *
      (A.tangent s/(A.point s-z)) * (d8RowMul (Hminus s) (Δ s)).ofLp k) =
      cauchyArcCauchyScale 1 *
       (graphUpward FW (min a b) (max a b) x x₁ -
        graphUpward FE (min a b) (max a b) x x₁) := by
  intro A ε a b FW FE hOrd hJet hV hSign hP hSlope hCont hJump hBank hW hE
  exact actual_native_trimmed_face_jump_eq_upward_height_flux_ae E M R circle kind
    hCircle j Hminus Hplus Δ west east z k s₀ s₁ τ hτ x x₁ hOrd hJet hV hSign hP hSlope hCont
    (Filter.Eventually.of_forall (fun s hs => hJump s (uIoc_subset_uIcc hs)))
    (Filter.Eventually.of_forall (fun s hs => hBank s (uIoc_subset_uIcc hs))) hW hE

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_native_trimmed_face_jump_eq_upward_height_flux
