import Nuttall.DeficitIActualBoundedNativeSourceHeightBandRows
import Nuttall.DeficitIActualNativeTrimmedSignedHeightFlux

namespace Nuttall.DeficitI
open Complex Set MeasureTheory Filter TruncatedDeformation
open scoped Interval Matrix
noncomputable section

set_option maxHeartbeats 2500000 in
/-- Evaluate the two actual neighboring face fluxes along a sorted native
row, on one compact height trim. The interval is the same fragment's
literal arclength inverse at each trim height, in native order. -/
theorem actual_native_sorted_fragment_trimmed_face_flux_with_geometry_ae
    (E : Bool → CauchyLensEndpointAssemblyData)
    (M : Bool → D8StoppedLipParent → CauchyAnalyticSource) (R : D8StoppedArcRefinement M)
    (circle : Bool → ℝ) (kind : Bool → D8StoppedLipParent → D8StoppedContinuationDirection)
    (hCircle : ∀ tip, circle tip = 1 ∨ circle tip = -1)
    (j : D8StoppedArcIndex E M R)
    (Hminus Hplus : ℝ → D8Row) (Δ : ℝ → D8JumpMatrix)
    (west east : ℂ → D8Row) (z : ℂ) (k : Fin 2)
    {lo hi l r c d : ℝ} (hc : lo < c) (hcd : c < d) (hd : d < hi)
    (x x₁ inv : ℝ → ℝ) :
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E M R) j
    let ε := d8StoppedContourOrientation circle kind j.1
    let h := fun s : ℝ => (A.point s).im
    let m := min (inv c) (inv d)
    let n := max (inv c) (inv d)
    let FW := fun w => (west w).ofLp k/(w-z)
    let FE := fun w => (east w).ofLp k/(w-z)
    (StrictMonoOn h (Icc l r) ∨ StrictAntiOn h (Icc l r)) →
    (∀ s∈Ioo l r, HasDerivAt A.point (A.tangent s) s) →
    ContinuousOn (fun s => (A.tangent s).im) (Ioo l r) →
    (∀ y ∈ Ioo lo hi,
      inv y ∈ Ioo l r ∧ h (inv y) = y ∧
      A.point (inv y) = cartPoint (x y) y ∧
      x₁ y = (A.tangent (inv y)).re/(A.tangent (inv y)).im ∧
      (A.tangent (inv y)).im ≠ 0) →
    ContinuousOn (fun y : ℝ => ((x₁ y:ℂ)+I)*
      (FW ((x y:ℂ)+(y:ℂ)*I)-FE ((x y:ℂ)+(y:ℂ)*I))) (Icc c d) →
    (∀ᵐ s ∂(volume : Measure ℝ), s∈uIoc m n → Hplus s=d8RowMul (Hminus s) (1+Δ s)) →
    IntervalIntegrable (fun y : ℝ => ((x₁ y:ℂ)+I)*FW ((x y:ℂ)+(y:ℂ)*I)) volume c d →
    IntervalIntegrable (fun y : ℝ => ((x₁ y:ℂ)+I)*FE ((x y:ℂ)+(y:ℂ)*I)) volume c d →
    ∃ τ : ℝ, (τ = 1 ∨ τ = -1) ∧ (∀ s∈uIcc m n, 0 < τ*(A.tangent s).im) ∧
      (∀ s∈uIcc m n, h s∈Icc c d ∧ (A.point s).re=x (h s) ∧
        (A.tangent s).re=x₁ (h s)*(A.tangent s).im) ∧
      ((∀ᵐ s ∂(volume : Measure ℝ), s∈uIoc m n →
        Hplus s=(if 0<ε*τ then west (A.point s) else east (A.point s)) ∧
        Hminus s=(if 0<ε*τ then east (A.point s) else west (A.point s))) →
        (∫ s in m..n, cauchyArcCauchyScale (ε:ℂ) *
          (A.tangent s/(A.point s-z)) * (d8RowMul (Hminus s) (Δ s)).ofLp k) =
        cauchyArcCauchyScale 1 * (graphUpward FW c d x x₁ - graphUpward FE c d x x₁)) := by
  intro A ε h m n FW FE hMon hJet hVC hInv hCont hJump hW hE
  have hc' := hInv c ⟨hc,hcd.trans hd⟩
  have hd' := hInv d ⟨hc.trans hcd,hd⟩
  have hmn : m ≤ n := (min_le_left _ _).trans (le_max_left _ _)
  have hOrder : (m = inv c ∧ n = inv d) ∨ (m = inv d ∧ n = inv c) := by
    rcases le_total (inv c) (inv d) with u|u
    · exact Or.inl ⟨min_eq_left u,max_eq_right u⟩
    · exact Or.inr ⟨min_eq_right u,max_eq_left u⟩
  have hIn (s : ℝ) (hs : s ∈ uIcc m n) : s ∈ Ioo l r := by
    have hss : s ∈ Icc m n := by simpa only [uIcc_of_le hmn] using hs
    have lm : l < m := lt_min_iff.mpr ⟨hc'.1.1,hd'.1.1⟩
    have nr : n < r := max_lt_iff.mpr ⟨hc'.1.2,hd'.1.2⟩
    exact ⟨lm.trans_le hss.1,hss.2.trans_lt nr⟩
  have hEnds : min (h m) (h n) = c ∧ max (h m) (h n) = d := by
    rcases hOrder with hO|hO <;> rw [hO.1,hO.2,hc'.2.1,hd'.2.1]
    · exact ⟨min_eq_left hcd.le,max_eq_right hcd.le⟩
    · exact ⟨min_eq_right hcd.le,max_eq_left hcd.le⟩
  have hInj : InjOn h (Icc l r) := hMon.elim (fun H => H.injOn) (fun H => H.injOn)
  have hHeight (s : ℝ) (hs : s ∈ uIcc m n) : h s ∈ Icc c d := by
    have hss : s ∈ Icc m n := by simpa only [uIcc_of_le hmn] using hs
    have hm : m ∈ Icc l r := Ioo_subset_Icc_self (hIn m (by simp [uIcc_of_le hmn,hmn]))
    have hn : n ∈ Icc l r := Ioo_subset_Icc_self (hIn n (by simp [uIcc_of_le hmn,hmn]))
    have hss' : s ∈ Icc l r := Ioo_subset_Icc_self (hIn s hs)
    rw [←hEnds.1,←hEnds.2]
    rcases hMon with hM|hM
    · have h₁ := hM.monotoneOn hm hss' hss.1
      have h₂ := hM.monotoneOn hss' hn hss.2
      simpa only [min_eq_left (h₁.trans h₂),max_eq_right (h₁.trans h₂)] using
        (show h s ∈ Icc (h m) (h n) from ⟨h₁,h₂⟩)
    · have h₁ := hM.antitoneOn hm hss' hss.1
      have h₂ := hM.antitoneOn hss' hn hss.2
      simpa only [min_eq_right (h₂.trans h₁),max_eq_left (h₂.trans h₁)] using
        (show h s ∈ Icc (h n) (h m) from ⟨h₂,h₁⟩)
  have hBranch (s : ℝ) (hs : s ∈ uIcc m n) :
      A.point s = (x (h s):ℂ)+(h s:ℂ)*I ∧
      x₁ (h s) = (A.tangent s).re/(A.tangent s).im ∧ (A.tangent s).im ≠ 0 := by
    have hy := hHeight s hs
    have hv := hInv (h s) ⟨hc.trans_le hy.1,hy.2.trans_lt hd⟩
    have he : inv (h s) = s := hInj (Ioo_subset_Icc_self hv.1)
      (Ioo_subset_Icc_self (hIn s hs)) hv.2.1
    rw [he] at hv
    refine ⟨hv.2.2.1.trans ?_,hv.2.2.2.1,hv.2.2.2.2⟩
    unfold cartPoint
    ring
  have hJetY (s : ℝ) (hs : s ∈ uIcc m n) : HasDerivAt h (A.tangent s).im s := by
    simpa only [h, Function.comp_def,Complex.imCLM_apply] using
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt s (hJet s (hIn s hs))
  have hTau : ∃ τ : ℝ, (τ = 1 ∨ τ = -1) ∧
      (if τ=1 then h m ≤ h n else h n ≤ h m) ∧
      (∀ s∈uIcc m n, 0 < τ*(A.tangent s).im) := by
    have hm : m ∈ Icc l r := Ioo_subset_Icc_self (hIn m (by simp [uIcc_of_le hmn,hmn]))
    have hn : n ∈ Icc l r := Ioo_subset_Icc_self (hIn n (by simp [uIcc_of_le hmn,hmn]))
    rcases hMon with hM|hM
    · refine ⟨1,Or.inl rfl,by simpa using hM.monotoneOn hm hn hmn,?_⟩
      intro s hs
      have hS := hIn s hs
      have hU := uniqueDiffOn_Icc (hS.1.trans hS.2) s (Ioo_subset_Icc_self hS)
      have hN : 0 ≤ derivWithin h (Icc l r) s := hM.monotoneOn.derivWithin_nonneg
      rw [(hJetY s hs).hasDerivWithinAt.derivWithin hU] at hN
      simpa only [one_mul] using lt_of_le_of_ne hN (hBranch s hs).2.2.symm
    · refine ⟨-1,Or.inr rfl,?_,?_⟩
      · simpa only [if_neg (by norm_num : (-1 : ℝ) ≠ 1)] using hM.antitoneOn hm hn hmn
      · intro s hs
        have hS := hIn s hs
        have hU := uniqueDiffOn_Icc (hS.1.trans hS.2) s (Ioo_subset_Icc_self hS)
        have hN : derivWithin h (Icc l r) s ≤ 0 := hM.antitoneOn.derivWithin_nonpos
        rw [(hJetY s hs).hasDerivWithinAt.derivWithin hU] at hN
        simpa only [neg_one_mul] using neg_pos.mpr (lt_of_le_of_ne hN (hBranch s hs).2.2)
  obtain ⟨τ,hτ,hOrd,hSign⟩ := hTau
  refine ⟨τ,hτ,hSign,?_,?_⟩
  · intro s hs
    obtain ⟨hP,hSlope,hNZ⟩ := hBranch s hs
    have hRe : (A.point s).re=x (h s) :=
      (congrArg Complex.re hP).trans (by simp [Complex.add_re,Complex.mul_re])
    exact ⟨hHeight s hs,hRe,((eq_div_iff hNZ).mp hSlope).symm⟩
  intro hBank
  have hImSub : h '' uIcc m n ⊆ Icc c d := by
    rintro _ ⟨s,hs,rfl⟩
    exact hHeight s hs
  have hC := hCont.mono hImSub
  have hW' := hW
  have hE' := hE
  rw [←hEnds.1,←hEnds.2] at hW' hE'
  have hMain := actual_native_trimmed_face_jump_eq_upward_height_flux_ae E M R circle kind
    hCircle j Hminus Hplus Δ west east z k m n τ hτ x x₁
    hOrd (fun s hs => hJet s (hIn s hs)) (hVC.mono (show uIcc m n ⊆ Ioo l r from fun s hs => hIn s hs)) hSign
    (fun s hs => (hBranch s hs).1) (fun s hs => (hBranch s hs).2.1) hC hJump hBank hW' hE'
  change (∫ s in m..n, cauchyArcCauchyScale (ε:ℂ) *
      (A.tangent s/(A.point s-z)) * (d8RowMul (Hminus s) (Δ s)).ofLp k) =
    cauchyArcCauchyScale 1 *
      (graphUpward FW (min (h m) (h n)) (max (h m) (h n)) x x₁ -
       graphUpward FE (min (h m) (h n)) (max (h m) (h n)) x x₁) at hMain
  rwa [hEnds.1,hEnds.2] at hMain

set_option maxHeartbeats 2000000 in
theorem actual_native_sorted_fragment_trimmed_face_flux_ae
    (E : Bool → CauchyLensEndpointAssemblyData)
    (M : Bool → D8StoppedLipParent → CauchyAnalyticSource) (R : D8StoppedArcRefinement M)
    (circle : Bool → ℝ) (kind : Bool → D8StoppedLipParent → D8StoppedContinuationDirection)
    (hCircle : ∀ tip, circle tip = 1 ∨ circle tip = -1)
    (j : D8StoppedArcIndex E M R)
    (Hminus Hplus : ℝ → D8Row) (Δ : ℝ → D8JumpMatrix)
    (west east : ℂ → D8Row) (z : ℂ) (k : Fin 2)
    {lo hi l r c d : ℝ} (hc : lo < c) (hcd : c < d) (hd : d < hi)
    (x x₁ inv : ℝ → ℝ) :
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E M R) j
    let ε := d8StoppedContourOrientation circle kind j.1
    let h := fun s : ℝ => (A.point s).im
    let m := min (inv c) (inv d)
    let n := max (inv c) (inv d)
    let FW := fun w => (west w).ofLp k/(w-z)
    let FE := fun w => (east w).ofLp k/(w-z)
    (StrictMonoOn h (Icc l r) ∨ StrictAntiOn h (Icc l r)) →
    (∀ s∈Ioo l r, HasDerivAt A.point (A.tangent s) s) →
    ContinuousOn (fun s => (A.tangent s).im) (Ioo l r) →
    (∀ y ∈ Ioo lo hi,
      inv y ∈ Ioo l r ∧ h (inv y) = y ∧
      A.point (inv y) = cartPoint (x y) y ∧
      x₁ y = (A.tangent (inv y)).re/(A.tangent (inv y)).im ∧
      (A.tangent (inv y)).im ≠ 0) →
    ContinuousOn (fun y : ℝ => ((x₁ y:ℂ)+I)*
      (FW ((x y:ℂ)+(y:ℂ)*I)-FE ((x y:ℂ)+(y:ℂ)*I))) (Icc c d) →
    (∀ᵐ s ∂(volume : Measure ℝ), s∈uIoc m n → Hplus s=d8RowMul (Hminus s) (1+Δ s)) →
    IntervalIntegrable (fun y : ℝ => ((x₁ y:ℂ)+I)*FW ((x y:ℂ)+(y:ℂ)*I)) volume c d →
    IntervalIntegrable (fun y : ℝ => ((x₁ y:ℂ)+I)*FE ((x y:ℂ)+(y:ℂ)*I)) volume c d →
    ∃ τ : ℝ, (τ = 1 ∨ τ = -1) ∧ (∀ s∈uIcc m n, 0 < τ*(A.tangent s).im) ∧
      ((∀ᵐ s ∂(volume : Measure ℝ), s∈uIoc m n →
        Hplus s=(if 0<ε*τ then west (A.point s) else east (A.point s)) ∧
        Hminus s=(if 0<ε*τ then east (A.point s) else west (A.point s))) →
        (∫ s in m..n, cauchyArcCauchyScale (ε:ℂ) *
          (A.tangent s/(A.point s-z)) * (d8RowMul (Hminus s) (Δ s)).ofLp k) =
        cauchyArcCauchyScale 1 * (graphUpward FW c d x x₁ - graphUpward FE c d x x₁)) := by
  intro A ε h m n FW FE hMon hJet hVC hInv hCont hJump hW hE
  obtain ⟨τ,hτ,hSign,_,hFlux⟩ := actual_native_sorted_fragment_trimmed_face_flux_with_geometry_ae
    E M R circle kind hCircle j Hminus Hplus Δ west east z k hc hcd hd x x₁ inv
    hMon hJet hVC hInv hCont hJump hW hE
  exact ⟨τ,hτ,hSign,hFlux⟩

set_option maxHeartbeats 1400000 in
theorem actual_native_sorted_fragment_trimmed_face_flux
    (E : Bool → CauchyLensEndpointAssemblyData)
    (M : Bool → D8StoppedLipParent → CauchyAnalyticSource) (R : D8StoppedArcRefinement M)
    (circle : Bool → ℝ) (kind : Bool → D8StoppedLipParent → D8StoppedContinuationDirection)
    (hCircle : ∀ tip, circle tip = 1 ∨ circle tip = -1)
    (j : D8StoppedArcIndex E M R)
    (Hminus Hplus : ℝ → D8Row) (Δ : ℝ → D8JumpMatrix)
    (west east : ℂ → D8Row) (z : ℂ) (k : Fin 2)
    {lo hi l r c d : ℝ} (hc : lo < c) (hcd : c < d) (hd : d < hi)
    (x x₁ inv : ℝ → ℝ) :
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E M R) j
    let ε := d8StoppedContourOrientation circle kind j.1
    let h := fun s : ℝ => (A.point s).im
    let m := min (inv c) (inv d)
    let n := max (inv c) (inv d)
    let FW := fun w => (west w).ofLp k/(w-z)
    let FE := fun w => (east w).ofLp k/(w-z)
    (StrictMonoOn h (Icc l r) ∨ StrictAntiOn h (Icc l r)) →
    (∀ s∈Ioo l r, HasDerivAt A.point (A.tangent s) s) →
    ContinuousOn (fun s => (A.tangent s).im) (Ioo l r) →
    (∀ y ∈ Ioo lo hi,
      inv y ∈ Ioo l r ∧ h (inv y) = y ∧
      A.point (inv y) = cartPoint (x y) y ∧
      x₁ y = (A.tangent (inv y)).re/(A.tangent (inv y)).im ∧
      (A.tangent (inv y)).im ≠ 0) →
    ContinuousOn (fun y : ℝ => ((x₁ y:ℂ)+I)*
      (FW ((x y:ℂ)+(y:ℂ)*I)-FE ((x y:ℂ)+(y:ℂ)*I))) (Icc c d) →
    (∀ s∈uIcc m n, Hplus s=d8RowMul (Hminus s) (1+Δ s)) →
    IntervalIntegrable (fun y : ℝ => ((x₁ y:ℂ)+I)*FW ((x y:ℂ)+(y:ℂ)*I)) volume c d →
    IntervalIntegrable (fun y : ℝ => ((x₁ y:ℂ)+I)*FE ((x y:ℂ)+(y:ℂ)*I)) volume c d →
    ∃ τ : ℝ, (τ = 1 ∨ τ = -1) ∧ (∀ s∈uIcc m n, 0 < τ*(A.tangent s).im) ∧
      ((∀ s∈uIcc m n,
        Hplus s=(if 0<ε*τ then west (A.point s) else east (A.point s)) ∧
        Hminus s=(if 0<ε*τ then east (A.point s) else west (A.point s))) →
        (∫ s in m..n, cauchyArcCauchyScale (ε:ℂ) *
          (A.tangent s/(A.point s-z)) * (d8RowMul (Hminus s) (Δ s)).ofLp k) =
        cauchyArcCauchyScale 1 * (graphUpward FW c d x x₁ - graphUpward FE c d x x₁)) := by
  intro A ε h m n FW FE hMon hJet hVC hInv hCont hJump hW hE
  obtain ⟨τ,hτ,hSign,hMain⟩ := actual_native_sorted_fragment_trimmed_face_flux_ae
    E M R circle kind hCircle j Hminus Hplus Δ west east z k hc hcd hd x x₁ inv
    hMon hJet hVC hInv hCont
    (Filter.Eventually.of_forall (fun s hs => hJump s (uIoc_subset_uIcc hs))) hW hE
  refine ⟨τ,hτ,hSign,?_⟩
  intro hBank
  exact hMain (Filter.Eventually.of_forall (fun s hs => hBank s (uIoc_subset_uIcc hs)))

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_native_sorted_fragment_trimmed_face_flux_with_geometry_ae
