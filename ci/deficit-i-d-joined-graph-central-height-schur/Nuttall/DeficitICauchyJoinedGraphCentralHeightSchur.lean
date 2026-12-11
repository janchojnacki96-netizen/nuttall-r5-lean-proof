import Nuttall.DeficitICauchyJoinedGraphArclength
import Nuttall.DeficitICauchyLensTurnParallelJoin

/-! Signed-height Schur control on whole physical joined half graphs.
The two ends may occupy opposite banks and need not touch at all.
Only the estimate coordinates are reversed. The source row keeps its
actual original arclength, tangent and orientation. -/

noncomputable section

open Complex Set
open Nuttall.DeficitI.LensHorizontalOverlap Nuttall.DeficitI.LensGlobalBlend

namespace Nuttall.DeficitI

/-- In a true signed-height chart, remaining physical arclength is
bounded by the speed cap times remaining signed height, with either
height orientation. Reuse the existing arclength inverse budget. -/
theorem d8GuardedGraph_end_height_budget
    {g : ℝ → ℝ} {η y₀ lo a b hi V K : ℝ} (hη : η = 1 ∨ η = -1)
    (H : CauchyRegularCurveData (d8GuardedGraphPoint g η y₀)
      (d8GuardedGraphVelocity g η y₀) (d8GuardedGraphAcceleration g η y₀)
      lo a b hi 1 K V) :
    let v := d8GuardedGraphVelocity g η y₀
    let L := cauchyCurveArclength v a b
    let γ := cauchyCurveArclengthParam (d8GuardedGraphPoint g η y₀) v a lo hi
    ∀ s ∈ Icc 0 L,
      0 ≤ η*((y₀+η*b)-(γ s).im) ∧
      L-s ≤ V*(η*((y₀+η*b)-(γ s).im)) := by
  intro v L γ s hs
  let j := cauchyCurveArclengthInv v a lo hi s
  have hIm : (γ s).im = y₀+η*j := by
    change (d8GuardedGraphPoint g η y₀ j).im = _
    exact d8GuardedGraphPoint_im g η y₀ j
  have hSigned : η*((y₀+η*b)-(γ s).im) = b-j := by
    rw [hIm]
    rcases hη with hh | hh <;> rw [hh] <;> ring
  rw [hSigned]
  exact ⟨sub_nonneg.mpr (H.inverse_mem hs).2,(H.inverse_length_budgets hs).2⟩

/-- Two whole signed-height arcs with ordered height ends have
uniform cross-block norms. There is no contact or lateral-offset
assumption, and no inverse minimum gap in the bound. -/
theorem d8GuardedGraph_orderedEnds_crossOperators
    {gL gU : ℝ → ℝ} {yL loL eL hiL BL KL yU loU eU hiU BU KU : ℝ} {σ τ : ℂ}
    (hend : yL+eL ≤ yU-eU)
    (HL : CauchyRegularCurveData (d8GuardedGraphPoint gL 1 yL)
      (d8GuardedGraphVelocity gL 1 yL) (d8GuardedGraphAcceleration gL 1 yL)
      loL 0 eL hiL 1 KL (BL+1))
    (HU : CauchyRegularCurveData (d8GuardedGraphPoint gU (-1) yU)
      (d8GuardedGraphVelocity gU (-1) yU) (d8GuardedGraphAcceleration gU (-1) yU)
      loU 0 eU hiU 1 KU (BU+1))
    (hσ : ‖σ‖ = 1) (hτ : ‖τ‖ = 1) :
    let vL := d8GuardedGraphVelocity gL 1 yL
    let vU := d8GuardedGraphVelocity gU (-1) yU
    let LL := cauchyCurveArclength vL 0 eL
    let LU := cauchyCurveArclength vU 0 eU
    let γL := cauchyCurveArclengthParam (d8GuardedGraphPoint gL 1 yL) vL 0 loL hiL
    let γU := cauchyCurveArclengthParam (d8GuardedGraphPoint gU (-1) yU) vU 0 loU hiU
    let wL := cauchyCurveArclengthTangent vL 0 loL hiL
    let wU := cauchyCurveArclengthTangent vU 0 loU hiU
    let V := max (BL+1) (BU+1)
    ∃ T U : CauchyArcOp, ‖T‖ ≤ V/2 ∧ ‖U‖ ≤ V/2 ∧
      CauchyEndpointBlockRep (Icc 0 LL) (Icc 0 LU) γL γU wU σ T ∧
      CauchyEndpointBlockRep (Icc 0 LU) (Icc 0 LL) γU γL wL τ U := by
  intro vL vU LL LU γL γU wL wU V
  let c := V⁻¹
  have hL₀ : 0 ∈ Icc (0 : ℝ) eL := ⟨le_rfl,HL.ordered⟩
  have hV : 0 < V := zero_lt_one.trans_le
    (((HL.speed_lower 0 hL₀).trans (HL.speed_upper 0 hL₀)).trans (le_max_left _ _))
  have hc : 0 < c := inv_pos.mpr hV
  have hLrate (s : ℝ) (hs : s ∈ Icc 0 LL) :
      0 ≤ yL+eL-(γL s).im ∧ LL-s ≤ (BL+1)*(yL+eL-(γL s).im) := by
    simpa only [one_mul] using
      d8GuardedGraph_end_height_budget (η := 1) (Or.inl rfl) HL s hs
  have hUrate (t : ℝ) (ht : t ∈ Icc 0 LU) :
      0 ≤ (γU t).im-(yU-eU) ∧ LU-t ≤ (BU+1)*((γU t).im-(yU-eU)) := by
    simpa only [neg_one_mul,neg_sub,← sub_eq_add_neg] using
      d8GuardedGraph_end_height_budget (η := -1) (Or.inr rfl) HU t ht
  have hgap (s : ℝ) (hs : s ∈ Icc 0 LL) (t : ℝ) (ht : t ∈ Icc 0 LU) :
      c*((LL-s)+(LU-t)) ≤ ‖γU t-γL s‖ := by
    change V⁻¹*((LL-s)+(LU-t)) ≤ _
    rw [← div_eq_inv_mul]
    apply (div_le_iff₀ hV).2
    let dL := yL+eL-(γL s).im
    let dU := (γU t).im-(yU-eU)
    calc
      _ ≤ (BL+1)*dL+(BU+1)*dU := add_le_add (hLrate s hs).2 (hUrate t ht).2
      _ ≤ V*dL+V*dU := add_le_add
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (hLrate s hs).1)
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (hUrate t ht).1)
      _ = V*(dL+dU) := by ring
      _ ≤ V*(γU t-γL s).im := by
        apply mul_le_mul_of_nonneg_left _ hV.le
        dsimp only [dL,dU]
        rw [Complex.sub_im]
        linarith only [hend]
      _ ≤ V*‖γU t-γL s‖ := mul_le_mul_of_nonneg_left (Complex.im_le_norm _) hV.le
      _ = _ := mul_comm _ _
  have hp (s : ℝ) (hs : s ∈ Icc 0 LL) (t : ℝ) (ht : t ∈ Icc 0 LU) :
      c*(s+t) ≤ ‖γL (cauchyEndpointFlip LL true s)-γU (cauchyEndpointFlip LU true t)‖ := by
    have hs' : LL-s ∈ Icc 0 LL := ⟨sub_nonneg.mpr hs.2,sub_le_self _ hs.1⟩
    have ht' : LU-t ∈ Icc 0 LU := ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
    change c*(s+t) ≤ ‖γL (LL-s)-γU (LU-t)‖
    rw [norm_sub_rev]
    simpa only [sub_sub_cancel] using hgap (LL-s) hs' (LU-t) ht'
  have hp' (t : ℝ) (ht : t ∈ Icc 0 LU) (s : ℝ) (hs : s ∈ Icc 0 LL) :
      c*(t+s) ≤ ‖γU (cauchyEndpointFlip LU true t)-γL (cauchyEndpointFlip LL true s)‖ := by
    rw [norm_sub_rev,add_comm t s]
    exact hp s hs t ht
  have hLF : CauchyFiniteArcData γL wL LL :=
    (d8GuardedGraph_finiteArclength (η := 1) (Or.inl rfl) HL).1.toFiniteArcData
  have hUF : CauchyFiniteArcData γU wU LU :=
    (d8GuardedGraph_finiteArclength (η := -1) (Or.inr rfl) HU).1.toFiniteArcData
  obtain ⟨T,hT,hTr⟩ := cauchyEndpointTouchingArcs hLF hUF true true hσ hc hp
  obtain ⟨U,hU,hUr⟩ := cauchyEndpointTouchingArcs hUF hLF true true hτ hc hp'
  have hCap : 1/(2*c) = V/2 := by
    dsimp only [c]
    field_simp [hV.ne'] <;> ring
  rw [hCap] at hT hU
  exact ⟨T,U,hT,hU,hTr,hUr⟩

/-- Literal opposite banks of the two actual joined halves at one
common central height. The gap in height controls the Schur weight;
in particular the bound does not depend on the 2ρ lateral distance. -/
theorem d8JoinedPhysical_oppositeBank_central_uniformOperators
    {χ xL xU : ℝ → ℝ}
    {ρ yC lL rL aL wL lU rU aU wU yL loL eL hiL BL KL yU loU eU hiU BU KU : ℝ}
    {σ τ : ℂ} (bank : Bool)
    (hendL : yL+eL = yC) (hendU : yU-eU = yC) (hσ : ‖σ‖ = 1) (hτ : ‖τ‖ = 1) :
    let gL := joinedPhysical lL rL aL wL ρ bank χ xL
    let gU := fun y => joinedPhysical lU rU aU wU ρ (!bank) (fun z => χ (-z)) xU (-y)
    CauchyRegularCurveData (d8GuardedGraphPoint gL 1 yL)
      (d8GuardedGraphVelocity gL 1 yL) (d8GuardedGraphAcceleration gL 1 yL)
      loL 0 eL hiL 1 KL (BL+1) →
    CauchyRegularCurveData (d8GuardedGraphPoint gU (-1) yU)
      (d8GuardedGraphVelocity gU (-1) yU) (d8GuardedGraphAcceleration gU (-1) yU)
      loU 0 eU hiU 1 KU (BU+1) →
    let vL := d8GuardedGraphVelocity gL 1 yL
    let vU := d8GuardedGraphVelocity gU (-1) yU
    let LL := cauchyCurveArclength vL 0 eL
    let LU := cauchyCurveArclength vU 0 eU
    let γL := cauchyCurveArclengthParam (d8GuardedGraphPoint gL 1 yL) vL 0 loL hiL
    let γU := cauchyCurveArclengthParam (d8GuardedGraphPoint gU (-1) yU) vU 0 loU hiU
    let wL' := cauchyCurveArclengthTangent vL 0 loL hiL
    let wU' := cauchyCurveArclengthTangent vU 0 loU hiU
    let cap := max (BL+1) (BU+1)/2
    ∃ T U : CauchyArcOp, ‖T‖ ≤ cap ∧ ‖U‖ ≤ cap ∧
      CauchyEndpointBlockRep (Icc 0 LL) (Icc 0 LU) γL γU wU' σ T ∧
      CauchyEndpointBlockRep (Icc 0 LU) (Icc 0 LL) γU γL wL' τ U := by
  intro gL gU HL HU
  exact d8GuardedGraph_orderedEnds_crossOperators (hendL.trans hendU.symm).le HL HU hσ hτ

end Nuttall.DeficitI
