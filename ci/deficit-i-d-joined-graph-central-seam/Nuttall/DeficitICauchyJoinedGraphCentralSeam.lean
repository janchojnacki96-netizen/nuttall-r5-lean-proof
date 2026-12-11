import Nuttall.DeficitICauchyJoinedGraphArclength
import Nuttall.DeficitICauchyLensTurnParallelJoin

/-! Same-bank central contact when the physical joined graph is
represented by its two endpoint-to-middle halves. The upper graph
uses the inward coordinate -y in its C splice, but all integrals
below are on the original physical arclength supports. -/

namespace Nuttall.DeficitI

open Complex Set
open Nuttall.DeficitI.LensHorizontalOverlap Nuttall.DeficitI.LensGlobalBlend

noncomputable section

/-- Both original joined halves end at one actual central height.
Both C guards must already have reached the same central translate
there. The signed true arclength rates give a touching pair with
reversal of both *estimate* coordinates, preserving both physical
sources and their chosen signs. -/
theorem d8JoinedPhysical_sameBank_central_touchingOperators
    {χ xL xU : ℝ → ℝ}
    {ρ yC lL rL aL wL lU rU aU wU yL loL eL hiL BL KL yU loU eU hiU BU KU : ℝ}
    {σ τ : ℂ}
    (bank : Bool) (hwL : 0 < wL) (hguardL : lL < aL) (hmidL : aL+wL ≤ yC)
    (hwU : 0 < wU) (hguardU : lU < aU) (hmidU : aU+wU ≤ -yC)
    (hendL : yL+eL = yC) (hendU : yU-eU = yC)
    (hσ : ‖σ‖ = 1) (hτ : ‖τ‖ = 1) :
    let gL := joinedPhysical lL rL aL wL ρ bank χ xL
    let gU := fun y => joinedPhysical lU rU aU wU ρ bank (fun z => χ (-z)) xU (-y)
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
    let c := min (BL+1)⁻¹ (BU+1)⁻¹
    γL LL = γU LU ∧ 0 < c ∧
      (∀ s ∈ Icc 0 LL, ∀ t ∈ Icc 0 LU, c*((LL-s)+(LU-t)) ≤ ‖γU t-γL s‖) ∧
      ∃ T V : CauchyArcOp, ‖T‖ ≤ 1/(2*c) ∧ ‖V‖ ≤ 1/(2*c) ∧
        CauchyEndpointBlockRep (Icc 0 LL) (Icc 0 LU) γL γU wU' σ T ∧
        CauchyEndpointBlockRep (Icc 0 LU) (Icc 0 LL) γU γL wL' τ V := by
  intro gL gU HL HU vL vU LL LU γL γU wL' wU' c
  have hgL : gL yC = χ yC+sideSign bank*ρ :=
    joinedPhysical_eq_right (l := lL) (r := rL) (χ := χ) (x := xL) bank hwL hguardL hmidL
  have hgU : gU yC = χ yC+sideSign bank*ρ := by
    change joinedPhysical lU rU aU wU ρ bank (fun z => χ (-z)) xU (-yC) = _
    rw [joinedPhysical_eq_right bank hwU hguardU hmidU]
    simp only [neg_neg]
  have hLend : γL LL = graphPoint gL yC := by
    rw [show γL LL = d8GuardedGraphPoint gL 1 yL eL from HL.arclengthParam_endpoints.2]
    change graphPoint gL (yL+1*eL) = _
    rw [one_mul,hendL]
  have hUend : γU LU = graphPoint gU yC := by
    rw [show γU LU = d8GuardedGraphPoint gU (-1) yU eU from HU.arclengthParam_endpoints.2]
    change graphPoint gU (yU+(-1)*eU) = _
    rw [neg_one_mul,← sub_eq_add_neg,hendU]
  have hjoin : γL LL = γU LU := by
    rw [hLend,hUend]
    simp only [graphPoint,hgL,hgU]
  have hBL : 0 < BL+1 :=
    (by norm_num : (0:ℝ) < 1).trans_le
      ((HL.speed_lower 0 ⟨le_rfl,HL.ordered⟩).trans (HL.speed_upper 0 ⟨le_rfl,HL.ordered⟩))
  have hBU : 0 < BU+1 :=
    (by norm_num : (0:ℝ) < 1).trans_le
      ((HU.speed_lower 0 ⟨le_rfl,HU.ordered⟩).trans (HU.speed_upper 0 ⟨le_rfl,HU.ordered⟩))
  have hc : 0 < c := lt_min (inv_pos.mpr hBL) (inv_pos.mpr hBU)
  have hLrate (s : ℝ) (hs : s ∈ Icc 0 LL) :
      (BL+1)⁻¹*(LL-s) ≤ yC-(γL s).im := by
    let i := cauchyCurveArclengthInv vL 0 loL hiL s
    have hL : LL-s ≤ (BL+1)*(eL-i) := (HL.inverse_length_budgets hs).2
    have hI : (γL s).im = yL+i := by
      change (d8GuardedGraphPoint gL 1 yL i).im = _
      simp only [d8GuardedGraphPoint_im,one_mul]
    rw [hI,← hendL,show yL+eL-(yL+i) = eL-i by ring,← div_eq_inv_mul]
    exact (div_le_iff₀ hBL).2 (by simpa only [mul_comm] using hL)
  have hUrate (t : ℝ) (ht : t ∈ Icc 0 LU) :
      (BU+1)⁻¹*(LU-t) ≤ (γU t).im-yC := by
    let i := cauchyCurveArclengthInv vU 0 loU hiU t
    have hU : LU-t ≤ (BU+1)*(eU-i) := (HU.inverse_length_budgets ht).2
    have hI : (γU t).im = yU-i := by
      change (d8GuardedGraphPoint gU (-1) yU i).im = _
      simp only [d8GuardedGraphPoint_im,neg_one_mul,sub_eq_add_neg]
    rw [hI,← hendU,show yU-i-(yU-eU) = eU-i by ring,← div_eq_inv_mul]
    exact (div_le_iff₀ hBU).2 (by simpa only [mul_comm] using hU)
  have hgap (s : ℝ) (hs : s ∈ Icc 0 LL) (t : ℝ) (ht : t ∈ Icc 0 LU) :
      c*((LL-s)+(LU-t)) ≤ ‖γU t-γL s‖ := by
    calc
      _ = c*(LL-s)+c*(LU-t) := by ring
      _ ≤ (BL+1)⁻¹*(LL-s)+(BU+1)⁻¹*(LU-t) :=
        add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (sub_nonneg.mpr hs.2))
          (mul_le_mul_of_nonneg_right (min_le_right _ _) (sub_nonneg.mpr ht.2))
      _ ≤ (yC-(γL s).im)+((γU t).im-yC) := add_le_add (hLrate s hs) (hUrate t ht)
      _ = (γU t-γL s).im := by rw [Complex.sub_im]; ring
      _ ≤ _ := Complex.im_le_norm _
  have hsep (s : ℝ) (hs : s ∈ Icc 0 LL) (t : ℝ) (ht : t ∈ Icc 0 LU) :
      c*(s+t) ≤ ‖γL (cauchyEndpointFlip LL true s)-γU (cauchyEndpointFlip LU true t)‖ := by
    have hs' : LL-s ∈ Icc 0 LL := ⟨sub_nonneg.mpr hs.2,sub_le_self _ hs.1⟩
    have ht' : LU-t ∈ Icc 0 LU := ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
    have H := hgap (LL-s) hs' (LU-t) ht'
    change c*(s+t) ≤ ‖γL (LL-s)-γU (LU-t)‖
    rw [norm_sub_rev]
    simpa only [sub_sub_cancel] using H
  have hsep' (t : ℝ) (ht : t ∈ Icc 0 LU) (s : ℝ) (hs : s ∈ Icc 0 LL) :
      c*(t+s) ≤ ‖γU (cauchyEndpointFlip LU true t)-γL (cauchyEndpointFlip LL true s)‖ := by
    rw [norm_sub_rev,add_comm t s]
    exact hsep s hs t ht
  have hLF : CauchyFiniteArcData γL wL' LL :=
    (d8GuardedGraph_finiteArclength (η := 1) (Or.inl rfl) HL).1.toFiniteArcData
  have hUF : CauchyFiniteArcData γU wU' LU :=
    (d8GuardedGraph_finiteArclength (η := -1) (Or.inr rfl) HU).1.toFiniteArcData
  obtain ⟨T,hT,hTr⟩ := cauchyEndpointTouchingArcs hLF hUF true true hσ hc hsep
  obtain ⟨V,hV,hVr⟩ := cauchyEndpointTouchingArcs hUF hLF true true hτ hc hsep'
  exact ⟨hjoin,hc,hgap,T,V,hT,hV,hTr,hVr⟩

end
end Nuttall.DeficitI
