import Nuttall.DeficitICauchyJoinedGraphArclength
import Nuttall.DeficitICauchyLensEndpointBlock
import Mathlib.Analysis.Calculus.MeanValue

/-! Opposite joined banks across the actual central cut between the
two guarded halves. No common domain outside their central anchor
is used. -/

namespace Nuttall.DeficitI

open Complex Set
open Nuttall.DeficitI.LensHorizontalOverlap Nuttall.DeficitI.LensGlobalBlend

noncomputable section

private theorem d8JoinedGraph_anchor_re_le
    {g : ℝ → ℝ} {η y₀ lo a b hi M K t : ℝ}
    (H : CauchyRegularCurveData (d8GuardedGraphPoint g η y₀)
      (d8GuardedGraphVelocity g η y₀) (d8GuardedGraphAcceleration g η y₀)
      lo a b hi 1 K M) (ht : t ∈ Icc a b) :
    |(d8GuardedGraphPoint g η y₀ b).re-(d8GuardedGraphPoint g η y₀ t).re| ≤ M*(b-t) := by
  have hb : b ∈ Icc a b := ⟨H.ordered,le_rfl⟩
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx => (H.curve_deriv x (H.compact_subset hx)).hasDerivWithinAt)
    H.speed_upper (convex_Icc _ _) ht hb
  rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht.2)] at h
  have hRe : |(d8GuardedGraphPoint g η y₀ b).re-(d8GuardedGraphPoint g η y₀ t).re| ≤
      ‖d8GuardedGraphPoint g η y₀ b-d8GuardedGraphPoint g η y₀ t‖ := by
    simpa only [Complex.sub_re] using
      Complex.abs_re_le_norm (d8GuardedGraphPoint g η y₀ b-d8GuardedGraphPoint g η y₀ t)
  exact hRe.trans h

private theorem d8JoinedGraph_opposite_anchor_gap
    {p q a b : ℂ} {y₀ D ML MU : ℝ}
    (hp : p.im ≤ y₀) (hq : y₀ ≤ q.im) (hML : 0 ≤ ML) (hMU : 0 ≤ MU)
    (hAnchor : |b.re-a.re| = D)
    (hL : |a.re-p.re| ≤ ML*(y₀-p.im)) (hU : |b.re-q.re| ≤ MU*(q.im-y₀)) :
    D/(1+max ML MU) ≤ ‖q-p‖ := by
  let M := max ML MU
  have hM : 0 ≤ M := hML.trans (le_max_left _ _)
  have hD : 0 < 1+M := by positivity
  have hI : q.im-p.im ≤ ‖q-p‖ := by simpa only [Complex.sub_im] using Complex.im_le_norm (q-p)
  have hR : |q.re-p.re| ≤ ‖q-p‖ := by simpa only [Complex.sub_re] using Complex.abs_re_le_norm (q-p)
  have hL' : |p.re-a.re| ≤ M*(y₀-p.im) := by
    rw [abs_sub_comm]
    exact hL.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sub_nonneg.mpr hp))
  have hU' : |b.re-q.re| ≤ M*(q.im-y₀) :=
    hU.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sub_nonneg.mpr hq))
  apply (div_le_iff₀ hD).2
  calc
    _ = |b.re-a.re| := hAnchor.symm
    _ ≤ |b.re-q.re|+(|q.re-p.re|+|p.re-a.re|) := by
      rw [show b.re-a.re = (b.re-q.re)+((q.re-p.re)+(p.re-a.re)) by ring]
      exact (abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))
    _ ≤ M*(q.im-y₀)+(‖q-p‖+M*(y₀-p.im)) := add_le_add hU' (add_le_add hR hL')
    _ = ‖q-p‖+M*(q.im-p.im) := by ring
    _ ≤ ‖q-p‖+M*‖q-p‖ := add_le_add le_rfl (mul_le_mul_of_nonneg_left hI hM)
    _ = _ := by ring

/-- Two distinct actual guarded half graphs, on opposite banks of one
central height. Each guard reaches its physical central translate at
that height. One-sided horizontal motion is controlled by the true
speed bounds of each physical half, regardless of any lack of overlap. -/
theorem d8JoinedPhysical_oppositeBank_central_crossOperators
    {χ xL xU : ℝ → ℝ}
    {ρ yC lL rL aL wL lU rU aU wU yL loL eL hiL BL KL yU loU eU hiU BU KU : ℝ}
    {σ τ : ℂ}
    (bank : Bool) (hρ : 0 < ρ)
    (hwL : 0 < wL) (hguardL : lL < aL) (hmidL : aL+wL ≤ yC)
    (hwU : 0 < wU) (hguardU : lU < aU) (hmidU : aU+wU ≤ -yC)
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
    let δ := (2*ρ)/(1+max (BL+1) (BU+1))
    let cap := √(LL*LU)/(2*Real.pi*δ)
    ∃ T V : CauchyArcOp, ‖T‖ ≤ cap ∧ ‖V‖ ≤ cap ∧
      CauchyEndpointBlockRep (Icc 0 LL) (Icc 0 LU) γL γU wU' σ T ∧
      CauchyEndpointBlockRep (Icc 0 LU) (Icc 0 LL) γU γL wL' τ V := by
  intro gL gU HL HU vL vU LL LU γL γU wL' wU' δ cap
  have hBL : 0 ≤ BL+1 := zero_le_one.trans
    ((HL.speed_lower 0 ⟨le_rfl,HL.ordered⟩).trans (HL.speed_upper 0 ⟨le_rfl,HL.ordered⟩))
  have hBU : 0 ≤ BU+1 := zero_le_one.trans
    ((HU.speed_lower 0 ⟨le_rfl,HU.ordered⟩).trans (HU.speed_upper 0 ⟨le_rfl,HU.ordered⟩))
  have hδ : 0 < δ := by
    dsimp only [δ]
    have hM : 0 ≤ max (BL+1) (BU+1) := hBL.trans (le_max_left _ _)
    positivity
  have hLfin : CauchyFiniteArcData γL wL' LL :=
    (d8GuardedGraph_finiteArclength (η := 1) (Or.inl rfl) HL).1.toFiniteArcData
  have hUfin : CauchyFiniteArcData γU wU' LU :=
    (d8GuardedGraph_finiteArclength (η := -1) (Or.inr rfl) HU).1.toFiniteArcData
  have hgL : gL yC = χ yC+sideSign bank*ρ :=
    joinedPhysical_eq_right (l := lL) (r := rL) (χ := χ) (x := xL) bank hwL hguardL hmidL
  have hgU : gU yC = χ yC+sideSign (!bank)*ρ := by
    change joinedPhysical lU rU aU wU ρ (!bank) (fun z => χ (-z)) xU (-yC) = _
    rw [joinedPhysical_eq_right (!bank) hwU hguardU hmidU]
    simp only [neg_neg]
  let a₀ := graphPoint gL yC
  let b₀ := graphPoint gU yC
  have hAnch : |b₀.re-a₀.re| = 2*ρ := by
    have H : gU yC-gL yC = if bank then -(2*ρ) else 2*ρ := by
      rw [hgU,hgL]
      cases bank <;> simp [sideSign] <;> ring
    have hLRe : a₀.re = gL yC := by simp [a₀,graphPoint,Complex.mul_re]
    have hURe : b₀.re = gU yC := by simp [b₀,graphPoint,Complex.mul_re]
    rw [hLRe,hURe,H]
    cases bank <;> simp [abs_of_nonneg (by positivity : 0 ≤ 2*ρ)]
  have hLend : d8GuardedGraphPoint gL 1 yL eL = a₀ := by
    change graphPoint gL (yL+1*eL) = graphPoint gL yC
    rw [one_mul,hendL]
  have hUend : d8GuardedGraphPoint gU (-1) yU eU = b₀ := by
    change graphPoint gU (yU+(-1)*eU) = graphPoint gU yC
    rw [neg_one_mul,← sub_eq_add_neg,hendU]
  have hsep (s : ℝ) (hs : s ∈ Icc 0 LL) (t : ℝ) (ht : t ∈ Icc 0 LU) :
      δ ≤ ‖γL s-γU t‖ := by
    let i := cauchyCurveArclengthInv vL 0 loL hiL s
    let j := cauchyCurveArclengthInv vU 0 loU hiU t
    have hi : i ∈ Icc 0 eL := HL.inverse_mem hs
    have hj : j ∈ Icc 0 eU := HU.inverse_mem ht
    have hLi : (γL s).im = yL+i := by
      change (d8GuardedGraphPoint gL 1 yL i).im = _
      simp only [d8GuardedGraphPoint_im,one_mul]
    have hUi : (γU t).im = yU-j := by
      change (d8GuardedGraphPoint gU (-1) yU j).im = _
      simp only [d8GuardedGraphPoint_im,neg_one_mul,sub_eq_add_neg]
    have hLd : yC-(γL s).im = eL-i := by rw [hLi,← hendL]; ring
    have hUd : (γU t).im-yC = eU-j := by rw [hUi,← hendU]; ring
    have hLp : (γL s).im ≤ yC :=
      sub_nonneg.mp (by rw [hLd]; exact sub_nonneg.mpr hi.2)
    have hUp : yC ≤ (γU t).im :=
      sub_nonneg.mp (by rw [hUd]; exact sub_nonneg.mpr hj.2)
    have hLm : |a₀.re-(γL s).re| ≤ (BL+1)*(yC-(γL s).im) := by
      have H := d8JoinedGraph_anchor_re_le HL hi
      change |(d8GuardedGraphPoint gL 1 yL eL).re-(γL s).re| ≤ _ at H
      rw [hLend] at H
      rwa [hLd]
    have hUm : |b₀.re-(γU t).re| ≤ (BU+1)*((γU t).im-yC) := by
      have H := d8JoinedGraph_anchor_re_le HU hj
      change |(d8GuardedGraphPoint gU (-1) yU eU).re-(γU t).re| ≤ _ at H
      rw [hUend] at H
      rwa [hUd]
    rw [norm_sub_rev]
    exact d8JoinedGraph_opposite_anchor_gap hLp hUp hBL hBU hAnch hLm hUm
  exact cauchyEndpointSeparatedArcs_both hLfin hUfin hσ hτ hδ hsep

end
end Nuttall.DeficitI
