import Nuttall.DeficitICauchyCommonAxisFixedWidth
import Nuttall.DeficitICauchyActualNativeRadialCellLength
import Nuttall.DeficitICauchyActualNativeRefinementConstructors

/-! Common quantitative radius and true local lengths for the
actual directed contour. A single stricter radius chosen from fixed
chart data meets every certified pair-family clearance at once.
No matrix norm is inferred from this scalar information. -/

open Set
open Nuttall.DeficitI.LensCommonCollar

noncomputable section

namespace Nuttall.DeficitI

def d8OperatorRhoMax (q : Scales) : ℝ :=
  min q.ρmax (min ((q.my*q.t₀)/(2+2*q.V*q.C₁))
    (min (q.V*(q.S-q.upper)) (3*d8AxisFixedWidth q)))

theorem d8OperatorRhoMax_pos (q : Scales) : 0 < d8OperatorRhoMax q := by
  have hS : 0 < q.S-q.upper := by unfold Scales.upper; linarith only [q.t₁_lt_S]
  have hD : 0 < 2+2*q.V*q.C₁ := add_pos_of_pos_of_nonneg (by norm_num)
    (mul_nonneg (mul_nonneg (by norm_num) q.V_pos.le) q.C₁_nonneg)
  unfold d8OperatorRhoMax
  exact lt_min q.ρmax_pos (lt_min (div_pos (mul_pos q.my_pos q.t₀_pos) hD)
    (lt_min (mul_pos q.V_pos hS) (mul_pos (by norm_num) (d8AxisFixedWidth_admissible q).1)))

theorem d8OperatorRhoMax_allClearances (q : Scales) {ρ : ℝ}
    (h : ρ ∈ Ioc 0 (d8OperatorRhoMax q)) :
    ρ ∈ Ioc 0 q.ρmax ∧
    2*ρ ≤ q.my*q.t₀ ∧
    q.V*(2*(q.C₁*ρ))+ρ ≤ q.my*q.t₀ ∧
    ρ < q.my*q.t₀ ∧ q.V*(2*(q.C₁*ρ)) < q.my*q.t₀ ∧
    ρ ≤ q.V*(q.S-q.upper) ∧ ρ ≤ 2*q.V*(q.S-q.upper) ∧
    ρ ≤ 3*d8AxisFixedWidth q := by
  have hR : ρ ≤ q.ρmax := h.2.trans (min_le_left _ _)
  have hTail : ρ ≤ min ((q.my*q.t₀)/(2+2*q.V*q.C₁))
      (min (q.V*(q.S-q.upper)) (3*d8AxisFixedWidth q)) :=
    h.2.trans (min_le_right _ _)
  have hδ := hTail.trans (min_le_left _ _)
  have hDeep := hTail.trans (min_le_right _ _)
  have hOpp : ρ ≤ q.V*(q.S-q.upper) := hDeep.trans (min_le_left _ _)
  have hWidth : ρ ≤ 3*d8AxisFixedWidth q := hDeep.trans (min_le_right _ _)
  have hNonneg : 0 ≤ 2*q.V*q.C₁ := mul_nonneg (mul_nonneg (by norm_num) q.V_pos.le) q.C₁_nonneg
  have hD : 0 < 2+2*q.V*q.C₁ := add_pos_of_pos_of_nonneg (by norm_num) hNonneg
  have hδ' := (le_div_iff₀ hD).1 hδ
  have hPos : 0 ≤ q.V*(2*(q.C₁*ρ)) :=
    mul_nonneg q.V_pos.le (mul_nonneg (by norm_num) (mul_nonneg q.C₁_nonneg h.1.le))
  have hMaster : 2*ρ+q.V*(2*(q.C₁*ρ)) ≤ q.my*q.t₀ := by
    calc
      _ = ρ*(2+2*q.V*q.C₁) := by ring
      _ ≤ _ := hδ'
  exact ⟨⟨h.1,hR⟩,by linarith only [hMaster,hPos],by linarith only [hMaster,h.1],
    by linarith only [hMaster,h.1,hPos],by linarith only [hMaster,h.1],hOpp,
    by linarith only [hOpp,h.1],hWidth⟩

theorem CauchyPhysicalNativeArcRefinement.LiteralParent.radialLength_le
    {A : CauchyAnalyticSource} {W : CauchyPhysicalNativeArcRefinement A}
    {γ v : ℝ → ℂ} {L dlo dhi K ρ C₁ : ℝ}
    (H : W.LiteralParent γ v (d8LensSubdivisionCurvature dlo dhi K ρ C₁) L)
    (i : Fin W.cells.count)
    (hdlo : 0 < dlo) (hdhi : 0 < dhi) (hK : 0 ≤ K) (hρ : 0 < ρ) (hC : 0 < C₁) :
    W.length ≤ max 1 (d8LensNativeCellInverseScale dlo dhi C₁)⁻¹ *ρ := by
  let k := d8LensNativeCellInverseScale dlo dhi C₁
  let α := d8LensSubdivisionCurvature dlo dhi K ρ C₁
  have hk : 0 < k := d8LensNativeCellInverseScale_pos hdlo hdhi hC
  have hα : k ≤ α*ρ :=
    d8LensNativeCellInverseScale_le_curvature_mul_radius hdlo hdhi hK hρ hC
  have hArc := (H.cell i).shortData
  have hL : W.length ≤ ρ/k := by
    apply (le_div_iff₀ hk).2
    calc
      _ ≤ W.length*(α*ρ) := mul_le_mul_of_nonneg_left hα hArc.length_nonneg
      _ = (α*W.length)*ρ := by ring
      _ ≤ 1*ρ := mul_le_mul_of_nonneg_right hArc.short hρ.le
      _ = ρ := one_mul _
  calc
    _ ≤ ρ/k := hL
    _ = k⁻¹*ρ := div_eq_inv_mul _ _
    _ ≤ max 1 k⁻¹*ρ := mul_le_mul_of_nonneg_right (le_max_right _ _) hρ.le

end Nuttall.DeficitI
