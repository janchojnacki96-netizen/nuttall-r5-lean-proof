import Nuttall.DeficitICauchyCommonTipRow

/-! Sector-uniform bound uses only the two outer endpoint logs and
bounded divided differences. No distance from the internal join or
from either bank enters the constant. -/
namespace Nuttall.DeficitI
open Complex Set MeasureTheory
open Nuttall.DeficitI.TruncatedDeformation
open scoped Interval
noncomputable section

theorem commonTip_weighted_graph_row_bound
    {a c b M₁ M₂ G B : ℝ} {X Y J K : ℝ → ℝ} {w : ℂ} {F : ℂ → ℂ}
    (hac : a ≤ c) (hcb : c ≤ b) (hjoin : X c = Y c)
    (hX : ContinuousOn X (Icc a c)) (hY : ContinuousOn Y (Icc c b))
    (hDX : ∀ t ∈ Ioo a c, HasDerivAt X (J t) t)
    (hDY : ∀ t ∈ Ioo c b, HasDerivAt Y (K t) t)
    (hJ : IntervalIntegrable (fun t => (J t:ℂ)+I) volume a c)
    (hK : IntervalIntegrable (fun t => (K t:ℂ)+I) volume c b)
    (hXoff : w.im ∈ Icc a c → X w.im ≠ w.re)
    (hYoff : w.im ∈ Icc c b → Y w.im ≠ w.re)
    (hCX : ContinuousOn (fun t => dslope F w (cartPoint (X t) t)) (Icc a c))
    (hCY : ContinuousOn (fun t => dslope F w (cartPoint (Y t) t)) (Icc c b))
    (hM₁ : ∀ t ∈ uIoc a c, ‖((J t:ℂ)+I)*dslope F w (cartPoint (X t) t)‖ ≤ M₁)
    (hM₂ : ∀ t ∈ uIoc c b, ‖((K t:ℂ)+I)*dslope F w (cartPoint (Y t) t)‖ ≤ M₂)
    (hF : ‖F w‖ ≤ G)
    (hLogs : ∀ σ : ℂ, σ = 1 ∨ σ = -1 →
      ‖log (σ*(cartPoint (X a) a-w))‖ + ‖log (σ*(cartPoint (Y b) b-w))‖ ≤ B) :
    ‖(∫ t in a..c, ((J t:ℂ)+I)*(F (cartPoint (X t) t)/(cartPoint (X t) t-w))) +
       (∫ t in c..b, ((K t:ℂ)+I)*(F (cartPoint (Y t) t)/(cartPoint (Y t) t-w)))‖ ≤
      M₁*(c-a)+M₂*(b-c)+G*B := by
  obtain ⟨σ,hσ,H⟩ := commonTip_weighted_graph_row hac hcb hjoin hX hY hDX hDY hJ hK
    hXoff hYoff hCX hCY
  have h₁ := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := c) hM₁
  have h₂ := intervalIntegral.norm_integral_le_of_norm_le_const (a := c) (b := b) hM₂
  rw [abs_of_nonneg (sub_nonneg.mpr hac)] at h₁
  rw [abs_of_nonneg (sub_nonneg.mpr hcb)] at h₂
  have hB : 0 ≤ B := (add_nonneg (norm_nonneg _) (norm_nonneg _)).trans (hLogs σ hσ)
  rw [H]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h₁ h₂)) ?_)
  rw [norm_mul]
  exact mul_le_mul hF
    ((norm_sub_le _ _).trans ((le_of_eq (add_comm _ _)).trans (hLogs σ hσ))) (norm_nonneg _) hB

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.commonTip_weighted_graph_row_bound
