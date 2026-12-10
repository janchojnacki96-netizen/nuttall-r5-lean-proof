import Nuttall.DeficitICauchyGraphWeightedResidue
import Nuttall.DeficitITruncatedDeformation

/-! The physical source turns from K into the vertical tail at the
same tip, without changing its analytic density or upward orientation.
One sign of the logarithm works on both height graphs. -/
namespace Nuttall.DeficitI
open Complex Set MeasureTheory
open Nuttall.DeficitI.TruncatedDeformation
open scoped Interval
noncomputable section

/-- No slope matching is needed. There is only one target height; at
that height the two graphs either have one active branch, or agree. -/
theorem commonTip_graphs_signed_slit
    {a c b : ℝ} {X Y : ℝ → ℝ} {w : ℂ}
    (hjoin : X c = Y c)
    (hX : w.im ∈ Icc a c → X w.im ≠ w.re)
    (hY : w.im ∈ Icc c b → Y w.im ≠ w.re) :
    ∃ σ : ℂ, (σ = 1 ∨ σ = -1) ∧
      (∀ t ∈ Icc a c, σ*(cartPoint (X t) t-w) ∈ slitPlane) ∧
      (∀ t ∈ Icc c b, σ*(cartPoint (Y t) t-w) ∈ slitPlane) := by
  let x := if w.im ≤ c then X w.im else Y w.im
  have hxX (hx : w.im ∈ Icc a c) : x = X w.im := ite_eq_left hx.2
  have hxY (hy : w.im ∈ Icc c b) : x = Y w.im := by
    by_cases h : w.im ≤ c
    · have e : w.im = c := le_antisymm h hy.1
      simpa only [x,e,le_refl,ite_true] using hjoin
    · exact ite_eq_right h
  have hSlit (B : ℝ → ℝ) (lo hi : ℝ)
      (hx : w.im ∈ Icc lo hi → x = B w.im)
      (hn : w.im ∈ Icc lo hi → B w.im ≠ w.re)
      (σ : ℂ) (hσ : σ = 1 ∨ σ = -1)
      (hpos : w.re < x → σ = 1) (hneg : x < w.re → σ = -1) :
      ∀ t ∈ Icc lo hi, σ*(cartPoint (B t) t-w) ∈ slitPlane := by
    intro t ht
    by_cases hh : t = w.im
    · subst t
      rcases lt_or_gt_of_ne (hn ht) with h|h
      · left
        have hs := hneg (by simpa only [hx ht] using h)
        simpa only [hs,neg_one_mul,Complex.neg_re,Complex.sub_re,cartPoint_re] using neg_pos.mpr (sub_neg.mpr h)
      · left
        have hs := hpos (by simpa only [hx ht] using h)
        simpa only [hs,one_mul,Complex.sub_re,cartPoint_re] using sub_pos.mpr h
    · right
      rcases hσ with hs|hs
      · simpa only [hs,one_mul,Complex.sub_im,cartPoint_im] using sub_ne_zero.mpr hh
      · simpa only [hs,neg_one_mul,Complex.neg_im,Complex.sub_im,cartPoint_im] using
          neg_ne_zero.mpr (sub_ne_zero.mpr hh)
  by_cases hx : w.re < x
  · refine ⟨1,Or.inl rfl,?_,?_⟩
    · exact hSlit X a c hxX hX 1 (Or.inl rfl) (fun _ => rfl)
        (fun h => False.elim ((not_lt_of_ge hx.le) h))
    · exact hSlit Y c b hxY hY 1 (Or.inl rfl) (fun _ => rfl)
        (fun h => False.elim ((not_lt_of_ge hx.le) h))
  · refine ⟨-1,Or.inr rfl,?_,?_⟩
    · exact hSlit X a c hxX hX (-1) (Or.inr rfl) (fun h => False.elim (hx h)) (fun _ => rfl)
    · exact hSlit Y c b hxY hY (-1) (Or.inr rfl) (fun h => False.elim (hx h)) (fun _ => rfl)

/-- A single piece only uses an integrable tangent and interior
derivatives, so it does not require any derivative through the join. -/
private theorem commonTip_weighted_log_piece
    {a b : ℝ} {Z J : ℝ → ℂ} {w σ : ℂ} {F : ℂ → ℂ}
    (hab : a ≤ b) (hσ : σ = 1 ∨ σ = -1)
    (hZ : ContinuousOn Z (Icc a b))
    (hD : ∀ t ∈ Ioo a b, HasDerivAt Z (J t) t)
    (hJ : IntervalIntegrable J volume a b)
    (hS : ∀ t ∈ Icc a b, σ*(Z t-w) ∈ slitPlane)
    (hC : ContinuousOn (fun t => dslope F w (Z t)) (Icc a b)) :
    (∫ t in a..b, J t*(F (Z t)/(Z t-w))) =
      (∫ t in a..b, J t*dslope F w (Z t)) +
        F w*(log (σ*(Z b-w))-log (σ*(Z a-w))) := by
  have hn (t : ℝ) (ht : t ∈ Icc a b) : Z t-w ≠ 0 := by
    intro he
    simpa [he,slitPlane] using hS t ht
  have hi : IntervalIntegrable (fun t => J t*dslope F w (Z t)) volume a b :=
    hJ.mul_continuousOn (by simpa only [uIcc_of_le hab] using hC)
  have hj : IntervalIntegrable (fun t => J t*(Z t-w)⁻¹) volume a b := by
    apply hJ.mul_continuousOn
    rw [uIcc_of_le hab]
    exact (hZ.sub continuousOn_const).inv₀ hn
  have hQ : ContinuousOn (fun t => σ*(Z t-w)) (Icc a b) :=
    continuousOn_const.mul (hZ.sub continuousOn_const)
  have hlog₀ : ContinuousOn log slitPlane :=
    fun z hz => (Complex.hasDerivAt_log hz).continuousAt.continuousWithinAt
  have hlog : ContinuousOn (fun t => log (σ*(Z t-w))) (Icc a b) :=
    hlog₀.comp hQ hS
  have hInv : (∫ t in a..b, J t*(Z t-w)⁻¹) =
      log (σ*(Z b-w))-log (σ*(Z a-w)) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hlog _ hj
    intro t ht
    have H := (Complex.hasDerivAt_log (hS t (Ioo_subset_Icc_self ht))).comp t
      (((hD t ht).sub_const w).const_mul σ)
    have he : (σ*(Z t-w))⁻¹*(σ*J t) = J t*(Z t-w)⁻¹ := by
      rcases hσ with rfl|rfl
      · simpa only [one_mul] using mul_comm ((Z t-w)⁻¹) (J t)
      · simpa only [neg_one_mul,inv_neg,neg_mul_neg] using mul_comm ((Z t-w)⁻¹) (J t)
    rw [he] at H
    exact H
  have he (t : ℝ) (ht : t ∈ uIcc a b) :
      J t*(F (Z t)/(Z t-w)) =
        J t*dslope F w (Z t) + F w*(J t*(Z t-w)⁻¹) := by
    have hne := sub_ne_zero.mp (hn t (by simpa only [uIcc_of_le hab] using ht))
    rw [dslope_of_ne _ hne,slope_def_field]
    simp only [div_eq_mul_inv]
    ring
  rw [intervalIntegral.integral_congr he,intervalIntegral.integral_add hi (hj.const_mul _),
    intervalIntegral.integral_const_mul,hInv]

/-- The weighted source moment on two joined upward pieces has exactly
one finite log difference. There is no term at the common tip. -/
theorem commonTip_weighted_graph_row
    {a c b : ℝ} {X Y J K : ℝ → ℝ} {w : ℂ} {F : ℂ → ℂ}
    (hac : a ≤ c) (hcb : c ≤ b) (hjoin : X c = Y c)
    (hX : ContinuousOn X (Icc a c)) (hY : ContinuousOn Y (Icc c b))
    (hDX : ∀ t ∈ Ioo a c, HasDerivAt X (J t) t)
    (hDY : ∀ t ∈ Ioo c b, HasDerivAt Y (K t) t)
    (hJ : IntervalIntegrable (fun t => (J t:ℂ)+I) volume a c)
    (hK : IntervalIntegrable (fun t => (K t:ℂ)+I) volume c b)
    (hXoff : w.im ∈ Icc a c → X w.im ≠ w.re)
    (hYoff : w.im ∈ Icc c b → Y w.im ≠ w.re)
    (hCX : ContinuousOn (fun t => dslope F w (cartPoint (X t) t)) (Icc a c))
    (hCY : ContinuousOn (fun t => dslope F w (cartPoint (Y t) t)) (Icc c b)) :
    ∃ σ : ℂ, (σ = 1 ∨ σ = -1) ∧
      (∫ t in a..c, ((J t:ℂ)+I)*(F (cartPoint (X t) t)/(cartPoint (X t) t-w))) +
       (∫ t in c..b, ((K t:ℂ)+I)*(F (cartPoint (Y t) t)/(cartPoint (Y t) t-w))) =
        ((∫ t in a..c, ((J t:ℂ)+I)*dslope F w (cartPoint (X t) t)) +
         (∫ t in c..b, ((K t:ℂ)+I)*dslope F w (cartPoint (Y t) t))) +
          F w*(log (σ*(cartPoint (Y b) b-w))-log (σ*(cartPoint (X a) a-w))) := by
  obtain ⟨σ,hσ,hSX,hSY⟩ := commonTip_graphs_signed_slit hjoin hXoff hYoff
  have hCont {g : ℝ → ℝ} {lo hi : ℝ} (hg : ContinuousOn g (Icc lo hi)) :
      ContinuousOn (fun t => cartPoint (g t) t) (Icc lo hi) := by
    unfold cartPoint
    exact (Complex.continuous_ofReal.comp_continuousOn hg).add
      (continuousOn_const.mul Complex.continuous_ofReal.continuousOn)
  have h₁ := commonTip_weighted_log_piece hac hσ (hCont hX)
    (fun t ht => graph_hasDerivAt (χ := X) (hDX t ht)) hJ hSX hCX
  have h₂ := commonTip_weighted_log_piece hcb hσ (hCont hY)
    (fun t ht => graph_hasDerivAt (χ := Y) (hDY t ht)) hK hSY hCY
  refine ⟨σ,hσ,?_⟩
  rw [h₁,h₂,hjoin]
  ring

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.commonTip_graphs_signed_slit
#print axioms Nuttall.DeficitI.commonTip_weighted_graph_row
