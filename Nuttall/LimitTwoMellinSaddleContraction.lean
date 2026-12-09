import Nuttall.LimitTwoMellinPhase
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Calculus.MeanValue

/-! Quantitative analytic saddle stabilization by a contraction on a
closed disk. This is about a zero of the phase derivative, not yet
an asymptotic statement about the contour integral. -/
namespace Nuttall.LimitTwo

open Complex Filter Set Metric Function

/-- A near-constant nonzero derivative and small center residual
give one and only one zero on the disk, with explicit displacement. -/
theorem exists_unique_zero_on_closedBall_of_div_deriv_close
    {f f' : ℂ → ℂ} {w d : ℂ} (hd : d ≠ 0) {R : ℝ} (hR : 0 < R)
    (hDiff : ∀ z ∈ closedBall w R, HasDerivAt f (f' z) z)
    (hPert : ∀ z ∈ closedBall w R, ‖1-f' z/d‖ ≤ 1/2)
    (hRes : ‖f w/d‖ ≤ R/2) :
    ∃ z : ℂ, z ∈ closedBall w R ∧ f z = 0 ∧ ‖z-w‖ ≤ 2*‖f w/d‖ ∧
      ∀ y ∈ closedBall w R, f y=0 → y=z := by
  let S := closedBall w R
  let g (z : ℂ) := z-f z/d
  have hG (z : ℂ) (hz : z ∈ S) : HasDerivAt g (1-f' z/d) z :=
    (hasDerivAt_id z).sub ((hDiff z hz).div_const d)
  have hLip (x y : ℂ) (hx : x ∈ S) (hy : y ∈ S) :
      ‖g y-g x‖ ≤ (1/2)*‖y-x‖ :=
    (convex_closedBall w R).norm_image_sub_le_of_norm_deriv_le
      (fun z hz => (hG z hz).differentiableAt)
      (fun z hz => by rw [(hG z hz).deriv]; exact hPert z hz) hx hy
  have hW : w ∈ S := mem_closedBall_self hR.le
  have hGw : ‖g w-w‖=‖f w/d‖ := by
    unfold g
    rw [show w-f w/d-w=-(f w/d) by ring,norm_neg]
  have hMap : MapsTo g S S := by
    intro z hz
    change dist (g z) w ≤ R
    rw [dist_eq_norm]
    have hZ : ‖z-w‖ ≤ R := by simpa only [S,mem_closedBall,dist_eq_norm] using hz
    calc
      _ ≤ ‖g z-g w‖+‖g w-w‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ (1/2)*‖z-w‖+‖f w/d‖ := add_le_add (hLip w z hW hz) hGw.le
      _ ≤ R := by linarith only [hZ,hRes]
  let G : S → S := hMap.restrict g S S
  have hCon : ContractingWith (1/2:NNReal) G := by
    refine ⟨by norm_num,lipschitzWith_iff_dist_le_mul.mpr ?_⟩
    intro x y
    change dist (g x) (g y) ≤ ((1/2:NNReal):ℝ)*dist (x:ℂ) (y:ℂ)
    simpa only [dist_eq_norm,NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat] using hLip y x y.2 x.2
  letI : IsClosed S := isClosed_closedBall
  letI : Nonempty S := ⟨⟨w,hW⟩⟩
  let p : S := hCon.fixedPoint G
  have hp := hCon.fixedPoint_isFixedPt (f:=G)
  change G p=p at hp
  have hpF : f (p:ℂ)=0 := by
    have E : (p:ℂ)-f p/d=p := congrArg Subtype.val hp
    have E' : f p/d=0 := by linear_combination -E
    exact (div_eq_zero_iff.mp E').resolve_right hd
  refine ⟨p,p.2,hpF,?_,?_⟩
  · have H := hCon.dist_fixedPoint_le ⟨w,hW⟩
    change dist w (p:ℂ) ≤ dist w (g w)/(1-((1/2:NNReal):ℝ)) at H
    rw [dist_comm w (p:ℂ),dist_comm w (g w),dist_eq_norm,dist_eq_norm,hGw] at H
    norm_num at H
    rw [norm_div]
    linarith only [H]
  · intro y hy hFy
    let Y : S := ⟨y,hy⟩
    have HY : IsFixedPt G Y := by
      apply Subtype.ext
      change y-f y/d=y
      rw [hFy,zero_div,sub_zero]
    exact congrArg Subtype.val (hCon.fixedPoint_unique HY)

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.exists_unique_zero_on_closedBall_of_div_deriv_close
