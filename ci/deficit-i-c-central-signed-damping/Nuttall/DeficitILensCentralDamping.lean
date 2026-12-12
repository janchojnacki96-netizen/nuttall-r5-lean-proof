import Nuttall.DeficitIRightStripGlobalGraphRegular
import Nuttall.DeficitICurvedCauchyDeformation

/-! Uniform signed real-phase damping in a horizontal neighborhood of
the actual compact central graph. The complex phase uses the physical
curved root. No endpoint statement, lens jump, or support coverage is
encoded in the compact-graph theorem. -/
namespace Nuttall.DeficitI.LensCentralDamping

open Complex Set
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.BranchCompatibility
open Nuttall.DeficitI.PhaseGraphSlope
open Nuttall.DeficitI.LowerEndpointGraph
open Nuttall.DeficitI.EndpointNegativeRay
open Nuttall.DeficitI.RightStripPhase
open Nuttall.DeficitI.RightStripBoundary
open Nuttall.DeficitI.RightStripGlobalGraph
open Nuttall.DeficitI.RightStripGlobalGraphEnds
open Nuttall.DeficitI.CurvedQuarterRoot
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.CurvedCauchyDeformation

noncomputable section

/-- The difference of the two local G values using the physical curved
root. Only the real part of this quantity is used here. -/
def centralCurvedPhase (a b u h R lam ε : ℝ) (χ : ℝ → ℝ) (w : ℂ) : ℂ :=
  phaseWithRoot a u h R lam ε w (curvedRoot a b χ w)

def centralFloor (s X B : ℝ) : ℝ :=
  (s/2)*((2/B)*((s/2)/((X+1)^2+B^2)))

theorem centralFloor_pos {s X B : ℝ} (hs : 0<s) (hB : 0<B) :
    0<centralFloor s X B := by
  unfold centralFloor
  exact mul_pos (half_pos hs)
    (mul_pos (div_pos (by norm_num) hB)
      (div_pos (half_pos hs) (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hB))))

private theorem central_real_of_stripRoot {a b u h R lam ε x y : ℝ}
    (hy : y∈Ioo (-b) b) :
    (phaseWithRoot a u h R lam ε (cartPoint x y) (stripRoot a b (cartPoint x y))).re =
      boundaryRePhase a b u h R lam ε x y := by
  have hyw : (cartPoint x y).im∈Ioo (-b) b := by simpa [cartPoint_im] using hy
  have h₁ : phaseWithRoot a u h R lam ε (cartPoint x y) (stripRoot a b (cartPoint x y)) =
      rightLocalPhase a b u h R lam ε (cartPoint x y) := by
    simp only [phaseWithRoot,rootSheet,rightLocalPhase,sub_eq_add_neg]
  rw [h₁,boundaryRePhase,closedRightStripPhase_eq hyw]
  exact (rightStripPhase_re_eq_local a b u h R lam ε (cartPoint x y)).symm

set_option maxHeartbeats 1400000 in
/-- Physical signed horizontal clearance from the exact central zero.
Its radius is chosen after the compact central graph, never at a tip. -/
theorem exists_uniform_central_lens_clearance {C E δ X : ℝ}
    (hδ : 0<δ) (hE : 0≤E) (hX : RightAnchor C E X) :
    ∃ s>0, ∀ j∈centralParameterDomain C E δ, ∀ v : ℝ,
      v≠0 → |v|≤s/2 →
      let p := j.1
      let y := setHeight j
      let x := centralGraphCoordinate X j
      let χ := closedZeroCoordinate (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) X
      centralFloor s X (endpointRMax C)*|v|≤
        (centralCurvedPhase (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) χ (cartPoint (x+v) y)).re := by
  obtain ⟨t,ht,hsep⟩ := centralGraph_uniform_separation hδ hE hX
  let s := min t 1
  have hs : 0<s := lt_min ht zero_lt_one
  have hs₁ : s≤1 := min_le_right _ _
  refine ⟨s,hs,?_⟩
  intro j hj v hv hvb p y x χ
  let B := endpointRMax C
  have hB : 0<B := endpointRMax_pos C
  have hj' := centralParameterDomain_subset hδ hj
  obtain ⟨pd,_,hbB,hRB⟩ := saddleParamDomain_inputs hE hj.1
  have hy : y∈Ioo (-(p 1)) (p 1) := by
    exact ⟨by simpa only [y,p,setHeight,mul_neg,mul_one] using
                mul_lt_mul_of_pos_left hj'.2.1 pd.b_pos,
           by simpa only [y,p,setHeight,mul_one] using
                mul_lt_mul_of_pos_left hj'.2.2 pd.b_pos⟩
  have hxG : s≤x-p 0 := (min_le_left _ _).trans (hsep j hj).1
  have hspec := centralGraphCoordinate_spec hE hX hj'
  have hxU : x≤X := hspec.1.2.le
  have hχ : χ y=x := closedZeroCoordinate_eq_normalized (X:=X) hE hj'
  let f := fun z : ℝ => boundaryRePhase (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) z y
  have hf₀ : f x=0 := hspec.2
  let I := Icc (x-s/2) (x+s/2)
  have hxa (z : ℝ) (hz : z∈I) : p 0<z := by linarith only [hz.1,hxG,hs]
  have hder (z : ℝ) (hz : z∈I) :
      HasDerivAt f (closedStripRoot (p 0) (p 1) (cartPoint z y)*
        phaseM (p 2) (p 3) (p 4) (p 6) (cartPoint z y)).re z :=
    boundaryRePhase_hasDerivAt_horizontal pd (hxa z hz) ⟨hy.1.le,hy.2.le⟩
  have hL : ∀ z∈I, centralFloor s X B≤(closedStripRoot (p 0) (p 1) (cartPoint z y)*
        phaseM (p 2) (p 3) (p 4) (p 6) (cartPoint z y)).re := by
    intro z hz
    let w := cartPoint z y
    let T := closedStripRoot (p 0) (p 1) w
    let M := phaseM (p 2) (p 3) (p 4) (p 6) w
    let U := (X+1)^2+B^2
    have hza : s/2≤z-p 0 := by linarith only [hz.1,hxG]
    have hzpos : 0<z := pd.a_nonneg.trans_lt (hxa z hz)
    have hzz : z≤X+1 := by linarith only [hz.2,hxU,hs₁]
    have hyB : |y|≤B := abs_le.mpr ⟨by linarith only [hy.1,hbB],hy.2.le.trans hbB⟩
    have hwpos : 0<w.re := by simpa only [w,cartPoint_re] using hzpos
    have hws : 0<Complex.normSq w := Complex.normSq_pos.mpr (by
      intro E; rw [E,Complex.zero_re] at hwpos; exact (lt_irrefl 0) hwpos)
    have hU : 0<U := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hB)
    have hq₁ : z*z≤(X+1)^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hzz) (show 0≤X+1+z by linarith only [hzpos,hzz])]
    have hq₂ : y*y≤B^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hyB) (add_nonneg hB.le (abs_nonneg y)),sq_abs y]
    have hwsU : Complex.normSq w≤U := by
      rw [Complex.normSq_apply,show w.re=z from cartPoint_re _ _,show w.im=y from cartPoint_im _ _]
      exact add_le_add hq₁ hq₂
    have hRatio : (s/2)/U≤w.re/Complex.normSq w := by
      have hwL : s/2≤w.re := by rw [show w.re=z from cartPoint_re _ _]; linarith only [hza,pd.a_nonneg]
      exact (div_le_div_of_nonneg_right hwL hU.le).trans
        (div_le_div_of_nonneg_left hwpos.le hws hwsU)
    have hRtwo : 2/B≤2/(p 4) := div_le_div_of_nonneg_left (by norm_num) pd.R_pos hRB
    have hM : (2/B)*((s/2)/U)≤M.re :=
      (mul_le_mul hRtwo hRatio (div_nonneg (half_pos hs).le hU.le) (by positivity [pd.R_pos])).trans
        (phaseM_re_rational_lower pd.u_pos pd.h_pos.le pd.R_pos pd.eps_nonneg hwpos)
    obtain ⟨hT,hTM⟩ := horizontal_multiplier_bounds pd.a_nonneg pd.b_pos pd.u_pos pd.h_pos.le
      pd.R_pos pd.eps_nonneg (hxa z hz) ⟨hy.1.le,hy.2.le⟩
    change (s/2)*((2/B)*((s/2)/U))≤(T*M).re
    exact (mul_le_mul (hza.trans hT) hM (by positivity) ((half_pos hs).le.trans (hza.trans hT))).trans hTM
  have hfC : ContinuousOn f I := fun z hz => (hder z hz).continuousAt.continuousWithinAt
  have hfD : DifferentiableOn ℝ f (interior I) := fun z hz =>
    (hder z (interior_subset hz)).differentiableAt.differentiableWithinAt
  have hInc := (convex_Icc (x-s/2) (x+s/2)).mul_sub_le_image_sub_of_le_deriv hfC hfD
    (fun z hz => by rw [(hder z (interior_subset hz)).deriv]; exact hL z (interior_subset hz))
  have h₀ : x∈I := ⟨by linarith only [hs],by linarith only [hs]⟩
  have h₁ : x+v∈I := ⟨by linarith only [(abs_le.mp hvb).1],by linarith only [(abs_le.mp hvb).2]⟩
  let w := cartPoint (x+v) y
  have Hbase := central_real_of_stripRoot (a:=p 0) (u:=p 2) (h:=p 3) (R:=p 4) (lam:=p 5) (ε:=p 6)
    (x:=x+v) hy
  rcases lt_or_gt_of_ne hv with hneg|hpos
  · have hBetween : w∈betweenCuts (p 0) (p 1) χ := by
      change w.im∈Ioo (-(p 1)) (p 1) ∧ p 0<w.re ∧ w.re<χ w.im
      refine ⟨by simpa only [w,cartPoint_im] using hy,by simpa only [w,cartPoint_re] using hxa (x+v) h₁,?_⟩
      simp only [w,cartPoint_re,cartPoint_im,hχ]
      linarith only [hneg]
    have H := hInc (x+v) h₁ x h₀ (by linarith only [hneg])
    change centralFloor s X B*|v| ≤
      (centralCurvedPhase (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) χ w).re
    rw [abs_of_neg hneg,centralCurvedPhase,curvedRoot_between_eq pd.b_pos hBetween,
      phaseWithRoot_neg,Complex.neg_re,Hbase]
    change centralFloor s X B*(-v) ≤ -(f (x+v))
    simpa only [hf₀,zero_sub,show x-(x+v)= -v by ring] using H
  · have hRight : w∈rightPatch (p 0) (p 1) χ := by
      change w.im∈Ioo (-(p 1)) (p 1) ∧ p 0<w.re ∧ χ w.im<w.re
      refine ⟨by simpa only [w,cartPoint_im] using hy,by simpa only [w,cartPoint_re] using hxa (x+v) h₁,?_⟩
      simp only [w,cartPoint_re,cartPoint_im,hχ]
      linarith only [hpos]
    have H := hInc x h₀ (x+v) h₁ (by linarith only [hpos])
    change centralFloor s X B*|v| ≤
      (centralCurvedPhase (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) χ w).re
    rw [abs_of_pos hpos,centralCurvedPhase,curvedRoot_right_eq pd.b_pos hRight,Hbase]
    change centralFloor s X B*v ≤ f (x+v)
    simpa only [hf₀,sub_zero,show x+v-x=v by ring] using H

end
end Nuttall.DeficitI.LensCentralDamping

#print axioms Nuttall.DeficitI.LensCentralDamping.centralFloor_pos
#print axioms Nuttall.DeficitI.LensCentralDamping.exists_uniform_central_lens_clearance
