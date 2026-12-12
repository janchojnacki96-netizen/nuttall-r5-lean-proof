import Nuttall.DeficitIRightStripPhase
import Nuttall.DeficitICurvedRoot

/-! The gauge has a finite local value at either physical endpoint on
both true sheets. We take continuity in the independent variables
(w,T), not continuity of the chosen root across its curved cut. -/
namespace Nuttall.DeficitI

open Complex Filter Metric Set
open scoped Topology
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.PhysicalPhaseAdapter
open Nuttall.DeficitI.LowerEndpointGraph
open Nuttall.DeficitI.RightStripPhase
open Nuttall.DeficitI.CurvedRoot
noncomputable section

theorem physicalRootSheet_tip_coordinates (a c u : ℝ) :
    let p := rootSheet a u (cartPoint a c) 0
    p.re = 0 ∧ p.im = -c/(2*u) ∧ (1-p).re = 1 := by
  intro p
  have hp : p = (-(c:ℂ)*I)/((2*u:ℝ):ℂ) := by
    dsimp [p,rootSheet,cartPoint]
    push_cast
    ring
  have hre : p.re = 0 := by
    rw [hp,Complex.div_ofReal_re]
    simp [Complex.mul_re]
  have him : p.im = -c/(2*u) := by
    rw [hp,Complex.div_ofReal_im]
    simp [Complex.mul_im]
  exact ⟨hre,him,by rw [Complex.sub_re,Complex.one_re,hre,sub_zero]⟩

/-- The normalized log on the negative sheet is allowed. The other
logarithm has real part of its argument equal to 1 at the endpoint. -/
theorem physicalOrientedG_continuousAt_tip_pair {a b u h R lam ε : ℝ}
    (hb : 0 < b) (hu : 0 < u) (top : Bool) {s : ℂ} (hs : s = 1 ∨ s = -1)
    (t : ℂ) :
    let A := cartPoint a (if top then b else -b)
    ContinuousAt (fun x : ℂ × ℂ => orientedG u h R lam ε s x.1
      (rootSheet a u x.1 (t*x.2))) (A,0) := by
  intro A
  let c := if top then b else -b
  let x₀ : ℂ × ℂ := (A,0)
  let p (x : ℂ × ℂ) := rootSheet a u x.1 (t*x.2)
  have hcp : ContinuousAt p x₀ := by
    unfold p rootSheet
    fun_prop
  have hc : c ≠ 0 := by cases top <;> simp [c,hb.ne']
  have hp₀ : p x₀ = rootSheet a u A 0 := by simp [p,x₀]
  obtain ⟨hRe,hIm,hRe₁⟩ := physicalRootSheet_tip_coordinates a c u
  have hpIm : (p x₀).im ≠ 0 := by
    rw [hp₀,show A = cartPoint a c from rfl,hIm]
    exact div_ne_zero (neg_ne_zero.mpr hc) (by positivity)
  have hp₁S : 1-p x₀ ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (by
      rw [hp₀,show A = cartPoint a c from rfl,hRe₁]
      norm_num))
  have hpS : s*p x₀ ∈ Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr
    right
    rcases hs with rfl | rfl
    · simpa only [one_mul] using hpIm
    · simpa only [neg_mul,one_mul,Complex.neg_im,neg_ne_zero] using hpIm
  have harg₁ : ContinuousAt (fun x => 1-p x) x₀ := continuousAt_const.sub hcp
  have harg₂ : ContinuousAt (fun x => s*p x) x₀ := continuousAt_const.mul hcp
  have hOut₁ : Tendsto Complex.log (𝓝 (1-p x₀)) (𝓝 (Complex.log (1-p x₀))) :=
    (Complex.hasDerivAt_log hp₁S).continuousAt
  have hIn₁ : Tendsto (fun x => 1-p x) (𝓝 x₀) (𝓝 (1-p x₀)) := harg₁
  have hLogComp₁ := hOut₁.comp hIn₁
  have hlog₁ : ContinuousAt (fun x => Complex.log (1-p x)) x₀ := hLogComp₁
  have hOut₂ : Tendsto Complex.log (𝓝 (s*p x₀)) (𝓝 (Complex.log (s*p x₀))) :=
    (Complex.hasDerivAt_log hpS).continuousAt
  have hIn₂ : Tendsto (fun x => s*p x) (𝓝 x₀) (𝓝 (s*p x₀)) := harg₂
  have hLogComp₂ := hOut₂.comp hIn₂
  have hlog₂ : ContinuousAt (fun x => Complex.log (s*p x)) x₀ := hLogComp₂
  have hw : ContinuousAt (fun x : ℂ × ℂ => x.1) x₀ := continuous_fst.continuousAt
  have hm : ContinuousAt (fun x : ℂ × ℂ => 2-(ε:ℂ)*x.1) x₀ :=
    continuousAt_const.sub (continuousAt_const.mul hw)
  change ContinuousAt (fun x : ℂ × ℂ =>
    (((2/R-ε)*u : ℝ):ℂ)*p x + (2-(ε:ℂ)*x.1)*Complex.log (1-p x) -
      (lam:ℂ)*Complex.log (s*p x) + (lam*Real.log h : ℝ) - (ε*h : ℝ)) x₀
  exact ((((continuousAt_const.mul hcp).add (hm.mul hlog₁)).sub
    (continuousAt_const.mul hlog₂)).add continuousAt_const).sub continuousAt_const

theorem physicalLocalG_continuousAt_tip_pair {a b u h R lam ε : ℝ}
    (hb : 0 < b) (hu : 0 < u) (top : Bool) (t : ℂ) :
    let A := cartPoint a (if top then b else -b)
    ContinuousAt (fun x : ℂ × ℂ => localG u h R lam ε x.1
      (rootSheet a u x.1 (t*x.2))) (A,0) := by
  simpa only [orientedG,localG,one_mul] using
    (physicalOrientedG_continuousAt_tip_pair (a := a) (h := h) (R := R)
      (lam := lam) (ε := ε) hb hu top (s := 1) (Or.inl rfl) t)

/-- An exact square-root bound feeds the pair continuity: one fixed
radius works right up to each bank, without extending the root there. -/
theorem physicalOrientedG_curvedRoot_bounded_at_tip
    {a b u h R lam ε : ℝ} {χ : ℝ → ℝ}
    (hb : 0 < b) (hu : 0 < u) (top : Bool) {s : ℂ} (hs : s = 1 ∨ s = -1) (t : ℂ) :
    let A := cartPoint a (if top then b else -b)
    ∃ r > 0, ∀ w ∈ ball A r, w ≠ cartPoint a b → w ≠ cartPoint a (-b) →
      ‖orientedG u h R lam ε s w (rootSheet a u w (t*curvedRoot a b χ w))‖ ≤
        ‖orientedG u h R lam ε s A (rootSheet a u A 0)‖+1 := by
  intro A
  let G (x : ℂ × ℂ) := orientedG u h R lam ε s x.1 (rootSheet a u x.1 (t*x.2))
  have hG : ContinuousAt G ((A,0) : ℂ × ℂ) :=
    physicalOrientedG_continuousAt_tip_pair hb hu top hs t
  obtain ⟨δ,hδ,hnear⟩ := Metric.continuousAt_iff.mp hG 1 (by norm_num)
  let r := min b (min δ (δ^2/(3*b)))
  have hb3 : 0 < 3*b := by positivity
  have hr : 0 < r := lt_min hb (lt_min hδ (by positivity))
  refine ⟨r,hr,?_⟩
  intro w hw hPlus hMinus
  have hw' : ‖w-A‖ < r := by simpa only [mem_ball,dist_eq_norm] using hw
  have hwB : ‖w-A‖ ≤ b := hw'.le.trans (min_le_left _ _)
  have hwD : ‖w-A‖ < δ := hw'.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hwR : ‖w-A‖ < δ^2/(3*b) :=
    hw'.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hT := curvedRoot_endpoint_bounds (χ := χ) hb hPlus hMinus
  have hT' : ‖curvedRoot a b χ w‖^2 ≤ 3*b*‖w-A‖ := by
    cases top
    · exact (hT.2 hwB).2
    · exact (hT.1 hwB).2
  have hTδ : ‖curvedRoot a b χ w‖ < δ := by
    apply (sq_lt_sq₀ (norm_nonneg _) hδ.le).mp
    exact hT'.trans_lt (by simpa only [mul_comm] using (lt_div_iff₀ hb3).mp hwR)
  have hprod : dist (w,curvedRoot a b χ w) (A,(0:ℂ)) < δ := by
    change max (dist w A) (dist (curvedRoot a b χ w) 0) < δ
    simpa only [dist_eq_norm,sub_zero,max_lt_iff] using And.intro hwD hTδ
  have hdist := hnear hprod
  rw [dist_eq_norm] at hdist
  have hTriangle := norm_add_le (G (w,curvedRoot a b χ w)-G (A,0)) (G (A,0))
  rw [sub_add_cancel] at hTriangle
  change ‖G (w,curvedRoot a b χ w)‖ ≤ _
  have h0 : G (A,0) = orientedG u h R lam ε s A (rootSheet a u A 0) := by simp [G]
  rw [← h0]
  linarith only [hTriangle,hdist]

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.physicalRootSheet_tip_coordinates
#print axioms Nuttall.DeficitI.physicalOrientedG_continuousAt_tip_pair
#print axioms Nuttall.DeficitI.physicalLocalG_continuousAt_tip_pair
#print axioms Nuttall.DeficitI.physicalOrientedG_curvedRoot_bounded_at_tip
