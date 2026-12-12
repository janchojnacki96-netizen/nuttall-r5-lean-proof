import Nuttall.DeficitICurvedRoot
import Nuttall.DeficitILowerEndpointGraph
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Tactic

/-! The actual selected curved-cut gauge G and both-sheet phase
are analytic at every nonreal off-cut point, not just on a
regular exterior vertical ray. No new logarithm branch. -/
namespace Nuttall.DeficitI

open Complex Set
open Nuttall.DeficitI.VerticalRoot Nuttall.DeficitI.LowerEndpointGraph
open Nuttall.DeficitI.TruncatedDeformation Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.PhysicalPhaseAdapter

noncomputable section

set_option autoImplicit false

private theorem localG_analytic_of_nonreal_sheet
    {u h R lam ε : ℝ} {w : ℂ} {p : ℂ→ℂ}
    (hp : AnalyticAt ℂ p w) (hi : (p w).im≠0) :
    AnalyticAt ℂ (fun z => localG u h R lam ε z (p z)) w := by
  have hL : AnalyticAt ℂ (fun z => Complex.log (p z)) w :=
    hp.clog (Complex.mem_slitPlane_iff.mpr (Or.inr hi))
  have hp₁ : AnalyticAt ℂ (fun z => 1-p z) w := analyticAt_const.sub hp
  have hi₁ : (1-p w).im≠0 := by simpa only [Complex.sub_im,Complex.one_im,zero_sub,neg_ne_zero] using hi
  have hL₁ : AnalyticAt ℂ (fun z => Complex.log (1-p z)) w :=
    hp₁.clog (Complex.mem_slitPlane_iff.mpr (Or.inr hi₁))
  unfold localG
  fun_prop

/-- Both sheet values are nonreal, so all four literal principal
log arguments stay in the slit plane. The same curved root is used
by the selected G and by the signed phase difference. -/
theorem actual_curvedG_and_phase_analytic_nonreal_off_cut
    {a b u h R lam ε : ℝ} {χ : ℝ→ℝ} {w : ℂ}
    (hb : 0<b) (hu : 0<u)
    (hχc : ContinuousOn χ (Icc (-b) b)) (hL : χ (-b)=a) (hR : χ b=a)
    (hχ : ∀ y∈Ioo (-b) b, a<χ y)
    (hOff : w∉curvedCut b χ) (hIm : w.im≠0) :
    AnalyticAt ℂ (fun z => localG u h R lam ε z (rootSheet a u z (curvedRoot a b χ z))) w ∧
    AnalyticAt ℂ (fun z => phaseWithRoot a u h R lam ε z (curvedRoot a b χ z)) w := by
  let T := curvedRoot a b χ
  have hAn : AnalyticAt ℂ T w := curvedRoot_holomorphic hb hχc hL hR hχ w hOff
  have hAoff : w≠cartPoint a b := by
    intro e
    apply hOff
    rw [e]
    exact ⟨by rw [cartPoint_im]; exact ⟨by linarith only [hb],le_rfl⟩,
      by simp only [cartPoint_re,cartPoint_im,hR]⟩
  have hBoff : w≠cartPoint a (-b) := by
    intro e
    apply hOff
    rw [e]
    exact ⟨by rw [cartPoint_im]; exact ⟨le_rfl,by linarith only [hb]⟩,
      by simp only [cartPoint_re,cartPoint_im,hL]⟩
  have hTsq : T w^2=radicand a b w := by
    rw [show T w^2=(w-cartPoint a b)*(w-cartPoint a (-b)) from curvedRoot_square hAoff hBoff]
    unfold radicand cartPoint
    simp only [Complex.ofReal_neg]
    linear_combination -((b:ℂ)^2)*Complex.I_sq
  let p (z : ℂ) := rootSheet a u z (T z)
  let m (z : ℂ) := rootSheet a u z (-T z)
  have hp : AnalyticAt ℂ p w := by unfold p rootSheet; fun_prop
  have hm : AnalyticAt ℂ m w := by unfold m rootSheet; fun_prop
  have hpIm : (p w).im≠0 := rootSheet_im_ne_zero hu hb hIm hTsq
  have hmIm : (m w).im≠0 := rootSheet_im_ne_zero hu hb hIm (by rw [neg_sq,hTsq])
  have hG := localG_analytic_of_nonreal_sheet (u:=u) (h:=h) (R:=R) (lam:=lam) (ε:=ε) hp hpIm
  have hGm := localG_analytic_of_nonreal_sheet (u:=u) (h:=h) (R:=R) (lam:=lam) (ε:=ε) hm hmIm
  exact ⟨hG,hG.sub hGm⟩

end

#print axioms Nuttall.DeficitI.actual_curvedG_and_phase_analytic_nonreal_off_cut

end Nuttall.DeficitI
