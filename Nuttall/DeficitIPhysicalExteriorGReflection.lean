import Nuttall.DeficitIPhysicalExteriorRootReflection
import Nuttall.DeficitILowerEndpointGraph

namespace Nuttall.DeficitI

open Complex TruncatedDeformation CurvedRoot VerticalRoot LowerEndpointGraph PhysicalPhaseAdapter
open scoped ComplexConjugate
noncomputable section

private theorem upper_exterior_root_radicand {a b : ℝ} {χ : ℝ → ℝ} {w : ℂ}
    (hb : 0 < b) (hw : b < w.im) :
    curvedRoot a b χ w ^ 2 = radicand a b w := by
  have hA : w ≠ cartPoint a b := by
    intro H
    have H' := congrArg Complex.im H
    rw [cartPoint_im] at H'
    linarith only [hw,H']
  have hB : w ≠ cartPoint a (-b) := by
    intro H
    have H' := congrArg Complex.im H
    rw [cartPoint_im] at H'
    linarith only [hb,hw,H']
  rw [curvedRoot_square hA hB, radicand]
  unfold cartPoint
  push_cast
  calc
    ((w-((a:ℂ)+I*(b:ℂ)))*(w-((a:ℂ)+I*(-(b:ℂ))))) =
        (w-(a:ℂ))^2-(b:ℂ)^2*I^2 := by ring
    _ = _ := by rw [Complex.I_sq]; ring

/-- The selected physical sheet on one open exterior strip is the
reflection of the selected sheet on the other, not of its negative. -/
theorem physicalExteriorG_height_reflection
    {a b u h R lam eps : ℝ} {χ : ℝ → ℝ} {w : ℂ}
    (hu : 0 < u) (hb : 0 < b) (hw : b < w.im) :
    localG u h R lam eps (conj w)
      (rootSheet a u (conj w) (curvedRoot a b χ (conj w))) =
    conj (localG u h R lam eps w
      (rootSheet a u w (curvedRoot a b χ w))) := by
  have hp := rootSheet_im_ne_zero hu hb (hb.trans hw).ne'
    (upper_exterior_root_radicand (a:=a) (χ:=χ) hb hw)
  rw [curvedRoot_upper_exterior_reflection hb hw]
  have H :
      rootSheet a u (conj w) (conj (curvedRoot a b χ w)) =
        conj (rootSheet a u w (curvedRoot a b χ w)) := by
    simp [rootSheet, Complex.conj_ofNat]
  rw [H]
  exact localG_conj hp

theorem physicalExteriorPhase_height_reflection
    {a b u h R lam eps : ℝ} {χ : ℝ → ℝ} {w : ℂ}
    (hu : 0 < u) (hb : 0 < b) (hw : b < w.im) :
    phaseWithRoot a u h R lam eps (conj w) (curvedRoot a b χ (conj w)) =
      conj (phaseWithRoot a u h R lam eps w (curvedRoot a b χ w)) := by
  rw [curvedRoot_upper_exterior_reflection hb hw]
  exact phaseWithRoot_conj hu hb (hb.trans hw).ne'
    (upper_exterior_root_radicand (a:=a) (χ:=χ) hb hw)

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.physicalExteriorG_height_reflection
#print axioms Nuttall.DeficitI.physicalExteriorPhase_height_reflection
