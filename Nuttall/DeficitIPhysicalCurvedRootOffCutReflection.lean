import Nuttall.DeficitIPhysicalExteriorRootReflection
import Nuttall.DeficitIAnalyticConjReflection
import Nuttall.DeficitICurvedGraphComplement
import Nuttall.DeficitILowerEndpointGraph
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Tactic

namespace Nuttall.DeficitI

open Complex Filter Set TruncatedDeformation CurvedRoot CurvedGraphComplement
open LowerEndpointGraph PhysicalPhaseAdapter VerticalRoot
open scoped Topology ComplexConjugate
noncomputable section

private theorem curvedCut_reflected_membership {b : ℝ} {χ : ℝ → ℝ}
    (he : ∀ y ∈ Icc (-b) b, χ (-y) = χ y) (w : ℂ) :
    conj w ∈ curvedCut b χ ↔ w ∈ curvedCut b χ := by
  change (-w.im ∈ Icc (-b) b ∧ w.re = χ (-w.im)) ↔
    (w.im ∈ Icc (-b) b ∧ w.re = χ w.im)
  constructor
  · rintro ⟨H,hx⟩
    have Hy : w.im ∈ Icc (-b) b :=
      ⟨by linarith only [H.2],by linarith only [H.1]⟩
    exact ⟨Hy, by rwa [he _ Hy] at hx⟩
  · rintro ⟨H,hx⟩
    exact ⟨⟨by linarith only [H.2],by linarith only [H.1]⟩, by rwa [he _ H]⟩

/-- The selected physical root, on the entire complement of the
actual reflection-symmetric cut. Continuation from the already
verified upper exterior keeps the chosen root; a sign cannot be
changed independently on either oblique bank. -/
theorem curvedRoot_off_cut_height_reflection
    {a b : ℝ} {χ : ℝ → ℝ} {w : ℂ}
    (hb : 0 < b) (hχ : ContinuousOn χ (Icc (-b) b))
    (hends : χ (-b) = a ∧ χ b = a)
    (hRight : ∀ y ∈ Ioo (-b) b, a < χ y)
    (he : ∀ y ∈ Icc (-b) b, χ (-y) = χ y)
    (hw : w ∉ curvedCut b χ) :
    curvedRoot a b χ (conj w) = conj (curvedRoot a b χ w) := by
  let V := (curvedCut b χ)ᶜ
  let T := curvedRoot a b χ
  have hV : IsOpen V := (curvedCut_closed hχ).isOpen_compl
  have hTc : AnalyticOnNhd ℂ T V := fun z hz =>
    curvedRoot_holomorphic hb hχ hends.1 hends.2 hRight z hz
  have heV : ((conj : ℂ → ℂ) ⁻¹' V) = V := by
    ext z
    change conj z ∉ curvedCut b χ ↔ z ∉ curvedCut b χ
    rw [curvedCut_reflected_membership he]
  have hRc : AnalyticOnNhd ℂ (fun z => conj (T (conj z))) V := by
    rw [← heV]
    exact analyticOnNhd_conj_reflected hV hTc
  let z₀ := cartPoint a (b+1)
  have hTop : b < z₀.im := by dsimp only [z₀]; rw [cartPoint_im]; linarith
  have hz₀ : z₀ ∈ V := fun h => (not_le_of_gt hTop) h.1.2
  have hev : T =ᶠ[𝓝 z₀] (fun z => conj (T (conj z))) := by
    have hi : Tendsto Complex.im (𝓝 z₀) (𝓝 z₀.im) := Complex.continuous_im.continuousAt
    filter_upwards [hi.eventually (Ioi_mem_nhds hTop)] with z hz
    change b < z.im at hz
    change T z = conj (T (conj z))
    have hR : T (conj z) = conj (T z) := curvedRoot_upper_exterior_reflection hb hz
    rw [hR,Complex.conj_conj]
  have hall := hTc.eqOn_of_preconnected_of_eventuallyEq hRc
    (isPreconnected_curvedCut_compl hb.le hχ) hz₀ hev
  have H := congrArg (conj : ℂ → ℂ) (hall hw)
  simpa only [Complex.conj_conj] using H.symm

/-- Both actual logarithmic sheets reflect at any nonreal off-cut
point once the selected global root has been identified. -/
theorem physical_G_and_phase_off_cut_height_reflection
    {a b u h R lam eps : ℝ} {χ : ℝ → ℝ} {w : ℂ}
    (hu : 0 < u) (hb : 0 < b) (hχ : ContinuousOn χ (Icc (-b) b))
    (hends : χ (-b) = a ∧ χ b = a)
    (hRight : ∀ y ∈ Ioo (-b) b, a < χ y)
    (he : ∀ y ∈ Icc (-b) b, χ (-y) = χ y)
    (hw : w ∉ curvedCut b χ) (him : w.im ≠ 0) :
    let T := curvedRoot a b χ
    localG u h R lam eps (conj w) (rootSheet a u (conj w) (T (conj w))) =
       conj (localG u h R lam eps w (rootSheet a u w (T w))) ∧
    phaseWithRoot a u h R lam eps (conj w) (T (conj w)) =
       conj (phaseWithRoot a u h R lam eps w (T w)) := by
  intro T
  have hA : w ≠ cartPoint a b := by
    intro H
    apply hw
    rw [H]
    change (cartPoint a b).im ∈ Icc (-b) b ∧
      (cartPoint a b).re = χ (cartPoint a b).im
    rw [cartPoint_im,cartPoint_re,hends.2]
    exact ⟨⟨by linarith only [hb],le_rfl⟩,rfl⟩
  have hB : w ≠ cartPoint a (-b) := by
    intro H
    apply hw
    rw [H]
    change (cartPoint a (-b)).im ∈ Icc (-b) b ∧
      (cartPoint a (-b)).re = χ (cartPoint a (-b)).im
    rw [cartPoint_im,cartPoint_re,hends.1]
    exact ⟨⟨le_rfl,by linarith only [hb]⟩,rfl⟩
  have hSquare : (T w)^2 = radicand a b w := by
    change (curvedRoot a b χ w)^2 = _
    rw [curvedRoot_square hA hB,radicand]
    unfold cartPoint
    push_cast
    calc
      _ = (w-(a:ℂ))^2-(b:ℂ)^2*I^2 := by ring
      _ = _ := by rw [Complex.I_sq]; ring
  have hT : T (conj w) = conj (T w) :=
    curvedRoot_off_cut_height_reflection hb hχ hends hRight he hw
  have hP : rootSheet a u (conj w) (conj (T w)) =
      conj (rootSheet a u w (T w)) := by
    simp [rootSheet,Complex.conj_ofNat]
  rw [hT,hP]
  exact ⟨localG_conj (rootSheet_im_ne_zero hu hb him hSquare),
    phaseWithRoot_conj hu hb him hSquare⟩

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.curvedRoot_off_cut_height_reflection

#print axioms Nuttall.DeficitI.physical_G_and_phase_off_cut_height_reflection
