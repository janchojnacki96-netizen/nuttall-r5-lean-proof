import Nuttall.DeficitIActualKBranchFreeGaugeTraces
import Nuttall.DeficitILowerEndpointGraph
import Nuttall.DeficitIOuterLog

namespace Nuttall.DeficitI
open Complex Set Filter TruncatedDeformation CurvedRoot LowerEndpointGraph
open PhysicalPhaseAdapter OuterLog
open scoped Topology
noncomputable section

/-- Ordinary continuity of the actual gauge and lip shear at any
regular physical off-K point in the right Mellin domain. The proof
also covers the real axis, where principal log(v) itself can jump. -/
theorem actual_off_cut_gauge_and_lip_coefficient_continuousAt
    {q p : ℕ} {a b u h R lam d ε : ℝ} {χ : ℝ→ℝ} (ell : ℂ) {w₀ : ℂ}
    (hu : 0<u) (hh : 0<h) (hb : 0<b) (hd : 0<d)
    (ha : a=u-h) (hb₂ : b^2=4*u*h) (hDegree : (q:ℝ)*lam=(p:ℝ))
    (hχ : ContinuousOn χ (Icc (-b) b)) (hEnds : χ (-b)=a ∧ χ b=a)
    (hRight : ∀ y∈Ioo (-b) b, a<χ y)
    (hOff : w₀∉curvedCut b χ) (hMellin : 128 ≤ d*w₀.re) :
    let T := curvedRoot a b χ
    let G := fun w t => localG u h R lam ε w (rootSheet a u w t)
    let g := fun w => Complex.exp ((q:ℂ)*(G w (T w)-ell/2))
    let β := fun w => (Complex.exp (weightLog d w))⁻¹ *
      Complex.exp (-((q:ℂ)*phaseWithRoot a u h R lam ε w (T w)))
    ContinuousAt g w₀ ∧ g w₀≠0 ∧ ContinuousAt β w₀ := by
  intro T G g β
  have hA : w₀≠cartPoint a b := by
    intro e
    apply hOff
    rw [e]
    change (cartPoint a b).im ∈ Icc (-b) b ∧
      (cartPoint a b).re=χ (cartPoint a b).im
    rw [cartPoint_im,cartPoint_re,hEnds.2]
    exact ⟨⟨by linarith,le_rfl⟩,rfl⟩
  have hB : w₀≠cartPoint a (-b) := by
    intro e
    apply hOff
    rw [e]
    change (cartPoint a (-b)).im ∈ Icc (-b) b ∧
      (cartPoint a (-b)).re=χ (cartPoint a (-b)).im
    rw [cartPoint_im,cartPoint_re,hEnds.1]
    exact ⟨⟨le_rfl,by linarith⟩,rfl⟩
  have hSq : (T w₀)^2=(w₀-(a:ℂ))^2+(b:ℂ)^2 := by
    rw [show (T w₀)^2=(w₀-cartPoint a b)*(w₀-cartPoint a (-b)) from
      curvedRoot_square (χ:=χ) hA hB]
    unfold cartPoint
    push_cast
    linear_combination -((b:ℂ)^2)*Complex.I_sq
  have hRe : 0<w₀.re := by
    by_contra! H
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hd.le H]
  have hTC : ContinuousAt T w₀ :=
    ((curvedRoot_holomorphic hb hχ hEnds.1 hEnds.2 hRight) w₀ hOff).continuousAt
  have hG : ContinuousAt g w₀ := by
    change Tendsto g (𝓝 w₀) (𝓝 (g w₀))
    simpa only [nhdsWithin_univ, g, G] using
      (actual_K_tendsto_exp_gauge_of_root (root:=T) (S:=univ) ell hu hh hRe ha hb₂
        hDegree hSq (by simpa only [nhdsWithin_univ] using hTC.tendsto))
  let gm := fun w => Complex.exp ((q:ℂ)*(G w (-T w)-ell/2))
  have hSq' : (-T w₀)^2=(w₀-(a:ℂ))^2+(b:ℂ)^2 := by rw [neg_sq,hSq]
  have hGM : ContinuousAt gm w₀ := by
    change Tendsto gm (𝓝 w₀) (𝓝 (gm w₀))
    have hnT : Tendsto (fun w => -T w) (𝓝[univ] w₀) (𝓝 (-T w₀)) := by
      have hNeg : Tendsto (fun z : ℂ => -z) (𝓝 (T w₀)) (𝓝 (-T w₀)) :=
        continuous_neg.continuousAt
      rw [nhdsWithin_univ]
      exact hNeg.comp hTC.tendsto
    simpa only [nhdsWithin_univ, gm, G] using
      (actual_K_tendsto_exp_gauge_of_root (root:=fun w => -T w) (S:=univ) ell hu hh hRe ha hb₂
        hDegree hSq' hnT)
  have hG0 : g w₀≠0 := Complex.exp_ne_zero _
  have hEq : β = fun w => (Complex.exp (weightLog d w))⁻¹ * (gm w/g w) := by
    funext w
    unfold β gm g phaseWithRoot G
    congr 1
    rw [← Complex.exp_sub]
    congr 1
    ring
  rw [hEq]
  have hF : ContinuousAt (fun w => Complex.exp (weightLog d w)) w₀ :=
    (weightLog_hasDerivAt hd hMellin).continuousAt.cexp
  exact ⟨hG,hG0,(hF.inv₀ (Complex.exp_ne_zero _)).mul (hGM.div hG hG0)⟩

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_off_cut_gauge_and_lip_coefficient_continuousAt
