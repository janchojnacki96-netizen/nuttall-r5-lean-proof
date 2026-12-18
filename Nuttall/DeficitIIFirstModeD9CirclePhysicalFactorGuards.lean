import Nuttall.DeficitIIFirstModeD9SmallCircleSlitGuards
import Nuttall.DeficitIIFirstModeCauchyAnalytic

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Metric Nuttall.DeficitI TruncatedDeformation CurvedRoot
open LensCommonCollar PhysicalCutClearance LowerEndpointGraph SzegoLocalTubeBound
open scoped Topology ComplexConjugate
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- The selected endpoint circle lies in the same cut tube and log
domain, reflects to the exact upper circle, and stays strictly outside
the other endpoint disk. Uses actual endpoint locations and equal radius. -/
theorem firstMode_circle_local_caps_physical_guards
    (G : D10ActualStoppedContour)
    {a b d ρ M Xr L η B K : ℝ} {χ : ℝ → ℝ} {W : Set ℂ}
    (HS : SzegoLocalTubeData a b Xr L η B K χ (deriv χ) (firstModeLog d)
      (physicalCutTube (curvedCut b χ) (M*ρ)) (firstModeLogDomain d) W)
    (hρ : 0<ρ) (hr : ρ<b) (hM : 1<M)
    (hTip : ∀ t, (G.E t).chart.tip=cartPoint a (if t then b else -b))
    (hRad : ∀ t, (G.E t).ρ=ρ)
    (tip : Bool) {w : ℂ} (hw : ‖w-(G.E tip).chart.tip‖=ρ) :
    w∈firstModeLogDomain d ∧
    ‖(if !tip then conj w else w)-cartPoint a b‖=ρ ∧
    (G.E (!tip)).ρ < ‖w-(G.E (!tip)).chart.tip‖ := by
  let A := (G.E tip).chart.tip
  let C := (G.E (!tip)).chart.tip
  have hb : 0<b := hρ.trans hr
  have hA : A∈curvedCut b χ := by
    change (G.E tip).chart.tip∈curvedCut b χ
    rw [hTip tip]
    change (cartPoint a (if tip then b else -b)).im∈Icc (-b) b ∧
      (cartPoint a (if tip then b else -b)).re=χ (cartPoint a (if tip then b else -b)).im
    rw [cartPoint_re,cartPoint_im]
    cases tip
    · simp only [Bool.false_eq_true,if_false]
      exact ⟨⟨le_rfl,by linarith⟩,HS.graph.left_end.symm⟩
    · simp only [if_true]
      exact ⟨⟨by linarith,le_rfl⟩,HS.graph.right_end.symm⟩
  have hD : w∈physicalCutTube (curvedCut b χ) (M*ρ) := by
    change infDist w (curvedCut b χ)<M*ρ
    have hh := infDist_le_dist_of_mem hA (x:=w)
    rw [dist_eq_norm,show ‖w-A‖=ρ from hw] at hh
    exact hh.trans_lt (by simpa only [one_mul] using mul_lt_mul_of_pos_right hM hρ)
  have hc : conj (cartPoint a (-b))=cartPoint a b := by
    apply Complex.ext
    · simp only [Complex.conj_re,cartPoint_re]
    · simp only [Complex.conj_im,cartPoint_im,neg_neg]
  have hR : ‖(if !tip then conj w else w)-cartPoint a b‖=ρ := by
    cases tip
    · have h0 := hw
      rw [hTip false] at h0
      simp only [Bool.false_eq_true,if_false] at h0
      calc
        ‖(if !false then conj w else w)-cartPoint a b‖ =
            ‖conj (w-cartPoint a (-b))‖ := by simp [hc,map_sub]
        _ = ρ := by rw [Complex.norm_conj,h0]
    · simpa only [Bool.not_true,Bool.false_eq_true,if_false,hTip true,if_true] using hw
  have hSep : 2*b≤‖A-C‖ := by
    have H := Complex.abs_im_le_norm (A-C)
    rw [Complex.sub_im] at H
    cases tip
    · have ha : A.im= -b := by simp [A,hTip,cartPoint_im]
      have hC : C.im=b := by simp [C,hTip,cartPoint_im]
      rw [ha,hC,abs_of_nonpos (by linarith : -b-b≤0)] at H
      linarith only [H]
    · have ha : A.im=b := by simp [A,hTip,cartPoint_im]
      have hC : C.im= -b := by simp [C,hTip,cartPoint_im]
      rw [ha,hC,abs_of_nonneg (by linarith : 0≤b-(-b))] at H
      linarith only [H]
  have hTri : ‖A-C‖≤ρ+‖w-C‖ := by
    rw [show A-C=(A-w)+(w-C) by ring]
    exact (norm_add_le _ _).trans_eq (by rw [norm_sub_rev A w,show ‖w-A‖=ρ from hw])
  refine ⟨HS.tube_subset hD,hR,?_⟩
  rw [hRad]
  change ρ<‖w-C‖
  linarith only [hSep,hTri,hr]

end
end Nuttall.DeficitII
