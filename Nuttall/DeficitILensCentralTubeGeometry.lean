import Nuttall.DeficitIPhysicalCutClearance

/-! Metric clearance of an actual horizontal lip point from both
physical tips, and its membership in the same open curved-cut tube.
No property of the chosen phase is needed here. -/

noncomputable section

namespace Nuttall.DeficitI
namespace LensCentralTubeGeometry

open Complex Set Metric TruncatedDeformation CurvedRoot PhysicalCutClearance
open RightStripGlobalGraph

theorem central_horizontal_point_tube_tip_clearance
    {a b y v ρ M : ℝ} {χ : ℝ → ℝ}
    (hρ : 0 < ρ) (hy : y ∈ Icc (-b+ρ) (b-ρ)) (hv : v ≠ 0)
    (hShift : |v| < M*ρ) :
    let w := cartPoint (χ y+v) y
    w ∈ physicalCutTube (curvedCut b χ) (M*ρ) ∧ w ∉ curvedCut b χ ∧
      ρ ≤ ‖w-cartPoint a b‖ ∧ ρ ≤ ‖w-cartPoint a (-b)‖ := by
  intro w
  let w₀ := cartPoint (χ y) y
  have hyK : y ∈ Icc (-b) b := by
    constructor
    · linarith only [hy.1,hρ]
    · linarith only [hy.2,hρ]
  have hw₀ : w₀ ∈ curvedCut b χ := by
    change w₀.im ∈ Icc (-b) b ∧ w₀.re = χ w₀.im
    simpa only [w₀,cartPoint_re,cartPoint_im] using
      (show y ∈ Icc (-b) b ∧ χ y = χ y from ⟨hyK,rfl⟩)
  have heq : w-w₀ = (v:ℂ) := by
    apply Complex.ext
    · simp only [w,w₀,Complex.sub_re,cartPoint_re,Complex.ofReal_re]
      ring
    · simp [w,w₀,Complex.sub_im,cartPoint_im]
  have hdist : dist w w₀ < M*ρ := by
    rwa [dist_eq_norm,heq,Complex.norm_real]
  have hT : w ∈ physicalCutTube (curvedCut b χ) (M*ρ) :=
    (infDist_le_dist_of_mem (x:=w) hw₀).trans_lt hdist
  have hOff : w ∉ curvedCut b χ := by
    intro H
    have h : w.re = χ w.im :=
      (show w.im ∈ Icc (-b) b ∧ w.re = χ w.im from H).2
    simp only [w,cartPoint_re,cartPoint_im] at h
    exact hv (by linarith only [h])
  have hUp : ρ ≤ |(w-cartPoint a b).im| := by
    have hm : y-b≤0 := by linarith only [hy.2,hρ]
    simp only [w,Complex.sub_im,cartPoint_im,abs_of_nonpos hm]
    linarith only [hy.2]
  have hDown : ρ ≤ |(w-cartPoint a (-b)).im| := by
    have hm : 0≤y-(-b) := by linarith only [hy.1,hρ]
    simp only [w,Complex.sub_im,cartPoint_im,abs_of_nonneg hm]
    linarith only [hy.1]
  exact ⟨hT,hOff,hUp.trans (Complex.abs_im_le_norm _),hDown.trans (Complex.abs_im_le_norm _)⟩

/-- Pass from the actual normalized central band to a literal vertical
clearance by ρ, using bmin ≤ the current physical b. -/
theorem central_parameter_height_tip_clearance
    {C E δ ρ bmin : ℝ} {j : GraphParameter}
    (hδ : 0 ≤ δ) (hρ : ρ ≤ δ*bmin) (hj : j∈centralParameterDomain C E δ)
    (hbmin : 0 ≤ bmin) (hb : bmin ≤ j.1 1) :
    setHeight j ∈ Icc (-(j.1 1)+ρ) ((j.1 1)-ρ) := by
  have hb₀ := hbmin.trans hb
  have hρb := hρ.trans (mul_le_mul_of_nonneg_left hb hδ)
  have hband : j.2 ∈ Icc (-(1-δ):ℝ) (1-δ) := hj.2
  have h₁ := mul_le_mul_of_nonneg_left hband.1 hb₀
  have h₂ := mul_le_mul_of_nonneg_left hband.2 hb₀
  change -(j.1 1)+ρ ≤ j.1 1*j.2 ∧ j.1 1*j.2 ≤ j.1 1-ρ
  exact ⟨by nlinarith only [h₁,hρb],by nlinarith only [h₂,hρb]⟩

end LensCentralTubeGeometry
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.LensCentralTubeGeometry.central_horizontal_point_tube_tip_clearance
#print axioms Nuttall.DeficitI.LensCentralTubeGeometry.central_parameter_height_tip_clearance
