import Nuttall.DeficitIAiryPhysicalTipInverse
import Mathlib.Topology.Instances.Matrix

/-! The two actual Airy right/left factors have ordinary common
values in the strict lower-right model sector. No boundary-ray
asymptotics or a.e. traces are used. -/
namespace Nuttall.DeficitI

open Complex Filter
open Nuttall.DeficitI.Airy
open Nuttall.DeficitI.Airy.Saddle
open scoped Matrix Topology
noncomputable section

private theorem physical_exp_comp_continuousAt
    {f : ℂ → ℂ} {w : ℂ} (h : ContinuousAt f w) :
    ContinuousAt (fun z => Complex.exp (f z)) w := by
  have h₁ : Tendsto f (𝓝 w) (𝓝 (f w)) := h
  have h₂ : Tendsto Complex.exp (𝓝 (f w)) (𝓝 (Complex.exp (f w))) :=
    Complex.continuous_exp.continuousAt
  exact h₂.comp h₁

private theorem physical_diag_pair_continuousAt
    {f g : ℂ → ℂ} {w : ℂ} (hf : ContinuousAt f w) (hg : ContinuousAt g w) :
    ContinuousAt (fun z => (Matrix.diagonal (![f z,g z]:Fin 2 → ℂ))) w := by
  let v : ℂ → Fin 2 → ℂ := fun z => ![f z,g z]
  have hv : ContinuousAt v w := by
    apply continuousAt_pi.mpr
    intro i
    fin_cases i
    · exact hf
    · exact hg
  have h₁ : Tendsto v (𝓝 w) (𝓝 (v w)) := hv
  have hd : Continuous (Matrix.diagonal : (Fin 2 → ℂ) → Mat) :=
    continuous_id.matrix_diagonal
  have h₂ : Tendsto (Matrix.diagonal : (Fin 2 → ℂ) → Mat)
      (𝓝 (v w)) (𝓝 (Matrix.diagonal (v w))) := hd.continuousAt
  exact h₂.comp h₁

theorem physical_Airy_polar_continuousAt_principal
    {w : ℂ} (hw : w ∈ slitPlane) (α : ℝ) :
    ContinuousAt (fun z => d7PolarPower ‖z‖ z.arg α) w := by
  have hw₀ : w ≠ 0 := slitPlane_ne_zero hw
  have hRad : ContinuousAt (fun z : ℂ => ‖z‖^α) w :=
    continuousAt_id.norm.rpow_const (Or.inl (norm_pos_iff.mpr hw₀).ne')
  have hRec : Tendsto (fun z : ℂ => ‖z‖^α) (𝓝 w) (𝓝 (‖w‖^α)) := hRad
  have hCast : Tendsto (fun x : ℝ => (x:ℂ)) (𝓝 (‖w‖^α)) (𝓝 ((‖w‖^α:ℝ):ℂ)) :=
    continuous_ofReal.continuousAt
  have hLeft : ContinuousAt (fun z : ℂ => ((‖z‖^α:ℝ):ℂ)) w := hCast.comp hRec
  have hArg : ContinuousAt (fun z : ℂ => z.arg*α) w :=
    (continuousAt_arg hw).mul continuousAt_const
  have hArgLim : Tendsto (fun z : ℂ => z.arg*α) (𝓝 w) (𝓝 (w.arg*α)) := hArg
  have hCastArg : Tendsto (fun x : ℝ => (x:ℂ)) (𝓝 (w.arg*α)) (𝓝 ((w.arg*α:ℝ):ℂ)) :=
    continuous_ofReal.continuousAt
  have hArg' : ContinuousAt (fun z : ℂ => ((z.arg*α:ℝ):ℂ)) w := hCastArg.comp hArgLim
  have hRight : ContinuousAt (fun z : ℂ => d7Phase (z.arg*α)) w :=
    physical_exp_comp_continuousAt (hArg'.mul continuousAt_const)
  exact hLeft.mul hRight

theorem physical_Airy_inverse_factors_continuousAt_principal
    {w : ℂ} (hw : w ∈ slitPlane) :
    ContinuousAt (fun z => d7B0Inverse z z.arg) w ∧
    ContinuousAt (fun z => d7RightInverse z z.arg) w := by
  have hB : ContinuousAt (fun z => d7LeftInverse z z.arg) w :=
    physical_diag_pair_continuousAt
      (physical_Airy_polar_continuousAt_principal hw (1/4))
      (physical_Airy_polar_continuousAt_principal hw (-(1/4)))
  have hT (b : Bool) : ContinuousAt (fun z => d7ColumnExp z z.arg b) w :=
    physical_exp_comp_continuousAt (continuousAt_const.mul
      (continuousAt_const.mul (physical_Airy_polar_continuousAt_principal hw (3/2))))
  exact ⟨continuousAt_const.mul hB,physical_diag_pair_continuousAt (hT true) (hT false)⟩

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.physical_Airy_polar_continuousAt_principal
#print axioms Nuttall.DeficitI.physical_Airy_inverse_factors_continuousAt_principal
