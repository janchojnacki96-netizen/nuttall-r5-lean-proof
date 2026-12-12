import Nuttall.DeficitIPhysicalUpperLowerRightPAnalytic
import Nuttall.DeficitIAiryPrefactorJumps
import Mathlib.Topology.Instances.Matrix

namespace Nuttall.DeficitI
open Complex Set Filter Metric CurvedRoot TruncatedDeformation OuterLog
open Airy Airy.Saddle
open scoped Topology Matrix
noncomputable section

private theorem tendsto_d7_polar_along_angle
    {α : Type*} {l : Filter α} {Z : α→ℂ} {j : α→ℝ} {z₀ : ℂ} {θ₀ : ℝ}
    (hZ : Tendsto Z l (𝓝 z₀)) (hj : Tendsto j l (𝓝 θ₀)) (h₀ : z₀≠0) (e : ℝ) :
    Tendsto (fun w => d7PolarPower ‖Z w‖ (j w) e) l (𝓝 (d7PolarPower ‖z₀‖ θ₀ e)) := by
  have hRad : ContinuousAt (fun z : ℂ => ‖z‖^e) z₀ :=
    continuousAt_id.norm.rpow_const (Or.inl (norm_pos_iff.mpr h₀).ne')
  have hRad' : Tendsto (fun w => ((‖Z w‖^e:ℝ):ℂ)) l (𝓝 ((‖z₀‖^e:ℝ):ℂ)) :=
    continuous_ofReal.continuousAt.tendsto.comp (hRad.tendsto.comp hZ)
  have hArg : Tendsto (fun w => (((j w*e:ℝ):ℂ)*I)) l (𝓝 (((θ₀*e:ℝ):ℂ)*I)) :=
    (continuous_ofReal.continuousAt.tendsto.comp (hj.mul tendsto_const_nhds)).mul tendsto_const_nhds
  exact hRad'.mul (Complex.continuous_exp.continuousAt.tendsto.comp hArg)

private theorem tendsto_d7_diag_pair
    {α : Type*} {l : Filter α} {f g : α→ℂ} {a b : ℂ}
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b)) :
    Tendsto (fun x => Matrix.diagonal (![f x,g x]:Fin 2→ℂ)) l
      (𝓝 (Matrix.diagonal (![a,b]:Fin 2→ℂ))) := by
  have hv : Tendsto (fun x => (![f x,g x]:Fin 2→ℂ)) l (𝓝 (![a,b]:Fin 2→ℂ)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    fin_cases i
    · exact hf
    · exact hg
  have hd : Continuous (Matrix.diagonal : (Fin 2→ℂ)→Mat) := continuous_id.matrix_diagonal
  exact hd.continuousAt.tendsto.comp hv

/-- Transport the true physical P matrix with a moving explicit angle,
including the two different boundary values at the negative axis. -/
theorem tendsto_physical_d7_fixed_sector_explicit_angle
    {α : Type*} {l : Filter α} {Z : α→ℂ} {j : α→ℝ} {N : α→Mat}
    {t : α→ℂ} {z₀ : ℂ} {θ₀ : ℝ} {N₀ : Mat} {t₀ : ℂ}
    (hZ : Tendsto Z l (𝓝 z₀)) (hj : Tendsto j l (𝓝 θ₀))
    (hN : Tendsto N l (𝓝 N₀)) (ht : Tendsto t l (𝓝 t₀))
    (hz₀ : z₀≠0) (ht₀ : t₀≠0) (sector : Sector) :
    Tendsto (fun x => d7Prefactor (N x) (d7Weight (t x)) (Z x) (j x) *
      physicalAiryMatrix (Z x) sector * d7Tail (Z x) (j x) (t x)) l
      (𝓝 (d7Prefactor N₀ (d7Weight t₀) z₀ θ₀ * physicalAiryMatrix z₀ sector * d7Tail z₀ θ₀ t₀)) := by
  have hPow := tendsto_d7_polar_along_angle hZ hj hz₀
  have hB : Tendsto (fun x => d7B0Inverse (Z x) (j x)) l (𝓝 (d7B0Inverse z₀ θ₀)) :=
    tendsto_const_nhds.mul (tendsto_d7_diag_pair (hPow (1/4)) (hPow (-(1/4))))
  have hT (b : Bool) : Tendsto (fun x => d7ColumnExp (Z x) (j x) b) l
      (𝓝 (d7ColumnExp z₀ θ₀ b)) :=
    Complex.continuous_exp.continuousAt.tendsto.comp
      (tendsto_const_nhds.mul (tendsto_const_nhds.mul (hPow (3/2))))
  have hRight : Tendsto (fun x => d7RightInverse (Z x) (j x)) l (𝓝 (d7RightInverse z₀ θ₀)) :=
    tendsto_d7_diag_pair (hT true) (hT false)
  have hAi : Tendsto (fun x => physicalAiryMatrix (Z x) sector) l (𝓝 (physicalAiryMatrix z₀ sector)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    exact (physical_Airy_fixed_sector_matrix_entry_analyticAt sector z₀ i j).continuousAt.tendsto.comp hZ
  have hWgt (v : ℂ) : d7Weight v = Matrix.diagonal (![v,v⁻¹]:Fin 2→ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [d7Weight, Matrix.diagonal_apply]
  have hWgtI (v : ℂ) : d7WeightInverse v = Matrix.diagonal (![v⁻¹,v]:Fin 2→ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [d7WeightInverse, Matrix.diagonal_apply]
  have hW : Tendsto (fun x => d7Weight (t x)) l (𝓝 (d7Weight t₀)) := by
    simpa only [hWgt] using tendsto_d7_diag_pair ht (ht.inv₀ ht₀)
  have hWi : Tendsto (fun x => d7WeightInverse (t x)) l (𝓝 (d7WeightInverse t₀)) := by
    simpa only [hWgtI] using tendsto_d7_diag_pair (ht.inv₀ ht₀) ht
  exact (((hN.mul hW).mul hB).mul hAi).mul (hRight.mul hWi)

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.tendsto_physical_d7_fixed_sector_explicit_angle
