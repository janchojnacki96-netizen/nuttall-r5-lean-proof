import Nuttall.DeficitINativeCirclePhysicalNormal
import Nuttall.DeficitID10NativeBoundaryData
import Nuttall.DeficitIIFirstModeAiryCircleRowJump

namespace Nuttall.DeficitII
open Complex Set Filter Nuttall.DeficitI
open scoped Topology Matrix
noncomputable section

/-- At a true circular native cell, the ordinary inner/outer banks
supply the D9 probed banks at the exact arclength displacement. -/
theorem firstMode_circle_d9_probes_of_whole_side_limits
    {E : Bool → CauchyLensEndpointAssemblyData} {N : D10NativeParentFamily}
    {R : D8StoppedArcRefinement N} {V : Type*} [TopologicalSpace V]
    (circle : Bool → ℝ) (kind : Bool → D8StoppedLipParent → D8StoppedContinuationDirection)
    (tip : Bool) (cell : Fin 24)
    (child : Fin (d8StoppedArcParents E N R (Sum.inl (tip,.inl cell))).count) (s : ℝ) (H : ℂ → V) (Hin Hout : V)
    (hCircle : circle tip = 1 ∨ circle tip = -1)
    (hi : Tendsto H (𝓝[{z | ‖z-(E tip).chart.tip‖<(E tip).ρ}] ((E tip).point (.inl cell) s)) (𝓝 Hin))
    (ho : Tendsto H (𝓝[{z | (E tip).ρ<‖z-(E tip).chart.tip‖}] ((E tip).point (.inl cell) s)) (𝓝 Hout)) :
    let i : D8StoppedArcIndex E N R := ⟨Sum.inl (tip,.inl cell),child⟩
    ∀ τ : ℝ, τ=1 ∨ τ= -1 →
      Tendsto (fun h => H (d10StoppedProbe circle kind τ h i s))
        (𝓝[>] (0:ℝ)) (𝓝 (if circle tip*τ=1 then Hin else Hout)) := by
  intro i τ hτ
  have hσ : circle tip*τ=1 ∨ circle tip*τ= -1 := by
    rcases hCircle with hh|hh <;> rcases hτ with ht|ht <;> rw [hh,ht] <;> norm_num
  change Tendsto (fun h : ℝ => H ((E tip).point (.inl cell) s +
    (((circle tip*τ)*h:ℝ):ℂ)*I*(E tip).velocity (.inl cell) s))
    (𝓝[>] (0:ℝ)) (𝓝 (if circle tip*τ=1 then Hin else Hout))
  exact (E tip).cell_H_normal_of_whole_side_limits cell s (circle tip) τ hσ hi ho

end
end Nuttall.DeficitII
