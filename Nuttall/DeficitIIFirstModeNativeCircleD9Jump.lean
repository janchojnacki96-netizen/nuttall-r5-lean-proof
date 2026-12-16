import Nuttall.DeficitIIFirstModeNativeCircleD9Probes

namespace Nuttall.DeficitII
open Complex Set Filter Nuttall.DeficitI Nuttall.DeficitI.Airy Nuttall.DeficitI.Airy.Saddle
open scoped Topology Matrix Matrix.Norms.Operator
noncomputable section

/-- On native circles the plus/minus probes and the D9 jump use
the same physical orientation, one common S row and the two model units. -/
theorem firstMode_circle_d9_traces_and_commonS_jump
    {E : Bool → CauchyLensEndpointAssemblyData} {N : D10NativeParentFamily}
    {R : D8StoppedArcRefinement N}
    (circle : Bool → ℝ) (kind : Bool → D8StoppedLipParent → D8StoppedContinuationDirection)
    (tip : Bool) (cell : Fin 24)
    (child : Fin (d8StoppedArcParents E N R (Sum.inl (tip,.inl cell))).count)
    (s : ℝ) (H : ℂ → D8Row) (M P : Matˣ) (S : Fin 2 → ℂ)
    (hCircle : circle tip=1 ∨ circle tip= -1) (hs : s∈(E tip).support (.inl cell)) :
    let i : D8StoppedArcIndex E N R := ⟨Sum.inl (tip,.inl cell),child⟩
    let x := (E tip).point (.inl cell) s
    let Hin : D8Row := WithLp.toLp 2 (S ᵥ* (↑P⁻¹:Mat))
    let Hout : D8Row := WithLp.toLp 2 (S ᵥ* (↑M⁻¹:Mat))
    let Hp := if circle tip=1 then Hin else Hout
    let Hm := if circle tip=1 then Hout else Hin
    let J := (P:Mat)*(↑M⁻¹:Mat)
    let Δ := (if circle tip=1 then J⁻¹ else J)-1
    Tendsto H (𝓝[{z | ‖z-(E tip).chart.tip‖<(E tip).ρ}] x) (𝓝 Hin) →
    Tendsto H (𝓝[{z | (E tip).ρ<‖z-(E tip).chart.tip‖}] x) (𝓝 Hout) →
    Tendsto (fun v => H (d10StoppedProbe circle kind 1 v i s))
      (𝓝[>] (0:ℝ)) (𝓝 Hp) ∧
    Tendsto (fun v => H (d10StoppedProbe circle kind (-1) v i s))
      (𝓝[>] (0:ℝ)) (𝓝 Hm) ∧ Hp = d8RowMul Hm (1+Δ) := by
  intro i x Hin Hout Hp Hm J Δ hi ho
  have h := firstMode_circle_d9_probes_of_whole_side_limits circle kind tip cell child s H Hin Hout
    hCircle hs hi ho
  have hNeg : (-1:ℝ) ≠ 1 := by norm_num
  refine ⟨?_,?_,?_⟩
  · simpa only [mul_one,Hp] using h 1 (Or.inl rfl)
  · rcases hCircle with hc|hc
    · simpa [hc,Hm,hNeg] using h (-1) (Or.inr rfl)
    · simpa [hc,Hm,hNeg] using h (-1) (Or.inr rfl)
  · classical
    rcases hCircle with hc|hc
    · simpa [Hp,Hm,Δ,J,hc,Hin,Hout,hNeg] using firstModeCircle_commonS_D9_jump M P S true
    · simpa [Hp,Hm,Δ,J,hc,Hin,Hout,hNeg] using firstModeCircle_commonS_D9_jump M P S false

end
end Nuttall.DeficitII
