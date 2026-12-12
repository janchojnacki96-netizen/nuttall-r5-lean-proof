import Nuttall.DeficitICauchyActualStoppedH
import Nuttall.DeficitICauchyPhysicalTrimmedFaceCompletion
import Nuttall.DeficitICurvedQuarterRoot

namespace Nuttall.DeficitI
open Complex Set Filter TruncatedDeformation CurvedQuarterRoot
open scoped Topology Matrix
noncomputable section

/-- Literal narrow upper K faces inside a regular physical chart.
One edge is exactly K and the other is a fixed horizontal offset.
Use the same two full physical bank filters at K, not a limit
only along a chosen horizontal or normal ray. At the other edges
the ordinary strict-sector analytic receipt applies. -/
theorem actual_stopped_H_upper_K_trimmed_face_completion
    (E : Bool→CauchyLensEndpointAssemblyData) (Q : LensCommonCollar.Scales)
    (F : Bool→ℂ→ℂ) (q p : ℕ) (a b u h R lam d ε ρ : ℝ)
    (χ : ℝ→ℝ) (coef : Fin p→ℂ) (ell : ℂ)
    (west : Bool) {α β e : ℝ} (hαβ : α<β) (he : 0<e)
    (hLevels : Icc α β ⊆ Ioo (-b) b)
    (hWd : ∀ y∈Icc α β, a<χ y-e)
    (hχ : ContinuousOn χ (Icc α β)) :
    let lo := fun y => if west then χ y-e else χ y
    let hi := fun y => if west then χ y else χ y+e
    let X : Fin 2→ℝ→ℝ := ![lo,hi]
    let G := physicalHorizontalStripFace X α β (0:Fin 1)
    let Gc := physicalClosedHorizontalStripFace X α β (0:Fin 1)
    let H := fun z => (d8ActualStoppedH E Q F q p a b u h R lam d ε ρ χ coef ell z).ofLp
    (∀ y∈Icc α β, ∃ H₀ : JumpAlgebra.Row2,
      Tendsto H (𝓝[betweenCuts a b χ] (cartPoint (χ y) y)) (𝓝 H₀) ∧
      Tendsto H (𝓝[rightPatch a b χ] (cartPoint (χ y) y)) (𝓝 H₀)) →
    (∀ z∈Gc, z.re≠χ z.im → ∀ j : Fin 2, AnalyticAt ℂ (fun v => H v j) z) →
    ∀ j : Fin 2,
      ContinuousOn (extendFrom G (fun z => H z j)) Gc ∧
      EqOn (extendFrom G (fun z => H z j)) (fun z => H z j) G ∧
      DifferentiableOn ℂ (extendFrom G (fun z => H z j)) G := by
  intro lo hi X G Gc H hK hRegular j
  have hCL : ContinuousOn (X (0:Fin 1).castSucc) (Icc α β) := by
    cases west
    · exact hχ
    · exact hχ.sub continuousOn_const
  have hCR : ContinuousOn (X (0:Fin 1).succ) (Icc α β) := by
    cases west
    · exact hχ.add continuousOn_const
    · exact hχ
  have hWidth : ∀ y∈Icc α β, X (0:Fin 1).castSucc y<X (0:Fin 1).succ y := by
    intro y _
    cases west
    · exact lt_add_of_pos_right _ he
    · exact sub_lt_self _ he
  have hSub : G⊆Gc := fun z hz => ⟨Ioo_subset_Icc_self hz.1,hz.2.1.le,hz.2.2.le⟩
  have hGne {z : ℂ} (hz : z∈G) : z.re≠χ z.im := by
    change z.im∈Ioo α β ∧ z.re∈Ioo (lo z.im) (hi z.im) at hz
    cases west
    · exact hz.2.1.ne'
    · exact hz.2.2.ne
  have hBranch : ∀ z∈G, AnalyticAt ℂ (fun v => H v j) z := fun z hz => hRegular z (hSub hz) (hGne hz) j
  have hGW : G⊆ if west then betweenCuts a b χ else rightPatch a b χ := by
    intro z hz
    change z.im∈Ioo α β ∧ z.re∈Ioo (lo z.im) (hi z.im) at hz
    have hHeight := hLevels (Ioo_subset_Icc_self hz.1)
    have hRail := hWd z.im (Ioo_subset_Icc_self hz.1)
    cases west
    · have he' : a<χ z.im := hRail.trans (sub_lt_self _ he)
      exact ⟨hHeight,he'.trans hz.2.1,hz.2.1⟩
    · exact ⟨hHeight,hRail.trans hz.2.1,hz.2.2⟩
  have hTrace (z : ℂ) (hz : z∈Gc) : ∃ v,
      Tendsto (fun v => H v j) (𝓝[G] z) (𝓝 v) := by
    by_cases hk : z.re=χ z.im
    · obtain ⟨H₀,hW,hE⟩ := hK z.im hz.1
      have heq : cartPoint (χ z.im) z.im=z := by
        apply Complex.ext
        · rw [cartPoint_re,hk]
        · exact cartPoint_im _ _
      rw [heq] at hW hE
      have hj : Tendsto (fun x : JumpAlgebra.Row2 => x j) (𝓝 H₀) (𝓝 (H₀ j)) :=
        (continuous_apply j).continuousAt
      refine ⟨H₀ j,?_⟩
      cases west
      · exact (hj.comp hE).mono_left (nhdsWithin_mono z hGW)
      · exact (hj.comp hW).mono_left (nhdsWithin_mono z hGW)
    · exact ⟨H z j,(hRegular z hz hk j).continuousAt.continuousWithinAt⟩
  have hBank := physical_closed_band_face_continuous_completion X hαβ (0:Fin 1)
    hCL hCR hWidth (fun z => H z j) (fun z hz => (hBranch z hz).continuousAt.continuousWithinAt) hTrace
  refine ⟨hBank.1,hBank.2,?_⟩
  have hDiff : DifferentiableOn ℂ (fun z => H z j) G := fun z hz =>
    (hBranch z hz).differentiableAt.differentiableWithinAt
  exact hDiff.congr hBank.2

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_stopped_H_upper_K_trimmed_face_completion
