import Nuttall.DeficitIActualStoppedHUpperKTrimmedFaceCompletion

namespace Nuttall.DeficitI
open Complex Set Filter TruncatedDeformation CurvedQuarterRoot
open scoped Topology Matrix Interval
noncomputable section

set_option maxHeartbeats 900000 in
/-- A true in-disk K-neighbor face now contributes exactly its Cauchy
residue, or zero if it misses the pole. It uses the completed literal
same H on its entire closed face; this is a genuine local contribution,
not an exhaustion of the global stopped contour. -/
theorem actual_stopped_H_upper_K_trimmed_face_weighted_residue
    (E : Bool→CauchyLensEndpointAssemblyData) (Q : LensCommonCollar.Scales)
    (F : Bool→ℂ→ℂ) (q p : ℕ) (a b u h R lam d ε ρ : ℝ)
    (χ : ℝ→ℝ) (coef : Fin p→ℂ) (ell : ℂ)
    (west : Bool) {α β e : ℝ} (hαβ : α<β) (he : 0<e)
    (hLevels : Icc α β ⊆ Ioo (-b) b)
    (hWd : ∀ y∈Icc α β, a<χ y-e)
    (hχ : ContinuousOn χ (Icc α β)) (χ'' : ℝ→ℝ) (w : ℂ)
    (hD : ∀ y∈Icc α β, HasDerivAt χ (deriv χ y) y)
    (hD₁ : ContinuousOn (deriv χ) (Icc α β))
    (hD₂ : ∀ y∈Ioo α β, HasDerivAt (deriv χ) (χ'' y) y)
    (hTop : w.im≠β) (hBottom : w.im≠α) :

    let lo := fun y => if west then χ y-e else χ y
    let hi := fun y => if west then χ y else χ y+e
    let X : Fin 2→ℝ→ℝ := ![lo,hi]
    let X₁ : Fin 2→ℝ→ℝ := fun _ => deriv χ
    let G := physicalHorizontalStripFace X α β (0:Fin 1)
    let Gc := physicalClosedHorizontalStripFace X α β (0:Fin 1)
    let H := fun z => (d8ActualStoppedH E Q F q p a b u h R lam d ε ρ χ coef ell z).ofLp
    (∀ y∈Icc α β, ∃ H₀ : JumpAlgebra.Row2,
      Tendsto H (𝓝[betweenCuts a b χ] (cartPoint (χ y) y)) (𝓝 H₀) ∧
      Tendsto H (𝓝[rightPatch a b χ] (cartPoint (χ y) y)) (𝓝 H₀)) →
    (∀ z∈Gc, z.re≠χ z.im → ∀ j : Fin 2, AnalyticAt ℂ (fun v => H v j) z) →
    (∀ e, w.re≠X e w.im) →
    ∀ j : Fin 2,
      let L := physicalClosedBandFaceWeightedFlux X X₁ α β
        (fun _ => extendFrom G (fun z => H z j)) w (0:Fin 1)
      (w∈G → L=(2*(Real.pi:ℂ)*I)*H w j) ∧ (w∉G → L=0) := by
  intro lo hi X X₁ G Gc H hK hRegular hEdge j L
  have hD' (e₀ : Fin 2) (t : ℝ) (ht : t∈Icc α β) :
      HasDerivAt (X e₀) (X₁ e₀ t) t := by
    have htD := hD t ht
    fin_cases e₀ <;> cases west
    · exact htD
    · exact htD.sub_const e
    · exact htD.add_const e
    · exact htD
  have hOrder (t : ℝ) (_ : t∈Icc α β) : StrictMono (fun e₀ => X e₀ t) := by
    intro e₀ f₀ hef
    fin_cases e₀ <;> fin_cases f₀
    · exact (lt_irrefl _ hef).elim
    · cases west
      · exact lt_add_of_pos_right _ he
      · exact sub_lt_self _ he
    · exact ((by decide : ¬ (1:Fin 2) < 0) hef).elim
    · exact (lt_irrefl _ hef).elim
  let A := fun _ : Fin 1 => extendFrom G (fun z => H z j)
  obtain ⟨hClosed,hEq,hOpen⟩ :=
    actual_stopped_H_upper_K_trimmed_face_completion E Q F q p a b u h R lam d ε ρ χ coef ell
      west hαβ he hLevels hWd hχ hK hRegular j
  have hc (i : Fin 1) : ContinuousOn (A i) (physicalClosedHorizontalStripFace X α β i) := by
    have hi : i=0 := Subsingleton.elim _ _
    subst i
    exact hClosed
  have ho (i : Fin 1) : DifferentiableOn ℂ (A i) (physicalHorizontalStripFace X α β i) := by
    have hi : i=0 := Subsingleton.elim _ _
    subst i
    exact hOpen
  have h := physical_closed_height_band_face_weighted_flux hαβ.le X X₁ (fun _ => χ'') A w
    hD' (fun _ => hD₁) (fun _ => hD₂) hOrder hc ho hTop hBottom hEdge (0:Fin 1)
  change (w∈G → L=(2*(Real.pi:ℂ)*I)*A 0 w) ∧ (w∉G → L=0) at h
  refine ⟨?_,h.2⟩
  intro hw
  exact (h.1 hw).trans (congrArg (fun z : ℂ => (2*(Real.pi:ℂ)*I)*z) (hEq hw))

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_stopped_H_upper_K_trimmed_face_weighted_residue
