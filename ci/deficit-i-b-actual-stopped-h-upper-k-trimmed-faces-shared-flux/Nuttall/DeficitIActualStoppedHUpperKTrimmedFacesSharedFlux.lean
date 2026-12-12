import Nuttall.DeficitICauchyActualStoppedH
import Nuttall.DeficitICauchyPhysicalTrimmedFaceCompletion
import Nuttall.DeficitICurvedQuarterRoot

namespace Nuttall.DeficitI
open Complex Set Filter TruncatedDeformation CurvedQuarterRoot
open scoped Topology Matrix Interval
noncomputable section

/-- The actual shared K edge cancels between the two independently
completed physical in-disk faces. At each point on that edge the
common value is obtained from both full ordinary approach filters;
the possibly unrelated representative on K is never evaluated. -/
theorem actual_stopped_H_upper_K_trimmed_faces_shared_flux
    (E : Bool→CauchyLensEndpointAssemblyData) (Q : LensCommonCollar.Scales)
    (F : Bool→ℂ→ℂ) (q p : ℕ) (a b u h R lam d ε ρ : ℝ)
    (χ : ℝ→ℝ) (coef : Fin p→ℂ) (ell : ℂ)
    {α β e : ℝ} (hαβ : α<β) (he : 0<e)
    (hLevels : Icc α β ⊆ Ioo (-b) b)
    (hWd : ∀ y∈Icc α β, a<χ y-e)
    (hχ : ContinuousOn χ (Icc α β)) :
    let XW : Fin 2→ℝ→ℝ := ![fun y => χ y-e,χ]
    let XE : Fin 2→ℝ→ℝ := ![χ,fun y => χ y+e]
    let GW := physicalHorizontalStripFace XW α β (0:Fin 1)
    let GE := physicalHorizontalStripFace XE α β (0:Fin 1)
    let H := fun z => (d8ActualStoppedH E Q F q p a b u h R lam d ε ρ χ coef ell z).ofLp
    (∀ y∈Icc α β, ∃ H₀ : JumpAlgebra.Row2,
      Tendsto H (𝓝[betweenCuts a b χ] (cartPoint (χ y) y)) (𝓝 H₀) ∧
      Tendsto H (𝓝[rightPatch a b χ] (cartPoint (χ y) y)) (𝓝 H₀)) →
    ∀ j : Fin 2,
      let W := extendFrom GW (fun z => H z j)
      let G := extendFrom GE (fun z => H z j)
      (∀ y∈Icc α β, W (cartPoint (χ y) y)=G (cartPoint (χ y) y)) ∧
      ∀ w : ℂ,
        graphUpward (fun z => W z/(z-w)) α β χ (deriv χ)=
          graphUpward (fun z => G z/(z-w)) α β χ (deriv χ) := by
  intro XW XE GW GE H hK j W G
  have hSubW : GW⊆betweenCuts a b χ := by
    intro z hz
    change z.im∈Ioo α β ∧ z.re∈Ioo (χ z.im-e) (χ z.im) at hz
    exact ⟨hLevels (Ioo_subset_Icc_self hz.1),
      (hWd _ (Ioo_subset_Icc_self hz.1)).trans hz.2.1,hz.2.2⟩
  have hSubE : GE⊆rightPatch a b χ := by
    intro z hz
    change z.im∈Ioo α β ∧ z.re∈Ioo (χ z.im) (χ z.im+e) at hz
    have ha := (hWd _ (Ioo_subset_Icc_self hz.1)).trans (sub_lt_self _ he)
    exact ⟨hLevels (Ioo_subset_Icc_self hz.1),ha.trans hz.2.1,hz.2.1⟩
  have hEq (y : ℝ) (hy : y∈Icc α β) :
      W (cartPoint (χ y) y)=G (cartPoint (χ y) y) := by
    let k := cartPoint (χ y) y
    have hKW : k∈physicalClosedHorizontalStripFace XW α β (0:Fin 1) := by
      change k.im∈Icc α β ∧ k.re∈Icc (χ k.im-e) (χ k.im)
      rw [show k.re=χ y from cartPoint_re _ _,show k.im=y from cartPoint_im _ _]
      exact ⟨hy,(sub_lt_self _ he).le,le_rfl⟩
    have hKE : k∈physicalClosedHorizontalStripFace XE α β (0:Fin 1) := by
      change k.im∈Icc α β ∧ k.re∈Icc (χ k.im) (χ k.im+e)
      rw [show k.re=χ y from cartPoint_re _ _,show k.im=y from cartPoint_im _ _]
      exact ⟨hy,le_rfl,(lt_add_of_pos_right _ he).le⟩
    have hCloW : k∈closure GW :=
      physical_closed_band_face_subset_closure XW hαβ (0:Fin 1)
        (hχ.sub continuousOn_const) hχ (fun _ _ => sub_lt_self _ he) hKW
    have hCloE : k∈closure GE :=
      physical_closed_band_face_subset_closure XE hαβ (0:Fin 1)
        hχ (hχ.add continuousOn_const) (fun _ _ => lt_add_of_pos_right _ he) hKE
    obtain ⟨H₀,hWk,hEk⟩ := hK y hy
    have hj : Tendsto (fun v : JumpAlgebra.Row2 => v j) (𝓝 H₀) (𝓝 (H₀ j)) :=
      (continuous_apply j).continuousAt
    have hw : Tendsto (fun z => H z j) (𝓝[GW] k) (𝓝 (H₀ j)) :=
      (hj.comp hWk).mono_left (nhdsWithin_mono k hSubW)
    have he' : Tendsto (fun z => H z j) (𝓝[GE] k) (𝓝 (H₀ j)) :=
      (hj.comp hEk).mono_left (nhdsWithin_mono k hSubE)
    exact (extendFrom_eq hCloW hw).trans (extendFrom_eq hCloE he').symm
  refine ⟨hEq,?_⟩
  intro w
  unfold graphUpward
  apply intervalIntegral.integral_congr
  intro y hy
  rw [uIcc_of_le hαβ.le] at hy
  let k := (χ y:ℂ)+(y:ℂ)*I
  have h := hEq y hy
  have hk : cartPoint (χ y) y = k := by
    change (χ y:ℂ)+I*(y:ℂ) = (χ y:ℂ)+(y:ℂ)*I
    rw [mul_comm I (y:ℂ)]
  rw [hk] at h
  change ((↑(deriv χ y):ℂ)+I)*(W k/(k-w)) = ((↑(deriv χ y):ℂ)+I)*(G k/(k-w))
  rw [h]

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_stopped_H_upper_K_trimmed_faces_shared_flux
