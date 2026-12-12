import Nuttall.DeficitIActualStoppedHSortedFaceCompletion

namespace Nuttall.DeficitI
open Complex Set Filter MeasureTheory LensCommonCollar TruncatedDeformation
open scoped Topology Interval
noncomputable section

/-- The two completed adjacent faces take the supplied *ordinary*
bank values on the same sorted edge.  In particular if an
artificial interface's two genuine banks agree, the arbitrary
value of H on the interface is not used. -/
theorem actual_stopped_H_sorted_edge_values_of_ordinary_banks
    (E : Bool → CauchyLensEndpointAssemblyData) (Q : Scales) (F : Bool → ℂ → ℂ)
    (q p : ℕ) (a b u h R lam d ε ρ : ℝ) (χ : ℝ → ℝ) (c : Fin p → ℂ) (ell : ℂ)
    (k : Fin 2) {n : ℕ} (X : Fin (n+2) → ℝ → ℝ) (i : Fin n)
    {α β : ℝ} (hαβ : α < β)
    (hX : ∀ e, ContinuousOn (X e) (Icc α β))
    (hO : ∀ t∈Icc α β, StrictMono (fun e => X e t))
    {y : ℝ} (hy : y∈Icc α β) (west east : ℂ) :
    let H := fun z => (d8ActualStoppedH E Q F q p a b u h R lam d ε ρ χ c ell z).ofLp k
    let mid := i.castSucc.succ
    let P := cartPoint (X mid y) y
    let U := physicalHorizontalStripFace X α β i.castSucc
    let V := physicalHorizontalStripFace X α β i.succ
    Tendsto H (𝓝[{z : ℂ | z.re<X mid z.im}] P) (𝓝 west) →
    Tendsto H (𝓝[{z : ℂ | X mid z.im<z.re}] P) (𝓝 east) →
    extendFrom U H P=west ∧ extendFrom V H P=east := by
  intro H mid P U V hW hE
  have he : mid=i.succ.castSucc := Fin.ext rfl
  have hWcl : P ∈ physicalClosedHorizontalStripFace X α β i.castSucc := by
    have h : i.castSucc.castSucc ≤ mid := by
      change i.val ≤ i.val+1
      omega
    change P.im ∈ Icc α β ∧ P.re ∈ Icc (X i.castSucc.castSucc P.im) (X mid P.im)
    rw [show P.im=y from cartPoint_im _ _,show P.re=X mid y from cartPoint_re _ _]
    exact ⟨hy,⟨(hO y hy).monotone h,le_rfl⟩⟩
  have hEcl : P ∈ physicalClosedHorizontalStripFace X α β i.succ := by
    have h : mid ≤ i.succ.succ := by
      change i.val+1 ≤ i.val+2
      omega
    change P.im ∈ Icc α β ∧ P.re ∈ Icc (X i.succ.castSucc P.im) (X i.succ.succ P.im)
    rw [show P.im=y from cartPoint_im _ _,show P.re=X mid y from cartPoint_re _ _,←he]
    exact ⟨hy,⟨le_rfl,(hO y hy).monotone h⟩⟩
  have hWidth (e : Fin (n+1)) (t : ℝ) (ht : t∈Icc α β) : X e.castSucc t < X e.succ t :=
    hO t ht (show e.castSucc<e.succ from by change e.val<e.val+1; omega)
  have hWU : U ⊆ {z : ℂ | z.re<X mid z.im} := fun z hz => hz.2.2
  have hEV : V ⊆ {z : ℂ | X mid z.im<z.re} := by
    intro z hz
    change X mid z.im<z.re
    rw [he]
    exact hz.2.1
  have hA := physical_closed_band_face_subset_closure X hαβ i.castSucc
    (hX _) (hX _) (hWidth _) hWcl
  have hB := physical_closed_band_face_subset_closure X hαβ i.succ
    (hX _) (hX _) (hWidth _) hEcl
  exact ⟨extendFrom_eq hA (hW.mono_left (nhdsWithin_mono _ hWU)),
    extendFrom_eq hB (hE.mono_left (nhdsWithin_mono _ hEV))⟩

/-- Ordinary same-germ values cancel the artificial sorted face
edge in the exact weighted Cauchy flux. -/
theorem actual_stopped_H_sorted_artificial_edge_flux_zero
    (E : Bool → CauchyLensEndpointAssemblyData) (Q : Scales) (F : Bool → ℂ → ℂ)
    (q p : ℕ) (a b u h R lam d ε ρ : ℝ) (χ : ℝ → ℝ) (c : Fin p → ℂ) (ell : ℂ)
    (k : Fin 2) {n : ℕ} (X X₁ : Fin (n+2) → ℝ → ℝ) (i : Fin n)
    {α β : ℝ} (hαβ : α < β)
    (hX : ∀ e, ContinuousOn (X e) (Icc α β))
    (hO : ∀ t∈Icc α β, StrictMono (fun e => X e t)) (pole : ℂ) :
    let H := fun z => (d8ActualStoppedH E Q F q p a b u h R lam d ε ρ χ c ell z).ofLp k
    let mid := i.castSucc.succ
    let G := fun j => extendFrom (physicalHorizontalStripFace X α β j) H
    (∀ y∈Icc α β, ∃ v : ℂ,
      Tendsto H (𝓝[{z : ℂ | z.re<X mid z.im}] (cartPoint (X mid y) y)) (𝓝 v) ∧
      Tendsto H (𝓝[{z : ℂ | X mid z.im<z.re}] (cartPoint (X mid y) y)) (𝓝 v)) →
    graphUpward (fun z => G i.castSucc z/(z-pole)) α β (X mid) (X₁ mid) -
      graphUpward (fun z => G i.succ z/(z-pole)) α β (X i.succ.castSucc) (X₁ i.succ.castSucc) = 0 := by
  intro H mid G hSame
  have he : mid=i.succ.castSucc := Fin.ext rfl
  have hEq : graphUpward (fun z => G i.castSucc z/(z-pole)) α β (X mid) (X₁ mid) =
      graphUpward (fun z => G i.succ z/(z-pole)) α β (X mid) (X₁ mid) := by
    unfold graphUpward
    apply intervalIntegral.integral_congr
    intro y hy
    have hy' : y∈Icc α β := by simpa only [uIcc_of_le hαβ.le] using hy
    obtain ⟨v,hA,hB⟩ := hSame y hy'
    have hbanks := actual_stopped_H_sorted_edge_values_of_ordinary_banks
      E Q F q p a b u h R lam d ε ρ χ c ell k X i hαβ hX hO hy' v v hA hB
    have hBank : G i.castSucc (cartPoint (X mid y) y) = G i.succ (cartPoint (X mid y) y) :=
      hbanks.1.trans hbanks.2.symm
    have hp : cartPoint (X mid y) y = (X mid y:ℂ)+(y:ℂ)*I := by
      unfold cartPoint
      ring
    rw [hp] at hBank
    simp only [hBank]
  rw [←he,hEq,sub_self]

end
end Nuttall.DeficitI
