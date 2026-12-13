import Nuttall.DeficitIIFirstModeObliqueFlux
import Nuttall.DeficitICauchyPhysicalTrimmedFaceCompletion

namespace Nuttall.DeficitII

open Complex Set Filter MeasureTheory
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation

open scoped Topology Interval

noncomputable section

set_option autoImplicit false

/-- Weight-independent identification of the
    two actual completed edge values.

    No continuity of the completed faces
    and no prescribed value of H on the seam. -/
theorem native_row_sorted_edge_values
    {n : ℕ}
    (H : ℂ → ℂ)
    (X : Fin (n+2) → ℝ → ℝ)
    (i : Fin n)
    {α β : ℝ} (hαβ : α < β)
    (hX : ∀ e, ContinuousOn (X e) (Icc α β))
    (hOrd : ∀ y ∈ Icc α β,
      StrictMono (fun e => X e y))
    {y : ℝ} (hy : y ∈ Icc α β)
    (west east : ℂ) :

    let mid := i.castSucc.succ
    let P := cartPoint (X mid y) y

    let U := physicalHorizontalStripFace
      X α β i.castSucc

    let V := physicalHorizontalStripFace
      X α β i.succ

    Tendsto H
      (𝓝[{z : ℂ | z.re<X mid z.im}] P)
      (𝓝 west) →

    Tendsto H
      (𝓝[{z : ℂ | X mid z.im<z.re}] P)
      (𝓝 east) →

    extendFrom U H P=west ∧
      extendFrom V H P=east := by

  intro mid P U V hW hE

  have he : mid=i.succ.castSucc := Fin.ext rfl

  have hWcl :
      P ∈ physicalClosedHorizontalStripFace
        X α β i.castSucc := by

    have h : i.castSucc.castSucc ≤ mid := by
      change i.val ≤ i.val+1
      omega

    change P.im ∈ Icc α β ∧
      P.re ∈ Icc
        (X i.castSucc.castSucc P.im)
        (X mid P.im)

    rw [show P.im=y from cartPoint_im _ _,
        show P.re=X mid y from cartPoint_re _ _]

    exact ⟨hy,⟨(hOrd y hy).monotone h,le_rfl⟩⟩

  have hEcl :
      P ∈ physicalClosedHorizontalStripFace
        X α β i.succ := by

    have h : mid ≤ i.succ.succ := by
      change i.val+1 ≤ i.val+2
      omega

    change P.im ∈ Icc α β ∧
      P.re ∈ Icc
        (X i.succ.castSucc P.im)
        (X i.succ.succ P.im)

    rw [show P.im=y from cartPoint_im _ _,
        show P.re=X mid y from cartPoint_re _ _,
        ←he]

    exact ⟨hy,⟨le_rfl,(hOrd y hy).monotone h⟩⟩

  have hWidth (e : Fin (n+1)) (t : ℝ)
      (ht : t ∈ Icc α β) :
      X e.castSucc t < X e.succ t :=
    hOrd t ht (show e.castSucc<e.succ from by
      change e.val<e.val+1
      omega)

  have hWU :
      U ⊆ {z : ℂ | z.re<X mid z.im} :=
    fun z hz => hz.2.2

  have hEV :
      V ⊆ {z : ℂ | X mid z.im<z.re} := by
    intro z hz
    change X mid z.im<z.re
    rw [he]
    exact hz.2.1

  have hA :=
    physical_closed_band_face_subset_closure
      X hαβ i.castSucc
      (hX _) (hX _) (hWidth _) hWcl

  have hB :=
    physical_closed_band_face_subset_closure
      X hαβ i.succ
      (hX _) (hX _) (hWidth _) hEcl

  exact ⟨
    extendFrom_eq hA
      (hW.mono_left (nhdsWithin_mono _ hWU)),
    extendFrom_eq hB
      (hE.mono_left (nhdsWithin_mono _ hEV))⟩

/-- Artificial-edge cancellation BEFORE
    completing the whole band.

    Both faces retain their original
    physical upward parameterization. -/
theorem native_row_sorted_artificial_edge_flux_zero
    {n : ℕ}
    (H : ℂ → ℂ)
    (X X₁ : Fin (n+2) → ℝ → ℝ)
    (i : Fin n)
    {α β : ℝ} (hαβ : α < β)
    (hX : ∀ e, ContinuousOn (X e) (Icc α β))
    (hOrd : ∀ y ∈ Icc α β,
      StrictMono (fun e => X e y))
    (pole : ℂ)
    (hBanks : B19cCommonBanks H X i α β) :

    let F := fun j : Fin (n+1) =>
      extendFrom
        (physicalHorizontalStripFace X α β j) H

    graphUpward
      (fun z => F i.castSucc z/(z-pole))
      α β (X i.castSucc.succ)
        (X₁ i.castSucc.succ) -

    graphUpward
      (fun z => F i.succ z/(z-pole))
      α β (X i.succ.castSucc)
        (X₁ i.succ.castSucc) = 0 := by

  intro F

  let mid := i.castSucc.succ

  have he : mid=i.succ.castSucc := Fin.ext rfl

  have hEq :
      graphUpward
        (fun z => F i.castSucc z/(z-pole))
        α β (X mid) (X₁ mid) =
      graphUpward
        (fun z => F i.succ z/(z-pole))
        α β (X mid) (X₁ mid) := by

    unfold graphUpward

    apply intervalIntegral.integral_congr

    intro y hy

    have hy' : y ∈ Icc α β := by
      simpa only [uIcc_of_le hαβ.le] using hy

    obtain ⟨v,hW,hE⟩ := hBanks y hy'

    have hb :=
      native_row_sorted_edge_values
        H X i hαβ hX hOrd hy' v v hW hE

    have hBank :
        F i.castSucc (cartPoint (X mid y) y) =
        F i.succ (cartPoint (X mid y) y) :=
      hb.1.trans hb.2.symm

    have hp :
        cartPoint (X mid y) y =
          (X mid y:ℂ)+(y:ℂ)*I := by
      unfold cartPoint
      ring

    rw [hp] at hBank

    simp only [hBank]

  rw [←he,hEq,sub_self]

end
end Nuttall.DeficitII
