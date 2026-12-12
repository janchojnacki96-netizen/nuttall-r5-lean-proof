import Nuttall.DeficitICauchyLensCollarTurnGap

/-! Actual internal node contacts of one clipped endpoint lip.
They follow from the original common radial parameter, without
any claim that the angular turn is monotone in physical height. -/

noncomputable section

open Complex Set Metric
open Nuttall.DeficitI.LensEndpointAngles

namespace Nuttall.DeficitI

/-- The entire verified radial lip on its clipped parameter interval
has no self-repetition. The norm of the model coordinate is its
parameter, and the exact same physical inverse is one-to-one on the
actual model disk. -/
theorem PhysicalEndpointInverseCertificate.lensTransition_injOn
    {A : ℂ} {F : ℂ → ℂ} {R S dlo dhi K ρ c₁ C₁ start stop : ℝ}
    (D : PhysicalEndpointInverseCertificate A F R S dlo dhi K) (bank : Bool)
    (hStart : 0 ≤ start) (hStop : stop ≤ S) :
    InjOn (fun t => D.Z (lensTransition ρ c₁ C₁ bank t)) (Icc start stop) := by
  let ℓ := lensTransition ρ c₁ C₁ bank
  have hN (t : ℝ) (ht : t ∈ Icc start stop) : ‖ℓ t‖ = t :=
    lensPoint_norm t bank _ (hStart.trans ht.1)
  have hD (t : ℝ) (ht : t ∈ Icc start stop) : ℓ t ∈ closedBall (0 : ℂ) S := by
    rw [mem_closedBall,dist_zero_right,hN t ht]
    exact ht.2.trans hStop
  intro s hs t ht he
  have H := congrArg (fun z => F (z-A)) he
  have hLs := (D.right _ (hD s hs)).2
  have hLt := (D.right _ (hD t ht)).2
  have hEq : ℓ s = ℓ t := hLs.symm.trans (H.trans hLt)
  exact (hN s hs).symm.trans ((congrArg norm hEq).trans (hN t ht))

/-- Both native parents have the exact actual same-bank left node.
The old collar cannot meet the later parallel branch. These are
closed geometric incidences; the seam itself is retained as a node. -/
theorem PhysicalEndpointInverseCertificate.lensCollarTurn_native_node_intersections
    {A : ℂ} {F : ℂ → ℂ} {R S dlo dhi K ρ c₁ C₁ start stop : ℝ}
    (D : PhysicalEndpointInverseCertificate A F R S dlo dhi K) (bank : Bool)
    (hρ : 0 < ρ) (hc : 0 < c₁) (hC : 0 < C₁) (hSmall : 2*c₁ ≤ C₁)
    (hStart₀ : 0 ≤ start) (hStart : start ≤ C₁*ρ)
    (hStop : 2*(C₁*ρ) ≤ stop) (hS : stop ≤ S) :
    let d := C₁*ρ
    let F₀ := D.Z '' (lensRay bank '' Icc start d)
    let T := D.Z '' (lensTransition ρ c₁ C₁ bank '' Icc d (2*d))
    let P := D.Z '' (lensHorizontal (c₁*ρ) bank '' Icc (2*d) stop)
    (F₀ ∩ T = {D.Z (lensRay bank d)}) ∧ Disjoint F₀ P := by
  intro d F₀ T P
  let ℓ := lensTransition ρ c₁ C₁ bank
  let U (t : ℝ) := D.Z (ℓ t)
  have hd : 0 < d := mul_pos hC hρ
  have hD₂ : d < 2*d := by linarith only [hd]
  have hInj : InjOn U (Icc start stop) := D.lensTransition_injOn bank hStart₀ hS
  have hFI : U '' Icc start d = F₀ := by
    calc
      _ = (fun t => D.Z (lensRay bank t)) '' Icc start d := by
        apply Set.image_congr
        intro t ht
        exact congrArg D.Z (lensTransition_left_join ρ c₁ C₁ t bank hd ht.2).1
      _ = _ := Set.image_comp D.Z (lensRay bank) (Icc start d)
  have hTI : U '' Icc d (2*d) = T := Set.image_comp D.Z ℓ (Icc d (2*d))
  have hPI : U '' Icc (2*d) stop = P := by
    calc
      _ = (fun t => D.Z (lensHorizontal (c₁*ρ) bank t)) '' Icc (2*d) stop := by
        apply Set.image_congr
        intro t ht
        exact congrArg D.Z (lensTransition_right_value_D ρ c₁ C₁ t bank hρ hc hC hSmall ht.1).1
      _ = _ := Set.image_comp D.Z (lensHorizontal (c₁*ρ) bank) (Icc (2*d) stop)
  have hFSub : Icc start d ⊆ Icc start stop :=
    fun _ ht => ⟨ht.1,ht.2.trans (hD₂.le.trans hStop)⟩
  have hTSub : Icc d (2*d) ⊆ Icc start stop :=
    fun _ ht => ⟨hStart.trans ht.1,ht.2.trans hStop⟩
  have hPSub : Icc (2*d) stop ⊆ Icc start stop :=
    fun _ ht => ⟨(hStart.trans hD₂.le).trans ht.1,ht.2⟩
  have hFT : Icc start d ∩ Icc d (2*d) = {d} := by
    ext t
    constructor
    · intro ht
      exact mem_singleton_iff.mpr (le_antisymm ht.1.2 ht.2.1)
    · intro ht
      rw [mem_singleton_iff.mp ht]
      exact ⟨⟨hStart,le_rfl⟩,⟨le_rfl,hD₂.le⟩⟩
  have hFP : Icc start d ∩ Icc (2*d) stop = ∅ := by
    ext t
    constructor
    · intro ht
      exact False.elim ((not_le_of_gt hD₂) (ht.2.1.trans ht.1.2))
    · intro ht
      have H : False := by simpa using ht
      exact H.elim
  constructor
  · rw [←hFI,←hTI,←hInj.image_inter hFSub hTSub,hFT,Set.image_singleton]
    exact congrArg (fun z : ℂ => ({z} : Set ℂ))
      (congrArg D.Z (lensTransition_left_join ρ c₁ C₁ d bank hd le_rfl).1)
  · rw [Set.disjoint_iff_inter_eq_empty,←hFI,←hPI,←hInj.image_inter hFSub hPSub,hFP,Set.image_empty]

end Nuttall.DeficitI
