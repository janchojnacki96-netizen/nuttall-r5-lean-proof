import Nuttall.DeficitIIFirstModeNativeMiddleFlux

namespace Nuttall.DeficitII
open Complex Set Nuttall.DeficitI
noncomputable section
set_option autoImplicit false

/-- On the exact arclength interval between the two inverse images,
the actual middle height map stays inside the trimmed height band and
the supplied inverse is also a left inverse. No orientation guessed
from a closed-image equality. -/
theorem firstMode_native_middle_height_inverse_on_trim
    (G : D10ActualStoppedContour)
    (right : Bool) (splice : Option Bool)
    (child : Fin (G.R right (Sum.inr splice)).cells.count)
    {g : ℝ → ℝ} {a b speed α β l r : ℝ}
    (B : CauchyPhysicalGraphHeightBudget
      (G.R right (Sum.inr splice)).parentPoint g
      (G.R right (Sum.inr splice)).parentLength a b speed)
    (inv : ℝ → ℝ) (hαβ : α ≤ β) :
    let i : D8StoppedArcIndex G.E G.N G.R := ⟨Sum.inr (right,Sum.inr splice),child⟩
    let A := d10StoppedSource G.E G.N G.R i
    Ioo l r ⊆ A.support →
    (∀ y∈Icc α β, inv y∈Ioo l r ∧ (A.point (inv y)).im=y) →
    inv α ≤ inv β ∧
    ∀ s∈Icc (inv α) (inv β), s∈Ioo l r ∧
      (A.point s).im∈Icc α β ∧ inv (A.point s).im=s := by
  intro i A hSupport hInv
  let Rm := G.R right (Sum.inr splice)
  have hc : CauchyNativeParentArcCell A Rm.parentPoint Rm.parentTangent
      Rm.parentLength (Rm.start child) Rm.curvature Rm.length := Rm.chart child
  have hm := native_height_child_strictMono B hc
  obtain ⟨hα,hA⟩ := hInv α ⟨le_rfl,hαβ⟩
  obtain ⟨hβ,hB⟩ := hInv β ⟨hαβ,le_rfl⟩
  have hOrder : inv α ≤ inv β := by
    by_contra! hn
    have hh := hm (hSupport hβ) (hSupport hα) hn
    exact (not_lt_of_ge hαβ) (by simpa only [hA,hB] using hh)
  refine ⟨hOrder,?_⟩
  intro s hs
  have hsI : s∈Ioo l r := ⟨hα.1.trans_le hs.1,hs.2.trans_lt hβ.2⟩
  have hsY : (A.point s).im∈Icc α β := by
    exact ⟨by simpa only [hA] using hm.monotoneOn (hSupport hα) (hSupport hsI) hs.1,
      by simpa only [hB] using hm.monotoneOn (hSupport hsI) (hSupport hβ) hs.2⟩
  obtain ⟨ht,hEq⟩ := hInv (A.point s).im hsY
  exact ⟨hsI,hsY,hm.injOn (hSupport ht) (hSupport hsI) hEq⟩

end
end Nuttall.DeficitII
