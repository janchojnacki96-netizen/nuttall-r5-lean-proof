import Nuttall.DeficitIIFirstModeAugmentedHomogeneousTerminal
import Nuttall.DeficitIIFirstModeFarStoppedRowRealAnalytic
import Mathlib.Data.Finset.Erase

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Metric Nuttall.DeficitI TruncatedDeformation CurvedRoot
open scoped Topology Matrix
noncomputable section
set_option autoImplicit false

/-- Recover vanishing at a real exterior point even if the growing
square calendar includes height zero. No analyticity across a source
is used; continuity at this off-carrier point suffices. -/
theorem firstMode_real_vanish_of_off_marked_heights
    (H : ℂ → D8Row) (F : Set ℂ) (marks : Finset ℝ) {x : ℝ}
    (hF : IsClosed F) (hx : (x:ℂ) ∉ F)
    (hC : ContinuousAt H (x:ℂ))
    (hZero : ∀ z, z ∉ F → z.im ∉ (marks : Set ℝ) → H z=0) :
    H (x:ℂ)=0 := by
  classical
  let w := fun t : ℝ => (x:ℂ)+(t:ℂ)*I
  have hw : Continuous w := by unfold w; fun_prop
  have hw₀ : w 0 = (x:ℂ) := by simp [w]
  have hwi (t : ℝ) : (w t).im = t := by simp [w,Complex.mul_im]
  have hlim : Tendsto w (𝓝[>] (0:ℝ)) (𝓝 (x:ℂ)) := by
    rw [←hw₀]
    exact hw.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hFavoid : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), w t ∉ F :=
    hlim.eventually (hF.isOpen_compl.mem_nhds hx)
  let M := (marks.erase 0 : Finset ℝ)
  have hO : IsOpen ((M : Set ℝ)ᶜ) := M.finite_toSet.isClosed.isOpen_compl
  have h0 : (0:ℝ) ∈ (M : Set ℝ)ᶜ := by simp [M]
  have hN : ∀ᶠ t : ℝ in 𝓝 (0:ℝ), t ∈ (M : Set ℝ)ᶜ := hO.mem_nhds h0
  have hn : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), t ∉ (M : Set ℝ) :=
    hN.filter_mono nhdsWithin_le_nhds
  have hp : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  have hZ : (fun t : ℝ => H (w t)) =ᶠ[𝓝[>] (0:ℝ)] (fun _ => (0:D8Row)) := by
    filter_upwards [hFavoid,hn,hp] with t ht htM ht0
    exact hZero (w t) ht (fun h => htM (by
      change t ∈ marks.erase 0
      have htM' : (w t).im ∈ marks := h
      rw [hwi] at htM'
      exact Finset.mem_erase.mpr ⟨ht0.ne',htM'⟩))
  exact tendsto_nhds_unique (hC.tendsto.comp hlim) (tendsto_const_nhds.congr' hZ.symm)

end
end Nuttall.DeficitII
