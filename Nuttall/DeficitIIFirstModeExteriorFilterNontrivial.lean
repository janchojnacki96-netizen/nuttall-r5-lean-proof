import Nuttall.DeficitIIFirstModeRawCDPhysicalInfinity
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic

namespace Nuttall.DeficitII
open Complex Set Filter Nuttall.DeficitI Nuttall.DeficitI.TruncatedDeformation
open scoped Topology
noncomputable section

/-- The precise physical exterior filter used for the raw row limits
is genuinely nontrivial. The contour meets the real axis at at most
one point, so its complement contains arbitrarily large real points.
The contour itself is not asserted to be bounded. -/
theorem c110_physical_exterior_filter_neBot (a b : ℝ) (χ : ℝ → ℝ) :
    (cocompact ℂ ⊓ 𝓟 ((range (physicalMomentPoint a b χ))ᶜ)).NeBot := by
  constructor
  intro hbot
  have hd : Disjoint (cocompact ℂ) (𝓟 ((range (physicalMomentPoint a b χ))ᶜ)) :=
    disjoint_iff_inf_le.mpr hbot.le
  obtain ⟨K,hK,hComp⟩ := (Filter.disjoint_cocompact_left _).mp hd
  have hSub : (range (physicalMomentPoint a b χ))ᶜ ⊆ K :=
    Filter.mem_principal.mp hK
  obtain ⟨T,hT⟩ := (hComp.image Complex.continuous_re).bddAbove
  let R : ℝ := max T (max a (χ 0))+1
  have hOff : (R:ℂ) ∉ range (physicalMomentPoint a b χ) := by
    rintro ⟨y,hy⟩
    have him := congrArg Complex.im hy
    have hre := congrArg Complex.re hy
    by_cases h : y ∈ Ioo (-b) b
    · simp only [physicalMomentPoint,if_pos h,cartPoint_im,Complex.ofReal_im] at him
      simp only [physicalMomentPoint,if_pos h,cartPoint_re,Complex.ofReal_re] at hre
      rw [him] at hre
      have hh := (le_max_right a (χ 0)).trans (le_max_right T (max a (χ 0)))
      dsimp [R] at hre
      linarith only [hh,hre]
    · simp only [physicalMomentPoint,if_neg h,cartPoint_re,Complex.ofReal_re] at hre
      have hh := (le_max_left a (χ 0)).trans (le_max_right T (max a (χ 0)))
      dsimp [R] at hre
      linarith only [hh,hre]
  have hMem : R ∈ Complex.re '' K := ⟨(R:ℂ), hSub hOff, Complex.ofReal_re R⟩
  have hle := hT hMem
  have hh := le_max_left T (max a (χ 0))
  dsimp [R] at hle
  linarith only [hle,hh]

end
end Nuttall.DeficitII
