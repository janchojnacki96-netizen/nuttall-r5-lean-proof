import Nuttall.MomentXiUpperZeroEnumeration
import Nuttall.MomentRadiusGapThreshold
import Nuttall.MomentDeterminantWedge

namespace Nuttall

open Filter Set
open scoped Topology Classical

/-- Shift indices start at one: shift n selects the first n tagged
zeros in radius order. Count the gaps without shifting the denominator. -/
noncomputable def riemannRadiusGapShiftPrefix (R : ℕ → ℝ) (K : ℕ) : Finset ℕ :=
  ((Finset.range K).filter (fun i => R i<R (i+1))).map
    ⟨fun i => i+1,by intro i j h; change i+1=j+1 at h; omega⟩

theorem mem_riemannRadiusGapShiftPrefix (R : ℕ → ℝ) (K n : ℕ) :
    n∈riemannRadiusGapShiftPrefix R K ↔ n≤K ∧ ∃ i, n=i+1 ∧ strictRadiusGap R i := by
  classical
  rw [riemannRadiusGapShiftPrefix,Finset.mem_map]
  constructor
  · intro ⟨i,hi,he⟩
    obtain ⟨hK,hgap⟩ := Finset.mem_filter.mp hi
    change i+1=n at he
    exact ⟨by have H := Finset.mem_range.mp hK; omega, i,he.symm,hgap⟩
  · intro ⟨hK,i,he,hgap⟩
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hgap⟩,he.symm⟩

/-- The actual radius-gap shifts have the lower proportion obtained
from the actual simple-line height counts. The external proportion
and infinitude are explicit hypotheses, with multiplicities already
accounted for by the tags. -/
theorem riemann_gapShifts_eventually_proportion [Infinite RiemannUpperZeroTag]
    (c : ℝ)
    (hheight : ∀ ε : ℝ, 0<ε → ∀ᶠ V : ℝ in atTop,
      (c-ε)*((riemannUpperTagHeightSection riemannUpperTagRadiusEnumeration V).card:ℝ) ≤
        (((riemannUpperTagHeightSection riemannUpperTagRadiusEnumeration V).filter
          (fun i => riemannUpperTagSimpleLine (riemannUpperTagRadiusEnumeration i))).card:ℝ))
    (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ K : ℕ in atTop, c-ε≤
      ((riemannRadiusGapShiftPrefix (riemannUpperTagRadius ∘ riemannUpperTagRadiusEnumeration) K).card:ℝ)/
      (K:ℝ) := by
  classical
  let e := riemannUpperTagRadiusEnumeration
  let R := riemannUpperTagRadius ∘ e
  let γ := riemannUpperTagHeight ∘ e
  let S := fun i : ℕ => riemannUpperTagSimpleLine (e i)
  let H := riemannUpperTagHeightSection e
  have hh (V : ℝ) (i : ℕ) : i∈H V ↔ γ i≤V := mem_riemannUpperTagHeightSection e V i
  have hgeom (i : ℕ) : γ i≤R i := riemannUpperTagHeight_le_radius (e i)
  have hR := tendsto_radius_atTop_of_finite_height R γ hgeom H hh
  have hinj : Set.InjOn γ {i | S i} := by
    intro i hi j hj h
    exact e.injective (riemannUpperTagHeight_injOn_simpleLine hi hj h)
  have h := radius_gap_proportion_of_height R γ monotone_riemannUpperTagRadiusEnumeration hR hgeom S
    (fun i hi => riemannUpperTagRadius_eq_height_of_simpleLine hi)
    hinj H hh c hheight ε hε
  simpa only [riemannRadiusGapShiftPrefix,Finset.card_map] using h

/-- The manuscript's last row reduces to the actual simple-line
proportion and the strict-gap Cauchy estimate at the actual zeros. -/
theorem theta_radiusGaps_of_height_and_Cauchy [Infinite RiemannUpperZeroTag]
    (M : ℕ → ℝ) (c : ℝ)
    (hheight : ∀ ε : ℝ, 0<ε → ∀ᶠ V : ℝ in atTop,
      (c-ε)*((riemannUpperTagHeightSection riemannUpperTagRadiusEnumeration V).card:ℝ) ≤
        (((riemannUpperTagHeightSection riemannUpperTagRadiusEnumeration V).filter
          (fun i => riemannUpperTagSimpleLine (riemannUpperTagRadiusEnumeration i))).card:ℝ))
    (hCauchy : let R := riemannUpperTagRadius ∘ riemannUpperTagRadiusEnumeration
      ∀ i r : ℕ, strictRadiusGap R i →
        (12*M i)/(1-radiusGapRatio R i)^2 < (r:ℝ)+1 → 0<thetaMomentDeterminant (i+1) r) :
    let R := riemannUpperTagRadius ∘ riemannUpperTagRadiusEnumeration
    (∀ ε : ℝ, 0<ε → ∀ᶠ K : ℕ in atTop, c-ε≤((riemannRadiusGapShiftPrefix R K).card:ℝ)/(K:ℝ)) ∧
    (∀ i : ℕ, strictRadiusGap R i → ∃ r₀ : ℕ, ∀ r≥r₀, 0<thetaMomentDeterminant (i+1) r) := by
  dsimp only
  constructor
  · exact riemann_gapShifts_eventually_proportion c hheight
  · intro i hi
    exact eventually_positive_at_strictRadiusGap thetaMomentDeterminant _ M
      (Real.sqrt_nonneg _) hi (fun r hr => hCauchy i r hi hr)

#print axioms riemann_gapShifts_eventually_proportion
#print axioms theta_radiusGaps_of_height_and_Cauchy

end Nuttall
