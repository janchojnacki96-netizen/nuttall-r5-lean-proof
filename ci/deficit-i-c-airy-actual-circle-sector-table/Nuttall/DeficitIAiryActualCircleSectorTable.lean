import Nuttall.DeficitIAiryWideSectorBounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! The literal four-sector Airy table in the upper-oriented chart.
Neither the open-lens row S classifier nor the varying exit-shift
wedge is used to choose an Airy sector. -/
namespace Nuttall.DeficitI

open Complex Set Filter
open Nuttall.DeficitI.Airy Nuttall.DeficitI.Airy.Saddle
open scoped Topology ComplexConjugate

noncomputable section

set_option autoImplicit false

/-- The upper physical tip uses its chart directly. For the lower
tip, the upper table takes the conjugate model point *before*
reflecting the resulting parametrix. -/
def d7UpperModelPoint (tipUpper : Bool) (l : ℂ) : ℂ :=
  if tipUpper then l else conj l

/-- Table of the four sectors in §8; threshold equality is assigned
to the following angular interval. The exact rays are exceptional
for the single-sector open germ and are not claimed continuous. -/
def d7CircleTableSector (θ : ℝ) : Sector :=
  if θ< -(2*Real.pi/3) then .lowerLeft
  else if θ<0 then .lowerRight
  else if θ<2*Real.pi/3 then .upperRight
  else .upperLeft

theorem d7CircleTableSector_angle {θ : ℝ}
    (hlo : -Real.pi≤θ) (hhi : θ≤Real.pi) :
    d7SectorAngle (d7CircleTableSector θ) θ := by
  unfold d7CircleTableSector
  split_ifs with hL h0 hR
  · exact ⟨hlo,hL.le⟩
  · exact ⟨le_of_not_gt hL,h0.le⟩
  · exact ⟨le_of_not_gt h0,hR.le⟩
  · exact ⟨le_of_not_gt hR,hhi⟩

private theorem d7CircleTableComparison_eventually_iff
    {α : Type*} [TopologicalSpace α] {arg : α→ℝ} {w : α} (c : ℝ)
    (h : ContinuousAt arg w) (hne : arg w≠c) :
    ∀ᶠ z in 𝓝 w, (arg z<c ↔ arg w<c) := by
  by_cases H : arg w<c
  · have hNear : ∀ᶠ z in 𝓝 w, arg z<c := h.tendsto.eventually (Iio_mem_nhds H)
    filter_upwards [hNear] with z hz
    exact iff_of_true hz H
  · have h' : c<arg w := lt_of_le_of_ne (le_of_not_gt H) (fun he => hne he.symm)
    have hNear : ∀ᶠ z in 𝓝 w, c<arg z := h.tendsto.eventually (Ioi_mem_nhds h')
    filter_upwards [hNear] with z hz
    exact iff_of_false hz.not_gt H

/-- Restricting this planar germ to either side of a regular circle
uses the same ordinary sector in the Airy table. Angles at the three
finite exceptional ray levels are excluded. -/
theorem d7CircleTableSector_eventually_const
    {α : Type*} [TopologicalSpace α] {arg : α→ℝ} {w : α}
    (h : ContinuousAt arg w) (hL : arg w≠ -(2*Real.pi/3))
    (h0 : arg w≠0) (hR : arg w≠2*Real.pi/3) :
    ∀ᶠ z in 𝓝 w, d7CircleTableSector (arg z)=d7CircleTableSector (arg w) := by
  filter_upwards [d7CircleTableComparison_eventually_iff _ h hL,
    d7CircleTableComparison_eventually_iff _ h h0,
    d7CircleTableComparison_eventually_iff _ h hR] with z hzL hz0 hzR
  simp only [d7CircleTableSector,hzL,hz0,hzR]

theorem d7UpperModelPoint_slit_and_arg (tipUpper : Bool) {l : ℂ}
    (hl : l∈Complex.slitPlane) :
    d7UpperModelPoint tipUpper l∈Complex.slitPlane ∧
      (d7UpperModelPoint tipUpper l).arg=(if tipUpper then 1 else -1)*l.arg := by
  cases tipUpper with
  | false =>
    constructor
    · simp only [d7UpperModelPoint,Bool.false_eq_true,ite_false,Complex.mem_slitPlane_iff]
      rcases Complex.mem_slitPlane_iff.1 hl with h|h
      · left; simpa using h
      · right; simpa using h
    · simp [d7UpperModelPoint,Complex.arg_conj,Complex.slitPlane_arg_ne_pi hl]
  | true =>
    simp [d7UpperModelPoint,hl]

/-- The phase angle and polar condition of the D7 matching table
use the same upper-oriented l and the literal ζ=q^(2/3)l.
Positive real scaling does not switch principal branches. -/
theorem d7Circle_upper_model_scaled_table_guards
    (tipUpper : Bool) {l : ℂ} (hl : l∈Complex.slitPlane) {q : ℝ} (hq : 0<q) :
    let lU := d7UpperModelPoint tipUpper l
    let ζ := ((q^(2/3:ℝ):ℝ):ℂ)*lU
    ζ∈Complex.slitPlane ∧ ζ.arg=lU.arg ∧
      d7SectorAngle (d7CircleTableSector lU.arg) lU.arg ∧
      ζ=(‖ζ‖:ℂ)*d7Phase lU.arg := by
  intro lU ζ
  have hlU : lU∈Complex.slitPlane := (d7UpperModelPoint_slit_and_arg tipUpper hl).1
  have hqR := Real.rpow_pos_of_pos hq (2/3:ℝ)
  have hArg : ζ.arg=lU.arg := Complex.arg_real_mul lU hqR
  have hζ₀ : ζ≠0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hqR.ne') (Complex.slitPlane_ne_zero hlU)
  have hζ : ζ∈Complex.slitPlane := Complex.mem_slitPlane_iff_arg.2
    ⟨by rw [hArg]; exact Complex.slitPlane_arg_ne_pi hlU,hζ₀⟩
  refine ⟨hζ,hArg,d7CircleTableSector_angle (Complex.neg_pi_lt_arg lU).le (Complex.arg_le_pi lU),?_⟩
  unfold d7Phase
  rw [←hArg]
  exact (Complex.norm_mul_exp_arg_mul_I ζ).symm

end

#print axioms Nuttall.DeficitI.d7CircleTableSector_angle
#print axioms Nuttall.DeficitI.d7CircleTableSector_eventually_const
#print axioms Nuttall.DeficitI.d7UpperModelPoint_slit_and_arg
#print axioms Nuttall.DeficitI.d7Circle_upper_model_scaled_table_guards

end Nuttall.DeficitI
