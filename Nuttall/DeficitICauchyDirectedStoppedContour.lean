import Nuttall.DeficitICauchyLensEndpointCarrier
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

/-! The stopped physical contour keeps the two native endpoint
frames, each bank's genuine finite continuation, and the two
actual upward orientations. Finite node contacts become a null set
in each native arclength support before applying the existing normal
approach theorem. No boundary operator is constructed here. -/

noncomputable section

open Complex Set MeasureTheory Filter
open scoped Topology

namespace Nuttall.DeficitI

/-- Continuation cells retain either the original inward radial
parameter of their tip or the original increasing physical height. -/
inductive D8StoppedContinuationDirection where
  | radial (upper : Bool)
  | height

/-- One common finite label type; bank labels are not collapsed at
their common nodes. The extra finite type can index actual cells. -/
abbrev D8StoppedContourIndex (ι : Type*) :=
  (Bool × CauchyLensEndpointPiece) ⊕ (Bool × ι)

def d8StoppedContourSource {ι : Type*}
    (E : Bool → CauchyLensEndpointAssemblyData) (M : Bool → ι → CauchyAnalyticSource) :
    D8StoppedContourIndex ι → CauchyAnalyticSource
  | .inl (tip,k) => (E tip).analyticSource k
  | .inr (bank,k) => M bank k

/-- Both lips run upward: the lower radial chart is forward and
the upper is reversed. Outward ray parameters have the opposite
schedule. Circle signs come from the chosen physical jump convention. -/
def d8StoppedContourOrientation {ι : Type*}
    (circle : Bool → ℝ) (kind : Bool → ι → D8StoppedContinuationDirection) :
    D8StoppedContourIndex ι → ℝ
  | .inl (tip,.inl _) => circle tip
  | .inl (tip,.inr none) => if tip then 1 else -1
  | .inl (tip,.inr (some _)) => if tip then -1 else 1
  | .inr (bank,k) =>
    match kind bank k with
    | .radial tip => if tip then -1 else 1
    | .height => 1

theorem d8StoppedContourOrientation_sign {ι : Type*}
    (circle : Bool → ℝ) (kind : Bool → ι → D8StoppedContinuationDirection)
    (hCircle : ∀ tip, circle tip=1 ∨ circle tip= -1)
    (k : D8StoppedContourIndex ι) :
    d8StoppedContourOrientation circle kind k=1 ∨ d8StoppedContourOrientation circle kind k= -1 := by
  rcases k with ⟨tip,k⟩|⟨bank,k⟩
  · rcases k with k|k
    · exact hCircle tip
    · cases k <;> cases tip <;> simp [d8StoppedContourOrientation]
  · cases h : kind bank k with
    | radial tip => cases tip <;> simp [d8StoppedContourOrientation,h]
    | height => simp [d8StoppedContourOrientation,h]

/-- The model Boolean is the actual physical bank xor the tip,
as in C's endpointLensUpper. -/
def d8StoppedCollarCarrier (E : Bool → CauchyLensEndpointAssemblyData) (tip bank : Bool) : Set ℂ :=
  let j := Bool.xor tip bank
  (E tip).chart.point j '' Icc ((E tip).collar j).start ((E tip).collar j).stop

def d8StoppedCircleRayCarrier (E : Bool → CauchyLensEndpointAssemblyData) (tip : Bool) : Set ℂ :=
  {z : ℂ | ‖z-(E tip).chart.tip‖ = (E tip).ρ} ∪ ((E tip).outRay '' Ici (0 : ℝ))

/-- The exact carrier consists of two physical circles and rays,
and the two clipped, native-represented lips. There is no extra
cut label. This consumes one genuine cover for each bank from the
checked native collar, model supports and middle graph. -/
theorem d8StoppedContour_closedSources_eq {ι : Type*}
    (E : Bool → CauchyLensEndpointAssemblyData) (M : Bool → ι → CauchyAnalyticSource)
    (Lip : Bool → Set ℂ)
    (hLip : ∀ bank, Lip bank =
      ((d8StoppedCollarCarrier E false bank ∪ d8StoppedCollarCarrier E true bank) ∪
        ⋃ j, (M bank j).closedSource)) :
    (⋃ k, (d8StoppedContourSource E M k).closedSource) =
      (⋃ tip, d8StoppedCircleRayCarrier E tip) ∪ (⋃ bank, Lip bank) := by
  ext z
  constructor
  · intro hz
    obtain ⟨k,hk⟩ := mem_iUnion.mp hz
    rcases k with ⟨tip,k⟩|⟨bank,k⟩
    · have hFrame : z ∈ ⋃ j, ((E tip).analyticSource j).closedSource := mem_iUnion_of_mem k hk
      rw [(E tip).closedCarrier_eq] at hFrame
      rcases hFrame with hCircleRay | hF
      · exact Or.inl (mem_iUnion_of_mem tip hCircleRay)
      · obtain ⟨j,hj⟩ := mem_iUnion.mp hF
        let bank := Bool.xor tip j
        have hj' : Bool.xor tip bank = j := by cases tip <;> cases j <;> rfl
        have hF' : z ∈ d8StoppedCollarCarrier E tip bank := by
          dsimp only [d8StoppedCollarCarrier]
          rwa [hj']
        apply Or.inr (mem_iUnion_of_mem bank ?_)
        rw [hLip bank]
        cases tip
        · exact Or.inl (Or.inl hF')
        · exact Or.inl (Or.inr hF')
    · apply Or.inr (mem_iUnion_of_mem bank ?_)
      rw [hLip bank]
      exact Or.inr (mem_iUnion_of_mem k hk)
  · rintro (hCircleRay|hB)
    · obtain ⟨tip,hFrame⟩ := mem_iUnion.mp hCircleRay
      have hFrame' : z ∈ ⋃ j, ((E tip).analyticSource j).closedSource := by
        rw [(E tip).closedCarrier_eq]
        exact Or.inl hFrame
      obtain ⟨j,hj⟩ := mem_iUnion.mp hFrame'
      exact mem_iUnion_of_mem (.inl (tip,j)) hj
    · obtain ⟨bank,hBank⟩ := mem_iUnion.mp hB
      rw [hLip bank] at hBank
      rcases hBank with (hF|hU)|hRest
      · refine mem_iUnion_of_mem (.inl (false,.inr (some (Bool.xor false bank)))) ?_
        change z ∈ ((E false).analyticSource (.inr (some (Bool.xor false bank)))).closedSource
        rw [(E false).collar_closedSource]
        exact hF
      · refine mem_iUnion_of_mem (.inl (true,.inr (some (Bool.xor true bank)))) ?_
        change z ∈ ((E true).analyticSource (.inr (some (Bool.xor true bank)))).closedSource
        rw [(E true).collar_closedSource]
        exact hU
      · obtain ⟨k,hk⟩ := mem_iUnion.mp hRest
        exact mem_iUnion_of_mem (.inr (bank,k)) hk

/-- Native injectivity, not global injectivity of the padded map,
makes the pullback of physical finite nodes Lebesgue-null. -/
theorem CauchyAnalyticSource.ae_closedSource_diff_finite_nodes
    (A : CauchyAnalyticSource) {N : Set ℂ} (hN : N.Finite)
    (hInj : InjOn A.point A.support) :
    ∀ᵐ s ∂volume.restrict A.support, A.point s ∈ A.closedSource \ N := by
  let P := A.support ∩ A.point ⁻¹' N
  have hSub : P ⊆ A.support := fun _ hs => hs.1
  have hMap : MapsTo A.point P N := fun _ hs => hs.2
  have hP : P.Finite := Set.Finite.of_injOn hMap (hInj.mono hSub) hN
  have hZero : ∀ᵐ s ∂(volume : Measure ℝ), s∉P := by
    apply ae_iff.mpr
    change (volume : Measure ℝ) {s : ℝ | ¬ s ∉ P} = 0
    have hSet : {s : ℝ | ¬ s ∉ P} = P := by ext s; simp
    rw [hSet]
    exact hP.measure_zero (volume : Measure ℝ)
  have hZ : ∀ᵐ s ∂volume.restrict A.support, s∉P := ae_restrict_of_ae hZero
  filter_upwards [ae_restrict_mem A.support_measurable,hZ] with s hs hNot
  refine ⟨subset_closure ⟨s,hs,rfl⟩,?_⟩
  exact fun hn => hNot ⟨hs,hn⟩

/-- Trace eligibility for the literal stopped contour once the finite
pair contacts and the native diagonal nonincidence have been supplied.
Both approaches are assembled with one source orientation and the
same directed physical carrier. -/
theorem d8StoppedContour_directed_traceSchedule
    {ι : Type*} [Fintype ι] (E : Bool → CauchyLensEndpointAssemblyData)
    (M : Bool → ι → CauchyAnalyticSource) (Lip : Bool → Set ℂ)
    (circle : Bool → ℝ) (kind : Bool → ι → D8StoppedContinuationDirection)
    (hCircle : ∀ tip, circle tip=1 ∨ circle tip= -1)
    (hLip : ∀ bank, Lip bank =
      ((d8StoppedCollarCarrier E false bank ∪ d8StoppedCollarCarrier E true bank) ∪
        ⋃ j, (M bank j).closedSource))
    (N : Set ℂ) (hN : N.Finite) :
    let A := d8StoppedContourSource E M;
    let ε := d8StoppedContourOrientation circle kind;
    let carrier := (⋃ tip, d8StoppedCircleRayCarrier E tip) ∪ (⋃ bank, Lip bank);
    (∀ i, InjOn (A i).point (A i).support) →
    (∀ i j, i≠j → (A i).closedSource ∩ (A j).closedSource ⊆ N) →
    (∀ i, ∀ᵐ s ∂volume.restrict (A i).support,
      ∀ h : ℝ, h≠0 → (A i).point s+(h:ℂ)*I*(A i).tangent s∉(A i).closedSource) →
    ∀ i, ∀ᵐ s ∂volume.restrict (A i).support, (A i).point s ∈ carrier \ N ∧
      ∀ τ : ℝ, τ=1 ∨ τ= -1 → ∀ᶠ h in 𝓝[>] (0:ℝ),
        (A i).point s+((((ε i*τ)*h:ℝ):ℂ)*I)*(A i).tangent s ∉ carrier := by
  intro A ε carrier hInj hContact hDiag i
  have hCarrier : (⋃ k, (A k).closedSource) = carrier := d8StoppedContour_closedSources_eq E M Lip hLip
  have hp := (A i).ae_closedSource_diff_finite_nodes hN (hInj i)
  have hOff (j : D8StoppedContourIndex ι) (hj : j≠i) :
      ∀ᵐ s ∂volume.restrict (A i).support, (A i).point s∉(A j).closedSource := by
    filter_upwards [hp] with s hs
    exact fun hj' => hs.2 (hContact i j (Ne.symm hj) ⟨hs.1,hj'⟩)
  have hε : ε i≠0 := by
    have H : ε i=1 ∨ ε i= -1 := d8StoppedContourOrientation_sign circle kind hCircle i
    rcases H with H|H <;> rw [H] <;> norm_num
  have hPos := cauchyFiniteSources_normal_eventuallyOffContour A ε 1 i hε (by norm_num) (hDiag i) hOff
  have hNeg := cauchyFiniteSources_normal_eventuallyOffContour A ε (-1) i hε (by norm_num) (hDiag i) hOff
  rw [hCarrier] at hPos hNeg
  filter_upwards [hp,hPos,hNeg] with s hs hP hM
  refine ⟨⟨?_,hs.2⟩,?_⟩
  · rw [← hCarrier]
    exact mem_iUnion_of_mem i hs.1
  · intro τ hτ
    rcases hτ with rfl|rfl
    · exact hP
    · exact hM

end Nuttall.DeficitI
