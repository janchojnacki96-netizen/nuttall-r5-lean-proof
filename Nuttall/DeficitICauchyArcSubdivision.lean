import Nuttall.DeficitICauchyTouchingArcOperator
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Order.Interval.Set.Union

/-!
# Quantitative arclength subdivision for the short-arc Cauchy theorem

The parent arc is already given in unit-speed arclength coordinates, with
a curvature bound but with no smallness assumption on its total length.
Uniform unit-speed models for the actual manuscript contours are separate
inputs. The subdivisions here are actual translates of the parent arc.
-/

noncomputable section

open MeasureTheory Set Filter

namespace Nuttall.DeficitI

/-- A unit-speed parent, not yet assumed short. -/
structure CauchyBoundedCurvatureArcData (γ v : ℝ → ℂ) (κ L : ℝ) : Prop where
  toFiniteArcData : CauchyFiniteArcData γ v L
  curvature_nonneg : 0 ≤ κ
  tangentDeriv : ∃ b : ℝ → ℂ,
    (∀ x ∈ Icc 0 L, HasDerivAt v (b x) x) ∧ (∀ x ∈ Icc 0 L, ‖b x‖ ≤ κ)

/-- A translated subinterval really gives the short-arc data; derivative
and unit-speed assumptions are inherited at every point, including endpoints. -/
theorem CauchyBoundedCurvatureArcData.translate
    {γ v : ℝ → ℂ} {κ L a ℓ : ℝ} (D : CauchyBoundedCurvatureArcData γ v κ L)
    (ha : 0 ≤ a) (hℓ : 0 ≤ ℓ) (hend : a+ℓ ≤ L) (hshort : κ*ℓ ≤ 1) :
    CauchyArcData (fun s => γ (a+s)) (fun s => v (a+s)) κ ℓ := by
  have hr (s : ℝ) (hs : s ∈ Icc 0 ℓ) : a+s ∈ Icc 0 L :=
    ⟨add_nonneg ha hs.1, by linarith only [hs.2,hend]⟩
  have hD (s : ℝ) : HasDerivAt (fun t : ℝ => a+t) 1 s := (hasDerivAt_id' s).const_add a
  refine ⟨D.curvature_nonneg,hℓ,hshort,?_,?_,fun s hs => D.toFiniteArcData.tangent_unit _ (hr s hs)⟩
  · intro s hs
    simpa only [one_smul, Function.comp_def] using (D.toFiniteArcData.tangent _ (hr s hs)).scomp s (hD s)
  · obtain ⟨b,hb,hbnd⟩ := D.tangentDeriv
    refine ⟨fun s => b (a+s),fun s hs => ?_,fun s hs => hbnd _ (hr s hs)⟩
    simpa only [one_smul, Function.comp_def] using (hb _ (hr s hs)).scomp s (hD s)

/-- At least one piece, including the zero-length and zero-curvature cases. -/
def cauchyArcSubdivision_count (κ L : ℝ) : ℕ := max 1 ⌈κ*L⌉₊

theorem cauchyArcSubdivision_count_pos (κ L : ℝ) : 0 < cauchyArcSubdivision_count κ L :=
  lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

theorem cauchyArcSubdivision_card_ge (κ L : ℝ) :
    κ * L ≤ (cauchyArcSubdivision_count κ L : ℝ) :=
  (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))

theorem cauchyArcSubdivision_card_le_one_add {κ L : ℝ} (hκ : 0 ≤ κ) (hL : 0 ≤ L) :
    (cauchyArcSubdivision_count κ L : ℝ) ≤ κ*L+1 := by
  rw [cauchyArcSubdivision_count, Nat.cast_max, Nat.cast_one, max_le_iff]
  exact ⟨by linarith only [mul_nonneg hκ hL], (Nat.ceil_lt_add_one (mul_nonneg hκ hL)).le⟩

/-- For κ ≤ B/ρ, L ≤ A and 0 < ρ ≤ R, the actual number of pieces
is at most (R + A B)/ρ. In the intended use A, B and R are uniform in q. -/
theorem cauchyArcSubdivision_card_le_scale {κ L A B ρ R : ℝ}
    (hκ : 0 ≤ κ) (hL : 0 ≤ L) (hρ : 0 < ρ) (hρR : ρ ≤ R)
    (hLen : L ≤ A) (hCurv : κ ≤ B/ρ) :
    (cauchyArcSubdivision_count κ L : ℝ) ≤ (R+A*B)/ρ := by
  have hA := hL.trans hLen
  have hkρ := (le_div_iff₀ hρ).1 hCurv
  have hm : (κ*L)*ρ ≤ A*B := calc
    (κ*L)*ρ = L*(κ*ρ) := by ring
    _ ≤ A*(κ*ρ) := mul_le_mul_of_nonneg_right hLen (mul_nonneg hκ hρ.le)
    _ ≤ A*B := mul_le_mul_of_nonneg_left hkρ hA
  apply (le_div_iff₀ hρ).2
  calc
    _ ≤ (κ*L+1)*ρ :=
      mul_le_mul_of_nonneg_right (cauchyArcSubdivision_card_le_one_add hκ hL) hρ.le
    _ = (κ*L)*ρ+ρ := by ring
    _ ≤ _ := by linarith

def cauchyArcSubdivision_length (κ L : ℝ) : ℝ :=
  L / (cauchyArcSubdivision_count κ L : ℝ)

theorem cauchyArcSubdivision_length_nonneg (κ : ℝ) {L : ℝ} (hL : 0 ≤ L) :
    0 ≤ cauchyArcSubdivision_length κ L := div_nonneg hL (Nat.cast_nonneg _)

theorem cauchyArcSubdivision_length_total (κ L : ℝ) :
    (cauchyArcSubdivision_count κ L : ℝ) * cauchyArcSubdivision_length κ L = L := by
  have hN : (0 : ℝ) < (cauchyArcSubdivision_count κ L : ℝ) :=
    Nat.cast_pos.mpr (cauchyArcSubdivision_count_pos κ L)
  rw [cauchyArcSubdivision_length, mul_comm, div_mul_cancel₀ _ hN.ne']

theorem cauchyArcSubdivision_short (κ L : ℝ) : κ*cauchyArcSubdivision_length κ L ≤ 1 := by
  have hN : (0 : ℝ) < (cauchyArcSubdivision_count κ L : ℝ) :=
    Nat.cast_pos.mpr (cauchyArcSubdivision_count_pos κ L)
  rw [cauchyArcSubdivision_length, ← mul_div_assoc]
  exact (div_le_iff₀ hN).2 (by simpa only [one_mul] using cauchyArcSubdivision_card_ge κ L)

def cauchyArcSubdivision_start (κ L : ℝ) (i : Fin (cauchyArcSubdivision_count κ L)) : ℝ :=
  (i.val : ℝ)*cauchyArcSubdivision_length κ L

def cauchyArcSubdivision_end (κ L : ℝ) (i : Fin (cauchyArcSubdivision_count κ L)) : ℝ :=
  ((i.val+1 : ℕ) : ℝ)*cauchyArcSubdivision_length κ L

def cauchyArcSubdivision_closed (κ L : ℝ) (i : Fin (cauchyArcSubdivision_count κ L)) : Set ℝ :=
  Icc (cauchyArcSubdivision_start κ L i) (cauchyArcSubdivision_end κ L i)

/-- The half-open version gives an exactly disjoint support partition. -/
def cauchyArcSubdivision_partition (κ L : ℝ) (i : Fin (cauchyArcSubdivision_count κ L)) : Set ℝ :=
  Ioc (cauchyArcSubdivision_start κ L i) (cauchyArcSubdivision_end κ L i)

theorem cauchyArcSubdivision_end_eq (κ L : ℝ) (i : Fin (cauchyArcSubdivision_count κ L)) :
    cauchyArcSubdivision_end κ L i =
      cauchyArcSubdivision_start κ L i + cauchyArcSubdivision_length κ L := by
  simp only [cauchyArcSubdivision_end, cauchyArcSubdivision_start, Nat.cast_add, Nat.cast_one,
    add_mul, one_mul]

theorem cauchyArcSubdivision_start_nonneg (κ : ℝ) {L : ℝ} (hL : 0 ≤ L)
    (i : Fin (cauchyArcSubdivision_count κ L)) : 0 ≤ cauchyArcSubdivision_start κ L i :=
  mul_nonneg (Nat.cast_nonneg _) (cauchyArcSubdivision_length_nonneg κ hL)

theorem cauchyArcSubdivision_end_le (κ : ℝ) {L : ℝ} (hL : 0 ≤ L)
    (i : Fin (cauchyArcSubdivision_count κ L)) : cauchyArcSubdivision_end κ L i ≤ L := by
  calc
    _ ≤ (cauchyArcSubdivision_count κ L : ℝ)*cauchyArcSubdivision_length κ L :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.succ_le_of_lt i.isLt))
        (cauchyArcSubdivision_length_nonneg κ hL)
    _ = L := cauchyArcSubdivision_length_total κ L

theorem cauchyArcSubdivision_closed_subset (κ : ℝ) {L : ℝ} (hL : 0 ≤ L)
    (i : Fin (cauchyArcSubdivision_count κ L)) :
    cauchyArcSubdivision_closed κ L i ⊆ Icc 0 L :=
  Icc_subset_Icc (cauchyArcSubdivision_start_nonneg κ hL i) (cauchyArcSubdivision_end_le κ hL i)

/-- Exact coordinate correspondence between a closed parent interval and
the local arclength coordinate used by the short-arc operator. -/
theorem cauchyArcSubdivision_mem_closed_iff (κ L : ℝ)
    (i : Fin (cauchyArcSubdivision_count κ L)) (s : ℝ) :
    s ∈ cauchyArcSubdivision_closed κ L i ↔
      s - cauchyArcSubdivision_start κ L i ∈ Icc 0 (cauchyArcSubdivision_length κ L) := by
  rw [cauchyArcSubdivision_closed, cauchyArcSubdivision_end_eq]
  simp only [mem_Icc, sub_nonneg]
  constructor <;> intro h <;> exact ⟨h.1, by linarith only [h.2]⟩

theorem cauchyArcSubdivision_pieces {γ v : ℝ → ℂ} {κ L : ℝ}
    (D : CauchyBoundedCurvatureArcData γ v κ L)
    (i : Fin (cauchyArcSubdivision_count κ L)) :
    CauchyArcData (fun s => γ (cauchyArcSubdivision_start κ L i+s))
      (fun s => v (cauchyArcSubdivision_start κ L i+s)) κ (cauchyArcSubdivision_length κ L) := by
  have hL := D.toFiniteArcData.length_nonneg
  exact D.translate (cauchyArcSubdivision_start_nonneg κ hL i)
    (cauchyArcSubdivision_length_nonneg κ hL)
    ((cauchyArcSubdivision_end_eq κ L i).symm.trans_le (cauchyArcSubdivision_end_le κ hL i))
    (cauchyArcSubdivision_short κ L)

/-- No gap in the partition, with the single omitted point 0 explicit. -/
theorem cauchyArcSubdivision_partition_union (κ : ℝ) {L : ℝ} (hL : 0 ≤ L) :
    (⋃ i, cauchyArcSubdivision_partition κ L i) = Ioc 0 L := by
  ext s
  constructor
  · intro hs
    obtain ⟨i,hi⟩ := mem_iUnion.1 hs
    exact ⟨(cauchyArcSubdivision_start_nonneg κ hL i).trans_lt hi.1,
      hi.2.trans (cauchyArcSubdivision_end_le κ hL i)⟩
  · intro hs
    let N := cauchyArcSubdivision_count κ L
    let ℓ := cauchyArcSubdivision_length κ L
    have hc := Ioc_subset_biUnion_Ioc N (fun i => (i : ℝ)*ℓ)
    have hfirst : (0 : ℝ)*ℓ = 0 := zero_mul _
    have hlast : (N : ℝ)*ℓ = L := cauchyArcSubdivision_length_total κ L
    have hw : s ∈ Ioc ((↑(0 : ℕ) : ℝ)*ℓ) ((N : ℝ)*ℓ) := by
      simpa only [Nat.cast_zero,hfirst,hlast] using hs
    obtain ⟨i,hi⟩ := mem_iUnion.1 (hc hw)
    obtain ⟨hiN,his⟩ := mem_iUnion.1 hi
    exact mem_iUnion.2 ⟨⟨i, Finset.mem_range.1 hiN⟩, his⟩

/-- The closed intervals cover even the two parent endpoints. -/
theorem cauchyArcSubdivision_closed_union (κ : ℝ) {L : ℝ} (hL : 0 ≤ L) :
    (⋃ i, cauchyArcSubdivision_closed κ L i) = Icc 0 L := by
  ext s
  constructor
  · intro hs
    obtain ⟨i,hi⟩ := mem_iUnion.1 hs
    exact cauchyArcSubdivision_closed_subset κ hL i hi
  · intro hs
    by_cases h0 : s = 0
    · subst s
      let i : Fin (cauchyArcSubdivision_count κ L) := ⟨0,cauchyArcSubdivision_count_pos κ L⟩
      refine mem_iUnion.2 ⟨i,?_⟩
      have ha : cauchyArcSubdivision_start κ L i = 0 := by
        simp [cauchyArcSubdivision_start, i]
      refine ⟨ha.le,?_⟩
      change 0 ≤ cauchyArcSubdivision_end κ L i
      rw [cauchyArcSubdivision_end_eq,ha,zero_add]
      exact cauchyArcSubdivision_length_nonneg κ hL
    · have hpos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm h0)
      have hm : s ∈ Ioc 0 L := ⟨hpos,hs.2⟩
      rw [← cauchyArcSubdivision_partition_union κ hL] at hm
      obtain ⟨i,hi⟩ := mem_iUnion.1 hm
      exact mem_iUnion.2 ⟨i, ⟨hi.1.le,hi.2⟩⟩

theorem cauchyArcSubdivision_end_le_later_start (κ : ℝ) {L : ℝ} (hL : 0 ≤ L)
    {i j : Fin (cauchyArcSubdivision_count κ L)} (hij : i.val < j.val) :
    cauchyArcSubdivision_end κ L i ≤ cauchyArcSubdivision_start κ L j :=
  mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.succ_le_of_lt hij))
    (cauchyArcSubdivision_length_nonneg κ hL)

/-- Distinct half-open support cells are genuinely disjoint. -/
theorem cauchyArcSubdivision_partition_disjoint (κ : ℝ) {L : ℝ} (hL : 0 ≤ L)
    {i j : Fin (cauchyArcSubdivision_count κ L)} (hij : i ≠ j) :
    Disjoint (cauchyArcSubdivision_partition κ L i) (cauchyArcSubdivision_partition κ L j) := by
  have hn : i.val ≠ j.val := fun h => hij (Fin.ext h)
  apply Set.disjoint_left.2
  intro s hi hj
  rcases lt_or_gt_of_ne hn with h | h
  · exact (not_lt_of_ge (hi.2.trans (cauchyArcSubdivision_end_le_later_start κ hL h))) hj.1
  · exact (not_lt_of_ge (hj.2.trans (cauchyArcSubdivision_end_le_later_start κ hL h))) hi.1

/-- If two ordered closed cells overlap, the meeting point is an endpoint
of both; this also handles zero-size mesh without a positivity assumption. -/
theorem cauchyArcSubdivision_closed_overlap (κ : ℝ) {L s : ℝ} (hL : 0 ≤ L)
    {i j : Fin (cauchyArcSubdivision_count κ L)} (hij : i.val < j.val)
    (hi : s ∈ cauchyArcSubdivision_closed κ L i) (hj : s ∈ cauchyArcSubdivision_closed κ L j) :
    s = cauchyArcSubdivision_end κ L i ∧ s = cauchyArcSubdivision_start κ L j := by
  have h := cauchyArcSubdivision_end_le_later_start κ hL hij
  exact ⟨le_antisymm hi.2 (h.trans hj.1), le_antisymm (hi.2.trans h) hj.1⟩

theorem cauchyArcSubdivision_closed_overlap_null (κ : ℝ) {L : ℝ} (hL : 0 ≤ L)
    {i j : Fin (cauchyArcSubdivision_count κ L)} (hij : i ≠ j) :
    volume (cauchyArcSubdivision_closed κ L i ∩ cauchyArcSubdivision_closed κ L j) = 0 := by
  have hn : i.val ≠ j.val := fun h => hij (Fin.ext h)
  rcases lt_or_gt_of_ne hn with h | h
  · refine measure_mono_null (t := {cauchyArcSubdivision_end κ L i})
      (fun s hs => ?_) (measure_singleton _)
    exact (cauchyArcSubdivision_closed_overlap κ hL h hs.1 hs.2).1
  · refine measure_mono_null (t := {cauchyArcSubdivision_end κ L j})
      (fun s hs => ?_) (measure_singleton _)
    exact (cauchyArcSubdivision_closed_overlap κ hL h hs.2 hs.1).1

theorem cauchyArcSubdivision_partition_ae_union (κ : ℝ) {L : ℝ} (hL : 0 ≤ L) :
    (⋃ i, cauchyArcSubdivision_partition κ L i) =ᵐ[(volume : Measure ℝ)] Icc 0 L := by
  rw [cauchyArcSubdivision_partition_union κ hL]
  exact Ioc_ae_eq_Icc


/-- The ceiling construction chooses the least admissible positive count. -/
theorem cauchyArcSubdivision_count_minimal {κ L : ℝ} {M : ℕ}
    (hM : 0 < M) (h : κ*L ≤ (M : ℝ)) : cauchyArcSubdivision_count κ L ≤ M := by
  exact max_le (Nat.succ_le_of_lt hM) (Nat.ceil_le.2 h)

/-- When a split is actually necessary, the pieces are not too short:
the mesh is uniformly comparable to ρ from below under κ ≤ B/ρ.
No positive mesh lower bound is claimed for a single tiny parent piece. -/
theorem cauchyArcSubdivision_length_ge_scale_if_split {κ L B ρ : ℝ}
    (hκ : 0 ≤ κ) (hL : 0 ≤ L) (hρ : 0 < ρ) (hB : 0 < B) (hCurv : κ ≤ B/ρ)
    (hsplit : 1 < cauchyArcSubdivision_count κ L) :
    ρ/(2*B) ≤ cauchyArcSubdivision_length κ L := by
  have hlarge : 1 < κ*L := by
    by_contra! h
    exact (not_le_of_gt hsplit) (cauchyArcSubdivision_count_minimal (M := 1) (by decide)
      (by simpa only [Nat.cast_one] using h))
  have hN : (0 : ℝ) < (cauchyArcSubdivision_count κ L : ℝ) :=
    Nat.cast_pos.mpr (cauchyArcSubdivision_count_pos κ L)
  have hkρ := (le_div_iff₀ hρ).1 hCurv
  rw [cauchyArcSubdivision_length]
  apply (div_le_div_iff₀ (by positivity : 0 < (2*B)) hN).2
  calc
    ρ * (cauchyArcSubdivision_count κ L : ℝ) ≤ ρ*(2*(κ*L)) :=
      mul_le_mul_of_nonneg_left ((cauchyArcSubdivision_card_le_one_add hκ hL).trans
        (by linarith only [hlarge])) hρ.le
    _ = (κ*ρ)*(2*L) := by ring
    _ ≤ B*(2*L) := mul_le_mul_of_nonneg_right hkρ (mul_nonneg (by norm_num) hL)
    _ = _ := by ring

/-- Each cell has the same arclength measure, independently of whether
its endpoints are assigned to it for integration. -/
theorem cauchyArcSubdivision_closed_volume (κ L : ℝ)
    (i : Fin (cauchyArcSubdivision_count κ L)) :
    volume (cauchyArcSubdivision_closed κ L i) = ENNReal.ofReal (cauchyArcSubdivision_length κ L) := by
  rw [cauchyArcSubdivision_closed, Real.volume_Icc, cauchyArcSubdivision_end_eq, add_sub_cancel_left]

/-- Supply finite-arc data to the off-diagonal blocks without
reconstructing the translated derivatives. -/
theorem CauchyArcData.toFiniteArcData {γ v : ℝ → ℂ} {κ L : ℝ} (D : CauchyArcData γ v κ L) :
    CauchyFiniteArcData γ v L := by
  obtain ⟨b,hb,_⟩ := D.tangentDeriv
  exact ⟨D.length_nonneg,D.curveDeriv,
    fun x hx => (hb x hx).continuousAt.continuousWithinAt,D.unit⟩

/-- A fixed unit projection with tangent slope at least c gives a chord
bound for all ordered parent parameters. The projection premise is
geometric input, not a consequence of unit speed alone. -/
theorem cauchyArc_chord_lower_of_projected_tangent
    {γ v : ℝ → ℂ} {L c s t : ℝ} {ω : ℂ}
    (D : CauchyFiniteArcData γ v L) (hω : ‖ω‖ = 1)
    (hproj : ∀ x ∈ Icc 0 L, c ≤ cauchyArcUnitProjection ω (v x))
    (hs : s ∈ Icc 0 L) (ht : t ∈ Icc 0 L) (hst : s ≤ t) :
    c*(t-s) ≤ ‖γ t - γ s‖ := by
  let P := cauchyArcUnitProjection ω
  let G (x : ℝ) := P (γ x) - c*x
  have hd (x : ℝ) (hx : x ∈ Icc 0 L) : HasDerivAt G (P (v x)-c) x := by
    have hg := P.hasFDerivAt.comp_hasDerivAt x (D.tangent x hx)
    have hc : HasDerivAt (fun y : ℝ => c*y) c x := by
      simpa only [mul_one] using (hasDerivAt_id' x).const_mul c
    exact hg.sub hc
  have hm : MonotoneOn G (Icc 0 L) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 L)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    · intro x hx
      exact (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hd x (interior_subset hx)).deriv]
      exact sub_nonneg.mpr (hproj x (interior_subset hx))
  have hG := hm hs ht hst
  dsimp only [G] at hG
  exact (show c*(t-s) ≤ P (γ t - γ s) by rw [map_sub]; linarith only [hG]).trans
    (cauchyArcUnitProjection_le_norm ω _ hω)

/-- With a uniformly positive parent projection, non-neighbor pieces
have distance at least c times the mesh length. -/
theorem cauchyArcSubdivision_nonneighbor_gap
    {γ v : ℝ → ℂ} {κ L c s t : ℝ} {ω : ℂ}
    (D : CauchyFiniteArcData γ v L) (hω : ‖ω‖ = 1) (hc : 0 ≤ c)
    (hproj : ∀ x ∈ Icc 0 L, c ≤ cauchyArcUnitProjection ω (v x))
    {i j : Fin (cauchyArcSubdivision_count κ L)} (hgap : i.val+2 ≤ j.val)
    (hs : s ∈ cauchyArcSubdivision_closed κ L i) (ht : t ∈ cauchyArcSubdivision_closed κ L j) :
    c*cauchyArcSubdivision_length κ L ≤ ‖γ t - γ s‖ := by
  have hℓ := cauchyArcSubdivision_length_nonneg κ D.length_nonneg
  have he : cauchyArcSubdivision_end κ L i + cauchyArcSubdivision_length κ L ≤
      cauchyArcSubdivision_start κ L j := by
    calc
      _ = ((i.val+2 : ℕ) : ℝ)*cauchyArcSubdivision_length κ L := by
        simp only [cauchyArcSubdivision_end, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.2 hgap) hℓ
  have hd : cauchyArcSubdivision_length κ L ≤ t-s := by linarith only [hs.2,ht.1,he]
  have hst : s ≤ t := by linarith only [hd,hℓ]
  exact (mul_le_mul_of_nonneg_left hd hc).trans
    (cauchyArc_chord_lower_of_projected_tangent D hω hproj
      (cauchyArcSubdivision_closed_subset κ D.length_nonneg i hs)
      (cauchyArcSubdivision_closed_subset κ D.length_nonneg j ht) hst)


/-- Two consecutive cells of one projected parent arc satisfy the touching
separation in parameters measured *away* from the shared endpoint. -/
theorem cauchyArcSubdivision_neighbor_touching_gap
    {γ v : ℝ → ℂ} {κ L c s t : ℝ} {ω : ℂ}
    (D : CauchyFiniteArcData γ v L) (hω : ‖ω‖ = 1)
    (hproj : ∀ x ∈ Icc 0 L, c ≤ cauchyArcUnitProjection ω (v x))
    {i j : Fin (cauchyArcSubdivision_count κ L)} (hnext : i.val+1 = j.val)
    (hs : s ∈ Icc 0 (cauchyArcSubdivision_length κ L))
    (ht : t ∈ Icc 0 (cauchyArcSubdivision_length κ L)) :
    c*(s+t) ≤ ‖γ (cauchyArcSubdivision_start κ L j+t) -
      γ (cauchyArcSubdivision_end κ L i-s)‖ := by
  have hjoin : cauchyArcSubdivision_end κ L i = cauchyArcSubdivision_start κ L j := by
    simp only [cauchyArcSubdivision_end, cauchyArcSubdivision_start, hnext]
  let x := cauchyArcSubdivision_end κ L i-s
  let y := cauchyArcSubdivision_start κ L j+t
  have hsegx : x ∈ cauchyArcSubdivision_closed κ L i := by
    have he := cauchyArcSubdivision_end_eq κ L i
    exact ⟨by dsimp only [x]; linarith only [he,hs.2], sub_le_self _ hs.1⟩
  have hsegy : y ∈ cauchyArcSubdivision_closed κ L j := by
    have he := cauchyArcSubdivision_end_eq κ L j
    exact ⟨le_add_of_nonneg_right ht.1, by dsimp only [y]; linarith only [he,ht.2]⟩
  have hxy : y-x = s+t := by
    dsimp only [x,y]
    linarith only [hjoin]
  have hle : x ≤ y := sub_nonneg.mp (by rw [hxy]; exact add_nonneg hs.1 ht.1)
  have H := cauchyArc_chord_lower_of_projected_tangent D hω hproj
    (cauchyArcSubdivision_closed_subset κ D.length_nonneg i hsegx)
    (cauchyArcSubdivision_closed_subset κ D.length_nonneg j hsegy) hle
  rwa [hxy] at H

/-- Two non-neighbor cells of a projected parent arc have an explicit
positive-scale gap cρ/(2B), given the curvature budget κ≤B/ρ. -/
theorem cauchyArcSubdivision_nonneighbor_gap_scale
    {γ v : ℝ → ℂ} {κ L c s t B ρ : ℝ} {ω : ℂ}
    (D : CauchyBoundedCurvatureArcData γ v κ L) (hω : ‖ω‖ = 1) (hc : 0 ≤ c)
    (hproj : ∀ x ∈ Icc 0 L, c ≤ cauchyArcUnitProjection ω (v x))
    (hρ : 0 < ρ) (hB : 0 < B) (hCurv : κ ≤ B/ρ)
    {i j : Fin (cauchyArcSubdivision_count κ L)} (hgap : i.val+2 ≤ j.val)
    (hs : s ∈ cauchyArcSubdivision_closed κ L i) (ht : t ∈ cauchyArcSubdivision_closed κ L j) :
    c*(ρ/(2*B)) ≤ ‖γ t - γ s‖ := by
  have hj := j.isLt
  have hsplit : 1 < cauchyArcSubdivision_count κ L := by omega
  have hm := cauchyArcSubdivision_length_ge_scale_if_split D.curvature_nonneg
    D.toFiniteArcData.length_nonneg hρ hB hCurv hsplit
  exact (mul_le_mul_of_nonneg_left hm hc).trans
    (cauchyArcSubdivision_nonneighbor_gap D.toFiniteArcData hω hc hproj hgap hs ht)

end Nuttall.DeficitI
