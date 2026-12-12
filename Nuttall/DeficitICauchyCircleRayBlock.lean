import Nuttall.DeficitICauchyRayDiagonal
import Nuttall.DeficitICauchyOffDiagonalLocalLimits
import Nuttall.DeficitICauchySeparatedTraceLimits
import Nuttall.DeficitICauchyPiecewisePhysicalTrace

/-!
# Block geometry for the two physical circles and two rays

Each circle is covered by eight arclength octants. This module classifies
their interactions in actual coordinates. No assertion about intersections
with the phase graph or lens is made.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace Nuttall.DeficitI

abbrev CauchyD8CircleRayPiece := Sum (Bool × Fin 8) Bool

abbrev d8OctantWidth (ρ : ℝ) : ℝ := ρ*(Real.pi/4)
abbrev d8OctantAngle (k : Fin 8) : ℝ := (k.val : ℝ)*(Real.pi/4)

def d8CircleCenter (a b : ℝ) : Bool → ℂ
  | true => cauchyD8CircleCenter a b
  | false => cauchyD8CircleCenter a (-b)

def d8CircleRadial : Bool → ℂ
  | true => Complex.I
  | false => -Complex.I

theorem d8CircleRadial_unit (p : Bool) : ‖d8CircleRadial p‖ = 1 := by cases p <;> simp [d8CircleRadial]

def d8OctantRadial (p : Bool) (k : Fin 8) : ℂ :=
  d8CircleRadial p * circleMap 0 1 (d8OctantAngle k)

theorem d8OctantRadial_unit (p : Bool) (k : Fin 8) : ‖d8OctantRadial p k‖ = 1 := by
  simp [d8OctantRadial,d8CircleRadial_unit]

def d8Octant (a b ρ : ℝ) (p : Bool) (k : Fin 8) : ℝ → ℂ :=
  cauchyCirclePatch (d8CircleCenter a b p) (d8OctantRadial p k) ρ 1

def d8OctantVel (ρ : ℝ) (p : Bool) (k : Fin 8) : ℝ → ℂ :=
  cauchyCirclePatchVel (d8OctantRadial p k) ρ 1

def d8CircleRay (a b ρ : ℝ) (p : Bool) : ℝ → ℂ :=
  cauchyCircleOutRay (d8CircleCenter a b p) (d8CircleRadial p) ρ

theorem d8CircleRay_affine (a b ρ : ℝ) (p : Bool) :
    d8CircleRay a b ρ p = cauchySeparatedLine (d8CircleRay a b ρ p 0) (d8CircleRadial p) := by
  funext t
  unfold d8CircleRay cauchyCircleOutRay cauchySeparatedLine
  push_cast
  ring

theorem d8Octant_shortData (a b : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (p : Bool) (k : Fin 8) :
    CauchyArcData (d8Octant a b ρ p k) (d8OctantVel ρ p k) ρ⁻¹ (d8OctantWidth ρ) :=
  cauchyCirclePatch_shortData (d8OctantRadial_unit p k) (Or.inl rfl) hρ _

theorem d8Octant_cover (a b : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (p : Bool) {z : ℂ}
    (hz : ‖z-d8CircleCenter a b p‖ = ρ) :
    ∃ k : Fin 8, ∃ s ∈ Icc 0 (d8OctantWidth ρ), d8Octant a b ρ p k s = z :=
  cauchyCircle_eight_short_patches_cover (d8CircleRadial_unit p) hρ hz

theorem d8Octant_angular (a b ρ : ℝ) (p : Bool) (k : Fin 8) (s : ℝ) :
    d8Octant a b ρ p k s =
      cauchyCirclePoint (d8CircleCenter a b p) (d8CircleRadial p) ρ (d8OctantAngle k+s/ρ) := by
  simp only [d8Octant,cauchyCirclePatch,one_mul,d8OctantRadial,cauchyCirclePoint_rotate]

/-- Cyclic adjacency in the positively oriented circle order. -/
def d8OctantNext (i j : Fin 8) : Prop :=
  i.val+1 = j.val ∨ (i.val = 7 ∧ j.val = 0)

def d8OctantNeighbor (i j : Fin 8) : Prop := d8OctantNext i j ∨ d8OctantNext j i

/-- At the shared endpoint use the negative angular branch for the earlier
octant. This includes the wrap from octant 7 to octant 0. -/
theorem d8Octant_reverse_next (a b : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (p : Bool)
    {i j : Fin 8} (hij : d8OctantNext i j) (s : ℝ) :
    d8Octant a b ρ p i (d8OctantWidth ρ-s) =
      cauchyCirclePatch (d8CircleCenter a b p) (d8OctantRadial p j) ρ (-1) s := by
  rw [d8Octant_angular]
  simp only [cauchyCirclePatch,d8OctantRadial,cauchyCirclePoint_rotate]
  have hdiv : (ρ*(Real.pi/4)-s)/ρ = Real.pi/4-s/ρ := by field_simp [hρ.ne']
  rw [hdiv]
  rcases hij with h | ⟨h7,h0⟩
  · have hh : (i.val : ℝ)+1 = (j.val : ℝ) := by exact_mod_cast h
    congr 1
    dsimp only [d8OctantAngle]
    rw [← hh]
    ring
  · have he : d8OctantAngle i + (Real.pi/4-s/ρ) =
        (d8OctantAngle j + (-1)*s/ρ) + 2*Real.pi := by
      simp only [d8OctantAngle,h7,h0,Nat.cast_ofNat,Nat.cast_zero]
      ring
    rw [he,cauchyCirclePoint,periodic_circleMap]
    rfl

/-- For cyclic neighboring arcs the local physical separation uses the
earlier arc measured backwards from the common endpoint. -/
theorem d8Octant_next_touching (a b : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (p : Bool)
    {i j : Fin 8} (hij : d8OctantNext i j)
    {s t : ℝ} (hs : s ∈ Icc 0 (d8OctantWidth ρ)) (ht : t ∈ Icc 0 (d8OctantWidth ρ)) :
    (1/2 : ℝ)*(s+t) ≤ ‖d8Octant a b ρ p i (d8OctantWidth ρ-s)-d8Octant a b ρ p j t‖ := by
  rw [d8Octant_reverse_next a b hρ p hij,norm_sub_rev,add_comm]
  exact cauchyCirclePatch_adjoining_touching (d8OctantRadial_unit p j) hρ _ ht hs

private theorem d8Octant_angular_mem {ρ : ℝ} (hρ : 0 < ρ) (i : Fin 8) {s : ℝ}
    (hs : s ∈ Icc 0 (d8OctantWidth ρ)) :
    d8OctantAngle i+s/ρ ∈ Icc (d8OctantAngle i) (d8OctantAngle i+Real.pi/4) :=
  ⟨le_add_of_nonneg_right (div_nonneg hs.1 hρ.le),
    add_le_add (le_refl _) ((div_le_iff₀ hρ).2
      (by simpa only [mul_comm] using hs.2))⟩

private theorem d8Octant_nonneighbor_ordered {i j : Fin 8} (hij : i.val < j.val)
    (hn : ¬d8OctantNeighbor i j) : i.val+2 ≤ j.val ∧ j.val ≤ i.val+6 := by
  have H := not_or.mp hn
  have h1 := not_or.mp H.1
  have hi := i.isLt
  have hj := j.isLt
  refine ⟨by omega,?_⟩
  by_contra! h
  exact (not_or.mp H.2).2 ⟨by omega,by omega⟩

/-- Distinct, non-neighboring same-circle octants are separated by ρ/2. -/
theorem d8Octant_nonneighbor_gap (a b : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (p : Bool)
    {i j : Fin 8} (hij : i ≠ j) (hn : ¬d8OctantNeighbor i j)
    {s t : ℝ} (hs : s ∈ Icc 0 (d8OctantWidth ρ)) (ht : t ∈ Icc 0 (d8OctantWidth ρ)) :
    ρ/2 ≤ ‖d8Octant a b ρ p i s - d8Octant a b ρ p j t‖ := by
  have hOrdered (i j : Fin 8) (hij : i.val < j.val)
      (hn : ¬d8OctantNeighbor i j) (s t : ℝ)
      (hs : s ∈ Icc 0 (d8OctantWidth ρ)) (ht : t ∈ Icc 0 (d8OctantWidth ρ)) :
      ρ/2 ≤ ‖d8Octant a b ρ p i s - d8Octant a b ρ p j t‖ := by
    obtain ⟨hlo,hhi⟩ := d8Octant_nonneighbor_ordered hij hn
    have hl1 : (i.val : ℝ)+2 ≤ (j.val : ℝ) := by exact_mod_cast hlo
    have hl2 : (j.val : ℝ) ≤ (i.val : ℝ)+6 := by exact_mod_cast hhi
    have hπ : 0 < Real.pi/4 := by positivity
    have hl1' := mul_le_mul_of_nonneg_right hl1 hπ.le
    have hl2' := mul_le_mul_of_nonneg_right hl2 hπ.le
    have hs' := d8Octant_angular_mem hρ i hs
    have ht' := d8Octant_angular_mem hρ j ht
    obtain ⟨hs₁,hs₂⟩ := hs'
    obtain ⟨ht₁,ht₂⟩ := ht'
    dsimp only [d8OctantAngle] at hs₁ hs₂ ht₁ ht₂
    have hD1 : Real.pi/4 ≤ (d8OctantAngle j+t/ρ)-(d8OctantAngle i+s/ρ) := by
      dsimp only [d8OctantAngle]
      nlinarith only [hl1',hs₂,ht₁]
    have hD2 : (d8OctantAngle j+t/ρ)-(d8OctantAngle i+s/ρ) ≤ 7*Real.pi/4 := by
      dsimp only [d8OctantAngle]
      nlinarith only [hl2',hs₁,ht₂]
    rw [d8Octant_angular,d8Octant_angular,norm_sub_rev]
    apply cauchyCirclePoint_nonneighbor_gap (d8CircleRadial_unit p) hρ.le
    · rwa [abs_of_pos (hπ.trans_le hD1)]
    · rwa [abs_of_pos (hπ.trans_le hD1)]
  rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun he => hij (Fin.ext he)) with hl | hl
  · exact hOrdered i j hl hn s t hs ht
  · rw [norm_sub_rev]
    exact hOrdered j i hl (fun he => hn (he.symm)) t s ht hs

theorem d8Octant_otherCircle_gap (a : ℝ) {b ρ : ℝ} (hρ : 0 < ρ) (hbr : ρ ≤ b/2)
    {p q : Bool} (hpq : p ≠ q) (i j : Fin 8) (s t : ℝ) :
    2*ρ ≤ ‖d8Octant a b ρ p i s - d8Octant a b ρ q j t‖ := by
  cases p <;> cases q
  · exact (hpq rfl).elim
  · rw [norm_sub_rev,d8Octant_angular,d8Octant_angular]
    exact cauchyD8CircleCircle_gap hρ hbr _ _ _
  · rw [d8Octant_angular,d8Octant_angular]
    exact cauchyD8CircleCircle_gap hρ hbr _ _ _
  · exact (hpq rfl).elim

theorem d8Octant_oppositeRay_gap (a : ℝ) {b ρ : ℝ} (hρ : 0 ≤ ρ)
    {p q : Bool} (hpq : p ≠ q) (i : Fin 8) (s t : ℝ) :
    2*b+t ≤ ‖d8Octant a b ρ p i s - d8CircleRay a b ρ q t‖ := by
  cases p <;> cases q
  · exact (hpq rfl).elim
  · rw [norm_sub_rev,d8Octant_angular]
    exact (cauchyD8CircleOppositeRay_gap hρ a b _).1
  · rw [d8Octant_angular]
    exact (cauchyD8CircleOppositeRay_gap hρ a b _).2
  · exact (hpq rfl).elim

theorem d8Octant_first_ray_touching (a b : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (p : Bool)
    {s t : ℝ} (hs : s ∈ Icc 0 (d8OctantWidth ρ)) (ht : 0 ≤ t) :
    (1/3 : ℝ)*(s+t) ≤ ‖d8Octant a b ρ p 0 s - d8CircleRay a b ρ p t‖ := by
  rw [norm_sub_rev]
  have hrad : d8OctantRadial p 0 = d8CircleRadial p := by
    simp [d8OctantRadial,circleMap_zero]
  unfold d8Octant d8CircleRay
  rw [hrad]
  exact cauchyCirclePatch_outRay_touching (d8CircleRadial_unit p) hρ (Or.inl rfl) _ hs ht

theorem d8Octant_last_ray_touching (a b : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (p : Bool)
    {s t : ℝ} (hs : s ∈ Icc 0 (d8OctantWidth ρ)) (ht : 0 ≤ t) :
    (1/3 : ℝ)*(s+t) ≤ ‖d8Octant a b ρ p 7 (d8OctantWidth ρ-s) - d8CircleRay a b ρ p t‖ := by
  rw [norm_sub_rev,d8Octant_reverse_next a b hρ p (i := 7) (j := 0)
    (Or.inr ⟨rfl,rfl⟩)]
  have hrad : d8OctantRadial p 0 = d8CircleRadial p := by
    simp [d8OctantRadial,circleMap_zero]
  rw [hrad]
  exact cauchyCirclePatch_outRay_touching (d8CircleRadial_unit p) hρ (Or.inr rfl) _ hs ht

/-- Only octants 0 and 7 touch the radial ray attached to this circle. -/
theorem d8Octant_ownRay_away (a b : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (p : Bool)
    {i : Fin 8} (hi0 : i ≠ 0) (hi7 : i ≠ 7) {s t : ℝ}
    (hs : s ∈ Icc 0 (d8OctantWidth ρ)) (ht : 0 ≤ t) :
    ρ/4 ≤ ‖d8Octant a b ρ p i s-d8CircleRay a b ρ p t‖ := by
  have h0 : 1 ≤ i.val := by
    by_contra! h
    exact hi0 (Fin.ext (by omega))
  have h7 : i.val ≤ 6 := by
    by_contra! h
    have H := i.isLt
    exact hi7 (Fin.ext (by omega))
  have hh0 : (1:ℝ) ≤ i.val := by exact_mod_cast h0
  have hh7 : (i.val : ℝ) ≤ 6 := by exact_mod_cast h7
  have hπ : 0 ≤ Real.pi/4 := by positivity
  have he0 := mul_le_mul_of_nonneg_right hh0 hπ
  have he7 := mul_le_mul_of_nonneg_right hh7 hπ
  let θ := d8OctantAngle i+s/ρ
  have hm := d8Octant_angular_mem hρ i hs
  obtain ⟨hm0,hm1⟩ := hm
  have ht0 : Real.pi/4 ≤ θ := by dsimp [θ,d8OctantAngle] at *; linarith only [hm0,he0]
  have ht7 : θ ≤ 7*Real.pi/4 := by dsimp [θ,d8OctantAngle] at *; linarith only [hm1,he7]
  rw [d8Octant_angular,norm_sub_rev]
  change ρ/4 ≤ ‖d8CircleRay a b ρ p t -
    cauchyCirclePoint (d8CircleCenter a b p) (d8CircleRadial p) ρ θ‖
  by_cases hx : θ ≤ Real.pi
  · exact cauchyCirclePoint_outRay_away (d8CircleRadial_unit p) hρ _
      (by rw [abs_of_nonneg (hπ.trans ht0)]; exact ht0) (by rwa [abs_of_nonneg (hπ.trans ht0)]) ht
  · let δ := θ-2*Real.pi
    have hd : θ = δ+2*Real.pi := by dsimp only [δ]; ring
    have hδn : δ ≤ 0 := by dsimp only [δ]; linarith only [ht7,Real.pi_pos]
    have hδ1 : Real.pi/4 ≤ |δ| := by
      rw [abs_of_nonpos hδn]
      dsimp only [δ]
      linarith only [ht7]
    have hδ2 : |δ| ≤ Real.pi := by
      rw [abs_of_nonpos hδn]
      dsimp only [δ]
      linarith only [lt_of_not_ge hx]
    rw [hd,cauchyCirclePoint,periodic_circleMap]
    exact cauchyCirclePoint_outRay_away (d8CircleRadial_unit p) hρ _ hδ1 hδ2 ht

abbrev d8CRPoint (a b ρ : ℝ) : CauchyD8CircleRayPiece → ℝ → ℂ
  | .inl (p,i) => d8Octant a b ρ p i
  | .inr p => d8CircleRay a b ρ p

abbrev d8CRSupport (ρ : ℝ) : CauchyD8CircleRayPiece → Set ℝ
  | .inl _ => Icc 0 (d8OctantWidth ρ)
  | .inr _ => Ioi 0

abbrev d8CRTouchSupport (ρ : ℝ) : CauchyD8CircleRayPiece → Set ℝ
  | .inl _ => Ioc 0 (d8OctantWidth ρ)
  | .inr _ => Ioi 0

abbrev d8CRTouchCoord (ρ : ℝ) : CauchyD8CircleRayPiece → Bool → ℝ → ℝ
  | .inl _, true, s => d8OctantWidth ρ-s
  | _, _, s => s

abbrev d8CRSepGap (ρ : ℝ) : CauchyD8CircleRayPiece → CauchyD8CircleRayPiece → ℝ
  | .inl _, .inl _ => ρ/2
  | _, _ => ρ/4

inductive CauchyD8CircleRayKind where
  | diagonal
  | touching (reverseTarget reverseSource : Bool)
  | separated
  | oppositeRays

/-- Explicit matrix classification. Each touching entry records which
coordinate is reversed to measure distance away from the join. -/
def d8CRKind : CauchyD8CircleRayPiece → CauchyD8CircleRayPiece → CauchyD8CircleRayKind := by
  classical
  exact fun
  | .inl (p,i), .inl (q,j) =>
      if p = q then
        if i = j then .diagonal
        else if d8OctantNext i j then .touching true false
        else if d8OctantNext j i then .touching false true
        else .separated
      else .separated
  | .inl (p,i), .inr q =>
      if p = q then
        if i = 0 then .touching false false
        else if i = 7 then .touching true false
        else .separated
      else .separated
  | .inr p, .inl (q,j) =>
      if p = q then
        if j = 0 then .touching false false
        else if j = 7 then .touching false true
        else .separated
      else .separated
  | .inr p, .inr q => if p = q then .diagonal else .oppositeRays

def d8CRGeometry (a b ρ : ℝ) (i j : CauchyD8CircleRayPiece) : CauchyD8CircleRayKind → Prop
  | .diagonal => i = j
  | .touching r q =>
      ∀ s ∈ d8CRTouchSupport ρ i, ∀ t ∈ d8CRTouchSupport ρ j,
        (1/3 : ℝ)*(s+t) ≤ ‖d8CRPoint a b ρ i (d8CRTouchCoord ρ i r s)-
          d8CRPoint a b ρ j (d8CRTouchCoord ρ j q t)‖
  | .separated =>
      ∀ s ∈ d8CRSupport ρ i, ∀ t ∈ d8CRSupport ρ j,
        d8CRSepGap ρ i j ≤ ‖d8CRPoint a b ρ i s-d8CRPoint a b ρ j t‖
  | .oppositeRays => ∃ p q : Bool, p ≠ q ∧ i = Sum.inr p ∧ j = Sum.inr q


/-- All 18×18 ordered pairs of this physical subcontour satisfy the
certified geometric classification. -/
theorem d8CRGeometry_certified (a : ℝ) {b ρ : ℝ} (hρ : 0 < ρ) (hbr : ρ ≤ b/2)
    (x y : CauchyD8CircleRayPiece) :
    d8CRGeometry a b ρ x y (d8CRKind x y) := by
  classical
  cases x with
  | inl x =>
    rcases x with ⟨p,i⟩
    cases y with
    | inl y =>
      rcases y with ⟨q,j⟩
      by_cases hp : p = q
      · subst q
        by_cases hi : i = j
        · subst j
          simp [d8CRKind,d8CRGeometry]
        · by_cases hf : d8OctantNext i j
          · simp only [d8CRKind,ite_eq_right hi,ite_eq_left hf,d8CRGeometry]
            intro s hs t ht
            have hs' : s ∈ Ioc 0 (d8OctantWidth ρ) := hs
            have ht' : t ∈ Ioc 0 (d8OctantWidth ρ) := ht
            exact (mul_le_mul_of_nonneg_right (by norm_num : (1:ℝ)/3 ≤ 1/2)
              (add_nonneg hs'.1.le ht'.1.le)).trans
              (d8Octant_next_touching a b hρ p hf ⟨hs'.1.le,hs'.2⟩ ⟨ht'.1.le,ht'.2⟩)
          · by_cases hb : d8OctantNext j i
            · simp only [d8CRKind,ite_eq_right hi,ite_eq_right hf,ite_eq_left hb,d8CRGeometry]
              intro s hs t ht
              have hs' : s ∈ Ioc 0 (d8OctantWidth ρ) := hs
              have ht' : t ∈ Ioc 0 (d8OctantWidth ρ) := ht
              rw [norm_sub_rev,add_comm]
              exact (mul_le_mul_of_nonneg_right (by norm_num : (1:ℝ)/3 ≤ 1/2)
                (add_nonneg ht'.1.le hs'.1.le)).trans
                (d8Octant_next_touching a b hρ p hb ⟨ht'.1.le,ht'.2⟩ ⟨hs'.1.le,hs'.2⟩)
            · simp only [d8CRKind,ite_eq_right hi,ite_eq_right hf,ite_eq_right hb,d8CRGeometry]
              intro s hs t ht
              exact d8Octant_nonneighbor_gap a b hρ p hi (not_or.mpr ⟨hf,hb⟩) hs ht
      · simp only [d8CRKind,ite_eq_right hp,d8CRGeometry]
        intro s _ t _
        exact (by linarith only [hρ] : ρ/2 ≤ 2*ρ).trans
          (d8Octant_otherCircle_gap a hρ hbr hp i j s t)
    | inr q =>
      by_cases hp : p = q
      · subst q
        by_cases hi : i = 0
        · subst i
          simp only [d8CRKind,d8CRGeometry]
          intro s hs t ht
          have hs' : s ∈ Ioc 0 (d8OctantWidth ρ) := hs
          have ht' : t ∈ Ioi (0 : ℝ) := ht
          exact d8Octant_first_ray_touching a b hρ p ⟨hs'.1.le,hs'.2⟩ ht'.le
        · by_cases hj : i = 7
          · subst i
            simp only [d8CRKind,ite_eq_right hi,d8CRGeometry]
            intro s hs t ht
            have hs' : s ∈ Ioc 0 (d8OctantWidth ρ) := hs
            have ht' : t ∈ Ioi (0 : ℝ) := ht
            exact d8Octant_last_ray_touching a b hρ p ⟨hs'.1.le,hs'.2⟩ ht'.le
          · simp only [d8CRKind,ite_eq_right hi,ite_eq_right hj,d8CRGeometry]
            intro s hs t ht
            have ht' : t ∈ Ioi (0 : ℝ) := ht
            exact d8Octant_ownRay_away a b hρ p hi hj hs ht'.le
      · simp only [d8CRKind,ite_eq_right hp,d8CRGeometry]
        intro s _ t ht
        have ht' : t ∈ Ioi (0 : ℝ) := ht
        have ht0 : 0 ≤ t := le_of_lt (show 0 < t from ht')
        exact (by linarith only [hρ,hbr,ht0] : ρ/4 ≤ 2*b+t).trans
          (d8Octant_oppositeRay_gap a hρ.le hp i s t)
  | inr p =>
    cases y with
    | inl y =>
      rcases y with ⟨q,j⟩
      by_cases hp : p = q
      · subst q
        by_cases hi : j = 0
        · subst j
          simp only [d8CRKind,d8CRGeometry]
          intro s hs t ht
          have ht' : t ∈ Ioc 0 (d8OctantWidth ρ) := ht
          have hs' : s ∈ Ioi (0 : ℝ) := hs
          rw [norm_sub_rev,add_comm]
          exact d8Octant_first_ray_touching a b hρ p ⟨ht'.1.le,ht'.2⟩ hs'.le
        · by_cases hj : j = 7
          · subst j
            simp only [d8CRKind,ite_eq_right hi,d8CRGeometry]
            intro s hs t ht
            have ht' : t ∈ Ioc 0 (d8OctantWidth ρ) := ht
            have hs' : s ∈ Ioi (0 : ℝ) := hs
            rw [norm_sub_rev,add_comm]
            exact d8Octant_last_ray_touching a b hρ p ⟨ht'.1.le,ht'.2⟩ hs'.le
          · simp only [d8CRKind,ite_eq_right hi,ite_eq_right hj,d8CRGeometry]
            intro s hs t ht
            have hs' : s ∈ Ioi (0 : ℝ) := hs
            rw [norm_sub_rev]
            exact d8Octant_ownRay_away a b hρ p hi hj ht hs'.le
      · simp only [d8CRKind,ite_eq_right hp,d8CRGeometry]
        intro s hs t _
        have hs' : s ∈ Ioi (0 : ℝ) := hs
        rw [norm_sub_rev]
        have hs0 : 0 ≤ s := le_of_lt (show 0 < s from hs')
        exact (by linarith only [hρ,hbr,hs0] : ρ/4 ≤ 2*b+s).trans
          (d8Octant_oppositeRay_gap a hρ.le (Ne.symm hp) j t s)
    | inr q =>
      by_cases hp : p = q
      · subst q
        simp [d8CRKind,d8CRGeometry]
      · simp only [d8CRKind,ite_eq_right hp,d8CRGeometry]
        exact ⟨p,q,hp,rfl,rfl⟩

theorem cauchyD8CircleRayPiece_card : Fintype.card CauchyD8CircleRayPiece = 18 := by
  simp [CauchyD8CircleRayPiece, Fintype.card_sum, Fintype.card_prod]



abbrev d8CRVel (ρ : ℝ) : CauchyD8CircleRayPiece → ℝ → ℂ
  | .inl (p,i) => d8OctantVel ρ p i
  | .inr p => fun _ => d8CircleRadial p

theorem d8CRVel_unit (ρ : ℝ) (i : CauchyD8CircleRayPiece) (s : ℝ) :
    ‖d8CRVel ρ i s‖ = 1 := by
  rcases i with ⟨p,k⟩ | p
  · exact cauchyCirclePatchVel_norm (d8OctantRadial_unit p k) (Or.inl rfl) _ _
  · exact d8CircleRadial_unit p

theorem d8CRVel_continuous (ρ : ℝ) (i : CauchyD8CircleRayPiece) :
    Continuous (d8CRVel ρ i) := by
  rcases i with ⟨p,k⟩ | p
  · exact continuous_iff_continuousAt.2 (fun s =>
      (cauchyCirclePatchVel_hasDerivAt ρ (d8OctantRadial p k) 1 s).continuousAt)
  · exact continuous_const

theorem d8CRPoint_continuous (a b : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (i : CauchyD8CircleRayPiece) :
    Continuous (d8CRPoint a b ρ i) := by
  rcases i with ⟨p,k⟩ | p
  · exact continuous_iff_continuousAt.2 (fun s =>
      (cauchyCirclePatch_hasDerivAt hρ (d8CircleCenter a b p) (d8OctantRadial p k) 1 s).continuousAt)
  · exact continuous_iff_continuousAt.2 (fun s =>
      (cauchyCircleOutRay_hasDerivAt (d8CircleCenter a b p) (d8CircleRadial p) ρ s).continuousAt)

theorem d8CRTouchCoord_continuous (ρ : ℝ) (i : CauchyD8CircleRayPiece) (r : Bool) :
    Continuous (d8CRTouchCoord ρ i r) := by
  cases i <;> cases r
  · exact continuous_id
  · exact continuous_const.sub continuous_id
  · exact continuous_id
  · exact continuous_id

theorem d8CRTouchSupport_measurable (ρ : ℝ) (i : CauchyD8CircleRayPiece) :
    MeasurableSet (d8CRTouchSupport ρ i) := by cases i; exacts [measurableSet_Ioc,measurableSet_Ioi]

theorem d8CRTouchSupport_pos (ρ : ℝ) (i : CauchyD8CircleRayPiece) :
    d8CRTouchSupport ρ i ⊆ Ioi 0 := by
  cases i
  · exact fun _ hx => hx.1
  · exact Subset.rfl

private theorem d8CR_scale_norm {σ : ℂ} (hσ : ‖σ‖ = 1) :
    ‖cauchyArcCauchyScale σ‖ = (2*Real.pi)⁻¹ := by
  rw [cauchyArcCauchyScale,norm_div,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (by positivity : 0 < 2*Real.pi),hσ,one_div]

/-- Every diagonal circle block has norm at most 11/8, including both
normal sides. The regular correction contributes at most 3/8. -/
theorem d8Octant_diagonal_norm_le (a b : ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (p : Bool) (k : Fin 8) {σ : ℂ} (hσ : ‖σ‖ = 1)
    {τ : ℝ} (hτ : τ = 1 ∨ τ = -1) (h : ℝ) :
    ‖cauchyArcNormalOp (d8Octant_shortData a b hρ p k) σ τ h‖ ≤ (11/8 : ℝ) := by
  let D := d8Octant_shortData a b hρ p k
  let P := cauchyArcL2Projection (d8OctantWidth ρ)
  let A : CauchyArcOp := cauchyNormalOperator h (σ*(τ:ℂ)) σ
  have hP := cauchyArcL2Projection_norm_le (d8OctantWidth ρ)
  have hf : ‖A‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => ?_
    simpa only [hσ] using cauchyNormal_full_operator_norm_le h σ τ hτ f
  have hc : ‖P.comp (A.comp P)‖ ≤ 1 := by
    have H := (ContinuousLinearMap.opNorm_comp_le P (A.comp P)).trans
      (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le A P) (norm_nonneg P))
    exact H.trans (by
      have hp := mul_le_mul hP (mul_le_mul hf hP (norm_nonneg _) zero_le_one)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one
      simpa only [one_mul] using hp)
  have hr : ‖cauchyArcCauchyScale σ • cauchyArcRemainderOp D (τ*h)‖ ≤ 3/8 := by
    rw [norm_smul,d8CR_scale_norm hσ]
    refine (mul_le_mul_of_nonneg_left (cauchyArcRemainderOp_norm_le D (τ*h)) (by positivity)).trans_eq ?_
    change (2*Real.pi)⁻¹*(3*ρ⁻¹*(ρ*(Real.pi/4))) = 3/8
    field_simp [hρ.ne',Real.pi_ne_zero]
    norm_num
  change ‖P.comp (A.comp P) +
    cauchyArcCauchyScale σ • cauchyArcRemainderOp D (τ*h)‖ ≤ _
  exact (norm_add_le _ _).trans (by linarith only [hc,hr])

private theorem d8CR_touchMajorant_norm (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    ‖cauchyOppositeRaysKernel 0 1 1 0 0 true (s,t)‖ = (2*Real.pi)⁻¹*(s+t)⁻¹ := by
  have he : cauchyLowerRay 0 1 0 0 t - cauchyUpperRay 0 1 0 0 s =
      (-(s+t : ℝ) : ℂ)*Complex.I := by
    apply Complex.ext <;> simp [cauchyUpperRay,cauchyLowerRay,Complex.mul_re,Complex.mul_im]
    all_goals ring
  change ‖cauchyArcCauchyScale 1 * (-(1*Complex.I) /
    (cauchyLowerRay 0 1 0 0 t - cauchyUpperRay 0 1 0 0 s))‖ = _
  rw [he,norm_mul,d8CR_scale_norm (norm_one (α := ℂ)),
    norm_div,one_mul,norm_neg,Complex.norm_I,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (add_pos hs ht),Complex.norm_I,mul_one,one_div]

private theorem d8CR_kernel_on {S R : Set ℝ} {γ η w : ℝ → ℂ} {σ : ℂ}
    (hσ : ‖σ‖ = 1) {s t : ℝ} (hs : s ∈ S) (ht : t ∈ R) (hw : ‖w t‖ = 1) :
    ‖cauchySeparatedKernel S R γ η w σ (s,t)‖ = (2*Real.pi)⁻¹*‖η t-γ s‖⁻¹ := by
  rw [cauchySeparatedKernel, indicator_of_mem (show (s,t) ∈ S ×ˢ R from ⟨hs,ht⟩),
    norm_mul,d8CR_scale_norm hσ,norm_div,hw,one_div]

private theorem d8CR_positiveKernel_to_physical {S R : Set ℝ}
    (hR : MeasurableSet R) (hS' : S ⊆ Ioi 0) (hR' : R ⊆ Ioi 0)
    (γ η w : ℝ → ℂ) (σ : ℂ) (f : CauchyArcL2) :
    (Ioi 0).indicator (fun s => ∫ t in Ioi 0,
        cauchySeparatedKernel S R γ η w σ (s,t)*f t) =
      cauchySeparatedPhysicalApply S R γ η w σ f := by
  funext s
  unfold cauchySeparatedPhysicalApply
  by_cases hs : s ∈ S
  · rw [indicator_of_mem (hS' hs),indicator_of_mem hs]
    have hμ : ((volume : Measure ℝ).restrict (Ioi 0)).restrict R = volume.restrict R :=
      Measure.restrict_restrict_of_subset hR'
    rw [← hμ, ← integral_indicator hR]
    apply integral_congr_ae
    refine ae_of_all _ fun t => ?_
    by_cases ht : t ∈ R
    · have hst : (s,t) ∈ S ×ˢ R := ⟨hs,ht⟩
      change cauchySeparatedKernel S R γ η w σ (s,t)*f t =
        R.indicator (fun x => (cauchyArcCauchyScale σ*(w x/(η x-γ s)))*f x) t
      rw [cauchySeparatedKernel,indicator_of_mem hst,indicator_of_mem ht]
    · have hst : (s,t) ∉ S ×ˢ R := fun h => ht h.2
      change cauchySeparatedKernel S R γ η w σ (s,t)*f t =
        R.indicator (fun x => (cauchyArcCauchyScale σ*(w x/(η x-γ s)))*f x) t
      rw [cauchySeparatedKernel,indicator_of_notMem hst,indicator_of_notMem ht,zero_mul]
  · have hst (t : ℝ) : (s,t) ∉ S ×ˢ R := fun h => hs h.1
    rw [indicator_of_notMem hs]
    by_cases hi : s ∈ Ioi (0 : ℝ)
    · simp only [indicator_of_mem hi,cauchySeparatedKernel,indicator_of_notMem (hst _),
        zero_mul,integral_zero]
    · rw [indicator_of_notMem hi]

/-- Touching-block estimate allowing either support to be an unbounded
positive ray. Its reference is the exact zero-gap opposite-ray Schur
majorant, not a square-integrability claim. -/
theorem d8CR_touching_operator {S R : Set ℝ} (hS : MeasurableSet S) (hR : MeasurableSet R)
    (hS' : S ⊆ Ioi 0) (hR' : R ⊆ Ioi 0) {γ η w : ℝ → ℂ}
    (hγ : ContinuousOn γ S) (hη : ContinuousOn η R) (hW : ContinuousOn w R)
    (hw : ∀ t ∈ R, ‖w t‖ = 1) {σ : ℂ} (hσ : ‖σ‖ = 1) {c : ℝ} (hc : 0 < c)
    (hsep : ∀ s ∈ S, ∀ t ∈ R, c*(s+t) ≤ ‖γ s-η t‖) :
    ∃ T : CauchyArcOp, ‖T‖ ≤ 1/(2*c) ∧ ∀ f : CauchyArcL2,
      (T f : ℝ → ℂ) =ᵐ[volume] cauchySeparatedPhysicalApply S R γ η w σ f := by
  let _ : SFinite cauchyRayMeasure := by unfold cauchyRayMeasure; infer_instance
  let K := cauchySeparatedKernel S R γ η w σ
  have hm : Measurable K := by
    simpa only [K,cauchySeparatedShiftKernel_zero] using
      cauchySeparatedShiftKernel_measurable hS hR hγ hη hW (measurable_const (a := (0 : ℂ))) σ 0
  have H := cauchyOppositeRays_schurData (z₀ := 0) (ω := 1) (σ := 1) (a := 0) (b := 0)
    (by simp) (by simp) le_rfl true
  have hb (z : ℝ × ℝ) :
      ‖K z‖ ≤ c⁻¹*‖cauchyOppositeRaysKernel 0 1 1 0 0 true z‖ := by
    rcases z with ⟨s,t⟩
    by_cases hz : (s,t) ∈ S ×ˢ R
    · have hsp : 0 < s := hS' hz.1
      have htp : 0 < t := hR' hz.2
      change ‖cauchySeparatedKernel S R γ η w σ (s,t)‖ ≤ _
      rw [d8CR_kernel_on hσ hz.1 hz.2 (hw _ hz.2),d8CR_touchMajorant_norm s t hsp htp,
        norm_sub_rev]
      calc
        _ ≤ (2*Real.pi)⁻¹*(c*(s+t))⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ (mul_pos hc (add_pos hsp htp)) (hsep _ hz.1 _ hz.2))
            (by positivity)
        _ = _ := by rw [mul_inv c (s+t)]; ring
    · simp only [K,cauchySeparatedKernel,indicator_of_notMem hz,norm_zero]
      positivity
  obtain ⟨U,hU,hUf⟩ := cauchyWeightedSchur_operator (H.of_norm_le_const_mul hm (by positivity) hb)
  refine ⟨cauchyPositiveBlockToFullLine U, ?_,fun f => ?_⟩
  · rw [cauchyPositiveBlockToFullLine_norm]
    exact hU.trans_eq (by ring)
  · rw [← d8CR_positiveKernel_to_physical hR hS' hR' γ η w σ]
    exact cauchyPositiveBlockToFullLine_ae_integral (fun x => (hUf x).2) f

/-- All touching cases have a bounded physical block in the indicated
join coordinates, including circle–ray blocks with the ray unbounded.
The source velocity is pulled back without a sign change: it keeps
the original contour orientation. -/
theorem d8CR_touching_chart_block (a : ℝ) {b ρ : ℝ} (hρ : 0 < ρ) (hbr : ρ ≤ b/2)
    {i j : CauchyD8CircleRayPiece} {r q : Bool} (hk : d8CRKind i j = .touching r q)
    {σ : ℂ} (hσ : ‖σ‖ = 1) :
    ∃ T : CauchyArcOp, ‖T‖ ≤ 3/2 ∧ ∀ f : CauchyArcL2, (T f : ℝ → ℂ) =ᵐ[volume]
      cauchySeparatedPhysicalApply (d8CRTouchSupport ρ i) (d8CRTouchSupport ρ j)
        (d8CRPoint a b ρ i ∘ d8CRTouchCoord ρ i r)
        (d8CRPoint a b ρ j ∘ d8CRTouchCoord ρ j q)
        (d8CRVel ρ j ∘ d8CRTouchCoord ρ j q) σ f := by
  have H := d8CRGeometry_certified a hρ hbr i j
  rw [hk] at H
  have hc : (0:ℝ) < 1/3 := by norm_num
  have h := d8CR_touching_operator
    (d8CRTouchSupport_measurable ρ i) (d8CRTouchSupport_measurable ρ j)
    (d8CRTouchSupport_pos ρ i) (d8CRTouchSupport_pos ρ j)
    ((d8CRPoint_continuous a b hρ i).comp (d8CRTouchCoord_continuous ρ i r)).continuousOn
    ((d8CRPoint_continuous a b hρ j).comp (d8CRTouchCoord_continuous ρ j q)).continuousOn
    ((d8CRVel_continuous ρ j).comp (d8CRTouchCoord_continuous ρ j q)).continuousOn
    (fun t _ => d8CRVel_unit ρ j _) hσ hc H
  norm_num at h ⊢
  exact h


/-- Exact scale of the separated finite or mixed blocks. -/
def d8CRSepBound : CauchyD8CircleRayPiece → CauchyD8CircleRayPiece → ℝ
  | .inl _, .inl _ => 1/4
  | _, _ => √(4*Real.pi)/(2*Real.pi)

theorem d8CRSepBound_le_one (i j : CauchyD8CircleRayPiece) : d8CRSepBound i j ≤ 1 := by
  have hp : 1 ≤ Real.pi := by linarith only [Real.pi_gt_three]
  have h2p : 0 < 2*Real.pi := by positivity
  have h : √(4*Real.pi)/(2*Real.pi) ≤ 1 := by
    apply (div_le_iff₀ h2p).2
    rw [one_mul]
    apply (Real.sqrt_le_iff).2
    refine ⟨h2p.le,?_⟩
    have H := mul_le_mul_of_nonneg_left hp (show 0 ≤ 4*Real.pi from by positivity)
    nlinarith only [H]
  cases i <;> cases j <;> first | exact h | norm_num [d8CRSepBound]

private theorem d8CR_finite_norm_scale {ρ : ℝ} (hρ : 0 < ρ) :
    √(d8OctantWidth ρ*d8OctantWidth ρ)/(2*Real.pi*(ρ/2)) = (1:ℝ)/4 := by
  have hL : 0 ≤ d8OctantWidth ρ := by positivity
  rw [← sq,Real.sqrt_sq hL]
  dsimp only [d8OctantWidth]
  field_simp [Real.pi_ne_zero,hρ.ne']

private theorem d8CR_mixed_norm_scale {ρ : ℝ} (hρ : 0 < ρ) :
    √(4*d8OctantWidth ρ/(ρ/4))/(2*Real.pi) = √(4*Real.pi)/(2*Real.pi) := by
  have he : 4*d8OctantWidth ρ/(ρ/4) = 4*Real.pi := by
    dsimp only [d8OctantWidth]
    field_simp [hρ.ne']
  rw [he]

/-- Every separated finite or mixed pair has the already verified physical
boundary operator and two-sided limits in the original coordinates. -/
theorem d8CR_separated_boundary (a : ℝ) {b ρ : ℝ} (hρ : 0 < ρ) (hbr : ρ ≤ b/2)
    {i j : CauchyD8CircleRayPiece} (hk : d8CRKind i j = .separated)
    {σ : ℂ} (hσ : ‖σ‖ = 1) {n : ℝ → ℂ} (hN : Measurable n)
    (hn : ∀ s ∈ d8CRSupport ρ i, ‖n s‖ ≤ 1) :
    ∃ T : ℝ → CauchyArcOp, CauchySeparatedTraceData (d8CRSupport ρ i) (d8CRSupport ρ j)
      (d8CRPoint a b ρ i) (d8CRPoint a b ρ j) n (d8CRVel ρ j) σ (d8CRSepGap ρ i j)
      (d8CRSepBound i j) T := by
  have H := d8CRGeometry_certified a hρ hbr i j
  rw [hk] at H
  rcases i with ⟨p,i⟩ | p <;> rcases j with ⟨q,j⟩ | q
  · have H' (s : ℝ) (hs : s ∈ Icc 0 (d8OctantWidth ρ))
        (t : ℝ) (ht : t ∈ Icc 0 (d8OctantWidth ρ)) :
        ρ/2 ≤ ‖d8Octant a b ρ q j t - d8Octant a b ρ p i s‖ := by
      rw [norm_sub_rev]
      exact H s hs t ht
    obtain ⟨T,_,hT,_⟩ := cauchySeparatedTrace_finite_arcs_both
      (d8Octant_shortData a b hρ p i).toFiniteArcData (d8Octant_shortData a b hρ q j).toFiniteArcData
      hσ (norm_one (α := ℂ)) (by positivity : 0 < ρ/2) H' hN (measurable_const (a := (0 : ℂ)))
      hn (fun _ _ => by simp)
    exact ⟨T,by simpa only [d8CRSupport,d8CRPoint,d8CRVel,d8CRSepGap,d8CRSepBound,d8CR_finite_norm_scale hρ] using hT⟩
  · have H' (s : ℝ) (hs : s ∈ Icc 0 (d8OctantWidth ρ)) (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
        ρ/4 ≤ ‖cauchySeparatedLine (d8CircleRay a b ρ q 0) (d8CircleRadial q) t -
          d8Octant a b ρ p i s‖ := by
      rw [← d8CircleRay_affine, norm_sub_rev]
      exact H s hs t ht
    obtain ⟨T,_,hT,_⟩ := cauchySeparatedTrace_finite_line_both
      (d8Octant_shortData a b hρ p i).toFiniteArcData (by positivity : 0 < ρ/4)
      (measurableSet_Ioi (a := (0:ℝ))) (d8CircleRadial_unit q) hσ (norm_one (α := ℂ))
      H' hN (measurable_const (a := (0 : ℂ))) hn (fun _ _ => by simp)
    exact ⟨T,by simpa only [d8CRSupport,d8CRPoint,d8CRVel,d8CRSepGap,d8CRSepBound, ← d8CircleRay_affine,d8CR_mixed_norm_scale hρ] using hT⟩
  · have H' (s : ℝ) (hs : s ∈ Icc 0 (d8OctantWidth ρ)) (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
        ρ/4 ≤ ‖cauchySeparatedLine (d8CircleRay a b ρ p 0) (d8CircleRadial p) t -
          d8Octant a b ρ q j s‖ := by
      rw [← d8CircleRay_affine]
      exact H t ht s hs
    obtain ⟨_,U,_,hU⟩ := cauchySeparatedTrace_finite_line_both
      (d8Octant_shortData a b hρ q j).toFiniteArcData (by positivity : 0 < ρ/4)
      (measurableSet_Ioi (a := (0:ℝ))) (d8CircleRadial_unit p) (norm_one (α := ℂ)) hσ
      H' (measurable_const (a := (0 : ℂ))) hN (fun _ _ => by simp) hn
    exact ⟨U,by simpa only [d8CRSupport,d8CRPoint,d8CRVel,d8CRSepGap,d8CRSepBound, ← d8CircleRay_affine,d8CR_mixed_norm_scale hρ] using hU⟩
  · by_cases hp : p = q <;> simp [d8CRKind,hp] at hk

private theorem d8CR_opposite_kernel (a b ρ : ℝ) {p q : Bool} (hp : p ≠ q) (σ : ℂ) (s t : ℝ) :
    cauchyOppositeRaysKernel 0 1 σ a (b+ρ) p (s,t) =
      cauchyArcCauchyScale σ * (d8CircleRadial q/(d8CircleRay a b ρ q t-d8CircleRay a b ρ p s)) := by
  cases p <;> cases q
  · exact (hp rfl).elim
  · change cauchyOppositeRaysKernel 0 1 σ a (b+ρ) false (s,t) =
      cauchyArcCauchyScale σ * (Complex.I/(cauchyD8UpperOutRay a b ρ t-cauchyD8LowerOutRay a b ρ s))
    simp [cauchyOppositeRaysKernel,cauchyD8UpperOutRay_eq,cauchyD8LowerOutRay_eq]
  · change cauchyOppositeRaysKernel 0 1 σ a (b+ρ) true (s,t) =
      cauchyArcCauchyScale σ * (-Complex.I/(cauchyD8LowerOutRay a b ρ t-cauchyD8UpperOutRay a b ρ s))
    simp [cauchyOppositeRaysKernel,cauchyD8UpperOutRay_eq,cauchyD8LowerOutRay_eq]
  · exact (hp rfl).elim

/-- The actual cross-ray block, in either order, with bound one half.
No square-integrability claim is used for this pair of infinite pieces. -/
theorem d8CR_opposite_boundary (a b ρ : ℝ) (hb : 0 ≤ b+ρ) {p q : Bool} (hp : p ≠ q)
    {σ : ℂ} (hσ : ‖σ‖ = 1) :
    ∃ T : CauchyArcOp, ‖T‖ ≤ 1/2 ∧ ∀ f : CauchyArcL2, (T f : ℝ → ℂ) =ᵐ[volume]
      cauchySeparatedPhysicalApply (Ioi 0) (Ioi 0) (d8CircleRay a b ρ p) (d8CircleRay a b ρ q)
        (fun _ => d8CircleRadial q) σ f := by
  obtain ⟨U,hU,hUf⟩ := cauchyOppositeRays_operator (z₀ := 0) (ω := 1) (a := a)
    (norm_one (α := ℂ)) hσ hb p
  refine ⟨cauchyPositiveBlockToFullLine U,
    (cauchyPositiveBlockToFullLine_norm _).trans_le hU,fun f => ?_⟩
  have H := cauchyPositiveBlockToFullLine_ae_integral (fun x => (hUf x).2) f
  simpa only [d8CR_opposite_kernel a b ρ hp,cauchySeparatedPhysicalApply] using H


theorem d8CRTouchCoord_measurePreserving (ρ : ℝ) (i : CauchyD8CircleRayPiece) (r : Bool) :
    MeasurePreserving (d8CRTouchCoord ρ i r) volume volume := by
  cases i <;> cases r
  · exact MeasurePreserving.id _
  · exact cauchyArcReverse_measurePreserving _
  · exact MeasurePreserving.id _
  · exact MeasurePreserving.id _

theorem d8CRTouchCoord_embedding (ρ : ℝ) (i : CauchyD8CircleRayPiece) (r : Bool) :
    MeasurableEmbedding (d8CRTouchCoord ρ i r) := by
  cases i <;> cases r
  · exact MeasurableEmbedding.id
  · exact measurableEmbedding_subLeft _
  · exact MeasurableEmbedding.id
  · exact MeasurableEmbedding.id

theorem d8CRTouchCoord_involutive (ρ : ℝ) (i : CauchyD8CircleRayPiece) (r : Bool) (x : ℝ) :
    d8CRTouchCoord ρ i r (d8CRTouchCoord ρ i r x) = x := by
  cases i <;> cases r <;> dsimp only [d8CRTouchCoord]
  all_goals ring

private theorem d8CRTouchCoord_preimage_ae (ρ : ℝ) (i : CauchyD8CircleRayPiece) (r : Bool) :
    (d8CRTouchCoord ρ i r ⁻¹' d8CRTouchSupport ρ i) =ᵐ[(volume : Measure ℝ)] d8CRSupport ρ i := by
  cases i with
  | inl p =>
    cases r
    · exact Ioc_ae_eq_Icc
    · have H : (d8CRTouchCoord ρ (Sum.inl p) true ⁻¹' d8CRTouchSupport ρ (Sum.inl p)) =
          Ico 0 (d8OctantWidth ρ) := by
        ext t
        change ((0 < d8OctantWidth ρ-t) ∧ (d8OctantWidth ρ-t ≤ d8OctantWidth ρ)) ↔
          (0 ≤ t ∧ t < d8OctantWidth ρ)
        constructor <;> intro hx <;> exact ⟨by linarith only [hx.1,hx.2],by linarith only [hx.1,hx.2]⟩
      rw [H]
      exact Ico_ae_eq_Icc
  | inr p =>
    cases r <;> exact Filter.EventuallyEq.rfl

def d8CRChartPullback (ρ : ℝ) (i : CauchyD8CircleRayPiece) (r : Bool) :
    CauchyArcL2 →ₗᵢ[ℂ] CauchyArcL2 :=
  Lp.compMeasurePreservingₗᵢ ℂ (d8CRTouchCoord ρ i r) (d8CRTouchCoord_measurePreserving ρ i r)

theorem d8CRChartPullback_ae (ρ : ℝ) (i : CauchyD8CircleRayPiece) (r : Bool) (f : CauchyArcL2) :
    (d8CRChartPullback ρ i r f : ℝ → ℂ) =ᵐ[volume] f ∘ d8CRTouchCoord ρ i r :=
  Lp.coeFn_compMeasurePreserving f (d8CRTouchCoord_measurePreserving ρ i r)

def d8CRUnchartBlock (ρ : ℝ) (i j : CauchyD8CircleRayPiece) (r q : Bool) (T : CauchyArcOp) :
    CauchyArcOp :=
  (d8CRChartPullback ρ i r).toContinuousLinearMap.comp
    (T.comp (d8CRChartPullback ρ j q).toContinuousLinearMap)

theorem d8CRUnchartBlock_norm_le (ρ : ℝ) (i j : CauchyD8CircleRayPiece) (r q : Bool) (T : CauchyArcOp) :
    ‖d8CRUnchartBlock ρ i j r q T‖ ≤ ‖T‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f => ?_
  change ‖d8CRChartPullback ρ i r (T (d8CRChartPullback ρ j q f))‖ ≤ ‖T‖ * ‖f‖
  rw [LinearIsometry.norm_map,← (d8CRChartPullback ρ j q).norm_map f]
  exact ContinuousLinearMap.le_opNorm _ _

/-- Change from the away-from-contact chart back to the standard circle
coordinates on both target and source, without changing the source
orientation or pretending the endpoint cutoffs agree pointwise. -/
theorem d8CRUnchartBlock_physical (a b ρ : ℝ) (i j : CauchyD8CircleRayPiece) (r q : Bool)
    (T : CauchyArcOp) (σ : ℂ)
    (hT : ∀ f : CauchyArcL2, (T f : ℝ → ℂ) =ᵐ[volume]
      cauchySeparatedPhysicalApply (d8CRTouchSupport ρ i) (d8CRTouchSupport ρ j)
        (d8CRPoint a b ρ i ∘ d8CRTouchCoord ρ i r)
        (d8CRPoint a b ρ j ∘ d8CRTouchCoord ρ j q) (d8CRVel ρ j ∘ d8CRTouchCoord ρ j q) σ f)
    (f : CauchyArcL2) :
    (d8CRUnchartBlock ρ i j r q T f : ℝ → ℂ) =ᵐ[volume]
      cauchySeparatedPhysicalApply (d8CRSupport ρ i) (d8CRSupport ρ j)
        (d8CRPoint a b ρ i) (d8CRPoint a b ρ j) (d8CRVel ρ j) σ f := by
  let g := d8CRChartPullback ρ j q f
  let X := d8CRTouchCoord ρ i r
  let Y := d8CRTouchCoord ρ j q
  let S := d8CRTouchSupport ρ i
  let R := d8CRTouchSupport ρ j
  let K (s t : ℝ) := cauchyArcCauchyScale σ *
    (d8CRVel ρ j t/(d8CRPoint a b ρ j t-d8CRPoint a b ρ i s))
  have hQ (s : ℝ) : (∫ t in R, K s (Y t)*g t) = ∫ t in d8CRSupport ρ j, K s t*f t := by
    have hg : (g : ℝ → ℂ) =ᵐ[volume.restrict R] f ∘ Y :=
      (d8CRChartPullback_ae ρ j q f).filter_mono (ae_mono Measure.restrict_le_self)
    calc
      _ = ∫ t in R, K s (Y t)*f (Y t) := integral_congr_ae (hg.mono fun t ht =>
        congrArg (fun z : ℂ => K s (Y t)*z) ht)
      _ = ∫ t in Y ⁻¹' R, K s t*f t := by
        have hI := ((d8CRTouchCoord_measurePreserving ρ j q).restrict_preimage
          (d8CRTouchSupport_measurable ρ j)).integral_comp (d8CRTouchCoord_embedding ρ j q)
          (fun t => K s (Y t)*f (Y t))
        simpa only [Y,d8CRTouchCoord_involutive] using hI.symm
      _ = _ := setIntegral_congr_set (d8CRTouchCoord_preimage_ae ρ j q)
  have he (s : ℝ) :
      cauchySeparatedPhysicalApply S R (d8CRPoint a b ρ i ∘ X)
        (d8CRPoint a b ρ j ∘ Y) (d8CRVel ρ j ∘ Y) σ g (X s) =
      (X ⁻¹' S).indicator (fun s => ∫ t in d8CRSupport ρ j, K s t*f t) s := by
    unfold cauchySeparatedPhysicalApply
    rw [← Set.indicator_comp_right X]
    congr 1
    funext y
    change (∫ t in R, K (X (X y)) (Y t)*g t) = _
    simpa only [X,d8CRTouchCoord_involutive] using hQ y
  have H := (d8CRTouchCoord_measurePreserving ρ i r).quasiMeasurePreserving.ae_eq_comp (hT g)
  refine (d8CRChartPullback_ae ρ i r (T g)).trans (H.trans ?_)
  have hE : (cauchySeparatedPhysicalApply S R (d8CRPoint a b ρ i ∘ X)
      (d8CRPoint a b ρ j ∘ Y) (d8CRVel ρ j ∘ Y) σ g ∘ X) =ᵐ[volume]
        (X ⁻¹' S).indicator (fun s => ∫ t in d8CRSupport ρ j, K s t*f t) :=
    ae_of_all _ he
  exact hE.trans (indicator_ae_eq_of_ae_eq_set (d8CRTouchCoord_preimage_ae ρ i r))


/-- All off-diagonal entries now have one physical boundary operator in
the original arclength coordinates, with a uniform norm bound. -/
theorem d8CR_offdiag_realized (a : ℝ) {b ρ : ℝ} (hρ : 0 < ρ) (hbr : ρ ≤ b/2)
    {i j : CauchyD8CircleRayPiece} (hij : i ≠ j) {σ : ℂ} (hσ : ‖σ‖ = 1) :
    ∃ T : CauchyArcOp, ‖T‖ ≤ 3/2 ∧ ∀ f : CauchyArcL2, (T f : ℝ → ℂ) =ᵐ[volume]
      cauchySeparatedPhysicalApply (d8CRSupport ρ i) (d8CRSupport ρ j)
        (d8CRPoint a b ρ i) (d8CRPoint a b ρ j) (d8CRVel ρ j) σ f := by
  have H := d8CRGeometry_certified a hρ hbr i j
  cases hk : d8CRKind i j with
  | diagonal =>
    rw [hk] at H
    exact (hij H).elim
  | touching r q =>
    obtain ⟨T,hn,hT⟩ := d8CR_touching_chart_block a hρ hbr hk hσ
    exact ⟨d8CRUnchartBlock ρ i j r q T,(d8CRUnchartBlock_norm_le ..).trans hn,
      d8CRUnchartBlock_physical a b ρ i j r q T σ hT⟩
  | separated =>
    have hgap : 0 ≤ d8CRSepGap ρ i j := by cases i <;> cases j <;> dsimp only [d8CRSepGap] <;> positivity
    have hzero : |(0 : ℝ)| ≤ d8CRSepGap ρ i j/2 := by rw [abs_zero]; positivity
    obtain ⟨T,hT⟩ := d8CR_separated_boundary a hρ hbr hk hσ (measurable_const (a := (0 : ℂ)))
      (fun _ _ => by simp)
    exact ⟨T 0,hT.bound_zero.trans ((d8CRSepBound_le_one i j).trans (by norm_num)),
      fun f => (cauchySeparatedShiftPhysical_zero ..) ▸ (hT.physical 0 hzero f).2⟩
  | oppositeRays =>
    rw [hk] at H
    obtain ⟨p,q,hpq,rfl,rfl⟩ := H
    obtain ⟨T,hn,hT⟩ := d8CR_opposite_boundary a b ρ (by linarith only [hbr,hρ]) hpq hσ
    exact ⟨T,hn.trans (by norm_num),hT⟩

/-- Target-side jump projection on the support of the actual piece. -/
def d8CRJumpProjection (ρ : ℝ) : CauchyD8CircleRayPiece → CauchyArcOp
  | .inl _ => cauchyArcL2Projection (d8OctantWidth ρ)
  | .inr _ => cauchyLpSupportProjection (volume : Measure ℝ) (measurableSet_Ioi (a := 0))

/-- The diagonal families use their verified finite curved or infinite
straight modules, with the normal measured relative to orientation. -/
def d8CRDiagonal (a b : ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (ε τ h : ℝ) : CauchyD8CircleRayPiece → CauchyArcOp
  | .inl (p,k) => cauchyArcNormalOp (d8Octant_shortData a b hρ p k) (ε : ℂ) (ε*τ) h
  | .inr _ => cauchyRayOrientedDiagonalPadded ε τ h

theorem d8CRDiagonal_norm_le (a b : ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    {ε τ : ℝ} (hε : ε = 1 ∨ ε = -1) (hτ : τ = 1 ∨ τ = -1) (h : ℝ)
    (i : CauchyD8CircleRayPiece) : ‖d8CRDiagonal a b hρ ε τ h i‖ ≤ 3/2 := by
  rcases i with ⟨p,k⟩ | p
  · have hs : ‖(ε : ℂ)‖ = 1 := by rcases hε with rfl | rfl <;> simp
    have hτ' : ε*τ = 1 ∨ ε*τ = -1 := by
      rcases hε with rfl | rfl <;> rcases hτ with rfl | rfl <;> norm_num
    exact (d8Octant_diagonal_norm_le a b hρ p k hs hτ' h).trans (by norm_num)
  · exact (cauchyRayOrientedDiagonalPadded_norm_le hε hτ h).trans (by norm_num)

theorem d8CRDiagonal_strongLimit (a b : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (ε τ : ℝ)
    (i : CauchyD8CircleRayPiece) (f : CauchyArcL2) :
    Tendsto (fun h => d8CRDiagonal a b hρ ε τ h i f) (𝓝[>] (0:ℝ))
      (𝓝 (d8CRDiagonal a b hρ ε τ 0 i f)) := by
  rcases i with ⟨p,k⟩ | p
  · exact cauchyArcNormalOp_strongLimit (d8Octant_shortData a b hρ p k) (ε : ℂ) (ε*τ) f
  · exact cauchyRayOrientedDiagonalPadded_strongLimit ε τ f

theorem d8CRDiagonal_jump (a b : ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (i : CauchyD8CircleRayPiece) :
    d8CRDiagonal a b hρ ε 1 0 i - d8CRDiagonal a b hρ ε (-1) 0 i = d8CRJumpProjection ρ i := by
  rcases i with ⟨p,k⟩ | p
  · rcases hε with rfl | rfl
    · simpa only [d8CRDiagonal,d8CRJumpProjection,one_mul,Complex.ofReal_one,one_smul] using
        cauchyArcNormalOp_jump (d8Octant_shortData a b hρ p k) 1
    · let P := cauchyArcL2Projection (d8OctantWidth ρ)
      have hp : (-1 : ℂ) • P = -P := by
        apply ContinuousLinearMap.ext
        intro f
        change (-1 : ℂ) • P f = -P f
        exact neg_one_smul ℂ _
      have H := cauchyArcNormalOp_jump (d8Octant_shortData a b hρ p k) (-1)
      change _ = (-1 : ℂ) • P at H
      rw [hp] at H
      simpa only [d8CRDiagonal,d8CRJumpProjection,P,mul_one,neg_mul,one_mul,neg_sub,neg_neg,
        Complex.ofReal_neg,Complex.ofReal_one] using congrArg (fun U : CauchyArcOp => -U) H
  · exact cauchyRayOrientedDiagonalPadded_jump hε


/-- Assemble the 18 physical pieces on the padded Hilbert direct sum.
Every off-diagonal entry is the ordinary normalized Cauchy integral in
the original coordinates, constant across the two boundary sides.
This is the bounded boundary matrix; it does not assert global raw
fixed-offset L² convergence across touching pieces. -/
theorem d8CRAssemble_boundary (a : ℝ) {b ρ : ℝ} (hρ : 0 < ρ) (hbr : ρ ≤ b/2)
    (ε : CauchyD8CircleRayPiece → ℝ) (hε : ∀ i, ε i = 1 ∨ ε i = -1) :
    ∃ B : ℝ → CauchyPaddedBlocks CauchyD8CircleRayPiece,
      (∀ i τ, B τ i i = d8CRDiagonal a b hρ (ε i) τ 0 i) ∧
      (∀ i j, i ≠ j → ∀ τ, B τ i j = B 0 i j) ∧
      (∀ i j, i ≠ j → ∀ f : CauchyArcL2, (B 0 i j f : ℝ → ℂ) =ᵐ[volume]
        cauchySeparatedPhysicalApply (d8CRSupport ρ i) (d8CRSupport ρ j)
          (d8CRPoint a b ρ i) (d8CRPoint a b ρ j) (d8CRVel ρ j) (ε j : ℂ) f) ∧
      (∀ τ, τ = 1 ∨ τ = -1 → ‖cauchyContourAssemble (B τ)‖ ≤ 486) ∧
      cauchyContourAssemble (B 1) - cauchyContourAssemble (B (-1)) =
        cauchyContourDiag (d8CRJumpProjection ρ) := by
  classical
  have hU (i j : CauchyD8CircleRayPiece) (hij : i ≠ j) :
      ∃ T : CauchyArcOp, ‖T‖ ≤ 3/2 ∧ ∀ f : CauchyArcL2,
        (T f : ℝ → ℂ) =ᵐ[volume]
          cauchySeparatedPhysicalApply (d8CRSupport ρ i) (d8CRSupport ρ j)
            (d8CRPoint a b ρ i) (d8CRPoint a b ρ j) (d8CRVel ρ j) (ε j : ℂ) f :=
    d8CR_offdiag_realized a hρ hbr hij (by
      rcases hε j with h | h <;> simp only [h,Complex.ofReal_one,Complex.ofReal_neg,norm_neg,norm_one])
  let B (τ : ℝ) (i j : CauchyD8CircleRayPiece) : CauchyArcOp :=
    if h : i = j then d8CRDiagonal a b hρ (ε i) τ 0 i else (hU i j h).choose
  have hd (i : CauchyD8CircleRayPiece) (τ : ℝ) :
      B τ i i = d8CRDiagonal a b hρ (ε i) τ 0 i := by
    unfold B
    rw [dite_eq_left rfl]
  have ho (i j : CauchyD8CircleRayPiece) (hij : i ≠ j) (τ : ℝ) :
      B τ i j = (hU i j hij).choose := by
    unfold B
    rw [dite_eq_right hij]
  refine ⟨B,hd,fun i j hij τ => (ho i j hij τ).trans (ho i j hij 0).symm,?_,?_,?_⟩
  · intro i j hij f
    rw [ho i j hij 0]
    exact (hU i j hij).choose_spec.2 f
  · intro τ hτ
    have Hb (i j : CauchyD8CircleRayPiece) : ‖B τ i j‖ ≤ (3:ℝ)/2 := by
      by_cases hij : i = j
      · subst j
        rw [hd]
        exact d8CRDiagonal_norm_le a b hρ (hε i) hτ _ i
      · rw [ho i j hij τ]
        exact (hU i j hij).choose_spec.1
    have H := cauchyContourAssemble_norm_le_card_sq (B τ) Hb
    rw [cauchyD8CircleRayPiece_card] at H
    exact H.trans_eq (by norm_num)
  · apply cauchyContourAssemble_jump
    · intro i
      rw [hd,hd]
      exact d8CRDiagonal_jump a b hρ (hε i) i
    · intro i j hij
      exact (ho i j hij 1).trans (ho i j hij (-1)).symm

end Nuttall.DeficitI
