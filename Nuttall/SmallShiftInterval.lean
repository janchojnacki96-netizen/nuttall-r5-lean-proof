import W5.ThetaSignedFixedPointMultiplication
import Mathlib.Data.Rat.Floor
import Nuttall.FiniteScalarScore

namespace Nuttall.SmallShiftInterval

open W5
open scoped BigOperators

abbrev Box := FixedIntInterval

def scale : ℕ := 2^40

private theorem scale_pos : 0 < scale := by decide

private theorem scale_pos_real : 0 < (scale:ℝ) := by exact_mod_cast scale_pos

def Contains (B : Box) (x : ℝ) : Prop :=
  (B.asQInterval scale).ContainsReal x

def point (n : ℤ) : Box := ⟨n*scale, n*scale⟩

theorem point_contains (n : ℤ) : Contains (point n) n := by
  have h : (scale:ℚ) ≠ 0 := by exact_mod_cast scale_pos.ne'
  simp [Contains, point, FixedIntInterval.asQInterval, QInterval.ContainsReal, h]

def round (I : QInterval) : Box := ⟨⌊I.lo*scale⌋, ⌈I.hi*scale⌉⟩

theorem round_contains {I : QInterval} {x : ℝ} (hx : I.ContainsReal x) :
    Contains (round I) x := by
  have hs : 0 < (scale:ℚ) := by exact_mod_cast scale_pos
  have hlo : ((⌊I.lo * scale⌋ : ℤ) : ℚ) / scale ≤ I.lo :=
    (div_le_iff₀ hs).2 (Int.floor_le _)
  have hhi : I.hi ≤ ((⌈I.hi * scale⌉ : ℤ) : ℚ) / scale :=
    (le_div_iff₀ hs).2 (Int.le_ceil _)
  exact ⟨(Rat.cast_mono hlo).trans hx.1, hx.2.trans (Rat.cast_mono hhi)⟩

def ratio (a b : ℕ) : Box := round ⟨(a:ℚ)/b, (a:ℚ)/b⟩

theorem ratio_contains (a b : ℕ) : Contains (ratio a b) ((a:ℝ)/b) := by
  apply round_contains
  simp [QInterval.ContainsReal]

/-- Share the endpoint products and divide by the dyadic scale by shifting. -/
def mul (a b : Box) : Box :=
  let ll := a.lo*b.lo
  let lh := a.lo*b.hi
  let hl := a.hi*b.lo
  let hh := a.hi*b.hi
  ⟨min (min ll lh) (min hl hh) >>> (40:ℕ),
    -((-(max (max ll lh) (max hl hh))) >>> (40:ℕ))⟩

private theorem mul_eq (a b : Box) : mul a b = a.mul scale b := by
  simp only [mul, Int.shiftRight_eq_div_pow, FixedIntInterval.mul, FixedIntInterval.productMin,
    FixedIntInterval.productMax, scale, Nat.cast_pow, Nat.cast_ofNat]

theorem mul_contains {a b : Box} {x y : ℝ} (hx : Contains a x) (hy : Contains b y) :
    Contains (mul a b) (x*y) := by
  rw [mul_eq]
  exact FixedIntInterval.mul_containsReal scale (by exact_mod_cast scale_pos) a b x y hx hy

/-- Multiplication by an exact natural number needs no rounding. -/
def scaleNat (a : Box) (n : ℕ) : Box := ⟨a.lo*n, a.hi*n⟩

theorem scaleNat_contains {a : Box} {x : ℝ} (hx : Contains a x) (n : ℕ) :
    Contains (scaleNat a n) (x*(n:ℝ)) := by
  have hcast (z : ℤ) : ((((z*(n:ℤ):ℤ):ℚ)/((scale:ℤ):ℚ):ℚ):ℝ) =
      (((z:ℚ)/((scale:ℤ):ℚ):ℚ):ℝ)*(n:ℝ) := by
    push_cast
    ring
  change ((((a.lo*(n:ℤ):ℤ):ℚ)/((scale:ℤ):ℚ):ℚ):ℝ) ≤ x*(n:ℝ) ∧
    x*(n:ℝ) ≤ ((((a.hi*(n:ℤ):ℤ):ℚ)/((scale:ℤ):ℚ):ℚ):ℝ)
  rw [hcast, hcast]
  exact ⟨mul_le_mul_of_nonneg_right hx.1 (Nat.cast_nonneg n),
    mul_le_mul_of_nonneg_right hx.2 (Nat.cast_nonneg n)⟩

theorem add_contains {a b : Box} {x y : ℝ} (hx : Contains a x) (hy : Contains b y) :
    Contains (a.add b) (x+y) := by
  unfold Contains
  rw [FixedIntInterval.asQInterval_add]
  exact QInterval.add_containsReal hx hy

theorem neg_contains {a : Box} {x : ℝ} (hx : Contains a x) : Contains a.neg (-x) := by
  unfold Contains
  rw [FixedIntInterval.asQInterval_neg]
  exact QInterval.neg_containsReal hx

theorem sub_contains {a b : Box} {x y : ℝ} (hx : Contains a x) (hy : Contains b y) :
    Contains (a.sub b) (x-y) := by
  unfold Contains
  rw [FixedIntInterval.asQInterval_sub]
  exact QInterval.sub_containsReal hx hy

def pow (a : Box) : ℕ → Box
  | 0 => point 1
  | n+1 => mul (pow a n) a

theorem pow_contains {a : Box} {x : ℝ} (hx : Contains a x) (n : ℕ) :
    Contains (pow a n) (x^n) := by
  induction n with
  | zero => simpa only [pow, pow_zero, Int.cast_one] using point_contains 1
  | succ n ih => simpa only [pow, pow_succ] using mul_contains ih hx

def sum {α : Type*} (s : Finset α) (f : α → Box) : Box :=
  let ends := ∑ i ∈ s, let a := f i; (a.lo, a.hi)
  ⟨ends.1, ends.2⟩

theorem sum_contains {α : Type*} {s : Finset α} {f : α → Box} {x : α → ℝ}
    (hx : ∀ i ∈ s, Contains (f i) (x i)) :
    Contains (sum s f) (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [sum, Finset.sum_empty, Prod.fst_zero, Prod.snd_zero, point, zero_mul,
      Int.cast_zero] using point_contains 0
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    have hf : sum (insert i s) f = (f i).add (sum s f) := by
      simp only [sum, Finset.sum_insert hi, Prod.fst_add, Prod.snd_add, FixedIntInterval.add]
    rw [hf]
    exact add_contains (hx i (Finset.mem_insert_self _ _))
      (ih (fun j hj => hx j (Finset.mem_insert_of_mem hj)))

def inverseSqrt (n : ℕ) : Box :=
  let a := Nat.sqrt (scale^2/n)
  ⟨(a:ℤ), (a:ℤ)+1⟩

theorem inverseSqrt_contains {n : ℕ} (hn : 0 < n) :
    Contains (inverseSqrt n) (1/Real.sqrt (n:ℝ)) := by
  let a := Nat.sqrt (scale^2/n)
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hsq : a^2*n ≤ scale^2 := (Nat.le_div_iff_mul_le hn).1 (Nat.sqrt_le' _)
  have hu : scale^2 ≤ n*(a+1)^2 := by
    have h := ((Nat.div_lt_iff_lt_mul hn).1 (Nat.lt_succ_sqrt' (scale^2/n))).le
    simpa only [mul_comm] using h
  have hcast (z : ℤ) : (((z:ℚ)/((scale:ℤ):ℚ):ℚ):ℝ) = (z:ℝ)/(scale:ℝ) := by
    simp only [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, Int.cast_natCast]
  change (((((a:ℤ):ℚ)/((scale:ℤ):ℚ)):ℚ):ℝ) ≤ 1/Real.sqrt (n:ℝ) ∧
    1/Real.sqrt (n:ℝ) ≤ ((((((a:ℤ)+1:ℤ):ℚ)/((scale:ℤ):ℚ)):ℚ):ℝ)
  rw [hcast, hcast]
  simp only [Int.cast_add, Int.cast_natCast, Int.cast_one]
  change (a:ℝ)/(scale:ℝ) ≤ 1/Real.sqrt (n:ℝ) ∧
    1/Real.sqrt (n:ℝ) ≤ ((a:ℝ)+1)/(scale:ℝ)
  constructor
  · apply (div_le_div_iff₀ scale_pos_real (Real.sqrt_pos.2 hn')).2
    rw [one_mul]
    apply (sq_le_sq₀ (by positivity) scale_pos_real.le).1
    rw [mul_pow, Real.sq_sqrt hn'.le]
    exact_mod_cast hsq
  · simpa only [Nat.cast_add, Nat.cast_one] using scalarWeight_sound scale_pos hn hu

def absUnits (a : Box) : ℕ := max a.lo.natAbs a.hi.natAbs

theorem absUnits_contains {a : Box} {x : ℝ} (hx : Contains a x) :
    |x| ≤ (absUnits a:ℝ)/scale := by
  have hl : -((absUnits a:ℕ):ℤ) ≤ a.lo := by
    have h : (a.lo.natAbs:ℤ) ≤ (absUnits a:ℤ) := by
      exact_mod_cast le_max_left a.lo.natAbs a.hi.natAbs
    rw [neg_le]
    exact (by simpa only [Int.natAbs_neg] using Int.le_natAbs (a := -a.lo) :
      -a.lo ≤ (a.lo.natAbs:ℤ)).trans h
  have hh : a.hi ≤ (absUnits a:ℤ) := by
    have h : (a.hi.natAbs:ℤ) ≤ (absUnits a:ℤ) := by
      exact_mod_cast le_max_right a.lo.natAbs a.hi.natAbs
    exact Int.le_natAbs.trans h
  have hl' : -(absUnits a:ℝ) ≤ (a.lo:ℝ) := by exact_mod_cast hl
  have hh' : (a.hi:ℝ) ≤ (absUnits a:ℝ) := by exact_mod_cast hh
  simp only [Contains, FixedIntInterval.asQInterval, QInterval.ContainsReal,
    Rat.cast_div, Rat.cast_intCast, Int.cast_natCast] at hx
  exact abs_le.2
    ⟨(by simpa only [neg_div] using
       (div_le_div_of_nonneg_right hl' scale_pos_real.le).trans hx.1),
      hx.2.trans (div_le_div_of_nonneg_right hh' scale_pos_real.le)⟩

end Nuttall.SmallShiftInterval
