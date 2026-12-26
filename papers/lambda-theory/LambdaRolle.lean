import Std

/-!
Lambda VI §3. Variation reduction on a finite grid.
A sign is a strict mark, true for positive and false for negative.
Unmarked positions are skipped. The sign of a forward difference
is encoded using only the comparison of two adjacent values.
-/

namespace Lambda.Rolle

abbrev Marks := Bool → Nat → Prop

/-- An alternating list of n+1 marked points in [L,U]. -/
def Alt (P : Marks) (L U : Nat) (b : Bool) : Nat → Prop
  | 0 => ∃ i, L ≤ i ∧ i ≤ U ∧ P b i
  | n+1 => ∃ i, L ≤ i ∧ i ≤ U ∧ P b i ∧ Alt P (i+1) U (!b) n

theorem first {P : Marks} {L U n : Nat} {b : Bool} (h : Alt P L U b n) :
    ∃ i, L ≤ i ∧ i ≤ U ∧ P b i := by
  cases n with
  | zero => exact h
  | succ n =>
    obtain ⟨i, lo, hi, he, _⟩ := h
    exact ⟨i, lo, hi, he⟩

theorem extend_left {P : Marks} {L T U n : Nat} {b : Bool}
    (h : Alt P L U b n) (ht : T ≤ L) : Alt P T U b n := by
  cases n with
  | zero =>
    obtain ⟨i, lo, hi, he⟩ := h
    exact ⟨i, by omega, hi, he⟩
  | succ n =>
    obtain ⟨i, lo, hi, he, hr⟩ := h
    exact ⟨i, by omega, hi, he, hr⟩

/-- Between opposite marks a derivative mark must occur on some edge. -/
def Crossing (P Q : Marks) (U : Nat) : Prop :=
  ∀ (b : Bool) (i j : Nat), i < j → j ≤ U → P b i → P (!b) j →
    ∃ k, i ≤ k ∧ k < j ∧ Q (!b) k

/-- The selected edges are strictly ordered even when there are zeros. -/
theorem drop_one {P Q : Marks} {L U n : Nat} {b : Bool}
    (hc : Crossing P Q U) (h : Alt P L U b (n+1)) :
    Alt Q L (U-1) (!b) n := by
  induction n generalizing L b with
  | zero =>
    obtain ⟨i, lo, _, pi, tail⟩ := h
    obtain ⟨j, hj, hj', pj⟩ := first tail
    obtain ⟨k, hk, hk', qk⟩ := hc b i j hj hj' pi pj
    exact ⟨k, by omega, by omega, qk⟩
  | succ n ih =>
    obtain ⟨i, lo, _, pi, tail⟩ := h
    obtain ⟨j, hj, hi, pj, tail'⟩ := tail
    obtain ⟨k, hk, hk', qk⟩ := hc b i j hj hi pi pj
    have sub : Alt P j U (!b) (n+1) :=
      ⟨j, by omega, hi, pj, tail'⟩
    exact ⟨k, by omega, by omega, qk, extend_left (ih sub) (by omega)⟩

variable {α : Type} (le : α → α → Prop)

/-- The positive and negative directions for an arbitrary total preorder. -/
def dir (b : Bool) (x y : α) : Prop :=
  if b then le x y else le y x

def value (z : α) (x : Nat → α) (b : Bool) (i : Nat) : Prop :=
  ¬ dir le b (x i) z

def diff (x : Nat → α) (b : Bool) (i : Nat) : Prop :=
  ¬ dir le b (x (i+1)) (x i)

theorem dir_trans (tr : ∀ a b c, le a b → le b c → le a c)
    {b : Bool} {x y z : α} (h : dir le b x y) (g : dir le b y z) :
    dir le b x z := by
  cases b with
  | true => exact tr _ _ _ h g
  | false => exact tr _ _ _ g h

/-- A violation of monotonicity on [i,j] gives an adjacent violation. -/
theorem edge_witness [DecidableRel le] (tr : ∀ a b c, le a b → le b c → le a c)
    (x : Nat → α) (b : Bool) (i j : Nat) (hij : i < j)
    (h : ¬ dir le b (x i) (x j)) :
    ∃ k, i ≤ k ∧ k < j ∧ ¬ dir le b (x k) (x (k+1)) := by
  induction j with
  | zero => exact False.elim (Nat.not_lt_zero i hij)
  | succ j ih =>
    letI : Decidable (dir le b (x j) (x (j+1))) := by
      unfold dir
      split <;> infer_instance
    by_cases hj : dir le b (x j) (x (j+1))
    · have hlt : i < j := by
        by_cases he : i = j
        · subst i
          exact False.elim (h hj)
        · omega
      obtain ⟨k, lo, hi, hk⟩ := ih hlt (fun hp => h (dir_trans le tr hp hj))
      exact ⟨k, lo, by omega, hk⟩
    · exact ⟨j, by omega, by omega, hj⟩

/-- Application to genuine forward differences, without division,
    differentiation or an appeal to the continuous Rolle theorem. -/
theorem difference_crossing [DecidableRel le]
    (tr : ∀ a b c, le a b → le b c → le a c)
    (tot : ∀ a b, le a b ∨ le b a)
    (z : α) (x : Nat → α) (U : Nat) :
    Crossing (value le z x) (diff le x) U := by
  intro b i j hij _ pi pj
  have hj : dir le b (x j) z := by
    cases b with
    | true => exact (tot _ _).resolve_right pj
    | false => exact (tot _ _).resolve_left pj
  have hp : ¬ dir le b (x i) (x j) := fun h => pi (dir_trans le tr h hj)
  obtain ⟨k, lo, hi, hk⟩ := edge_witness le tr x b i j hij hp
  refine ⟨k, lo, hi, ?_⟩
  cases b <;> exact hk

/-- A normalized reduction chain. At each step the normalized sequence
    x has the given signs on [0,U]. Its forward differences feed the
    next step. A constant sign multiplier can be absorbed in x. -/
inductive Chain (z : α) : Nat → Nat → Marks → Prop where
  | base {U : Nat} {P : Marks}
      (oneSide : ∀ b i j, i < j → j ≤ U → P b i → ¬ P (!b) j) :
      Chain z 0 U P
  | step {n U : Nat} {P : Marks} (x : Nat → α)
      (normalize : ∀ b i, i ≤ U → P b i → value le z x b i)
      (next : Chain z n (U-1) (diff le x)) :
      Chain z (n+1) U P

/-- If d successive normalized reductions give a weakly one-sided
    sequence, the input cannot contain d+2 alternating nonzero values. -/
theorem variation_bound [DecidableRel le]
    (tr : ∀ a b c, le a b → le b c → le a c)
    (tot : ∀ a b, le a b ∨ le b a)
    {z : α} {n U : Nat} {P : Marks} (hc : Chain le z n U P) :
    ∀ b : Bool, ¬ Alt P 0 U b (n+1) := by
  induction hc with
  | base oneSide =>
    intro b h
    obtain ⟨i, _, _, hi, tail⟩ := h
    obtain ⟨j, lo, hj, hj'⟩ := first tail
    exact oneSide b i j lo hj hi hj'
  | @step n U P x normalize next ih =>
    intro b h
    have hcross : Crossing P (diff le x) U := by
      intro c i j lo hi pi pj
      exact difference_crossing le tr tot z x U c i j lo hi
        (normalize c i (by omega) pi) (normalize (!c) j hi pj)
    exact ih (!b) (drop_one hcross h)

/-- Each of the first m disjoint windows of length L starting at T
    contains both strict signs. -/
def Mixed (P : Marks) (T L m : Nat) : Prop :=
  ∀ i : Nat, i < m → ∀ b : Bool, ∃ k,
    T+i*L ≤ k ∧ k < T+(i+1)*L ∧ P b k

theorem alternating_of_mixed {P : Marks} {T L U n : Nat}
    (hm : Mixed P T L (n+1)) (hU : T+(n+1)*L ≤ U+1) (b : Bool) :
    Alt P T U b n := by
  induction n generalizing T b with
  | zero =>
    obtain ⟨k, lo, hi, hk⟩ := hm 0 (by omega) b
    rw [Nat.zero_mul] at lo
    exact ⟨k, by omega, by omega, hk⟩
  | succ n ih =>
    obtain ⟨k, lo, hi, hk⟩ := hm 0 (by omega) b
    rw [Nat.zero_mul] at lo
    rw [Nat.one_mul] at hi
    have hm' : Mixed P (T+L) L (n+1) := by
      intro i hi' b'
      obtain ⟨a, ha, ha', he⟩ := hm (i+1) (by omega) b'
      rw [Nat.add_mul i, Nat.one_mul] at ha
      rw [Nat.add_mul (i+1), Nat.one_mul] at ha'
      exact ⟨a, by omega, by omega, he⟩
    rw [Nat.add_mul (n+1), Nat.one_mul] at hU
    refine ⟨k, by omega, by omega, hk, ?_⟩
    exact extend_left (ih hm' (by omega) (!b)) (by omega)

/-- The d+2 mixed windows in VI §3 rule out a reduction chain of depth d. -/
theorem mixed_obstruction [DecidableRel le]
    (tr : ∀ a b c, le a b → le b c → le a c)
    (tot : ∀ a b, le a b ∨ le b a)
    {z : α} {n U L T : Nat} {P : Marks} (hc : Chain le z n U P)
    (hU : T+(n+2)*L ≤ U+1) : ¬ Mixed P T L (n+2) :=
  fun hm => variation_bound le tr tot hc true (extend_left (alternating_of_mixed hm hU true) (Nat.zero_le T))

#print axioms alternating_of_mixed
#print axioms mixed_obstruction
#print axioms drop_one
#print axioms difference_crossing
#print axioms variation_bound

end Lambda.Rolle
