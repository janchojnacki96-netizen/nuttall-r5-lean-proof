import Std

/-!
Lambda VI, theorem 1, (2) ⇒ (3), including a finite obstruction.
The input is the sign of each entry, encoded by a value of arbitrary type
with a distinguished zero. No analytic hypothesis enters the proofs.
-/

namespace Lambda

/-- Count a zero or a change of sign on the edge (r,r+1). -/
def edge {α : Type} [DecidableEq α] (zero : α)
    (D : Nat → Nat → α) (n r : Nat) : Nat :=
  if D n r = zero then 1 else if D n r = D n (r+1) then 0 else 1

/-- Positions 1 through R, including the edge (R,R+1). -/
def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | R+1 => total f R + f (R+1)

/-- This is the elementary eps-delta definition with eps = 1/K. -/
def Sparse (f : Nat → Nat) : Prop :=
  ∀ K : Nat, ∃ t : Nat, ∀ R : Nat, t ≤ R → K * total f R ≤ R

theorem total_add (f g : Nat → Nat) (R : Nat) :
    total (fun r => f r + g r) R = total f R + total g R := by
  induction R with
  | zero => rfl
  | succ R ih => simp only [total, ih]; omega

theorem sparse_add {f g : Nat → Nat} (hf : Sparse f) (hg : Sparse g) :
    Sparse (fun r => f r + g r) := by
  intro K
  obtain ⟨t, ht⟩ := hf (2*K)
  obtain ⟨u, hu⟩ := hg (2*K)
  refine ⟨max t u, ?_⟩
  intro R h
  have a := ht R (by omega)
  have b := hu R (by omega)
  rw [Nat.mul_assoc] at a b
  rw [total_add, Nat.mul_add]
  omega

theorem total_mono (f : Nat → Nat) {r s : Nat} (h : r ≤ s) :
    total f r ≤ total f s := by
  induction s with
  | zero => have : r = 0 := by omega
            subst r
            exact Nat.le_refl _
  | succ s ih =>
    by_cases hlt : r ≤ s
    · have hprev := ih hlt
      rw [total]
      omega
    · have : r = s+1 := by omega
      subst r
      exact Nat.le_refl _

theorem free_edge (f : Nat → Nat) {t R r : Nat}
    (h : total f t = total f R) (lo : t < r) (hi : r ≤ R) : f r = 0 := by
  cases r with
  | zero => omega
  | succ r =>
    have a := total_mono f (r:=t) (s:=r) (by omega)
    have b := total_mono f hi
    rw [total] at b
    omega

/-- If each of b consecutive disjoint windows has a fault, there are
    at least b faults above T. This also applies to multiplicity counts. -/
theorem obstruction (f : Nat → Nat) (T L b : Nat)
    (h : ∀ a : Nat, a < b →
      total f (T+a*L) ≠ total f (T+(a+1)*L)) :
    total f T + b ≤ total f (T+b*L) := by
  induction b with
  | zero => simp
  | succ b ih =>
    have a := ih (fun i hi => h i (by omega))
    have c := h b (by omega)
    have d := total_mono f (r:=T+b*L) (s:=T+(b+1)*L) (by
      rw [Nat.add_mul, Nat.one_mul]
      omega)
    omega

/-- Finite certificate, with no asymptotics. -/
theorem cheap_window (f : Nat → Nat) (T L b : Nat)
    (h : total f (T+b*L) < total f T + b) :
    ∃ a : Nat, a < b ∧ total f (T+a*L) = total f (T+(a+1)*L) := by
  induction b with
  | zero => simp at h
  | succ b ih =>
    by_cases he : total f (T+b*L) = total f (T+(b+1)*L)
    · exact ⟨b, by omega, he⟩
    · have hprev := total_mono f (r:=T+b*L) (s:=T+(b+1)*L) (by
        rw [Nat.add_mul, Nat.one_mul]
        omega)
      obtain ⟨a, ha, eq⟩ := ih (by omega)
      exact ⟨a, by omega, eq⟩

theorem sparse_window {f : Nat → Nat} (hs : Sparse f) (T L : Nat) :
    ∃ u : Nat, T ≤ u ∧ total f u = total f (u+L) := by
  obtain ⟨t, ht⟩ := hs (L+1)
  let v := T+t
  let b := v+1
  have h := ht (v+b*L) (by unfold v; omega)
  have hc : total f (v+b*L) < total f v + b := by
    apply Decidable.byContradiction
    intro hn
    have hu := Nat.mul_le_mul_left (L+1)
      (show b ≤ total f (v+b*L) from by omega)
    have hv := Nat.le_trans hu h
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm L b] at hv
    unfold b at hv
    omega
  obtain ⟨a, _, he⟩ := cheap_window f v L b hc
  refine ⟨v+a*L, by unfold v; omega, ?_⟩
  rw [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc] at he
  exact he

variable {α : Type} [DecidableEq α] (zero : α) (D : Nat → Nat → α)

/-- Sum over columns 1 through N. -/
def joint : Nat → Nat → Nat
  | 0, _ => 0
  | N+1, r => joint N r + edge zero D (N+1) r

theorem sparse_joint (hs : ∀ n : Nat, 1 ≤ n → Sparse (edge zero D n))
    (N : Nat) : Sparse (joint zero D N) := by
  induction N with
  | zero =>
    intro K
    refine ⟨0, ?_⟩
    intro R hR
    clear hR
    have hz : total (joint zero D 0) R = 0 := by
      induction R with
      | zero => rfl
      | succ R ih => rw [total, ih, joint, Nat.add_zero]
    rw [hz, Nat.mul_zero]
    omega
  | succ N ih => exact sparse_add ih (hs (N+1) (by omega))

theorem joint_zero {n N r : Nat} (hn : 1 ≤ n) (hle : n ≤ N)
    (h : joint zero D N r = 0) :
    D n r ≠ zero ∧ D n r = D n (r+1) := by
  induction N with
  | zero => omega
  | succ N ih =>
    rw [joint] at h
    by_cases he : n = N+1
    · subst n
      simp only [edge] at h
      split at h
      · omega
      · split at h
        · exact ⟨by assumption, by assumption⟩
        · omega
    · exact ih (by omega) (by omega)

/-- On an inclusive block of L+1 entries each sign is a fixed nonzero
    value, potentially different for different columns and blocks. -/
def Block (N u L : Nat) : Prop :=
  ∀ n : Nat, 1 ≤ n → n ≤ N →
    D n (u+1) ≠ zero ∧ ∀ k : Nat, k ≤ L → D n (u+1+k) = D n (u+1)

theorem block_of_free {N u L : Nat} (hL : 0 < L)
    (h : total (joint zero D N) u = total (joint zero D N) (u+L)) :
    Block zero D N u L := by
  intro n hn hle
  have step (k : Nat) (hk : k < L) :=
    joint_zero zero D hn hle (r:=u+1+k)
      (free_edge (joint zero D N) h (by omega) (by omega))
  refine ⟨(step 0 hL).1, ?_⟩
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih => exact (step k hk).2.symm.trans (ih (by omega))

theorem common_blocks (hs : ∀ n : Nat, 1 ≤ n → Sparse (edge zero D n))
    (N T L : Nat) (hL : 0 < L) :
    ∃ u : Nat, T ≤ u ∧ Block zero D N u L := by
  obtain ⟨u, hu, he⟩ := sparse_window (sparse_joint zero D hs N) T L
  exact ⟨u, hu, block_of_free zero D hL he⟩

/-- A forbidden length on a tail forces linear growth of the total
    number of bad edges, even when the offending column may change. -/
theorem count_of_forbidden (N T L : Nat) (hL : 0 < L)
    (h : ∀ u : Nat, T ≤ u → ¬ Block zero D N u L) (b : Nat) :
    total (joint zero D N) T + b ≤ total (joint zero D N) (T+b*L) := by
  apply obstruction
  intro a _ he
  apply h (T+a*L) (by omega)
  apply block_of_free zero D hL
  rw [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc] at he
  exact he

/-- The arithmetic condition on the dyadic windows (R, 2R] of KONTROLA.md. -/
def Dyadic (f : Nat → Nat) : Prop :=
  ∀ K : Nat, ∃ t : Nat, ∀ R : Nat, t ≤ R →
    K * (total f (2*R) - total f R) ≤ R

theorem dyadic_iff_sparse (f : Nat → Nat) : Dyadic f ↔ Sparse f := by
  constructor
  · intro hd K
    obtain ⟨t, ht⟩ := hd (4*K)
    let C := (4*K) * total f (2*t+2)
    have aux (R : Nat) : (4*K) * total f R ≤ C + 3*R := by
      induction R using Nat.strongRecOn with
      | ind R ih =>
        by_cases small : R ≤ 2*t+2
        · have hb : (4*K) * total f R ≤ C :=
            Nat.mul_le_mul_left (4*K) (total_mono f small)
          omega
        · let x := (R+1)/2
          have hlt : x < R := by unfold x; omega
          have hr : R ≤ 2*x := by unfold x; omega
          have hx := ht x (by unfold x; omega)
          have hp := ih x hlt
          have hstep := Nat.mul_le_mul_left (4*K) (total_mono f hr)
          rw [Nat.mul_sub] at hx
          unfold x at *
          omega
    refine ⟨C, ?_⟩
    intro R hR
    have hu := aux R
    rw [Nat.mul_assoc] at hu
    omega
  · intro hs K
    obtain ⟨t, ht⟩ := hs (2*K)
    refine ⟨t, ?_⟩
    intro R hR
    have hu := ht (2*R) (by omega)
    rw [Nat.mul_assoc] at hu
    have hstep := Nat.mul_le_mul_left K (Nat.sub_le (total f (2*R)) (total f R))
    omega

/-- It suffices to control each column separately on dyadic windows. -/
theorem dyadic_blocks
    (hd : ∀ n : Nat, 1 ≤ n → Dyadic (edge zero D n))
    (N T L : Nat) (hL : 0 < L) :
    ∃ u : Nat, T ≤ u ∧ Block zero D N u L :=
  common_blocks zero D (fun n hn => (dyadic_iff_sparse _).mp (hd n hn)) N T L hL

/-- Finite test. A single strict inequality on the aggregate edge count
    suffices. The resulting block also has an explicit upper endpoint. -/
theorem finite_blocks (N T L b : Nat) (hL : 0 < L)
    (h : total (joint zero D N) (T+b*L) < total (joint zero D N) T + b) :
    ∃ u : Nat, T ≤ u ∧ u+L ≤ T+b*L ∧ Block zero D N u L := by
  obtain ⟨a, ha, he⟩ := cheap_window _ T L b h
  have hh := Nat.mul_le_mul_right L (show a+1 ≤ b from ha)
  rw [Nat.add_mul, Nat.one_mul] at hh
  rw [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc] at he
  exact ⟨T+a*L, by omega, by omega, block_of_free zero D hL he⟩

#print axioms finite_blocks
#print axioms dyadic_iff_sparse
#print axioms dyadic_blocks
#print axioms common_blocks
#print axioms count_of_forbidden

end Lambda
