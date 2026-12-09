import Nuttall.MomentSchurGrowthLocalRule
import Nuttall.MomentSchurTableauBasics
import Mathlib.Data.Nat.Find

namespace Nuttall

/-- A horizontal-strip chain with a named terminal time. Only the
initial segment through that time is used by the tableau. -/
structure SchurGrowthChain (m : ℕ) where
  rows : ℕ → ℕ → ℕ
  start : rows 0 = fun _ => 0
  strips : ∀ t, schurGrowthInterlaces (rows t) (rows (t+1))
  antitoneRow : ∀ t, Antitone (rows t)

namespace SchurGrowthChain

theorem mono_time {m : ℕ} (H : SchurGrowthChain m) (i : ℕ) :
    Monotone (fun k => H.rows k i) :=
  monotone_nat_of_le_succ (fun t => (H.strips t i).2)

private theorem cell_arrival {n m : ℕ} (H : SchurGrowthChain m)
    (c : SchurCell (fun i : Fin n => H.rows m i.val)) :
    ∃ t, t<m ∧ c.2.val < H.rows (t+1) c.1.val := by
  by_cases hm : m=0
  · subst m
    have hc := c.2.isLt
    change c.2.val < H.rows 0 c.1.val at hc
    have H₀ : H.rows 0 c.1.val = 0 := congrFun H.start c.1.val
    omega
  · refine ⟨m-1,by omega,?_⟩
    rw [show m-1+1=m by omega]
    exact c.2.isLt

/-- The letter is the first time step at which its cell is present. -/
noncomputable def tableau {n m : ℕ} (H : SchurGrowthChain m)
    (c : SchurCell (fun i : Fin n => H.rows m i.val)) : Fin m :=
  ⟨Nat.find (H.cell_arrival c),(Nat.find_spec (H.cell_arrival c)).1⟩

theorem tableau_lt_iff {n m : ℕ} (H : SchurGrowthChain m)
    (c : SchurCell (fun i : Fin n => H.rows m i.val)) {t : ℕ} (ht : t≤m) :
    (H.tableau c).val < t ↔ c.2.val < H.rows t c.1.val := by
  constructor
  · intro hc
    exact (Nat.find_spec (H.cell_arrival c)).2.trans_le (H.mono_time _ (by
      change Nat.find (H.cell_arrival c)<t at hc
      omega))
  · intro hc
    have ht₀ : 0<t := by
      by_contra! h
      have ht' : t=0 := by omega
      have H₀ : H.rows t c.1.val = 0 :=
        (congrArg (fun q => H.rows q c.1.val) ht').trans (congrFun H.start c.1.val)
      omega
    have h := Nat.find_min' (H.cell_arrival c) (m:=t-1)
      ⟨by omega, by simpa only [show t-1+1=t by omega] using hc⟩
    change Nat.find (H.cell_arrival c)<t
    omega

theorem tableau_semistandard {n m : ℕ} (H : SchurGrowthChain m) :
    SchurSemistandard (fun i : Fin n => H.rows m i.val) H.tableau := by
  constructor
  · intro c d hrow hcol
    change (H.tableau c).val ≤ (H.tableau d).val
    let t := (H.tableau d).val+1
    have ht : t≤m := (H.tableau d).isLt
    have hd := (H.tableau_lt_iff d ht).mp (Nat.lt_succ_self _)
    have hc : c.2.val < H.rows t c.1.val := by
      have E := congrArg (fun i : Fin n => H.rows t i.val) hrow
      exact lt_of_lt_of_eq (hcol.trans_lt hd) E.symm
    exact Nat.le_of_lt_succ ((H.tableau_lt_iff c ht).mpr hc)
  · intro c d hcol hrow
    change (H.tableau c).val < (H.tableau d).val
    let t := (H.tableau d).val
    have ht : t<m := (H.tableau d).isLt
    have hd : d.2.val < H.rows (t+1) d.1.val :=
      (H.tableau_lt_iff d ht).mp (Nat.lt_succ_self _)
    have hrow' : c.1.val+1≤d.1.val := Nat.succ_le_of_lt hrow
    have HC : H.rows (t+1) d.1.val ≤ H.rows t c.1.val :=
      (H.antitoneRow (t+1) hrow').trans (H.strips t c.1.val).1
    rw [← hcol] at hd
    exact (H.tableau_lt_iff c ht.le).mpr (hd.trans_le HC)

end SchurGrowthChain

#print axioms SchurGrowthChain.tableau_lt_iff
#print axioms SchurGrowthChain.tableau_semistandard

end Nuttall
