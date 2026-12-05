import Nuttall.MomentSchurTableauBasics

namespace Nuttall

open scoped BigOperators

/-- A lower partner immediately below a cell whose letter is k.
The lower letter is k+1. -/
def schurHasPairedBelow {n m : ℕ} {shape : Fin n → ℕ}
    (F : SchurCell shape → Fin m) (k : ℕ) (p : SchurCell shape) : Prop :=
  (F p).val=k ∧ ∃ q : SchurCell shape,
    q.1.val=p.1.val+1 ∧ q.2.val=p.2.val ∧ (F q).val=k+1

/-- An upper partner immediately above a cell whose letter is k+1.
The upper letter is k. -/
def schurHasPairedAbove {n m : ℕ} {shape : Fin n → ℕ}
    (F : SchurCell shape → Fin m) (k : ℕ) (p : SchurCell shape) : Prop :=
  (F p).val=k+1 ∧ ∃ q : SchurCell shape,
    p.1.val=q.1.val+1 ∧ q.2.val=p.2.val ∧ (F q).val=k

/-- Along a row's k block, paired letters form a prefix. A lower
partner exists at the earlier column whenever one exists to its right. -/
theorem schur_paired_below_prefix {n m : ℕ} {shape : Fin n → ℕ}
    {F : SchurCell shape → Fin m} (hF : SchurSemistandard shape F)
    {k : ℕ} {p d : SchurCell shape} (hrow : p.1=d.1)
    (hcol : p.2.val≤d.2.val) (hp : (F p).val=k)
    (hd : schurHasPairedBelow F k d) :
    schurHasPairedBelow F k p := by
  obtain ⟨_,q,hqr,hqc,hq⟩ := hd
  let c : SchurCell shape := ⟨q.1, ⟨p.2.val, by
    have H := q.2.isLt
    omega⟩⟩
  have hc : c.2.val=p.2.val := rfl
  have hpr : p.1.val<q.1.val := by
    have H := congrArg Fin.val hrow
    omega
  have hlo : F p<F c := hF.2 p c hc.symm hpr
  have hhi : F c≤F q := hF.1 c q rfl (by dsimp [c]; omega)
  have hloN : (F p).val<(F c).val := hlo
  have hhiN : (F c).val≤(F q).val := hhi
  have hval : (F c).val=k+1 := by omega
  refine ⟨hp,c,?_,hc,hval⟩
  simpa only [c,hrow] using hqr

/-- Along a row's (k+1) block, paired letters form a suffix. The
shape hypothesis ensures the upper row also contains the later cell. -/
theorem schur_paired_above_suffix {n m : ℕ} {shape : Fin n → ℕ}
    (hshape : Antitone shape) {F : SchurCell shape → Fin m} (hF : SchurSemistandard shape F)
    {k : ℕ} {p d : SchurCell shape} (hrow : p.1=d.1)
    (hcol : p.2.val≤d.2.val) (hd : (F d).val=k+1)
    (hp : schurHasPairedAbove F k p) :
    schurHasPairedAbove F k d := by
  obtain ⟨_,q,hqr,hqc,hq⟩ := hp
  have hqr' : q.1<d.1 := by
    have H := congrArg Fin.val hrow
    change q.1.val<d.1.val
    omega
  let c : SchurCell shape := ⟨q.1, ⟨d.2.val, d.2.isLt.trans_le (hshape hqr'.le)⟩⟩
  have hc : c.2.val=d.2.val := rfl
  have hhi : F c<F d := hF.2 c d hc hqr'
  have hlo : F q≤F c := hF.1 q c rfl (by dsimp [c]; omega)
  have hloN : (F q).val≤(F c).val := hlo
  have hhiN : (F c).val<(F d).val := hhi
  have hval : (F c).val=k := by omega
  refine ⟨hd,c,?_,hc,hval⟩
  simpa only [c,hrow] using hqr

#print axioms schur_paired_below_prefix
#print axioms schur_paired_above_suffix

end Nuttall
