import Nuttall.MomentSchurAdjacentLetterCounts
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace Nuttall

open scoped BigOperators

private theorem schurTableauWeight_eq_count {R : Type*} [CommMonoid R]
    {n m : ℕ} {shape : Fin n → ℕ} (x : Fin m → R) (F : SchurCell shape → Fin m) :
    (∏ p, x (F p)) = ∏ a : Fin m, x a ^ schurCountLetter F a.val := by
  classical
  calc
    _ = ∏ a : Fin m, ∏ _p : {p // F p=a}, x a := (Fintype.prod_fiberwise' F x).symm
    _ = _ := by
      apply Finset.prod_congr rfl
      intro a _
      rw [Finset.prod_const,Finset.card_univ,Fintype.card_subtype]
      have hc : (Finset.univ.filter (fun p => F p = a)).card = schurCountLetter F a.val := by
        unfold schurCountLetter schurCountCells
        apply congrArg Finset.card
        ext p
        simp only [Finset.mem_filter,Finset.mem_univ,true_and]
        exact Fin.ext_iff
      exact congrArg (fun t : ℕ => x a ^ t) hc

/-- Every adjacent transposition of variables preserves the Schur
tableau polynomial for a straight partition. The weights in the
finite sum are paired by the proven Bender–Knuth involution. -/
theorem schurTableauPolynomial_adjacent_symm {R : Type*} [CommSemiring R]
    {n m : ℕ} {shape : Fin n → ℕ} (hs : Antitone shape) (x : Fin m → R)
    {k : ℕ} (hk : k+1<m) :
    schurTableauPolynomial shape
      (fun a => x (Equiv.swap (⟨k,by omega⟩ : Fin m) ⟨k+1,hk⟩ a)) =
    schurTableauPolynomial shape x := by
  classical
  let lo : Fin m := ⟨k,by omega⟩
  let hi : Fin m := ⟨k+1,hk⟩
  let e := Equiv.swap lo hi
  change schurTableauPolynomial shape (fun a => x (e a)) = schurTableauPolynomial shape x
  have H (F : SchurCell shape → Fin m) (hF : SchurSemistandard shape F) (a : Fin m) :
      schurCountLetter (schurAdjacentLetterSwap F k hk) (e a).val = schurCountLetter F a.val := by
    by_cases h : a=lo
    · subst a
      rw [show e lo=hi from Equiv.swap_apply_left _ _]
      exact schurAdjacentLetterSwap_count_higher hF hk
    · by_cases h' : a=hi
      · subst a
        rw [show e hi=lo from Equiv.swap_apply_right _ _]
        exact schurAdjacentLetterSwap_count_lower hs hF hk
      · rw [show e a=a from Equiv.swap_apply_of_ne_of_ne h h']
        exact schurAdjacentLetterSwap_count_other hk
          (fun he => h (Fin.ext he)) (fun he => h' (Fin.ext he))
  unfold schurTableauPolynomial
  refine Finset.sum_bij (fun F _ => schurAdjacentLetterSwap F k hk) ?_ ?_ ?_ ?_
  · intro F hF
    exact (mem_schurTableaux shape _).mpr
      (schurAdjacentLetterSwap_semistandard hs ((mem_schurTableaux shape F).mp hF) hk)
  · intro F hF G hG h
    have H' := congrArg (fun T => schurAdjacentLetterSwap T k hk) h
    rw [schurAdjacentLetterSwap_involutive_on_filling ((mem_schurTableaux shape F).mp hF) hk,
      schurAdjacentLetterSwap_involutive_on_filling ((mem_schurTableaux shape G).mp hG) hk] at H'
    exact H'
  · intro G hG
    let h := (mem_schurTableaux shape G).mp hG
    refine ⟨schurAdjacentLetterSwap G k hk,(mem_schurTableaux shape _).mpr
      (schurAdjacentLetterSwap_semistandard hs h hk),?_⟩
    exact schurAdjacentLetterSwap_involutive_on_filling h hk
  · intro F hF
    have h := (mem_schurTableaux shape F).mp hF
    calc
      (∏ p, x (e (F p))) = (∏ a : Fin m, x (e a) ^ schurCountLetter F a.val) :=
        schurTableauWeight_eq_count (fun a => x (e a)) F
      _ = (∏ a : Fin m, x a ^ schurCountLetter (schurAdjacentLetterSwap F k hk) a.val) := by
        refine Fintype.prod_equiv e _ _ ?_
        intro a
        rw [H F h a]
      _ = _ := (schurTableauWeight_eq_count x (schurAdjacentLetterSwap F k hk)).symm

#print axioms schurTableauPolynomial_adjacent_symm

end Nuttall
