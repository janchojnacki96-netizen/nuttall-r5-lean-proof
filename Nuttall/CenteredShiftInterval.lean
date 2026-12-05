import Nuttall.CenteredIntegerPolynomial
import Nuttall.CenteredShiftPolynomial
import Nuttall.WideReciprocalSqrt
import Nuttall.SmallShiftInterval

namespace Nuttall

open W5
open SmallShiftInterval (Box Contains)
open scoped Polynomial BigOperators

private def boxIntMidpoint (D : Box) : ℤ := (D.lo+D.hi)/2
private def boxIntRadius (D : Box) : ℕ :=
  max (boxIntMidpoint D-D.lo).natAbs (D.hi-boxIntMidpoint D).natAbs

private theorem abs_deviation_le_boxIntRadius {D : Box} {d : ℝ} (hd : Contains D d) :
    |(SmallShiftInterval.scale:ℝ)*d-(boxIntMidpoint D:ℝ)| ≤ (boxIntRadius D:ℝ) := by
  let c := boxIntMidpoint D
  let R := boxIntRadius D
  let s : ℝ := SmallShiftInterval.scale
  have hs : 0 < s := by norm_num [s,SmallShiftInterval.scale]
  simp only [Contains,FixedIntInterval.asQInterval,QInterval.ContainsReal,
    Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast,Int.cast_natCast] at hd
  have Hlo : (D.lo:ℝ) ≤ s*d := by
    simpa only [s, mul_comm d s] using (div_le_iff₀ hs).1 hd.1
  have Hhi : s*d ≤ (D.hi:ℝ) := by
    simpa only [s, mul_comm d s] using (le_div_iff₀ hs).1 hd.2
  have hL : (c:ℝ)-(D.lo:ℝ) ≤ R := by
    have H : ((c-D.lo).natAbs:ℝ) ≤ R := by
      exact_mod_cast (le_max_left (c-D.lo).natAbs (D.hi-c).natAbs)
    simpa only [Nat.cast_natAbs,Int.cast_abs,Int.cast_sub] using
      (le_abs_self ((c-D.lo:ℤ):ℝ)).trans (by simpa only [Nat.cast_natAbs,Int.cast_abs] using H)
  have hU : (D.hi:ℝ)-(c:ℝ) ≤ R := by
    have H : ((D.hi-c).natAbs:ℝ) ≤ R := by
      exact_mod_cast (le_max_right (c-D.lo).natAbs (D.hi-c).natAbs)
    simpa only [Nat.cast_natAbs,Int.cast_abs,Int.cast_sub] using
      (le_abs_self ((D.hi-c:ℤ):ℝ)).trans (by simpa only [Nat.cast_natAbs,Int.cast_abs] using H)
  exact abs_le.mpr ⟨by linarith only [Hlo,hL],by linarith only [Hhi,hU]⟩

/-- Raw coefficient enclosure by exact translation about the dyadic center. -/
def centeredRawShiftBoxFromCoeffs (M : ℕ) (A : ℕ → ℤ) (D : Box) : Box :=
  let s := SmallShiftInterval.scale
  let B := centeredIntegerCoeff A M (boxIntMidpoint D)
  let R := centeredIntegerRemainder B M (boxIntRadius D)
  SmallShiftInterval.round ⟨((B 0-(R:ℤ):ℤ):ℚ)/(s:ℚ)^M,
    ((B 0+(R:ℤ):ℤ):ℚ)/(s:ℚ)^M⟩

theorem centeredRawShiftBoxFromCoeffs_contains {M i j : ℕ} (hi : i ≤ M)
    (A : ℕ → ℤ) (hA : ∀ a, A a = scaledShiftCoeffInt SmallShiftInterval.scale M i j a)
    {D : Box} {d : ℝ} (hd : Contains D d) :
    Contains (centeredRawShiftBoxFromCoeffs M A D)
      (bilinearCoeff M (1-d) d d (-(1+d)) i j) := by
  let s := SmallShiftInterval.scale
  let P := scaledShiftCoeffPolynomial s M i j
  let c := boxIntMidpoint D
  let B := centeredIntegerCoeff A M c
  let R := centeredIntegerRemainder B M (boxIntRadius D)
  let v := bilinearCoeff M (1-d) d d (-(1+d)) i j
  have hdeg := natDegree_scaledShiftCoeffPolynomial (S:=s) (j:=j) hi
  have hB : B = (P.taylor c).coeff := by
    funext a
    have hAP : A = P.coeff :=
      funext fun q => (hA q).trans (scaledShiftCoeffInt_eq_coeff s M i j q)
    change centeredIntegerCoeff A M c a = (P.taylor c).coeff a
    rw [hAP]
    exact centeredIntegerCoeff_eq_taylor hdeg c a
  have H := eval₂_sub_eval_center_le_integerRemainder hdeg (abs_deviation_le_boxIntRadius hd)
  change |P.eval₂ (Int.castRingHom ℝ) ((s:ℝ)*d)-((P.eval c:ℤ):ℝ)| ≤ _ at H
  rw [← hB] at H
  have HE : P.eval₂ (Int.castRingHom ℝ) ((s:ℝ)*d) = (s:ℝ)^M*v :=
    eval_scaledShiftCoeffPolynomial s M i j d
  have H0 : (P.eval c:ℤ) = B 0 := by rw [hB,Polynomial.taylor_coeff_zero]
  rw [HE,H0] at H
  change |(s:ℝ)^M*v-(B 0:ℝ)| ≤ (R:ℝ) at H
  obtain ⟨hl,hu⟩ := abs_le.mp H
  have hs : 0 < (s:ℝ) := by norm_num [s,SmallShiftInterval.scale]
  apply SmallShiftInterval.round_contains
  unfold QInterval.ContainsReal
  push_cast
  change ((B 0:ℝ)-(R:ℝ))/(s:ℝ)^M ≤ v ∧ v ≤ ((B 0:ℝ)+(R:ℝ))/(s:ℝ)^M
  exact ⟨(div_le_iff₀ (pow_pos hs _)).2 (by linarith only [hl]),
    (le_div_iff₀ (pow_pos hs _)).2 (by linarith only [hu])⟩

/-- Compile the powers and binomial weights of the translation once
per cell, then reuse the same integer factors for all matrix entries. -/
structure CenteredBoxTranslation (M : ℕ) (D : Box) where
  translate : (ℕ → ℤ) → ℕ → ℤ
  translate_eq : ∀ A p, translate A p = centeredIntegerCoeff A M (boxIntMidpoint D) p

def cachedCenteredBoxTranslation (M : ℕ) (D : Box) : CenteredBoxTranslation M D :=
  let c := boxIntMidpoint D
  let C : Array ℤ := Array.ofFn fun q : Fin (M+1) => c^q.val
  let F : Array (Array ℤ) :=
    Array.ofFn fun p : Fin (M+1) => Array.ofFn fun q : Fin (M-p.val+1) =>
      (Nat.choose (q.val+p.val) p.val:ℤ)*(C[q.val]?.getD 0)
  { translate := fun A p =>
      if p ≤ M then
        ∑ q ∈ Finset.range (M-p+1), ((F[p]?.getD #[])[q]?.getD 0)*A (q+p)
      else centeredIntegerCoeff A M c p
    translate_eq := by
      intro A p
      split
      · rename_i hp
        unfold centeredIntegerCoeff
        apply Finset.sum_congr rfl
        intro q hq
        have hq' := Finset.mem_range.mp hq
        have hm : q < M+1 := by omega
        have hp' : p < M+1 := by omega
        simp only [F,C,Array.getElem?_ofFn,dite_eq_left hp',dite_eq_left hq',
          dite_eq_left hm,Option.getD_some]
        ring
      · rfl }

def centeredRawShiftBoxWithTranslation (M : ℕ) (D : Box)
    (T : CenteredBoxTranslation M D) (A : ℕ → ℤ) : Box :=
  let s := SmallShiftInterval.scale
  let B := T.translate A
  let R := centeredIntegerRemainder B M (boxIntRadius D)
  SmallShiftInterval.round ⟨((B 0-(R:ℤ):ℤ):ℚ)/(s:ℚ)^M,
    ((B 0+(R:ℤ):ℤ):ℚ)/(s:ℚ)^M⟩

theorem centeredRawShiftBoxWithTranslation_eq (M : ℕ) (D : Box)
    (T : CenteredBoxTranslation M D) (A : ℕ → ℤ) :
    centeredRawShiftBoxWithTranslation M D T A = centeredRawShiftBoxFromCoeffs M A D := by
  have H : T.translate A = centeredIntegerCoeff A M (boxIntMidpoint D) :=
    funext (T.translate_eq A)
  simp only [centeredRawShiftBoxWithTranslation,centeredRawShiftBoxFromCoeffs,H]

/-- A raw coefficient array may be cached across all cells and theta terms. -/
def scaledShiftCoeffArray (M i j : ℕ) : Array ℤ :=
  Array.ofFn fun a : Fin (M+1) => scaledShiftCoeffInt SmallShiftInterval.scale M i j a.val

theorem scaledShiftCoeffArray_getD_eq {M i j : ℕ} (hi : i ≤ M) (a : ℕ) :
    ((scaledShiftCoeffArray M i j)[a]?).getD 0 =
      scaledShiftCoeffInt SmallShiftInterval.scale M i j a := by
  by_cases ha : a < M+1
  · simp [scaledShiftCoeffArray,ha]
  · have H := natDegree_scaledShiftCoeffPolynomial
      (S:=SmallShiftInterval.scale) (j:=j) hi
    have H' : (scaledShiftCoeffPolynomial SmallShiftInterval.scale M i j).natDegree < a := by omega
    rw [scaledShiftCoeffInt_eq_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt H']
    simp [scaledShiftCoeffArray,ha]

def centeredRawShiftBox (M i j : ℕ) (D : Box) : Box :=
  let store := scaledShiftCoeffArray M i j
  centeredRawShiftBoxFromCoeffs M (fun a => store[a]?.getD 0) D

theorem centeredRawShiftBox_contains {M i j : ℕ} (hi : i ≤ M)
    {D : Box} {d : ℝ} (hd : Contains D d) :
    Contains (centeredRawShiftBox M i j D)
      (bilinearCoeff M (1-d) d d (-(1+d)) i j) :=
  centeredRawShiftBoxFromCoeffs_contains hi _ (scaledShiftCoeffArray_getD_eq hi) hd

/-- Wide reciprocal-square-root interval, kept at 96 bits until
multiplication; only the normalized result is rounded to a Box. -/
def multiplyByWideReciprocalSqrt (A : Box) (n : ℕ) : Box :=
  let D : ℕ := 2^96
  let t := wideReciprocalSqrtFloor D n
  SmallShiftInterval.round ((A.asQInterval SmallShiftInterval.scale).mul
    ⟨(t:ℚ)/D,((t+1:ℕ):ℚ)/D⟩)

theorem multiplyByWideReciprocalSqrt_contains {A : Box} {n : ℕ} {a : ℝ}
    (ha : Contains A a) (hn : 0 < n) :
    Contains (multiplyByWideReciprocalSqrt A n) (a*(1/Real.sqrt (n:ℝ))) := by
  apply SmallShiftInterval.round_contains
  apply QInterval.mul_containsReal ha
  simpa only [QInterval.ContainsReal,Rat.cast_div,Rat.cast_natCast] using
    (wideReciprocalSqrtFloor_sound (D:=2^96) (by decide) hn)

#print axioms centeredRawShiftBox_contains
#print axioms multiplyByWideReciprocalSqrt_contains

end Nuttall
