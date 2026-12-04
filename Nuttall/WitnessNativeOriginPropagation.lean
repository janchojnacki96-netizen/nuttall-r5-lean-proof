import Nuttall.WitnessNativeOriginSeedError
import Nuttall.WitnessNativeNodePropagationError
import Nuttall.FourierFactorialPropagation
import Lean.Elab.Tactic.Omega

namespace Nuttall

theorem witnessNativeNodeFromSeeds_step_error {D num den e o : ℤ} {j : ℕ}
    (hD : 0 < D) (hden : 0 < den) (hj : j ≠ 0) (s : ℕ) :
    |(witnessNativeNodeFromSeeds j num den e o (s+2):ℝ)/(D:ℝ) -
      ((num:ℝ)/(den:ℝ))^2 / (((s:ℝ)+1)*((s:ℝ)+2)) *
        ((witnessNativeNodeFromSeeds j num den e o s:ℝ)/(D:ℝ))| ≤ 1/(D:ℝ) := by
  have hk : (s+2)/2 = s/2+1 := by omega
  have hp : (s+2)%2 = s%2 := by omega
  simp only [witnessNativeNodeFromSeeds, if_neg hj, hk, hp]
  by_cases hs : s%2=0
  · have hn : 2*(s/2)+0 = s := by omega
    have hR : 2*((s/2:ℕ):ℝ)+((0:ℕ):ℝ) = (s:ℝ) := by exact_mod_cast hn
    simp only [if_pos hs]
    simpa only [hR] using witnessNativePropagate_step_error (seed:=e) hD hden 0 (s/2)
  · have hn : 2*(s/2)+1 = s := by omega
    have hR : 2*((s/2:ℕ):ℝ)+((1:ℕ):ℝ) = (s:ℝ) := by exact_mod_cast hn
    simp only [if_neg hs]
    simpa only [hR] using witnessNativePropagate_step_error (seed:=o) hD hden 1 (s/2)

private noncomputable def idealOriginCoefficient (M W x : ℝ) (s : ℕ) : ℝ :=
  (if s%2=0 then M else M*W) * (x^s/(s.factorial:ℝ))

private theorem idealOriginCoefficient_step (M W x : ℝ) (s : ℕ) :
    idealOriginCoefficient M W x (s+2) =
      x^2 / (((s:ℝ)+1)*((s:ℝ)+2)) * idealOriginCoefficient M W x s := by
  have hp : (s+2)%2 = s%2 := by omega
  unfold idealOriginCoefficient
  rw [hp, pow_add]
  simp only [show s+2 = Nat.succ (Nat.succ s) by rfl, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_succ]
  have h₁ : (s:ℝ)+1 ≠ 0 := by positivity
  have h₂ : (s:ℝ)+1+1 ≠ 0 := by positivity
  have hf : (s.factorial:ℝ) ≠ 0 := by positivity
  field_simp [h₁,h₂,hf]
  <;> ring

/-- At every positive mesh node, the power propagation and both seed
roundings have a uniform fixed-point error after factorial scaling. -/
theorem witnessNativeOriginNode_error {D den mass weight : ℤ} {j : ℕ}
    (hD : 0 < D) (hden : 0 < den) (hj : j ≠ 0)
    {M W eM eW : ℝ} (hm : |(mass:ℝ)/(D:ℝ)-M| ≤ eM)
    (hw : |(weight:ℝ)/(D:ℝ)-W| ≤ eW) (s : ℕ) :
    let x := (3*(j:ℝ))/(den:ℝ)
    let P := |W| * eM + |(mass:ℝ)/(D:ℝ)| * eW
    |(witnessNativeOriginNode D den mass weight j s:ℝ)/(D:ℝ) -
      (if s%2=0 then M else M*W) * (x^s/(s.factorial:ℝ))| ≤
      max eM (1/(D:ℝ)+P) * Real.exp x := by
  let num : ℤ := 3*(j:ℤ)
  let x : ℝ := (num:ℝ)/(den:ℝ)
  let P : ℝ := |W| * eM + |(mass:ℝ)/(D:ℝ)| * eW
  let δ : ℝ := max eM (1/(D:ℝ)+P)
  let o : ℤ := (((mass*weight)/D)*num).tdiv den
  let y (k : ℕ) : ℝ := (witnessNativeNodeFromSeeds j num den mass o k:ℝ)/(D:ℝ)
  have hn : 0 ≤ num := by dsimp [num]; positivity
  have hDr : 0 < (D:ℝ) := by exact_mod_cast hD
  have hx : 0 ≤ x := div_nonneg (by exact_mod_cast hn) (by exact_mod_cast hden.le)
  have hm0 := (abs_nonneg _).trans hm
  have hw0 := (abs_nonneg _).trans hw
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hδ : 0 ≤ δ := hm0.trans (le_max_left ..)
  have hgrid : 1/(D:ℝ) ≤ δ := (le_add_of_nonneg_right hP).trans (le_max_right ..)
  let E (k : ℕ) : ℝ := |y k-idealOriginCoefficient M W x k|
  have h₀ : E 0 ≤ δ := by
    have H : E 0 ≤ eM := by
      simpa [E,y,idealOriginCoefficient,witnessNativeNodeFromSeeds,hj,witnessNativePropagate] using hm
    exact H.trans (le_max_left ..)
  have h₁ : E 1 ≤ δ*(1+x) := by
    have H : E 1 ≤ (1+x)/(D:ℝ)+x*P := by
      simpa [E,y,idealOriginCoefficient,witnessNativeNodeFromSeeds,hj,witnessNativePropagate,x,o,P]
        using witnessNativeOriginSeed_error hD hden hn hm hw
    calc
      _ ≤ (1+x)/(D:ℝ)+x*P := H
      _ ≤ (1/(D:ℝ)+P)*(1+x) := by
        rw [show (1/(D:ℝ)+P)*(1+x) = (1+x)/(D:ℝ)+x*P+P by ring]
        exact le_add_of_nonneg_right hP
      _ ≤ δ*(1+x) := mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)
  have hstep (k : ℕ) : E (k+2) ≤ x^2/(((k:ℝ)+1)*((k:ℝ)+2))*E k+δ := by
    let a : ℝ := x^2/(((k:ℝ)+1)*((k:ℝ)+2))
    have ha : 0 ≤ a := by dsimp [a]; positivity
    have H : |y (k+2)-a*y k| ≤ 1/(D:ℝ) :=
      witnessNativeNodeFromSeeds_step_error hD hden hj k
    change |y (k+2)-idealOriginCoefficient M W x (k+2)| ≤ a*E k+δ
    rw [idealOriginCoefficient_step]
    change |y (k+2)-a*idealOriginCoefficient M W x k| ≤ a*E k+δ
    refine (abs_sub_le (y (k+2)) (a*y k) _).trans ?_
    rw [← mul_sub, abs_mul, abs_of_nonneg ha]
    calc
      _ ≤ 1/(D:ℝ) + a*E k := add_le_add H (le_refl _)
      _ ≤ δ + a*E k := add_le_add_left hgrid _
      _ = a*E k + δ := add_comm _ _
  have H := fourier_factorial_rounding_error_le hx hδ E h₀ h₁ hstep s
  simpa [E,y,o,x,num,P,δ,idealOriginCoefficient,witnessNativeOriginNode] using H

#print axioms witnessNativeOriginNode_error

end Nuttall
