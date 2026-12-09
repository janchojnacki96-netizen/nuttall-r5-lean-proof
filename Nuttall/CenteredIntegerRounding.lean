import Nuttall.SmallShiftInterval

namespace Nuttall

open SmallShiftInterval (Box)

/-- Outward round integers divided by a power of the checker scale,
without constructing or reducing the large rational quotients. -/
def roundCenteredPower (M : ℕ) (lo hi : ℤ) : Box :=
  match M with
  | 0 => ⟨lo*(SmallShiftInterval.scale:ℤ),hi*(SmallShiftInterval.scale:ℤ)⟩
  | M+1 =>
      let d := SmallShiftInterval.scale^M
      ⟨lo/(d:ℤ), -((-hi)/(d:ℤ))⟩

theorem roundCenteredPower_eq (M : ℕ) (lo hi : ℤ) :
    roundCenteredPower M lo hi =
      SmallShiftInterval.round
        ⟨(lo:ℚ)/(SmallShiftInterval.scale:ℚ)^M,
          (hi:ℚ)/(SmallShiftInterval.scale:ℚ)^M⟩ := by
  cases M with
  | zero =>
    have h (z : ℤ) : (z:ℚ)*(SmallShiftInterval.scale:ℚ) =
        ((z*(SmallShiftInterval.scale:ℤ):ℤ):ℚ) := by push_cast <;> rfl
    simp only [roundCenteredPower,SmallShiftInterval.round,pow_zero,div_one,h,
      Int.floor_intCast,Int.ceil_intCast]
  | succ M =>
    have hs : (SmallShiftInterval.scale:ℚ) ≠ 0 := by
      norm_num [SmallShiftInterval.scale]
    have h (z : ℤ) :
        (z:ℚ)/(SmallShiftInterval.scale:ℚ)^(M+1)*(SmallShiftInterval.scale:ℚ) =
          (z:ℚ)/((SmallShiftInterval.scale^M:ℕ):ℚ) := by
      rw [Nat.cast_pow,pow_succ,← div_div,div_mul_cancel₀ _ hs]
    simp only [roundCenteredPower,SmallShiftInterval.round,h,
      Rat.floor_intCast_div_natCast,Rat.ceil_intCast_div_natCast]

#print axioms roundCenteredPower_eq

end Nuttall
