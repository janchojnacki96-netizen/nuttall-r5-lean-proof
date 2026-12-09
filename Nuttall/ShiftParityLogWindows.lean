import Nuttall.FiniteScalarGeometry
import Nuttall.FiniteScalarScore

namespace Nuttall

/-- All four logarithmic subwindows are rounded outwards in units of 1/J.
The leading natural divisions reproduce the archived integer checker. -/
def parityWindowLo (a b part : ℕ) : ℕ := ((4-part)*a+part*b)/4

def parityWindowHi (a b part : ℕ) : ℕ := ((3-part)*(a+1)+(part+1)*(b+1)+3)/4

theorem exists_parityWindow_real {a b : ℕ} {x y z : ℝ} (ha : (a:ℝ) ≤ x)
    (hax : x ≤ (a:ℝ)+1) (hb : (b:ℝ) ≤ y) (hby : y ≤ (b:ℝ)+1)
    (hx : x ≤ z) (hy : z ≤ y) :
    ∃ part < 4, (parityWindowLo a b part:ℝ) ≤ z ∧ z ≤ parityWindowHi a b part := by
  have one (p : ℕ) (hp : p < 4)
      (hl : (4-(p:ℝ))*x+(p:ℝ)*y ≤ 4*z)
      (hr : 4*z ≤ (3-(p:ℝ))*x+((p:ℝ)+1)*y) :
      ∃ part < 4, (parityWindowLo a b part:ℝ) ≤ z ∧ z ≤ parityWindowHi a b part := by
    refine ⟨p,hp,?_,?_⟩
    · have hq : (parityWindowLo a b p:ℝ)*4 ≤ ((4-p)*a+p*b:ℕ) := by
        exact_mod_cast (Nat.div_mul_le_self ((4-p)*a+p*b) 4)
      push_cast [Nat.cast_sub (show p ≤ 4 by omega)] at hq
      have hp₄ : (p:ℝ) ≤ 4 := by exact_mod_cast (show p ≤ 4 by omega)
      have hA := mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hp₄)
      have hB := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg p : (0:ℝ) ≤ p)
      linarith only [hq,hA,hB,hl]
    · let n := (3-p)*(a+1)+(p+1)*(b+1)
      have hd : n ≤ ((n+3)/4)*4 := by omega
      have hd' : (n:ℝ) ≤ (parityWindowHi a b p:ℝ)*4 := by
        exact_mod_cast hd
      dsimp only [n] at hd'
      push_cast [Nat.cast_sub (show p ≤ 3 by omega)] at hd'
      have hp₃ : (p:ℝ) ≤ 3 := by exact_mod_cast (show p ≤ 3 by omega)
      have hA := mul_le_mul_of_nonneg_left hax (sub_nonneg.mpr hp₃)
      have hB := mul_le_mul_of_nonneg_left hby (show 0 ≤ (p:ℝ)+1 by positivity)
      linarith only [hd',hA,hB,hr]
  by_cases h₁ : 4*z ≤ 3*x+y
  · exact one 0 (by decide) (by norm_num; linarith only [hx]) (by simpa using h₁)
  by_cases h₂ : 4*z ≤ 2*x+2*y
  · exact one 1 (by decide) (by norm_num; linarith only [h₁]) (by norm_num; linarith only [h₂])
  by_cases h₃ : 4*z ≤ x+3*y
  · exact one 2 (by decide) (by norm_num; linarith only [h₂]) (by norm_num; linarith only [h₃])
  · exact one 3 (by decide) (by norm_num; linarith only [h₃]) (by norm_num; linarith only [hy])

/-- Bound the shift bin using any certified logarithmic subwindow, without
recomputing or rechecking the enclosing logarithms. -/
theorem parityWindow_lookup_bounds {J H n an v₀ v₁ : ℕ} {u : ℝ}
    (hJ : 0 < J) (hH : 0 < H) (hv₀ : 0 < v₀) (hu : 0 < u)
    (hn : 0 < n) (hnK : n ≤ lastActiveTheta u)
    (hln : (an:ℝ) ≤ (J:ℝ)*Real.log n) (hun : (J:ℝ)*Real.log n ≤ (an:ℝ)+1)
    (hvL : (v₀:ℝ) ≤ (J:ℝ)*(2*u)) (hvU : (J:ℝ)*(2*u) ≤ (v₁:ℝ)) :
    let j := ⌊(H:ℝ)*(thetaKnot n/u)⌋₊
    H*an/v₁ ≤ j ∧ j ≤ min (H-1) (H*(an+1)/v₀) := by
  let d := thetaKnot n/u
  have hD : 0 < (J:ℝ)*(2*u) := by positivity
  have hv : 0 < (v₀:ℝ) := by exact_mod_cast hv₀
  have hHr : 0 < (H:ℝ) := by exact_mod_cast hH
  have hEq : d = ((J:ℝ)*Real.log n)/((J:ℝ)*(2*u)) := by
    unfold d thetaKnot
    field_simp
  have hLo : ((H*an:ℕ):ℝ)/(v₁:ℝ) ≤ (H:ℝ)*d := by
    rw [hEq, Nat.cast_mul, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left
      ((div_le_div_of_nonneg_left (Nat.cast_nonneg an) hD hvU).trans
        (div_le_div_of_nonneg_right hln hD.le)) hHr.le
  have hHi : (H:ℝ)*d ≤ ((H*(an+1):ℕ):ℝ)/(v₀:ℝ) := by
    rw [hEq, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    calc
      _ ≤ (H:ℝ)*(((an:ℝ)+1)/(v₀:ℝ)) := mul_le_mul_of_nonneg_left
        ((div_le_div_of_nonneg_right hun hD.le).trans
          (div_le_div_of_nonneg_left (by positivity) hv hvL)) hHr.le
      _ = _ := (mul_div_assoc _ _ _).symm
  have hdf : 0 ≤ d := by
    unfold d thetaKnot
    exact div_nonneg (div_nonneg (Real.log_nonneg (by exact_mod_cast hn)) (by norm_num)) hu.le
  have hd1 : d < 1 := (div_lt_one hu).mpr
    ((thetaKnot_lt_iff n hn u).mpr ((le_lastActiveTheta_iff hn u).mp hnK))
  have hj : ⌊(H:ℝ)*d⌋₊ < H := (Nat.floor_lt (mul_nonneg hHr.le hdf)).2
    (by simpa only [mul_one] using mul_lt_mul_of_pos_left hd1 hHr)
  have hlo := Nat.floor_le_floor hLo
  have hhi := Nat.floor_le_floor hHi
  rw [Nat.floor_div_natCast, Nat.floor_natCast] at hlo hhi
  change H*an/v₁ ≤ ⌊(H:ℝ)*d⌋₊ ∧ ⌊(H:ℝ)*d⌋₊ ≤ _
  exact ⟨hlo, le_min (by omega) hhi⟩

/-- A real point with the strict active-index convention always belongs
to one of the checked quarters, including at the right knot. -/
theorem exists_parityWindow_of_active_index {J a b K : ℕ} {u : ℝ}
    (hK : 0 < K) (hactive : K = lastActiveTheta u)
    (hLo : (a:ℝ) ≤ (J:ℝ)*Real.log K)
    (hHi : (J:ℝ)*Real.log K ≤ (a:ℝ)+1)
    (hLnext : (b:ℝ) ≤ (J:ℝ)*Real.log ((K:ℝ)+1))
    (hHnext : (J:ℝ)*Real.log ((K:ℝ)+1) ≤ (b:ℝ)+1) :
    ∃ part < 4, (parityWindowLo a b part:ℝ) ≤ (J:ℝ)*(2*u) ∧
      (J:ℝ)*(2*u) ≤ parityWindowHi a b part := by
  obtain ⟨hl,hh⟩ := scalarIndexWindow hK hactive.le hactive.ge
  have H := Nat.cast_nonneg (α:=ℝ) J
  exact exists_parityWindow_real hLo hHi hLnext hHnext
    (mul_le_mul_of_nonneg_left hl.le H) (mul_le_mul_of_nonneg_left hh H)

#print axioms exists_parityWindow_real
#print axioms parityWindow_lookup_bounds

end Nuttall
