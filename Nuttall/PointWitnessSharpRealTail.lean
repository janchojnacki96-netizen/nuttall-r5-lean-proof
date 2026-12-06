import Nuttall.PointWitnessRealTail

namespace Nuttall

/-- The factor x^3 exp(-x) decreases beyond 3. This elementary
exponential argument avoids importing a separate derivative result. -/
private theorem cubic_exp_neg_antimono {x y : ℝ} (hy : 3≤y) (hyx : y≤x) :
    x^3*Real.exp (-x) ≤ y^3*Real.exp (-y) := by
  let h := x-y
  have hh : 0≤h := sub_nonneg.mpr hyx
  have hy₀ : 0≤y := by linarith only [hy]
  have hx₀ : 0≤x := hy₀.trans hyx
  have H := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (h/3)) hy₀
  have H' := mul_le_mul_of_nonneg_right hy (div_nonneg hh (by norm_num : (0:ℝ)≤3))
  have hx : x≤y*Real.exp (h/3) := by
    dsimp [h] at H H'
    nlinarith only [H,H']
  have hp := pow_le_pow_left₀ hx₀ hx 3
  rw [mul_pow,← Real.exp_nat_mul,show (3:ℕ)*(h/3)=h by push_cast; ring] at hp
  refine (mul_le_mul_of_nonneg_right hp (Real.exp_nonneg _)).trans_eq ?_
  rw [mul_assoc,← Real.exp_add,show h+(-x) = -y by dsimp [h]; ring]

private theorem bareSummand_factored (n : ℕ) (u : ℝ) :
    let x := (n:ℝ)^2*Real.pi*Real.exp (4*u)
    witnessBareSummand n u = Real.exp u*(2*x^2-3*x)*Real.exp (-x) := by
  have h₉ : Real.exp (9*u) = Real.exp u*(Real.exp (4*u))^2 := by
    rw [← Real.exp_nat_mul,← Real.exp_add]
    congr 1
    norm_num
    ring
  have h₅ : Real.exp (5*u) = Real.exp u*Real.exp (4*u) := by
    rw [← Real.exp_add]
    congr 1
    ring
  dsimp only
  unfold witnessBareSummand
  rw [h₉,h₅,show -(n:ℝ)^2 * Real.pi * Real.exp (4*u) =
    -((n:ℝ)^2*Real.pi*Real.exp (4*u)) by ring]
  ring

/-- A sharp real-axis envelope for large theta coordinates. Unlike a
half-exponent envelope, this retains exp(-L) and only pays a cubic
prefactor, so it can certify the zero suffix near the actual cutoff. -/
theorem witness_phi_le_cubic_exp_of_coordinate_ge {u L : ℝ} (hu : 0≤u) (hL : 7≤L)
    (hX : L≤Real.pi*Real.exp (4*u)) :
    W5.Phi u ≤ 4*L^3*Real.exp (-L) := by
  let X := Real.pi*Real.exp (4*u)
  let K := 2*L^3*Real.exp (-L)
  let q := Real.exp (-1)
  have hL₀ : 0≤L := by linarith only [hL]
  have hX₀ : 0≤X := hL₀.trans hX
  have hq₀ : 0≤q := Real.exp_nonneg _
  have hq : q≤1/2 := by
    dsimp [q]
    rw [Real.exp_neg,one_div]
    exact inv_anti₀ (by norm_num) (by linarith only [Real.add_one_le_exp (1:ℝ)])
  have hq₁ : q<1 := hq.trans_lt (by norm_num)
  have hs : Summable (fun n : ℕ => witnessBareSummand n u) := W5.phiSummand_summable u
  have hs' := (summable_nat_add_iff 1).2 hs
  have hg := (summable_geometric_of_lt_one hq₀ hq₁).mul_left K
  have hf (n : ℕ) : witnessBareSummand (n+1) u ≤ K*q^n := by
    let w : ℝ := (n:ℝ)+1
    let x := w^2*X
    let y := w^2*L
    have hw : 1≤w := by dsimp [w]; linarith only [Nat.cast_nonneg (α:=ℝ) n]
    have hw₀ : 0≤w := zero_le_one.trans hw
    have hwSq : 1≤w^2 := one_le_pow₀ hw
    have hy : 3≤y := by
      have hh := mul_le_mul_of_nonneg_right hwSq hL₀
      dsimp [y]
      linarith only [hh,hL]
    have hyx : y≤x := mul_le_mul_of_nonneg_left hX (sq_nonneg _)
    have hx₀ : 0≤x := (by norm_num : (0:ℝ)≤3).trans (hy.trans hyx)
    have he : Real.exp u≤x := by
      have h₁ : Real.exp u≤Real.exp (4*u) := Real.exp_le_exp.mpr (by linarith only [hu])
      have h₂ : Real.exp (4*u)≤X := by
        dsimp [X]
        have H := mul_le_mul_of_nonneg_right
          (by linarith only [Real.pi_gt_three] : (1:ℝ)≤Real.pi) (Real.exp_nonneg (4*u))
        simpa only [one_mul] using H
      exact (h₁.trans h₂).trans
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hwSq hX₀)
    have hPoly : 2*x^2-3*x≤2*x^2 := by linarith only [hx₀]
    have hPow₆ : w^6≤Real.exp (6*(w-1)) := by
      have H : w≤Real.exp (w-1) := by linarith only [Real.add_one_le_exp (w-1)]
      have J := pow_le_pow_left₀ hw₀ H 6
      rw [← Real.exp_nat_mul] at J
      exact J
    have hGap : L+7*(w-1)≤y := by
      have h1 := mul_le_mul_of_nonneg_right hL (sub_nonneg.mpr hw)
      have hh : w≤w^2 := by simpa only [pow_two,one_mul] using mul_le_mul_of_nonneg_right hw hw₀
      have h2 := mul_le_mul_of_nonneg_left hh hL₀
      dsimp [y]
      nlinarith only [h1,h2]
    have hwN : w-1=(n:ℝ) := by dsimp [w]; ring
    calc
      _ = Real.exp u*(2*x^2-3*x)*Real.exp (-x) := by
        simpa only [Nat.cast_add,Nat.cast_one,w,x,X,mul_assoc] using bareSummand_factored (n+1) u
      _ ≤ Real.exp u*(2*x^2)*Real.exp (-x) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hPoly (Real.exp_nonneg _)) (Real.exp_nonneg _)
      _ ≤ 2*(x^3*Real.exp (-x)) := by
        have E := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he
          (show 0≤2*x^2 by positivity)) (Real.exp_nonneg (-x))
        convert E using 1 <;> ring
      _ ≤ 2*(y^3*Real.exp (-y)) :=
        mul_le_mul_of_nonneg_left (cubic_exp_neg_antimono hy hyx) (by norm_num)
      _ = (2*L^3)*w^6*Real.exp (-y) := by dsimp [y]; ring
      _ ≤ (2*L^3)*Real.exp (6*(w-1))*Real.exp (-y) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPow₆ (by positivity)) (Real.exp_nonneg _)
      _ = (2*L^3)*Real.exp (6*(w-1)-y) := by
        rw [mul_assoc,← Real.exp_add]
        congr 2
      _ ≤ (2*L^3)*Real.exp (-L-(n:ℝ)) :=
        mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by rw [← hwN]; linarith only [hGap])) (by positivity)
      _ = K*q^n := by
        dsimp [K,q]
        rw [← Real.exp_nat_mul,show -L-(n:ℝ) = -L+(n:ℝ)*(-1) by ring,Real.exp_add]
        ring
  rw [W5.Phi_eq_tsum_phiSummand]
  change (∑' n, witnessBareSummand n u) ≤ _
  rw [← hs.sum_add_tsum_nat_add 1]
  simp only [Finset.sum_range_one]
  rw [show witnessBareSummand 0 u=0 by simp [witnessBareSummand],zero_add]
  calc
    _ ≤ ∑' n : ℕ, K*q^n := hs'.tsum_le_tsum hf hg
    _ = K*(1-q)⁻¹ := by rw [tsum_mul_left,tsum_geometric_of_lt_one hq₀ hq₁]
    _ ≤ K*2 := by
      have H := inv_anti₀ (by norm_num : (0:ℝ)<1/2)
        (show (1/2:ℝ)≤1-q by linarith only [hq])
      exact mul_le_mul_of_nonneg_left (by simpa using H) (by dsimp [K]; positivity)
    _ = _ := by dsimp [K]; ring

#print axioms witness_phi_le_cubic_exp_of_coordinate_ge

end Nuttall
