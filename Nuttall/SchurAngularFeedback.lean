import Nuttall.SchurAngularLattice
import Mathlib.Topology.Order.Compact

namespace Nuttall

open Set

/-- Twice as many angular subintervals recover the original Schur
feedback allowance when using the factor-four Cauchy bound. -/
theorem schurAngular_lower_of_double_lattice {f f' f'' : ℝ → ℝ} {a b : ℝ}
    {n q N : ℕ} (hq : 2 ≤ q) (hN : 0 < N) (hNn : 2*q*n ≤ N)
    (hCont : Continuous f) (hf : ∀ t, HasDerivAt f (f' t) t)
    (hff : ∀ t, HasDerivAt f' (f'' t) t)
    (hD : ∀ x y, IsMinOn f (Icc 0 Real.pi) x → IsMaxOn f (Icc 0 Real.pi) y →
      ∀ t, |f'' t| ≤ 2*(n:ℝ)^2*(f y-f x))
    (hNodes : ∀ j ≤ N, a ≤ f (schurAngle N j) ∧ f (schurAngle N j) ≤ b)
    {θ : ℝ} (hθ : θ ∈ Icc 0 Real.pi) :
    a-5*(b-a)/(8*(q:ℝ)^2-10) ≤ f θ := by
  have Hset : (Icc (0:ℝ) Real.pi).Nonempty :=
    ⟨0,le_rfl,Real.pi_pos.le⟩
  obtain ⟨x,hx,hmin⟩ := isCompact_Icc.exists_isMinOn Hset hCont.continuousOn
  obtain ⟨y,hy,hmax⟩ := isCompact_Icc.exists_isMaxOn Hset hCont.continuousOn
  let W := f y-f x
  let ε : ℝ := 5/(8*(q:ℝ)^2)
  have hW : 0 ≤ W := sub_nonneg.mpr (hmin hy)
  have hq' : (2:ℝ) ≤ q := by exact_mod_cast hq
  have hq₀ : (0:ℝ) < q := by linarith only [hq']
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hN
  have hNN : (2:ℝ)*(q:ℝ)*(n:ℝ) ≤ N := by exact_mod_cast hNn
  have hratio : (n:ℝ)/N ≤ 1/(2*(q:ℝ)) := by
    exact (div_le_div_iff₀ hN' (by positivity)).2 (by linarith only [hNN])
  have hs : ((n:ℝ)/N)^2 ≤ (1/(2*(q:ℝ)))^2 :=
    pow_le_pow_left₀ (by positivity) hratio 2
  have hπ : Real.pi^2 ≤ 10 :=
    (pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d2.le 2).trans (by norm_num)
  have hc : Real.pi^2*((n:ℝ)/N)^2/4 ≤ ε := by
    calc
      _ ≤ 10*(1/(2*(q:ℝ)))^2/4 :=
        div_le_div_of_nonneg_right (mul_le_mul hπ hs (sq_nonneg _) (by norm_num)) (by norm_num)
      _ = _ := by dsimp [ε]; field_simp [hq₀.ne']; ring
  have hε₀ : 0 ≤ ε := by dsimp [ε]; positivity
  have hq₂ : (4:ℝ) ≤ (q:ℝ)^2 := by
    calc
      (4:ℝ) = 2^2 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) hq' 2
  have hε : 2*ε < 1 := by
    dsimp [ε]
    rw [← mul_div_assoc]
    exact (div_lt_one (by positivity)).2 (by linarith only [hq₂])
  have hE : (2*(n:ℝ)^2*W)*(Real.pi/(N:ℝ))^2/8 ≤ ε*W := by
    calc
      _ = (Real.pi^2*((n:ℝ)/N)^2/4)*W := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hc hW
  have hEn (t : ℝ) (ht : t ∈ Icc 0 Real.pi) := schurAngular_samples_enclose hN
    (C:=2*(n:ℝ)^2*W) (by positivity) hCont hf hff (hD x y hmin hmax) hNodes ht
  have hm : a-ε*W ≤ f x := (sub_le_sub_left hE _).trans (hEn x hx).1
  have hM : f y ≤ b+ε*W := (hEn y hy).2.trans (add_le_add le_rfl hE)
  have hmin' := sample_min_of_range_feedback hε hε₀ hm hM
  have heq : ε*(b-a)/(1-2*ε) = 5*(b-a)/(8*(q:ℝ)^2-10) := by
    have hg : 8*(q:ℝ)^2-10 ≠ 0 := ne_of_gt (by linarith only [hq₂])
    have hqden : (8:ℝ)*(q:ℝ)^2 ≠ 0 := ne_of_gt (by positivity)
    have hd : 1-2*ε = (8*(q:ℝ)^2-10)/(8*(q:ℝ)^2) := by
      dsimp only [ε]
      field_simp [hqden]
      ring
    rw [hd]
    apply (div_eq_div_iff (div_ne_zero hg hqden) hg).2
    dsimp only [ε]
    ring
  rw [← heq]
  exact hmin'.trans (hmin hθ)

#print axioms schurAngular_lower_of_double_lattice

end Nuttall
