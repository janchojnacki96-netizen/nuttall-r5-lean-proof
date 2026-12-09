import Nuttall.LimitTwoMellinWholeModeBound

/-! A finite Gaussian-weight sum bound for arbitrary competing mode
indices. The estimate is independent of the number retained. -/
namespace Nuttall.LimitTwo

open Set Filter
open scoped Topology BigOperators

private theorem finite_geometric_shifted_le (E : Finset ℕ) {ρ : ℝ} (hρ₀ : 0≤ρ) (hρ₁ : ρ<1) :
    (∑ j∈E, ρ^(j+1))≤ρ/(1-ρ) := by
  have H := (summable_geometric_of_lt_one hρ₀ hρ₁).sum_le_tsum E (fun j _ => pow_nonneg hρ₀ j)
  simp only [pow_succ,← Finset.sum_mul]
  rw [div_eq_mul_inv,mul_comm ρ,← tsum_geometric_of_lt_one hρ₀ hρ₁]
  exact mul_le_mul_of_nonneg_right H hρ₀

/-- Summation of both sides of the integer Gaussian tail. This loses
only the harmless bound k²≥k for positive integer displacement. -/
theorem mellin_finite_gaussian_neighbors_le (S : Finset ℕ) (n : ℕ) {μ : ℝ} (hμ : 0<μ) :
    (∑ m∈S.erase n, Real.exp (-μ*((m:ℝ)-(n:ℝ))^2)) ≤
      2*Real.exp (-μ)/(1-Real.exp (-μ)) := by
  classical
  let ρ := Real.exp (-μ)
  have hρ₀ : 0<ρ := Real.exp_pos _
  have hρ₁ : ρ<1 := by unfold ρ; simpa using Real.exp_lt_exp.mpr (neg_lt_zero.mpr hμ)
  let E := S.erase n
  let EPos := E.filter (fun m => n<m)
  let ENeg := E.filter (fun m => ¬n<m)
  let p (m : ℕ) := m-n-1
  let v (m : ℕ) := n-m-1
  let G (m : ℕ) := Real.exp (-μ*((m:ℝ)-(n:ℝ))^2)
  have hinjPos : Set.InjOn p EPos := by
    intro m hm k hk H
    have J := (Finset.mem_filter.mp hm).2
    have K := (Finset.mem_filter.mp hk).2
    unfold p at H
    omega
  have hinjNeg : Set.InjOn v ENeg := by
    intro m hm k hk H
    have J := (Finset.mem_filter.mp hm).2
    have K := (Finset.mem_filter.mp hk).2
    have J' : m≠n := (Finset.mem_erase.mp (Finset.mem_filter.mp hm).1).1
    have K' : k≠n := (Finset.mem_erase.mp (Finset.mem_filter.mp hk).1).1
    unfold v at H
    omega
  have Hpiece (m j : ℕ) (h : ((m:ℝ)-(n:ℝ))^2=((j:ℝ)+1)^2) : G m≤ρ^(j+1) := by
    unfold G ρ
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hJ : 0≤(j:ℝ) := by positivity
    have H : (j:ℝ)+1≤((j:ℝ)+1)^2 := by nlinarith only [hJ,sq_nonneg (j:ℝ)]
    rw [h,Nat.cast_add,Nat.cast_one]
    nlinarith only [mul_le_mul_of_nonneg_left H hμ.le]
  have HP (m : ℕ) (hm : m∈EPos) : G m≤ρ^(p m+1) := by
    have J : n<m := (Finset.mem_filter.mp hm).2
    apply Hpiece
    have H : p m+1=m-n := by unfold p; omega
    have Hc : (p m:ℝ)+1=(m:ℝ)-(n:ℝ) := by
      have HH : ((p m+1:ℕ):ℝ)=((m-n:ℕ):ℝ) := by rw [H]
      simpa [Nat.cast_sub J.le] using HH
    rw [Hc]
  have HV (m : ℕ) (hm : m∈ENeg) : G m≤ρ^(v m+1) := by
    have J : ¬n<m := (Finset.mem_filter.mp hm).2
    have J' : m≠n := (Finset.mem_erase.mp (Finset.mem_filter.mp hm).1).1
    have JJ : m<n := by omega
    apply Hpiece
    have H : v m+1=n-m := by unfold v; omega
    have Hc : (v m:ℝ)+1=(n:ℝ)-(m:ℝ) := by
      have HH : ((v m+1:ℕ):ℝ)=((n-m:ℕ):ℝ) := by rw [H]
      simpa [Nat.cast_sub JJ.le] using HH
    rw [Hc]
    ring
  have Hpos : (∑ m∈EPos, G m)≤ρ/(1-ρ) := by
    apply (Finset.sum_le_sum HP).trans
    rw [← Finset.sum_image (f:=fun j : ℕ => ρ^(j+1)) hinjPos]
    exact finite_geometric_shifted_le _ hρ₀.le hρ₁
  have Hneg : (∑ m∈ENeg, G m)≤ρ/(1-ρ) := by
    apply (Finset.sum_le_sum HV).trans
    rw [← Finset.sum_image (f:=fun j : ℕ => ρ^(j+1)) hinjNeg]
    exact finite_geometric_shifted_le _ hρ₀.le hρ₁
  have Hsum : (∑ m∈EPos,G m)+(∑ m∈ENeg,G m)=∑ m∈E,G m :=
    Finset.sum_filter_add_sum_filter_not E (fun m => n<m) G
  change (∑ m∈E, G m)≤2*ρ/(1-ρ)
  rw [← Hsum]
  exact (add_le_add Hpos Hneg).trans_eq (by ring)

/-- For every desired small competing-mode budget, a universal
lower bound on μ suffices, independent of n and the finite near set. -/
theorem exists_mellin_finite_gaussian_neighbors_budget (ε : ℝ) (hε : 0<ε) :
    ∃ μ₀ > (0:ℝ), ∀ μ≥μ₀, ∀ S : Finset ℕ, ∀ n : ℕ,
      (∑ m∈S.erase n, Real.exp (-μ*((m:ℝ)-(n:ℝ))^2))≤ε := by
  let ζ := min (1/2:ℝ) (ε/4)
  have hζ₀ : 0<ζ := lt_min (by norm_num) (by positivity)
  have hζ₁ : ζ<1 := (min_le_left ..).trans_lt (by norm_num)
  let μ₀ := -Real.log ζ
  have hμ₀ : 0<μ₀ := neg_pos.mpr (Real.log_neg hζ₀ hζ₁)
  refine ⟨μ₀,hμ₀,?_⟩
  intro μ hμ S n
  have H := mellin_finite_gaussian_neighbors_le S n (hμ₀.trans_le hμ)
  have HE : Real.exp (-μ)≤ζ := by
    apply (Real.exp_le_exp.mpr (neg_le_neg hμ)).trans_eq
    unfold μ₀
    rw [neg_neg,Real.exp_log hζ₀]
  have Hζ₁ : ζ≤1/2 := min_le_left ..
  have Hζ₂ : ζ≤ε/4 := min_le_right ..
  refine H.trans ((div_le_iff₀ (sub_pos.mpr (HE.trans_lt hζ₁))).mpr ?_)
  have J : ε/2≤ε*(1-Real.exp (-μ)) := by
    have K := mul_le_mul_of_nonneg_left (show (1/2:ℝ)≤1-Real.exp (-μ) by linarith only [HE,Hζ₁]) hε.le
    linarith only [K]
  linarith only [HE,Hζ₂,J]

/-- Compare the whole growing saddle factors. The common positive
normalization and common symbol are kept identical for the two modes,
so this does not use any global smallest value of either envelope. -/
theorem norm_mellinSaddleFactor_neighbor_le {q : ℕ} {t x y : ℝ} {z w : ℂ} {D : ℝ}
    (H : (mellinPerturbedPhase q t x z).re-(mellinPerturbedPhase q t y w).re≤-D) :
    ‖mellinSaddleFactor q t x z‖≤‖mellinSaddleFactor q t y w‖*
      Real.exp (-(criticalWindowRadius q:ℝ)*D) := by
  let a := criticalWindowRadius q
  let P := ((a:ℝ)+3/2)*Real.log (a:ℝ)+t
  let B := ‖frozenThetaInverseSymbol (Finset.range (q+1)) q t ((a:ℂ)*mellinBaseUpperSaddle)‖
  rw [norm_mellinSaddleFactor,norm_mellinSaddleFactor]
  change Real.exp (P+(a:ℝ)*(mellinPerturbedPhase q t x z).re)*B ≤
    Real.exp (P+(a:ℝ)*(mellinPerturbedPhase q t y w).re)*B*Real.exp (-(a:ℝ)*D)
  rw [mul_right_comm,← Real.exp_add]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply Real.exp_le_exp.mpr
  have Han : 0≤(a:ℝ) := by positivity
  linarith only [mul_le_mul_of_nonneg_left H Han]

/-- Combine the actual full-mode amplitudes and the relative envelope
penalty into one absolute competitor budget. Applying the existing
actual bounds discharges the two input inequalities; this lemma
keeps their common normalization explicit. -/
theorem abs_actual_near_neighbors_sum_le {q n : ℕ} {t C G ε : ℝ} {w : ℕ → ℂ}
    {S : Finset ℕ} {g : ℕ → ℝ} (hC : 0≤C) (hG : 0<G) (hn : 0<n)
    (hAbs : ∀ m∈S.erase n,
      let x := mellinModePhaseCoordinate (criticalWindowRadius q) ((m:ℝ)^2*Real.pi) t
      |g m|≤C*Real.sqrt (criticalWindowRadius q:ℝ)*‖mellinSaddleFactor q t x (w m)‖)
    (hRelative : ∀ m∈S.erase n,
      let x := fun j : ℕ => mellinModePhaseCoordinate (criticalWindowRadius q) ((j:ℝ)^2*Real.pi) t
      (mellinPerturbedPhase q t (x m) (w m)).re-(mellinPerturbedPhase q t (x n) (w n)).re
        ≤-G*(((m:ℝ)-(n:ℝ))/(n:ℝ))^2)
    (hSum : (∑ m∈S.erase n,
      Real.exp (-(G*(criticalWindowRadius q:ℝ)/(n:ℝ)^2)*((m:ℝ)-(n:ℝ))^2))≤ε) :
    let a := criticalWindowRadius q
    let x := mellinModePhaseCoordinate a ((n:ℝ)^2*Real.pi) t
    (∑ m∈S.erase n, |g m|) ≤ C*Real.sqrt (a:ℝ)*‖mellinSaddleFactor q t x (w n)‖*ε := by
  intro a x
  let K := mellinSaddleFactor q t x (w n)
  let U := C*Real.sqrt (a:ℝ)*‖K‖
  let μ := G*(a:ℝ)/(n:ℝ)^2
  have hU : 0≤U := by unfold U; positivity
  have HF (m : ℕ) (hm : m∈S.erase n) :
      |g m|≤U*Real.exp (-μ*((m:ℝ)-(n:ℝ))^2) := by
    have HB := hAbs m hm
    let xm := mellinModePhaseCoordinate a ((m:ℝ)^2*Real.pi) t
    have hB : ‖mellinSaddleFactor q t xm (w m)‖≤‖K‖*Real.exp (-μ*((m:ℝ)-(n:ℝ))^2) := by
      have HH := norm_mellinSaddleFactor_neighbor_le (D:=G*(((m:ℝ)-(n:ℝ))/(n:ℝ))^2)
        (by simpa only [neg_mul] using hRelative m hm)
      refine HH.trans_eq ?_
      change ‖K‖*Real.exp (-(a:ℝ)*(G*(((m:ℝ)-(n:ℝ))/(n:ℝ))^2)) = _
      congr 2
      unfold μ
      ring
    exact HB.trans ((mul_le_mul_of_nonneg_left hB (by positivity)).trans_eq (by unfold U; ring))
  calc
    _ ≤ ∑ m∈S.erase n, U*Real.exp (-μ*((m:ℝ)-(n:ℝ))^2) := Finset.sum_le_sum HF
    _ = U*(∑ m∈S.erase n, Real.exp (-μ*((m:ℝ)-(n:ℝ))^2)) := (Finset.mul_sum ..).symm
    _ ≤ U*ε := mul_le_mul_of_nonneg_left hSum hU

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.mellin_finite_gaussian_neighbors_le
#print axioms Nuttall.LimitTwo.exists_mellin_finite_gaussian_neighbors_budget

#print axioms Nuttall.LimitTwo.abs_actual_near_neighbors_sum_le
