import Nuttall.LimitTwoIntegratedScales
import Nuttall.LimitTwoJacobiRootCount
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Summable root envelope for the critical symbol at scale a. -/
namespace Nuttall.LimitTwo

open Complex Filter Set
open scoped Topology

/-- One cutoff suffices for a vanishing rescaled mass, without
integrating a discontinuous root-counting function. -/
theorem rootMultiset_mass_le_count (s : Multiset ℂ) {a x : ℝ}
    (ha : 0 < a) (hx : 0 ≤ x) :
    (s.map fun ρ => min 1 (‖ρ‖/a)).sum ≤
      (s.card:ℝ)*(x/a) + ((s.filter fun ρ => x ≤ ‖ρ‖).card:ℝ) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons ρ s ih =>
    simp only [Multiset.map_cons,Multiset.sum_cons,Multiset.card_cons,Nat.cast_succ]
    by_cases h : x ≤ ‖ρ‖
    · rw [Multiset.filter_cons_of_pos (p:=fun u : ℂ => x ≤ ‖u‖) _ h]
      simp only [Multiset.card_cons,Nat.cast_succ]
      linarith only [ih,min_le_left 1 (‖ρ‖/a),div_nonneg hx ha.le]
    · rw [Multiset.filter_cons_of_neg (p:=fun u : ℂ => x ≤ ‖u‖) _ h]
      have HH : min 1 (‖ρ‖/a) ≤ x/a :=
        (min_le_right _ _).trans (div_le_div_of_nonneg_right (le_of_not_ge h) ha.le)
      linarith only [ih,HH]

noncomputable def thetaJacobiRootMass (q : ℕ) (t : ℝ) : ℝ :=
  (((thetaJacobi q t).charpoly.roots).map
    fun ρ => min 1 (‖ρ‖/(criticalWindowRadius q:ℝ))).sum

/-- Critical-scale summable root envelope in (9.2) for the actual
symbol, uniformly on the fixed t interval at the original RR level.

This gives the needed little-o estimate. It does not claim the sharper
logarithmic rate displayed in the manuscript. -/
theorem eventually_thetaJacobiRootMass_le_of_RR (T ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ q : ℕ in atTop,
      ∀ r > q+1, reverseSignRegular (psi (2*q)) r →
        ∀ t ∈ Ioc (0:ℝ) T, thetaJacobiRootMass q t ≤ ε*(criticalWindowRadius q:ℝ) := by
  obtain ⟨C,D,hC,hD,H⟩ := eventually_thetaJacobiRootCount_le_of_RR T
  let δ : ℝ := Real.log (3/2)/2
  have hδ : 0 < δ := by unfold δ; exact div_pos (Real.log_pos (by norm_num)) (by norm_num)
  let U : ℝ := 4+2*D/δ
  let V : ℝ := 6/δ
  have hU : 0 < U := by unfold U; positivity
  have hV : 0 < V := by unfold V; positivity
  have hqTop : Tendsto (fun q : ℕ => (q:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hLog := Real.tendsto_log_atTop.comp hqTop
  have hSqrt := Real.tendsto_sqrt_atTop.comp hLog
  have hSmall₁ : Tendsto (fun q : ℕ => Real.log (Real.log (q:ℝ))/Real.sqrt (Real.log (q:ℝ)))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_eq_rpow] using
      ((isLittleO_log_rpow_atTop (show (0:ℝ)<1/2 by norm_num)).tendsto_div_nhds_zero).comp hLog
  have hSmall₂ : Tendsto (fun q : ℕ => (Real.log (q:ℝ))^2/(q:ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp hqTop
  filter_upwards [H,eventually_criticalFloor_bounds,
    hSqrt.eventually (eventually_ge_atTop (8*C)),
    (tendsto_order.1 hSmall₁).2 (ε/(2*U)) (by positivity),
    (tendsto_order.1 hSmall₂).2 (ε/(2*V)) (by positivity)]
      with q HQ HF hCut hSmallq₁ hSmallq₂ r hr hRR t ht
  let a : ℝ := criticalWindowRadius q
  let L : ℝ := Real.log (q:ℝ)
  let S : ℝ := criticalLogScale q
  let B : ℝ := Real.sqrt L
  let x : ℝ := (q:ℝ)/B
  let s := (thetaJacobi q t).charpoly.roots
  let N : ℝ := thetaJacobiRootCount q t x
  obtain ⟨hL₁,hS₁,ha₁,hqa,hfloor⟩ := HF
  have hL : 0 < L := zero_lt_one.trans_le hL₁
  have ha : 0 < a := by
    change 0 < (criticalWindowRadius q:ℝ)
    exact_mod_cast (show 0 < criticalWindowRadius q from zero_lt_one.trans_le ha₁)
  have hq : 0 < (q:ℝ) := (mul_pos ha (zero_lt_one.trans_le hS₁)).trans_le hfloor
  have hB : 0 < B := Real.sqrt_pos.mpr hL
  have hB2 : B^2=L := Real.sq_sqrt hL.le
  have hx : 0 < x := div_pos hq hB
  have hS2 : S^2=Real.log L := Real.sq_sqrt (Real.log_nonneg hL₁)
  have hS : 0 ≤ S := zero_le_one.trans hS₁
  have hSsq : S ≤ Real.log L := by
    rw [← hS2]; nlinarith only [mul_nonneg hS (sub_nonneg.mpr hS₁)]
  have hSL : S ≤ L := hSsq.trans (by linarith only [Real.log_le_sub_one_of_pos hL])
  have hCut' : 8*(C*(q:ℝ)/L) ≤ x := by
    change 8*C ≤ B at hCut
    have h1 := mul_le_mul_of_nonneg_right hCut (mul_nonneg hq.le hB.le)
    unfold x
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ hL hB).mpr
    calc
      (8*(C*(q:ℝ)))*B = (8*C)*((q:ℝ)*B) := by ring
      _ ≤ B*((q:ℝ)*B) := h1
      _ = (q:ℝ)*L := by rw [← hB2]; ring
  have hcount := HQ r hr hRR t ht x hx hCut'
  change δ*N ≤ 3*L+D*(q:ℝ)^2/(x*L) at hcount
  have hCountBudget : N ≤ (3*L+D*(q:ℝ)/B)/δ := by
    apply (le_div_iff₀ hδ).mpr
    rw [mul_comm N]
    apply hcount.trans_eq
    unfold x
    rw [← hB2]
    field_simp
  have hCard : s.card = q := by
    unfold s
    rw [IsAlgClosed.card_roots_eq_natDegree, Matrix.charpoly_natDegree_eq_dim,Fintype.card_fin]
  have hMass := rootMultiset_mass_le_count s ha hx.le
  change thetaJacobiRootMass q t ≤ (s.card:ℝ)*(x/a)+N at hMass
  rw [hCard] at hMass
  have hRat : (q:ℝ)/a ≤ 2*S := (div_le_iff₀ ha).mpr (by linarith only [hqa])
  have hRat2 : ((q:ℝ)/a)^2 ≤ 4*S^2 := by
    have H := pow_le_pow_left₀ (div_nonneg hq.le ha.le) hRat 2
    nlinarith only [H]
  have hBase : (q:ℝ)*(x/a)/a ≤ 4*(Real.log L/B) := calc
    _ = ((q:ℝ)/a)^2/B := by unfold x; ring
    _ ≤ (4*S^2)/B := div_le_div_of_nonneg_right hRat2 hB.le
    _ = _ := by rw [hS2]; ring
  have hRatB : ((q:ℝ)/B)/a ≤ 2*(Real.log L/B) := calc
    _ = ((q:ℝ)/a)/B := by ring
    _ ≤ (2*S)/B := div_le_div_of_nonneg_right hRat hB.le
    _ ≤ _ := by
      rw [← mul_div_assoc]
      gcongr
  have hLa : L/a ≤ 2*(L^2/(q:ℝ)) := calc
    _ = L*((q:ℝ)/a)/(q:ℝ) := by field_simp
    _ ≤ L*(2*S)/(q:ℝ) := by gcongr
    _ ≤ L*(2*L)/(q:ℝ) := by gcongr
    _ = _ := by ring
  have hCountScaled : N/a ≤ (6/δ)*(L^2/(q:ℝ))+(2*D/δ)*(Real.log L/B) := calc
    _ ≤ ((3*L+D*(q:ℝ)/B)/δ)/a := div_le_div_of_nonneg_right hCountBudget ha.le
    _ = (3/δ)*(L/a)+(D/δ)*(((q:ℝ)/B)/a) := by ring
    _ ≤ (3/δ)*(2*(L^2/(q:ℝ)))+(D/δ)*(2*(Real.log L/B)) := by gcongr
    _ = _ := by ring
  change Real.log L/B < ε/(2*U) at hSmallq₁
  change L^2/(q:ℝ) < ε/(2*V) at hSmallq₂
  have H1 := (lt_div_iff₀ (mul_pos (by norm_num) hU)).mp hSmallq₁
  have H2 := (lt_div_iff₀ (mul_pos (by norm_num) hV)).mp hSmallq₂
  have hFinal : thetaJacobiRootMass q t/a ≤ ε := by
    have H3 := div_le_div_of_nonneg_right hMass ha.le
    rw [add_div] at H3
    apply H3.trans
    calc
      _ ≤ (4*(Real.log L/B))+((6/δ)*(L^2/(q:ℝ))+(2*D/δ)*(Real.log L/B)) := add_le_add hBase hCountScaled
      _ = (Real.log L/B)*U+(L^2/(q:ℝ))*V := by unfold U V; ring
      _ ≤ ε := by linarith only [H1,H2]
  exact (div_le_iff₀ ha).mp hFinal

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.rootMultiset_mass_le_count
#print axioms Nuttall.LimitTwo.eventually_thetaJacobiRootMass_le_of_RR
