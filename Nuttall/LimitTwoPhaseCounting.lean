import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Sigma
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-! A finite phase-window count for §12. No saddle asymptotics are
assumed or proved except as explicit input to the final implications. -/
namespace Nuttall.LimitTwo
open Set
open scoped BigOperators

/-- Number of consecutive pairs of lattice points in the closed phase interval. -/
noncomputable def phasePairCount (x y : ℝ) : ℕ :=
  (⌊y / Real.pi⌋ - ⌈x / Real.pi⌉ : ℤ).toNat

theorem phasePairCount_lower (x y : ℝ) :
    (y-x)/Real.pi-2 ≤ (phasePairCount x y : ℝ) := by
  have E : (⌊y/Real.pi⌋ - ⌈x/Real.pi⌉ : ℤ) ≤ (phasePairCount x y : ℤ) := by
    unfold phasePairCount
    omega
  have H : ((⌊y/Real.pi⌋ : ℤ):ℝ) - ((⌈x/Real.pi⌉ : ℤ):ℝ) ≤
      (phasePairCount x y : ℝ) := by exact_mod_cast E
  have hl := Int.ceil_lt_add_one (x/Real.pi)
  have hr := Int.lt_floor_add_one (y/Real.pi)
  rw [sub_div]
  linarith

/-- Relative error strictly below one fixes the sign at each phase
lattice point. Adjacent phase lattice points have opposite signs. -/
theorem phase_adjacent_product_neg {x y A B : ℝ} (hA : 0 < A) (hB : 0 < B) (k : ℤ)
    (hx : |x/A - Real.cos ((k:ℝ)*Real.pi)| < 1)
    (hy : |y/B - Real.cos (((k+1:ℤ):ℝ)*Real.pi)| < 1) : x*y < 0 := by
  have pos (u v : ℝ) (hv : 0 < v) (H : 0 < u/v) : 0 < u := by
    simpa using (lt_div_iff₀ hv).mp H
  have neg (u v : ℝ) (hv : 0 < v) (H : u/v < 0) : u < 0 := by
    simpa using (div_lt_iff₀ hv).mp H
  have E : ((k+1:ℤ):ℝ)*Real.pi = (k:ℝ)*Real.pi + Real.pi := by push_cast; ring
  rw [E, Real.cos_add_pi] at hy
  have hc := Real.abs_cos_int_mul_pi k
  rcases abs_cases (Real.cos ((k:ℝ)*Real.pi)) with ⟨h,hpos⟩|⟨h,hneg⟩
  · rw [h] at hc
    rw [hc] at hx hy
    exact mul_neg_of_pos_of_neg (pos x A hA (by linarith [(abs_lt.mp hx).1]))
      (neg y B hB (by linarith [(abs_lt.mp hy).2]))
  · rw [h] at hc
    have hc' : Real.cos ((k:ℝ)*Real.pi) = -1 := by linarith
    rw [hc'] at hx hy
    exact mul_neg_of_neg_of_pos (neg x A hA (by linarith [(abs_lt.mp hx).2]))
      (pos y B hB (by linarith [(abs_lt.mp hy).1]))

private theorem zero_mem_Ioo_of_mul_neg {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (h : f a*f b < 0) :
    ∃ z ∈ Ioo a b, f z = 0 := by
  obtain ⟨z,hz,h0⟩ : (0:ℝ) ∈ f '' Icc a b := by
    rcases mul_neg_iff.mp h with H|H
    · exact intermediate_value_Icc' hab hf ⟨H.2.le,H.1.le⟩
    · exact intermediate_value_Icc hab hf ⟨H.1.le,H.2.le⟩
  have hA : z ≠ a := by rintro rfl; rw [h0,zero_mul] at h; exact (lt_irrefl _ h)
  have hB : z ≠ b := by rintro rfl; rw [h0,mul_zero] at h; exact (lt_irrefl _ h)
  exact ⟨z,⟨lt_of_le_of_ne hz.1 hA.symm,lt_of_le_of_ne hz.2 hB⟩,h0⟩

/-- Produce one distinct interior zero for each consecutive pair of
available lattice points of the phase. -/
theorem phasePairCount_zeros {f θ : ℝ → ℝ} {l r : ℝ} (hlr : l ≤ r)
    (hf : ContinuousOn f (Icc l r)) (hθ : ContinuousOn θ (Icc l r))
    (hm : StrictMonoOn θ (Icc l r))
    (hsgn : ∀ (k : ℤ) (x y : ℝ), x ∈ Icc l r → y ∈ Icc l r →
      θ x = (k:ℝ)*Real.pi → θ y = ((k+1:ℤ):ℝ)*Real.pi → f x*f y < 0) :
    ∃ z : Fin (phasePairCount (θ l) (θ r)) → ℝ, Function.Injective z ∧
      ∀ i, z i ∈ Ioo l r ∧ f (z i) = 0 := by
  classical
  let L : ℤ := ⌈θ l/Real.pi⌉
  let U : ℤ := ⌊θ r/Real.pi⌋
  let k (i : Fin (phasePairCount (θ l) (θ r))) : ℤ := L+i.val
  have hidx (i : Fin (phasePairCount (θ l) (θ r))) : L ≤ k i ∧ k i+1 ≤ U := by
    have hi : i.val < (U-L).toNat := i.isLt
    dsimp [k]
    omega
  have hx (j : ℤ) (hj : L ≤ j) (hj' : j ≤ U) :
      ∃ s ∈ Icc l r, θ s = (j:ℝ)*Real.pi := by
    apply intermediate_value_Icc hlr hθ
    have H : (L:ℝ) ≤ (j:ℝ) := by exact_mod_cast hj
    have H' : (j:ℝ) ≤ (U:ℝ) := by exact_mod_cast hj'
    exact ⟨(div_le_iff₀ Real.pi_pos).mp ((Int.le_ceil _).trans H),
      (le_div_iff₀ Real.pi_pos).mp (H'.trans (Int.floor_le _))⟩
  have H (i : Fin (phasePairCount (θ l) (θ r))) :
      ∃ z ∈ Ioo l r, f z = 0 ∧ θ z ∈ Ioo ((k i:ℝ)*Real.pi) (((k i+1:ℤ):ℝ)*Real.pi) := by
    have hi := hidx i
    obtain ⟨x,hxl,hxθ⟩ := hx (k i) hi.1 (by omega)
    obtain ⟨y,hyl,hyθ⟩ := hx (k i+1) (by omega) hi.2
    have hθlt : θ x < θ y := by
      rw [hxθ,hyθ]
      exact mul_lt_mul_of_pos_right (by exact_mod_cast (show k i < k i+1 by omega)) Real.pi_pos
    have hxy : x < y := by
      by_contra! h
      exact (not_le_of_gt hθlt) (hm.monotoneOn hyl hxl h)
    have hsub : Icc x y ⊆ Icc l r := Icc_subset_Icc hxl.1 hyl.2
    obtain ⟨z,hz,h0⟩ := zero_mem_Ioo_of_mul_neg hxy.le (hf.mono hsub)
      (hsgn (k i) x y hxl hyl hxθ hyθ)
    have hzc : z ∈ Icc l r := hsub ⟨hz.1.le,hz.2.le⟩
    refine ⟨z,⟨lt_of_le_of_lt hxl.1 hz.1,lt_of_lt_of_le hz.2 hyl.2⟩,h0,?_⟩
    exact ⟨hxθ ▸ hm hxl hzc hz.1,hyθ ▸ hm hzc hyl hz.2⟩
  obtain ⟨z,hz⟩ := Classical.axiomOfChoice H
  refine ⟨z,?_,fun i => ⟨(hz i).1,(hz i).2.1⟩⟩
  apply Function.Injective.of_lt_imp_ne
  intro i j hij h
  have hk : k i+1 ≤ k j := by
    have H : i.val < j.val := hij
    dsimp [k]
    omega
  have hkR : ((k i+1:ℤ):ℝ)*Real.pi ≤ (k j:ℝ)*Real.pi :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hk) Real.pi_pos.le
  exact (not_lt_of_ge ((hkR.trans (hz j).2.2.1.le))) (h ▸ (hz i).2.2.2)

/-- A telescoping harmonic lower bound for all consecutive positive modes. -/
theorem harmonic_block_log_lower (N m : ℕ) (hN : 0 < N) :
    Real.log ((N+m:ℕ):ℝ) - Real.log (N:ℝ) ≤
      ∑ i ∈ Finset.range m, (1:ℝ)/((N+i:ℕ):ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have h : 0 < ((N+m:ℕ):ℝ) := by positivity
    have E : Real.log ((N+(m+1):ℕ):ℝ) - Real.log ((N+m:ℕ):ℝ) =
        Real.log (1+1/((N+m:ℕ):ℝ)) := by
      rw [← Real.log_div (by positivity) h.ne']
      congr 1
      push_cast
      field_simp
      ring
    have hl := Real.log_le_sub_one_of_pos (show 0 < 1+1/((N+m:ℕ):ℝ) by positivity)
    linarith

/-- A linear budget for the per-window rounding losses. A total
harmonic weight at least 15 and fewer than a/4 windows are enough. -/
theorem phasePairCount_sum_gt {ι : Type*} [Fintype ι] (a : ℕ) (l r w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hW : 15 ≤ ∑ i, w i)
    (hC : 4*Fintype.card ι < a) (hgap : ∀ i, 2*(a:ℝ)*w i/5 ≤ r i-l i) :
    a < ∑ i, phasePairCount (l i) (r i) := by
  classical
  have ha : 0 ≤ (a:ℝ) := by positivity
  have H (i : ι) : (a:ℝ)/10*w i-2 ≤ (phasePairCount (l i) (r i):ℝ) := by
    refine le_trans ?_ (phasePairCount_lower _ _)
    apply sub_le_sub_right
    apply (le_div_iff₀ Real.pi_pos).2
    have hc : 0 ≤ (a:ℝ)/10*w i := mul_nonneg (by positivity) (hw i)
    have H := mul_le_mul_of_nonneg_left Real.pi_lt_four.le hc
    linarith [hgap i]
  have HS := Finset.sum_le_sum (s := (Finset.univ : Finset ι)) (fun i _ => H i)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at HS
  have HK := mul_le_mul_of_nonneg_left hW (show 0 ≤ (a:ℝ)/10 by positivity)
  have hc' : 4*(Fintype.card ι:ℝ) < (a:ℝ) := by exact_mod_cast hC
  simp only [Finset.card_univ] at HS
  have hp : (a:ℝ) < ∑ i, (phasePairCount (l i) (r i):ℝ) := by linarith
  exact_mod_cast hp

/-- Under the phase input and the finite harmonic budget, the
actual function has more than a distinct ordered positive zeros. -/
theorem phaseWindow_ordered_zeros {ι : Type*} [Fintype ι] {a : ℕ} {f : ℝ → ℝ}
    (l r w : ι → ℝ) (θ : ι → ℝ → ℝ)
    (hl : ∀ i, 0 ≤ l i) (hlr : ∀ i, l i ≤ r i)
    (hdisj : Pairwise fun i j => Disjoint (Ioo (l i) (r i)) (Ioo (l j) (r j)))
    (hf : ∀ i, ContinuousOn f (Icc (l i) (r i)))
    (hθ : ∀ i, ContinuousOn (θ i) (Icc (l i) (r i)))
    (hm : ∀ i, StrictMonoOn (θ i) (Icc (l i) (r i)))
    (hsgn : ∀ i (k : ℤ) (x y : ℝ), x ∈ Icc (l i) (r i) → y ∈ Icc (l i) (r i) →
      θ i x = (k:ℝ)*Real.pi → θ i y = ((k+1:ℤ):ℝ)*Real.pi → f x*f y < 0)
    (hw : ∀ i, 0 ≤ w i) (hW : 15 ≤ ∑ i, w i)
    (hC : 4*Fintype.card ι < a)
    (hgap : ∀ i, 2*(a:ℝ)*w i/5 ≤ θ i (r i)-θ i (l i)) :
    ∃ z : Fin (a+1) → ℝ, StrictMono z ∧ ∀ i, 0 < z i ∧ f (z i) = 0 := by
  classical
  let K i := phasePairCount (θ i (l i)) (θ i (r i))
  have candidates (i : ι) : ∃ z : Fin (K i) → ℝ, Function.Injective z ∧
      ∀ j, z j ∈ Ioo (l i) (r i) ∧ f (z j) = 0 :=
    phasePairCount_zeros (hlr i) (hf i) (hθ i) (hm i) (hsgn i)
  obtain ⟨z,hz⟩ := Classical.axiomOfChoice candidates
  let Z (v : Σ i : ι, Fin (K i)) := z v.1 v.2
  have inj : Function.Injective Z := by
    rintro ⟨i,u⟩ ⟨j,v⟩ h
    change z i u = z j v at h
    by_cases E : i=j
    · subst j
      exact congrArg (Sigma.mk i) ((hz i).1 h)
    · exact False.elim (Set.disjoint_left.mp (hdisj E) ((hz i).2 u).1 (h ▸ ((hz j).2 v).1))
  let S := Finset.univ.map ⟨Z,inj⟩
  have hcard : S.card = ∑ i, K i := by
    simp [S, Fintype.card_sigma]
  have hs : a+1 ≤ S.card := by
    rw [hcard]
    exact phasePairCount_sum_gt a (fun i => θ i (l i)) (fun i => θ i (r i)) w hw hW hC hgap
  let b := S.orderEmbOfFin rfl
  refine ⟨fun i => b (Fin.castLE hs i), b.strictMono.comp (Fin.strictMono_castLE hs), ?_⟩
  intro i
  have hi := S.orderEmbOfFin_mem rfl (Fin.castLE hs i)
  obtain ⟨v,_,Hv⟩ := Finset.mem_map.mp hi
  change Z v = b (Fin.castLE hs i) at Hv
  change 0 < b (Fin.castLE hs i) ∧ f (b (Fin.castLE hs i)) = 0
  rw [← Hv]
  exact ⟨(hl v.1).trans_lt ((hz v.1).2 v.2).1.1, ((hz v.1).2 v.2).2⟩

/-- The Taylor envelopes at the common maximum imply a relative
Gaussian loss on a neighboring mode. -/
theorem phaseNeighbor_relative_quadratic {c n k x₀ xn xj h₀ hn hj : ℝ}
    (hc : 0 ≤ c) (hn0 : 0 < n) (hk : 1 ≤ k)
    (hnear : |xn-x₀| ≤ 1/(2*n)) (hfar : k/n ≤ |xj-x₀|)
    (hmain : h₀-c*(xn-x₀)^2 ≤ hn) (hother : hj ≤ h₀-c/2*(xj-x₀)^2) :
    hj-hn ≤ -c*k^2/(4*n^2) := by
  have h1 := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (abs_nonneg _) hnear 2) hc
  have h2 := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (show 0 ≤ k/n by positivity) hfar 2) (show 0 ≤ c/2 by positivity)
  rw [sq_abs] at h1 h2
  have E : c*(1/(2*n))^2-c/2*(k/n)^2 ≤ -c*k^2/(4*n^2) := by
    have H := mul_nonneg hc (show 0 ≤ k^2-1 by nlinarith)
    have E₀ : c*(1/(2*n))^2-c/2*(k/n)^2 = c*(1-k^2*2)/(4*n^2) := by
      field_simp
      ring
    rw [E₀]
    exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  exact (by linarith : hj-hn ≤ c*(1/(2*n))^2-c/2*(k/n)^2).trans E

/-- A finite one-sided sum is bounded by the geometric envelope,
uniformly in the number of neighboring modes. -/
theorem phaseNeighbor_gaussian_sum_le {b : ℝ} (hb : 0 < b) (m : ℕ) :
    (∑ k ∈ Finset.range m, Real.exp (-b*((k:ℝ)+1)^2)) ≤ Real.exp (-b)/(1-Real.exp (-b)) := by
  let r := Real.exp (-b)
  have hr0 : 0 ≤ r := Real.exp_nonneg _
  have hr1 : r < 1 := (Real.exp_lt_one_iff.mpr (by linarith))
  have H (k : ℕ) : Real.exp (-b*((k:ℝ)+1)^2) ≤ r^(k+1) := by
    dsimp [r]
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    push_cast
    have hk : 0 ≤ (k:ℝ) := by positivity
    have Hg : (k:ℝ)+1 ≤ ((k:ℝ)+1)^2 := by nlinarith [sq_nonneg (k:ℝ)]
    exact (by nlinarith [mul_le_mul_of_nonneg_left Hg hb.le])
  refine (Finset.sum_le_sum (fun k _ => H k)).trans ?_
  have G (j : ℕ) : (∑ k ∈ Finset.range j, r^(k+1))*(1-r) = r-r^(j+1) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Finset.sum_range_succ, add_mul, ih, pow_succ r (j+1)]
      ring
  exact (le_div_iff₀ (sub_pos.mpr hr1)).mpr (by rw [G]; linarith [pow_nonneg hr0 (m+1)])

#print axioms phaseNeighbor_relative_quadratic
#print axioms phaseNeighbor_gaussian_sum_le
#print axioms phaseWindow_ordered_zeros
#print axioms phasePairCount_zeros
#print axioms phase_adjacent_product_neg
#print axioms harmonic_block_log_lower
end Nuttall.LimitTwo
