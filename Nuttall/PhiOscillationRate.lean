import Nuttall.PhiOscillationBandSamples
import Nuttall.PhiOscillationBandGeometry
import Nuttall.PhiOscillationBandCounts
import Nuttall.PhiOscillationJoinBands
import Nuttall.PhiLowerBoundFromOscillation
import Mathlib.Data.List.ChainOfFn
import Mathlib.Data.Finset.Sort

namespace Nuttall

open Filter Set

private theorem alternating_phase_product {m : ℤ} {a b : ℝ}
    (ha : 0 < (-1:ℝ)^m*a) (hb : 0 < (-1:ℝ)^(m-1)*b) : a*b < 0 := by
  have he : (-1:ℝ)^(m-1) = -((-1:ℝ)^m) := by
    rw [zpow_sub₀ (by norm_num : (-1:ℝ) ≠ 0), zpow_one]
    ring
  rw [he] at hb
  have h : (-1:ℝ)^m = 1 ∨ (-1:ℝ)^m = -1 := by
    rw [neg_one_zpow_eq_ite]
    split <;> simp
  rcases h with h | h <;> rw [h] at ha hb
  · exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
  · exact mul_neg_of_neg_of_pos (by linarith) (by linarith)

/-- Lemma 3.2. Every strict rate below 2/π² is eventually realized by an
ordered positive sample of the k-th derivative of Φ. -/
theorem eventually_phiOscillationAtRate {a : ℝ}
    (ha : 0 < a) (ha' : a < 2/Real.pi^2) : EventuallyPhiOscillationAtRate a := by
  let R := Real.pi/2
  let r := a*Real.pi*R
  have hR : 0 < R := by unfold R; positivity
  have hr : 0 < r := by unfold r; positivity
  have hr₁ : r < 1 := by
    have hp := (lt_div_iff₀ (by positivity : 0 < Real.pi^2)).mp ha'
    unfold r R
    nlinarith only [hp]
  let h := (r+1)/2
  have hh : 0 < h := by unfold h; positivity
  have hh₁ : h < 1 := by unfold h; linarith
  have hhr : r < h := by unfold h; linarith
  let η := min ((1-h^2)/(2*(1+h^2))) ((h-r)/(2*h))
  have hh2 : h^2 < 1 := by
    simpa only [one_pow] using pow_lt_pow_left₀ hh₁ hh.le (by norm_num : (2:ℕ) ≠ 0)
  have hη : 0 < η := by
    have hp : 0 < 1-h^2 := sub_pos.mpr hh2
    exact lt_min (div_pos hp (by positivity)) (div_pos (sub_pos.mpr hhr) (by positivity))
  have hmargin : (1+η)*h^2 < 1-η := by
    have he : η ≤ (1-h^2)/(2*(1+h^2)) := min_le_left _ _
    have hp := (le_div_iff₀ (show 0 < 2*(1+h^2) by positivity)).mp he
    nlinarith only [hp,hh2]
  have hfac : r < h*(1-η) := by
    have he : η ≤ (h-r)/(2*h) := min_le_right _ _
    have hp := (le_div_iff₀ (show 0 < 2*h by positivity)).mp he
    nlinarith only [hp,hhr]
  let α := 2*h*(1-η)/(Real.pi*R)
  have hα : 0 < α := by
    have he : 0 < 1-η := by
      have h := hr.trans hfac
      exact pos_of_mul_pos_right h hh.le
    unfold α
    positivity
  have hrate : a < α/2 := by
    have p : 0 < Real.pi*R := by positivity
    have h' : a*(Real.pi*R) < h*(1-η) := by simpa only [r,mul_assoc] using hfac
    have he : α/2 = h*(1-η)/(Real.pi*R) := by unfold α; ring
    rw [he]
    exact (lt_div_iff₀ p).mpr h'
  have hg := phiOscillation_band_geometry hh hh₁ (show 0 < 1/R by positivity)
  have hs := phiOscillation_band_samples hh hh₁ hη hmargin
  have hc := phiOscillation_band_counts hα hrate
  unfold EventuallyPhiOscillationAtRate
  filter_upwards [hg,hs,hc,eventually_ge_atTop (1:ℕ)] with k ⟨hpos,hsep⟩ hsample ⟨hfloor,hcount⟩ hk
  have hk₁ : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  let bands := Finset.Icc ⌈Real.log (k:ℝ)⌉₊ ⌊Real.sqrt (k:ℝ)/Real.log (k:ℝ)⌋₊
  let N (n : ℕ) := ⌊α*(k:ℝ)/(n:ℝ)⌋₊-1
  let s (n : ℕ) := Real.log ((k:ℝ)*(1/R)/(Real.pi*(n:ℝ)^2))
  let F := iteratedDeriv k W5.Phi
  have hlo (n : ℕ) (hn : n ∈ bands) : Real.log (k:ℝ) ≤ (n:ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (Finset.mem_Icc.mp hn).1)
  have hhi (n : ℕ) (hn : n ∈ bands) : (n:ℝ) ≤ Real.sqrt (k:ℝ)/Real.log (k:ℝ) := by
    have he : (n:ℝ) ≤ (⌊Real.sqrt (k:ℝ)/Real.log (k:ℝ)⌋₊:ℝ) := by
      exact_mod_cast (Finset.mem_Icc.mp hn).2
    have hq : 0 ≤ Real.sqrt (k:ℝ)/Real.log (k:ℝ) := by
      have hlog := Real.log_nonneg hk₁
      exact div_nonneg (Real.sqrt_nonneg _) hlog
    exact he.trans (Nat.floor_le hq)
  have hex (n : ℕ) (hn : n ∈ bands) :
      ∃ xs : List ℝ, xs.Pairwise (· < ·) ∧
        (∀ x ∈ xs, x ∈ Icc ((s n-h/(n:ℝ))/4) ((s n+h/(n:ℝ))/4) ∧ F x ≠ 0) ∧
        (xs.map F).signVariations = N n := by
    have hf : 1 ≤ ⌊α*(k:ℝ)/(n:ℝ)⌋₊ := (Nat.one_le_floor_iff _).mpr (hfloor n hn)
    have hspan : ((N n:ℝ)+1)*Real.pi ≤ 2*(k:ℝ)*(1-η)/(Real.pi/2)*(h/(n:ℝ)) := by
      have hq : 0 ≤ α*(k:ℝ)/(n:ℝ) := zero_le_one.trans (hfloor n hn)
      have hf' := mul_le_mul_of_nonneg_right (Nat.floor_le hq) Real.pi_pos.le
      have he : α*(k:ℝ)/(n:ℝ)*Real.pi =
          2*(k:ℝ)*(1-η)/(Real.pi/2)*(h/(n:ℝ)) := by
        unfold α R
        field_simp [Real.pi_ne_zero]
      rw [he] at hf'
      unfold N
      rw [Nat.cast_sub hf,Nat.cast_one,sub_add_cancel]
      exact hf'
    obtain ⟨m,t,hmono,ht⟩ := hsample n (N n) (hlo n hn) (hhi n hn) hspan
    refine ⟨List.ofFn t, List.pairwise_ofFn.mpr hmono,?_,?_⟩
    · intro x hx
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
      refine ⟨(ht i).1,?_⟩
      intro hz
      have hp := (ht i).2
      change 0 < (-1:ℝ)^(m-(i.val:ℤ))*F (t i) at hp
      simp [hz] at hp
    · rw [List.map_ofFn]
      have hc : (List.ofFn (F ∘ t)).IsChain (fun x y => x*y < 0) := by
        rw [List.isChain_ofFn]
        intro i hi
        apply alternating_phase_product (m := m-(i:ℤ))
        · exact (ht ⟨i,Nat.lt_of_succ_lt hi⟩).2
        · simpa only [F,Function.comp_apply,Nat.cast_add,Nat.cast_one,sub_add_eq_sub_sub] using (ht ⟨i+1,hi⟩).2
      rw [signVariations_eq_length_sub_one_of_alternating _ hc, List.length_ofFn]
      omega
  classical
  let xs (n : ℕ) := if hn : n ∈ bands then Classical.choose (hex n hn) else []
  have hx (n : ℕ) (hn : n ∈ bands) :
      (xs n).Pairwise (· < ·) ∧
        (∀ x ∈ xs n, x ∈ Icc ((s n-h/(n:ℝ))/4) ((s n+h/(n:ℝ))/4) ∧ F x ≠ 0) ∧
        ((xs n).map F).signVariations = N n := by
    simpa [xs,hn] using Classical.choose_spec (hex n hn)
  let ns := bands.sort (· ≥ ·)
  have hmem (n : ℕ) : n ∈ ns ↔ n ∈ bands := Finset.mem_sort _
  have hns : ns.Pairwise (· > ·) := (Finset.sortedGT_sort bands).pairwise
  let samples := ns.map xs
  have hb : samples.Pairwise (fun xs ys => ∀ x ∈ xs, ∀ y ∈ ys, x < y) := by
    unfold samples
    rw [List.pairwise_map]
    rw [List.pairwise_iff_getElem] at hns ⊢
    intro j n hj hn hlt x hxx y hyy
    have hjmem : ns[j] ∈ bands := (hmem _).mp (List.getElem_mem hj)
    have hnmem : ns[n] ∈ bands := (hmem _).mp (List.getElem_mem hn)
    have hx' := ((hx _ hjmem).2.1 x hxx).1.2
    have hy' := ((hx _ hnmem).2.1 y hyy).1.1
    exact hx'.trans_lt ((hsep _ _ (hlo _ hnmem) (hns _ _ hj hn hlt)).trans_le hy')
  obtain ⟨p,t,ht,htp,htz,hvar⟩ := exists_ordered_sample_of_bands (f := F) hb
    (by
      intro l hl
      obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hl
      exact (hx n ((hmem n).mp hn)).1)
    (by
      intro l hl x hxx
      obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hl
      have hnb := (hmem n).mp hn
      exact (hpos n (hlo n hnb) (hhi n hnb)).trans_le ((hx n hnb).2.1 x hxx).1.1)
    (by
      intro l hl x hxx
      obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hl
      exact ((hx n ((hmem n).mp hn)).2.1 x hxx).2)
  have htotal : (samples.map (fun l => (l.map F).signVariations)).sum = ∑ n ∈ bands, N n := by
    unfold samples
    rw [List.map_map]
    change (ns.map (fun n => ((xs n).map F).signVariations)).sum = _
    rw [List.map_congr_left (fun n hn => (hx n ((hmem n).mp hn)).2.2)]
    change (Multiset.map N (↑ns : Multiset ℕ)).sum = _
    rw [Finset.sort_eq]
    rfl
  rw [htotal] at hvar
  refine ⟨p,t,ht,htp,htz,hcount.trans ?_⟩
  simpa only [Nat.cast_sum] using (show ((∑ n ∈ bands, N n:ℕ):ℝ) ≤ _ by exact_mod_cast hvar)

/-- Theorem 3.1 with its oscillation hypothesis discharged by Lemma 3.2. -/
theorem eventually_kernelIntegrationOrder_lower (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ r : ℕ in atTop,
      (r:ℝ) - (Real.pi^2/2+ε)*(r:ℝ)/Real.log (r:ℝ) ≤
        ((kernelIntegrationOrder r).toNat : ℝ) :=
  eventually_kernelIntegrationOrder_lower_of_phi_oscillations
    (fun _ ha ha' => eventually_phiOscillationAtRate ha ha') ε hε

#print axioms eventually_kernelIntegrationOrder_lower
#print axioms eventually_phiOscillationAtRate

end Nuttall
