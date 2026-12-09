import Nuttall.LimitTwoTodaCentralNodeJets
import Nuttall.LimitTwoTodaCentralInverseMoment

/-! Both derivatives of the genuine central mass pass through its
fixed compact node integral. Values at the moving lower faces do
not cause extra boundary terms. -/
namespace Nuttall.LimitTwo

open MeasureTheory Set Filter
open scoped Topology

private theorem todaCentralNode_jets_zero_of_lt {p n : ℕ} {s : Fin p → ℝ} {t : ℝ}
    (hn : 0 < n) (h : ∃ i, s i < t) :
    todaCentralNodeDensity s n t=0 ∧ deriv (todaCentralNodeDensity s n) t=0 ∧
      deriv (deriv (todaCentralNodeDensity s n)) t=0 := by
  obtain ⟨j,hj⟩ := h
  have E : todaCentralNodeDensity s n =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [Ioi_mem_nhds hj] with x hx
    exact todaCentralNodeDensity_zero_of_below hn ⟨j,hx.le⟩
  rw [E.eq_of_nhds,E.deriv_eq,E.deriv.deriv_eq]
  simp only [deriv_const',deriv_const,and_self]

/-- Dominated differentiation uses the closed cube and fixed
time interval [0,max(B,1)]. Beyond its upper endpoint the density
and the two derivatives are identically zero. -/
theorem todaCentralMass_hasDerivAt_twice {p n : ℕ} (hn : 2 < n)
    {B t : ℝ} (ht : 0 < t) :
    let C := Icc (fun _ : Fin (p+1) => (0:ℝ)) (fun _ => B)
    let Z := todaCentralMass (p+1) n B
    let f1 := fun s => deriv (todaCentralNodeDensity s n) t
    let f2 := fun s => deriv (deriv (todaCentralNodeDensity s n)) t
    HasDerivAt Z (∫ s in C, f1 s) t ∧
      HasDerivAt (deriv Z) (∫ s in C, f2 s) t ∧
      IntegrableOn f1 C ∧ IntegrableOn f2 C := by
  intro C Z f1 f2
  let ν : Measure (Fin (p+1) → ℝ) := volume.restrict C
  let S := C ×ˢ Icc (0:ℝ) (max B 1)
  let f := fun (x : ℝ) (s : Fin (p+1) → ℝ) => todaCentralNodeDensity s n x
  let g := fun (x : ℝ) (s : Fin (p+1) → ℝ) => deriv (todaCentralNodeDensity s n) x
  let h := fun (x : ℝ) (s : Fin (p+1) → ℝ) => deriv (deriv (todaCentralNodeDensity s n)) x
  have hC : IsCompact C := isCompact_Icc
  have hS : IsCompact S := hC.prod isCompact_Icc
  obtain ⟨hf,hg,hh⟩ := todaCentralNodeDensity_jets_continuous (p+1) n hn
  obtain ⟨A,hA⟩ := hS.exists_bound_of_continuousOn hf.continuousOn
  obtain ⟨D,hD⟩ := hS.exists_bound_of_continuousOn hg.continuousOn
  obtain ⟨E,hE⟩ := hS.exists_bound_of_continuousOn hh.continuousOn
  let M := max 0 (max A (max D E))
  have hMp : 0 ≤ M := le_max_left _ _
  have hMA : A ≤ M := (le_max_left ..).trans (le_max_right ..)
  have hMD : D ≤ M := (le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))
  have hME : E ≤ M := (le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..))
  have hm : ∀ᵐ s ∂ν, ∀ x > 0, |f x s| ≤ M ∧ |g x s| ≤ M ∧ |h x s| ≤ M := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := C) measurableSet_Icc] with s hs x hx
    by_cases hb : x ≤ max B 1
    · have hP : (s,x) ∈ S := ⟨hs,⟨hx.le,hb⟩⟩
      exact ⟨(by simpa only [Real.norm_eq_abs] using (hA (s,x) hP).trans hMA),
        (by simpa only [Real.norm_eq_abs] using (hD (s,x) hP).trans hMD),
        (by simpa only [Real.norm_eq_abs] using (hE (s,x) hP).trans hME)⟩
    · have H : s 0 < x := (hs.2 0).trans_lt ((le_max_left B 1).trans_lt (lt_of_not_ge hb))
      obtain ⟨H0,H1,H2⟩ := todaCentralNode_jets_zero_of_lt (by omega : 0 < n) ⟨0,H⟩
      simp only [f,g,h,H0,H1,H2,abs_zero,hMp,and_self]
  letI : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr hC.measure_lt_top.ne
  have hi : Integrable (fun _ : Fin (p+1) → ℝ => M) ν := integrable_const _
  have hfm (x : ℝ) : AEStronglyMeasurable (f x) ν :=
    (hf.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  have hgm (x : ℝ) : AEStronglyMeasurable (g x) ν :=
    (hg.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  have hhm (x : ℝ) : AEStronglyMeasurable (h x) ν :=
    (hh.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  have H := todaTail_integral_hasDerivAt_twice ht (fun x _ => hfm x) (fun x _ => hgm x)
    (hhm t) hi hm (Eventually.of_forall fun s x _ => todaCentralNodeDensity_hasDerivAt_twice hn s x)
  have HZ : Z = fun x => ∫ s, f x s ∂ν := funext fun x => todaCentralMass_eq_node_integral n B x
  rw [HZ]
  exact ⟨H.1,H.2,
    hi.mono' (hgm t) (hm.mono fun s H => by simpa only [Real.norm_eq_abs] using (H t ht).2.1),
    hi.mono' (hhm t) (hm.mono fun s H => by simpa only [Real.norm_eq_abs] using (H t ht).2.2)⟩

/-- The genuine central first-mode curvature and two ordinary-derivative bounds under the explicit
logarithmic-cutoff inequalities used in §8.2. This covers the
critical boundary rank p+1=q+1 as well as all lower positive ranks. -/
theorem todaCentralMass_jets_and_neg_log_curvature_le {p q : ℕ} (hq : 6 ≤ q) (hp : p ≤ q)
    {t B : ℝ} (ht : 0 < t) (hB : 2 ≤ B-t)
    (h4 : (Real.pi*Real.exp (4*t))*Real.exp 4 ≤ q)
    (h8 : 8*(Real.pi*Real.exp (4*t)) ≤ q) (hXX : (Real.pi*Real.exp (4*t))^2 ≤ q)
    (hBlo : 2*(Real.log ((q:ℝ)/(Real.pi*Real.exp (4*t)))/4)/3 ≤ B-t)
    (hBq : B-t ≤ ((q:ℝ)-1)/2)
    (hcut : B-t ≤ (((2*q)-2 : ℕ):ℝ)/4*Real.exp (-2))
    (hhalf : 3*(B-t)/((2*q-(p+1)-1:ℕ):ℝ) ≤ 1/2) :
    let n := 2*q-(p+1)-1
    let Z := todaCentralMass (p+1) n B
    let K := ((p:ℝ)+1)*(inverseMomentBound 2 q).toReal
    let D := 100*((n:ℝ)+1)^2*((p:ℝ)+2)*(1+K)
    0 < Z t ∧ |deriv Z t| ≤ D*Z t ∧ |deriv (deriv Z) t| ≤ D*Z t ∧
      -deriv (deriv (fun x => Real.log (Z x))) t ≤
      (n:ℝ)*((p:ℝ)+1)*(inverseMomentBound 2 q).toReal+192 := by
  intro n Z
  let C := Icc (fun _ : Fin (p+1) => (0:ℝ)) (fun _ => B)
  let ν : Measure (Fin (p+1) → ℝ) := volume.restrict C
  let f := fun s : Fin (p+1) → ℝ => todaCentralNodeDensity s n t
  let f1 := fun s : Fin (p+1) → ℝ => deriv (todaCentralNodeDensity s n) t
  let f2 := fun s : Fin (p+1) → ℝ => deriv (deriv (todaCentralNodeDensity s n)) t
  let w0 := fun s : Fin (p+1) → ℝ => ∑ i : Fin (p+1), (s i-t)^(-2:ℤ)
  let w := fun s : Fin (p+1) → ℝ => (n:ℝ)*w0 s+192
  let K := ((p:ℝ)+1)*(inverseMomentBound 2 q).toReal
  have hn : 2 < n := by dsimp [n]; omega
  have hpos : 0 < Z t := by
    have hct : B-t ≤ ((n+(p+1)+1:ℕ):ℝ)/4 * Real.exp (-2) := hcut.trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (by exact_mod_cast (show 2*q-2 ≤ n+(p+1)+1 by dsimp [n]; omega)) (by norm_num))
        (by positivity))
    have H := todaCentralMass_lower (p := p+1) (n := n) (by omega) (by omega)
      ht.le hB hct
    exact lt_of_lt_of_le (by positivity) H
  have hq₁ : (1:ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hcut' : B-t ≤ ((n+p+1:ℕ):ℝ)/4*Real.exp (-2) := hcut.trans
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (by exact_mod_cast (show 2*q-2 ≤ n+p+1 by dsimp [n]; omega)) (by norm_num))
      (by positivity))
  have hn₀ : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hhalf' : 3*(B-t)/((n:ℝ)+1) ≤ 1/2 :=
    (div_le_div_of_nonneg_left (by linarith only [hB]) hn₀ (by linarith)).trans hhalf
  have hQn : (q:ℝ)/2 ≤ n := by
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).2
    exact_mod_cast (show q ≤ n*2 by dsimp [n]; omega)
  have hInv := todaCentral_inverseSquare_le (p := p) (n := n)
    (by omega) (by dsimp [n]; omega) ht.le hq₁ h4 h8 hXX hQn hBlo hcut' hhalf'
  have hZ : Z t = ∫ s, f s ∂ν := todaCentralMass_eq_node_integral n B t
  have hC : IsCompact C := isCompact_Icc
  have hf : Integrable f ν := by
    have H := (todaCentralNodeDensity_jets_continuous (p+1) n hn).1
    exact ((H.comp (continuous_id.prodMk continuous_const)).continuousOn.integrableOn_compact hC)
  have hWf : Integrable (fun s => w s*f s) ν := by
    simp only [w,add_mul,mul_assoc]
    exact (hInv.1.const_mul _).add (hf.const_mul _)
  have hNodes : ∀ᵐ s ∂ν, ∀ i : Fin (p+1), s i ≠ t := by
    unfold ν C
    have E : Icc (fun _ : Fin (p+1) => (0:ℝ)) (fun _ => B) =
        Set.pi Set.univ (fun _ : Fin (p+1) => Icc (0:ℝ) B) := by
      ext x
      simp only [Set.mem_pi,Set.mem_Icc,Set.mem_univ,forall_true_left,Pi.le_def]
      exact forall_and.symm
    rw [E]
    change ∀ᵐ s ∂(Measure.pi (fun _ : Fin (p+1) => (volume : Measure ℝ))).restrict
      (Set.pi Set.univ (fun _ : Fin (p+1) => Icc (0:ℝ) B)), ∀ i : Fin (p+1), s i ≠ t
    rw [Measure.restrict_pi_pi]
    exact eventually_all.mpr fun i =>
      Measure.tendsto_eval_ae_ae (μ := fun _ : Fin (p+1) => (volume : Measure ℝ).restrict (Icc 0 B))
        (i := i) ((volume.restrict (Icc 0 B)).ae_ne t)
  have hPoint : ∀ᵐ s ∂ν, (0 < f s ∧ -w s ≤ f2 s/f s-(f1 s/f s)^2) ∨
        (f s=0 ∧ f1 s=0 ∧ 0 ≤ f2 s) := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := C) measurableSet_Icc,hNodes] with s hs hne
    by_cases h₀ : todaCentralNodePrefactor s = 0
    · have E : todaCentralNodeDensity s n = fun _ => 0 := by
        funext x
        simp only [todaCentralNodeDensity,todaShiftedGammaWeight,h₀,zero_mul]
      exact Or.inr (by simp only [f,f1,f2,E,deriv_const',deriv_const,le_refl,and_self])
    by_cases hbelow : ∃ i, s i < t
    · obtain ⟨H0,H1,H2⟩ := todaCentralNode_jets_zero_of_lt (by omega : 0 < n) hbelow
      exact Or.inr ⟨H0,H1,H2.ge⟩
    · have hright (i : Fin (p+1)) : t < s i :=
        lt_of_le_of_ne (le_of_not_gt fun h => hbelow ⟨i,h⟩) (hne i).symm
      have hP : 0 < todaCentralNodePrefactor s :=
        lt_of_le_of_ne (todaCentralNodePrefactor_nonneg s) (Ne.symm h₀)
      obtain ⟨H0,H⟩ := todaCentralNodeDensity_log_curvature s hright hP
        (by omega : 3 ≤ q) (by omega : p+1 ≤ q+1) (by linarith only [hB] : 0 ≤ B-t)
        (fun i => sub_le_sub_right (hs.2 i) t) hBq hcut
      obtain ⟨H1,H2⟩ := todaCentralNodeDensity_hasDerivAt_twice hn s t
      have hN : ∀ᶠ x in 𝓝 t, DifferentiableAt ℝ (todaCentralNodeDensity s n) x :=
        Eventually.of_forall fun x => (todaCentralNodeDensity_hasDerivAt_twice hn s x).1.differentiableAt
      rw [deriv_deriv_log_of_pos H0 H1 H2 hN] at H
      exact Or.inl ⟨H0,by change -w s ≤ _; linarith only [H]⟩
  have hNear : ∀ᶠ x in 𝓝 t, DifferentiableAt ℝ Z x := by
    filter_upwards [Ioi_mem_nhds ht] with x hx
    exact (todaCentralMass_hasDerivAt_twice hn hx).1.differentiableAt
  obtain ⟨H1,H2,i1,i2⟩ := todaCentralMass_hasDerivAt_twice (p := p) (B := B) hn ht
  let D := 100*((n:ℝ)+1)^2*((p:ℝ)+2)
  let major := fun s => D*((1+w0 s)*f s)
  have hMajor : Integrable major ν := by
    unfold major
    simp only [add_mul,one_mul]
    exact (hf.add hInv.1).const_mul _
  have hAbs : ∀ᵐ s ∂ν, |f1 s| ≤ major s ∧ |f2 s| ≤ major s := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := C) measurableSet_Icc,hNodes] with s hs hne
    by_cases hbelow : ∃ i, s i < t
    · obtain ⟨H0,H1,H2⟩ := todaCentralNode_jets_zero_of_lt (by omega : 0 < n) hbelow
      simp only [f,f1,f2,H0,H1,H2,abs_zero,major,mul_zero,le_refl,and_self]
    · have hright (i : Fin (p+1)) : t < s i :=
        lt_of_le_of_ne (le_of_not_gt fun h => hbelow ⟨i,h⟩) (hne i).symm
      obtain ⟨hN,H1,H2⟩ := todaCentralNodeDensity_derivatives_le s hright hq
        (by omega : p+1 ≤ q+1) (by linarith only [hB] : 0 ≤ B-t)
        (fun i => sub_le_sub_right (hs.2 i) t) hBq hcut
      have EE : 100*((n:ℝ)+1)^2*(((p+1:ℕ):ℝ)+1)*(1+w0 s)*f s=major s := by
        unfold major D
        push_cast
        ring
      constructor
      · rw [← EE]
        exact H1
      · rw [← EE]
        exact H2
  have HInv : (∫ s, w0 s*f s ∂ν) ≤ K*Z t := hInv.2
  have hLin : (∫ s, major s ∂ν) ≤ (D*(1+K))*Z t := by
    unfold major
    simp only [add_mul,one_mul]
    rw [integral_const_mul,integral_add hf hInv.1,← hZ]
    calc
      _ ≤ D*(Z t+K*Z t) := mul_le_mul_of_nonneg_left (add_le_add le_rfl HInv) (by
        unfold D; positivity)
      _ = _ := by ring
  have hFirst : |deriv Z t| ≤ (D*(1+K))*Z t := by
    rw [H1.deriv]
    exact abs_integral_le_integral_abs.trans ((integral_mono_ae i1.abs hMajor
      (hAbs.mono fun s hs => hs.1)).trans hLin)
  have hSecond : |deriv (deriv Z) t| ≤ (D*(1+K))*Z t := by
    rw [H2.deriv]
    exact abs_integral_le_integral_abs.trans ((integral_mono_ae i2.abs hMajor
      (hAbs.mono fun s hs => hs.2)).trans hLin)
  refine ⟨hpos,hFirst,hSecond,(log_mass_curvature_of_pointwise hf i1 i2 hWf hZ hpos H1 H2 hNear hPoint).trans ?_⟩
  simp only [w,add_mul,mul_assoc]
  rw [integral_add (hInv.1.const_mul _) (hf.const_mul _),integral_const_mul,integral_const_mul,← hZ]
  apply (div_le_iff₀ hpos).mpr
  have H := mul_le_mul_of_nonneg_left HInv (Nat.cast_nonneg n : 0 ≤ (n:ℝ))
  calc
    _ ≤ (n:ℝ)*(K*Z t)+192*Z t := add_le_add H le_rfl
    _ = _ := by unfold K; ring

/-- The genuine central first-mode curvature under the explicit
logarithmic-cutoff inequalities used in §8.2. This covers the
critical boundary rank p+1=q+1 as well as all lower positive ranks. -/
theorem todaCentralMass_neg_log_curvature_le {p q : ℕ} (hq : 6 ≤ q) (hp : p ≤ q)
    {t B : ℝ} (ht : 0 < t) (hB : 2 ≤ B-t)
    (h4 : (Real.pi*Real.exp (4*t))*Real.exp 4 ≤ q)
    (h8 : 8*(Real.pi*Real.exp (4*t)) ≤ q) (hXX : (Real.pi*Real.exp (4*t))^2 ≤ q)
    (hBlo : 2*(Real.log ((q:ℝ)/(Real.pi*Real.exp (4*t)))/4)/3 ≤ B-t)
    (hBq : B-t ≤ ((q:ℝ)-1)/2)
    (hcut : B-t ≤ (((2*q)-2 : ℕ):ℝ)/4*Real.exp (-2))
    (hhalf : 3*(B-t)/((2*q-(p+1)-1:ℕ):ℝ) ≤ 1/2) :
    let n := 2*q-(p+1)-1
    let Z := todaCentralMass (p+1) n B
    0 < Z t ∧ -deriv (deriv (fun x => Real.log (Z x))) t ≤
      (n:ℝ)*((p:ℝ)+1)*(inverseMomentBound 2 q).toReal+192 := by
  exact ⟨(todaCentralMass_jets_and_neg_log_curvature_le hq hp ht hB h4 h8 hXX hBlo hBq hcut hhalf).1,
    (todaCentralMass_jets_and_neg_log_curvature_le hq hp ht hB h4 h8 hXX hBlo hBq hcut hhalf).2.2.2⟩

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.todaCentralMass_hasDerivAt_twice

#print axioms Nuttall.LimitTwo.todaCentralMass_neg_log_curvature_le

#print axioms Nuttall.LimitTwo.todaCentralMass_jets_and_neg_log_curvature_le
