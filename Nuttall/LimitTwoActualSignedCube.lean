import Nuttall.CentralOrthantSign
import Nuttall.LimitTwoActualCanonicalComparison
import Nuttall.LimitTwoModelSharedSliceTail
import Nuttall.LimitTwoSignedCubeTransfer

/-! Compact comparisons preserve the orientation of the original
Andreief integrands, including reordering and equality on diagonals. -/

namespace Nuttall.LimitTwo

open Filter Set Matrix MeasureTheory
open scoped BigOperators Topology

private theorem exists_shared_upper {n : ℕ} {B : ℝ} (hB : 0 < B) (u : Fin n → ℝ)
    (hu : ∀ i, u i ∈ Ioo 0 B) :
    ∃ b : ℝ, 0 < b ∧ b < B ∧ ∀ i, u i ∈ Ioc 0 b := by
  cases n with
  | zero => exact ⟨B/2, by linarith, by linarith, fun i => i.elim0⟩
  | succ n =>
    obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ u Finset.univ_nonempty
    refine ⟨(u i+B)/2, by linarith [(hu i).1], by linarith [(hu i).2], ?_⟩
    intro j
    have H := hi j (Finset.mem_univ _)
    exact ⟨(hu j).1, by linarith [(hu i).2]⟩

private theorem shiftedOrthantIntegrand_eq_eval_factor {p : ℕ} (X : ℝ)
    (u : Fin p → ℝ) (f : Fin p → ℝ → ℝ) :
    shiftedOrthantIntegrand X (fun j _ => f j) u =
      canonicalEval f u * ((Matrix.vandermonde (fun j => Real.exp (4*u j))).det *
        ∏ j, thetaOrthantWeight X (u j)) := by
  unfold shiftedOrthantIntegrand canonicalEval
  let A : Matrix (Fin p) (Fin p) ℝ := Matrix.of fun i j => f i (u j)
  change A.det * _ * _ = A.transpose.det * _
  rw [Matrix.det_transpose, mul_assoc]

/-- At every regular node tuple, the two full signed densities are
two-sided comparable. Both are exactly zero on diagonal collisions,
including collisions at positive knots. -/
theorem eventually_actual_signedDensity_central_compare :
    ∀ᶠ r : ℕ in atTop, ∀ n a : ℕ, n+1 ≤ r → r ≤ a+1 →
      ∀ X : ℝ, ∀ q : Fin (n+1), ∀ u : Fin n → ℝ,
        (∀ i, u i ∈ Ioo 0 (shiftCriticalCutoff r)) →
        (Function.Injective u → ∀ i, u i ∉ range thetaKnot) →
        let F := fullModeCofactorIntegrand X a q u
        let G := modeCofactorSignedDensity X a q u
        0 ≤ F ∧ 0 ≤ G ∧ F ≤ Real.exp 104000*G ∧ G ≤ Real.exp 104000*F ∧
        (Function.Injective u → 0 < F ∧ 0 < G) := by
  filter_upwards [eventually_actualCanonicalOmission_compare, eventually_ge_atTop (10^11:ℕ)]
    with r hComp hr n a hnr hra X q u hu hKn
  let B := shiftCriticalCutoff r
  have hr' : (10^11:ℝ) ≤ r := by exact_mod_cast hr
  have hB : 0 < B := by
    have H := (shiftCriticalCutoff_large_rank_bounds hr').1
    dsimp [B]
    linarith
  let F (i : Fin n) := shiftedMoment (a+(q.succAbove i).val)
  let G (i : Fin n) := tailMomentWeight (a+(q.succAbove i).val)
  change 0 ≤ fullModeCofactorIntegrand X a q u ∧ 0 ≤ modeCofactorSignedDensity X a q u ∧ _
  rw [modeCofactorSignedDensity_eq_orthant, fullModeCofactorIntegrand]
  change 0 ≤ shiftedOrthantIntegrand X (fun i _ => F i) u ∧
    0 ≤ shiftedOrthantIntegrand X (fun i _ => G i) u ∧ _
  by_cases hi : Function.Injective u
  · obtain ⟨b,hb,hbB,hub⟩ := exists_shared_upper hB u hu
    let σ := Tuple.sort u
    let v := u ∘ σ
    have hv : StrictMono v := (Tuple.monotone_sort u).strictMono_of_injective (hi.comp σ.injective)
    have hvJ (i : Fin n) : v i ∈ Ioc 0 b := hub (σ i)
    have hvK (i : Fin n) : v i ∉ range thetaKnot := hKn hi (σ i)
    have H := hComp n (a+1) hnr hra b hb hbB q
    have h₁ := H.1 v hv hvJ hvK
    have h₂ := H.2 v hv hvJ hvK
    have hf : 0 < canonicalEval F v := by
      simpa only [Nat.add_sub_cancel, F] using h₁.1
    have hg : 0 < canonicalEval G v := by
      simpa only [Nat.add_sub_cancel, G] using h₁.2.1
    have hfg : canonicalEval F v ≤ Real.exp 104000*canonicalEval G v := by
      simpa only [Nat.add_sub_cancel, F, G] using h₁.2.2
    have hgf : canonicalEval G v ≤ Real.exp 104000*canonicalEval F v := by
      simpa only [Nat.add_sub_cancel, F, G] using h₂.2.2
    have hF := shiftedOrthantIntegrand_supplied_pos_of_eval (X := X) hv hf
    have hG := shiftedOrthantIntegrand_supplied_pos_of_eval (X := X) hv hg
    have hV : 0 ≤ (Matrix.vandermonde (fun j => Real.exp (4*v j))).det *
        ∏ j, thetaOrthantWeight X (v j) := by
      unfold thetaOrthantWeight
      apply mul_nonneg _ (by positivity)
      rw [Matrix.det_vandermonde]
      refine Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j hj => ?_
      apply sub_nonneg.mpr (Real.exp_le_exp.mpr _)
      have := hv (Finset.mem_Ioi.1 hj)
      linarith
    have hU (f : Fin n → ℝ → ℝ) :
        shiftedOrthantIntegrand X (fun i _ => f i) v =
          shiftedOrthantIntegrand X (fun i _ => f i) u :=
      shiftedOrthantIntegrand_supplied_perm X f u σ
    rw [← hU F, ← hU G]
    have hc₁ : shiftedOrthantIntegrand X (fun i _ => F i) v ≤
        Real.exp 104000*shiftedOrthantIntegrand X (fun i _ => G i) v := by
      simp only [shiftedOrthantIntegrand_eq_eval_factor]
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hfg hV
    have hc₂ : shiftedOrthantIntegrand X (fun i _ => G i) v ≤
        Real.exp 104000*shiftedOrthantIntegrand X (fun i _ => F i) v := by
      simp only [shiftedOrthantIntegrand_eq_eval_factor]
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hgf hV
    exact ⟨hF.le,hG.le,hc₁,hc₂,fun _ => ⟨hF,hG⟩⟩
  · have hV : (Matrix.vandermonde (fun j => Real.exp (4*u j))).det = 0 := by
      by_contra hv
      apply hi
      intro i j hij
      exact Matrix.det_vandermonde_ne_zero_iff.1 hv (congrArg (fun x => Real.exp (4*x)) hij)
    simp [shiftedOrthantIntegrand, hV, hi]

/-- Restricting the positive orthant to the open cube gives ordinary
Lebesgue measure on that cube; replacing it by its closure changes
neither this measure nor any integrals (every face is null). -/
theorem positiveOrthant_restrict_centralCube {p : ℕ} (B : ℝ) :
    (positiveOrthant p).restrict (thetaCentralCube p B) =
      volume.restrict (Icc (fun _ : Fin p => (0:ℝ)) (fun _ => B)) := by
  have hc : MeasurableSet (thetaCentralCube p B) := MeasurableSet.univ_pi (fun _ => measurableSet_Ioo)
  have he : positiveOrthant p = volume.restrict (Set.univ.pi (fun _ => Ioi (0:ℝ))) := by
    unfold positiveOrthant
    rw [← Measure.restrict_pi_pi (μ := fun _ : Fin p => (volume : Measure ℝ)), MeasureTheory.volume_pi]
  rw [he, Measure.restrict_restrict hc, inter_eq_left.mpr]
  · exact Measure.restrict_congr_set Measure.univ_pi_Ioo_ae_eq_Icc
  · intro u hu i hi
    exact (hu i hi).1

private theorem positiveOrthant_restrict_centralCube_open {p : ℕ} (B : ℝ) :
    (positiveOrthant p).restrict (thetaCentralCube p B) = volume.restrict (thetaCentralCube p B) :=
  (positiveOrthant_restrict_centralCube B).trans
    (Measure.restrict_congr_set Measure.univ_pi_Ioo_ae_eq_Icc).symm

private theorem exists_small_regular_strictNodes (n : ℕ) {B : ℝ} (hB : 0 < B) :
    ∃ u : Fin n → ℝ, StrictMono u ∧ (∀ i, u i ∈ Ioo 0 B) ∧ (∀ i, u i ∉ range thetaKnot) := by
  let d := min (B/2) (1/4:ℝ)
  let ε := d/((n:ℝ)+1)
  let u (i : Fin n) : ℝ := ((i.val:ℝ)+1)*ε
  have hd : 0 < d := lt_min (by positivity) (by norm_num)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hp (i : Fin n) : 0 < u i := by
    dsimp [u]
    positivity
  have hcap (i : Fin n) : u i ≤ d := by
    have hi : (i.val:ℝ) ≤ n := by exact_mod_cast i.isLt.le
    calc
      _ ≤ ((n:ℝ)+1)*ε := mul_le_mul_of_nonneg_right (by linarith) hε.le
      _ = _ := by dsimp [ε]; field_simp
  refine ⟨u, ?_, ?_, ?_⟩
  · intro i j hij
    apply mul_lt_mul_of_pos_right _ hε
    have H : (i.val:ℝ) < j.val := by exact_mod_cast (show i.val < j.val from hij)
    linarith only [H]
  · intro i
    exact ⟨hp i, (hcap i).trans_lt ((min_le_left _ _).trans_lt (by linarith))⟩
  · intro i hi
    obtain ⟨k,hk⟩ := hi
    by_cases h : k < 2
    · have h' : k=0 ∨ k=1 := by omega
      rcases h' with rfl | rfl <;> simp [thetaKnot] at hk <;> linarith only [hp i, hk]
    · have hn : (2:ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
      have h₂ : thetaKnot 2 ≤ thetaKnot k := by
        unfold thetaKnot
        exact div_le_div_of_nonneg_right (Real.log_le_log (by norm_num) hn) (by norm_num)
      have hq : u i ≤ 1/4 := (hcap i).trans (min_le_right _ _)
      linarith only [hq,hk,h₂,shiftEarlier_thetaKnot_two_lower]

/-- For continuous integrands with nonnegative sign almost everywhere on
the cube, one positive interior value gives positive signed core mass. -/
private theorem signed_core_pos_of_value {n : ℕ} {B : ℝ} (f : (Fin n → ℝ) → ℝ)
    (hC : Continuous f) (hI : Integrable f ((positiveOrthant n).restrict (thetaCentralCube n B)))
    (hs : ∀ᵐ u ∂(positiveOrthant n).restrict (thetaCentralCube n B), 0 ≤ f u)
    (u : Fin n → ℝ) (hu : ∀ i, u i ∈ Ioo 0 B) (hf : 0 < f u) :
    0 < ∫ v in thetaCentralCube n B, f v ∂positiveOrthant n := by
  let Q := thetaCentralCube n B
  have hQ : IsOpen Q := isOpen_set_pi finite_univ (fun _ _ => isOpen_Ioo)
  let T := Q ∩ f ⁻¹' Ioi 0
  have hT : IsOpen T := hQ.inter (isOpen_Ioi.preimage hC)
  have ht : T.Nonempty := ⟨u, ⟨fun i _ => hu i,hf⟩⟩
  apply (integral_pos_iff_support_of_nonneg_ae hs hI).mpr
  rw [positiveOrthant_restrict_centralCube_open, Measure.restrict_apply (measurableSet_support hC.measurable)]
  have he : T ⊆ Function.support f ∩ Q := fun v hv => ⟨(mem_Ioi.mp hv.2).ne', hv.1⟩
  exact (hT.measure_pos volume ht).trans_le (measure_mono he)

noncomputable def fullModeSignedCore {n : ℕ} (X B : ℝ) (a : ℕ) (q : Fin (n+1)) : ℝ :=
  ∫ u in thetaCentralCube n B, fullModeCofactorIntegrand X a q u ∂positiveOrthant n

noncomputable def modelModeSignedCore {n : ℕ} (X B : ℝ) (a : ℕ) (q : Fin (n+1)) : ℝ :=
  ∫ u in thetaCentralCube n B, modeCofactorSignedDensity X a q u ∂positiveOrthant n

/-- Almost-everywhere nonnegative signs and strictly positive,
two-sided comparable actual signed masses on the common cube. -/
theorem eventually_actual_signedCore_compare :
    ∀ᶠ r : ℕ in atTop, ∀ n a : ℕ, n+1 ≤ r → r ≤ a+1 →
      ∀ X : ℝ, Real.pi ≤ X → ∀ q : Fin (n+1),
        let B := shiftCriticalCutoff r
        let F := fullModeCofactorIntegrand X a q
        let G := modeCofactorSignedDensity X a q
        let C := fullModeSignedCore X B a q
        let D := modelModeSignedCore X B a q
        (∀ᵐ u ∂(positiveOrthant n).restrict (thetaCentralCube n B), 0 ≤ F u ∧ 0 ≤ G u) ∧
        0 < C ∧ 0 < D ∧ C ≤ Real.exp 104000*D ∧ D ≤ Real.exp 104000*C ∧
        D = modeCofactorCompactMass X B a q := by
  filter_upwards [eventually_actual_signedDensity_central_compare, eventually_ge_atTop (10^11:ℕ)]
    with r hComp hr n a hnr hra X hX q
  intro B F G C D
  let Q := thetaCentralCube n B
  let μ := (positiveOrthant n).restrict Q
  have hX' : 1 ≤ X := by linarith [Real.pi_gt_three]
  have hr' : (10^11:ℝ) ≤ r := by exact_mod_cast hr
  have hB : 0 < B := by
    have H := (shiftCriticalCutoff_large_rank_bounds hr').1
    dsimp [B]
    linarith
  have ha : 1 ≤ a := by omega
  have hF : Integrable F (positiveOrthant n) :=
    integrable_shiftedOrthant (by linarith : 0 < X) (fun i => a+(q.succAbove i).val)
  have hG : Integrable G (positiveOrthant n) :=
    modeCofactorSignedDensity_integrable (n := a) hX' q
  have hFC : Continuous F := by
    have H (i : Fin n) : Continuous (shiftedMoment (a+(q.succAbove i).val)) := by
      rw [show a+(q.succAbove i).val = (a+(q.succAbove i).val-1)+1 by omega]
      exact continuous_shiftedMoment_succ _
    unfold F fullModeCofactorIntegrand shiftedOrthantIntegrand thetaOrthantWeight
    simp only [Matrix.det_vandermonde]
    fun_prop
  have hGC : Continuous G := modeCofactorSignedDensity_continuous X a q
  have hQ : MeasurableSet Q := MeasurableSet.univ_pi (fun _ => measurableSet_Ioo)
  have hAE : ∀ᵐ u ∂μ, ∀ i, u i ∉ range thetaKnot := by
    apply ae_mono Measure.restrict_le_self
    change ∀ᵐ u ∂positiveOrthant n, ∀ i, u i ∉ range thetaKnot
    rw [ae_all_iff]
    intro i
    exact (Measure.tendsto_eval_ae_ae
      (μ := fun _ : Fin n => volume.restrict (Ioi (0:ℝ))) (i := i)).eventually
        ((countable_range thetaKnot).ae_notMem _)
  have hAE' : ∀ᵐ u ∂μ, 0 ≤ F u ∧ 0 ≤ G u ∧
      F u ≤ Real.exp 104000*G u ∧ G u ≤ Real.exp 104000*F u := by
    filter_upwards [ae_restrict_mem hQ, hAE] with u hu huk
    have H := hComp n a hnr hra X q u (fun i => hu i trivial) (fun _ => huk)
    exact ⟨H.1,H.2.1,H.2.2.1,H.2.2.2.1⟩
  have hAF : ∀ᵐ u ∂μ, 0 ≤ F u := hAE'.mono fun _ h => h.1
  have hAG : ∀ᵐ u ∂μ, 0 ≤ G u := hAE'.mono fun _ h => h.2.1
  obtain ⟨u, hup, huQ, huK⟩ := exists_small_regular_strictNodes n hB
  have H := (hComp n a hnr hra X q u huQ (fun _ => huK)).2.2.2.2 hup.injective
  have hCpos : 0 < C := signed_core_pos_of_value F hFC hF.integrableOn hAF u huQ H.1
  have hDpos : 0 < D := signed_core_pos_of_value G hGC hG.integrableOn hAG u huQ H.2
  refine ⟨hAE'.mono (fun _ h => ⟨h.1,h.2.1⟩), hCpos,hDpos, ?_, ?_, ?_⟩
  · change (∫ u, F u ∂μ) ≤ Real.exp 104000*(∫ u, G u ∂μ)
    rw [← integral_const_mul]
    exact integral_mono_ae hF.integrableOn (hG.integrableOn.const_mul _) (hAE'.mono fun _ h => h.2.2.1)
  · change (∫ u, G u ∂μ) ≤ Real.exp 104000*(∫ u, F u ∂μ)
    rw [← integral_const_mul]
    exact integral_mono_ae hG.integrableOn (hF.integrableOn.const_mul _) (hAE'.mono fun _ h => h.2.2.2)
  · change (∫ u, G u ∂μ) = _
    have hEq : G =ᵐ[μ] modeCofactorDensity X a q := by
      filter_upwards [hAG] with v hv
      rw [← abs_modeCofactorSignedDensity, abs_of_nonneg hv]
    rw [integral_congr_ae hEq]
    unfold μ Q modeCofactorCompactMass
    rw [positiveOrthant_restrict_centralCube]

/-- Both actual cofactor integrals preserve their orientation after
adding their own exterior. The relative inverse-column cofactor
ratio is controlled by the polynomial model on any fixed compact
t-range, with a universal multiplicative loss independent of rank.
The subsequent §7.4 symbol and scalar estimates are not part of this theorem. -/
theorem eventually_actual_cofactor_integral_ratios_le :
    ∀ᶠ r : ℕ in atTop, ∀ n a : ℕ, n+2 ≤ r → r ≤ a+1 → a+1+(n+2) ≤ 2*r →
      ∀ X : ℝ, Real.pi ≤ X → ∀ j : Fin (n+2),
        0 < fullModeCofactorIntegral X a j ∧
        0 < modeCofactorIntegral X a j ∧
        fullModeCofactorIntegral X a j / fullModeCofactorIntegral X a (0 : Fin (n+2)) ≤
          (4*(Real.exp 104000)^2)*(modeCofactorIntegral X a j / modeCofactorIntegral X a (0 : Fin (n+2))) := by
  filter_upwards [eventually_actual_signedCore_compare, eventually_ge_atTop (10^11:ℕ)]
    with r hCore hr n a hnr hra hdeg X hX j
  let B := shiftCriticalCutoff r
  let Q := thetaCentralCube (n+1) B
  let K := Real.exp 104000
  let F := fullModeCofactorIntegrand (P := n+1) X a
  let G := modeCofactorSignedDensity (p := n+1) X a
  let C := fullModeSignedCore (n := n+1) X B a
  let D := modelModeSignedCore (n := n+1) X B a
  have hr' : (10^11:ℝ) ≤ r := by exact_mod_cast hr
  have hB : 1 ≤ B := by
    have H := (shiftCriticalCutoff_large_rank_bounds hr').1
    dsimp [B]
    linarith
  have hX' : 1 ≤ X := by linarith [Real.pi_gt_three]
  have hr₄ : 4 ≤ r := by omega
  have ha : 1 ≤ a := by omega
  have hQ : MeasurableSet Q := MeasurableSet.univ_pi (fun _ => measurableSet_Ioo)
  have hc := hCore (n+1) a hnr hra X hX
  have hFi (j : Fin (n+2)) : Integrable (F j) (positiveOrthant (n+1)) :=
    integrable_shiftedOrthant (by linarith : 0 < X) (fun i => a+(j.succAbove i).val)
  have hGi (j : Fin (n+2)) : Integrable (G j) (positiveOrthant (n+1)) :=
    modeCofactorSignedDensity_integrable (n := a) hX' j
  have hFB (j : Fin (n+2)) : (2/3:ℝ)*C j ≤ fullModeCofactorIntegral X a j ∧
      fullModeCofactorIntegral X a j ≤ (4/3:ℝ)*C j := by
    have H := signed_cube_integral_bounds hQ (hFi j)
      ((hc j).1.mono fun _ h => h.1)
      (fullModeCofactor_exterior_le_quarter hr₄ hnr ha hdeg hX hB j)
    exact H.2
  have hGB (j : Fin (n+2)) : (2/3:ℝ)*D j ≤ modeCofactorIntegral X a j ∧
      modeCofactorIntegral X a j ≤ (4/3:ℝ)*D j := by
    have H := signed_cube_integral_bounds hQ (hGi j)
      ((hc j).1.mono fun _ h => h.2)
      (by simpa only [G, abs_modeCofactorSignedDensity] using
        firstModelCofactor_exterior_le_quarter hr₄ hnr ha hdeg hX hB j)
    exact H.2
  obtain ⟨_,hCj,hDj,hCDj,hDCj,_⟩ := hc j
  obtain ⟨_,hC₀,hD₀,hCD₀,hDC₀,_⟩ := hc 0
  have hFpos : 0 < fullModeCofactorIntegral X a j := by
    have H := (hFB j).1
    linarith
  have hGpos : 0 < modeCofactorIntegral X a j := by
    have H := (hGB j).1
    linarith
  exact ⟨hFpos,hGpos,signed_relative_cube_ratios_le (Real.exp_pos _) hC₀ hD₀
    (hFB j).2 (hFB 0).1 (hGB j).1 (hGB 0).1 (hGB 0).2 hDj.le hCDj hDC₀⟩

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.eventually_actual_signedDensity_central_compare

#print axioms Nuttall.LimitTwo.positiveOrthant_restrict_centralCube
#print axioms Nuttall.LimitTwo.eventually_actual_signedCore_compare

#print axioms Nuttall.LimitTwo.eventually_actual_cofactor_integral_ratios_le
