import Nuttall.LimitTwoTodaCentralMass

/-! Fubini and the fixed-domain central/tail decomposition for §8. -/
namespace Nuttall.LimitTwo
open MeasureTheory Set Filter
open scoped BigOperators

noncomputable def todaNodeMeasure (p : ℕ) : Measure (Fin p → ℝ) :=
  Measure.pi (fun _ : Fin p => (volume : Measure ℝ).restrict (Ioi 0))

instance (p : ℕ) : SigmaFinite (todaNodeMeasure p) := by
  unfold todaNodeMeasure
  infer_instance

noncomputable def todaFullMeasure (p : ℕ) : Measure ((Fin p → ℝ) × ℝ) :=
  (todaNodeMeasure p).prod (volume.restrict (Ioi 0))

noncomputable def todaFullMass (p n : ℕ) (t : ℝ) : ℝ :=
  ∫ z, todaTailDensity p n z t ∂todaFullMeasure p

private theorem todaNodeMeasure_eq_restrict (p : ℕ) :
    todaNodeMeasure p = volume.restrict (Ici (fun _ : Fin p => (0:ℝ))) := by
  unfold todaNodeMeasure
  simp_rw [Measure.restrict_congr_set (Ioi_ae_eq_Ici (a := (0:ℝ)))]
  rw [← Measure.restrict_pi_pi (μ := fun _ : Fin p => (volume : Measure ℝ))]
  congr 1
  ext s
  simp [Pi.le_def]

private theorem todaFullDensity_integrable {p n : ℕ} (hn : 2 < n) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun z => todaTailDensity p n z t) (todaFullMeasure p) := by
  let D := (n:ℝ)+6+10*p
  let ν := (volume : Measure ℝ).restrict (Ioi 0)
  let A (y : ℝ) := y^n * Real.exp (-y) / ((n+p).factorial:ℝ)
  let V (s : Fin p → ℝ) := ∏ i : Fin p, todaTailEnvelope D Real.pi (s i)
  let G (z : (Fin p → ℝ) × ℝ) := V z.1 * (z.2^n * (1+z.2)^p * Real.exp (-z.2) / ((n+p).factorial:ℝ))
  have hV : Integrable V (todaNodeMeasure p) := Integrable.fintype_prod fun _ =>
    todaTailEnvelope_integrable (by dsimp [D]; positivity) (by linarith [Real.pi_gt_three])
  have hG : Integrable G (todaFullMeasure p) :=
    hV.mul_prod (todaTail_gamma_envelope n p).1
  apply hG.mono'
  · apply Continuous.aestronglyMeasurable
    simp only [todaTailDensity, Matrix.det_vandermonde, todaTailFactor, todaTailPower]
    fun_prop
  · have hs : ∀ᵐ s ∂todaNodeMeasure p, ∀ i, 0 ≤ s i := by
      rw [todaNodeMeasure_eq_restrict]
      exact ae_restrict_mem measurableSet_Ici
    have hy : ∀ᵐ y ∂ν, 0 ≤ y := (ae_restrict_mem measurableSet_Ioi).mono fun _ h => h.le
    have hz : ∀ᵐ z ∂todaFullMeasure p, z.1 ∈ Ici (fun _ : Fin p => (0:ℝ)) ∧ z.2 ∈ Ici (0:ℝ) := by
      apply (Measure.ae_prod_iff_ae_ae ((measurableSet_Ici (a := fun _ : Fin p => (0:ℝ))).prod
        (measurableSet_Ici (a := (0:ℝ))))).2
      exact hs.mono fun s hs' => hy.mono fun y hy' => ⟨hs',hy'⟩
    filter_upwards [hz] with z hz
    obtain ⟨d, dd, _, H⟩ := todaTail_density_derivatives hn z.1 hz.1 hz.2
    have hA : 0 ≤ A z.2 := by
      have H : 0 ≤ z.2 := hz.2
      dsimp [A]
      positivity
    rw [Real.norm_eq_abs]
    have E : G z = A z.2 * ((1+z.2)^p * V z.1) := by dsimp [G,A,V]; ring
    rw [E, show todaTailDensity p n z t = A z.2 *
      ((Matrix.vandermonde z.1).det *
        (Matrix.vandermonde (fun i => Real.exp (4*z.1 i))).det *
        (∏ i : Fin p, Real.exp (5*z.1 i-Real.pi*Real.exp (4*z.1 i))) *
        (∏ i : Fin p, todaTailFactor n z.2 (z.1 i) t)) by
          unfold todaTailDensity A; ring, abs_mul, abs_of_nonneg hA]
    exact mul_le_mul_of_nonneg_left (H t ht).1 hA

/-- Fubini and the exact complementary split for the actual common density. -/
theorem todaFullMass_eq_central_add_tail {p n : ℕ} (hn : 2 < n) {B t : ℝ} (ht : 0 ≤ t) :
    todaFullMass p n t = todaCentralMass p n B t +
      ∫ z, todaTailDensity p n z t ∂todaTailMeasure p B := by
  let C := Iic (fun _ : Fin p => B)
  let T := {s : Fin p → ℝ | ∃ i, B < s i}
  let ν := (volume : Measure ℝ).restrict (Ioi 0)
  let f := fun z => todaTailDensity p n z t
  have E : (C ×ˢ (univ : Set ℝ))ᶜ = T ×ˢ (univ : Set ℝ) := by
    ext z
    simp [C,T,Pi.le_def, not_le]
  have hI : Integrable f (todaFullMeasure p) := todaFullDensity_integrable hn ht
  have hM : (todaFullMeasure p).restrict (C ×ˢ (univ : Set ℝ)) =
      (volume.restrict (Icc (fun _ : Fin p => 0) (fun _ => B))).prod ν := by
    unfold todaFullMeasure
    rw [← Measure.prod_restrict, Measure.restrict_univ, todaNodeMeasure_eq_restrict,
      Measure.restrict_restrict measurableSet_Iic]
    congr 2
    ext s
    aesop
  have hCenter : (∫ z in C ×ˢ (univ : Set ℝ), f z ∂todaFullMeasure p) =
      todaCentralMass p n B t := by
    have hI' := hI.restrict (s := C ×ˢ (univ : Set ℝ))
    rw [hM] at hI'
    change (∫ z, f z ∂((todaFullMeasure p).restrict (C ×ˢ (univ : Set ℝ)))) = _
    rw [hM, integral_prod f hI']
    rfl
  change _ = _ + ∫ z, f z ∂todaTailMeasure p B
  rw [← hCenter, ← show (todaFullMeasure p).restrict (T ×ˢ (univ : Set ℝ)) =
    todaTailMeasure p B from rfl, ← E]
  exact (integral_add_compl (measurableSet_Iic.prod MeasurableSet.univ) hI).symm

/-- The full mass integrated first in Y. Nodes below t contribute zero. -/
theorem todaFullMass_eq_iterated {p n : ℕ} (hn : 2 < n) {t : ℝ} (ht : 0 ≤ t) :
    todaFullMass p n t = ∫ s in Ici (fun _ : Fin p => t),
      ∫ y in Ioi (0:ℝ), todaTailDensity p n (s,y) t := by
  let D := Ici (fun _ : Fin p => t)
  let C := Ici (fun _ : Fin p => (0:ℝ))
  let F (s : Fin p → ℝ) := ∫ y in Ioi (0:ℝ), todaTailDensity p n (s,y) t
  have hDC : D ⊆ C := fun _ h i => ht.trans (h i)
  have hz : ∀ s ∈ C \ D, F s = 0 := by
    intro s hs
    have H : ∃ i, s i < t := by
      by_contra! h
      exact hs.2 h
    obtain ⟨i,hi⟩ := H
    have Hzero (y : ℝ) : todaTailDensity p n (s,y) t = 0 := by
      unfold todaTailDensity
      have hh : todaTailFactor n y (s i) t = 0 := by
        unfold todaTailFactor todaTailPower
        rw [max_eq_left (sub_nonpos.mpr hi.le), zero_pow (show n ≠ 0 by omega), zero_mul]
      have Hprod : (∏ j : Fin p, todaTailFactor n y (s j) t) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) hh
      rw [Hprod, mul_zero]
    simp [F, Hzero]
  unfold todaFullMass
  rw [show todaFullMeasure p = (todaNodeMeasure p).prod (volume.restrict (Ioi 0)) from rfl,
    integral_prod _ (todaFullDensity_integrable hn ht), todaNodeMeasure_eq_restrict]
  change (∫ s in C, F s) = (∫ s in D, F s)
  exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ici hDC hz

/-- Fubini and coordinate translation on the full domain. No positivity
of the gamma integral is used. -/
theorem todaFullMass_eq_shifted {p n : ℕ} (hn : 2 < n) {t : ℝ} (ht : 0 ≤ t) :
    todaFullMass p n t = todaCentralScale p n t *
      ∫ u in Ici (fun _ : Fin p => (0:ℝ)), inverseMomentCubeDensity (Real.pi*Real.exp (4*t)) n u := by
  let D := Ici (fun _ : Fin p => t)
  let U := Ici (fun _ : Fin p => (0:ℝ))
  let F (s : Fin p → ℝ) := ∫ y in Ioi (0:ℝ), todaTailDensity p n (s,y) t
  let e := MeasurableEquiv.addRight (fun _ : Fin p => t)
  have he : MeasurePreserving e volume volume := ⟨e.measurable, map_add_right_eq_self volume _⟩
  have hpre : e ⁻¹' D = U := by
    ext u
    change (∀ i, t ≤ u i+t) ↔ (∀ i, 0 ≤ u i)
    simp
  have htr := he.restrict_preimage (s := D) measurableSet_Ici
  rw [hpre] at htr
  rw [todaFullMass_eq_iterated hn ht]
  change (∫ s in D, F s) = _
  rw [← htr.integral_comp' F, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ici fun u hu => todaDensity_integrate_gamma_shift u hu t

#print axioms todaFullMass_eq_iterated
#print axioms todaFullMass_eq_central_add_tail
#print axioms todaFullMass_eq_shifted
end Nuttall.LimitTwo
