import Nuttall.PhiFormalBivariateAxisEmbedding
import Nuttall.PhiGeneralJetSubstitution

namespace Nuttall

open scoped PowerSeries BigOperators
open PowerSeries Finsupp MvPowerSeries.WithPiTopology

attribute [local instance] DiscreteTopology.instContinuousSMul

noncomputable section

abbrev PhiRectangleSeries := MvPowerSeries (Fin 2) ℝ

/-- Axis 0 and axis 1 act separately, including the two gauges. -/
theorem phiFormal_coeff_gauged_axis_power (s g : ℝ⟦X⟧) (d : Fin 2 →₀ ℕ) (i j : ℕ) :
    let a : Fin 2 → PhiRectangleSeries := fun k => s.subst (MvPowerSeries.X k)
    MvPowerSeries.coeff (phiFormalExponentPair i j)
      ((g.subst (MvPowerSeries.X (0:Fin 2)) * g.subst (MvPowerSeries.X (1:Fin 2))) *
        (d.prod fun k n => (a k)^n)) =
      PowerSeries.coeff i (g*s^(d 0)) * PowerSeries.coeff j (g*s^(d 1)) := by
  intro a
  have E : (d.prod fun k n => (a k)^n) = (a 0)^(d 0)*(a 1)^(d 1) := by
    conv_lhs => rw [← phiFormalExponentPair_eta d]
    rw [phiFormalExponentPair,Finsupp.prod_add_index' (fun k => pow_zero (a k))
      (fun k m n => pow_add (a k) m n)]
    simp only [Finsupp.prod_single_index, pow_zero]
  rw [E]
  change MvPowerSeries.coeff (phiFormalExponentPair i j)
    ((g.subst (MvPowerSeries.X (0:Fin 2)) * g.subst (MvPowerSeries.X (1:Fin 2))) *
     ((s.subst (MvPowerSeries.X (0:Fin 2)))^(d 0)*(s.subst (MvPowerSeries.X (1:Fin 2)))^(d 1))) = _
  rw [mul_mul_mul_comm, ← phiFormal_axis_gauged_power, ← phiFormal_axis_gauged_power,
    phiFormal_coeff_axis_embeddings,phiFormalExponentPair_zero,phiFormalExponentPair_one]

theorem phiFormal_coeff_gauged_power_eq_zero (s g : ℝ⟦X⟧) (hs : s.constantCoeff=0)
    {i a : ℕ} (h : i<a) : PowerSeries.coeff i (g*s^a) = 0 := by
  obtain ⟨t,ht⟩ := PowerSeries.X_dvd_iff.mpr hs
  rw [ht,mul_pow,← mul_assoc,mul_comm g, mul_assoc, PowerSeries.coeff_X_pow_mul',
    ite_eq_right (not_le_of_gt h)]

set_option maxHeartbeats 1500000 in
/-- The gauged bivariate coefficient is a finite rectangular convolution,
without a common-leaf or infinite-series assumption. -/
theorem phiFormal_coeff_gauged_rectangle (F : PhiRectangleSeries) (s g : ℝ⟦X⟧)
    (hs : s.constantCoeff=0) {i j p : ℕ} (hi : i<p) (hj : j<p) :
    let a : Fin 2 → PhiRectangleSeries := fun k => s.subst (MvPowerSeries.X k)
    MvPowerSeries.coeff (phiFormalExponentPair i j)
      ((g.subst (MvPowerSeries.X (0:Fin 2)) * g.subst (MvPowerSeries.X (1:Fin 2))) *
        F.subst a) =
      ∑ u ∈ Finset.range p, ∑ v ∈ Finset.range p,
        MvPowerSeries.coeff (phiFormalExponentPair u v) F *
          (PowerSeries.coeff i (g*s^u) * PowerSeries.coeff j (g*s^v)) := by
  intro a
  let G : PhiRectangleSeries := g.subst (MvPowerSeries.X (0:Fin 2)) * g.subst (MvPowerSeries.X (1:Fin 2))
  let e := phiFormalExponentPair i j
  have ha : MvPowerSeries.HasSubst a := MvPowerSeries.hasSubst_of_constantCoeff_zero (by
    intro k
    simp [a,PowerSeries.constantCoeff_subst_of_constantCoeff_zero,hs])
  have heval :
      MvPowerSeries.coeff e (G * F.subst a) =
        finsum (fun d : Fin 2 →₀ ℕ =>
          MvPowerSeries.coeff d F * MvPowerSeries.coeff e (G * (d.prod fun k n => (a k)^n))) := by
    letI : UniformSpace ℝ := ⊥
    letI : DiscreteUniformity ℝ := ⟨rfl⟩
    have H := ((MvPowerSeries.hasSum_aeval ha.hasEval F).mul_left G).map
      (MvPowerSeries.coeff e) (continuous_coeff ℝ e)
    have hG (c : ℝ) (P : PhiRectangleSeries) :
        MvPowerSeries.coeff e (G*(c • P)) = c*MvPowerSeries.coeff e (G*P) := by
      rw [MvPowerSeries.smul_eq_C_mul,mul_left_comm G,MvPowerSeries.coeff_C_mul]
    have hS : MvPowerSeries.aeval ha.hasEval F = F.subst a := by
      rw [← MvPowerSeries.substAlgHom_eq_aeval ha, MvPowerSeries.substAlgHom_apply ha]
    change HasSum
      (fun d : Fin 2 →₀ ℕ =>
        MvPowerSeries.coeff e (G * (MvPowerSeries.coeff d F • (d.prod fun k n => (a k)^n))))
      (MvPowerSeries.coeff e (G * MvPowerSeries.aeval ha.hasEval F)) at H
    have H' : HasSum
        (fun d : Fin 2 →₀ ℕ =>
          MvPowerSeries.coeff d F * MvPowerSeries.coeff e (G*(d.prod fun k n => (a k)^n)))
        (MvPowerSeries.coeff e (G*F.subst a)) := by
      simpa only [hG,hS] using H
    exact H'.tsum_eq.symm.trans (tsum_eq_finsum H'.summable.hasFiniteSupport_of_discreteTopology)
  let B : (ℕ × ℕ) ↪ (Fin 2 →₀ ℕ) := ⟨fun d => phiFormalExponentPair d.1 d.2,
    fun u v h => Prod.ext
      (by simpa using congrArg (fun w : Fin 2 →₀ ℕ => w 0) h)
      (by simpa using congrArg (fun w : Fin 2 →₀ ℕ => w 1) h)⟩
  let R := (Finset.range p ×ˢ Finset.range p).map B
  change MvPowerSeries.coeff e (G * F.subst a) = _
  rw [heval, finsum_eq_sum_of_support_subset _ (s:=R)]
  · rw [Finset.sum_map, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro u hu
    apply Finset.sum_congr rfl
    intro v hv
    change MvPowerSeries.coeff (phiFormalExponentPair u v) F *
      MvPowerSeries.coeff e (G * ((phiFormalExponentPair u v).prod fun k n => (a k)^n)) = _
    have K := phiFormal_coeff_gauged_axis_power s g (phiFormalExponentPair u v) i j
    change MvPowerSeries.coeff e (G * ((phiFormalExponentPair u v).prod fun k n => (a k)^n)) =
      PowerSeries.coeff i (g*s^(phiFormalExponentPair u v 0)) *
        PowerSeries.coeff j (g*s^(phiFormalExponentPair u v 1)) at K
    rw [K,phiFormalExponentPair_zero,phiFormalExponentPair_one]
  · intro d hd
    by_contra hn
    have H : ¬ (d 0<p ∧ d 1<p) := by
      intro hd'
      apply hn
      exact Finset.mem_map.mpr ⟨(d 0,d 1),by simpa using hd',phiFormalExponentPair_eta d⟩
    have K := phiFormal_coeff_gauged_axis_power s g d i j
    change MvPowerSeries.coeff d F * MvPowerSeries.coeff e (G*(d.prod fun k n => (a k)^n)) ≠ 0 at hd
    change MvPowerSeries.coeff e (G*(d.prod fun k n => (a k)^n)) =
      PowerSeries.coeff i (g*s^(d 0)) * PowerSeries.coeff j (g*s^(d 1)) at K
    rw [K] at hd
    by_cases h0 : d 0 < p
    · have h1 : j < d 1 := by omega
      exact hd (by rw [phiFormal_coeff_gauged_power_eq_zero s g hs h1,mul_zero,mul_zero])
    · have h0' : i < d 0 := by omega
      exact hd (by rw [phiFormal_coeff_gauged_power_eq_zero s g hs h0',zero_mul,mul_zero])

#print axioms phiFormal_coeff_gauged_rectangle

end
end Nuttall
