import Nuttall.PhiOscillationAngularSymmetry

namespace Nuttall

open Complex MeasureTheory Set
open scoped ComplexConjugate

/-- The two symmetric saddle windows are removed from the full angular
interval, leaving the integration domain for the complementary error. -/
theorem phiOscillationCoefficient_two_windows (k : ℕ) (y : ℝ) {ρ θ δ : ℝ}
    (hρ : 0 < ρ) (hsep : δ < θ) (hinside : θ+δ ≤ Real.pi) (hδ : 0 ≤ δ) :
    let f (v : ℝ) := phiOscillationIntegrand (y:ℂ) (circleMap 0 ρ v) / (circleMap 0 ρ v)^k
    let K := Icc (-Real.pi) Real.pi \ (Icc (θ-δ) (θ+δ) ∪ Icc (-(θ+δ)) (-(θ-δ)))
    phiOscillationCoefficient k (y:ℂ) =
      (2*(Real.pi:ℂ))⁻¹ * (2*((∫ v in θ-δ..θ+δ, f v).re:ℂ) + ∫ v in K, f v) := by
  let f (v : ℝ) := phiOscillationIntegrand (y:ℂ) (circleMap 0 ρ v) / (circleMap 0 ρ v)^k
  let P := Icc (-Real.pi) Real.pi
  let U := Icc (θ-δ) (θ+δ)
  let L := Icc (-(θ+δ)) (-(θ-δ))
  change phiOscillationCoefficient k (y:ℂ) =
    (2*(Real.pi:ℂ))⁻¹ * (2*((∫ v in θ-δ..θ+δ, f v).re:ℂ) + ∫ v in P \ (U ∪ L), f v)
  have hcont : Continuous f := by
    unfold f phiOscillationIntegrand
    exact (by fun_prop : Continuous _).div (by fun_prop)
      (fun x => pow_ne_zero _ (circleMap_ne_center hρ.ne'))
  have hUL : Disjoint U L := by
    refine Set.disjoint_left.mpr ?_
    intro x hxU hxL
    change x ∈ Icc (θ-δ) (θ+δ) at hxU
    change x ∈ Icc (-(θ+δ)) (-(θ-δ)) at hxL
    linarith [hxU.1,hxL.2]
  have hsub : U ∪ L ⊆ P := by
    apply union_subset
    · apply Icc_subset_Icc (by linarith [Real.pi_pos]) hinside
    · apply Icc_subset_Icc (by linarith) (by linarith [Real.pi_pos])
  have hsplit := setIntegral_sdiff (μ := volume) (f := f)
    (measurableSet_Icc.union measurableSet_Icc) hcont.integrableOn_Icc hsub
  have hUL' := setIntegral_union (μ := volume) (f := f) hUL measurableSet_Icc
    hcont.integrableOn_Icc hcont.integrableOn_Icc
  have hset {l u : ℝ} (h : l ≤ u) :
      (∫ x in Icc l u, f x) = ∫ x in l..u, f x := by
    rw [intervalIntegral.integral_of_le h, setIntegral_congr_set Ioc_ae_eq_Icc]
  have hsymmetric : (∫ v in L, f v) = conj (∫ v in θ-δ..θ+δ, f v) := by
    rw [hset (by linarith : -(θ+δ) ≤ -(θ-δ))]
    exact phiOscillation_angular_window_conj k y ρ (θ-δ) (θ+δ)
  have hI : (∫ v in U, f v) + (∫ v in L, f v) =
      2*((∫ v in θ-δ..θ+δ, f v).re:ℂ) := by
    rw [hsymmetric, hset (by linarith : θ-δ ≤ θ+δ)]
    simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat] using
      Complex.add_conj (∫ v in θ-δ..θ+δ, f v)
  rw [phiOscillationCoefficient_eq_shifted_angularIntegral k (y:ℂ) hρ (-Real.pi),
    show -Real.pi+2*Real.pi = Real.pi by ring, ← hset (by linarith [Real.pi_pos])]
  change _ * (∫ v in P, f v) = _
  rw [hsplit, hUL', hI]
  congr 1
  abel

#print axioms phiOscillationCoefficient_two_windows

end Nuttall
