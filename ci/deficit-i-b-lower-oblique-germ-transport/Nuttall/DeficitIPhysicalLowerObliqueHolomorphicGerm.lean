import Nuttall.DeficitIPhysicalLowerObliqueHPointwiseReflection
import Nuttall.DeficitIPhysicalUpperObliqueLensLabels
import Nuttall.DeficitIAnalyticConjReflection

namespace Nuttall.DeficitI

open Complex Filter Set Metric TruncatedDeformation HomogeneousRow CurvedRoot
open LowerEndpointGraph PhysicalPhaseAdapter OuterLog Airy Airy.Saddle
open scoped ComplexConjugate Topology Matrix
noncomputable section

private theorem analyticAt_oblique_reflected
    {F : ℂ → ℂ} {l₀ : ℂ} (hF : AnalyticAt ℂ F l₀) :
    AnalyticAt ℂ (fun l => conj (F (conj l))) (conj l₀) := by
  obtain ⟨r,hr,ha⟩ := Metric.eventually_nhds_iff_ball.mp hF.eventually_analyticAt
  have hAn : AnalyticOnNhd ℂ F (ball l₀ r) := fun l hl => ha l hl
  apply analyticOnNhd_conj_reflected isOpen_ball hAn
  change conj (conj l₀) ∈ ball l₀ r
  simpa only [Complex.conj_conj] using mem_ball_self hr

/- Transfer of the literal regular oblique germ under the manuscript
reflection. The lower chart in this statement is the reflection of
the same upper inverse; the separately verified canonical inverse
identification permits replacing it by the actual canonical lower
certificate locally. The two restored lower trace labels are exactly
the upper labels evaluated at the reflected model point. -/
set_option maxHeartbeats 1800000 in
theorem physical_lower_oblique_H_holomorphic_germ_of_upper
    {n q : ℕ} {a b u h R lam eps τ d : ℝ} {χ : ℝ → ℝ}
    (hu : 0 < u) (hb : 0 < b) (hχ : ContinuousOn χ (Icc (-b) b))
    (hends : χ (-b) = a ∧ χ b = a)
    (hRight : ∀ y ∈ Ioo (-b) b, a < χ y)
    (hEven : ∀ y ∈ Icc (-b) b, χ (-y) = χ y)
    (hχd : ∀ y ∈ Ioo (-b) b, DifferentiableAt ℝ χ y)
    (hd : 0 < d) (p : ℤ) (hq : (q:ℝ)*lam = (p:ℝ))
    (c : Fin n → ℂ) (upper : Bool) {l₀ : ℂ} (Zu : ℂ → ℂ)
    (Pu : Bool → ℂ → Mat)
    (hGuard : ∀ᶠ l in 𝓝 l₀, Zu l ∉ curvedCut b χ ∧ (Zu l).im ≠ 0 ∧ 128 ≤ d*(Zu l).re)
    (hdet : ∀ᶠ l in 𝓝 l₀, ∀ side : Bool, (Pu side l).det ≠ 0) :
    let Zl := fun l : ℂ => conj (Zu (conj l))
    let G := fun z => localG u h R lam eps z (rootSheet a u z (curvedRoot a b χ z))
    let Φ := fun z => phaseWithRoot a u h R lam eps z (curvedRoot a b χ z)
    let f := fun z => Complex.exp (weightLog d z)
    let ell := upperVerticalGConstant a u h R lam eps
    let YU := physicalHomogeneousY (fun j => conj (c j)) a b χ q τ d
    let YL := physicalHomogeneousY c a b χ q τ d
    let Su := fun l => Matrix.replicateRow (Fin 1)
      (physicalYUSRow (physicalUpperDiskLensRegion l) q ell (G (Zu l)) (f (Zu l))
        (Φ (Zu l)) (YU (Zu l) 0) (YU (Zu l) 1))
    let Sl := fun l => Matrix.replicateRow (Fin 1)
      (physicalYUSRow (physicalLowerDiskLensRegion l) q ell (G (Zl l)) (f (Zl l))
        (Φ (Zl l)) (YL (Zl l) 0) (YL (Zl l) 1))
    let Pl := fun side l => d7Reflection false (Pu side (conj l))
    (∃ HU : ℂ → Matrix (Fin 1) (Fin 2) ℂ,
      (∀ i j, AnalyticAt ℂ (fun l => HU l i j) l₀) ∧
      ∀ᶠ l in 𝓝 l₀, ∀ side : Bool, physicalUpperObliqueOpenSide upper side l →
        HU l = Su l*(Pu side l)⁻¹) →
    ∃ HL : ℂ → Matrix (Fin 1) (Fin 2) ℂ,
      (∀ i j, AnalyticAt ℂ (fun l => HL l i j) (conj l₀)) ∧
      ∀ᶠ l in 𝓝 (conj l₀), ∀ side : Bool, physicalUpperObliqueOpenSide upper side (conj l) →
        HL l = Sl l*(Pl side l)⁻¹ := by
  intro Zl G Φ f ell YU YL Su Sl Pl hU
  obtain ⟨HU,hHU,hAgree⟩ := hU
  let k := (-1:ℂ)^p
  let HL := fun l : ℂ => k • (HU (conj l)).map conj
  refine ⟨HL,?_,?_⟩
  · intro i j
    change AnalyticAt ℂ (fun l => k * conj (HU (conj l) i j)) (conj l₀)
    exact analyticAt_const.mul (analyticAt_oblique_reflected (hHU i j))
  · have hTc : Tendsto (conj : ℂ → ℂ) (𝓝 (conj l₀)) (𝓝 l₀) := by
      simpa only [Complex.conj_conj] using
        (Complex.continuous_conj.continuousAt :
          ContinuousAt (conj : ℂ → ℂ) (conj l₀)).tendsto
    filter_upwards [hTc.eventually hGuard,hTc.eventually hdet,hTc.eventually hAgree]
      with l hGuardl hDetl hAgreel
    change Zu (conj l) ∉ curvedCut b χ ∧ (Zu (conj l)).im ≠ 0 ∧
      128 ≤ d*(Zu (conj l)).re at hGuardl
    change (∀ side : Bool, (Pu side (conj l)).det ≠ 0) at hDetl
    change (∀ side : Bool, physicalUpperObliqueOpenSide upper side (conj l) →
      HU (conj l) = Su (conj l)*(Pu side (conj l))⁻¹) at hAgreel
    intro side hs
    have hP : Sl l*(Pl side l)⁻¹ = k • ((Su (conj l)*(Pu side (conj l))⁻¹).map conj) := by
      have hZ : Zl (conj (conj l)) = conj (Zu (conj l)) := by
        change conj (Zu (conj (conj (conj l)))) = conj (Zu (conj l))
        rw [Complex.conj_conj]
      have H := physical_lower_oblique_H_pointwise_reflection
        (h := h) (R := R) (eps := eps) (τ := τ) hu hb hχ hends hRight hEven hχd
        hd p hq c hZ hGuardl.1 hGuardl.2.1 hGuardl.2.2 _ (hDetl side)
      change Sl (conj (conj l))*(d7Reflection false (Pu side (conj l)))⁻¹ =
        k • ((Su (conj l)*(Pu side (conj l))⁻¹).map conj) at H
      rw [Complex.conj_conj] at H
      exact H
    change k • ((HU (conj l)).map conj) = Sl l*(Pl side l)⁻¹
    rw [hAgreel side hs, hP]

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.physical_lower_oblique_H_holomorphic_germ_of_upper
