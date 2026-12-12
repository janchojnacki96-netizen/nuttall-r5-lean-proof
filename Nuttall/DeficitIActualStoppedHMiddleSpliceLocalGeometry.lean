import Nuttall.DeficitIActualStoppedMiddleRailOrdinaryContinuity
import Nuttall.DeficitICauchyActualMiddlePhysicalDisplacement
import Nuttall.DeficitICauchyActualStoppedHLowerSeam
import Nuttall.DeficitICauchyActualStoppedHUpperSeam

namespace Nuttall.DeficitI
open Complex Set Filter LensCommonCollar LensHorizontalOverlap LensPhysicalOrientation
open scoped Topology
noncomputable section

set_option maxHeartbeats 2800000 in
/-- Literal middle/endpoint-splice local guard for the same stopped
H. The two splice inputs are the exact old-chart models, not a
new hypothesis of ordinary H continuity. The interior sign follows
from the actual signed rail displacement on the same closed band. -/
theorem actual_stopped_H_middle_and_splice_local_geometry
    (E : Bool→CauchyLensEndpointAssemblyData) (Q : Scales) (F F₁ F₂ Z₁ : Bool→ℂ→ℂ)
    (DL : Chart Q (E false).chart.tip (F false) (F₁ false) (F₂ false)
      (E false).chart.Z (Z₁ false) (-1))
    (DU : Chart Q (E true).chart.tip (F true) (F₁ true) (F₂ true)
      (E true).chart.Z (Z₁ true) 1)
    (n p : ℕ) (a b u h R lam d ε : ℝ) {ρ : ℝ} (χ : ℝ→ℝ) (c : Fin p→ℂ) (ell : ℂ)
    (hA : (E true).chart.tip.im=b) (hB : (E false).chart.tip.im= -b) (hDepth : Q.V*Q.S≤b)
    (hχL : ∀ t∈Icc Q.t₀ Q.t₁,
      graphPoint χ (((E false).chart.Z (-(t:ℂ))).im)=(E false).chart.Z (-(t:ℂ)))
    (hχU : ∀ t∈Icc Q.t₀ Q.t₁,
      graphPoint χ (((E true).chart.Z (-(t:ℂ))).im)=(E true).chart.Z (-(t:ℂ)))
    (hχ : ContinuousOn χ (Icc (-b) b))
    (hρ : ρ∈Ioc 0 Q.ρmax) (hSmall : 2*Q.c₁≤Q.C₁)
    (hTiny : Q.V*(2*(Q.C₁*ρ))<Q.my*Q.t₀)
    (hOffset : Q.V*(Q.c₁*ρ)+Q.V*((Q.V*(Q.c₁*ρ))/Q.my)≤Q.η) :
    let w := d8AxisFixedWidth Q
    let yRefL := ((E false).chart.Z (-(Q.t₀:ℂ))).im
    let yRefU := ((d8ConjugateChartFn (E true).chart.Z) (-(Q.t₀:ℂ))).im
    let yL := d8ActualStoppedLensSeam E Q false
    let yU := d8ActualStoppedLensSeam E Q true
    let g := d8ActualStoppedLensMiddleAbscissa E Q ρ χ
    let H := d8ActualStoppedH E Q F n p a b u h R lam d ε ρ χ c ell
    (Icc yL yU ⊆ Ioo (-b) b) →
    ∀ y∈Icc yL yU,
      ContinuousAt (g false) y ∧ ContinuousAt (g true) y ∧ ContinuousAt χ y ∧
      ((y∈Ioo yL yU ∧ (∀ᶠ t in 𝓝 y, g false t < χ t ∧ χ t < g true t)) ∨
        (∀ᶠ t in 𝓝 y, ∃ l r : ℝ, l<0 ∧ 0<r ∧ g false t=χ t+l ∧ g true t=χ t+r ∧
          ∀ e : ℝ, e≠l → e≠0 → e≠r → let z := shiftedPoint χ t e
            (∀ tip : Bool, (E tip).ρ≤‖z-(E tip).chart.tip‖) →
            H z=d8ActualMellinLipRawRow n p a b u h R lam d ε χ c ell
              (openedGraphLipRegion (g false) (g true) χ z) z)) := by
  intro w yRefL yRefU yL yU g H hBand y hy
  have hData := d8ActualFixedWindow_middleData (ρ:=ρ) DU DL hA hB hDepth χ false
  have hCentral : yRefL+4*w< -(yRefU+4*w) := hData.middle_order
  have hCentral' : yRefL+4*w< -yRefU-4*w := by linarith only [hCentral]
  have hOrder : yL<yU := by
    change yRefL+w < -yRefU-w
    have hw : 0<w := (d8AxisFixedWidth_admissible Q).1
    linarith only [hCentral',hw]
  have hCχ (t : ℝ) (ht : t∈Icc yL yU) : ContinuousAt χ t := by
    have ht' := hBand ht
    exact (hχ t ⟨ht'.1.le,ht'.2.le⟩).continuousAt (Icc_mem_nhds ht'.1 ht'.2)
  refine ⟨actual_stopped_middle_rail_continuousAt E Q DL DU hρ false hχL hχU hy (hCχ y hy) hCentral,
    actual_stopped_middle_rail_continuousAt E Q DL DU hρ true hχL hχU hy (hCχ y hy) hCentral,
    hCχ y hy,?_⟩
  by_cases hl : y=yL
  · apply Or.inr
    rw [hl]
    exact d8ActualStoppedH_lowerSeam_matches_raw_even_when_switches E Q F F₁ F₂ Z₁ χ DL hχL
      hρ hSmall hTiny hOffset hOrder n p a b u h R lam d ε c ell
  by_cases hu : y=yU
  · apply Or.inr
    rw [hu]
    exact d8ActualStoppedH_upperSeam_matches_raw_even_when_switches E Q F F₁ F₂ Z₁ χ DU hχU
      hρ hSmall hTiny hOffset hCentral' hOrder n p a b u h R lam d ε c ell
  have hy' : y∈Ioo yL yU := ⟨lt_of_le_of_ne hy.1 (Ne.symm hl),lt_of_le_of_ne hy.2 hu⟩
  refine Or.inl ⟨hy',?_⟩
  filter_upwards [Ioo_mem_nhds hy'.1 hy'.2] with t ht
  have ht' : t∈Icc (yRefL+w) (-(yRefU+w)) := by
    have h₁ : yRefL+w<t := ht.1
    have h₂ : t< -yRefU-w := ht.2
    exact ⟨h₁.le,by linarith only [h₂]⟩
  have hLo := (d8ActualFixedWindow_middle_signed_and_absolute_displacement DU DL hA hB
    hDepth hχL hχU hρ false t ht').1.1
  have hHi := (d8ActualFixedWindow_middle_signed_and_absolute_displacement DU DL hA hB
    hDepth hχL hχU hρ true t ht').1.1
  have hM : 0<Q.M := by unfold Scales.M; positivity [Q.U_pos,Q.μ_pos]
  have hPos : 0<(min (Q.c₁/Q.M) 1)*ρ :=
    mul_pos (lt_min (div_pos Q.c₁_pos hM) zero_lt_one) hρ.1
  change (min (Q.c₁/Q.M) 1)*ρ ≤ sideSign false*(g false t-χ t) at hLo
  change (min (Q.c₁/Q.M) 1)*ρ ≤ sideSign true*(g true t-χ t) at hHi
  have hsL : (min (Q.c₁/Q.M) 1)*ρ ≤ -(g false t-χ t) := by
    simpa only [sideSign,Bool.false_eq_true,if_false,neg_one_mul] using hLo
  have hsR : (min (Q.c₁/Q.M) 1)*ρ ≤ g true t-χ t := by
    simpa only [sideSign,if_true,one_mul] using hHi
  constructor <;> linarith only [hPos,hsL,hsR]

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_stopped_H_middle_and_splice_local_geometry
