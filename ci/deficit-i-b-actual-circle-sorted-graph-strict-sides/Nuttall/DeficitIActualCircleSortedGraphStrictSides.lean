import Nuttall.DeficitIActualStoppedHCircleFullOrdinaryBanks

namespace Nuttall.DeficitI
open Complex Set Filter Metric TruncatedDeformation LensCommonCollar LensHorizontalOverlap
open CurvedRoot PhysicalPhaseAdapter Airy Airy.Saddle LensPhysicalOrientation LensEndpointAngles
open scoped Matrix Topology ComplexConjugate Matrix.Norms.Operator
noncomputable section

/-- The ordinary inside/outside disk neighborhoods of a genuine
nonhorizontal circle row are the two strict neighboring height
faces. At its left/right rows the sign is opposite. The physical
radius, center, and the sorted graph X are unchanged. -/
theorem actual_circle_sorted_graph_strict_sides
    (E : Bool → CauchyLensEndpointAssemblyData) (tip : Bool)
    (X : ℝ → ℝ) {w : ℂ} (hρ : 0 < (E tip).ρ)
    (hX : ContinuousAt X w.im) (hW : w.re = X w.im) :
    let A := (E tip).chart.tip
    let ρ := (E tip).ρ
    ‖w-A‖ = ρ →
    w.im ≠ A.im-ρ → w.im ≠ A.im+ρ →
    (∀ᶠ y : ℝ in 𝓝 w.im, ‖cartPoint (X y) y-A‖=ρ) →
    ∀ᶠ z : ℂ in 𝓝 w,
      (‖z-A‖<ρ ↔ if A.re<w.re then z.re<X z.im else X z.im<z.re) ∧
      (ρ<‖z-A‖ ↔ if A.re<w.re then X z.im<z.re else z.re<X z.im) := by
  intro A ρ hw hLo hHi hSphere
  have hρ' : 0 < ρ := hρ
  have hC : w.re ≠ A.re := by
    intro he
    have hs := congrArg (fun r : ℝ => r^2) hw
    rw [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,he,sub_self,zero_mul,zero_add] at hs
    have hProd : ((w.im-A.im)+ρ)*((w.im-A.im)-ρ)=0 := by nlinarith only [hs]
    rcases mul_eq_zero.mp hProd with hm|hp
    · exact hLo (by linarith only [hm])
    · exact hHi (by linarith only [hp])
  let B := fun z : ℂ => z.re+X z.im-2*A.re
  have hB : ContinuousAt B w :=
    (Complex.continuous_re.continuousAt.add
      (show ContinuousAt (X ∘ Complex.im) w from hX.comp Complex.continuous_im.continuousAt)).sub
        continuousAt_const
  have hB0 : B w = 2*(w.re-A.re) := by dsimp only [B]; rw [←hW]; ring
  have hS : ∀ᶠ z : ℂ in 𝓝 w, ‖cartPoint (X z.im) z.im-A‖=ρ :=
    Complex.continuous_im.continuousAt.tendsto.eventually hSphere
  have hFact (z : ℂ) (hz : ‖cartPoint (X z.im) z.im-A‖=ρ) :
      ‖z-A‖^2-ρ^2=(z.re-X z.im)*B z := by
    have h := congrArg (fun r : ℝ => r^2) hz
    rw [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,cartPoint_re,cartPoint_im] at h
    rw [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
    dsimp only [B]
    nlinarith only [h]
  by_cases hc : A.re < w.re
  · have hp : 0<B w := by rw [hB0]; linarith
    have hpE : ∀ᶠ z : ℂ in 𝓝 w, 0<B z := hB.eventually (Ioi_mem_nhds hp)
    filter_upwards [hS,hpE] with z hz hb
    have he : (0:ℝ)*B z = 0 := zero_mul _
    simp only [if_pos hc]
    constructor
    · rw [←sq_lt_sq₀ (norm_nonneg _) hρ'.le,←sub_neg,hFact z hz,←he,mul_lt_mul_iff_right₀ hb,sub_neg]
    · rw [←sq_lt_sq₀ hρ'.le (norm_nonneg _),←sub_pos,hFact z hz,←he,mul_lt_mul_iff_right₀ hb,sub_pos]
  · have hn : B w<0 := by
      rw [hB0]
      have hl : w.re < A.re := lt_of_le_of_ne (le_of_not_gt hc) hC
      linarith
    have hnE : ∀ᶠ z : ℂ in 𝓝 w, B z<0 := hB.eventually (Iio_mem_nhds hn)
    filter_upwards [hS,hnE] with z hz hb
    have he : (0:ℝ)*B z = 0 := zero_mul _
    simp only [if_neg hc]
    constructor
    · rw [←sq_lt_sq₀ (norm_nonneg _) hρ'.le,←sub_neg,hFact z hz,←he,mul_lt_mul_right_of_neg hb,sub_pos]
    · rw [←sq_lt_sq₀ hρ'.le (norm_nonneg _),←sub_pos,hFact z hz,←he,mul_lt_mul_right_of_neg hb,sub_neg]


/-- Route the actual stopped H inner/outer circle bank receipts to
the two ordinary sorted face filters.  The row values are exactly
the supplied ordinary circle values, exchanged at the left branch. -/
theorem actual_stopped_H_circle_ordinary_banks_on_sorted_graph
    (E : Bool → CauchyLensEndpointAssemblyData) (Q : LensCommonCollar.Scales)
    (F : Bool → ℂ → ℂ) (q p : ℕ) (a b u h R lam d ε ρ₀ : ℝ)
    (χ : ℝ → ℝ) (c : Fin p → ℂ) (ell : ℂ) (tip : Bool) (k : Fin 2)
    (X : ℝ → ℝ) {w : ℂ} (hρ : 0 < (E tip).ρ)
    (hX : ContinuousAt X w.im) (hW : w.re = X w.im) :
    let A := (E tip).chart.tip
    let ρ := (E tip).ρ
    let H := fun z => (d8ActualStoppedH E Q F q p a b u h R lam d ε ρ₀ χ c ell z).ofLp k
    ‖w-A‖ = ρ →
    w.im ≠ A.im-ρ → w.im ≠ A.im+ρ →
    (∀ᶠ y : ℝ in 𝓝 w.im, ‖cartPoint (X y) y-A‖=ρ) →
    ∀ inner outer : ℂ,
    Tendsto H (𝓝[{z : ℂ | ‖z-A‖<ρ}] w) (𝓝 inner) →
    Tendsto H (𝓝[{z : ℂ | ρ<‖z-A‖}] w) (𝓝 outer) →
    Tendsto H (𝓝[{z : ℂ | z.re<X z.im}] w) (𝓝 (if A.re<w.re then inner else outer)) ∧
    Tendsto H (𝓝[{z : ℂ | X z.im<z.re}] w) (𝓝 (if A.re<w.re then outer else inner)) := by
  intro A ρ H hw hLo hHi hSphere inner outer hIn hOut
  have hS := actual_circle_sorted_graph_strict_sides E tip X hρ hX hW hw hLo hHi hSphere
  let West := {z : ℂ | z.re<X z.im}
  let East := {z : ℂ | X z.im<z.re}
  let In := {z : ℂ | ‖z-A‖<ρ}
  let Out := {z : ℂ | ρ<‖z-A‖}
  change (∀ᶠ z : ℂ in 𝓝 w,
      (z ∈ In ↔ if A.re<w.re then z∈West else z∈East) ∧
      (z ∈ Out ↔ if A.re<w.re then z∈East else z∈West)) at hS
  have hLe {U V : Set ℂ} (hh : ∀ᶠ z in 𝓝 w, z∈U → z∈V) :
      𝓝[U] w ≤ 𝓝[V] w := by
    refine le_inf nhdsWithin_le_nhds (Filter.le_principal_iff.mpr ?_)
    filter_upwards [hh.filter_mono (nhdsWithin_le_nhds (s:=U)),self_mem_nhdsWithin]
      with z hz hzu using hz hzu
  by_cases hc : A.re<w.re
  · have hWI : 𝓝[West] w ≤ 𝓝[In] w :=
      hLe (hS.mono (fun z hz hWz => hz.1.mpr (by simpa only [if_pos hc] using hWz)))
    have hEO : 𝓝[East] w ≤ 𝓝[Out] w :=
      hLe (hS.mono (fun z hz hEz => hz.2.mpr (by simpa only [if_pos hc] using hEz)))
    simpa only [if_pos hc] using And.intro (hIn.mono_left hWI) (hOut.mono_left hEO)
  · have hWO : 𝓝[West] w ≤ 𝓝[Out] w :=
      hLe (hS.mono (fun z hz hWz => hz.2.mpr (by simpa only [if_neg hc] using hWz)))
    have hEI : 𝓝[East] w ≤ 𝓝[In] w :=
      hLe (hS.mono (fun z hz hEz => hz.1.mpr (by simpa only [if_neg hc] using hEz)))
    simpa only [if_neg hc] using And.intro (hOut.mono_left hWO) (hIn.mono_left hEI)

set_option maxHeartbeats 2000000 in
theorem actual_stopped_H_circle_full_ordinary_sorted_face_banks
    (E : Bool → CauchyLensEndpointAssemblyData) (Q : Scales)
    (F F₁ F₂ Z₁ : Bool → ℂ → ℂ) (n p : ℕ) (a b u h R lam d ε ρ : ℝ)
    (χ : ℝ → ℝ) (c : Fin p → ℂ) (ell : ℂ) (tip : Bool) {v : ℂ}
    (C : Chart Q (E tip).chart.tip (F tip) (F₁ tip) (F₂ tip) (E tip).chart.Z (Z₁ tip) (sideSign tip))
    (hρ₀ : 0 < ρ) (hρ : ∀ i, (E i).ρ = ρ) (hρR : ρ < Q.R)
    (hWidth : ρ < d8AxisFixedWidth Q)
    (hLower : (E false).chart.tip.im ≤ ((E false).chart.Z (-(Q.t₀:ℂ))).im)
    (hUpper : ((E true).chart.Z (-(Q.t₀:ℂ))).im ≤ (E true).chart.tip.im)
    (hOrder : d8ActualStoppedLensSeam E Q false ≤ d8ActualStoppedLensSeam E Q true)
    (hSeparate : 2*ρ < ‖(E tip).chart.tip-(E (!tip)).chart.tip‖)
    (hUC : Q.U < Q.C₁) (hCutρ : Q.C₁*ρ ≤ Q.S)
    (hv : ‖v-(E tip).chart.tip‖=ρ)
    (X : ℝ → ℝ) (hX : ContinuousAt X v.im) (hXv : v.re=X v.im)
    (hLo : v.im≠(E tip).chart.tip.im-ρ) (hHi : v.im≠(E tip).chart.tip.im+ρ)
    (hCircle : ∀ᶠ y : ℝ in 𝓝 v.im, ‖cartPoint (X y) y-(E tip).chart.tip‖=ρ) :
    let φ := fun w : ℂ => LowerEndpointGraph.phaseWithRoot a u h R lam ε w (curvedRoot a b χ w)
    let PU := actualD7UpperCircleValue (n:ℝ) ρ a b d χ (deriv χ) (F true) φ
    let P := if tip then PU else OuterReflection.lowerParametrixReflection PU
    let S := fun z : ℂ => physicalMellinLensRow (endpointCircleLensRegion tip (F tip z))
      n p a b u h R lam d ε χ c ell z
    let N := physicalMellinOuterModelInv a b d χ
    let H := d8ActualStoppedH E Q F n p a b u h R lam d ε ρ χ c ell
    let West := {z : ℂ | z.re < X z.im}
    let East := {z : ℂ | X z.im < z.re}
    let useInner := (E tip).chart.tip.re < v.re
    ContinuousAt S v → ContinuousAt (fun z => (P z)⁻¹) v → ContinuousAt N v →
    ∀ j : Fin 2,
      Tendsto (fun z => (H z).ofLp j) (𝓝[West] v)
        (𝓝 (if useInner then (S v ᵥ* (P v)⁻¹) j else (S v ᵥ* N v) j)) ∧
      Tendsto (fun z => (H z).ofLp j) (𝓝[East] v)
        (𝓝 (if useInner then (S v ᵥ* N v) j else (S v ᵥ* (P v)⁻¹) j)) := by
  intro φ PU P S N H West East useInner hS hP hN j
  have hbanks := actual_stopped_H_circle_full_ordinary_bank_limits E Q F F₁ F₂ Z₁
    n p a b u h R lam d ε ρ χ c ell tip C hρ₀ hρ hρR hWidth hLower hUpper hOrder hSeparate hUC hCutρ
    hv hS hP hN j
  exact actual_stopped_H_circle_ordinary_banks_on_sorted_graph E Q F n p a b u h R lam d ε ρ
    χ c ell tip j X (by simpa only [hρ tip] using hρ₀) hX hXv
    (by simpa only [hρ tip] using hv)
    (by simpa only [hρ tip] using hLo) (by simpa only [hρ tip] using hHi)
    (by simpa only [hρ tip] using hCircle) _ _
    (by simpa only [hρ tip] using hbanks.1) (by simpa only [hρ tip] using hbanks.2)

end
end Nuttall.DeficitI
