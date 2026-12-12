import Nuttall.DeficitICauchyActualStoppedH
import Nuttall.DeficitICauchyPhysicalClosedBandFaceWeightedFlux
import Mathlib.Analysis.SpecialFunctions.Sqrt

namespace Nuttall.DeficitI
open Complex Set Metric LensCommonCollar CurvedRoot Airy Airy.Saddle
open scoped BigOperators Matrix
noncomputable section

set_option maxHeartbeats 2200000 in
/-- Actual circle-cell horizontal band geometry. Strictly away from
both circle tangency heights, the two exact circle arcs are regular
graphs with their correct first and second jets; the corresponding
strip is the literal endpoint disk, not an angular surrogate. -/
theorem actual_endpoint_disk_trimmed_height_band
    (E : Bool→CauchyLensEndpointAssemblyData) (tip : Bool) {a b : ℝ}
    (hab : a<b)
    (hTrim : Icc a b ⊆ Ioo ((E tip).chart.tip.im-(E tip).ρ)
      ((E tip).chart.tip.im+(E tip).ρ)) :
    let C := (E tip).chart.tip
    let ρ := (E tip).ρ
    let r := fun y : ℝ => Real.sqrt (ρ^2-(y-C.im)^2)
    let v := fun y : ℝ => -(y-C.im)/(r y)
    let acc := fun y : ℝ => ((-1:ℝ)*r y- (-(y-C.im))*v y)/(r y)^2
    let x := fun e : Fin 2 => fun y : ℝ => if e=0 then C.re-r y else C.re+r y
    let x₁ := fun e : Fin 2 => fun y : ℝ => if e=0 then -v y else v y
    let x₂ := fun e : Fin 2 => fun y : ℝ => if e=0 then -acc y else acc y
    (∀ e y, y∈Icc a b → HasDerivAt (x e) (x₁ e y) y) ∧
    (∀ e, ContinuousOn (x₁ e) (Icc a b)) ∧
    (∀ e y, y∈Icc a b → HasDerivAt (x₁ e) (x₂ e y) y) ∧
    (∀ y∈Icc a b, StrictMono (fun e => x e y)) ∧
    physicalHorizontalStripFace x a b (0:Fin 1)=
      {z : ℂ | z.im∈Ioo a b ∧ ‖z-C‖<ρ} ∧
    physicalClosedHorizontalStripFace x a b (0:Fin 1)=
      {z : ℂ | z.im∈Icc a b ∧ ‖z-C‖ ≤ ρ} := by
  intro C ρ r v acc x x₁ x₂
  have hρ : 0<ρ := (E tip).ρ_pos
  have hRad (y : ℝ) (hy : y∈Icc a b) : 0<ρ^2-(y-C.im)^2 := by
    have ht := hTrim hy
    nlinarith only [mul_pos (show 0<ρ-(y-C.im) by linarith only [ht.2])
                              (show 0<ρ+(y-C.im) by linarith only [ht.1])]
  have hr (y : ℝ) (hy : y∈Icc a b) : 0<r y := Real.sqrt_pos.mpr (hRad y hy)
  have hJet (y : ℝ) (hy : y∈Icc a b) : HasDerivAt r (v y) y := by
    have hZ : HasDerivAt (fun t : ℝ => t-C.im) 1 y := (hasDerivAt_id y).sub_const _
    have hS : HasDerivAt (fun t : ℝ => ρ^2-(t-C.im)^2) (-(2*(y-C.im))) y := by
      convert ((hZ.pow 2).const_sub (ρ^2)) using 1 <;> ring
    convert hS.sqrt (hRad y hy).ne' using 1
    have hr0 : r y ≠ 0 := (hr y hy).ne'
    change -(y-C.im)/r y = -(2*(y-C.im))/(2*r y)
    field_simp <;> ring
  have hAcc (y : ℝ) (hy : y∈Icc a b) : HasDerivAt v (acc y) y := by
    have hZ : HasDerivAt (fun t : ℝ => -(t-C.im)) (-1) y := ((hasDerivAt_id y).sub_const _).neg
    exact hZ.div (hJet y hy) (hr y hy).ne'
  have hX (e : Fin 2) (y : ℝ) (hy : y∈Icc a b) : HasDerivAt (x e) (x₁ e y) y := by
    by_cases he : e=0
    · simpa only [x,x₁,if_pos he] using (hJet y hy).const_sub C.re
    · simpa only [x,x₁,if_neg he] using (hJet y hy).const_add C.re
  have hX₂ (e : Fin 2) (y : ℝ) (hy : y∈Icc a b) : HasDerivAt (x₁ e) (x₂ e y) y := by
    by_cases he : e=0
    · have hn : HasDerivAt (fun t : ℝ => (0:ℝ)-v t) (-acc y) y := (hAcc y hy).const_sub 0
      simpa only [x₁,x₂,if_pos he,zero_sub] using hn
    · simpa only [x₁,x₂,if_neg he] using hAcc y hy
  have hOrder (y : ℝ) (hy : y∈Icc a b) : StrictMono (fun e => x e y) := by
    intro i j hij
    have hi : i=0 := Fin.ext (by omega)
    have hj : j=1 := Fin.ext (by omega)
    subst i
    subst j
    change C.re-r y<C.re+r y
    linarith only [hr y hy]
  refine ⟨hX,fun e y hy => (hX₂ e y hy).continuousAt.continuousWithinAt,hX₂,hOrder,?_,?_⟩
  · ext z
    change (z.im∈Ioo a b ∧ C.re-r z.im<z.re ∧ z.re<C.re+r z.im) ↔ _
    change _ ↔ (z.im∈Ioo a b ∧ ‖z-C‖<ρ)
    constructor
    · rintro ⟨hy,hl,hh⟩
      have hD := Real.sq_sqrt (hRad z.im (Ioo_subset_Icc_self hy)).le
      have hAbs : |(z-C).re| < r z.im := by
        rw [Complex.sub_re,abs_lt]
        exact ⟨by linarith only [hl],by linarith only [hh]⟩
      have hs : ‖z-C‖^2<ρ^2 := by
        rw [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
        have H := mul_pos (sub_pos.mpr hAbs) (add_pos_of_nonneg_of_pos (abs_nonneg ((z-C).re)) (hr z.im (Ioo_subset_Icc_self hy)))
        change (r z.im)^2=ρ^2-(z.im-C.im)^2 at hD
        have hAbsSq := sq_abs ((z-C).re)
        rw [Complex.sub_re] at H hAbsSq
        nlinarith only [H,hD,hAbsSq]
      exact ⟨hy,lt_of_not_ge (fun h => (not_le_of_gt hs) (pow_le_pow_left₀ hρ.le h 2))⟩
    · rintro ⟨hy,hN⟩
      have hD := Real.sq_sqrt (hRad z.im (Ioo_subset_Icc_self hy)).le
      have hs := pow_lt_pow_left₀ hN (norm_nonneg _) (by decide : 2≠0)
      rw [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im] at hs
      have hAbs : |(z-C).re| < r z.im := by
        by_contra! hn
        have H := mul_nonneg (sub_nonneg.mpr hn) (add_nonneg (abs_nonneg ((z-C).re)) (hr z.im (Ioo_subset_Icc_self hy)).le)
        change (r z.im)^2=ρ^2-(z.im-C.im)^2 at hD
        have hAbsSq := sq_abs ((z-C).re)
        rw [Complex.sub_re] at H hAbsSq
        nlinarith only [H,hD,hs,hAbsSq]
      rw [Complex.sub_re,abs_lt] at hAbs
      exact ⟨hy,by linarith only [hAbs.1],by linarith only [hAbs.2]⟩
  · ext z
    change (z.im∈Icc a b ∧ C.re-r z.im ≤ z.re ∧ z.re ≤ C.re+r z.im) ↔ _
    change _ ↔ (z.im∈Icc a b ∧ ‖z-C‖ ≤ ρ)
    constructor
    · rintro ⟨hy,hl,hh⟩
      have hD := Real.sq_sqrt (hRad z.im hy).le
      have hAbs : |(z-C).re| ≤ r z.im := by
        rw [Complex.sub_re,abs_le]
        exact ⟨by linarith only [hl],by linarith only [hh]⟩
      have hs : ‖z-C‖^2 ≤ ρ^2 := by
        rw [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
        have H := pow_le_pow_left₀ (abs_nonneg _) hAbs 2
        change (r z.im)^2=ρ^2-(z.im-C.im)^2 at hD
        rw [sq_abs,Complex.sub_re] at H
        nlinarith only [H,hD]
      exact ⟨hy,le_of_not_gt (fun h => (not_lt_of_ge hs) (pow_lt_pow_left₀ h hρ.le (by decide : 2≠0)))⟩
    · rintro ⟨hy,hN⟩
      have hD := Real.sq_sqrt (hRad z.im hy).le
      have hs := pow_le_pow_left₀ (norm_nonneg _) hN 2
      rw [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im] at hs
      have hAbs : |(z-C).re| ≤ r z.im := by
        by_contra! hn
        have H := pow_lt_pow_left₀ hn (hr z.im hy).le (by decide : 2≠0)
        change (r z.im)^2=ρ^2-(z.im-C.im)^2 at hD
        rw [sq_abs,Complex.sub_re] at H
        nlinarith only [H,hD,hs]
      rw [Complex.sub_re,abs_le] at hAbs
      exact ⟨hy,by linarith only [hAbs.1],by linarith only [hAbs.2]⟩


set_option maxHeartbeats 2200000 in
/-- Conditional local face receipt for the literal Airy disk row and
its two physical circle sides. Continuity/holomorphy of this same
interior row across any K/shift seams in the chosen band are the only
analytic premises; neither an artificial target nor an alternative
global H is used. -/
theorem actual_endpoint_disk_trimmed_face_H_receipt
    (E : Bool→CauchyLensEndpointAssemblyData) (Q : LensCommonCollar.Scales)
    (F : Bool→ℂ→ℂ) (tip : Bool) (n p : ℕ) (A B u h R lam d ε ρ₀ : ℝ)
    (χ : ℝ→ℝ) (c : Fin p→ℂ) (ell : ℂ) {a b : ℝ} (hab : a<b)
    (hTrim : Icc a b ⊆ Ioo ((E tip).chart.tip.im-(E tip).ρ)
      ((E tip).chart.tip.im+(E tip).ρ)) (w : ℂ) (j : Fin 2)
    (hw : w.im∈Ioo a b) (hMiss : ‖w-(E tip).chart.tip‖≠(E tip).ρ)
    (hOther : (E (!tip)).ρ ≤ ‖w-(E (!tip)).chart.tip‖) :
    let C := (E tip).chart.tip
    let ρ := (E tip).ρ
    let φ := fun z : ℂ => LowerEndpointGraph.phaseWithRoot A u h R lam ε z (curvedRoot A B χ z)
    let PU := actualD7UpperCircleValue (n:ℝ) ρ₀ A B d χ (deriv χ) (F true) φ
    let core := fun z => (physicalMellinLensRow (endpointCircleLensRegion tip (F tip z))
      n p A B u h R lam d ε χ c ell z ᵥ*
      (if tip then PU z else OuterReflection.lowerParametrixReflection PU z)⁻¹) j
    let r := fun y : ℝ => Real.sqrt (ρ^2-(y-C.im)^2)
    let v := fun y : ℝ => -(y-C.im)/(r y)
    let x := fun e : Fin 2 => fun y : ℝ => if e=0 then C.re-r y else C.re+r y
    let x₁ := fun e : Fin 2 => fun y : ℝ => if e=0 then -v y else v y
    ContinuousOn core {z : ℂ | z.im∈Icc a b ∧ ‖z-C‖ ≤ ρ} →
    DifferentiableOn ℂ core {z : ℂ | z.im∈Ioo a b ∧ ‖z-C‖<ρ} →
    (‖w-C‖<ρ → physicalClosedBandFaceWeightedFlux x x₁ a b (fun _ : Fin 1 => core) w 0 =
      (2*(Real.pi:ℂ)*I)*(d8ActualStoppedH E Q F n p A B u h R lam d ε ρ₀ χ c ell w).ofLp j) ∧
    (ρ<‖w-C‖ → physicalClosedBandFaceWeightedFlux x x₁ a b (fun _ : Fin 1 => core) w 0=0) := by
  intro C ρ φ PU core r v x x₁ hC hF
  let acc := fun y : ℝ => ((-1:ℝ)*r y- (-(y-C.im))*v y)/(r y)^2
  let x₂ := fun e : Fin 2 => fun y : ℝ => if e=0 then -acc y else acc y
  obtain ⟨hJet,hC₁,hJet₂,hOrder,hOpen,hClosed⟩ :=
    actual_endpoint_disk_trimmed_height_band E tip hab hTrim
  have hC' (i : Fin 1) : ContinuousOn core (physicalClosedHorizontalStripFace x a b i) := by
    have hi : i=0 := Subsingleton.elim _ _
    subst i
    rw [hClosed]
    exact hC
  have hF' (i : Fin 1) : DifferentiableOn ℂ core (physicalHorizontalStripFace x a b i) := by
    have hi : i=0 := Subsingleton.elim _ _
    subst i
    rw [hOpen]
    exact hF
  have hEdge (e : Fin 2) : w.re≠x e w.im := by
    intro he
    have hρ : 0<ρ := (E tip).ρ_pos
    have hY := hTrim (Ioo_subset_Icc_self hw)
    have hRad : 0<ρ^2-(w.im-C.im)^2 := by
      nlinarith only [mul_pos (show 0<ρ-(w.im-C.im) by linarith only [hY.2])
                                (show 0<ρ+(w.im-C.im) by linarith only [hY.1])]
    have hD : (r w.im)^2=ρ^2-(w.im-C.im)^2 := Real.sq_sqrt hRad.le
    have hR : (w.re-C.re)^2=(r w.im)^2 := by
      by_cases h0 : e=0
      · rw [he]
        simp only [x,if_pos h0]
        ring
      · rw [he]
        simp only [x,if_neg h0]
        ring
    have hSq : ‖w-C‖^2=ρ^2 := by
      rw [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
      nlinarith only [hD,hR]
    apply hMiss
    have hFct : (‖w-C‖-ρ)*(‖w-C‖+ρ)=0 := by nlinarith only [hSq]
    have hPos : 0<‖w-C‖+ρ := add_pos_of_nonneg_of_pos (norm_nonneg _) hρ
    exact sub_eq_zero.mp ((mul_eq_zero.mp hFct).resolve_right hPos.ne')
  have T := physical_closed_height_band_face_weighted_flux hab.le x x₁ x₂
    (fun _ : Fin 1 => core) w hJet hC₁ (fun e y hy => hJet₂ e y (Ioo_subset_Icc_self hy))
    hOrder hC' hF' hw.2.ne hw.1.ne' hEdge (0:Fin 1)
  constructor
  · intro hwR
    have hIn : w∈physicalHorizontalStripFace x a b (0:Fin 1) := by rw [hOpen]; exact ⟨hw,hwR⟩
    have hH := d8ActualStoppedH_inside E Q F n p A B u h R lam d ε ρ₀ χ c ell tip hwR hOther
    have hVal : (d8ActualStoppedH E Q F n p A B u h R lam d ε ρ₀ χ c ell w).ofLp j=core w := by
      rw [hH]
    rw [hVal]
    exact T.1 hIn
  · intro hwR
    apply T.2
    rw [hOpen]
    exact fun h => (not_lt_of_ge hwR.le) h.2

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_endpoint_disk_trimmed_height_band
#print axioms Nuttall.DeficitI.actual_endpoint_disk_trimmed_face_H_receipt
