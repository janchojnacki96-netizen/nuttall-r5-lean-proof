import Nuttall.DeficitICauchyCommonAxisFixedWidth
import Nuttall.DeficitICauchyConjugateUpperBanks
import Nuttall.DeficitICauchyLensParallelHeight

/-! Clip the genuine horizontal-in-chart arm at the left guard of the
fixed-width splice. At an upper tip the inward guard corresponds to the
negative original ordinate. No height monotonicity is asserted on the turn. -/

noncomputable section

open Complex Set
open Nuttall.DeficitI.LensCommonCollar Nuttall.DeficitI.LensHorizontalOverlap
open Nuttall.DeficitI.LensEndpointAngles Nuttall.DeficitI.LensPhysicalOrientation
open Nuttall.DeficitI.LensGlobalBlend

namespace Nuttall.DeficitI

/-- On the literal parallel part (and only after the exact turn stop),
the signed inward physical ordinate is strictly increasing. -/
theorem d8ActualParallel_inwardHeight_strictMono
    {q : Scales} {A : ℂ} {F F₁ F₂ Z Z₁ : ℂ → ℂ} {tip : Bool}
    (D : Chart q A F F₁ F₂ Z Z₁ (sideSign tip))
    {ρ : ℝ} (hρ : ρ ∈ Ioc 0 q.ρmax) (hSmall : 2*q.c₁ ≤ q.C₁) (right : Bool) :
    StrictMonoOn (fun t => (-sideSign tip) *
      (Z (lensHorizontal (q.c₁*ρ) (endpointLensUpper tip right) t)).im)
      (Icc (2*(q.C₁*ρ)) q.upper) := by
  have hm : 0 < q.c₁*ρ := mul_pos q.c₁_pos hρ.1
  have hD : q.c₁*ρ < 2*(q.C₁*ρ) := by
    have H := mul_le_mul_of_nonneg_right hSmall hρ.1.le
    nlinarith only [H,hm]
  have hU : q.upper ≤ q.S := by unfold Scales.upper; linarith only [q.t₁_lt_S]
  intro s hs t ht hst
  have H := d8PhysicalParallelLens_signedHeight_increment D
    (endpointLensUpper tip right) hm.le hD hU hs ht hst.le
  have H' : q.my*(t-s) ≤
      (-sideSign tip)*(Z (lensHorizontal (q.c₁*ρ) (endpointLensUpper tip right) t)).im -
        (-sideSign tip)*(Z (lensHorizontal (q.c₁*ρ) (endpointLensUpper tip right) s)).im := by
    rw [← mul_sub]
    exact H
  exact sub_pos.mp ((mul_pos q.my_pos (sub_pos.mpr hst)).trans_le H')

/-- The actual old physical bank has a unique radial parameter at a
strict interior axis height. Testing the two attained band ends gives
strict room at *both* radial boundaries without more chart estimates. -/
theorem d8ActualOldHorizontalBank_strictRadialStop
    {q : Scales} {A : ℂ} {F F₁ F₂ Z Z₁ : ℂ → ℂ} {tip : Bool}
    (D : Chart q A F F₁ F₂ Z Z₁ (sideSign tip)) {χ : ℝ → ℝ}
    (hχ : ∀ t ∈ Icc q.t₀ q.t₁, graphPoint χ (Z (-(t : ℂ))).im = Z (-(t : ℂ)))
    {ρ y : ℝ} (hρ : ρ ∈ Ioc 0 q.ρmax) (hSmall : 2*q.c₁ ≤ q.C₁)
    (hy : y ∈ axisHeights q Z)
    (h₀ : (-sideSign tip)*(Z (-(q.t₀ : ℂ))).im < (-sideSign tip)*y)
    (h₁ : (-sideSign tip)*y < (-sideSign tip)*(Z (-(q.t₁ : ℂ))).im) (right : Bool) :
    ∃! stop : ℝ, stop ∈ Ioo q.lower q.upper ∧ 2*(q.C₁*ρ) < stop ∧
      Z (lensHorizontal (q.c₁*ρ) (endpointLensUpper tip right) stop) =
        graphPoint (d8ActualOldHorizontalBank q Z tip right ρ) y := by
  let P (t : ℝ) := Z (lensHorizontal (q.c₁*ρ) (endpointLensUpper tip right) t)
  let x := d8ActualOldHorizontalBank q Z tip right ρ
  let y₀ := (Z (-(q.t₀ : ℂ))).im
  let y₁ := (Z (-(q.t₁ : ℂ))).im
  let η := -sideSign tip
  have hBase (z : ℝ) (hz : z ∈ axisHeights q Z) :
      ∃ t ∈ Icc q.lower q.upper, P t = graphPoint x z := by
    obtain ⟨t,ht,rfl⟩ := hz
    exact (d8ActualOldHorizontalBank_graphJet (tipUpper := tip) D hχ hρ ht right).1
  obtain ⟨p,hp,hEp⟩ := hBase y₀ ⟨q.t₀,⟨le_rfl,q.t₀_lt_t₁.le⟩,rfl⟩
  obtain ⟨s,hs,hEs⟩ := hBase y hy
  obtain ⟨v,hv,hEv⟩ := hBase y₁ ⟨q.t₁,⟨q.t₀_lt_t₁.le,le_rfl⟩,rfl⟩
  have hI (u : ℝ) : (graphPoint x u).im = u := by simp [graphPoint,Complex.mul_im]
  have hM : StrictMonoOn (fun t => η*(P t).im) (Icc (2*(q.C₁*ρ)) q.upper) :=
    d8ActualParallel_inwardHeight_strictMono D hρ hSmall right
  have hSub : Icc q.lower q.upper ⊆ Icc (2*(q.C₁*ρ)) q.upper :=
    fun _ hu => ⟨(q.transition_radius hρ).trans hu.1,hu.2⟩
  have hps : p < s := by
    by_contra! H
    have hN := hM.monotoneOn (hSub hs) (hSub hp) H
    have hN' : η*y ≤ η*y₀ := by simpa only [hEs,hEp,hI] using hN
    exact (not_le_of_gt h₀) hN'
  have hsv : s < v := by
    by_contra! H
    have hN := hM.monotoneOn (hSub hv) (hSub hs) H
    have hN' : η*y₁ ≤ η*y := by simpa only [hEs,hEv,hI] using hN
    exact (not_le_of_gt h₁) hN'
  have hLs : q.lower < s := hp.1.trans_lt hps
  refine ⟨s,⟨⟨hLs,hsv.trans_le hv.2⟩,(q.transition_radius hρ).trans_lt hLs,hEs⟩,?_⟩
  intro t ht
  have hT : t ∈ Icc q.lower q.upper := ⟨ht.1.1.le,ht.1.2.le⟩
  apply hM.injOn (hSub hT) (hSub hs)
  change η*(P t).im = η*(P s).im
  have hEt : P t = graphPoint x y := ht.2.2
  rw [hEt,hEs]

/-- Lower endpoint: clip the actual radial walk exactly at the left
guard of the genuine lower regular-graph and padded-row window. -/
theorem d8ActualLower_fixedWindowParallelStop
    {q : Scales} {A : ℂ} {F F₁ F₂ Z Z₁ : ℂ → ℂ}
    (D : Chart q A F F₁ F₂ Z Z₁ (-1)) {χ : ℝ → ℝ}
    (hχ : ∀ t ∈ Icc q.t₀ q.t₁, graphPoint χ (Z (-(t : ℂ))).im = Z (-(t : ℂ)))
    {ρ : ℝ} (hρ : ρ ∈ Ioc 0 q.ρmax) (hSmall : 2*q.c₁ ≤ q.C₁) (right : Bool) :
    let w := d8AxisFixedWidth q
    let y₀ := (Z (-(q.t₀ : ℂ))).im
    let l := y₀+w
    let a := y₀+2*w
    let r := y₀+4*w
    let x := d8ActualOldHorizontalBank q Z false right ρ
    let G := joinedPhysical l r a w ρ right χ x
    ∃! stop : ℝ, stop ∈ Ioo q.lower q.upper ∧ 2*(q.C₁*ρ) < stop ∧
      Z (lensHorizontal (q.c₁*ρ) (endpointLensUpper false right) stop) = graphPoint G l := by
  intro w y₀ l a r x G
  have hw := d8AxisFixedWidth_admissible q
  have H := d8Chart_axisWidthGuard D hw.1 hw.2
  simp only [neg_neg,one_mul] at H
  have hl : y₀ < l := H.1
  have hlr : l ≤ r := by
    have h₁ : l < a := H.2.1
    have h₂ : a+w < r := H.2.2.1
    have h₃ : 0 < w := hw.1
    linarith only [h₁,h₂,h₃]
  have hr : r < (Z (-(q.t₁ : ℂ))).im := H.2.2.2.1
  have hm : l ∈ axisHeights q Z := H.2.2.2.2.2 l ⟨le_rfl,hlr⟩
  have h₀ : (-sideSign false)*(Z (-(q.t₀ : ℂ))).im < (-sideSign false)*l := by
    simpa [sideSign] using hl
  have h₁ : (-sideSign false)*l < (-sideSign false)*(Z (-(q.t₁ : ℂ))).im := by
    simpa [sideSign] using hlr.trans_lt hr
  have hE : G l = x l := by simp only [G,joinedPhysical,le_refl,if_true]
  have hG : graphPoint G l = graphPoint x l := by simp only [graphPoint,hE]
  rw [hG]
  exact d8ActualOldHorizontalBank_strictRadialStop (tip := false) D hχ hρ hSmall hm h₀ h₁ right

/-- Upper endpoint: the same exact guard in the chart's own inward
coordinate is at original ordinate -l. The old walk is the actual
upper bank on Z; reflection does not change its radial parameter. -/
theorem d8ActualUpper_fixedWindowParallelStop
    {q : Scales} {A : ℂ} {F F₁ F₂ Z Z₁ : ℂ → ℂ}
    (D : Chart q A F F₁ F₂ Z Z₁ 1) {χ : ℝ → ℝ}
    (hχ : ∀ t ∈ Icc q.t₀ q.t₁, graphPoint χ (Z (-(t : ℂ))).im = Z (-(t : ℂ)))
    {ρ : ℝ} (hρ : ρ ∈ Ioc 0 q.ρmax) (hSmall : 2*q.c₁ ≤ q.C₁) (right : Bool) :
    let Zr := d8ConjugateChartFn Z
    let w := d8AxisFixedWidth q
    let y₀ := (Zr (-(q.t₀ : ℂ))).im
    let l := y₀+w
    let a := y₀+2*w
    let r := y₀+4*w
    let χr := fun u => χ (-u)
    let x := fun u => d8ActualOldHorizontalBank q Z true right ρ (-u)
    let Gr := joinedPhysical l r a w ρ right χr x
    let G := fun y => Gr (-y)
    ∃! stop : ℝ, stop ∈ Ioo q.lower q.upper ∧ 2*(q.C₁*ρ) < stop ∧
      Z (lensHorizontal (q.c₁*ρ) (endpointLensUpper true right) stop) = graphPoint G (-l) := by
  intro Zr w y₀ l a r χr x Gr G
  let Q := d8Chart_conjugate D
  have hw := d8AxisFixedWidth_admissible q
  have H := d8Chart_axisWidthGuard Q hw.1 hw.2
  simp only [neg_neg,one_mul] at H
  have hl : y₀ < l := H.1
  have hlr : l ≤ r := by
    have h₁ : l < a := H.2.1
    have h₂ : a+w < r := H.2.2.1
    have h₃ : 0 < w := hw.1
    linarith only [h₁,h₂,h₃]
  have hr : r < (Zr (-(q.t₁ : ℂ))).im := H.2.2.2.1
  have hmr : l ∈ axisHeights q Zr := H.2.2.2.2.2 l ⟨le_rfl,hlr⟩
  have hm : -l ∈ axisHeights q Z := by
    change l ∈ axisHeights q (d8ConjugateChartFn Z) at hmr
    rw [d8ConjChart_axisHeights] at hmr
    obtain ⟨u,hu,he⟩ := hmr
    have hu' : u = -l := by
      change -u = l at he
      linarith only [he]
    simpa only [hu'] using hu
  have hIm (t : ℝ) : (Zr (-(t : ℂ))).im = -(Z (-(t : ℂ))).im := by
    change (d8ConjugateChartFn Z (-(t : ℂ))).im = _
    rw [d8ConjChart_negativeAxis,Complex.conj_im]
  have h₀ : (-sideSign true)*(Z (-(q.t₀ : ℂ))).im < (-sideSign true)*(-l) := by
    change (Zr (-(q.t₀ : ℂ))).im < l at hl
    rw [hIm] at hl
    simpa [sideSign] using hl
  have h₁ : (-sideSign true)*(-l) < (-sideSign true)*(Z (-(q.t₁ : ℂ))).im := by
    rw [hIm] at hr
    simpa [sideSign] using hlr.trans_lt hr
  have hE : Gr l = x l := by simp only [Gr,joinedPhysical,le_refl,if_true]
  have hG : graphPoint G (-l) =
      graphPoint (d8ActualOldHorizontalBank q Z true right ρ) (-l) := by
    simp only [graphPoint,G,neg_neg,hE,x]
  rw [hG]
  exact d8ActualOldHorizontalBank_strictRadialStop (tip := true) D hχ hρ hSmall hm h₀ h₁ right

/-- The actual closed parallel prefix and any joined graph portion
starting at its inward seam intersect in exactly the shared point.
In particular their open portions do not overlap. The two carriers
have their own literal parameter supports. -/
theorem d8ActualParallel_clipped_inter_graph
    {q : Scales} {A : ℂ} {F F₁ F₂ Z Z₁ : ℂ → ℂ} {tip : Bool}
    (D : Chart q A F F₁ F₂ Z Z₁ (sideSign tip))
    {ρ : ℝ} (hρ : ρ ∈ Ioc 0 q.ρmax) (hSmall : 2*q.c₁ ≤ q.C₁) (right : Bool)
    {stop y₀ : ℝ} (hStop : stop ∈ Icc (2*(q.C₁*ρ)) q.upper)
    {G : ℝ → ℝ} {Y : Set ℝ} (hy₀ : y₀ ∈ Y)
    (hY : ∀ y ∈ Y, (-sideSign tip)*y₀ ≤ (-sideSign tip)*y)
    (hSeam : Z (lensHorizontal (q.c₁*ρ) (endpointLensUpper tip right) stop) = graphPoint G y₀) :
    ((fun t => Z (lensHorizontal (q.c₁*ρ) (endpointLensUpper tip right) t)) ''
      Icc (2*(q.C₁*ρ)) stop) ∩ (graphPoint G '' Y) = {graphPoint G y₀} := by
  let P (t : ℝ) := Z (lensHorizontal (q.c₁*ρ) (endpointLensUpper tip right) t)
  let η := -sideSign tip
  have hM : StrictMonoOn (fun t => η*(P t).im) (Icc (2*(q.C₁*ρ)) q.upper) :=
    d8ActualParallel_inwardHeight_strictMono D hρ hSmall right
  have hI (y : ℝ) : (graphPoint G y).im = y := by simp [graphPoint,Complex.mul_im]
  ext z
  constructor
  · rintro ⟨⟨t,ht,hT⟩,⟨y,hy,hV⟩⟩
    have ht' : t ∈ Icc (2*(q.C₁*ρ)) q.upper := ⟨ht.1,ht.2.trans hStop.2⟩
    have H₁ := hM.monotoneOn ht' hStop ht.2
    have E : P t = graphPoint G y := hT.trans hV.symm
    have hSeam' : P stop = graphPoint G y₀ := hSeam
    have H₂ : η*(P stop).im ≤ η*(P t).im := by
      simpa only [hSeam',E,hI] using hY y hy
    have hEq : t = stop := hM.injOn ht' hStop (le_antisymm H₁ H₂)
    apply Set.mem_singleton_iff.mpr
    change P t = z at hT
    rw [hEq] at hT
    exact hT.symm.trans hSeam
  · intro hz
    have hz' := Set.mem_singleton_iff.mp hz
    subst z
    exact ⟨⟨stop,⟨hStop.1,le_rfl⟩,hSeam⟩,⟨y₀,hy₀,rfl⟩⟩

end Nuttall.DeficitI
