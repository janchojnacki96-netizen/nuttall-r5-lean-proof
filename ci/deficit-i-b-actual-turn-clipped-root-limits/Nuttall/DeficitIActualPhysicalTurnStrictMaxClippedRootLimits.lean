import Nuttall.DeficitIActualPhysicalTurnStrictMaxTwoRoots

namespace Nuttall.DeficitI
open Complex Set Metric Filter LensEndpointAngles LensCommonCollar
open scoped Topology
noncomputable section

set_option maxHeartbeats 1300000 in
/-- A strict maximum of the actual physical radial turn has a local
two-hit side with converging real graph coordinates, and a clear
opposite side on the *same* clipped parameter interval. This is the
native radial-turn component only; no assertion excludes another
arc of the full contour or assigns its complementary-region label. -/
theorem actual_physical_turn_strict_max_clipped_root_limits
    {q : LensCommonCollar.Scales} {A : ℂ}
    {F FPrime FSecond Z ZPrime : ℂ→ℂ} {σ : ℝ}
    (D : LensCommonCollar.Chart q A F FPrime FSecond Z ZPrime σ)
    (side : Bool) {ρ L t₀ R : ℝ}
    (hρ : 0<ρ) (hsmall : 2*q.c₁≤q.C₁) (hCap : 2*(q.C₁*ρ)<q.S)
    (hRange : Icc L R ⊆ Icc (q.C₁*ρ) (2*(q.C₁*ρ)))
    (hLt : L<t₀) (htR : t₀<R) :
    let P := fun t : ℝ => Z (lensTransition ρ q.c₁ q.C₁ side t)
    let H := fun t : ℝ => (P t).im
    StrictMonoOn H (Icc L t₀) → StrictAntiOn H (Icc t₀ R) →
    ∃ l r : ℝ→ℝ,
      (∀ y∈Ioo (max (H L) (H R)) (H t₀),
        l y ∈ Ioo L t₀ ∧ H (l y)=y ∧ r y ∈ Ioo t₀ R ∧ H (r y)=y ∧
          (P (l y)).re ≠ (P (r y)).re) ∧
      Tendsto (fun y => (P (l y)).re) (𝓝[<] (H t₀)) (𝓝 (P t₀).re) ∧
      Tendsto (fun y => (P (r y)).re) (𝓝[<] (H t₀)) (𝓝 (P t₀).re) ∧
      (∀ y : ℝ, H t₀<y → ∀ t∈Icc L R, H t≠y) := by
  intro P H hInc hDec
  classical
  have hC₁ : 0<q.C₁ := q.c₁_pos.trans_le (by linarith only [hsmall,q.c₁_pos])
  have hPC (t : ℝ) (ht : t∈Icc L R) : ContinuousAt P t := by
    have ht' := hRange ht
    have hB : LensTransitionRange ρ q.c₁ q.C₁ t :=
      ⟨hρ,q.c₁_pos,hC₁,hsmall,ht'.1,ht'.2⟩
    have ht0 : 0≤t := (mul_pos hC₁ hρ).le.trans ht'.1
    have hn : ‖lensTransition ρ q.c₁ q.C₁ side t‖=t := lensPoint_norm t side _ ht0
    have hm : lensTransition ρ q.c₁ q.C₁ side t∈closedBall (0:ℂ) q.S := by
      simpa only [mem_closedBall,dist_zero_right,hn] using ht'.2.trans hCap.le
    have hZ := (D.inverse _ hm).1.continuousAt
    have hT := (lensTransition_jet hB side).1.continuousAt
    exact hZ.comp hT
  have hH : ContinuousOn H (Icc L R) :=
    fun t ht => (Complex.continuous_im.continuousAt.comp (hPC t ht)).continuousWithinAt
  let Y := Ioo (max (H L) (H R)) (H t₀)
  have hRoots (y : ℝ) (hy : y∈Y) :
      ∃ l r : ℝ, l∈Ioo L t₀ ∧ H l=y ∧ r∈Ioo t₀ R ∧ H r=y ∧ P l≠P r := by
    obtain ⟨l,⟨hl,hly,r,⟨hr,hry,hNe⟩,_⟩,_⟩ :=
      actual_physical_turn_two_roots_near_strict_max D side hρ hsmall hCap hRange hLt htR
        hH hInc hDec L ⟨le_rfl,hLt⟩ R ⟨htR,le_rfl⟩ y hy
    exact ⟨l,r,hl,hly,hr,hry,hNe⟩
  let l := fun y : ℝ => if hy : y∈Y then (hRoots y hy).choose else t₀
  let r := fun y : ℝ => if hy : y∈Y then (hRoots y hy).choose_spec.choose else t₀
  have hSpec (y : ℝ) (hy : y∈Y) :
      l y∈Ioo L t₀ ∧ H (l y)=y ∧ r y∈Ioo t₀ R ∧ H (r y)=y ∧ P (l y)≠P (r y) := by
    simpa only [l,r,dif_pos hy] using (hRoots y hy).choose_spec.choose_spec
  have hNoHits (y : ℝ) (hy : H t₀<y) (t : ℝ) (ht : t∈Icc L R) : H t≠y := by
    rcases lt_trichotomy t t₀ with hlt|he|hgt
    · exact ((hInc ⟨ht.1,hlt.le⟩ ⟨hLt.le,le_rfl⟩ hlt).trans hy).ne
    · simpa only [he] using (hy.ne : H t₀≠y)
    · exact ((hDec ⟨le_rfl,htR.le⟩ ⟨hgt.le,ht.2⟩ hgt).trans hy).ne
  have hY : ∀ᶠ y in 𝓝[<] (H t₀), y∈Y := by
    have hs : max (H L) (H R)<H t₀ := max_lt
      (hInc ⟨le_rfl,hLt.le⟩ ⟨hLt.le,le_rfl⟩ hLt)
      (hDec ⟨le_rfl,htR.le⟩ ⟨htR.le,le_rfl⟩ htR)
    have h1 : Ioi (max (H L) (H R)) ∈ 𝓝[<] (H t₀) :=
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hs)
    have h2 : Iio (H t₀)∈𝓝[<] (H t₀) := self_mem_nhdsWithin
    filter_upwards [h1,h2] with y h1y h2y
    exact ⟨h1y,h2y⟩
  have hl : Tendsto l (𝓝[<] (H t₀)) (𝓝 t₀) := by
    apply Metric.tendsto_nhds.mpr
    intro e he
    let s := max L (t₀-e/2)
    have hsL : L≤s := le_max_left _ _
    have hst : s<t₀ := max_lt hLt (by linarith)
    have hs : H s<H t₀ := hInc ⟨hsL,hst.le⟩ ⟨hLt.le,le_rfl⟩ hst
    have hN : Ioi (H s)∈𝓝[<] (H t₀) := mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hs)
    filter_upwards [hY,hN] with y hy hsy
    have hyL := (hSpec y hy).1
    have hyEq := (hSpec y hy).2.1
    have hSL : s<l y := by
      rcases lt_trichotomy s (l y) with hg|heq|hbad
      · exact hg
      · rw [← heq] at hyEq
        exact False.elim ((show H s<y from hsy).ne hyEq)
      · have hf := hInc ⟨hyL.1.le,hyL.2.le⟩ ⟨hsL,hst.le⟩ hbad
        rw [hyEq] at hf
        exact False.elim (lt_asymm hf hsy)
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hyL.2)]
    have hsE : t₀-e/2≤s := le_max_right _ _
    linarith only [he,hsE,hSL]
  have hr : Tendsto r (𝓝[<] (H t₀)) (𝓝 t₀) := by
    apply Metric.tendsto_nhds.mpr
    intro e he
    let s := min R (t₀+e/2)
    have hsR : s≤R := min_le_left _ _
    have hts : t₀<s := lt_min htR (by linarith)
    have hs : H s<H t₀ := hDec ⟨le_rfl,htR.le⟩ ⟨hts.le,hsR⟩ hts
    have hN : Ioi (H s)∈𝓝[<] (H t₀) := mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hs)
    filter_upwards [hY,hN] with y hy hsy
    have hyR := (hSpec y hy).2.2.1
    have hyEq := (hSpec y hy).2.2.2.1
    have hRS : r y<s := by
      rcases lt_trichotomy (r y) s with hg|heq|hbad
      · exact hg
      · exact False.elim ((show H s<y from hsy).ne (heq ▸ hyEq))
      · have hf := hDec ⟨hts.le,hsR⟩ ⟨hyR.1.le,hyR.2.le⟩ hbad
        rw [hyEq] at hf
        exact False.elim (lt_asymm hf hsy)
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hyR.1)]
    have hsE : s≤t₀+e/2 := min_le_right _ _
    linarith only [he,hsE,hRS]
  have hPr : ContinuousAt (fun t => (P t).re) t₀ :=
    Complex.continuous_re.continuousAt.comp (hPC t₀ ⟨hLt.le,htR.le⟩)
  refine ⟨l,r,?_,hPr.tendsto.comp hl,hPr.tendsto.comp hr,hNoHits⟩
  intro y hy
  obtain ⟨hl',hly,hr',hry,hn⟩ := hSpec y hy
  refine ⟨hl',hly,hr',hry,?_⟩
  intro he
  exact hn (Complex.ext he (hly.trans hry.symm))

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_physical_turn_strict_max_clipped_root_limits
