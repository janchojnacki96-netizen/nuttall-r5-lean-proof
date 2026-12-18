import Nuttall.DeficitIActualPhysicalTurnStrictMaxClippedRootLimits

namespace Nuttall.DeficitI
open Complex Set Metric Filter LensEndpointAngles LensCommonCollar
open scoped Topology
noncomputable section

set_option maxHeartbeats 1500000 in
/-- Two selected exterior samples at one level below a true native
strict maximum. The two native height roots are the literal chart
roots. Move by a strictly positive, arbitrarily small REAL distance
outward from each root: the ordinate of the native graph underneath
each sample is then strictly smaller than the sample ordinate.
Both possible orientations of the real native coordinate are kept. -/
theorem actual_physical_strict_max_turn_exterior_samples_above_native_graph
    {q : LensCommonCollar.Scales} {A : ℂ}
    {F FPrime FSecond Z ZPrime : ℂ→ℂ} {σ : ℝ}
    (D : LensCommonCollar.Chart q A F FPrime FSecond Z ZPrime σ)
    (side : Bool) {ρ L t₀ R : ℝ}
    (hρ : 0<ρ) (hsmall : 2*q.c₁≤q.C₁) (hCap : 2*(q.C₁*ρ)<q.S)
    (hRange : Icc L R ⊆ Icc (q.C₁*ρ) (2*(q.C₁*ρ)))
    (hLt : L<t₀) (htR : t₀<R) :
    let P := fun t : ℝ => Z (lensTransition ρ q.c₁ q.C₁ side t)
    let H := fun t : ℝ => (P t).im
    let X := fun t : ℝ => (P t).re
    StrictMonoOn H (Icc L t₀) → StrictAntiOn H (Icc t₀ R) →
    (StrictMonoOn X (Icc L R) ∨ StrictAntiOn X (Icc L R)) →
    ∀ y∈Ioo (max (H L) (H R)) (H t₀),
      ∃ l∈Ioo L t₀, ∃ r∈Ioo t₀ R, H l=y ∧ H r=y ∧
        ∀ e>0, ∃ u∈Ioo L l, ∃ v∈Ioo r R,
          H u<y ∧ H v<y ∧ |X u-X l|<e ∧ |X v-X r|<e ∧
          ((X u<X l ∧ X l<X r ∧ X r<X v) ∨
            (X v<X r ∧ X r<X l ∧ X l<X u)) := by
  intro P H X hInc hDec hReal y hy
  obtain ⟨l,r,hRoots,_,_,_⟩ :=
    actual_physical_turn_strict_max_clipped_root_limits D side hρ hsmall hCap hRange hLt htR hInc hDec
  obtain ⟨hl,hly,hr,hry,_⟩ := hRoots y hy
  refine ⟨l y,hl,r y,hr,hly,hry,?_⟩
  intro e he
  have hc : 0<q.C₁ := q.c₁_pos.trans_le (by linarith only [hsmall,q.c₁_pos])
  have hX (s : ℝ) (hs : s∈Icc L R) : ContinuousAt X s := by
    have hs' := hRange hs
    have hB : LensTransitionRange ρ q.c₁ q.C₁ s :=
      ⟨hρ,q.c₁_pos,hc,hsmall,hs'.1,hs'.2⟩
    have hs₀ : 0≤s := (mul_pos hc hρ).le.trans hs'.1
    have hn : ‖lensTransition ρ q.c₁ q.C₁ side s‖=s := lensPoint_norm s side _ hs₀
    have hm : lensTransition ρ q.c₁ q.C₁ side s∈closedBall (0:ℂ) q.S := by
      simpa only [mem_closedBall,dist_zero_right,hn] using hs'.2.trans hCap.le
    have hZ := (D.inverse _ hm).1.continuousAt
    have hT := (lensTransition_jet hB side).1.continuousAt
    have hP : ContinuousAt P s := hZ.comp hT
    exact Complex.continuous_re.continuousAt.comp hP
  have hll : l y∈Icc L R := ⟨hl.1.le,hl.2.le.trans htR.le⟩
  have hrr : r y∈Icc L R := ⟨hLt.le.trans hr.1.le,hr.2.le⟩
  have hEl : ∀ᶠ u in 𝓝 (l y), X u∈ball (X (l y)) e :=
    (hX _ hll).tendsto.eventually (ball_mem_nhds _ he)
  have hEr : ∀ᶠ v in 𝓝 (r y), X v∈ball (X (r y)) e :=
    (hX _ hrr).tendsto.eventually (ball_mem_nhds _ he)
  obtain ⟨dl,hdl,hFitL⟩ := Metric.mem_nhds_iff.mp hEl
  obtain ⟨dr,hdr,hFitR⟩ := Metric.mem_nhds_iff.mp hEr
  obtain ⟨u,hu₁,hu₂⟩ := exists_between (max_lt hl.1 (show l y-dl<l y by linarith only [hdl]))
  obtain ⟨v,hv₁,hv₂⟩ := exists_between (lt_min hr.2 (show r y<r y+dr by linarith only [hdr]))
  have huL : L<u := (le_max_left _ _).trans_lt hu₁
  have hvR : v<R := hv₂.trans_le (min_le_left _ _)
  have hu : u∈Icc L R := ⟨huL.le,hu₂.le.trans hll.2⟩
  have hv : v∈Icc L R := ⟨hrr.1.trans hv₁.le,hvR.le⟩
  have hlr : l y<r y := hl.2.trans hr.1
  have huH : H u<y := (hInc ⟨huL.le,hu₂.le.trans hl.2.le⟩
    ⟨hl.1.le,hl.2.le⟩ hu₂).trans_eq hly
  have hvH : H v<y := (hDec ⟨hr.1.le,hr.2.le⟩
    ⟨hr.1.le.trans hv₁.le,hvR.le⟩ hv₁).trans_eq hry
  have huB : u∈ball (l y) dl := by
    rw [Metric.mem_ball,Real.dist_eq,abs_of_neg (sub_neg.mpr hu₂)]
    have e₁ : l y-dl<u := (le_max_right _ _).trans_lt hu₁
    linarith only [e₁]
  have hvB : v∈ball (r y) dr := by
    rw [Metric.mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr hv₁)]
    have e₁ : v<r y+dr := hv₂.trans_le (min_le_right _ _)
    linarith only [e₁]
  have hXu : |X u-X (l y)|<e := by simpa only [Metric.mem_ball,Real.dist_eq,Set.mem_setOf_eq] using hFitL huB
  have hXv : |X v-X (r y)|<e := by simpa only [Metric.mem_ball,Real.dist_eq,Set.mem_setOf_eq] using hFitR hvB
  refine ⟨u,⟨huL,hu₂⟩,v,⟨hv₁,hvR⟩,huH,hvH,hXu,hXv,?_⟩
  rcases hReal with h|h
  · exact Or.inl ⟨h hu hll hu₂,h hll hrr hlr,h hrr hv hv₁⟩
  · exact Or.inr ⟨h hrr hv hv₁,h hll hrr hlr,h hu hll hu₂⟩

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_physical_strict_max_turn_exterior_samples_above_native_graph
