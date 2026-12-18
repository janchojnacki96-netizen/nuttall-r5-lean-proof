import Nuttall.DeficitIActualTurnAboveGraphVerticalLabelJoin
import Nuttall.DeficitIActualPhysicalTurnExteriorOpenIntervals

namespace Nuttall.DeficitI
open Complex Set Metric Filter LensEndpointAngles LensCommonCollar LensPhysicalOrientation
open scoped Topology
noncomputable section

set_option maxHeartbeats 2800000 in
/-- A fixed horizontal clip inside the same guard disk captures both
exact roots for sufficiently near levels. Every point outside their
closed span on this clip, not only selected samples, has the upper
detour's actual angular label. The two level-contact coordinates
are explicitly excluded. -/
theorem actual_turn_fixed_horizontal_clip_exterior_has_upper_label
    {q : LensCommonCollar.Scales} {a₀ : ℂ}
    {F FPrime FSecond Z ZPrime : ℂ→ℂ} {σ : ℝ}
    (D : LensCommonCollar.Chart q a₀ F FPrime FSecond Z ZPrime σ)
    (tipUpper right : Bool) {ρ L t₀ R : ℝ}
    (hρ : 0<ρ) (hsmall : 2*q.c₁≤q.C₁) (hCap : 2*(q.C₁*ρ)<q.S)
    (hRange : Icc L R ⊆ Icc (q.C₁*ρ) (2*(q.C₁*ρ)))
    (hLt : L<t₀) (htR : t₀<R)
    (M : D8StoppedLipParent→CauchyAnalyticSource)
    (hLiteral : (M (.inl (tipUpper,false))).closedSource =
      Z '' (lensTransition ρ q.c₁ q.C₁ (endpointLensUpper tipUpper right) ''
        Icc (q.C₁*ρ) (2*(q.C₁*ρ))))
    {δ : ℝ} (hδ : 0<δ) :
    let P := fun t : ℝ => Z (lensTransition ρ q.c₁ q.C₁ (endpointLensUpper tipUpper right) t)
    let X := fun t : ℝ => (P t).re
    let H := fun t : ℝ => (P t).im
    let z₀ := P t₀
    let θ := lensTurnAngleAtSq ρ q.c₁ q.C₁
    let label := fun z : ℂ => endpointTwoLipAngularRegion tipUpper θ (F z)
    let V := fun t y : ℝ => ((X t:ℝ):ℂ)+(y:ℂ)*I
    z₀∈ball a₀ q.R →
    (∀ z∈closedBall z₀ δ, z∈(M (.inl (tipUpper,false))).closedSource → z∈P '' Ioo L R) →
    (∀ z∈closedBall z₀ δ, z₀.im<z.im → z∉(M (.inl (tipUpper,false))).closedSource) →
    StrictMonoOn H (Icc L t₀) → StrictAntiOn H (Icc t₀ R) →
    (StrictMonoOn X (Icc L R) ∨ StrictAntiOn X (Icc L R)) →
    ∃ ε∈Ioc 0 δ, ∃ c>0,
      let Y := z₀.im+ε/4
      let refPt := ((z₀.re:ℝ):ℂ)+(Y:ℂ)*I
      let clip := Icc (z₀.re-c) (z₀.re+c)
      (∀ x∈clip, ∀ h∈Icc (z₀.im-ε/4) Y, (x:ℂ)+(h:ℂ)*I∈ball z₀ ε) ∧
      (∀ᶠ y in 𝓝[<] (H t₀),
        ∃ l∈Ioo L t₀, ∃ r∈Ioo t₀ R, H l=y ∧ H r=y ∧
        X l∈Ioo (z₀.re-c) (z₀.re+c) ∧ X r∈Ioo (z₀.re-c) (z₀.re+c) ∧
        ∀ x∈clip, x<min (X l) (X r) ∨ max (X l) (X r)<x →
          label ((x:ℂ)+(y:ℂ)*I)=label refPt) := by
  intro P X H z₀ θ label V hWin hLocal hAbove hInc hDec hReal
  let side := endpointLensUpper tipUpper right
  have ht₀ : t₀∈Ioo (q.C₁*ρ) (2*(q.C₁*ρ)) := by
    have hL := hRange ⟨le_rfl,hLt.le.trans htR.le⟩
    have hR := hRange ⟨hLt.le.trans htR.le,le_rfl⟩
    exact ⟨hL.1.trans_lt hLt,htR.trans_le hR.2⟩
  obtain ⟨ε,hε,hGuard,_,_,hUpperLabel,_⟩ :=
    actual_turn_upper_detour_same_chart_label_with_full_guards D tipUpper right
      hρ hsmall hCap ht₀ M hLiteral hδ hWin hAbove
  let B := ball z₀ ε
  let Q := B ∩ {z : ℂ | z₀.im<z.im}
  let Y := z₀.im+ε/4
  let refPt := ((z₀.re:ℝ):ℂ)+(Y:ℂ)*I
  obtain ⟨lroot,rroot,hRoots,hlimL,hlimR,_⟩ :=
    actual_physical_turn_strict_max_clipped_root_limits
      D side hρ hsmall hCap hRange hLt htR hInc hDec
  have hε₀ : 0<ε := hε.1
  have hLt' : L∈Icc L R := ⟨le_rfl,hLt.le.trans htR.le⟩
  have htC : t₀∈Icc L R := ⟨hLt.le,htR.le⟩
  have hRt' : R∈Icc L R := ⟨hLt.le.trans htR.le,le_rfl⟩
  have hlo : min (X L) (X R)<z₀.re := by
    change min (X L) (X R)<X t₀
    rcases hReal with h|h
    · exact (min_le_left _ _).trans_lt (h hLt' htC hLt)
    · exact (min_le_right _ _).trans_lt (h htC hRt' htR)
  have hhi : z₀.re<max (X L) (X R) := by
    change X t₀<max (X L) (X R)
    rcases hReal with h|h
    · exact (h htC hRt' htR).trans_le (le_max_right _ _)
    · exact (h hLt' htC hLt).trans_le (le_max_left _ _)
  let c := min (ε/4) (min ((z₀.re-min (X L) (X R))/2) ((max (X L) (X R)-z₀.re)/2))
  have hc : 0<c := lt_min (div_pos hε₀ (by norm_num))
    (lt_min (div_pos (sub_pos.mpr hlo) (by norm_num)) (div_pos (sub_pos.mpr hhi) (by norm_num)))
  have hcε : c≤ε/4 := min_le_left _ _
  have hcL : c≤(z₀.re-min (X L) (X R))/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hcR : c≤(max (X L) (X R)-z₀.re)/2 := (min_le_right _ _).trans (min_le_right _ _)
  let clip := Icc (z₀.re-c) (z₀.re+c)
  have hClip (x : ℝ) (hx : x∈clip) : x∈Ioo (min (X L) (X R)) (max (X L) (X R)) :=
    ⟨by linarith only [hx.1,hcL,hlo],by linarith only [hx.2,hcR,hhi]⟩
  have hRootsNear : ∀ᶠ y in 𝓝[<] (H t₀),
      |X (lroot y)-z₀.re|<c ∧ |X (rroot y)-z₀.re|<c := by
    filter_upwards [hlimL.eventually (ball_mem_nhds _ hc),hlimR.eventually (ball_mem_nhds _ hc)]
      with y hl hr
    simpa only [Metric.mem_ball,Real.dist_eq,Set.mem_setOf_eq] using And.intro hl hr
  have hLo : H t₀-ε/4<H t₀ := by linarith
  have hYn : Ioo (H t₀-ε/4) (H t₀+ε/4)∈𝓝[<] (H t₀) :=
    mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hLo (by linarith))
  have hTop : Iio (H t₀)∈𝓝[<] (H t₀) := self_mem_nhdsWithin
  have hLevel : Ioi (max (H L) (H R))∈𝓝[<] (H t₀) := by
    apply mem_nhdsWithin_of_mem_nhds
    apply Ioi_mem_nhds
    exact max_lt (hInc ⟨le_rfl,hLt.le⟩ ⟨hLt.le,le_rfl⟩ hLt)
      (hDec ⟨le_rfl,htR.le⟩ ⟨htR.le,le_rfl⟩ htR)
  have habove : z₀.im<Y := by dsimp only [Y]; linarith
  have hB (x h : ℝ) (hx : |x-z₀.re|≤ε/4) (hy : |h-z₀.im|≤ε/4) :
      (x:ℂ)+(h:ℂ)*I∈B := by
    have he : (x:ℂ)+(h:ℂ)*I-z₀ = ((x-z₀.re:ℝ):ℂ)+((h-z₀.im:ℝ):ℂ)*I := by
      push_cast
      linear_combination Complex.re_add_im z₀
    apply Metric.mem_ball.mpr
    rw [dist_eq_norm,he]
    exact (norm_add_le _ _).trans_lt (by
      simpa only [Complex.norm_real,Real.norm_eq_abs,Complex.norm_mul,Complex.norm_I,mul_one]
        using (show |x-z₀.re|+|h-z₀.im|<ε by linarith only [hx,hy,hε₀]))
  have hYabs : |Y-z₀.im|≤ε/4 := by
    rw [show Y-z₀.im=ε/4 by dsimp only [Y]; ring,abs_of_nonneg (by positivity)]
  have hRef : refPt∈Q := ⟨hB _ _ (by rw [sub_self,abs_zero]; positivity) hYabs,
    by simpa [refPt,Complex.add_im,Complex.mul_im] using habove⟩
  have hXinj : InjOn X (Ioo L R) := by
    intro a ha b hb hab
    rcases lt_trichotomy a b with ht|he|ht
    · rcases hReal with h|h
      · exact False.elim ((h (Ioo_subset_Icc_self ha) (Ioo_subset_Icc_self hb) ht).ne hab)
      · exact False.elim ((h (Ioo_subset_Icc_self ha) (Ioo_subset_Icc_self hb) ht).ne hab.symm)
    · exact he
    · rcases hReal with h|h
      · exact False.elim ((h (Ioo_subset_Icc_self hb) (Ioo_subset_Icc_self ha) ht).ne hab.symm)
      · exact False.elim ((h (Ioo_subset_Icc_self hb) (Ioo_subset_Icc_self ha) ht).ne hab)
  have hFullClip (x : ℝ) (hx : x∈clip) (h : ℝ) (hh : h∈Icc (z₀.im-ε/4) Y) :
      (x:ℂ)+(h:ℂ)*I∈B := by
    have hxc : |x-z₀.re|≤c :=
      abs_le.mpr ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
    have hhε : |h-z₀.im|≤ε/4 :=
      abs_le.mpr ⟨by linarith only [hh.1],by linarith only [hh.2,show Y=z₀.im+ε/4 from rfl]⟩
    exact hB x h (hxc.trans hcε) hhε
  refine ⟨ε,hε,c,hc,hFullClip,?_⟩
  filter_upwards [hRootsNear,hYn,hTop,hLevel] with y hNear hYnear hyTop hyLevel
  have hy : y∈Ioo (max (H L) (H R)) (H t₀) := ⟨hyLevel,hyTop⟩
  obtain ⟨hl,hly,hr,hry,_⟩ := hRoots y hy
  have hNL := abs_lt.mp hNear.1
  have hNR := abs_lt.mp hNear.2
  refine ⟨lroot y,hl,rroot y,hr,hly,hry,⟨?_,?_⟩,⟨?_,?_⟩,?_⟩
  · linarith only [hNL.1]
  · linarith only [hNL.2]
  · linarith only [hNR.1]
  · linarith only [hNR.2]
  intro x hx hOut
  have hlC : lroot y∈Icc L R := ⟨hl.1.le,hl.2.le.trans htR.le⟩
  have hrC : rroot y∈Icc L R := ⟨hLt.le.trans hr.1.le,hr.2.le⟩
  have hLR := hl.2.trans hr.1
  have hEnds := hClip x hx
  have hInt : x∈Ioo (min (X L) (X (lroot y))) (max (X L) (X (lroot y))) ∨
      x∈Ioo (min (X (rroot y)) (X R)) (max (X (rroot y)) (X R)) := by
    rcases hReal with h|h
    · have hEL := (h hLt' hlC hl.1).le
      have hER := (h hrC hRt' hr.2).le
      have hLR' := (h hlC hrC hLR).le
      have hWhole := hEL.trans (hLR'.trans hER)
      simp only [min_eq_left hWhole,max_eq_right hWhole] at hEnds
      simp only [min_eq_left hLR',max_eq_right hLR'] at hOut
      have E : x∈Ioo (X L) (X (lroot y)) ∨ x∈Ioo (X (rroot y)) (X R) :=
        hOut.elim (fun e => Or.inl ⟨hEnds.1,e⟩) (fun e => Or.inr ⟨e,hEnds.2⟩)
      simpa only [min_eq_left hEL,max_eq_right hEL,min_eq_left hER,max_eq_right hER] using E
    · have hEL := (h hLt' hlC hl.1).le
      have hER := (h hrC hRt' hr.2).le
      have hLR' := (h hlC hrC hLR).le
      have hWhole := hER.trans (hLR'.trans hEL)
      simp only [min_eq_right hWhole,max_eq_left hWhole] at hEnds
      simp only [min_eq_right hLR',max_eq_left hLR'] at hOut
      have E : x∈Ioo (X (lroot y)) (X L) ∨ x∈Ioo (X R) (X (rroot y)) :=
        hOut.elim (fun e => Or.inr ⟨hEnds.1,e⟩) (fun e => Or.inl ⟨e,hEnds.2⟩)
      simpa only [min_eq_right hEL,max_eq_left hEL,min_eq_right hER,max_eq_left hER] using E
  obtain ⟨t,ht,hXt,hHt⟩ :=
    (actual_physical_turn_exterior_open_intervals_iff_above_native_graph D side
      hρ hsmall hCap hRange hl hr hly hry hInc hDec hReal x).mp hInt
  change X t=x at hXt
  have hle : y≤Y := hYnear.2.le
  have hVx (h : ℝ) : V t h=(x:ℂ)+(h:ℂ)*I := by dsimp only [V]; rw [hXt]
  have hSeg (h : ℝ) (hh : h∈Icc y Y) : V t h∈B := by
    rw [hVx]
    exact hFullClip x hx h ⟨hYnear.1.le.trans hh.1,hh.2⟩
  have htQ : V t Y∈Q := ⟨hSeg _ ⟨hle,le_rfl⟩,by simpa [V,Complex.add_im,Complex.mul_im] using habove⟩
  have hSub : B⊆closedBall z₀ δ :=
    fun z hz => Metric.mem_closedBall.mpr ((Metric.mem_ball.mp hz).le.trans hε.2)
  have htY : H t<Y := hHt.trans_le hle
  have hEq := actual_turn_two_above_graph_samples_match_upper_detour
    (L:=L) (R:=R) (t₁:=t) (t₂:=t) (y₁:=y) (y₂:=Y) (Y₁:=Y) (Y₂:=Y)
    D tipUpper right hρ hsmall hCap M hLiteral
    (fun z hz => ball_subset_closedBall (hGuard z hz).1)
    (fun z hz => Ioo_subset_Icc_self (hGuard z hz).2.1)
    (fun z hz => (hGuard z hz).2.2.1) (fun z hz => (hGuard z hz).2.2.2)
    (fun z hz => hLocal z (hSub hz)) hXinj ht ht hHt htY hle le_rfl
    hSeg (fun z hz => hSeg z ⟨hle.trans hz.1,hz.2⟩) rfl
  rw [← hVx y]
  exact hEq.trans (hUpperLabel _ htQ _ hRef)

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_turn_fixed_horizontal_clip_exterior_has_upper_label
