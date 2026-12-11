import Nuttall.DeficitIActualTurnAboveGraphVerticalLabelJoin
import Nuttall.DeficitIActualPhysicalTurnExteriorSamplesAboveGraph

namespace Nuttall.DeficitI
open Complex Set Metric Filter LensEndpointAngles LensCommonCollar LensPhysicalOrientation
open scoped Topology
noncomputable section

set_option maxHeartbeats 2600000 in
/-- Choose literal outward horizontal samples on the two-root side
of a strict maximum, then join them by short vertical paths to the
same upper detour. The guard disk includes the paths BELOW the
maximum, not just its upper half. No external normal label is
identified here. -/
theorem actual_turn_selected_outward_samples_share_upper_label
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
    ∃ ε∈Ioc 0 δ,
      let Y := z₀.im+ε/4
      let refPt := ((z₀.re:ℝ):ℂ)+(Y:ℂ)*I
      (∀ᶠ y in 𝓝[<] (H t₀),
        ∃ l∈Ioo L t₀, ∃ r∈Ioo t₀ R, H l=y ∧ H r=y ∧
        ∃ u∈Ioo L l, ∃ v∈Ioo r R, H u<y ∧ H v<y ∧
        ((X u<X l ∧ X l<X r ∧ X r<X v) ∨
          (X v<X r ∧ X r<X l ∧ X l<X u)) ∧
        (∀ h∈Icc y Y, V u h∈ball z₀ ε ∧ V v h∈ball z₀ ε) ∧
        label (V u y)=label refPt ∧ label (V v y)=label refPt) := by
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
  have hRootsNear : ∀ᶠ y in 𝓝[<] (H t₀),
      |X (lroot y)-z₀.re|<ε/8 ∧ |X (rroot y)-z₀.re|<ε/8 := by
    have hRad : 0<ε/8 := by positivity
    filter_upwards [hlimL.eventually (ball_mem_nhds _ hRad),hlimR.eventually (ball_mem_nhds _ hRad)]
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
  refine ⟨ε,hε,?_⟩
  filter_upwards [hRootsNear,hYn,hTop,hLevel] with y hNear hYnear hyTop hyLevel
  have hy : y∈Ioo (max (H L) (H R)) (H t₀) := ⟨hyLevel,hyTop⟩
  obtain ⟨hlR,hlY,hrR,hrY,_⟩ := hRoots y hy
  obtain ⟨l,hl,r,hr,hly,hry,hChoose⟩ :=
    actual_physical_strict_max_turn_exterior_samples_above_native_graph
      D side hρ hsmall hCap hRange hLt htR hInc hDec hReal y hy
  have hEqL : l=lroot y := by
    rcases lt_trichotomy l (lroot y) with ht|he|ht
    · exact False.elim ((hInc (Ioo_subset_Icc_self hl) (Ioo_subset_Icc_self hlR) ht).ne (hly.trans hlY.symm))
    · exact he
    · exact False.elim ((hInc (Ioo_subset_Icc_self hlR) (Ioo_subset_Icc_self hl) ht).ne (hlY.trans hly.symm))
  have hEqR : r=rroot y := by
    rcases lt_trichotomy r (rroot y) with ht|he|ht
    · exact False.elim ((hDec (Ioo_subset_Icc_self hr) (Ioo_subset_Icc_self hrR) ht).ne (hrY.trans hry.symm))
    · exact he
    · exact False.elim ((hDec (Ioo_subset_Icc_self hrR) (Ioo_subset_Icc_self hr) ht).ne (hry.trans hrY.symm))
  obtain ⟨u,hu,v,hv,huH,hvH,hXu,hXv,hOrder⟩ := hChoose (ε/8) (by positivity)
  have huNear : |X u-z₀.re|≤ε/4 := by
    have E : |X u-z₀.re|≤|X u-X l|+|X l-z₀.re| := abs_sub_le _ _ _
    have ESL : |X l-z₀.re|<ε/8 := hEqL.symm ▸ hNear.1
    linarith only [E,ESL,hXu]
  have hvNear : |X v-z₀.re|≤ε/4 := by
    have E : |X v-z₀.re|≤|X v-X r|+|X r-z₀.re| := abs_sub_le _ _ _
    have ESR : |X r-z₀.re|<ε/8 := hEqR.symm ▸ hNear.2
    linarith only [E,ESR,hXv]
  have hle : y≤Y := hYnear.2.le
  have hSeg (t : ℝ) (ht : |X t-z₀.re|≤ε/4) (z : ℝ) (hz : z∈Icc y Y) : V t z∈B := by
    apply hB _ _ ht
    apply abs_le.mpr
    exact ⟨by linarith only [hYnear.1,hz.1],by linarith only [hz.2,show Y=z₀.im+ε/4 from rfl]⟩
  have huQ : V u Y∈Q := ⟨hSeg u huNear _ ⟨hle,le_rfl⟩,by simpa [V,Complex.add_im,Complex.mul_im] using habove⟩
  have hvQ : V v Y∈Q := ⟨hSeg v hvNear _ ⟨hle,le_rfl⟩,by simpa [V,Complex.add_im,Complex.mul_im] using habove⟩
  have hSub : B⊆closedBall z₀ δ :=
    fun z hz => Metric.mem_closedBall.mpr ((Metric.mem_ball.mp hz).le.trans hε.2)
  have hU : u∈Ioo L R := ⟨hu.1,hu.2.trans (hl.2.trans htR)⟩
  have hV : v∈Ioo L R := ⟨hLt.trans (hr.1.trans hv.1),hv.2⟩
  have matchRef (t : ℝ) (ht : t∈Ioo L R) (htH : H t<y)
      (hNearT : |X t-z₀.re|≤ε/4) (hTQ : V t Y∈Q) : label (V t y)=label refPt := by
    have hSame : label (V t Y)=label (V t Y) := rfl
    -- Use a degenerate second path at the upper end to transport one label.
    have htY : H t<Y := htH.trans_le hle
    have hEq := actual_turn_two_above_graph_samples_match_upper_detour
      (L:=L) (R:=R) (t₁:=t) (t₂:=t) (y₁:=y) (y₂:=Y) (Y₁:=Y) (Y₂:=Y)
      D tipUpper right hρ hsmall hCap M hLiteral
      (fun z hz => ball_subset_closedBall (hGuard z hz).1)
      (fun z hz => Ioo_subset_Icc_self (hGuard z hz).2.1)
      (fun z hz => (hGuard z hz).2.2.1) (fun z hz => (hGuard z hz).2.2.2)
      (fun z hz => hLocal z (hSub hz)) hXinj ht ht htH htY hle le_rfl
      (hSeg t hNearT) (fun z hz => hSeg t hNearT z ⟨hle.trans hz.1,hz.2⟩) hSame
    exact hEq.trans (hUpperLabel _ hTQ _ hRef)
  exact ⟨l,hl,r,hr,hly,hry,u,hu,v,hv,huH,hvH,hOrder,
    (fun z hz => ⟨hSeg u huNear z hz,hSeg v hvNear z hz⟩),
    matchRef u hU huH huNear huQ,matchRef v hV hvH hvNear hvQ⟩

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_turn_selected_outward_samples_share_upper_label
