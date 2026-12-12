import Nuttall.DeficitIRightStripBoundary

/-! The actual globally defined D5 phase level graph. The compact
central graph is proved by bracketing, not by assuming an implicit
parametrization or an asymptotic expansion at the excluded origin. -/
namespace Nuttall.DeficitI.RightStripGlobalGraph

open Complex Set Filter MeasureTheory
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.RightStripPhase
open Nuttall.DeficitI.RightStripBoundary
open Nuttall.DeficitI.PhaseGraphSlope
open scoped Topology

noncomputable section

private theorem w_ne_zero {x y : ℝ} (h : x≠0 ∨ y≠0) : cartPoint x y≠0 := by
  intro E
  have Hx := congrArg Complex.re E
  have Hy := congrArg Complex.im E
  simp only [cartPoint_re,Complex.zero_re] at Hx
  simp only [cartPoint_im,Complex.zero_im] at Hy
  exact h.elim (fun h => h Hx) (fun h => h Hy)

/-- The completed real phase varies continuously with the actual physical
parameters and both physical coordinates at every regular strip point. -/
theorem boundaryRePhase_joint_continuousAt {ι : Type*} [TopologicalSpace ι] {i : ι}
    {a b u h R lam ε x y : ι→ℝ}
    (haC : ContinuousAt a i) (hbC : ContinuousAt b i) (huC : ContinuousAt u i)
    (hhC : ContinuousAt h i) (hRC : ContinuousAt R i) (hlamC : ContinuousAt lam i)
    (heC : ContinuousAt ε i) (hxC : ContinuousAt x i) (hyC : ContinuousAt y i)
    (d : PhaseData (a i) (b i) (u i) (h i) (R i) (lam i) (ε i))
    (h0 : cartPoint (x i) (y i)≠0)
    (hx : a i≤x i) (hy : y i∈Icc (-b i) (b i)) :
    ContinuousAt (fun j => boundaryRePhase (a j) (b j) (u j) (h j) (R j) (lam j)
      (ε j) (x j) (y j)) i := by
  have hw : ContinuousAt (fun j => cartPoint (x j) (y j)) i := by unfold cartPoint; fun_prop
  have H := continuousAt_closedRightStripPhase haC hbC huC hhC hRC hlamC heC hw
    d.a_nonneg d.u_pos d.h_pos d.R_pos d.a_eq d.b_sq h0
    (by simpa using hx) (by simpa using hy)
  exact Complex.continuous_re.continuousAt.comp H

/-- Strict horizontal monotonicity on the full right half-line at every
closed-strip height, including the endpoint heights. -/
theorem horizontal_strictMono {a b u h R lam ε y : ℝ}
    (d : PhaseData a b u h R lam ε) (hy : y∈Icc (-b) b) :
    StrictMonoOn (fun x => boundaryRePhase a b u h R lam ε x y) (Ioi a) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi _)
  · exact fun x hx => (boundaryRePhase_hasDerivAt_horizontal d hx hy).continuousAt.continuousWithinAt
  · intro x hx
    rw [isOpen_Ioi.interior_eq] at hx
    exact right_horizontal_deriv_pos d hx hy

private theorem unique_interior_zero {a b u h R lam ε X y : ℝ}
    (d : PhaseData a b u h R lam ε) (hX : a<X) (hy : y∈Ioo (-b) b)
    (hpos : 0<boundaryRePhase a b u h R lam ε X y) :
    ∃! x : ℝ, x∈Ioo a X ∧ boundaryRePhase a b u h R lam ε x y=0 := by
  let f (x : ℝ) := boundaryRePhase a b u h R lam ε x y
  have H : ∃ ℓ∈Ico a X, cartPoint ℓ y≠0 ∧ f ℓ<0 := by
    by_cases h : cartPoint a y≠0
    · exact ⟨a,⟨le_rfl,hX⟩,h,left_boundary_neg d hy h⟩
    · have h0 := not_ne_iff.mp h
      have ha : a=0 := by simpa using congrArg Complex.re h0
      have hy' : y=0 := by simpa using congrArg Complex.im h0
      subst a y
      obtain ⟨ℓ,hℓ,hF⟩ := origin_has_negative_sample d hX
      exact ⟨ℓ,⟨hℓ.1.le,hℓ.2⟩,w_ne_zero (Or.inl hℓ.1.ne'),hF⟩
  obtain ⟨ℓ,hℓ,h0,hfℓ⟩ := H
  have hc : ContinuousOn f (Icc ℓ X) := by
    intro x hx
    have H0 : cartPoint x y≠0 := by
      rcases hx.1.eq_or_lt with E|H
      · simpa only [← E] using h0
      · exact w_ne_zero (Or.inl ((d.a_nonneg.trans hℓ.1).trans_lt H).ne')
    have hC := boundaryRePhase_joint_continuousAt
      (a:=fun _ : ℝ => a) (b:=fun _ => b) (u:=fun _ => u) (h:=fun _ => h)
      (R:=fun _ => R) (lam:=fun _ => lam) (ε:=fun _ => ε) (x:=id) (y:=fun _ => y) (i:=x)
      continuousAt_const continuousAt_const continuousAt_const continuousAt_const
      continuousAt_const continuousAt_const continuousAt_const continuousAt_id continuousAt_const
      d H0 (hℓ.1.trans hx.1) ⟨hy.1.le,hy.2.le⟩
    exact hC.continuousWithinAt
  obtain ⟨x,hx,hfx⟩ := intermediate_value_Icc hℓ.2.le hc
    (show (0:ℝ)∈Icc (f ℓ) (f X) from ⟨hfℓ.le,hpos.le⟩)
  have hxL : ℓ<x := lt_of_le_of_ne hx.1 (by intro E; rw [← E] at hfx; linarith)
  have hxU : x<X := lt_of_le_of_ne hx.2 (by intro E; rw [E] at hfx; linarith)
  have hax := hℓ.1.trans_lt hxL
  refine ⟨x, ⟨⟨hax,hxU⟩,hfx⟩,?_⟩
  intro z hz
  exact (horizontal_strictMono d ⟨hy.1.le,hy.2.le⟩).injOn hz.1.1 hax (hz.2.trans hfx.symm)

/-- Only arbitrary off-domain inputs acquire the fallback value a.
All graph uses prove the strict predicates in `zeroCoordinate_spec`. -/
def zeroCoordinate (a b u h R lam ε X y : ℝ) : ℝ := by
  classical
  exact if H : ∃ x∈Ioo a X, boundaryRePhase a b u h R lam ε x y=0 then H.choose else a

theorem zeroCoordinate_spec {a b u h R lam ε X y : ℝ}
    (d : PhaseData a b u h R lam ε) (hX : a<X) (hy : y∈Ioo (-b) b)
    (hpos : 0<boundaryRePhase a b u h R lam ε X y) :
    zeroCoordinate a b u h R lam ε X y∈Ioo a X ∧
      boundaryRePhase a b u h R lam ε (zeroCoordinate a b u h R lam ε X y) y=0 := by
  have H := (unique_interior_zero d hX hy hpos).exists
  unfold zeroCoordinate
  rw [dite_eq_left H]
  exact H.choose_spec

theorem zeroCoordinate_eq_iff {a b u h R lam ε X y x : ℝ}
    (d : PhaseData a b u h R lam ε) (hX : a<X) (hy : y∈Ioo (-b) b)
    (hpos : 0<boundaryRePhase a b u h R lam ε X y) (hx : a<x) :
    x=zeroCoordinate a b u h R lam ε X y ↔
      boundaryRePhase a b u h R lam ε x y=0 := by
  have H := zeroCoordinate_spec d hX hy hpos
  refine ⟨fun E => E ▸ H.2,?_⟩
  intro J
  exact (horizontal_strictMono d ⟨hy.1.le,hy.2.le⟩).injOn hx H.1.1 (J.trans H.2.symm)

abbrev GraphParameter := PhaseParameterVector × ℝ

def interiorParameterDomain (C E : ℝ) : Set GraphParameter :=
  saddleParamDomain C E ×ˢ Ioo (-1:ℝ) 1

def centralParameterDomain (C E δ : ℝ) : Set GraphParameter :=
  saddleParamDomain C E ×ˢ Icc (-(1-δ):ℝ) (1-δ)

def setHeight (j : GraphParameter) : ℝ := j.1 1*j.2

def vectorPhase (j : GraphParameter) (x : ℝ) : ℝ :=
  boundaryRePhase (j.1 0) (j.1 1) (j.1 2) (j.1 3) (j.1 4) (j.1 5) (j.1 6) x (setHeight j)

def centralGraphCoordinate (X : ℝ) (j : GraphParameter) : ℝ :=
  zeroCoordinate (j.1 0) (j.1 1) (j.1 2) (j.1 3) (j.1 4) (j.1 5) (j.1 6) X (setHeight j)

def RightAnchor (C E X : ℝ) : Prop :=
  2*endpointRMax C<X ∧
  ∀ z∈saddleParamDomain C E, ∀ y∈Icc (-z 1) (z 1),
    0<boundaryRePhase (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) (z 6) X y

theorem exists_rightAnchor (C E : ℝ) (hE : 0≤E) : ∃ X, RightAnchor C E X := by
  have H (i : Fin 7) : Continuous (fun z : PhaseParameterVector => z i) := continuous_apply i
  exact exists_uniform_right_boundary (x₀:=2*endpointRMax C) (Rmax:=endpointRMax C)
    (isCompact_saddleParamDomain C E) (H 0) (H 1) (H 2) (H 3) (H 4) (H 5) (H 6)
    (fun _ hz => (saddleParamDomain_inputs hE hz).1)
    (fun _ hz => by linarith only [(saddleParamDomain_inputs hE hz).2.1])
    (fun _ hz => by linarith only [(saddleParamDomain_inputs hE hz).2.2.1,endpointRMax_pos C])
    (by positivity [endpointRMax_pos C]) (endpointRMax_pos C)
    (fun _ hz => (saddleParamDomain_inputs hE hz).2.2.2)

private theorem setHeight_interior {C E : ℝ} (hE : 0≤E) {j : GraphParameter}
    (hj : j∈interiorParameterDomain C E) : setHeight j∈Ioo (-j.1 1) (j.1 1) := by
  have hb := (saddleParamDomain_inputs hE hj.1).1.b_pos
  exact ⟨by simpa only [mul_neg,mul_one,setHeight] using mul_lt_mul_of_pos_left hj.2.1 hb,
    by simpa only [mul_one,setHeight] using mul_lt_mul_of_pos_left hj.2.2 hb⟩

theorem centralGraphCoordinate_spec {C E X : ℝ} (hE : 0≤E) (hX : RightAnchor C E X)
    {j : GraphParameter} (hj : j∈interiorParameterDomain C E) :
    centralGraphCoordinate X j∈Ioo (j.1 0) X ∧ vectorPhase j (centralGraphCoordinate X j)=0 := by
  obtain ⟨d,hA,_,_⟩ := saddleParamDomain_inputs hE hj.1
  have haX : j.1 0<X := by linarith only [hA,hX.1,endpointRMax_pos C]
  have hy := setHeight_interior hE hj
  exact zeroCoordinate_spec d haX hy (hX.2 _ hj.1 _ ⟨hy.1.le,hy.2.le⟩)

private theorem continuous_setHeight : Continuous setHeight := by
  unfold setHeight
  exact ((continuous_apply (1:Fin 7)).comp continuous_fst).mul continuous_snd

private theorem vectorPhase_continuousAt_of_lt {C E : ℝ} (hE : 0≤E) {j : GraphParameter}
    (hj : j∈interiorParameterDomain C E) {x : ℝ} (hx : j.1 0<x) :
    ContinuousAt (fun k : GraphParameter => vectorPhase k x) j := by
  let d := (saddleParamDomain_inputs hE hj.1).1
  have hc (i : Fin 7) : Continuous (fun k : GraphParameter => k.1 i) :=
    (continuous_apply i).comp continuous_fst
  have hy := setHeight_interior hE hj
  exact boundaryRePhase_joint_continuousAt (hc 0).continuousAt (hc 1).continuousAt
    (hc 2).continuousAt (hc 3).continuousAt (hc 4).continuousAt (hc 5).continuousAt
    (hc 6).continuousAt continuousAt_const continuous_setHeight.continuousAt d
    (w_ne_zero (Or.inl (d.a_nonneg.trans_lt hx).ne')) hx.le ⟨hy.1.le,hy.2.le⟩

/-- At every graph point, bracket its root by two *strict* signs and
transport the two inequalities by joint continuity of the true phase.
This works also above the puncture a=y=0, since the two bracket points
have strictly positive physical real part. -/
theorem continuousOn_centralGraphCoordinate {C E X : ℝ} (hE : 0≤E) (hX : RightAnchor C E X) :
    ContinuousOn (centralGraphCoordinate X) (interiorParameterDomain C E) := by
  intro j hj
  rw [Metric.continuousWithinAt_iff']
  intro ε hε
  let x := centralGraphCoordinate X j
  have hφ := centralGraphCoordinate_spec hE hX hj
  let e := min (ε/2) ((x-j.1 0)/2)
  have he : 0<e := lt_min (half_pos hε) (half_pos (sub_pos.mpr hφ.1.1))
  have he₁ : e≤ε/2 := min_le_left ..
  have he₂ : e≤(x-j.1 0)/2 := min_le_right ..
  have haL : j.1 0<x-e := by linarith only [he₂,hφ.1.1]
  have haU : j.1 0<x+e := by linarith only [hφ.1.1,he]
  have hy := setHeight_interior hE hj
  have hMono := horizontal_strictMono (saddleParamDomain_inputs hE hj.1).1 ⟨hy.1.le,hy.2.le⟩
  have hΦL : vectorPhase j (x-e)<0 := by
    have H := hMono haL hφ.1.1 (by linarith only [he] : x-e<x)
    change vectorPhase j (x-e)<vectorPhase j x at H
    exact H.trans_le hφ.2.le
  have hΦU : 0<vectorPhase j (x+e) := by
    have H := hMono hφ.1.1 haU (by linarith only [he] : x<x+e)
    change vectorPhase j x<vectorPhase j (x+e) at H
    exact hφ.2.ge.trans_lt H
  have EF_L : ∀ᶠ k in 𝓝 j, vectorPhase k (x-e)<0 :=
    (vectorPhase_continuousAt_of_lt hE hj haL).tendsto.eventually (Iio_mem_nhds hΦL)
  have EF_U : ∀ᶠ k in 𝓝 j, 0<vectorPhase k (x+e) :=
    (vectorPhase_continuousAt_of_lt hE hj haU).tendsto.eventually (Ioi_mem_nhds hΦU)
  have Ea : ∀ᶠ k : GraphParameter in 𝓝 j, k.1 0<x-e :=
    (((continuous_apply (0:Fin 7)).comp continuous_fst).continuousAt (x:=j)).tendsto.eventually
      (Iio_mem_nhds haL)
  filter_upwards [self_mem_nhdsWithin,EF_L.filter_mono nhdsWithin_le_nhds,
    EF_U.filter_mono nhdsWithin_le_nhds,Ea.filter_mono nhdsWithin_le_nhds] with k hk hFL hFU ha
  have hK := centralGraphCoordinate_spec hE hX hk
  let z := centralGraphCoordinate X k
  have hyk := setHeight_interior hE hk
  have hMk := horizontal_strictMono (saddleParamDomain_inputs hE hk.1).1 ⟨hyk.1.le,hyk.2.le⟩
  have hL : x-e<z := by
    by_contra! h
    have H := hMk.monotoneOn hK.1.1 ha h
    change vectorPhase k z≤vectorPhase k (x-e) at H
    linarith only [H,hK.2,hFL]
  have hU : z<x+e := by
    have ha' : k.1 0<x+e := by linarith only [ha,he]
    by_contra! h
    have H := hMk.monotoneOn ha' hK.1.1 h
    change vectorPhase k (x+e)≤vectorPhase k z at H
    linarith only [H,hK.2,hFU]
  change dist z x<ε
  rw [Real.dist_eq]
  exact abs_lt.mpr ⟨by linarith only [hL,he₁,hε],by linarith only [hU,he₁,hε]⟩

theorem centralParameterDomain_subset {C E δ : ℝ} (hδ : 0<δ) :
    centralParameterDomain C E δ⊆interiorParameterDomain C E := by
  intro j hj
  exact ⟨hj.1,by
    rcases (show j.2∈Icc (-(1-δ):ℝ) (1-δ) from hj.2) with ⟨hL,hU⟩
    exact ⟨by linarith only [hL,hδ],by linarith only [hU,hδ]⟩⟩

theorem isCompact_centralParameterDomain (C E δ : ℝ) :
    IsCompact (centralParameterDomain C E δ) := (isCompact_saddleParamDomain C E).prod isCompact_Icc

def liftedCentralGraph (C E δ X : ℝ) : Set (PhaseParameterVector × ℂ) :=
  (fun j : GraphParameter => (j.1,cartPoint (centralGraphCoordinate X j) (setHeight j))) ''
    centralParameterDomain C E δ

/-- Compactness of the graph itself, with both the saddle parameters
and the actual physical point retained. -/
theorem isCompact_liftedCentralGraph {C E δ X : ℝ} (hδ : 0<δ) (hE : 0≤E) (hX : RightAnchor C E X) :
    IsCompact (liftedCentralGraph C E δ X) := by
  have H := (continuousOn_centralGraphCoordinate hE hX).mono (centralParameterDomain_subset hδ)
  have J : ContinuousOn (fun j : GraphParameter => cartPoint (centralGraphCoordinate X j) (setHeight j))
      (centralParameterDomain C E δ) := by
    unfold cartPoint
    exact (Complex.continuous_ofReal.comp_continuousOn H).add
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn continuous_setHeight.continuousOn))
  exact (isCompact_centralParameterDomain C E δ).image_of_continuousOn
    (continuous_fst.continuousOn.prodMk J)

/-- A positive compact gap forces separation from the old cut and from
the origin simultaneously, without a uniform singular log asymptotic. -/
theorem centralGraph_uniform_separation {C E δ X : ℝ} (hδ : 0<δ) (hE : 0≤E) (hX : RightAnchor C E X) :
    ∃ c>0, ∀ j∈centralParameterDomain C E δ,
      c≤centralGraphCoordinate X j-j.1 0 ∧
      c≤‖cartPoint (centralGraphCoordinate X j) (setHeight j)‖ := by
  let S := centralParameterDomain C E δ
  let F (j : GraphParameter) := centralGraphCoordinate X j-j.1 0
  have hF : ContinuousOn F S := (continuousOn_centralGraphCoordinate hE hX).mono
    (centralParameterDomain_subset hδ) |>.sub (((continuous_apply (0:Fin 7)).comp continuous_fst).continuousOn)
  by_cases hN : S.Nonempty
  · obtain ⟨j,hj,hmin⟩ := (isCompact_centralParameterDomain C E δ).exists_isMinOn hN hF
    have hpos : 0<F j := sub_pos.mpr (centralGraphCoordinate_spec hE hX (centralParameterDomain_subset hδ hj)).1.1
    refine ⟨F j,hpos,fun k hk => ?_⟩
    have H := isMinOn_iff.mp hmin k hk
    have ha := (saddleParamDomain_inputs hE hk.1).1.a_nonneg
    exact ⟨H,H.trans ((by
      change centralGraphCoordinate X k-k.1 0≤centralGraphCoordinate X k
      linarith only [ha] : F k≤centralGraphCoordinate X k).trans
      (by simpa only [cartPoint_re] using Complex.re_le_norm (cartPoint (centralGraphCoordinate X k) (setHeight k))))⟩
  · exact ⟨1,zero_lt_one,fun j hj => (hN ⟨j,hj⟩).elim⟩


/-- The Schur/implicit-function denominator has a uniform positive real
part on the actual compact central graph. No estimate at a branch tip
is inferred. -/
theorem centralGraph_uniform_horizontal_deriv {C E δ X : ℝ}
    (hδ : 0<δ) (hE : 0≤E) (hX : RightAnchor C E X) :
    ∃ c>0, ∀ j∈centralParameterDomain C E δ,
      let w := cartPoint (centralGraphCoordinate X j) (setHeight j)
      c≤(closedStripRoot (j.1 0) (j.1 1) w * phaseM (j.1 2) (j.1 3) (j.1 4) (j.1 6) w).re := by
  obtain ⟨s,hs,Hs⟩ := centralGraph_uniform_separation hδ hE hX
  let Rmax := endpointRMax C
  have hRmax : 0<Rmax := endpointRMax_pos C
  have hX₀ : 0<X := by linarith only [hRmax,hX.1]
  let L := X^2+Rmax^2
  have hL : 0<L := by unfold L; positivity
  let c := (2/Rmax)*(s/L)*s
  have hc : 0<c := by unfold c; positivity
  refine ⟨c,hc,fun j hj => ?_⟩
  let x := centralGraphCoordinate X j
  let y := setHeight j
  let w := cartPoint x y
  let T := closedStripRoot (j.1 0) (j.1 1) w
  let M := phaseM (j.1 2) (j.1 3) (j.1 4) (j.1 6) w
  obtain ⟨d,_,hb,hR⟩ := saddleParamDomain_inputs hE hj.1
  have hj' := centralParameterDomain_subset hδ hj
  have H := centralGraphCoordinate_spec hE hX hj'
  have hy' := setHeight_interior hE hj'
  have hy : y∈Icc (-j.1 1) (j.1 1) := ⟨hy'.1.le,hy'.2.le⟩
  obtain ⟨hTL,hD⟩ := horizontal_multiplier_bounds d.a_nonneg d.b_pos d.u_pos
    d.h_pos.le d.R_pos d.eps_nonneg H.1.1 hy
  have hT : s≤T.re := (Hs j hj).1.trans hTL
  have hx : s≤x := (Hs j hj).1.trans (by change x-j.1 0≤x; linarith only [d.a_nonneg])
  have hw : 0<w.re := by rw [cartPoint_re]; exact hs.trans_le hx
  have hM := phaseM_re_rational_lower d.u_pos d.h_pos.le d.R_pos d.eps_nonneg hw
  have hn : Complex.normSq w≤L := by
    have Hx := pow_le_pow_left₀ (hs.trans_le hx).le H.1.2.le 2
    have Hy := pow_le_pow_left₀ (abs_nonneg y) ((abs_le.mpr hy).trans hb) 2
    have Hx' : x*x≤X*X := by simpa only [x,pow_two] using Hx
    have Hy' : y*y≤Rmax*Rmax := by simpa only [Rmax,pow_two,abs_mul_abs_self] using Hy
    simp only [w,Complex.normSq_apply,cartPoint_re,cartPoint_im,L,pow_two]
    linarith only [Hx',Hy']
  have hn₀ : 0<Complex.normSq w := Complex.normSq_pos.mpr
    (w_ne_zero (Or.inl (hs.trans_le hx).ne'))
  have hMR : (2/Rmax)*(s/L)≤M.re := calc
    _ ≤ (2/(j.1 4))*(x/Complex.normSq w) := by
      exact mul_le_mul
        (div_le_div_of_nonneg_left (by norm_num) d.R_pos hR)
        ((div_le_div_of_nonneg_left hs.le hn₀ hn).trans (div_le_div_of_nonneg_right hx hn₀.le))
        (div_nonneg hs.le hL.le) (by positivity [d.R_pos])
    _ ≤ M.re := by simpa only [M,w,cartPoint_re] using hM
  change c≤(T*M).re
  exact (show c≤T.re*M.re by
    unfold c
    rw [mul_comm ((2/Rmax)*(s/L)) s]
    exact mul_le_mul hT hMR (by positivity) (hs.le.trans hT)).trans hD


end
end Nuttall.DeficitI.RightStripGlobalGraph

#print axioms Nuttall.DeficitI.RightStripGlobalGraph.zeroCoordinate_spec
#print axioms Nuttall.DeficitI.RightStripGlobalGraph.zeroCoordinate_eq_iff

#print axioms Nuttall.DeficitI.RightStripGlobalGraph.continuousOn_centralGraphCoordinate
#print axioms Nuttall.DeficitI.RightStripGlobalGraph.isCompact_liftedCentralGraph
#print axioms Nuttall.DeficitI.RightStripGlobalGraph.centralGraph_uniform_separation

#print axioms Nuttall.DeficitI.RightStripGlobalGraph.centralGraph_uniform_horizontal_deriv
