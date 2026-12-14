import Nuttall.DeficitIActualStoppedHSortedNativeEdgeFluxFromActualNormalProbes

namespace Nuttall.DeficitII

open Nuttall.DeficitI
open Complex Set Filter MeasureTheory LensCommonCollar TruncatedDeformation
open scoped Interval Topology Matrix

noncomputable section

/-- The two completed adjacent faces take the supplied *ordinary*
bank values on the same sorted edge.  In particular if an
artificial interface's two genuine banks agree, the arbitrary
value of H on the interface is not used. -/
theorem firstMode_sorted_edge_values_of_ordinary_banks
    (H : ℂ → ℂ) {n : ℕ} (X : Fin (n+2) → ℝ → ℝ) (i : Fin n)
    {α β : ℝ} (hαβ : α < β)
    (hX : ∀ e, ContinuousOn (X e) (Icc α β))
    (hO : ∀ t∈Icc α β, StrictMono (fun e => X e t))
    {y : ℝ} (hy : y∈Icc α β) (west east : ℂ) :
    let mid := i.castSucc.succ
    let P := cartPoint (X mid y) y
    let U := physicalHorizontalStripFace X α β i.castSucc
    let V := physicalHorizontalStripFace X α β i.succ
    Tendsto H (𝓝[{z : ℂ | z.re<X mid z.im}] P) (𝓝 west) →
    Tendsto H (𝓝[{z : ℂ | X mid z.im<z.re}] P) (𝓝 east) →
    extendFrom U H P=west ∧ extendFrom V H P=east := by
  intro mid P U V hW hE
  have he : mid=i.succ.castSucc := Fin.ext rfl
  have hWcl : P ∈ physicalClosedHorizontalStripFace X α β i.castSucc := by
    have h : i.castSucc.castSucc ≤ mid := by
      change i.val ≤ i.val+1
      omega
    change P.im ∈ Icc α β ∧ P.re ∈ Icc (X i.castSucc.castSucc P.im) (X mid P.im)
    rw [show P.im=y from cartPoint_im _ _,show P.re=X mid y from cartPoint_re _ _]
    exact ⟨hy,⟨(hO y hy).monotone h,le_rfl⟩⟩
  have hEcl : P ∈ physicalClosedHorizontalStripFace X α β i.succ := by
    have h : mid ≤ i.succ.succ := by
      change i.val+1 ≤ i.val+2
      omega
    change P.im ∈ Icc α β ∧ P.re ∈ Icc (X i.succ.castSucc P.im) (X i.succ.succ P.im)
    rw [show P.im=y from cartPoint_im _ _,show P.re=X mid y from cartPoint_re _ _,←he]
    exact ⟨hy,⟨le_rfl,(hO y hy).monotone h⟩⟩
  have hWidth (e : Fin (n+1)) (t : ℝ) (ht : t∈Icc α β) : X e.castSucc t < X e.succ t :=
    hO t ht (show e.castSucc<e.succ from by change e.val<e.val+1; omega)
  have hWU : U ⊆ {z : ℂ | z.re<X mid z.im} := fun z hz => hz.2.2
  have hEV : V ⊆ {z : ℂ | X mid z.im<z.re} := by
    intro z hz
    change X mid z.im<z.re
    rw [he]
    exact hz.2.1
  have hA := physical_closed_band_face_subset_closure X hαβ i.castSucc
    (hX _) (hX _) (hWidth _) hWcl
  have hB := physical_closed_band_face_subset_closure X hαβ i.succ
    (hX _) (hX _) (hWidth _) hEcl
  exact ⟨extendFrom_eq hA (hW.mono_left (nhdsWithin_mono _ hWU)),
    extendFrom_eq hB (hE.mono_left (nhdsWithin_mono _ hEV))⟩

/-- Ordinary same-germ values cancel the artificial sorted face
edge in the exact weighted Cauchy flux. -/
theorem firstMode_sorted_artificial_edge_flux_zero
    (H : ℂ → ℂ) {n : ℕ} (X X₁ : Fin (n+2) → ℝ → ℝ) (i : Fin n)
    {α β : ℝ} (hαβ : α < β)
    (hX : ∀ e, ContinuousOn (X e) (Icc α β))
    (hO : ∀ t∈Icc α β, StrictMono (fun e => X e t)) (pole : ℂ) :
    let mid := i.castSucc.succ
    let G := fun j => extendFrom (physicalHorizontalStripFace X α β j) H
    (∀ y∈Icc α β, ∃ v : ℂ,
      Tendsto H (𝓝[{z : ℂ | z.re<X mid z.im}] (cartPoint (X mid y) y)) (𝓝 v) ∧
      Tendsto H (𝓝[{z : ℂ | X mid z.im<z.re}] (cartPoint (X mid y) y)) (𝓝 v)) →
    graphUpward (fun z => G i.castSucc z/(z-pole)) α β (X mid) (X₁ mid) -
      graphUpward (fun z => G i.succ z/(z-pole)) α β (X i.succ.castSucc) (X₁ i.succ.castSucc) = 0 := by
  intro mid G hSame
  have he : mid=i.succ.castSucc := Fin.ext rfl
  have hEq : graphUpward (fun z => G i.castSucc z/(z-pole)) α β (X mid) (X₁ mid) =
      graphUpward (fun z => G i.succ z/(z-pole)) α β (X mid) (X₁ mid) := by
    unfold graphUpward
    apply intervalIntegral.integral_congr
    intro y hy
    have hy' : y∈Icc α β := by simpa only [uIcc_of_le hαβ.le] using hy
    obtain ⟨v,hA,hB⟩ := hSame y hy'
    have hbanks := firstMode_sorted_edge_values_of_ordinary_banks
      H X i hαβ hX hO hy' v v hA hB
    have hBank : G i.castSucc (cartPoint (X mid y) y) = G i.succ (cartPoint (X mid y) y) :=
      hbanks.1.trans hbanks.2.symm
    have hp : cartPoint (X mid y) y = (X mid y:ℂ)+(y:ℂ)*I := by
      unfold cartPoint
      ring
    rw [hp] at hBank
    simp only [hBank]
  rw [←he,hEq,sub_self]


theorem firstMode_sorted_native_probe_value_eq_completed_face
    {ξ : Type*} {l : Filter ξ} [l.NeBot] (probe : ξ → ℝ)
    (hp : Tendsto probe l (𝓝[>] (0:ℝ)))
    (H : ℂ → ℂ) (E : Bool → CauchyLensEndpointAssemblyData)
    (M : Bool → D8StoppedLipParent → CauchyAnalyticSource) (R : D8StoppedArcRefinement M)
    (j : D8StoppedArcIndex E M R) (s σ τ : ℝ)
    (hτ : τ=1 ∨ τ= -1) (hσ : σ≠0)
    {n : ℕ} (X X₁ : Fin (n+2) → ℝ → ℝ) (i : Fin n)
    {α β : ℝ} (hαβ : α<β)
    (hX : ∀ e, ContinuousOn (X e) (Icc α β))
    (hO : ∀ t∈Icc α β, StrictMono (fun e => X e t))
    (west east native : ℂ) :
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E M R) j
    let P := A.point s
    let v := A.tangent s
    let mid := i.castSucc.succ
    let GW := extendFrom (physicalHorizontalStripFace X α β i.castSucc) H
    let GE := extendFrom (physicalHorizontalStripFace X α β i.succ) H
    P.im∈Icc α β → P.re=X mid P.im →
    HasDerivAt (X mid) (X₁ mid P.im) P.im →
    v.re = X₁ mid P.im * v.im → 0<τ*v.im →
    Tendsto H (𝓝[{z : ℂ | z.re<X mid z.im}] P) (𝓝 west) →
    Tendsto H (𝓝[{z : ℂ | X mid z.im<z.re}] P) (𝓝 east) →
    Tendsto (fun x => H (openedLipPhysicalNormal P v σ (probe x))) l (𝓝 native) →
    native = if 0<σ*τ then GW P else GE P := by
  intro A P v mid GW GE hy hx hD hTan hPos hW hE hNative
  have hv : v.im≠0 := by
    intro he
    rw [he,mul_zero] at hPos
    exact (lt_irrefl _) hPos
  have hSide := actual_stopped_native_sorted_normal_side_filter E M R j s σ
    (X mid) (X₁ mid P.im) hx hD hTan (mul_ne_zero hσ hv)
  have ht : τ*τ=1 := by rcases hτ with hτ|hτ <;> norm_num [hτ]
  have he : (σ*τ)*(τ*v.im)=σ*v.im := by
    calc
      _ = σ*(τ*τ)*v.im := by ring
      _ = _ := by rw [ht,mul_one]
  have hSign : 0<σ*v.im ↔ 0<σ*τ := by
    rw [← he]
    exact mul_pos_iff_of_pos_right hPos
  have hPoint : cartPoint (X mid P.im) P.im=P :=
    Complex.ext ((cartPoint_re _ _).trans hx.symm) (cartPoint_im _ _)
  have hWE := firstMode_sorted_edge_values_of_ordinary_banks H X i hαβ hX hO hy west east
    (by rwa [hPoint]) (by rwa [hPoint])
  rw [hPoint] at hWE
  have hWest : GW P = west := hWE.1
  have hEast : GE P = east := hWE.2
  change Tendsto (openedLipPhysicalNormal P v σ) (𝓝[>] (0:ℝ))
    (𝓝[{z : ℂ | if 0 < σ * v.im then z.re < X mid z.im else X mid z.im < z.re}] P) at hSide
  by_cases hs : 0<σ*τ
  · have hs' : 0<σ*v.im := hSign.mpr hs
    have hF : Tendsto (openedLipPhysicalNormal P v σ) (𝓝[>] (0:ℝ))
        (𝓝[{z : ℂ | z.re<X mid z.im}] P) := by simpa only [if_pos hs'] using hSide
    have hOrd := (hW.comp hF).comp hp
    have heq : native=west := tendsto_nhds_unique hNative hOrd
    rw [if_pos hs]
    exact heq.trans hWest.symm
  · have hs' : ¬ 0<σ*v.im := fun h => hs (hSign.mp h)
    have hF : Tendsto (openedLipPhysicalNormal P v σ) (𝓝[>] (0:ℝ))
        (𝓝[{z : ℂ | X mid z.im<z.re}] P) := by simpa only [if_neg hs'] using hSide
    have hOrd := (hE.comp hF).comp hp
    have heq : native=east := tendsto_nhds_unique hNative hOrd
    rw [if_neg hs]
    exact heq.trans hEast.symm


/-- The weighted graph integrands needed by the native signed
height substitution are continuous on the actual compact trim,
because the same closed neighboring faces have already been
completed. No analytic or derivative regularity at event endpoints
outside this trim is assumed. -/
theorem firstMode_sorted_native_edge_weighted_integrability
    (H : ℂ → ℂ) {n : ℕ} (X X₁ : Fin (n+2) → ℝ → ℝ) (i : Fin n)
    {α β : ℝ} (hαβ : α ≤ β)
    (hX : ∀ e, ContinuousOn (X e) (Icc α β))
    (hO : ∀ t∈Icc α β, StrictMono (fun e => X e t)) (pole : ℂ) :
    let west := extendFrom (physicalHorizontalStripFace X α β i.castSucc) H
    let east := extendFrom (physicalHorizontalStripFace X α β i.succ) H
    let mid := i.castSucc.succ
    let FW := fun w => west w/(w-pole)
    let FE := fun w => east w/(w-pole)
    (∀ y∈Icc α β, cartPoint (X mid y) y ≠ pole) →
    ContinuousOn (X₁ mid) (Icc α β) →
    ContinuousOn west (physicalClosedHorizontalStripFace X α β i.castSucc) →
    ContinuousOn east (physicalClosedHorizontalStripFace X α β i.succ) →
    ContinuousOn (fun t : ℝ => ((X₁ mid t:ℂ)+I) *
      (FW ((X mid t:ℂ)+(t:ℂ)*I) - FE ((X mid t:ℂ)+(t:ℂ)*I))) (Icc α β) ∧
    IntervalIntegrable (fun t : ℝ => ((X₁ mid t:ℂ)+I)*FW ((X mid t:ℂ)+(t:ℂ)*I)) volume α β ∧
    IntervalIntegrable (fun t : ℝ => ((X₁ mid t:ℂ)+I)*FE ((X mid t:ℂ)+(t:ℂ)*I)) volume α β := by
  intro west east mid FW FE hMiss hJet hW hE
  let P := fun t : ℝ => cartPoint (X mid t) t
  have hPc : ContinuousOn P (Icc α β) := by
    change ContinuousOn (fun t : ℝ => (X mid t : ℂ) + I * (t : ℂ)) (Icc α β)
    have hA : ContinuousOn (fun t : ℝ => (X mid t : ℂ)) (Icc α β) :=
      continuous_ofReal.continuousOn.comp (hX mid) (mapsTo_univ _ _)
    have hB : ContinuousOn (fun t : ℝ => (t : ℂ)) (Icc α β) := continuous_ofReal.continuousOn
    exact hA.add (continuousOn_const.mul hB)
  have hIndex : mid=i.succ.castSucc := Fin.ext rfl
  have hMapW : MapsTo P (Icc α β) (physicalClosedHorizontalStripFace X α β i.castSucc) := by
    intro t ht
    have hl := hO t ht (show i.castSucc.castSucc < i.castSucc.succ from by
      change i.val < i.val+1
      omega)
    change (P t).im∈Icc α β ∧ (P t).re∈Icc (X i.castSucc.castSucc (P t).im) (X mid (P t).im)
    rw [show (P t).re = X mid t from cartPoint_re _ _, show (P t).im = t from cartPoint_im _ _]
    exact ⟨ht,hl.le,le_rfl⟩
  have hMapE : MapsTo P (Icc α β) (physicalClosedHorizontalStripFace X α β i.succ) := by
    intro t ht
    have hr := hO t ht (show i.succ.castSucc < i.succ.succ from by
      change i.val+1 < i.val+1+1
      omega)
    change (P t).im∈Icc α β ∧ (P t).re∈Icc (X i.succ.castSucc (P t).im) (X i.succ.succ (P t).im)
    rw [show (P t).re = X mid t from cartPoint_re _ _, show (P t).im = t from cartPoint_im _ _,hIndex]
    exact ⟨ht,le_rfl,hr.le⟩
  have hDen : ContinuousOn (fun t : ℝ => P t-pole) (Icc α β) :=
    hPc.sub continuousOn_const
  have hNZ : ∀ t∈Icc α β, P t-pole≠0 := fun t ht => sub_ne_zero.mpr (hMiss t ht)
  have hw : ContinuousOn (fun t => FW (P t)) (Icc α β) :=
    (hW.comp hPc hMapW).div hDen hNZ
  have he : ContinuousOn (fun t => FE (P t)) (Icc α β) :=
    (hE.comp hPc hMapE).div hDen hNZ
  have hVel : ContinuousOn (fun t : ℝ => (X₁ mid t:ℂ)+I) (Icc α β) :=
    (continuous_ofReal.continuousOn.comp hJet (mapsTo_univ _ _)).add continuousOn_const
  have hPCart (t : ℝ) : P t = (X mid t:ℂ)+(t:ℂ)*I := by
    change (X mid t:ℂ)+I*(t:ℂ) = _
    ring
  have hDiff : ContinuousOn (fun t : ℝ => ((X₁ mid t:ℂ)+I) *
      (FW ((X mid t:ℂ)+(t:ℂ)*I) - FE ((X mid t:ℂ)+(t:ℂ)*I))) (Icc α β) := by
    refine (hVel.mul (hw.sub he)).congr ?_
    intro t _
    simp only [Pi.mul_apply, Pi.sub_apply, hPCart]
  have hWprod : ContinuousOn (fun t : ℝ => ((X₁ mid t:ℂ)+I)*
      FW ((X mid t:ℂ)+(t:ℂ)*I)) (Icc α β) := by
    refine (hVel.mul hw).congr ?_
    intro t _
    simp only [Pi.mul_apply, hPCart]
  have hEprod : ContinuousOn (fun t : ℝ => ((X₁ mid t:ℂ)+I)*
      FE ((X mid t:ℂ)+(t:ℂ)*I)) (Icc α β) := by
    refine (hVel.mul he).congr ?_
    intro t _
    simp only [Pi.mul_apply, hPCart]
  exact ⟨hDiff,hWprod.intervalIntegrable_of_Icc hαβ,hEprod.intervalIntegrable_of_Icc hαβ⟩


/-- The literal signed normal traces on an actual regular native
fragment are exactly the two completed stopped-H rows used by
the Cauchy flux. The statement allows C's ordinary normal path or
D's certified cofinal sequences and does not upgrade any trace. -/
theorem firstMode_native_trim_AE_banks_from_actual_probes
    {ν : Type*} {l : Filter ν} [l.NeBot]
    (probe : Bool → ν → ℝ) (hProbe : ∀ f : Bool, Tendsto (probe f) l (𝓝[>] (0:ℝ)))
    (H : ℂ → D8Row) (E : Bool → CauchyLensEndpointAssemblyData)
    (M : Bool → D8StoppedLipParent → CauchyAnalyticSource) (Rarc : D8StoppedArcRefinement M)
    (j : D8StoppedArcIndex E M Rarc) (σ τ : ℝ) (hσ : σ≠0) (hτ : τ=1 ∨ τ= -1)
    (Hplus Hminus : ℝ → D8Row)
    {n : ℕ} (X X₁ : Fin (n+2) → ℝ → ℝ) (i : Fin n)
    {α β : ℝ} (hαβ : α<β) (s₀ s₁ : ℝ)
    (hX : ∀ e, ContinuousOn (X e) (Icc α β))
    (hO : ∀ t∈Icc α β, StrictMono (fun e => X e t)) :
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E M Rarc) j
    let mid := i.castSucc.succ
    let W := fun z => WithLp.toLp 2 (fun k : Fin 2 =>
      extendFrom (physicalHorizontalStripFace X α β i.castSucc) (fun v => (H v).ofLp k) z)
    let B := fun z => WithLp.toLp 2 (fun k : Fin 2 =>
      extendFrom (physicalHorizontalStripFace X α β i.succ) (fun v => (H v).ofLp k) z)
    (∀ s∈uIcc s₀ s₁, let P := A.point s; let v := A.tangent s
      P.im∈Icc α β ∧ P.re=X mid P.im ∧ v.re=X₁ mid P.im*v.im ∧ 0<τ*v.im) →
    (∀ y∈Icc α β, HasDerivAt (X mid) (X₁ mid y) y) →
    (∀ y∈Icc α β, ∀ k : Fin 2, ∃ w e : ℂ,
      Tendsto (fun z => (H z).ofLp k) (𝓝[{z : ℂ | z.re<X mid z.im}] (cartPoint (X mid y) y)) (𝓝 w) ∧
      Tendsto (fun z => (H z).ofLp k) (𝓝[{z : ℂ | X mid z.im<z.re}] (cartPoint (X mid y) y)) (𝓝 e)) →
    (∀ᵐ s ∂(volume : Measure ℝ), s∈uIoc s₀ s₁ → ∀ k : Fin 2,
      Tendsto (fun t => (H (openedLipPhysicalNormal (A.point s) (A.tangent s) σ (probe true t))).ofLp k)
        l (𝓝 ((Hplus s).ofLp k)) ∧
      Tendsto (fun t => (H (openedLipPhysicalNormal (A.point s) (A.tangent s) (-σ) (probe false t))).ofLp k)
        l (𝓝 ((Hminus s).ofLp k))) →
    ∀ᵐ s ∂(volume : Measure ℝ), s∈uIoc s₀ s₁ →
      Hplus s=(if 0<σ*τ then W (A.point s) else B (A.point s)) ∧
      Hminus s=(if 0<σ*τ then B (A.point s) else W (A.point s)) := by
  intro A mid W B hGeom hJet hBanks hNormal
  have hτN : τ≠0 := by rcases hτ with he|he <;> rw [he] <;> norm_num
  have hNZ : σ*τ≠0 := mul_ne_zero hσ hτN
  filter_upwards [hNormal] with s hN
  intro hs
  obtain ⟨hy,hx,hSlope,hSign⟩ := hGeom s (uIoc_subset_uIcc hs)
  let P := A.point s
  have hP : cartPoint (X mid P.im) P.im=P :=
    Complex.ext ((cartPoint_re _ _).trans hx.symm) (cartPoint_im _ _)
  have hCoord (k : Fin 2) :
      ((Hplus s).ofLp k = if 0<σ*τ then (W P).ofLp k else (B P).ofLp k) ∧
      ((Hminus s).ofLp k = if 0<(-σ)*τ then (W P).ofLp k else (B P).ofLp k) := by
    obtain ⟨w,e,hW,hE⟩ := hBanks P.im hy k
    rw [hP] at hW hE
    obtain ⟨hp,hm⟩ := hN hs k
    exact ⟨firstMode_sorted_native_probe_value_eq_completed_face
      (probe true) (hProbe true) (fun v => (H v).ofLp k) E M Rarc j s σ τ
      hτ hσ X X₁ i hαβ hX hO w e ((Hplus s).ofLp k)
      hy hx (hJet P.im hy) hSlope hSign hW hE hp,
      firstMode_sorted_native_probe_value_eq_completed_face
      (probe false) (hProbe false) (fun v => (H v).ofLp k) E M Rarc j s (-σ) τ
      hτ (neg_ne_zero.mpr hσ) X X₁ i hαβ hX hO w e ((Hminus s).ofLp k)
      hy hx (hJet P.im hy) hSlope hSign hW hE hm⟩
  by_cases hpos : 0<σ*τ
  · have hn : ¬ 0<(-σ)*τ := by rw [neg_mul]; exact not_lt_of_ge (neg_nonpos.mpr hpos.le)
    simp only [if_pos hpos]
    exact ⟨(WithLp.ofLp_injective 2) (funext fun k => by simpa only [if_pos hpos] using (hCoord k).1),
      (WithLp.ofLp_injective 2) (funext fun k => by simpa only [if_neg hn] using (hCoord k).2)⟩
  · have hn : 0<(-σ)*τ := by
      rw [neg_mul,neg_pos]
      exact lt_of_le_of_ne (le_of_not_gt hpos) hNZ
    simp only [if_neg hpos]
    exact ⟨(WithLp.ofLp_injective 2) (funext fun k => by simpa only [if_neg hpos] using (hCoord k).1),
      (WithLp.ofLp_injective 2) (funext fun k => by simpa only [if_pos hn] using (hCoord k).2)⟩


/-- A true native edge contribution of the sorted physical slab,
using the actual signed normal bank witnesses (ordinary or cofinal)
and the actual jump on the same arclength fragment. The equality
of normal values with completed face values is derived here. -/
theorem firstMode_sorted_native_edge_flux_from_actual_normal_probes
    {ν : Type*} {lProbe : Filter ν} [lProbe.NeBot]
    (probe : Bool→ν→ℝ) (hProbe : ∀ f : Bool, Tendsto (probe f) lProbe (𝓝[>] (0:ℝ)))
    (H : ℂ → D8Row) (E : Bool → CauchyLensEndpointAssemblyData)
    (M : Bool → D8StoppedLipParent → CauchyAnalyticSource) (R : D8StoppedArcRefinement M)
    (circle : Bool → ℝ) (kind : Bool → D8StoppedLipParent → D8StoppedContinuationDirection)
    (hCircle : ∀ tip, circle tip=1 ∨ circle tip= -1)
    (j : D8StoppedArcIndex E M R)
    (Hminus Hplus : ℝ → D8Row) (Δ : ℝ → D8JumpMatrix)
    (pole : ℂ) (k : Fin 2) {n : ℕ}
    (X X₁ : Fin (n+2) → ℝ → ℝ) (i : Fin n) (inv : ℝ → ℝ)
    {lo hi l r α β : ℝ} (hα : lo < α) (hαβ : α < β) (hβ : β < hi) :
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E M R) j
    let orient := d8StoppedContourOrientation circle kind j.1
    let y := fun s : ℝ => (A.point s).im
    let s₀ := min (inv α) (inv β)
    let s₁ := max (inv α) (inv β)
    let mid := i.castSucc.succ
    let W := fun z => WithLp.toLp 2 (fun t : Fin 2 =>
      extendFrom (physicalHorizontalStripFace X α β i.castSucc) (fun v => (H v).ofLp t) z)
    let B := fun z => WithLp.toLp 2 (fun t : Fin 2 =>
      extendFrom (physicalHorizontalStripFace X α β i.succ) (fun v => (H v).ofLp t) z)
    (∀ e, ContinuousOn (X e) (Icc α β)) →
    (∀ y∈Icc α β, StrictMono (fun e => X e y)) →
    (∀ y∈Icc α β, cartPoint (X mid y) y ≠ pole) →
    ContinuousOn (X₁ mid) (Icc α β) →
    ContinuousOn (fun z => (W z).ofLp k) (physicalClosedHorizontalStripFace X α β i.castSucc) →
    ContinuousOn (fun z => (B z).ofLp k) (physicalClosedHorizontalStripFace X α β i.succ) →
    (StrictMonoOn y (Icc l r) ∨ StrictAntiOn y (Icc l r)) →
    (∀ s∈Ioo l r, HasDerivAt A.point (A.tangent s) s) →
    ContinuousOn (fun s => (A.tangent s).im) (Ioo l r) →
    (∀ t∈Ioo lo hi,
      inv t∈Ioo l r ∧ y (inv t)=t ∧ A.point (inv t)=cartPoint (X mid t) t ∧
      X₁ mid t=(A.tangent (inv t)).re/(A.tangent (inv t)).im ∧ (A.tangent (inv t)).im≠0) →
    (∀ᵐ s ∂(volume : Measure ℝ), s∈uIoc s₀ s₁ → Hplus s=d8RowMul (Hminus s) (1+Δ s)) →
    orient≠0 →
    (∀ t∈Icc α β, HasDerivAt (X mid) (X₁ mid t) t) →
    (∀ t∈Icc α β, ∀ k : Fin 2, ∃ w e : ℂ,
      Tendsto (fun z => (H z).ofLp k) (𝓝[{z : ℂ | z.re<X mid z.im}] (cartPoint (X mid t) t)) (𝓝 w) ∧
      Tendsto (fun z => (H z).ofLp k) (𝓝[{z : ℂ | X mid z.im<z.re}] (cartPoint (X mid t) t)) (𝓝 e)) →
    (∀ᵐ s ∂(volume : Measure ℝ), s∈uIoc s₀ s₁ → ∀ k : Fin 2,
      Tendsto (fun t => (H (openedLipPhysicalNormal (A.point s) (A.tangent s) orient (probe true t))).ofLp k)
        lProbe (𝓝 ((Hplus s).ofLp k)) ∧
      Tendsto (fun t => (H (openedLipPhysicalNormal (A.point s) (A.tangent s) (-orient) (probe false t))).ofLp k)
        lProbe (𝓝 ((Hminus s).ofLp k))) →
    cauchyArcCauchyScale 1 *
      (graphUpward (fun w => (W w).ofLp k/(w-pole)) α β (X mid) (X₁ mid) -
       graphUpward (fun w => (B w).ofLp k/(w-pole)) α β (X i.succ.castSucc) (X₁ i.succ.castSucc)) =
      (∫ s in s₀..s₁, cauchyArcCauchyScale (orient:ℂ) *
        (A.tangent s/(A.point s-pole)) * (d8RowMul (Hminus s) (Δ s)).ofLp k) := by
  intro A orient y s₀ s₁ mid W B hX hOrder hMiss hX₁ hCW hCE hMon hJet hVC hInv
    hJump hNZ hGraphJet hBank hNormal
  obtain ⟨hC,hIW,hIE⟩ := firstMode_sorted_native_edge_weighted_integrability
    (fun z => (H z).ofLp k) X X₁ i hαβ.le hX hOrder pole hMiss hX₁ hCW hCE
  obtain ⟨τ,hτ,hSign,hGeom,hEq⟩ := actual_native_sorted_fragment_trimmed_face_flux_with_geometry_ae
    E M R circle kind hCircle j Hminus Hplus Δ W B pole k hα hαβ hβ (X mid) (X₁ mid) inv
    hMon hJet hVC hInv hC hJump hIW hIE
  have hMatch := firstMode_native_trim_AE_banks_from_actual_probes
    probe hProbe H E M R j orient τ hNZ hτ
    Hplus Hminus X X₁ i hαβ s₀ s₁ hX hOrder
    (fun s hs => ⟨(hGeom s hs).1,(hGeom s hs).2.1,(hGeom s hs).2.2,hSign s hs⟩) hGraphJet hBank hNormal
  have hIndex : i.succ.castSucc=mid := Fin.ext rfl
  rw [hIndex]
  exact (hEq hMatch).symm


end
end Nuttall.DeficitII
