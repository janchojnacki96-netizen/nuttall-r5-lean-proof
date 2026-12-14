import Nuttall.DeficitIIFirstModeLowerLeftCircleBanks
import Nuttall.DeficitIIFirstModeUpperLeftCircleFlux
import Nuttall.DeficitIIFirstModeNativeRayFlux

namespace Nuttall.DeficitII

open Complex Set Filter MeasureTheory
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.LowerEndpointGraph
open Nuttall.DeficitI.LensCommonCollar
open Nuttall.DeficitI.LensHorizontalOverlap
open Nuttall.DeficitI.OuterReflection
open Nuttall.DeficitI.Airy
open Nuttall.DeficitI.Airy.Saddle

open scoped Topology Matrix Interval BigOperators

noncomputable section

set_option autoImplicit false

set_option maxHeartbeats 3200000 in
set_option backward.isDefEq.respectTransparency false in
/-- Signed native flux of the actual lower LEFT
    circle branch.

    West = outer, east = inner.
    Native height decreases.
    B67 supplies the literal lower banks.
    The original B17 jump is retained. -/
theorem firstMode_lower_left_circle_band_flux
    (G : D10ActualStoppedContour)
    {q p : ℕ} {a b u h R lam d ε : ℝ}
    (χ : ℝ → ℝ) (c : Fin p → ℂ) (k : Fin 2)
    (src : D8StoppedArcIndex G.E G.N G.R)
    (arc : Fin 24)
    (hParent : src.1=Sum.inl (false,Sum.inl arc))
    (hRad : (G.E false).ρ=ε^8)
    (circle : Bool → ℝ)
    (hCircle : ∀ e, circle e=1 ∨ circle e= -1)
    {n : ℕ}
    (X X₁ : Fin (n+2) → ℝ → ℝ)
    (label : Fin n →
      D8AugmentedHeightParent G.E G.N G.R)
    (i : Fin n) (hLabel : label i=Sum.inl src)
    (inv : ℝ → ℝ)
    {lo hi l r α β : ℝ}
    (hα : lo<α) (hαβ : α<β) (hβ : β<hi)
    (hlr : l<r)
    (hDX : ∀ e y, y∈Ioo lo hi →
      HasDerivAt (X e) (X₁ e y) y)
    (hOrd : ∀ y∈Ioo lo hi,
      StrictMono (fun e => X e y))
    (pole : ℂ) :

    let A := CauchyPhysicalNativeCells.physicalSource
      (d8StoppedArcParents G.E G.N G.R) src
    let orient := d8StoppedContourOrientation circle
      (fun _ => d8StoppedLipParent_direction) src.1
    let reverse := decide (circle false=1)
    let mid := i.castSucc.succ
    let P := fun y => cartPoint (X mid y) y
    let s₀ := min (inv α) (inv β)
    let s₁ := max (inv α) (inv β)
    let ell := upperVerticalGConstant a u h R lam ε
    let φ := fun z => phaseWithRoot a u h R lam ε z
      (curvedRoot a b χ z)
    let PU := firstModeUpperCircleValue
      (q:ℝ) (ε^8) a b d χ (G.F true) φ
    let PL := lowerParametrixReflection PU
    let S := fun z => firstModeLensRow
      (endpointCircleLensRegion false (G.F false z))
      q p a b u h R lam d ε χ c ell z
    let Hin := fun z =>
      WithLp.toLp 2 (S z ᵥ* (PL z)⁻¹)
    let Hout := fun z => WithLp.toLp 2
      (S z ᵥ* firstModeOuterModelInv a b d χ z)
    let H := fun z => (firstModeStoppedH
      G q p a b u h R lam d ε (ε^8)
      χ c ell z).ofLp
    let F := fun j : Fin (n+1) =>
      extendFrom (physicalHorizontalStripFace X α β j)
        (fun z => H z k)
    let Hminus := fun s =>
      if reverse then Hout (A.point s) else Hin (A.point s)
    let Δ := fun s => firstModeStoppedCircleJump
      G q a b u h R lam d ε χ
      false reverse (A.point s)-1

    Ioo l r⊆A.support →
    (StrictMonoOn (fun s => (A.point s).im) (Icc l r) ∨
     StrictAntiOn (fun s => (A.point s).im) (Icc l r)) →
    (∀ s∈Ioo l r, HasDerivAt A.point (A.tangent s) s) →
    ContinuousOn (fun s => (A.tangent s).im) (Ioo l r) →
    (∀ y∈Ioo lo hi,
      inv y∈Ioo l r ∧ (A.point (inv y)).im=y ∧
      A.point (inv y)=P y ∧
      X₁ mid y=(A.tangent (inv y)).re/(A.tangent (inv y)).im ∧
      (A.tangent (inv y)).im≠0) →
    (∀ y∈Icc α β, (P y).re<(G.E false).chart.tip.re) →
    ContinuousOn (X₁ mid) (Icc α β) →
    (∀ y∈Icc α β, P y≠pole) →

    -- Exact B67 output: west OUT, east IN.
    (∀ y∈Icc α β,
      Tendsto H
        (𝓝[{z : ℂ | z.re<X mid z.im}] (P y))
        (𝓝 ((Hout (P y)).ofLp)) ∧
      Tendsto H
        (𝓝[{z : ℂ | X mid z.im<z.re}] (P y))
        (𝓝 ((Hin (P y)).ofLp)) ∧
      ∀ rev : Bool,
        (if rev then Hin (P y) else Hout (P y)) =
          d8RowMul
            (if rev then Hout (P y) else Hin (P y))
            (1+(firstModeStoppedCircleJump
              G q a b u h R lam d ε χ false rev (P y)-1))) →

    cauchyArcCauchyScale 1 *
      (graphUpward
        (fun z => F i.castSucc z/(z-pole))
        α β (X mid) (X₁ mid) -
       graphUpward
        (fun z => F i.succ z/(z-pole))
        α β (X i.succ.castSucc) (X₁ i.succ.castSucc)) =
    ∫ s in s₀..s₁,
      cauchyArcCauchyScale (orient:ℂ) *
        (A.tangent s/(A.point s-pole)) *
        (d8RowMul (Hminus s) (Δ s)).ofLp k := by

  classical
  intro A orient reverse mid P s₀ s₁ ell φ PU PL S
    Hin Hout H F Hminus Δ
    hSupp hMon hJet hVC hInv hLeft hX₁ hMiss hBanks

  let Hplus := fun s =>
    if reverse then Hin (A.point s) else Hout (A.point s)

  have hY (y : ℝ) (hy : y∈Icc α β) : y∈Ioo lo hi :=
    ⟨hα.trans_le hy.1,hy.2.trans_lt hβ⟩

  have hAα := hInv α (hY α ⟨le_rfl,hαβ.le⟩)
  have hAβ := hInv β (hY β ⟨hαβ.le,le_rfl⟩)

  have hA : A=(G.E false).analyticSource (Sum.inl arc) := by
    change CauchyPhysicalNativeCells.physicalSource
      (d8StoppedArcParents G.E G.N G.R) src=_
    rcases src with ⟨parent,child⟩
    change parent=Sum.inl (false,Sum.inl arc) at hParent
    subst parent
    rfl

  have hOrient : orient=circle false := by
    change d8StoppedContourOrientation circle
      (fun _ => d8StoppedLipParent_direction) src.1=_
    rw [hParent]
    rfl

  have hs : inv α∈(G.E false).support (Sum.inl arc) := by
    have he := hSupp hAα.1
    rw [hA] at he
    exact (G.E false).analyticSource_support _ ▸ he

  have hp : A.point (inv α)=
      (G.E false).cellPoint arc (inv α) := by
    rw [hA]
    exact (G.E false).analyticSource_point (Sum.inl arc) hs

  have hv : A.tangent (inv α)=
      (G.E false).cellVel arc (inv α) := by
    rw [hA]
    exact (G.E false).analyticSource_tangent (Sum.inl arc) hs

  -- Genuine LOWER circle tangent:
  -- rho * Im velocity = horizontal displacement.

  have hNeg : (A.tangent (inv α)).im<0 := by
    have he :=
      (actual_circle_native_height_velocity
        (G.E false) arc (inv α)).2
    rw [←hp,←hv,hAα.2.2.1,Complex.sub_re] at he
    have hl := hLeft α ⟨le_rfl,hαβ.le⟩
    by_contra! hn
    have hz := mul_nonneg (G.E false).ρ_pos.le hn
    linarith only [he,hl,hz]

  have hAnti : StrictAntiOn
      (fun s => (A.point s).im) (Icc l r) := by
    rcases hMon with hm|hm
    · have hD : HasDerivAt (fun s => (A.point s).im)
          (A.tangent (inv α)).im (inv α) := by
        simpa only [Function.comp_def,Complex.imCLM_apply] using
          Complex.imCLM.hasFDerivAt.comp_hasDerivAt
            (inv α) (hJet _ hAα.1)
      have hn : 0≤derivWithin (fun s => (A.point s).im)
          (Icc l r) (inv α) :=
        hm.monotoneOn.derivWithin_nonneg
      rw [hD.hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc hlr _ (Ioo_subset_Icc_self hAα.1))] at hn
      exact False.elim (not_le_of_gt hNeg hn)
    · exact hm

  have hInvOrd : inv β < inv α := by
    refine lt_of_not_ge ?_
    intro hn
    have he := hAnti.antitoneOn
      (Ioo_subset_Icc_self hAα.1)
      (Ioo_subset_Icc_self hAβ.1) hn
    rw [hAα.2.1,hAβ.2.1] at he
    exact hαβ.not_ge he

  have hS₀ : s₀=inv β := min_eq_right hInvOrd.le
  have hS₁ : s₁=inv α := max_eq_left hInvOrd.le

  have hLift (s : ℝ) (ht : s∈uIcc s₀ s₁) :
      (A.point s).im∈Icc α β ∧
      A.point s=P (A.point s).im := by
    rw [hS₀,hS₁,uIcc_of_le hInvOrd.le] at ht
    have hIn : s∈Ioo l r :=
      ⟨hAβ.1.1.trans_le ht.1,ht.2.trans_lt hAα.1.2⟩
    have hL := hAnti.antitoneOn
      (Ioo_subset_Icc_self hIn)
      (Ioo_subset_Icc_self hAα.1) ht.2
    have hR' := hAnti.antitoneOn
      (Ioo_subset_Icc_self hAβ.1)
      (Ioo_subset_Icc_self hIn) ht.1
    rw [hAα.2.1] at hL
    rw [hAβ.2.1] at hR'
    have hy : (A.point s).im∈Icc α β := ⟨hL,hR'⟩
    have he := hInv _ (hY _ hy)
    have hRound : inv (A.point s).im=s :=
      hAnti.injOn (Ioo_subset_Icc_self he.1)
        (Ioo_subset_Icc_self hIn) he.2.1
    exact ⟨hy,by simpa only [hRound] using he.2.2.1⟩

  have hJump (s : ℝ) (ht : s∈uIcc s₀ s₁) :
      Hplus s=d8RowMul (Hminus s) (1+Δ s) := by
    obtain ⟨hy,he⟩ := hLift s ht
    simpa only [Hplus,Hminus,Δ,←he] using
      (hBanks _ hy).2.2 reverse

  have hXC (e : Fin (n+2)) :
      ContinuousOn (X e) (Icc α β) :=
    fun y hy =>
      (hDX e y (hY y hy)).continuousAt.continuousWithinAt

  have hOC (y : ℝ) (hy : y∈Icc α β) :
      StrictMono (fun e => X e y) :=
    hOrd y (hY y hy)

  have hIndex : i.succ.castSucc=mid := Fin.ext rfl

  have hValues (y : ℝ) (hy : y∈Icc α β) :=
    native_row_sorted_edge_values
      (fun z => H z k) X i hαβ hXC hOC hy
      ((Hout (P y)).ofLp k) ((Hin (P y)).ofLp k)
      ((tendsto_pi_nhds.mp (hBanks y hy).1) k)
      ((tendsto_pi_nhds.mp (hBanks y hy).2.1) k)

  -- Ordinary banks imply continuity on the
  -- common edge, without completing whole faces.

  let Edge := P '' Icc α β

  have hMapW : MapsTo P (Icc α β)
      (physicalClosedHorizontalStripFace X α β i.castSucc) := by
    intro y hy
    change (P y).im∈Icc α β ∧
      (P y).re∈Icc (X i.castSucc.castSucc (P y).im)
        (X mid (P y).im)
    simp only [P,cartPoint_im,cartPoint_re]
    exact ⟨hy,(hOC y hy).monotone
      (by change i.val ≤ i.val+1; omega),le_rfl⟩

  have hMapE : MapsTo P (Icc α β)
      (physicalClosedHorizontalStripFace X α β i.succ) := by
    intro y hy
    change (P y).im∈Icc α β ∧
      (P y).re∈Icc (X i.succ.castSucc (P y).im)
        (X i.succ.succ (P y).im)
    simp only [P,cartPoint_im,cartPoint_re,hIndex]
    exact ⟨hy,le_rfl,(hOC y hy).monotone
      (by change i.val+1 ≤ i.val+2; omega)⟩

  have hComplete (f : Fin (n+1))
      (hMap : MapsTo P (Icc α β)
        (physicalClosedHorizontalStripFace X α β f))
      (hTrace : ∀ y∈Icc α β, ∃ v : ℂ,
        Tendsto (fun z => H z k)
          (𝓝[physicalHorizontalStripFace X α β f] (P y))
          (𝓝 v)) :
      ContinuousOn (F f) Edge := by
    change ContinuousOn
      (extendFrom (physicalHorizontalStripFace X α β f)
        (fun z => H z k)) Edge
    apply continuousOn_extendFrom
    · rintro z ⟨y,hy,rfl⟩
      exact physical_closed_band_face_subset_closure
        X hαβ f (hXC _) (hXC _)
        (fun t ht => hOC t ht
          (by change f.val < f.val+1; omega))
        (hMap hy)
    · rintro z ⟨y,hy,rfl⟩
      exact hTrace y hy

  have hCW : ContinuousOn (F i.castSucc) Edge := by
    apply hComplete i.castSucc hMapW
    intro y hy
    exact ⟨(Hout (P y)).ofLp k,
      ((tendsto_pi_nhds.mp (hBanks y hy).1) k).mono_left
        (nhdsWithin_mono _ (fun z hz => hz.2.2))⟩

  have hCE : ContinuousOn (F i.succ) Edge := by
    apply hComplete i.succ hMapE
    intro y hy
    refine ⟨(Hin (P y)).ofLp k,
      ((tendsto_pi_nhds.mp (hBanks y hy).2.1) k).mono_left
        (nhdsWithin_mono _ ?_)⟩
    intro z hz
    change X mid z.im<z.re
    rw [←hIndex]
    exact hz.2.1

  have hPC : ContinuousOn P (Icc α β) := by
    unfold P cartPoint
    exact (Complex.continuous_ofReal.comp_continuousOn
      (hXC mid)).add
        (continuousOn_const.mul Complex.continuous_ofReal.continuousOn)

  have hCart (y : ℝ) :
      P y=(X mid y:ℂ)+(y:ℂ)*I := by
    unfold P cartPoint
    ring

  have hOutC : ContinuousOn
      (fun y => (Hout (P y)).ofLp k) (Icc α β) :=
    (hCW.comp hPC (fun y hy => ⟨y,hy,rfl⟩)).congr
      (fun y hy => (hValues y hy).1.symm)

  have hInC : ContinuousOn
      (fun y => (Hin (P y)).ofLp k) (Icc α β) :=
    (hCE.comp hPC (fun y hy => ⟨y,hy,rfl⟩)).congr
      (fun y hy => (hValues y hy).2.symm)

  let FW := fun z => (Hout z).ofLp k/(z-pole)
  let FE := fun z => (Hin z).ofLp k/(z-pole)

  have hDen := hPC.sub
    (continuousOn_const :
      ContinuousOn (fun _ : ℝ => pole) (Icc α β))

  have hNW : ContinuousOn (fun y => FW (P y)) (Icc α β) :=
    hOutC.div hDen (fun y hy => sub_ne_zero.mpr (hMiss y hy))

  have hNE : ContinuousOn (fun y => FE (P y)) (Icc α β) :=
    hInC.div hDen (fun y hy => sub_ne_zero.mpr (hMiss y hy))

  have hVel : ContinuousOn
      (fun y : ℝ => (X₁ mid y:ℂ)+I) (Icc α β) :=
    (Complex.continuous_ofReal.comp_continuousOn hX₁).add
      continuousOn_const

  have hC : ContinuousOn
      (fun y : ℝ => ((X₁ mid y:ℂ)+I)*
        (FW ((X mid y:ℂ)+(y:ℂ)*I)-
         FE ((X mid y:ℂ)+(y:ℂ)*I))) (Icc α β) := by
    intro y hy
    simpa only [hCart,Pi.mul_def,Pi.sub_def] using
      (hVel y hy).mul ((hNW y hy).sub (hNE y hy))

  have hIW : IntervalIntegrable
      (fun y => ((X₁ mid y:ℂ)+I)*FW (P y)) volume α β :=
    (hVel.mul hNW).intervalIntegrable_of_Icc hαβ.le

  have hIE : IntervalIntegrable
      (fun y => ((X₁ mid y:ℂ)+I)*FE (P y)) volume α β :=
    (hVel.mul hNE).intervalIntegrable_of_Icc hαβ.le

  -- Signed Part I substitution: OUT then IN.
  -- No second inversion of the jump matrix.

  obtain ⟨τ,hτ,hSign,hFlux⟩ :=
    actual_native_sorted_fragment_trimmed_face_flux
      G.E G.N G.R circle
      (fun _ => d8StoppedLipParent_direction)
      hCircle src Hminus Hplus Δ Hout Hin pole k
      hα hαβ hβ (X mid) (X₁ mid) inv
      (Or.inr hAnti) hJet hVC hInv hC hJump
      (by simpa only [Pi.mul_apply,hCart,FW] using hIW)
      (by simpa only [Pi.mul_apply,hCart,FE] using hIE)

  have hStart : inv α∈uIcc s₀ s₁ := by
    rw [hS₀,hS₁,uIcc_of_le hInvOrd.le]
    exact ⟨hInvOrd.le,le_rfl⟩

  have hτNeg : τ= -1 := by
    rcases hτ with ht|ht
    · have he := hSign (inv α) hStart
      rw [ht,one_mul] at he
      linarith only [he,hNeg]
    · exact ht

  have hNative := hFlux (by
    intro s ht
    change Hplus s =
      (if 0<orient*τ then Hout (A.point s) else Hin (A.point s)) ∧
      Hminus s =
      (if 0<orient*τ then Hin (A.point s) else Hout (A.point s))
    rcases hCircle false with he|he
    · norm_num [Hplus,Hminus,reverse,hOrient,he,hτNeg]
    · norm_num [Hplus,Hminus,reverse,hOrient,he,hτNeg])

  have hGraph (f : Fin (n+1)) (B : ℂ→D8Row)
      (he : ∀ y∈Icc α β, F f (P y)=(B (P y)).ofLp k) :
      graphUpward (fun z => F f z/(z-pole))
        α β (X mid) (X₁ mid) =
      graphUpward (fun z => (B z).ofLp k/(z-pole))
        α β (X mid) (X₁ mid) := by
    unfold graphUpward
    apply intervalIntegral.integral_congr
    intro y hy
    have hy' : y∈Icc α β := by
      simpa only [uIcc_of_le hαβ.le] using hy
    have hv := he y hy'
    rw [hCart y] at hv
    simp only [hv]

  rw [hIndex,
    hGraph i.castSucc Hout (fun y hy => (hValues y hy).1),
    hGraph i.succ Hin (fun y hy => (hValues y hy).2)]

  exact hNative.symm

end
end Nuttall.DeficitII
