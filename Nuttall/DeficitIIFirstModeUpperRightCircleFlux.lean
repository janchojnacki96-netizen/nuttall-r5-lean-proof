import Nuttall.DeficitIIFirstModeUpperRightCircleBanks
import Nuttall.DeficitIIGenericArtificialEdgeFlux
import Nuttall.DeficitIActualNativeSortedFragmentTrimmedFaceFlux
import Nuttall.DeficitIActualNativeCircleHeightEventMarks

namespace Nuttall.DeficitII

open Complex Set Filter MeasureTheory
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.LowerEndpointGraph
open Nuttall.DeficitI.LensCommonCollar
open Nuttall.DeficitI.LensHorizontalOverlap
open Nuttall.DeficitI.SzegoLocalTubeBound
open Nuttall.DeficitI.Airy
open Nuttall.DeficitI.Airy.Saddle

open scoped Topology Matrix Interval BigOperators

noncomputable section

set_option autoImplicit false

set_option maxHeartbeats 3200000 in
set_option backward.isDefEq.respectTransparency false in
/-- Signed native flux of the regular right
    branch of the actual upper Airy circle.

    The native inverse comes from the same
    sorted height atlas. B61 provides both banks.
    No completed cells or global hRep are used. -/
theorem firstMode_upper_right_circle_band_flux
    (G : D10ActualStoppedContour)
    {q p : ℕ}
    {a b u h R lam d ε Xr L η B K : ℝ}
    {χ : ℝ → ℝ} {U V W : Set ℂ}
    (c : Fin p → ℂ) (k : Fin 2)
    (HS : SzegoLocalTubeData
      a b Xr L η B K χ (deriv χ)
      (firstModeLog d) U V W)
    (src : D8StoppedArcIndex G.E G.N G.R)
    (arc : Fin 24)
    (hParent : src.1=Sum.inl (true,Sum.inl arc))
    (hRad : (G.E true).ρ=ε^8)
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
    let reverse := decide (circle true=1)
    let mid := i.castSucc.succ
    let P := fun y => cartPoint (X mid y) y
    let s₀ := min (inv α) (inv β)
    let s₁ := max (inv α) (inv β)
    let ell := upperVerticalGConstant a u h R lam ε
    let φ := fun z => phaseWithRoot a u h R lam ε z
      (curvedRoot a b χ z)
    let PU := firstModeUpperCircleValue
      (q:ℝ) (ε^8) a b d χ (G.F true) φ
    let S := fun z => firstModeLensRow
      (endpointCircleLensRegion true (G.F true z))
      q p a b u h R lam d ε χ c ell z
    let Hin := fun z =>
      WithLp.toLp 2 (S z ᵥ* (PU z)⁻¹)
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
      true reverse (A.point s)-1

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

    (∀ y∈Icc α β, (G.E true).chart.tip.re<(P y).re) →

    ContinuousOn (X₁ mid) (Icc α β) →

    (∀ y∈Icc α β, P y≠pole) →

    (∀ y∈Icc α β, P y∉curvedCut b χ ∧
      ContinuousAt S (P y) ∧ ContinuousAt PU (P y) ∧
      IsUnit (PU (P y))) →

    -- Exact output of B61 on the same trim.
    (∀ y∈Icc α β,
      Tendsto H
        (𝓝[{z : ℂ | z.re<X mid z.im}] (P y))
        (𝓝 ((Hin (P y)).ofLp)) ∧
      Tendsto H
        (𝓝[{z : ℂ | X mid z.im<z.re}] (P y))
        (𝓝 ((Hout (P y)).ofLp)) ∧
      ∀ rev : Bool,
        (if rev then Hin (P y) else Hout (P y)) =
          d8RowMul
            (if rev then Hout (P y) else Hin (P y))
            (1+(firstModeStoppedCircleJump
              G q a b u h R lam d ε χ true rev (P y)-1))) →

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
  intro A orient reverse mid P s₀ s₁ ell φ PU S
    Hin Hout H F Hminus Δ
    hSupp hMon hJet hVC hInv hRight hX₁ hMiss hLocal hBanks

  let Hplus := fun s =>
    if reverse then Hin (A.point s) else Hout (A.point s)

  have hY (y : ℝ) (hy : y∈Icc α β) : y∈Ioo lo hi :=
    ⟨hα.trans_le hy.1,hy.2.trans_lt hβ⟩

  have hAα := hInv α (hY α ⟨le_rfl,hαβ.le⟩)
  have hAβ := hInv β (hY β ⟨hαβ.le,le_rfl⟩)

  -- Literal native circle child.

  have hA : A=(G.E true).analyticSource (Sum.inl arc) := by
    change CauchyPhysicalNativeCells.physicalSource
      (d8StoppedArcParents G.E G.N G.R) src=_
    rcases src with ⟨parent,child⟩
    change parent=Sum.inl (true,Sum.inl arc) at hParent
    subst parent
    rfl

  have hOrient : orient=circle true := by
    change d8StoppedContourOrientation circle
      (fun _ => d8StoppedLipParent_direction) src.1=_
    rw [hParent]
    rfl

  have hs : inv α∈(G.E true).support (Sum.inl arc) := by
    have he := hSupp hAα.1
    rw [hA] at he
    exact (G.E true).analyticSource_support _ ▸ he

  have hp : A.point (inv α)=(G.E true).cellPoint arc (inv α) := by
    rw [hA]
    exact (G.E true).analyticSource_point (Sum.inl arc) hs

  have hv : A.tangent (inv α)=(G.E true).cellVel arc (inv α) := by
    rw [hA]
    exact (G.E true).analyticSource_tangent (Sum.inl arc) hs

  -- On the right half the native CCW height
  -- velocity is positive, not merely nonzero.

  have hPos : 0<(A.tangent (inv α)).im := by
    have he :=
      (actual_circle_native_height_velocity
        (G.E true) arc (inv α)).2
    rw [←hp,←hv,hAα.2.2.1,Complex.sub_re] at he
    have hr := hRight α ⟨le_rfl,hαβ.le⟩
    by_contra! hn
    have hz := mul_nonpos_of_nonneg_of_nonpos
      (G.E true).ρ_pos.le hn
    linarith only [he,hr,hz]

  have hMono : StrictMonoOn
      (fun s => (A.point s).im) (Icc l r) := by
    rcases hMon with hm|hm
    · exact hm
    · have hD : HasDerivAt (fun s => (A.point s).im)
          (A.tangent (inv α)).im (inv α) := by
        simpa only [Function.comp_def,Complex.imCLM_apply] using
          Complex.imCLM.hasFDerivAt.comp_hasDerivAt
            (inv α) (hJet _ hAα.1)
      have hn : derivWithin (fun s => (A.point s).im)
          (Icc l r) (inv α)≤0 :=
        hm.antitoneOn.derivWithin_nonpos
      rw [hD.hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc hlr _ (Ioo_subset_Icc_self hAα.1))] at hn
      exact False.elim (not_le_of_gt hPos hn)

  have hInvOrd : inv α < inv β := by
    refine lt_of_not_ge ?_
    intro hn
    have he := hMono.monotoneOn
      (Ioo_subset_Icc_self hAβ.1)
      (Ioo_subset_Icc_self hAα.1) hn
    rw [hAβ.2.1,hAα.2.1] at he
    exact hαβ.not_ge he

  have hS₀ : s₀=inv α := min_eq_left hInvOrd.le
  have hS₁ : s₁=inv β := max_eq_right hInvOrd.le

  -- Exact transfer from native trim to height
  -- trim, with the same physical point.

  have hLift (s : ℝ) (ht : s∈uIcc s₀ s₁) :
      (A.point s).im∈Icc α β ∧
      A.point s=P (A.point s).im := by
    rw [hS₀,hS₁,uIcc_of_le hInvOrd.le] at ht
    have hIn : s∈Ioo l r :=
      ⟨hAα.1.1.trans_le ht.1,ht.2.trans_lt hAβ.1.2⟩
    have hL := hMono.monotoneOn
      (Ioo_subset_Icc_self hAα.1)
      (Ioo_subset_Icc_self hIn) ht.1
    have hR' := hMono.monotoneOn
      (Ioo_subset_Icc_self hIn)
      (Ioo_subset_Icc_self hAβ.1) ht.2
    rw [hAα.2.1] at hL
    rw [hAβ.2.1] at hR'
    have hy : (A.point s).im∈Icc α β := ⟨hL,hR'⟩
    have he := hInv _ (hY _ hy)
    have hRound : inv (A.point s).im=s :=
      hMono.injOn (Ioo_subset_Icc_self he.1)
        (Ioo_subset_Icc_self hIn) he.2.1
    exact ⟨hy,by simpa only [hRound] using he.2.2.1⟩

  have hJump (s : ℝ) (ht : s∈uIcc s₀ s₁) :
      Hplus s=d8RowMul (Hminus s) (1+Δ s) := by
    obtain ⟨hy,he⟩ := hLift s ht
    simpa only [Hplus,Hminus,Δ,←he] using
      (hBanks _ hy).2.2 reverse

  -- Compact-trim integrability from the same
  -- local fields used in B61.

  have hXC (e : Fin (n+2)) :
      ContinuousOn (X e) (Icc α β) :=
    fun y hy =>
      (hDX e y (hY y hy)).continuousAt.continuousWithinAt

  have hOC (y : ℝ) (hy : y∈Icc α β) :
      StrictMono (fun e => X e y) :=
    hOrd y (hY y hy)

  have hPC : ContinuousOn P (Icc α β) := by
    unfold P cartPoint
    exact (Complex.continuous_ofReal.comp_continuousOn
      (hXC mid)).add
        (continuousOn_const.mul Complex.continuous_ofReal.continuousOn)

  have hCart (y : ℝ) :
      P y=(X mid y:ℂ)+(y:ℂ)*I := by
    unfold P cartPoint
    ring

  have hCont (y : ℝ) (hy : y∈Icc α β) :
      ContinuousAt (fun z => (Hin z).ofLp k) (P y) ∧
      ContinuousAt (fun z => (Hout z).ofLp k) (P y) := by
    obtain ⟨hc,hS,hPU,hUnit⟩ := hLocal y hy
    have hPi : ContinuousAt (fun z => (PU z)⁻¹) (P y) := by
      have hi := physical_matrix_inverse_continuousAt
        (((Matrix.isUnit_iff_isUnit_det _).1 hUnit).ne_zero)
      exact hi.comp hPU
    have hNi : ContinuousAt
        (firstModeOuterModelInv a b d χ) (P y) := by
      apply continuousAt_pi.2
      intro j
      apply continuousAt_pi.2
      intro t
      exact (firstModeOuterModelInv_analyticAt_signed
        HS hc j t).continuousAt
    have hProd (M : ℂ→Mat) (hM : ContinuousAt M (P y)) :
        ContinuousAt (fun z => (S z ᵥ* M z) k) (P y) := by
      simp only [Matrix.vecMul_apply_eq_sum,Fin.sum_univ_two]
      exact
        (((continuousAt_pi.1 hS) 0).mul
          ((continuousAt_pi.1 ((continuousAt_pi.1 hM) 0)) k)).add
        (((continuousAt_pi.1 hS) 1).mul
          ((continuousAt_pi.1 ((continuousAt_pi.1 hM) 1)) k))
    exact ⟨hProd _ hPi,hProd _ hNi⟩

  let FW := fun z => (Hin z).ofLp k/(z-pole)
  let FE := fun z => (Hout z).ofLp k/(z-pole)

  have hDen := hPC.sub
    (continuousOn_const :
      ContinuousOn (fun _ : ℝ => pole) (Icc α β))

  have hNW : ContinuousOn (fun y => FW (P y)) (Icc α β) :=
    (show ContinuousOn (fun y => (Hin (P y)).ofLp k)
      (Icc α β) from fun y hy =>
        (hCont y hy).1.comp_continuousWithinAt (hPC y hy)).div
      hDen (fun y hy => sub_ne_zero.mpr (hMiss y hy))

  have hNE : ContinuousOn (fun y => FE (P y)) (Icc α β) :=
    (show ContinuousOn (fun y => (Hout (P y)).ofLp k)
      (Icc α β) from fun y hy =>
        (hCont y hy).2.comp_continuousWithinAt (hPC y hy)).div
      hDen (fun y hy => sub_ne_zero.mpr (hMiss y hy))

  have hVel : ContinuousOn
      (fun y : ℝ => (X₁ mid y:ℂ)+I) (Icc α β) :=
    (Complex.continuous_ofReal.comp_continuousOn hX₁).add
      continuousOn_const

  have hC : ContinuousOn
      (fun y : ℝ => ((X₁ mid y:ℂ)+I)*
        (FW ((X mid y:ℂ)+(y:ℂ)*I)-
         FE ((X mid y:ℂ)+(y:ℂ)*I))) (Icc α β) := by
    intro y hy
    simpa only [hCart, Pi.mul_def, Pi.sub_def] using
      (hVel y hy).mul ((hNW y hy).sub (hNE y hy))

  have hIW : IntervalIntegrable
      (fun y : ℝ => ((X₁ mid y:ℂ)+I) * FW (P y)) volume α β :=
    (hVel.mul hNW).intervalIntegrable_of_Icc hαβ.le
  have hIE : IntervalIntegrable
      (fun y : ℝ => ((X₁ mid y:ℂ)+I) * FE (P y)) volume α β :=
    (hVel.mul hNE).intervalIntegrable_of_Icc hαβ.le

  -- Existing Part I signed native substitution.

  obtain ⟨τ,hτ,hSign,hFlux⟩ :=
    actual_native_sorted_fragment_trimmed_face_flux
      G.E G.N G.R circle
      (fun _ => d8StoppedLipParent_direction)
      hCircle src Hminus Hplus Δ Hin Hout pole k
      hα hαβ hβ (X mid) (X₁ mid) inv
      (Or.inl hMono) hJet hVC hInv hC hJump
      (by simpa only [Pi.mul_apply,hCart, FW] using hIW)
      (by simpa only [Pi.mul_apply,hCart, FE] using hIE)

  have hStart : inv α∈uIcc s₀ s₁ := by
    rw [hS₀,hS₁,uIcc_of_le hInvOrd.le]
    exact ⟨le_rfl,hInvOrd.le⟩

  have hτOne : τ=1 := by
    rcases hτ with ht|ht
    · exact ht
    · have he := hSign (inv α) hStart
      rw [ht,neg_one_mul] at he
      linarith only [he,hPos]

  have hNative := hFlux (by
    intro s ht
    change Hplus s =
      (if 0<orient*τ then Hin (A.point s) else Hout (A.point s)) ∧
      Hminus s =
      (if 0<orient*τ then Hout (A.point s) else Hin (A.point s))
    rcases hCircle true with he|he
    · norm_num [Hplus,Hminus,reverse,hOrient,he,hτOne]
    · norm_num [Hplus,Hminus,reverse,hOrient,he,hτOne])

  -- B34 identifies the two actual extendFrom
  -- values with the distinct B61 banks.

  have hValues (y : ℝ) (hy : y∈Icc α β) :=
    native_row_sorted_edge_values
      (fun z => H z k) X i hαβ hXC hOC hy
      ((Hin (P y)).ofLp k) ((Hout (P y)).ofLp k)
      ((tendsto_pi_nhds.mp (hBanks y hy).1) k)
      ((tendsto_pi_nhds.mp (hBanks y hy).2.1) k)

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

  have hIndex : i.succ.castSucc=mid := Fin.ext rfl

  rw [hIndex,
    hGraph i.castSucc Hin (fun y hy => (hValues y hy).1),
    hGraph i.succ Hout (fun y hy => (hValues y hy).2)]

  exact hNative.symm

end
end Nuttall.DeficitII
