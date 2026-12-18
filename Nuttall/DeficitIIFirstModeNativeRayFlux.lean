import Nuttall.DeficitIIFirstModeNativeRayBanks
import Nuttall.DeficitIIGenericArtificialEdgeFlux
import Nuttall.DeficitIActualNativeRayHeightBandFragments

namespace Nuttall.DeficitII

open Complex Set Filter MeasureTheory
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.LowerEndpointGraph
open Nuttall.DeficitI.LensHorizontalOverlap
open scoped Topology Matrix Interval

noncomputable section

set_option autoImplicit false

set_option maxHeartbeats 3200000 in
set_option backward.isDefEq.respectTransparency false in
/-- Signed native flux of either actual exterior ray.
    Only the strict compact height trim is used.
    The circle attachment remains excluded. -/
theorem firstMode_native_ray_band_flux
    (G : D10ActualStoppedContour)
    {q p : ℕ}
    {a b u h R lam d ε : ℝ}
    (χ : ℝ → ℝ) (c : Fin p → ℂ) (k : Fin 2)
    (tip : Bool)
    (src : D8StoppedArcIndex G.E G.N G.R)
    (hParent :
      src.1=Sum.inl (tip,Sum.inr none))
    (hTip : (G.E tip).chart.tip=
      cartPoint a (if tip then b else -b))
    (hRad : (G.E tip).ρ=ε^8)
    (hOut : (G.E tip).o=if tip then I else -I)
    (circle : Bool → ℝ)
    (hCircle : ∀ e, circle e=1 ∨ circle e= -1)
    {n : ℕ}
    (X X₁ : Fin (n+2) → ℝ → ℝ)
    (label : Fin n →
      D8AugmentedHeightParent G.E G.N G.R)
    (i : Fin n)
    (hLabel : label i=Sum.inl src)
    {lo hi α β : ℝ}
    (hα : lo<α) (hαβ : α<β) (hβ : β<hi)
    (hDX : ∀ e y, y∈Ioo lo hi →
      HasDerivAt (X e) (X₁ e y) y)
    (hOrd : ∀ y∈Ioo lo hi,
      StrictMono (fun e => X e y))
    (Y : Set ℝ)
    (hAvoid : Disjoint (Ioo lo hi) Y)
    (hAttachY : ((G.E tip).outRay 0).im∈Y)
    (hLo : lo∈Y) (hHi : hi∈Y)
    (pole : ℂ) :

    let A := CauchyPhysicalNativeCells.physicalSource
      (d8StoppedArcParents G.E G.N G.R) src

    let orient := d8StoppedContourOrientation circle
      (fun _ => d8StoppedLipParent_direction) src.1

    let mid := i.castSucc.succ
    let P := fun y => cartPoint (X mid y) y

    let inv := fun y =>
      if tip then y-b-ε^8 else -b-ε^8-y

    let s₀ := min (inv α) (inv β)
    let s₁ := max (inv α) (inv β)

    let ell := upperVerticalGConstant a u h R lam ε

    let H := fun z => (firstModeStoppedH
      G q p a b u h R lam d ε (ε^8)
      χ c ell z).ofLp

    let F := fun (f : Fin (n+1)) z =>
      WithLp.toLp 2 (fun j : Fin 2 =>
        extendFrom
          (physicalHorizontalStripFace X α β f)
          (fun w => H w j) z)

    let Δ := fun s =>
      firstModeVerticalDelta
        (q:ℝ) a b u h R lam d ε
        (sideSign tip) χ (ε^8+s)

    (∀ y∈Ioo lo hi, P y∈A.closedSource) →

    ContinuousOn (X₁ mid) (Icc α β) →

    (∀ y∈Icc α β, P y≠pole) →

    (∀ y∈Icc α β, ∃ Hp Hm : D8Row,
      Tendsto H
        (𝓝[{z : ℂ | z.re<X mid z.im}] (P y))
        (𝓝 Hp.ofLp) ∧
      Tendsto H
        (𝓝[{z : ℂ | X mid z.im<z.re}] (P y))
        (𝓝 Hm.ofLp) ∧
      Hp=d8RowMul Hm (1+Δ (inv y))) →

    cauchyArcCauchyScale 1 *
      (graphUpward
        (fun z => (F i.castSucc z).ofLp k/(z-pole))
        α β (X mid) (X₁ mid) -
       graphUpward
        (fun z => (F i.succ z).ofLp k/(z-pole))
        α β (X i.succ.castSucc)
          (X₁ i.succ.castSucc)) =

    ∫ s in s₀..s₁,
      cauchyArcCauchyScale (orient:ℂ) *
        (A.tangent s/(A.point s-pole)) *
        (d8RowMul (F i.succ (A.point s))
          (Δ s)).ofLp k := by

  classical
  intro A orient mid P inv s₀ s₁ ell H F Δ
    hRow hX₁ hMiss hBanks

  let West := F i.castSucc
  let East := F i.succ
  let Hp := fun s => West (A.point s)
  let Hm := fun s => East (A.point s)

  have hY (y : ℝ) (hy : y∈Icc α β) :
      y∈Ioo lo hi :=
    ⟨hα.trans_le hy.1,hy.2.trans_lt hβ⟩

  have hA :
      A=(G.E tip).analyticSource (Sum.inr none) := by
    change CauchyPhysicalNativeCells.physicalSource
      (d8StoppedArcParents G.E G.N G.R) src=_
    rcases src with ⟨parent,child⟩
    change parent=Sum.inl (tip,Sum.inr none) at hParent
    subst parent
    rfl

  have hOrient : orient=sideSign tip := by
    change d8StoppedContourOrientation circle
      (fun _ => d8StoppedLipParent_direction) src.1=_
    rw [hParent]
    rfl

  have hPoint (s : ℝ) :
      A.point s=(G.E tip).outRay s := by
    rw [hA]
    change cauchySeparatedLine
      ((G.E tip).outRay 0) (G.E tip).o s=_
    have he :
        (G.E tip).outRay s-(G.E tip).outRay 0=
          (s:ℂ)*(G.E tip).o := by
      simpa only [
        CauchyLensEndpointAssemblyData.outRay,sub_zero]
        using cauchyCircleOutRay_sub
          (G.E tip).chart.tip (G.E tip).o
          (G.E tip).ρ 0 s
    unfold cauchySeparatedLine
    rw [←he]
    ring

  have hHeight (s : ℝ) :
      (A.point s).im=
        if tip then b+ε^8+s else -b-ε^8-s := by
    rw [hPoint]
    unfold CauchyLensEndpointAssemblyData.outRay
      cauchyCircleOutRay
    rw [hTip,hRad,hOut]
    cases tip <;>
      simp [cartPoint,Complex.add_im,
        Complex.mul_im] <;> rw [← Complex.ofReal_pow, Complex.ofReal_re] <;> ring

  have hTan (s : ℝ) (hs : s∈A.support) :
      A.tangent s=(G.E tip).o := by
    rw [hA] at hs ⊢
    exact (G.E tip).analyticSource_tangent
      (Sum.inr none)
      ((G.E tip).analyticSource_support
        (Sum.inr none) ▸ hs)

  -- Recover the unique actual native ray row.
  -- No new physical curve is chosen.

  obtain ⟨rows,hActiveCount,hInactiveCount,hFragments⟩ :=
    actual_native_ray_height_band_rows_with_fragments
      (G.E tip) tip hOut
      ⟨hα,hαβ.trans hβ⟩
      hAvoid hAttachY hLo hHi

  have hRow₀ (y : ℝ) (hy : y∈Ioo lo hi) :
      P y∈((G.E tip).analyticSource
        (Sum.inr none)).closedSource := by
    simpa only [←hA] using hRow y hy

  obtain ⟨j,_,_⟩ :=
    rows.complete (P α)
      (hRow₀ α ⟨hα,hαβ.trans hβ⟩)
      (by simpa only [P,cartPoint_im]
        using (show α∈Ioo lo hi from
          ⟨hα,hαβ.trans hβ⟩))

  have hActive :
      if tip then ((G.E tip).outRay 0).im≤α
      else α≤((G.E tip).outRay 0).im := by
    by_contra hn
    have hz := hInactiveCount hn
    have hj := j.isLt
    omega

  have hOne := hActiveCount hActive

  have hMatch (y : ℝ) (hy : y∈Ioo lo hi) :
      X mid y=rows.X j y := by
    obtain ⟨j',hj',_⟩ :=
      rows.complete (P y) (hRow₀ y hy)
        (by simpa only [P,cartPoint_im] using hy)
    have he : j'=j := Fin.ext (by
      have h₀ := j'.isLt
      have h₁ := j.isLt
      omega)
    simpa only [P,cartPoint_re,cartPoint_im,he] using hj'

  have hJetMatch (y : ℝ) (hy : y∈Ioo lo hi) :
      X₁ mid y=rows.X₁ j y := by
    have he : X mid =ᶠ[𝓝 y] rows.X j := by
      filter_upwards [Ioo_mem_nhds hy.1 hy.2]
        with v hv
      exact hMatch v hv
    exact (hDX mid y hy).unique
      ((rows.jet j y hy).1.congr_of_eventuallyEq he)

  obtain ⟨l,r,v,hSupp,hlr,_,_,_,hMon,hInv⟩ :=
    hFragments j

  rw [←hA] at hSupp hMon
  have hInvA (y : ℝ) (hy : y ∈ Ioo lo hi) :
      v y ∈ Ioo l r ∧ (A.point (v y)).im = y ∧
      A.point (v y) = cartPoint (rows.X j y) y ∧
      rows.X₁ j y = (A.tangent (v y)).re / (A.tangent (v y)).im ∧
      (A.tangent (v y)).im ≠ 0 ∧
      HasDerivAt v (A.tangent (v y)).im⁻¹ y := by
    simpa only [hA] using hInv y hy

  have hInvEq (y : ℝ) (hy : y∈Ioo lo hi) :
      v y=inv y := by
    have he := (hInvA y hy).2.1
    rw [hHeight] at he
    cases tip <;>
      simp only [inv,Bool.false_eq_true,if_false,
        if_true] at he ⊢ <;> linarith only [he]

  have hI (y : ℝ) (hy : y∈Ioo lo hi) :
      inv y∈Ioo l r ∧
      (A.point (inv y)).im=y ∧
      A.point (inv y)=P y ∧
      X₁ mid y=(A.tangent (inv y)).re/
        (A.tangent (inv y)).im ∧
      (A.tangent (inv y)).im≠0 := by
    obtain ⟨h₀,h₁,h₂,h₃,h₄,_⟩ := hInvA y hy
    rw [hInvEq y hy] at h₀ h₁ h₂ h₃ h₄
    exact ⟨h₀,h₁,
      by simpa only [P,←hMatch y hy] using h₂,
      (hJetMatch y hy).trans h₃,h₄⟩

  have hJet (s : ℝ) (hs : s∈Ioo l r) :
      HasDerivAt A.point (A.tangent s) s := by
    rw [hTan s (hSupp hs)]
    have he : A.point=(G.E tip).outRay :=
      funext hPoint
    rw [he]
    exact cauchyCircleOutRay_hasDerivAt
      (G.E tip).chart.tip (G.E tip).o
      (G.E tip).ρ s

  have hVC :
      ContinuousOn
        (fun s => (A.tangent s).im) (Ioo l r) := by
    refine (continuousOn_const : ContinuousOn
      (fun _ : ℝ => (G.E tip).o.im) (Ioo l r)).congr ?_
    intro s hs
    change (A.tangent s).im = (G.E tip).o.im
    rw [hTan s (hSupp hs)]

  have h01 : s₀ ≤ s₁ :=
    (min_le_left _ _).trans (le_max_left _ _)

  have hTrim (s : ℝ) (hs : s∈uIcc s₀ s₁) :
      s∈Ioo l r := by
    rw [uIcc_of_le h01] at hs
    exact ⟨
      (lt_min_iff.mpr ⟨
        (hI α (hY α ⟨le_rfl,hαβ.le⟩)).1.1,
        (hI β (hY β ⟨hαβ.le,le_rfl⟩)).1.1⟩
      ).trans_le hs.1,
      hs.2.trans_lt
        (max_lt_iff.mpr ⟨
          (hI α (hY α ⟨le_rfl,hαβ.le⟩)).1.2,
          (hI β (hY β ⟨hαβ.le,le_rfl⟩)).1.2⟩)⟩

  have hHeightTrim (s : ℝ) (hs : s∈uIcc s₀ s₁) :
      (A.point s).im∈Icc α β := by
    rw [uIcc_of_le h01] at hs
    rw [hHeight]
    cases tip
    · simp only [s₀,s₁,inv,Bool.false_eq_true,
        if_false] at hs ⊢
      have he : -b-ε^8-β≤ -b-ε^8-α := by
        linarith only [hαβ.le]
      rw [min_eq_right he,max_eq_left he] at hs
      exact ⟨by linarith only [hs.2],
        by linarith only [hs.1]⟩
    · simp only [s₀,s₁,inv,if_true] at hs ⊢
      have he : α-b-ε^8≤β-b-ε^8 := by
        linarith only [hαβ.le]
      rw [min_eq_left he,max_eq_right he] at hs
      exact ⟨by linarith only [hs.1],
        by linarith only [hs.2]⟩

  have hRound (s : ℝ) :
      inv (A.point s).im=s := by
    rw [hHeight]
    cases tip <;>
      simp only [inv,Bool.false_eq_true,if_false,
        if_true] <;> ring

  have hSame (s : ℝ) (hs : s∈uIcc s₀ s₁) :
      A.point s=P (A.point s).im := by
    have he :=
      (hI _ (hY _ (hHeightTrim s hs))).2.2.1
    rwa [hRound] at he

  -- B57 + B34: identify the actual completed
  -- rows, retaining the nontrivial native jump.

  have hXC (e : Fin (n+2)) :
      ContinuousOn (X e) (Icc α β) :=
    fun y hy =>
      (hDX e y (hY y hy)).continuousAt.continuousWithinAt

  have hOC (y : ℝ) (hy : y∈Icc α β) :
      StrictMono (fun e => X e y) :=
    hOrd y (hY y hy)

  have hValues (y : ℝ) (hy : y∈Icc α β) :
      ∃ Vp Vm : D8Row,
        West (P y)=Vp ∧ East (P y)=Vm ∧
        Vp=d8RowMul Vm (1+Δ (inv y)) := by
    obtain ⟨Vp,Vm,hW,hE,hJ⟩ := hBanks y hy
    have he (j : Fin 2) :=
      native_row_sorted_edge_values
        (fun z => H z j) X i hαβ hXC hOC hy
        (Vp.ofLp j) (Vm.ofLp j)
        ((tendsto_pi_nhds.mp hW) j)
        ((tendsto_pi_nhds.mp hE) j)
    exact ⟨Vp,Vm,
      (WithLp.ofLp_injective 2)
        (funext fun j => (he j).1),
      (WithLp.ofLp_injective 2)
        (funext fun j => (he j).2),hJ⟩

  have hJump (s : ℝ) (hs : s∈uIcc s₀ s₁) :
      Hp s=d8RowMul (Hm s) (1+Δ s) := by
    obtain ⟨Vp,Vm,hW,hE,hJ⟩ :=
      hValues _ (hHeightTrim s hs)
    change West (A.point s)=
      d8RowMul (East (A.point s)) (1+Δ s)
    rw [hSame s hs,hW,hE]
    simpa only [hRound] using hJ

  -- Continuity only on the common compact edge.
  -- This does not require either entire face
  -- to have been completed.

  let Edge := P '' Icc α β

  have hIndex : i.succ.castSucc=mid := Fin.ext rfl

  have hMapW : MapsTo P (Icc α β)
      (physicalClosedHorizontalStripFace
        X α β i.castSucc) := by
    intro y hy
    change (P y).im∈Icc α β ∧
      (P y).re∈Icc
        (X i.castSucc.castSucc (P y).im)
        (X mid (P y).im)
    simp only [P,cartPoint_im,cartPoint_re]
    exact ⟨hy,(hOC y hy).monotone
      (by change i.val ≤ i.val+1; omega),le_rfl⟩

  have hMapE : MapsTo P (Icc α β)
      (physicalClosedHorizontalStripFace
        X α β i.succ) := by
    intro y hy
    change (P y).im∈Icc α β ∧
      (P y).re∈Icc
        (X i.succ.castSucc (P y).im)
        (X i.succ.succ (P y).im)
    simp only [P,cartPoint_im,cartPoint_re,hIndex]
    exact ⟨hy,le_rfl,(hOC y hy).monotone
      (by change i.val+1 ≤ i.val+2; omega)⟩

  have hComplete (f : Fin (n+1))
      (hMap : MapsTo P (Icc α β)
        (physicalClosedHorizontalStripFace X α β f))
      (hTrace : ∀ y∈Icc α β, ∃ v : ℂ,
        Tendsto (fun z => H z k)
          (𝓝[physicalHorizontalStripFace X α β f]
            (P y)) (𝓝 v)) :
      ContinuousOn (fun z => (F f z).ofLp k) Edge := by

    change ContinuousOn
      (extendFrom (physicalHorizontalStripFace X α β f)
        (fun z => H z k)) Edge

    apply continuousOn_extendFrom
    · rintro z ⟨y,hy,rfl⟩
      exact physical_closed_band_face_subset_closure
        X hαβ f (hXC _) (hXC _)
        (fun t ht => hOC t ht
          (by change f.val<f.val+1; omega))
        (hMap hy)
    · rintro z ⟨y,hy,rfl⟩
      exact hTrace y hy

  have hCW :
      ContinuousOn (fun z => (West z).ofLp k) Edge := by
    apply hComplete i.castSucc hMapW
    intro y hy
    obtain ⟨Vp,Vm,hW,hE,hJ⟩ := hBanks y hy
    exact ⟨Vp.ofLp k,
      ((tendsto_pi_nhds.mp hW) k).mono_left
        (nhdsWithin_mono _ (fun z hz => hz.2.2))⟩

  have hCE :
      ContinuousOn (fun z => (East z).ofLp k) Edge := by
    apply hComplete i.succ hMapE
    intro y hy
    obtain ⟨Vp,Vm,hW,hE,hJ⟩ := hBanks y hy
    refine ⟨Vm.ofLp k,
      ((tendsto_pi_nhds.mp hE) k).mono_left
        (nhdsWithin_mono _ ?_)⟩
    intro z hz
    change X mid z.im<z.re
    rw [←hIndex]
    exact hz.2.1

  have hPC : ContinuousOn P (Icc α β) := by
    unfold P cartPoint
    exact
      (Complex.continuous_ofReal.comp_continuousOn
        (hXC mid)).add
        (continuousOn_const.mul
          Complex.continuous_ofReal.continuousOn)

  have hCart (y : ℝ) :
      P y=(X mid y:ℂ)+(y:ℂ)*I := by
    unfold P cartPoint
    ring

  let FW := fun z => (West z).ofLp k/(z-pole)
  let FE := fun z => (East z).ofLp k/(z-pole)

  have hDen := hPC.sub
    (continuousOn_const :
      ContinuousOn (fun _ : ℝ => pole) (Icc α β))

  have hNW : ContinuousOn
      (fun y => FW (P y)) (Icc α β) :=
    (hCW.comp hPC (fun y hy => ⟨y,hy,rfl⟩)).div
      hDen (fun y hy => sub_ne_zero.mpr (hMiss y hy))

  have hNE : ContinuousOn
      (fun y => FE (P y)) (Icc α β) :=
    (hCE.comp hPC (fun y hy => ⟨y,hy,rfl⟩)).div
      hDen (fun y hy => sub_ne_zero.mpr (hMiss y hy))

  have hVel : ContinuousOn
      (fun y : ℝ => (X₁ mid y:ℂ)+I) (Icc α β) :=
    (Complex.continuous_ofReal.comp_continuousOn
      hX₁).add continuousOn_const

  have hC : ContinuousOn
      (fun y : ℝ => ((X₁ mid y:ℂ)+I)*
        (FW ((X mid y:ℂ)+(y:ℂ)*I)-
         FE ((X mid y:ℂ)+(y:ℂ)*I))) (Icc α β) := by
    intro y hy
    have H : ContinuousWithinAt
        (fun t : ℝ => ((X₁ mid t:ℂ)+I)*(FW (P t)-FE (P t)))
        (Icc α β) y :=
      (hVel y hy).mul ((hNW y hy).sub (hNE y hy))
    simpa only [hCart] using H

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
      hCircle src Hm Hp Δ West East pole k
      hα hαβ hβ (X mid) (X₁ mid) inv
      hMon hJet hVC hI hC hJump
      (by simpa only [hCart, FW] using hIW)
      (by simpa only [hCart, FE] using hIE)

  have hStart : inv α∈uIcc s₀ s₁ := by
    rw [uIcc_of_le h01]
    exact ⟨min_le_left _ _,le_max_left _ _⟩

  have hT :
      (A.tangent (inv α)).im=orient := by
    rw [hTan _ (hSupp (hTrim _ hStart)),
      hOut,hOrient]
    cases tip <;> simp [sideSign]

  have hPositive : 0<orient*τ := by
    have he := hSign (inv α) hStart
    rw [hT,mul_comm] at he
    exact he

  have hFinal := hFlux (by
    intro s hs
    have J : 0 < d8StoppedContourOrientation circle
        (fun _ => d8StoppedLipParent_direction) src.fst * τ := hPositive
    simp only [if_pos J, Hp, Hm, A, and_self])

  rw [hIndex]
  exact hFinal.symm

end
end Nuttall.DeficitII
