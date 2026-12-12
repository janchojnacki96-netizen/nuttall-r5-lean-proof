import Nuttall.DeficitIActualAugmentedOrderedHeightBand
import Nuttall.DeficitIOpenedLipGraphNormalSides
import Nuttall.DeficitIActualStoppedHSortedEdgeOrdinaryBanks

namespace Nuttall.DeficitI
open Complex Set Filter TruncatedDeformation
open scoped Topology
noncomputable section

/-- A directed normal of a literal native source tends to the
strict sorted physical side determined by ε times its signed
height velocity. This also covers a decreasing fragment and the
lower ray without interchanging their native orientation. -/
theorem actual_stopped_native_sorted_normal_side_filter
    (E : Bool → CauchyLensEndpointAssemblyData)
    (M : Bool → D8StoppedLipParent → CauchyAnalyticSource) (R : D8StoppedArcRefinement M)
    (j : D8StoppedArcIndex E M R) (s σ : ℝ)
    (X : ℝ → ℝ) (xp : ℝ) :
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E M R) j
    let P := A.point s
    let v := A.tangent s
    let side := {z : ℂ | if 0<σ*v.im then z.re<X z.im else X z.im<z.re}
    P.re=X P.im → HasDerivAt X xp P.im → v.re=xp*v.im → σ*v.im≠0 →
    Tendsto (openedLipPhysicalNormal P v σ) (𝓝[>] (0:ℝ)) (𝓝[side] P) := by
  intro A P v side hAt hD hTan hNZ
  classical
  let gap := fun t : ℝ => (openedLipPhysicalNormal P v σ t).re-
    X (openedLipPhysicalNormal P v σ t).im
  let slope := -σ*(v.im*(1+xp^2))
  have hZero : gap 0=0 := by simp [gap,openedLipPhysicalNormal,hAt]
  have hDer : HasDerivAt gap slope 0 := openedLipPhysicalNormal_graphGap_hasDerivAt hD hTan σ
  have hpos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0<t := self_mem_nhdsWithin
  have hSide : ∀ᶠ t in 𝓝[>] (0:ℝ), openedLipPhysicalNormal P v σ t ∈ side := by
    have hP : 0<1+xp^2 := by positivity
    by_cases hs : 0<σ*v.im
    · have hp : slope<0 := by
        change -σ*(v.im*(1+xp^2))<0
        nlinarith only [mul_pos hs hP]
      have hn := hDer.tendsto_slope_zero_right.eventually (Iio_mem_nhds hp)
      filter_upwards [hpos,hn] with t ht hh
      change t⁻¹ • (gap (0+t)-gap 0)<0 at hh
      rw [zero_add,hZero,sub_zero,smul_eq_mul] at hh
      have h := mul_lt_mul_of_pos_left hh ht
      rw [←mul_assoc,mul_inv_cancel₀ ht.ne',one_mul,mul_zero] at h
      change (if 0<σ*v.im then (openedLipPhysicalNormal P v σ t).re<X (openedLipPhysicalNormal P v σ t).im
        else X (openedLipPhysicalNormal P v σ t).im<(openedLipPhysicalNormal P v σ t).re)
      rw [if_pos hs]
      exact sub_neg.mp h
    · have hp : 0<slope := by
        have hn : σ*v.im<0 := lt_of_le_of_ne (le_of_not_gt hs) hNZ
        change 0 < -σ*(v.im*(1+xp^2))
        nlinarith only [mul_neg_of_neg_of_pos hn hP]
      have hn := hDer.tendsto_slope_zero_right.eventually (Ioi_mem_nhds hp)
      filter_upwards [hpos,hn] with t ht hh
      change 0 < t⁻¹ • (gap (0+t)-gap 0) at hh
      rw [zero_add,hZero,sub_zero,smul_eq_mul] at hh
      have h := mul_lt_mul_of_pos_left hh ht
      rw [←mul_assoc,mul_inv_cancel₀ ht.ne',one_mul,mul_zero] at h
      change (if 0<σ*v.im then _ else _)
      rw [if_neg hs]
      exact sub_pos.mp h
  exact le_inf (openedLipPhysicalNormal_tendsto P v σ) (tendsto_principal.mpr hSide)


/-- Actual C/D signed probes (ordinary or a certified common
sequence) read exactly the completed west/east face value.  The
sequence is only composed with a full ordinary side limit. -/
theorem actual_stopped_H_sorted_native_probe_value_eq_completed_face
    {ξ : Type*} {l : Filter ξ} [l.NeBot] (probe : ξ → ℝ)
    (hp : Tendsto probe l (𝓝[>] (0:ℝ)))
    (E : Bool → CauchyLensEndpointAssemblyData) (Q : LensCommonCollar.Scales)
    (F : Bool → ℂ → ℂ) (q p : ℕ) (a b u h R₀ lam d ε ρ : ℝ)
    (χ : ℝ → ℝ) (c : Fin p → ℂ) (ell : ℂ)
    (M : Bool → D8StoppedLipParent → CauchyAnalyticSource) (R : D8StoppedArcRefinement M)
    (j : D8StoppedArcIndex E M R) (s σ τ : ℝ)
    (hτ : τ=1 ∨ τ= -1) (hσ : σ≠0)
    (k : Fin 2) {n : ℕ} (X X₁ : Fin (n+2) → ℝ → ℝ) (i : Fin n)
    {α β : ℝ} (hαβ : α<β)
    (hX : ∀ e, ContinuousOn (X e) (Icc α β))
    (hO : ∀ t∈Icc α β, StrictMono (fun e => X e t))
    (west east native : ℂ) :
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E M R) j
    let P := A.point s
    let v := A.tangent s
    let mid := i.castSucc.succ
    let H := fun z => (d8ActualStoppedH E Q F q p a b u h R₀ lam d ε ρ χ c ell z).ofLp k
    let GW := extendFrom (physicalHorizontalStripFace X α β i.castSucc) H
    let GE := extendFrom (physicalHorizontalStripFace X α β i.succ) H
    P.im∈Icc α β → P.re=X mid P.im →
    HasDerivAt (X mid) (X₁ mid P.im) P.im →
    v.re = X₁ mid P.im * v.im → 0<τ*v.im →
    Tendsto H (𝓝[{z : ℂ | z.re<X mid z.im}] P) (𝓝 west) →
    Tendsto H (𝓝[{z : ℂ | X mid z.im<z.re}] P) (𝓝 east) →
    Tendsto (fun x => H (openedLipPhysicalNormal P v σ (probe x))) l (𝓝 native) →
    native = if 0<σ*τ then GW P else GE P := by
  intro A P v mid H GW GE hy hx hD hTan hPos hW hE hNative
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
  have hWE := actual_stopped_H_sorted_edge_values_of_ordinary_banks E Q F q p
    a b u h R₀ lam d ε ρ χ c ell k X i hαβ hX hO hy west east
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

end
end Nuttall.DeficitI
