import Nuttall.DeficitICauchyPhysicalBandTrueEdgeAdjacency
import Nuttall.DeficitIOpenedLipGraphNormalSides
import Nuttall.DeficitICauchyNativeCentralMiddlePaneJump

namespace Nuttall.DeficitI
open Complex Set Filter TruncatedDeformation LensEndpointAngles
open scoped Topology
noncomputable section

set_option maxHeartbeats 1400000 in
/-- Exact two incident faces for the physical normal of one true
native turn fragment in its ordered regular-height band. Native
arc traversal can ascend or descend: the actual D8 sign is applied
before deciding which ordered face contributes the plus bank. -/
theorem actual_native_turn_fragment_signed_incident_faces
    (E : Bool→CauchyLensEndpointAssemblyData)
    (M : Bool→D8StoppedLipParent→CauchyAnalyticSource) (R : D8StoppedArcRefinement M)
    (circle : Bool→ℝ) (kind : Bool→D8StoppedLipParent→D8StoppedContinuationDirection)
    (bank tip : Bool) (i : Fin (R bank (.inl (tip,false))).cells.count)
    (s : ℝ) {n : ℕ} (x : Fin (n+2)→ℝ→ℝ) (e : Fin n)
    {a b xp : ℝ}
    (hC : ∀ f, ContinuousOn (x f) (Ioo a b))
    (hOrder : ∀ y∈Ioo a b, StrictMono (fun f => x f y)) :
    let j : D8StoppedArcIndex E M R := ⟨.inr (bank,.inl (tip,false)),i⟩
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E M R) j
    let p := A.point s
    let v := A.tangent s
    let σ := d8StoppedContourOrientation circle kind j.1
    let mid := e.succ.castSucc
    p.im∈Ioo a b → p.re=x mid p.im →
    HasDerivAt (x mid) xp p.im → v.re=xp*v.im →
    σ*v.im≠0 →
    let plusFace := if 0<σ*v.im then e.castSucc else e.succ
    let minusFace := if 0<σ*v.im then e.succ else e.castSucc
    (∀ᶠ h : ℝ in 𝓝[>] (0:ℝ),
      p+(((σ*h:ℝ):ℂ)*I)*v ∈ physicalHorizontalStripFace x a b plusFace) ∧
    (∀ᶠ h : ℝ in 𝓝[>] (0:ℝ),
      p+((((-σ)*h:ℝ):ℂ)*I)*v ∈ physicalHorizontalStripFace x a b minusFace) := by
  intro j A p v σ mid hY hP hX hTan hNZ plusFace minusFace
  have hp : cartPoint (x mid p.im) p.im=p := by
    apply Complex.ext
    · rw [cartPoint_re,hP]
    · exact cartPoint_im _ _
  have hAdj := physical_ordered_band_true_edge_adjacent_faces hY hC hOrder e
  change (∀ᶠ w in 𝓝 (cartPoint (x mid p.im) p.im), _) at hAdj
  rw [hp] at hAdj
  let gap (d t : ℝ) := (openedLipPhysicalNormal p v d t).re -
    x mid (openedLipPhysicalNormal p v d t).im
  have hz (d : ℝ) : gap d 0=0 := by simp [gap,openedLipPhysicalNormal,hP]
  have hpos : ∀ᶠ t in 𝓝[>] (0:ℝ), (0:ℝ)<t := self_mem_nhdsWithin
  have hDer (d : ℝ) : HasDerivAt (gap d) (-d*(v.im*(1+xp^2))) 0 :=
    openedLipPhysicalNormal_graphGap_hasDerivAt hX hTan d
  have hGapNeg (d : ℝ) (hd : 0<d*v.im) :
      ∀ᶠ t in 𝓝[>] (0:ℝ), gap d t<0 := by
    have h' : -d*(v.im*(1+xp^2))<0 := by
      nlinarith only [mul_pos hd (show 0 < (1+xp^2:ℝ) by positivity)]
    have hl := (hDer d).tendsto_slope_zero_right.eventually (Iio_mem_nhds h')
    filter_upwards [hpos,hl] with t ht hg
    change t⁻¹ • (gap d (0+t)-gap d 0)<0 at hg
    rw [zero_add,hz,sub_zero,smul_eq_mul] at hg
    have hh := mul_lt_mul_of_pos_left hg ht
    rwa [←mul_assoc,mul_inv_cancel₀ ht.ne',one_mul,mul_zero] at hh
  have hGapPos (d : ℝ) (hd : d*v.im<0) :
      ∀ᶠ t in 𝓝[>] (0:ℝ), 0<gap d t := by
    have h' : 0< -d*(v.im*(1+xp^2)) := by
      nlinarith only [mul_neg_of_neg_of_pos hd (show 0<(1+xp^2:ℝ) by positivity)]
    have hl := (hDer d).tendsto_slope_zero_right.eventually (Ioi_mem_nhds h')
    filter_upwards [hpos,hl] with t ht hg
    change 0<t⁻¹ • (gap d (0+t)-gap d 0) at hg
    rw [zero_add,hz,sub_zero,smul_eq_mul] at hg
    have hh := mul_lt_mul_of_pos_left hg ht
    rwa [←mul_assoc,mul_inv_cancel₀ ht.ne',one_mul,mul_zero] at hh
  have hAdjAt (d : ℝ) := (openedLipPhysicalNormal_tendsto p v d).eventually hAdj
  by_cases hUp : 0<σ*v.im
  · have hDn : (-σ)*v.im<0 := by rw [neg_mul]; exact neg_neg_of_pos hUp
    have hPF : plusFace=e.castSucc := if_pos hUp
    have hMF : minusFace=e.succ := if_pos hUp
    rw [hPF,hMF]
    constructor
    · filter_upwards [hAdjAt σ,hGapNeg σ hUp] with t ht h
      exact ht.2.1.mp (sub_neg.mp h)
    · filter_upwards [hAdjAt (-σ),hGapPos (-σ) hDn] with t ht h
      exact ht.2.2.1.mp (sub_pos.mp h)
  · have hDn : σ*v.im<0 := lt_of_le_of_ne (le_of_not_gt hUp) hNZ
    have hUp' : 0<(-σ)*v.im := by rw [neg_mul]; exact neg_pos.mpr hDn
    have hPF : plusFace=e.succ := if_neg hUp
    have hMF : minusFace=e.castSucc := if_neg hUp
    rw [hPF,hMF]
    constructor
    · filter_upwards [hAdjAt σ,hGapPos σ hDn] with t ht h
      exact ht.2.2.1.mp (sub_pos.mp h)
    · filter_upwards [hAdjAt (-σ),hGapNeg (-σ) hUp'] with t ht h
      exact ht.2.1.mp (sub_neg.mp h)

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_native_turn_fragment_signed_incident_faces
