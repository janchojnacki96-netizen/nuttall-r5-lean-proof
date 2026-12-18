import Nuttall.DeficitIMellinCompactScalarEnvelope
import Nuttall.DeficitIPhysicalTipHBoundedFactors

namespace Nuttall.DeficitI
open Complex Set Metric Filter TruncatedDeformation CurvedRoot LowerEndpointGraph
open PhysicalPhaseAdapter OuterLog Airy Airy.Saddle
open scoped ComplexConjugate Topology Matrix Matrix.Norms.Operator
noncomputable section

/-- One compact pair of actual ambient disks controls both selected
physical sheets and the positive exponential in the exit shear.
No cut-side continuity or sector selection is assumed. -/
theorem actual_regular_node_ambient_scalar_exit_caps
    {a b u h R lam d ε : ℝ} {χ : ℝ → ℝ} (q : ℕ) (ℓ w₀ : ℂ)
    (hu : 0 < u) (hb : 0 < b) (hd : 0 < d)
    (hIm : w₀.im ≠ 0) (hA : w₀ ≠ cartPoint a b) (hB : w₀ ≠ cartPoint a (-b))
    (hClear : 128 < d*w₀.re) :
    let G := fun z => localG u h R lam ε z (rootSheet a u z (curvedRoot a b χ z))
    let φ := fun z => phaseWithRoot a u h R lam ε z (curvedRoot a b χ z)
    ∃ Aminus Aplus V E : ℝ, ∀ᶠ w in 𝓝 w₀,
      ‖Complex.exp (-((q:ℂ)*(G w-ℓ/2)))‖ ≤ Aminus ∧
      ‖Complex.exp ((q:ℂ)*(G w-ℓ/2))‖ ≤ Aplus ∧
      ‖(Complex.exp (weightLog d w))⁻¹ * Complex.exp (-((q:ℂ)*φ w))‖ ≤ V ∧
      ∀ (lower inside : Bool),
        let wp := if lower then conj w else w
        ‖if inside then d7ExitShear
          (-d7ExitCoefficient (Complex.exp (weightLog d wp)) (φ wp) (q:ℝ))
          else (1:Mat)‖ ≤ E := by
  intro G φ
  let D := {z : ℂ | z.im ≠ 0 ∧ z ≠ cartPoint a b ∧ z ≠ cartPoint a (-b) ∧ 128 < d*z.re}
  have hD : IsOpen D :=
    (isOpen_ne_fun Complex.continuous_im continuous_const).inter
      (isOpen_ne_fun continuous_id continuous_const |>.inter
        ((isOpen_ne_fun continuous_id continuous_const).inter
          (isOpen_lt continuous_const (continuous_const.mul Complex.continuous_re))))
  have hW : w₀ ∈ D := ⟨hIm,hA,hB,hClear⟩
  have hconj (v : ℝ) : conj (cartPoint a v) = cartPoint a (-v) := by
    apply Complex.ext
    · simp only [Complex.conj_re,cartPoint_re]
    · simp only [Complex.conj_im,cartPoint_im]
  have hV : conj w₀ ∈ D := by
    refine ⟨by simpa only [Complex.conj_im,neg_ne_zero] using hIm,?_,?_,?_⟩
    · intro e
      have H := congrArg (conj : ℂ → ℂ) e
      rw [Complex.conj_conj,hconj] at H
      exact hB H
    · intro e
      have H := congrArg (conj : ℂ → ℂ) e
      rw [Complex.conj_conj,hconj,neg_neg] at H
      exact hA H
    · simpa only [Complex.conj_re] using hClear
  obtain ⟨r,hr,hrD⟩ := Metric.isOpen_iff.mp hD w₀ hW
  obtain ⟨s,hs,hsD⟩ := Metric.isOpen_iff.mp hD (conj w₀) hV
  let t := min r s/2
  have ht : 0 < t := div_pos (lt_min hr hs) (by norm_num)
  have htr : t < r := by
    have hq := min_le_left r s
    dsimp only [t]
    linarith
  have hts : t < s := by
    have hq := min_le_right r s
    dsimp only [t]
    linarith
  let K := closedBall w₀ t ∪ closedBall (conj w₀) t
  have hK : IsCompact K := (isCompact_closedBall _ _).union (isCompact_closedBall _ _)
  have hKD : K ⊆ D := by
    rintro z (hz|hz)
    · exact hrD (mem_ball.mpr ((mem_closedBall.mp hz).trans_lt htr))
    · exact hsD (mem_ball.mpr ((mem_closedBall.mp hz).trans_lt hts))
  have hPhys (z : ℂ) (hz : z ∈ K) :
      z.im≠0 ∧ z≠cartPoint a b ∧ z≠cartPoint a (-b) ∧ 128≤d*z.re :=
    ⟨(hKD hz).1,(hKD hz).2.1,(hKD hz).2.2.1,(hKD hz).2.2.2.le⟩
  obtain ⟨Am,Ap,V,Pφ,hM⟩ :=
    exists_actual_mellin_scalar_and_phase_caps_on_compact
      (h:=h) (R:=R) (lam:=lam) (ε:=ε) (χ:=χ) q ℓ hK hu hb hd hPhys
  have hWeight : ContinuousOn (fun w => ‖weightLog d w‖) K :=
    fun z hz => (weightLog_hasDerivAt hd (hPhys z hz).2.2.2).continuousAt.norm.continuousWithinAt
  obtain ⟨C,hC⟩ := hK.bddAbove_image hWeight
  refine ⟨Am,Ap,V,1+Real.exp C*Real.exp ((q:ℝ)*Pφ),?_⟩
  filter_upwards [ball_mem_nhds w₀ ht] with w hw
  have hwK : w∈K := Or.inl (ball_subset_closedBall hw)
  have hwc : conj w∈closedBall (conj w₀) t := by
    rw [mem_closedBall,dist_eq_norm,← map_sub,Complex.norm_conj]
    have hwd : dist w w₀ < t := mem_ball.mp hw
    rw [dist_eq_norm] at hwd
    exact hwd.le
  have H := hM w hwK
  refine ⟨H.1,H.2.1,H.2.2.1,?_⟩
  intro lower inside wp
  have hwp : wp ∈ K := by
    cases lower
    · exact hwK
    · exact Or.inr hwc
  have hL : ‖weightLog d wp‖ ≤ C :=
    hC (mem_image_of_mem (fun z => ‖weightLog d z‖) hwp)
  have hφ : ‖φ wp‖ ≤ Pφ := (hM wp hwp).2.2.2
  exact physicalTip_exit_inverse_norm_le q inside hL hφ

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_regular_node_ambient_scalar_exit_caps
