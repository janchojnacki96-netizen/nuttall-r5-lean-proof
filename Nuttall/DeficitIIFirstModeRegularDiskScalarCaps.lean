import Nuttall.DeficitIMellinCompactScalarEnvelope

namespace Nuttall.DeficitII
open Nuttall.DeficitI Complex Set Metric Filter TruncatedDeformation CurvedRoot LowerEndpointGraph
open PhysicalPhaseAdapter OuterLog
open scoped ComplexConjugate Topology
noncomputable section

/-- Common fixed-order size bounds for the actual scalar phases on both
physical sheets, with no continuity assumption across the cut. The
Mellin-weight estimate of the compact lemma is deliberately unused. -/
theorem firstMode_regular_disk_scalar_caps
    {a b u h R lam d ε : ℝ} {χ : ℝ → ℝ} (q : ℕ) (ℓ w₀ : ℂ)
    (hu : 0 < u) (hb : 0 < b) (hd : 0 < d)
    (hIm : w₀.im ≠ 0) (hA : w₀ ≠ cartPoint a b) (hB : w₀ ≠ cartPoint a (-b))
    (hClear : 128 < d*w₀.re) :
    let G := fun z => localG u h R lam ε z (rootSheet a u z (curvedRoot a b χ z))
    let φ := fun z => phaseWithRoot a u h R lam ε z (curvedRoot a b χ z)
    ∃ Am Ap R₀ Φ : ℝ, ∀ᶠ w in 𝓝 w₀, ∀ (lower : Bool),
      let wp := if lower then conj w else w
      ‖Complex.exp (-((q:ℂ)*(G wp-ℓ/2)))‖ ≤ Am ∧
      ‖Complex.exp ((q:ℂ)*(G wp-ℓ/2))‖ ≤ Ap ∧
      ‖curvedRoot a b χ wp‖ ≤ R₀ ∧ ‖φ wp‖ ≤ Φ := by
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
  have hProd : Continuous (fun z : ℂ => (z-cartPoint a b)*(z-cartPoint a (-b))) :=
    (continuous_id.sub continuous_const).mul (continuous_id.sub continuous_const)
  obtain ⟨C,hC⟩ := hK.bddAbove_image hProd.norm.continuousOn
  refine ⟨Am,Ap,max 1 C,Pφ,?_⟩
  filter_upwards [ball_mem_nhds w₀ ht] with w hw
  have hwK : w ∈ K := Or.inl (ball_subset_closedBall hw)
  have hwc : conj w ∈ closedBall (conj w₀) t := by
    rw [mem_closedBall,dist_eq_norm,← map_sub,Complex.norm_conj]
    have hwd : dist w w₀ < t := mem_ball.mp hw
    rw [dist_eq_norm] at hwd
    exact hwd.le
  intro lower wp
  have hwp : wp ∈ K := by
    cases lower
    · exact hwK
    · exact Or.inr hwc
  have hp := hM wp hwp
  have hSq : (curvedRoot a b χ wp)^2 = (wp-cartPoint a b)*(wp-cartPoint a (-b)) :=
    curvedRoot_square (χ:=χ) (hPhys wp hwp).2.1 (hPhys wp hwp).2.2.1
  have hNorm : ‖curvedRoot a b χ wp‖^2 ≤ C := by
    rw [← norm_pow,hSq]
    exact hC (mem_image_of_mem _ hwp)
  have hRoot : ‖curvedRoot a b χ wp‖ ≤ max 1 C := by
    by_contra! h
    have h1 : 1 < ‖curvedRoot a b χ wp‖ := (le_max_left _ _).trans_lt h
    have h2 : C < ‖curvedRoot a b χ wp‖ := (le_max_right _ _).trans_lt h
    nlinarith only [h1,h2,hNorm,mul_pos (sub_pos.mpr h1) (zero_lt_one.trans h1)]
  exact ⟨hp.1,hp.2.1,hRoot,hp.2.2.2⟩

end
end Nuttall.DeficitII
