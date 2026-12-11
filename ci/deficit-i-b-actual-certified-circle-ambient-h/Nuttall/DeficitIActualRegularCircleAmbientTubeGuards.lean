import Nuttall.DeficitIPhysicalMomentSourceGeometry
import Nuttall.DeficitIPhysicalCutClearance

namespace Nuttall.DeficitI
open Complex Set Metric Filter TruncatedDeformation CurvedRoot PhysicalCutClearance
open scoped ComplexConjugate Topology
noncomputable section

/-- The original source contains K, and conjugation of an off-source
point cannot hit K on the actual even graph. Hence every point of
either nearby actual bank obeys the off-K physical tube and two-tip
separation guards, including near a finite regular source contact. -/
theorem actual_regular_circle_ambient_tube_tip_guards
    {a b ρ M : ℝ} {χ : ℝ → ℝ} (lower : Bool) {w₀ : ℂ}
    (hρ : 0 < ρ) (hρb : ρ < b) (hM : 1 < M)
    (hEnds : χ (-b)=a ∧ χ b=a) (hEven : ∀ y ∈ Ioo (-b) b, χ (-y)=χ y)
    (hCircle : ‖w₀-cartPoint a (if !lower then b else -b)‖=ρ) :
    ∀ᶠ w in 𝓝 w₀, w ∉ range (physicalMomentPoint a b χ) →
      let wp := if lower then conj w else w
      ∀ v ∈ ({w,wp} : Set ℂ), v ∈ physicalCutTube (curvedCut b χ) (M*ρ) ∧
        v ∉ curvedCut b χ ∧ ρ/2 ≤ ‖v-cartPoint a b‖ ∧ ρ/2 ≤ ‖v-cartPoint a (-b)‖ ∧
        ‖v-cartPoint a b‖ ≤ 4*b ∧ ‖v-cartPoint a (-b)‖ ≤ 4*b := by
  let A := cartPoint a b
  let B := cartPoint a (-b)
  let C := if !lower then A else B
  let D := if !lower then B else A
  have hb : 0 < b := hρ.trans hρb
  have hACut : A ∈ curvedCut b χ := by
    change (cartPoint a b).im ∈ Icc (-b) b ∧ (cartPoint a b).re = χ (cartPoint a b).im
    rw [cartPoint_im,cartPoint_re,hEnds.2]
    exact ⟨⟨by linarith,le_rfl⟩,rfl⟩
  have hBCut : B ∈ curvedCut b χ := by
    change (cartPoint a (-b)).im ∈ Icc (-b) b ∧ (cartPoint a (-b)).re = χ (cartPoint a (-b)).im
    rw [cartPoint_im,cartPoint_re,hEnds.1]
    exact ⟨⟨le_rfl,by linarith⟩,rfl⟩
  have hC : C ∈ curvedCut b χ := by cases lower <;> assumption
  have hD : D ∈ curvedCut b χ := by cases lower <;> assumption
  have hAB : ‖A-B‖=2*b := by
    have H : A-B=((2*b:ℝ):ℂ)*I := by
      simp only [A,B,cartPoint]
      push_cast
      ring
    rw [H,norm_mul,Complex.norm_I,mul_one,Complex.norm_of_nonneg (by linarith)]
  have hC0 : ‖w₀-C‖=ρ := by cases lower <;> exact hCircle
  have hDC : ‖D-C‖=2*b := by
    cases lower
    · exact (norm_sub_rev B A).trans hAB
    · exact hAB
  have hCConj : conj C=D := by
    have H (v : ℝ) : conj (cartPoint a v)=cartPoint a (-v) := by
      apply Complex.ext <;> simp only [Complex.conj_re,Complex.conj_im,cartPoint_re,cartPoint_im]
    cases lower
    · exact H b
    · change conj (cartPoint a (-b)) = cartPoint a b
      simpa only [neg_neg] using H (-b)
  have hDConj : conj D=C := by rw [← hCConj,Complex.conj_conj]
  have hEvenClosed (y : ℝ) (hy : y ∈ Icc (-b) b) : χ (-y)=χ y := by
    rcases eq_or_lt_of_le hy.1 with he|hl
    · rw [← he,neg_neg,hEnds.1,hEnds.2]
    · rcases eq_or_lt_of_le hy.2 with he|hu
      · rw [he,hEnds.1,hEnds.2]
      · exact hEven y ⟨hl,hu⟩
  have hConjCut (z : ℂ) (hz : conj z ∈ curvedCut b χ) : z ∈ curvedCut b χ := by
    change -(z.im) ∈ Icc (-b) b ∧ z.re=χ (-z.im) at hz
    have hI : z.im ∈ Icc (-b) b := ⟨by linarith [hz.1.2],by linarith [hz.1.1]⟩
    exact ⟨hI,hz.2.trans (hEvenClosed _ hI)⟩
  have hIncl : curvedCut b χ ⊆ range (physicalMomentPoint a b χ) := by
    rw [physicalMomentPoint_range_eq hEnds]
    exact Set.subset_union_left
  let s := min (ρ/2) ((M*ρ-ρ)/2)
  have hs : 0 < s := lt_min (by positivity)
    (div_pos (by nlinarith [mul_pos (sub_pos.mpr hM) hρ]) (by norm_num))
  have hNr := ball_mem_nhds w₀ hs
  filter_upwards [hNr] with w hw
  intro hOff wp
  have hwΔ : ‖w-w₀‖ < s := by
    simpa only [mem_ball,dist_eq_norm] using hw
  have hClo : ρ/2 ≤ ‖w-C‖ := by
    have H := norm_add_le (w₀-w) (w-C)
    rw [sub_add_sub_cancel,norm_sub_rev w₀ w,hC0] at H
    linarith [show s ≤ ρ/2 from min_le_left _ _]
  have hChi : ‖w-C‖ < ρ+s := by
    have H := norm_add_le (w-w₀) (w₀-C)
    rw [sub_add_sub_cancel,hC0] at H
    linarith
  have hDlo : ρ/2 ≤ ‖w-D‖ := by
    have H := norm_add_le (D-w) (w-C)
    rw [sub_add_sub_cancel,norm_sub_rev D w,hDC] at H
    linarith [show s ≤ ρ/2 from min_le_left _ _]
  have hDhi : ‖w-D‖ ≤ 4*b := by
    have H := norm_add_le (w-C) (C-D)
    rw [sub_add_sub_cancel,norm_sub_rev C D,hDC] at H
    linarith [show s ≤ ρ/2 from min_le_left _ _]
  have hCcap : ‖w-C‖ ≤ 4*b := by
    linarith [show s ≤ ρ/2 from min_le_left _ _]
  have hCtube : ‖w-C‖ < M*ρ := by
    have H : s ≤ (M*ρ-ρ)/2 := min_le_right _ _
    nlinarith [mul_pos (sub_pos.mpr hM) hρ]
  have hWtube : w ∈ physicalCutTube (curvedCut b χ) (M*ρ) := by
    change infDist w (curvedCut b χ) < M*ρ
    exact ((infDist_le_dist_of_mem hC).trans_eq (dist_eq_norm w C)).trans_lt hCtube
  have hconjC : ‖conj w-D‖=‖w-C‖ := by rw [← hCConj,← map_sub,Complex.norm_conj]
  have hconjD : ‖conj w-C‖=‖w-D‖ := by rw [← hDConj,← map_sub,Complex.norm_conj]
  have hWV : conj w ∈ physicalCutTube (curvedCut b χ) (M*ρ) := by
    change infDist (conj w) (curvedCut b χ) < M*ρ
    have H := infDist_le_dist_of_mem hD (x:=conj w)
    rw [dist_eq_norm,hconjC] at H
    exact H.trans_lt hCtube
  intro v hv
  rcases (show v=w ∨ v=wp by simpa only [mem_insert_iff,mem_singleton_iff] using hv) with he|he
  · subst v
    refine ⟨hWtube,fun hk => hOff (hIncl hk),?_⟩
    cases lower
    · exact ⟨hClo,hDlo,hCcap,hDhi⟩
    · exact ⟨hDlo,hClo,hDhi,hCcap⟩
  · subst v
    cases lower
    · exact ⟨hWtube,fun hk => hOff (hIncl hk),hClo,hDlo,hCcap,hDhi⟩
    · refine ⟨hWV,fun hk => hOff (hIncl (hConjCut w hk)),?_⟩
      change ρ/2 ≤ ‖conj w-D‖ ∧ ρ/2 ≤ ‖conj w-C‖ ∧
        ‖conj w-D‖ ≤ 4*b ∧ ‖conj w-C‖ ≤ 4*b
      rw [hconjC,hconjD]
      exact ⟨hClo,hDlo,hCcap,hDhi⟩

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_regular_circle_ambient_tube_tip_guards
