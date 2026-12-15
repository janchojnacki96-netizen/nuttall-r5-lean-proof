import Nuttall.DeficitIIFirstModeActualRegularDiskAmbient
import Nuttall.DeficitIPhysicalMomentSourceGeometry

namespace Nuttall.DeficitII
open Complex Metric Set Filter Nuttall.DeficitI TruncatedDeformation HomogeneousRow
open LowerEndpointGraph CurvedRoot LensCommonCollar PhysicalCutClearance
open scoped Topology ComplexConjugate
noncomputable section

/-- Recover the local nonreal, reflected, opposite-disk and logarithm
guards from the exact selected disk and the physical tube domain. -/
theorem firstMode_regular_disk_geometry_receipt
    (stop : D10ActualStoppedContour)
    {a b d ρ s M : ℝ} {χ : ℝ → ℝ} {w₀ : ℂ}
    (lower : Bool)
    (hs : 0 < s) (hsρ : s ≤ ρ) (hρb : ρ < b) (hM : 1 < M)
    (hEnds : χ (-b)=a ∧ χ b=a)
    (hTips : ∀ t : Bool, (stop.E t).chart.tip = cartPoint a (if t then b else -b))
    (hRadii : ∀ t : Bool, (stop.E t).ρ = ρ)
    (hCircle : ‖w₀-cartPoint a (if !lower then b else -b)‖=s)
    (hDomain : physicalCutTube (curvedCut b χ) (M*ρ) ⊆ firstModeLogDomain d) :
    ‖(if lower then conj w₀ else w₀)-cartPoint a b‖=s ∧
      w₀.im ≠ 0 ∧ w₀ ≠ cartPoint a b ∧ w₀ ≠ cartPoint a (-b) ∧
      w₀ ∈ firstModeLogDomain d ∧
      (stop.E (!(!lower))).ρ < ‖w₀-(stop.E (!(!lower))).chart.tip‖ := by
  let A := cartPoint a b
  let B := cartPoint a (-b)
  let C := if !lower then A else B
  let D := if !lower then B else A
  have hb : 0 < b := (hs.trans_le hsρ).trans hρb
  have hC : ‖w₀-C‖=s := by cases lower <;> exact hCircle
  have hCA : (conj : ℂ → ℂ) B = A := by
    apply Complex.ext
    · simp [A,B,cartPoint_re]
    · simp [A,B,cartPoint_im]
  have hRef : ‖(if lower then conj w₀ else w₀)-A‖=s := by
    cases lower
    · exact hC
    · change ‖conj w₀-A‖=s
      rw [← hCA,← map_sub,Complex.norm_conj]
      exact hC
  have hCut : C ∈ curvedCut b χ := by
    have hu : A ∈ curvedCut b χ := by
      change A.im ∈ Icc (-b) b ∧ A.re = χ A.im
      simp only [A,cartPoint_re,cartPoint_im,hEnds.2]
      exact ⟨⟨by linarith,le_rfl⟩,trivial⟩
    have hl : B ∈ curvedCut b χ := by
      change B.im ∈ Icc (-b) b ∧ B.re = χ B.im
      simp only [B,cartPoint_re,cartPoint_im,hEnds.1]
      exact ⟨⟨le_rfl,by linarith⟩,trivial⟩
    cases lower <;> assumption
  have hLog : w₀ ∈ firstModeLogDomain d := by
    apply hDomain
    change infDist w₀ (curvedCut b χ) < M*ρ
    have H := infDist_le_dist_of_mem hCut (x:=w₀)
    rw [dist_eq_norm,hC] at H
    exact (H.trans hsρ).trans_lt
      (by simpa only [one_mul] using mul_lt_mul_of_pos_right hM (hs.trans_le hsρ))
  have hAB : ‖A-B‖=2*b := by
    have H : A-B=((2*b:ℝ):ℂ)*I := by
      simp only [A,B,cartPoint]
      push_cast
      ring
    rw [H,norm_mul,Complex.norm_I,mul_one,Complex.norm_of_nonneg (by positivity)]
  have hDC : ‖D-C‖=2*b := by
    cases lower
    · exact (norm_sub_rev B A).trans hAB
    · exact hAB
  have hFar : ρ < ‖w₀-D‖ := by
    have H := norm_add_le (D-w₀) (w₀-C)
    rw [sub_add_sub_cancel,hDC,norm_sub_rev D w₀,hC] at H
    linarith
  have hNearNe : w₀ ≠ C := by
    intro H
    rw [H,sub_self,norm_zero] at hC
    linarith
  have hFarNe : w₀ ≠ D := by
    intro H
    rw [H,sub_self,norm_zero] at hFar
    linarith
  have hIm : w₀.im ≠ 0 := by
    intro hi
    have H := Complex.abs_im_le_norm (w₀-C)
    rw [Complex.sub_im,hi,zero_sub,abs_neg,hC] at H
    have HC : |C.im| = b := by
      cases lower
      · change |A.im|=b
        simp [A,cartPoint_im,abs_of_pos hb]
      · change |B.im|=b
        simp [B,cartPoint_im,abs_of_pos hb]
    rw [HC] at H
    linarith
  refine ⟨hRef,hIm,?_,?_,hLog,?_⟩
  · cases lower
    · exact hNearNe
    · exact hFarNe
  · cases lower
    · exact hFarNe
    · exact hNearNe
  · rw [hRadii,hTips]
    cases lower <;> exact hFar

end
end Nuttall.DeficitII
