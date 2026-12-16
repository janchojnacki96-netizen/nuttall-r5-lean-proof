import Nuttall.DeficitIIFirstModeOldKLiteralBanks
import Nuttall.DeficitIIFirstModeOldKAmbientFromBanks
import Nuttall.DeficitIIFirstModeShortVerticalBanks
import Nuttall.DeficitIIFirstModeD9TwoSideLocalEnvelope
import Nuttall.DeficitIIFirstModeCauchyAnalytic

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Nuttall.DeficitI TruncatedDeformation CurvedRoot CurvedQuarterRoot
open scoped Topology
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

/-- The actual first-mode Y₂ is locally bounded off the original source
near any non-tip point of the slit plane, including an old-curved-cut
contact and either vertical source contact. The coefficient density is
unchanged and no Mellin right-tube resistance is imposed. -/
theorem firstModeY₂_local_envelope_off_source_at_nontip
    {q p : ℕ} {a b d ε : ℝ} {χ χ₂ : ℝ → ℝ} (c : Fin p → ℂ)
    (hb : 0<b) (hd : 0<d)
    (hχ : ContinuousOn χ (Icc (-b) b))
    (hEnds : χ (-b)=a ∧ χ b=a)
    (hRight : ∀ y∈Ioo (-b) b, a<χ y)
    (hDX : ∀ y∈Ioo (-b) b, HasDerivAt χ (deriv χ y) y)
    (hDC : ContinuousOn (deriv χ) (Ioo (-b) b))
    (hD₂ : ∀ y∈Ioo (-b) b, HasDerivAt (deriv χ) (χ₂ y) y)
    (hI : Integrable (firstModeSourceDensity q p a b d ε χ c))
    {w : ℂ} (hSlit : w∈slitPlane)
    (hUp : w≠cartPoint a b) (hDn : w≠cartPoint a (-b)) :
    ∃ B≥0, ∀ᶠ z in 𝓝 w, z∉range (physicalMomentPoint a b χ) →
      ‖firstModeY₂ q p a b d ε χ c z‖≤B := by
  let src := range (physicalMomentPoint a b χ)
  let Y := firstModeY₂ q p a b d ε χ c
  have hV (y : ℝ) (hy : b<y ∨ y< -b) :
      ∃ B≥0, ∀ᶠ z in 𝓝 (cartPoint a y), z∉src → ‖Y z‖≤B := by
    have hCover : ∀ᶠ z in 𝓝 (cartPoint a y), z∉src → z.re<a ∨ a<z.re := by
      have hh : ∀ᶠ z in 𝓝 (cartPoint a y), b<z.im ∨ z.im< -b := by
        rcases hy with hl|hr
        · exact (Complex.continuous_im.continuousAt.eventually
            (Ioi_mem_nhds (by simpa only [cartPoint_im] using hl))).mono
            (fun _ hz => Or.inl hz)
        · exact (Complex.continuous_im.continuousAt.eventually
            (Iio_mem_nhds (by simpa only [cartPoint_im] using hr))).mono
            (fun _ hz => Or.inr hz)
      filter_upwards [hh] with z hz hzOff
      apply lt_or_gt_of_ne
      intro hzRe
      apply hzOff
      rw [show src=range (physicalMomentPoint a b χ) from rfl,physicalMomentPoint_range_eq hEnds]
      exact Or.inr ⟨hzRe,hz.elim (fun h => Or.inr h.le) (fun h => Or.inl h.le)⟩
    rcases hy with hy|hy
    · obtain ⟨L,R,hL,hR,_⟩ :=
        firstMode_vertical_Y₂_ordinary_banks (t:=y-b) c true hb hd (sub_pos.mpr hy) hχ hEnds hI
      have he : b+(y-b)=y := by ring
      exact firstMode_local_norm_envelope_of_two_whole_side_limits
        (H:=Y) (L:={z : ℂ | z.re<a}) (R:={z : ℂ | a<z.re})
        (by simpa only [Y,if_true,he] using hL)
        (by simpa only [Y,if_true,he] using hR) hCover
    · obtain ⟨L,R,hL,hR,_⟩ :=
        firstMode_vertical_Y₂_ordinary_banks (t:= -b-y) c false hb hd (sub_pos.mpr hy) hχ hEnds hI
      have he : -b-(-b-y)=y := by ring
      exact firstMode_local_norm_envelope_of_two_whole_side_limits
        (H:=Y) (L:={z : ℂ | z.re<a}) (R:={z : ℂ | a<z.re})
        (by simpa only [Y,Bool.false_eq_true,if_false,he] using hL)
        (by simpa only [Y,Bool.false_eq_true,if_false,he] using hR) hCover
  by_cases hw : w∈src
  · rw [show src=range (physicalMomentPoint a b χ) from rfl,physicalMomentPoint_range_eq hEnds] at hw
    rcases hw with hk|hr
    · have hL : w.im≠ -b := by
        intro he
        apply hDn
        exact Complex.ext (by rw [cartPoint_re,hk.2,he,hEnds.1]) (by rw [cartPoint_im,he])
      have hR : w.im≠ b := by
        intro he
        apply hUp
        exact Complex.ext (by rw [cartPoint_re,hk.2,he,hEnds.2]) (by rw [cartPoint_im,he])
      have hy : w.im∈Ioo (-b) b :=
        ⟨lt_of_le_of_ne hk.1.1 hL.symm,lt_of_le_of_ne hk.1.2 hR⟩
      have he : w=cartPoint (χ w.im) w.im :=
        Complex.ext (by rw [cartPoint_re,hk.2]) (by rw [cartPoint_im])
      have hs : cartPoint (χ w.im) w.im∈slitPlane := he ▸ hSlit
      obtain ⟨v,hW,hE⟩ := firstModeY₂_regular_K_ordinary_banks c hd hy hχ hEnds hDX hDC hD₂ hI hs
      rw [he]
      exact firstMode_oldK_ambient_bound_of_ordinary_banks Y hy (hRight _ hy) hEnds hW hE
    · have he : w=cartPoint a w.im :=
        Complex.ext (by rw [cartPoint_re]; exact hr.1) (by rw [cartPoint_im])
      have hL : w.im≠ -b := fun hh => hDn (by rwa [hh] at he)
      have hR : w.im≠ b := fun hh => hUp (by rwa [hh] at he)
      have hh : b<w.im ∨ w.im< -b :=
        hr.2.elim (fun h => Or.inr (lt_of_le_of_ne h hL)) (fun h => Or.inl (lt_of_le_of_ne h hR.symm))
      rw [he]
      exact hV w.im hh
  · have hc : ContinuousAt Y w :=
      (firstModeY₂_analyticOnNhd_signed c hb hχ hEnds hI w hw).continuousAt
    refine ⟨‖Y w‖+1,by positivity,?_⟩
    have hh := hc.norm.eventually (Iio_mem_nhds (show ‖Y w‖<‖Y w‖+1 by linarith))
    exact hh.mono (fun _ hz _ => hz.le)

end
end Nuttall.DeficitII
