import Nuttall.DeficitIMellinCompactScalarEnvelope

namespace Nuttall.DeficitII
open Complex Metric Set Filter Nuttall.DeficitI
open TruncatedDeformation CurvedRoot LowerEndpointGraph PhysicalPhaseAdapter OuterLog VerticalRoot
open scoped Topology ComplexConjugate
noncomputable section

set_option maxHeartbeats 1500000 in
/-- Both algebraic root sheets over a nonreal compact set have bounded
literal phases and normalized gauges. No Mellin weight or sign condition
on the real part is used. -/
theorem firstMode_gauge_and_phase_caps_on_nonreal_compact
    {a b u h R lam ε : ℝ} {χ : ℝ→ℝ} (q : ℕ) (ell : ℂ)
    {K : Set ℂ} (hK : IsCompact K) (hu : 0<u) (hb : 0<b)
    (hKphys : ∀ w∈K, w.im≠0 ∧ w≠cartPoint a b ∧ w≠cartPoint a (-b)) :
    ∃ Aminus Aplus Pφ : ℝ, ∀ w∈K,
      let T := curvedRoot a b χ w
      let G := localG u h R lam ε w (rootSheet a u w T)
      let φ := phaseWithRoot a u h R lam ε w T
      ‖Complex.exp (-((q:ℂ)*(G-ell/2)))‖≤Aminus ∧
        ‖Complex.exp ((q:ℂ)*(G-ell/2))‖≤Aplus ∧
        ‖φ‖≤Pφ := by
  have hRadCont : Continuous (radicand a b) := by
    unfold radicand
    fun_prop
  obtain ⟨M,hM⟩ := hK.bddAbove_image hRadCont.norm.continuousOn
  let E : Set (ℂ × ℂ) := (K ×ˢ closedBall (0:ℂ) (max 1 M)) ∩
    {z | z.2^2=radicand a b z.1}
  have hClosed : IsClosed {z : ℂ × ℂ | z.2^2=radicand a b z.1} :=
    isClosed_eq (continuous_snd.pow 2) (hRadCont.comp continuous_fst)
  have hE : IsCompact E := (hK.prod (isCompact_closedBall _ _)).inter_right hClosed
  have hMember (w : ℂ) (hw : w∈K) (T : ℂ) (hT : T^2=radicand a b w) :
      (w,T)∈E := by
    have hh : ‖radicand a b w‖≤M := hM (mem_image_of_mem (fun z : ℂ => ‖radicand a b z‖) hw)
    have hN : ‖T‖^2≤M := by rw [←norm_pow,hT]; exact hh
    have Hr : ‖T‖≤max 1 M := by
      by_contra! H
      have h₁ : 1<‖T‖ := (le_max_left _ _).trans_lt H
      have h₂ : M<‖T‖ := (le_max_right _ _).trans_lt H
      have hp : 0<‖T‖ := zero_lt_one.trans h₁
      nlinarith only [hN,h₂,mul_pos (sub_pos.mpr h₁) hp]
    exact ⟨⟨hw,by simpa only [mem_closedBall,dist_zero_right] using Hr⟩,hT⟩
  let g (z : ℂ × ℂ) := localG u h R lam ε z.1 (rootSheet a u z.1 z.2)
  have hG (s : ℂ × ℂ) (hs : s.1∈K) (hSq : s.2^2=radicand a b s.1) :
      ContinuousAt g s := by
    let P (z : ℂ × ℂ) := rootSheet a u z.1 z.2
    have hp : ContinuousAt P s := by
      unfold P rootSheet
      fun_prop
    have hIm : (P s).im≠0 := rootSheet_im_ne_zero hu hb (hKphys s.1 hs).1 hSq
    have hP : P s∈Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inr hIm)
    have h1 : 1-P s∈Complex.slitPlane := Complex.mem_slitPlane_iff.mpr
      (Or.inr (by simpa only [Complex.sub_im,Complex.one_im,zero_sub] using neg_ne_zero.mpr hIm))
    have hLog : ContinuousAt (fun z : ℂ × ℂ => Complex.log (P z)) s := hp.clog hP
    have hOne : ContinuousAt (fun z : ℂ × ℂ => Complex.log (1-P z)) s := by
      exact (continuousAt_const.sub hp).clog h1
    change ContinuousAt (fun z : ℂ × ℂ =>
      (((2/R-ε)*u:ℝ):ℂ)*P z + (2-(ε:ℂ)*z.1)*Complex.log (1-P z) -
        (lam:ℂ)*Complex.log (P z) + (lam*Real.log h:ℝ) - (ε*h:ℝ)) s
    fun_prop
  let invSheet (z : ℂ × ℂ) : ℂ × ℂ := (z.1,-z.2)
  have hInv : Continuous invSheet := continuous_fst.prodMk continuous_snd.neg
  let φ (z : ℂ × ℂ) : ℂ := g z - g (invSheet z)
  let gq (z : ℂ × ℂ) : ℂ := (q:ℂ)*(g z-ell/2)
  have hLocal (z : ℂ × ℂ) (hz : z∈E) :
      ContinuousAt gq z ∧ ContinuousAt φ z := by
    have hzK : z.1∈K := hz.1.1
    have hSq : z.2^2=radicand a b z.1 := hz.2
    have hG₁ := hG z hzK hSq
    have hnSq : (-z.2)^2=radicand a b z.1 := by simpa using hSq
    have hG₂ : ContinuousAt (fun w => g (invSheet w)) z :=
      (hG (invSheet z) hzK hnSq).tendsto.comp hInv.continuousAt.tendsto
    refine ⟨?_,?_⟩
    · unfold gq
      fun_prop
    · unfold φ
      exact hG₁.sub hG₂
  have hm : ContinuousOn (fun z => ‖Complex.exp (-gq z)‖) E := by
    intro z hz
    exact ((hLocal z hz).1.neg.cexp.norm).continuousWithinAt
  have hp : ContinuousOn (fun z => ‖Complex.exp (gq z)‖) E := by
    intro z hz
    exact ((hLocal z hz).1.cexp.norm).continuousWithinAt
  obtain ⟨Am,ham⟩ := hE.bddAbove_image hm
  obtain ⟨Ap,hap⟩ := hE.bddAbove_image hp
  have hφNorm : ContinuousOn (fun z => ‖φ z‖) E :=
    fun z hz => (hLocal z hz).2.norm.continuousWithinAt
  obtain ⟨Pφ,hPφ⟩ := hE.bddAbove_image hφNorm
  refine ⟨Am,Ap,Pφ,?_⟩
  intro w hw T G Φ
  have hTsq : T^2=radicand a b w := by
    have hP : T^2=(w-cartPoint a b)*(w-cartPoint a (-b)) :=
      curvedRoot_square (χ:=χ) (hKphys w hw).2.1 (hKphys w hw).2.2
    rw [hP]
    unfold radicand cartPoint
    simp only [Complex.ofReal_neg]
    linear_combination -((b:ℂ)^2)*Complex.I_sq
  have H : (w,T)∈E := hMember w hw T hTsq
  change ‖Complex.exp (-gq (w,T))‖≤Am ∧ ‖Complex.exp (gq (w,T))‖≤Ap ∧
    ‖φ (w,T)‖≤Pφ
  exact ⟨ham (mem_image_of_mem (fun z : ℂ × ℂ => ‖Complex.exp (-gq z)‖) H),
    hap (mem_image_of_mem (fun z : ℂ × ℂ => ‖Complex.exp (gq z)‖) H),
    hPφ (mem_image_of_mem (fun z : ℂ × ℂ => ‖φ z‖) H)⟩


/-- Scalar and curved-root envelopes also hold on reflected
neighborhoods in the left half-plane, away from the real axis and tips. -/
theorem firstMode_regular_disk_nonreal_scalar_caps
    {a b u h R lam ε : ℝ} {χ : ℝ → ℝ} (q : ℕ) (ℓ w₀ : ℂ)
    (hu : 0 < u) (hb : 0 < b)
    (hIm : w₀.im ≠ 0) (hA : w₀ ≠ cartPoint a b) (hB : w₀ ≠ cartPoint a (-b)) :
    let G := fun z => localG u h R lam ε z (rootSheet a u z (curvedRoot a b χ z))
    let φ := fun z => phaseWithRoot a u h R lam ε z (curvedRoot a b χ z)
    ∃ Am Ap R₀ Φ : ℝ, ∀ᶠ w in 𝓝 w₀, ∀ (lower : Bool),
      let wp := if lower then conj w else w
      ‖Complex.exp (-((q:ℂ)*(G wp-ℓ/2)))‖ ≤ Am ∧
      ‖Complex.exp ((q:ℂ)*(G wp-ℓ/2))‖ ≤ Ap ∧
      ‖curvedRoot a b χ wp‖ ≤ R₀ ∧ ‖φ wp‖ ≤ Φ := by
  intro G φ
  let D := {z : ℂ | z.im ≠ 0 ∧ z ≠ cartPoint a b ∧ z ≠ cartPoint a (-b)}
  have hD : IsOpen D :=
    (isOpen_ne_fun Complex.continuous_im continuous_const).inter
      (isOpen_ne_fun continuous_id continuous_const |>.inter
        (isOpen_ne_fun continuous_id continuous_const))
  have hW : w₀ ∈ D := ⟨hIm,hA,hB⟩
  have hconj (v : ℝ) : conj (cartPoint a v) = cartPoint a (-v) := by
    apply Complex.ext
    · simp only [Complex.conj_re,cartPoint_re]
    · simp only [Complex.conj_im,cartPoint_im]
  have hV : conj w₀ ∈ D := by
    refine ⟨by simpa only [Complex.conj_im,neg_ne_zero] using hIm,?_,?_⟩
    · intro e
      have H := congrArg (conj : ℂ → ℂ) e
      rw [Complex.conj_conj,hconj] at H
      exact hB H
    · intro e
      have H := congrArg (conj : ℂ → ℂ) e
      rw [Complex.conj_conj,hconj,neg_neg] at H
      exact hA H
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
      z.im≠0 ∧ z≠cartPoint a b ∧ z≠cartPoint a (-b) := hKD hz
  obtain ⟨Am,Ap,Pφ,hM⟩ :=
    firstMode_gauge_and_phase_caps_on_nonreal_compact
      (h:=h) (R:=R) (lam:=lam) (ε:=ε) (χ:=χ) q ℓ hK hu hb hPhys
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
    curvedRoot_square (χ:=χ) (hPhys wp hwp).2.1 (hPhys wp hwp).2.2
  have hNorm : ‖curvedRoot a b χ wp‖^2 ≤ C := by
    rw [← norm_pow,hSq]
    exact hC (mem_image_of_mem _ hwp)
  have hRoot : ‖curvedRoot a b χ wp‖ ≤ max 1 C := by
    by_contra! h
    have h1 : 1 < ‖curvedRoot a b χ wp‖ := (le_max_left _ _).trans_lt h
    have h2 : C < ‖curvedRoot a b χ wp‖ := (le_max_right _ _).trans_lt h
    nlinarith only [h1,h2,hNorm,mul_pos (sub_pos.mpr h1) (zero_lt_one.trans h1)]
  exact ⟨hp.1,hp.2.1,hRoot,hp.2.2⟩


end
end Nuttall.DeficitII
