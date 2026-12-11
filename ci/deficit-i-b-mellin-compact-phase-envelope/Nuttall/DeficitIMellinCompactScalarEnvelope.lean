import Nuttall.DeficitICurvedRoot
import Nuttall.DeficitILowerEndpointGraph
import Nuttall.DeficitIOuterLog
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! Both physical Mellin sheets lie in a compact algebraic set
over an admissible compact physical arc. The scalar caps do not
assume continuity of the selected root across the original cut. -/
namespace Nuttall.DeficitI

open Complex Metric Set
open Nuttall.DeficitI.TruncatedDeformation Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.LowerEndpointGraph Nuttall.DeficitI.PhysicalPhaseAdapter
open Nuttall.DeficitI.OuterLog Nuttall.DeficitI.VerticalRoot

noncomputable section

set_option autoImplicit false

set_option maxHeartbeats 1500000 in
/-- On a fixed compact arc avoiding the real axis and both tips,
the actual gauges and the actual signed coefficient have
joint finite caps, even across a possible cut change in the root.
The real right-half-plane guard is exactly the Mellin clearance;
the estimate is fixed-q and is not used to replace D7 uniform
smallness. -/
theorem exists_actual_mellin_scalar_and_phase_caps_on_compact
    {a b u h R lam d ε : ℝ} {χ : ℝ→ℝ} (q : ℕ) (ell : ℂ)
    {K : Set ℂ} (hK : IsCompact K) (hu : 0<u) (hb : 0<b) (hd : 0<d)
    (hKphys : ∀ w∈K, w.im≠0 ∧ w≠cartPoint a b ∧ w≠cartPoint a (-b) ∧ 128≤d*w.re) :
    ∃ Aminus Aplus Bφ Pφ : ℝ, ∀ w∈K,
      let T := curvedRoot a b χ w
      let G := localG u h R lam ε w (rootSheet a u w T)
      let φ := phaseWithRoot a u h R lam ε w T
      let f := Complex.exp (weightLog d w)
      ‖Complex.exp (-((q:ℂ)*(G-ell/2)))‖≤Aminus ∧
        ‖Complex.exp ((q:ℂ)*(G-ell/2))‖≤Aplus ∧
        ‖f⁻¹*Complex.exp (-((q:ℂ)*φ))‖≤Bφ ∧ ‖φ‖≤Pφ := by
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
  let f (z : ℂ × ℂ) : ℂ := Complex.exp (weightLog d z.1)
  have hLocal (z : ℂ × ℂ) (hz : z∈E) :
      ContinuousAt gq z ∧ ContinuousAt φ z ∧ ContinuousAt f z := by
    have hzK : z.1∈K := hz.1.1
    have hSq : z.2^2=radicand a b z.1 := hz.2
    have hG₁ := hG z hzK hSq
    have hnSq : (-z.2)^2=radicand a b z.1 := by simpa using hSq
    have hG₂ : ContinuousAt (fun w => g (invSheet w)) z :=
      (hG (invSheet z) hzK hnSq).tendsto.comp hInv.continuousAt.tendsto
    have hF : ContinuousAt (fun w : ℂ × ℂ => weightLog d w.1) z :=
      (weightLog_hasDerivAt hd (hKphys z.1 hzK).2.2.2).continuousAt.tendsto.comp
        (continuous_fst.continuousAt : ContinuousAt (fun w : ℂ × ℂ => w.1) z).tendsto
    refine ⟨?_,?_,hF.cexp⟩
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
  have hph : ContinuousOn (fun z => ‖(f z)⁻¹*Complex.exp (-((q:ℂ)*φ z))‖) E := by
    intro z hz
    obtain ⟨_,hΦ,hf⟩ := hLocal z hz
    have hfi : ContinuousAt (fun w => (f w)⁻¹) z := hf.inv₀ (Complex.exp_ne_zero _)
    have hF : ContinuousAt (fun w => Complex.exp (-((q:ℂ)*φ w))) z := by fun_prop
    exact (hfi.mul hF).norm.continuousWithinAt
  obtain ⟨Am,ham⟩ := hE.bddAbove_image hm
  obtain ⟨Ap,hap⟩ := hE.bddAbove_image hp
  obtain ⟨D,hdp⟩ := hE.bddAbove_image hph
  have hφNorm : ContinuousOn (fun z => ‖φ z‖) E :=
    fun z hz => (hLocal z hz).2.1.norm.continuousWithinAt
  obtain ⟨Pφ,hPφ⟩ := hE.bddAbove_image hφNorm
  refine ⟨Am,Ap,D,Pφ,?_⟩
  intro w hw T G Φ F
  have hTsq : T^2=radicand a b w := by
    have hP : T^2=(w-cartPoint a b)*(w-cartPoint a (-b)) :=
      curvedRoot_square (χ:=χ) (hKphys w hw).2.1 (hKphys w hw).2.2.1
    rw [hP]
    unfold radicand cartPoint
    simp only [Complex.ofReal_neg]
    linear_combination -((b:ℂ)^2)*Complex.I_sq
  have H : (w,T)∈E := hMember w hw T hTsq
  change ‖Complex.exp (-gq (w,T))‖≤Am ∧ ‖Complex.exp (gq (w,T))‖≤Ap ∧
    ‖(f (w,T))⁻¹*Complex.exp (-((q:ℂ)*φ (w,T)))‖≤D ∧ ‖φ (w,T)‖≤Pφ
  exact ⟨ham (mem_image_of_mem (fun z : ℂ × ℂ => ‖Complex.exp (-gq z)‖) H),
    hap (mem_image_of_mem (fun z : ℂ × ℂ => ‖Complex.exp (gq z)‖) H),
    hdp (mem_image_of_mem (fun z : ℂ × ℂ => ‖(f z)⁻¹*Complex.exp (-((q:ℂ)*φ z))‖) H),
    hPφ (mem_image_of_mem (fun z : ℂ × ℂ => ‖φ z‖) H)⟩


/-- Compatibility projection of the compact cap used on the circle. -/
theorem exists_actual_mellin_scalar_caps_on_compact
    {a b u h R lam d ε : ℝ} {χ : ℝ→ℝ} (q : ℕ) (ell : ℂ)
    {K : Set ℂ} (hK : IsCompact K) (hu : 0<u) (hb : 0<b) (hd : 0<d)
    (hKphys : ∀ w∈K, w.im≠0 ∧ w≠cartPoint a b ∧ w≠cartPoint a (-b) ∧ 128≤d*w.re) :
    ∃ Aminus Aplus Bφ : ℝ, ∀ w∈K,
      let T := curvedRoot a b χ w
      let G := localG u h R lam ε w (rootSheet a u w T)
      let φ := phaseWithRoot a u h R lam ε w T
      let f := Complex.exp (weightLog d w)
      ‖Complex.exp (-((q:ℂ)*(G-ell/2)))‖≤Aminus ∧
        ‖Complex.exp ((q:ℂ)*(G-ell/2))‖≤Aplus ∧
        ‖f⁻¹*Complex.exp (-((q:ℂ)*φ))‖≤Bφ := by
  obtain ⟨Am,Ap,Bφ,_,hCaps⟩ :=
    exists_actual_mellin_scalar_and_phase_caps_on_compact
      (a:=a) (b:=b) (h:=h) (R:=R) (lam:=lam) (ε:=ε) (χ:=χ) q ell hK hu hb hd hKphys
  refine ⟨Am,Ap,Bφ,?_⟩
  intro w hw
  have hW := hCaps w hw
  exact ⟨hW.1,hW.2.1,hW.2.2.1⟩

end

#print axioms Nuttall.DeficitI.exists_actual_mellin_scalar_and_phase_caps_on_compact
#print axioms Nuttall.DeficitI.exists_actual_mellin_scalar_caps_on_compact

end Nuttall.DeficitI
