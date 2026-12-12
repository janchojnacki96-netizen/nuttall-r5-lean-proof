import Nuttall.DeficitIMellinPhysicalVerticalMoments
import Nuttall.DeficitIPhysicalMellinSchwarz
import Nuttall.DeficitIIFirstModeD10
import Nuttall.DeficitIISignBridge
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic

/-! A12: exact full-kernel determinant scale
and real sign transfer.

The numerator is the same vertical matrix as in A11.
No sign or nonsingularity of the numerator is assumed. -/

namespace Nuttall.DeficitII

open Complex MeasureTheory Set
open Nuttall.DeficitI Nuttall.DeficitI.OuterLog
open Nuttall.DeficitI.TruncatedDeformation
open scoped BigOperators ComplexConjugate Topology

noncomputable section

abbrev tempoFullVerticalMatrix
    (q p : ℕ) (x₀ d ε : ℝ) :
    Matrix (Fin p) (Fin p) ℂ :=
  Matrix.of fun i j =>
    physicalVerticalMellinMoment q
      (i.val+j.val) x₀ d ε

def tempoMellinDetScale
    (q p : ℕ) (d : ℝ) : ℝ :=
  (mellinNormalizer q d)^p * d^(p*(p-1))

theorem tempo_mellinDetScale_pos
    (q p : ℕ) {d : ℝ} (hd : 0 < d) :
    0 < tempoMellinDetScale q p d :=
  mul_pos
    (pow_pos (mellinNormalizer_pos q hd) p)
    (pow_pos hd _)

private theorem tempo_twice_sum_fin (p : ℕ) :
    (∑ i : Fin p, i.val) +
      (∑ i : Fin p, i.val) = p*(p-1) := by
  induction p with
  | zero => simp
  | succ p ih =>
    simp only [Fin.sum_univ_castSucc,
      Fin.val_castSucc, Fin.val_last,
      Nat.succ_sub_one]
    cases p with
    | zero => simp
    | succ n =>
      simp only [Nat.succ_sub_one,
        Nat.succ_eq_add_one] at ih ⊢
      calc
        _ =
            ((∑ i : Fin (n+1), i.val) +
              (∑ i : Fin (n+1), i.val)) +
                2*(n+1) := by ring
        _ = (n+1)*n + 2*(n+1) := by rw [ih]
        _ = _ := by ring

/-- The two (-d) factors have even total exponent. -/
theorem tempo_raw_mellin_det_scale
    {c d : ℝ} (hc : 1 < c) (hd : 0 < d)
    (q p : ℕ) (t : ℝ) :
    (wronskian (psi (2*q)) p t : ℂ) =
      (tempoMellinDetScale q p d : ℂ) *
        (Matrix.of fun i j : Fin p =>
          mellinMoment q (i.val+j.val) t c d).det := by

  let M := Matrix.of fun i j : Fin p =>
    mellinMoment q (i.val+j.val) t c d

  let H := Matrix.of fun i j : Fin p =>
    iteratedDeriv (i.val+j.val) (psi (2*q)) t

  let K : ℂ := mellinNormalizer q d
  let s (i : Fin p) : ℂ := (-(d:ℂ))^i.val

  have he : H.map Complex.ofRealHom =
      Matrix.diagonal (fun i => K*s i) *
        M * Matrix.diagonal s := by
    ext i j
    simp only [Matrix.map_apply,
      Matrix.mul_diagonal, Matrix.diagonal_mul]
    change
      (↑(iteratedDeriv (i.val+j.val)
        (psi (2*q)) t) : ℂ) =
      (K*s i) *
        mellinMoment q (i.val+j.val) t c d *
        s j
    rw [iteratedDeriv_psi_eq_mellinMoment hc hd,
      pow_add]
    dsimp [K,s]
    ring

  have hprod :
      (∏ i : Fin p, s i) *
        (∏ i : Fin p, s i) =
          (d:ℂ)^(p*(p-1)) := by
    rw [← Finset.prod_mul_distrib]
    calc
      _ = ∏ i : Fin p, (d:ℂ)^(i.val+i.val) := by
        apply Finset.prod_congr rfl
        intro i _
        dsimp only [s]
        rw [← mul_pow, neg_mul_neg,
          mul_pow, ← pow_add]
      _ = _ := by
        rw [Finset.prod_pow_eq_pow_sum,
          Finset.sum_add_distrib,
          tempo_twice_sum_fin]

  have hscale :
      (∏ i : Fin p, K*s i) *
        (∏ i : Fin p, s i) =
          (tempoMellinDetScale q p d : ℂ) := by
    calc
      _ = K^p *
          ((∏ i : Fin p, s i) *
            (∏ i : Fin p, s i)) := by
        rw [Finset.prod_mul_distrib]
        simp only [Finset.prod_const,
          Finset.card_univ, Fintype.card_fin]
        ring
      _ = _ := by
        rw [hprod]
        simp only [K, tempoMellinDetScale,
          Complex.ofReal_mul, Complex.ofReal_pow]

  change Complex.ofRealHom H.det =
    (tempoMellinDetScale q p d : ℂ)*M.det

  rw [RingHom.map_det]
  change (H.map Complex.ofRealHom).det = _

  rw [he, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_diagonal, Matrix.det_diagonal]

  calc
    _ = ((∏ i : Fin p, K*s i) *
          (∏ i : Fin p, s i))*M.det := by ring
    _ = _ := by rw [hscale]

/-- The literal full matrix in A11,
with the physical Lambert scale. -/
theorem tempo_physical_mellin_det_scale
    {q : ℕ} (hq : 0 < q)
    (p : ℕ) (t x₀ : ℝ)
    (hX : 0 < Real.pi*Real.exp (4*t)) :
    let ε :=
      (mellinW q (Real.pi*Real.exp (4*t))
        hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    128 ≤ d*x₀ →
    (wronskian (psi (2*q)) p t : ℂ) =
      (tempoMellinDetScale q p d : ℂ) *
        (tempoFullVerticalMatrix q p x₀ d ε).det := by
  intro ε d hguard

  have hε : 0 < ε :=
    inv_pos.mpr (mellinW_spec hq hX).1
  have hqR : 0 < (q:ℝ) := by exact_mod_cast hq
  have hd : 0 < d := by dsimp [d]; positivity

  have hc : 1 < d*x₀ :=
    (by norm_num : (1:ℝ)<128).trans_le hguard

  have HM :
      (Matrix.of fun i j : Fin p =>
        mellinMoment q (i.val+j.val)
          t (d*x₀) d) =
      tempoFullVerticalMatrix q p x₀ d ε := by
    ext i j
    exact mellinMoment_eq_physical_vertical
      hq (i.val+j.val) t x₀ hX hguard

  rw [← HM]
  exact tempo_raw_mellin_det_scale hc hd q p t

/-- Recover first-mode Schwarz from the existing
full Schwarz identity.

Only the scalar 1+J is cancelled,
on the old guarded line. -/
theorem tempo_firstMode_schwarz_guarded
    {q : ℕ} (hq : 0 < q)
    (t : ℝ) (hX : 0 < Real.pi*Real.exp (4*t))
    (w : ℂ) :
    let ε :=
      (mellinW q (Real.pi*Real.exp (4*t))
        hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    128 ≤ d*w.re →
      firstModeWeight q d ε (conj w) =
        conj (firstModeWeight q d ε w) := by

  intro ε d hw

  have hε : 0 < ε :=
    inv_pos.mpr (mellinW_spec hq hX).1
  have hqR : 0 < (q:ℝ) := by exact_mod_cast hq
  have hd : 0 < d := by dsimp [d]; positivity

  have hwc : 128 ≤ d*(conj w).re := by
    simpa only [Complex.conj_re] using hw

  have hdom : 1 < d*w.re :=
    (by norm_num : (1:ℝ)<128).trans_le hw

  have hdomc : 1 < d*(conj w).re :=
    (by norm_num : (1:ℝ)<128).trans_le hwc

  have hz : 1 < ((d:ℂ)*w).re := by
    simpa [Complex.mul_re] using hdom

  have hZ : zetaFactor d w =
      1+dirichletTail d w := by
    unfold zetaFactor
    rw [← mellinZ_eq_riemannZeta hz,
      mellinZ_eq_one_add_tail hdom]

  have hz0 : zetaFactor d w ≠ 0 := by
    intro H
    have B := (physical_factor_data hd hw).2.2.1
    rw [H, zero_sub, norm_neg, norm_one] at B
    norm_num at B

  have hJ0 : 1+dirichletTail d w ≠ 0 := by
    rw [← hZ]
    exact hz0

  have hC0 : conj (1+dirichletTail d w) ≠ 0 := by
    intro H
    apply hJ0
    simpa using congrArg
      (fun z : ℂ => conj z) H

  have hJ :
      1+dirichletTail d (conj w) =
        conj (1+dirichletTail d w) := by
    rw [← mellinZ_eq_one_add_tail hdomc,
      ← mellinZ_eq_one_add_tail hdom]
    rw [show (d:ℂ)*conj w =
      conj ((d:ℂ)*w) by simp,
      mellinZ_schwarz]

  have hfull (v : ℂ) (hv : 128 ≤ d*v.re) :
      scaledMellinWeight q t d v =
        firstModeWeight q d ε v *
          (1+dirichletTail d v) :=
    (scaledMellinWeight_eq_physical_exp
      (w:=v) hq t hX hv).trans
        (fullWeight_eq_firstMode_mul hd hv)

  have H := scaledMellinWeight_schwarz q t d w

  rw [hfull _ hwc, hfull _ hw,
    map_mul, hJ] at H

  exact mul_right_cancel₀ hC0 H

/-- Reflection on an upward vertical line leaves
the real-normalized moment unchanged. -/
private theorem tempo_straightMoment_real
    {a : ℝ} {F : ℂ → ℂ}
    (hF : ∀ y : ℝ,
      F (conj (cartPoint a y)) =
        conj (F (cartPoint a y)))
    (j : ℕ) :
    ((normalizedStraightMoment F a j).re : ℂ) =
      normalizedStraightMoment F a j := by

  let f (y : ℝ) :=
    (cartPoint a y)^j*F (cartPoint a y)

  have hf (y : ℝ) : f (-y) = conj (f y) := by
    have hy : cartPoint a (-y) =
        conj (cartPoint a y) := by
      apply Complex.ext <;>
        simp only [cartPoint_re, cartPoint_im,
          Complex.conj_re, Complex.conj_im]
    dsimp only [f]
    rw [hy, hF y, map_mul, map_pow]

  have hI :
      conj (∫ y : ℝ, f y) = ∫ y : ℝ, f y := by
    calc
      _ = ∫ y : ℝ, conj (f y) := by
        rw [integral_conj]
      _ = ∫ y : ℝ, f (-y) := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall
          (fun y => (hf y).symm)
      _ = _ := by
        simpa using
          Measure.integral_comp_mul_left f (-1:ℝ)

  apply Complex.conj_eq_iff_re.mp

  change conj
    (((1/(2*Real.pi):ℝ):ℂ) *
      (∫ y : ℝ, f y)) = _

  change _ =
    ((1/(2*Real.pi):ℝ):ℂ) *
      (∫ y : ℝ, f y)

  rw [map_mul, Complex.conj_ofReal, hI]

/-- D_p[F] itself is real,
whether or not it vanishes. -/
theorem tempo_firstMode_det_real
    {q : ℕ} (hq : 0 < q)
    (p : ℕ) (t x₀ : ℝ)
    (hX : 0 < Real.pi*Real.exp (4*t)) :
    let ε :=
      (mellinW q (Real.pi*Real.exp (4*t))
        hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    128 ≤ d*x₀ →
      ((firstModeMomentMatrix q p d ε x₀).det.re : ℂ) =
        (firstModeMomentMatrix q p d ε x₀).det := by

  intro ε d hguard
  let A := firstModeMomentMatrix q p d ε x₀

  have hF (y : ℝ) :
      firstModeWeight q d ε
        (conj (cartPoint x₀ y)) =
      conj (firstModeWeight q d ε
        (cartPoint x₀ y)) :=
    tempo_firstMode_schwarz_guarded
      hq t hX (cartPoint x₀ y)
      (by simpa only [cartPoint_re] using hguard)

  have hm : A.map (starRingEnd ℂ) = A := by
    ext i j
    change conj
      (normalizedStraightMoment
        (firstModeWeight q d ε)
        x₀ (i.val+j.val)) = _
    exact Complex.conj_eq_iff_re.mpr
      (tempo_straightMoment_real hF
        (i.val+j.val))

  apply Complex.conj_eq_iff_re.mp
  change (starRingEnd ℂ) A.det = A.det
  rw [RingHom.map_det]
  change (A.map (starRingEnd ℂ)).det = A.det
  rw [hm]

/-- Exact signed ratio. Both determinants
and their quotient are real.

The sign factor belongs in the comparison
denominator, not in the positive Mellin scale. -/
theorem tempo_physical_signed_ratio
    {q : ℕ} (hq : 0 < q)
    (p : ℕ) (t x₀ : ℝ)
    (hX : 0 < Real.pi*Real.exp (4*t)) :
    let ε :=
      (mellinW q (Real.pi*Real.exp (4*t))
        hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    128 ≤ d*x₀ →
    let M := tempoFullVerticalMatrix q p x₀ d ε
    let F := firstModeMomentMatrix q p d ε x₀
    let S := tempoMellinDetScale q p d
    let Q := M.det/F.det
    0 < S ∧
      ((F.det.re:ℝ):ℂ) = F.det ∧
      ((M.det.re:ℝ):ℂ) = M.det ∧
      (Q.re:ℂ) = Q ∧
      kernelMinorSign p *
        wronskian (psi (2*q)) p t =
          S*(kernelMinorSign p*M.det.re) ∧
      (kernelMinorSign p *
        wronskian (psi (2*q)) p t) /
        (kernelMinorSign p*F.det.re) =
          S*Q.re := by

  intro ε d hguard M F S Q

  have hε : 0 < ε :=
    inv_pos.mpr (mellinW_spec hq hX).1
  have hqR : 0 < (q:ℝ) := by exact_mod_cast hq
  have hd : 0 < d := by dsimp [d]; positivity

  have hS : 0 < S :=
    tempo_mellinDetScale_pos q p hd

  have hF : (F.det.re:ℂ) = F.det :=
    tempo_firstMode_det_real hq p t x₀ hX hguard

  have hW : (wronskian (psi (2*q)) p t : ℂ) =
      (S:ℂ)*M.det :=
    tempo_physical_mellin_det_scale
      hq p t x₀ hX hguard

  have hWr : wronskian (psi (2*q)) p t =
      S*M.det.re := by
    simpa only [Complex.ofReal_re,
      Complex.ofReal_im, Complex.mul_re,
      zero_mul, sub_zero]
      using congrArg Complex.re hW

  have hM : (M.det.re:ℂ) = M.det := by
    have hi : 0 = S*M.det.im := by
      simpa only [Complex.ofReal_re,
        Complex.ofReal_im, Complex.mul_im,
        zero_mul, add_zero]
        using congrArg Complex.im hW
    apply Complex.ext
    · rfl
    · exact
        ((mul_eq_zero.mp hi.symm).resolve_left
          hS.ne').symm

  have hQ : Q =
      ((M.det.re/F.det.re:ℝ):ℂ) := by
    change M.det/F.det = _
    rw [Complex.ofReal_div, hM, hF]

  have hQr : Q.re = M.det.re/F.det.re := by
    simpa only [Complex.ofReal_re]
      using congrArg Complex.re hQ

  have hQreal : (Q.re:ℂ) = Q := by
    rw [hQr, ← hQ]

  have hσ : kernelMinorSign p ≠ 0 := by
    unfold kernelMinorSign
    exact pow_ne_zero _ (by norm_num)

  refine ⟨hS,hF,hM,hQreal,?_,?_⟩

  · rw [hWr]
    ring

  · calc
      _ = wronskian (psi (2*q)) p t /
          F.det.re :=
        mul_div_mul_left _ _ hσ
      _ = S*Q.re := by
        rw [hWr,hQr,mul_div_assoc]

/-- Two signs of the actual A11 quotient
at the same q,p.

The denominator is real by the previous theorem.
Only continuity and nonvanishing throughout
the tuning interval are additional inputs. -/
theorem tempo_not_rr_of_opposite_mellin_quotients
    {q p : ℕ} (hq : 0 < q) (hp : 1 ≤ p)
    (t x₀ : ℝ → ℝ)
    {a b xm xp : ℝ}
    (hxm : xm ∈ Icc a b)
    (hxp : xp ∈ Icc a b)
    (htm : 0 < t xm)
    (htp : 0 < t xp) :
    let ε (x : ℝ) :=
      (mellinW q
        (Real.pi*Real.exp (4*t x)) hq
        (mul_pos Real.pi_pos
          (Real.exp_pos _)))⁻¹
    let d (x : ℝ) := 4*(q:ℝ)*ε x
    let F (x : ℝ) :=
      firstModeMomentMatrix q p
        (d x) (ε x) (x₀ x)
    let M (x : ℝ) :=
      tempoFullVerticalMatrix q p
        (x₀ x) (d x) (ε x)
    let Q (x : ℝ) := (M x).det/(F x).det
    (∀ x ∈ Icc a b, 128 ≤ d x*x₀ x) →
    ContinuousOn
      (fun x => (F x).det.re) (Icc a b) →
    (∀ x ∈ Icc a b, (F x).det ≠ 0) →
    (Q xm).re < 0 →
    0 < (Q xp).re →
    (kernelMinorSign p *
        wronskian (psi (2*q)) p (t xm) < 0 ∨
      kernelMinorSign p *
        wronskian (psi (2*q)) p (t xp) < 0) ∧
      ¬ reverseSignRegular (psi (2*q)) p := by

  intro ε d F M Q hguard hcont hnz hminus hplus

  let g (x : ℝ) :=
    kernelMinorSign p*(F x).det.re

  have hσ : kernelMinorSign p ≠ 0 := by
    unfold kernelMinorSign
    exact pow_ne_zero _ (by norm_num)

  have H (x : ℝ) (hx : x ∈ Icc a b) :=
    tempo_physical_signed_ratio hq p (t x) (x₀ x)
      (mul_pos Real.pi_pos (Real.exp_pos _))
      (hguard x hx)

  have hg : ContinuousOn g (Icc a b) :=
    continuousOn_const.mul hcont

  have hgnz (x : ℝ) (hx : x ∈ Icc a b) :
      g x ≠ 0 := by
    obtain ⟨_,hF,_,_,_,_⟩ := H x hx
    have hF0 : (F x).det.re ≠ 0 := by
      intro h
      apply hnz x hx
      change ((F x).det.re:ℂ) = (F x).det at hF
      rw [← hF,h,Complex.ofReal_zero]
    exact mul_ne_zero hσ hF0

  have hm :
      kernelMinorSign p *
        wronskian (psi (2*q)) p (t xm) /
          g xm < 0 := by
    obtain ⟨hS,_,_,_,_,hQ⟩ := H xm hxm
    change
      kernelMinorSign p *
        wronskian (psi (2*q)) p (t xm) /
          g xm =
        tempoMellinDetScale q p (d xm) *
          (Q xm).re at hQ
    rw [hQ]
    exact mul_neg_of_pos_of_neg hS hminus

  have hP :
      0 < kernelMinorSign p *
        wronskian (psi (2*q)) p (t xp) /
          g xp := by
    obtain ⟨hS,_,_,_,_,hQ⟩ := H xp hxp
    change
      kernelMinorSign p *
        wronskian (psi (2*q)) p (t xp) /
          g xp =
        tempoMellinDetScale q p (d xp) *
          (Q xp).re at hQ
    rw [hQ]
    exact mul_pos hS hplus

  exact ⟨
    negative_of_opposite_quotients
      (fun x => kernelMinorSign p *
        wronskian (psi (2*q)) p (t x))
      g hg hgnz hxm hxp hm hP,
    not_rr_of_opposite_wronskian_quotients
      hp g t hg hgnz hxm hxp
      htm htp hm hP⟩

end
end Nuttall.DeficitII

#print axioms Nuttall.DeficitII.tempo_raw_mellin_det_scale
#print axioms Nuttall.DeficitII.tempo_physical_mellin_det_scale
#print axioms Nuttall.DeficitII.tempo_firstMode_schwarz_guarded
#print axioms Nuttall.DeficitII.tempo_firstMode_det_real
#print axioms Nuttall.DeficitII.tempo_physical_signed_ratio
#print axioms Nuttall.DeficitII.tempo_not_rr_of_opposite_mellin_quotients
