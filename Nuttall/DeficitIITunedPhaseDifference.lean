import Nuttall.DeficitIISaddlePhaseGermSlopes
import Nuttall.DeficitIIPrefactorLog
import Nuttall.DeficitIISaddlePhasePeriod
import Nuttall.DeficitIIPhaseDerivative20
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Metric Filter
open scoped Topology

noncomputable section

/-- Finite difference of the tuned phase.

X and L are the existing physical germ and
its exact prefactor logarithm.
The motion receipt is the conclusion of D48.
No differentiability of a zero selection. -/
theorem d49_tuned_phase_difference
    (B : ℝ)
    (hB : 0 < B)
    (α : ℂ)
    (hα : α^2 = I)
    (X : TempoParam → TempoJointSpace)
    (L : TempoParam → ℂ)
    (hX : AnalyticAt ℝ X (0,1))
    (hX0 : X (0,1) = tempoJointBase)
    (hL : AnalyticAt ℝ L (0,1))
    (hExp : ∀ᶠ p in 𝓝 ((0,1):TempoParam),
      Complex.exp (L p) = d17P B (X p)) :

    ∃ C > 0, ∃ N > 0, ∃ r > 0,

    ∀ (q e₀ l e₁ e₂ lam₁ lam₂ G δ : ℝ),

      0 < q →
      0 ≤ G →
      0 ≤ δ →
      G*e₀ < r →

      e₁ ∈ Icc l e₀ →
      e₂ ∈ Icc l e₀ →
      e₁ < e₂ →
      lam₁ < lam₂ →

      q*(lam₂-lam₁) = 1 →

      -- D48, before dividing by the mesh.
      |(e₂-e₁)-(lam₂-lam₁)| ≤
        δ*(lam₂-lam₁) →

      -- Common physical rectangle, from A18.
      (∀ e ∈ Icc l e₀,
        ∀ lam ∈ Icc lam₁ lam₂,
          dist (e,lam) ((0,1):TempoParam)
            ≤ G*e₀) →

      ∀ A : TempoParam → ℂ,

      A (e₁,lam₁) =
        d38Action B X (e₁,lam₁)+
          c18Period lam₁ →

      A (e₂,lam₂) =
        d38Action B X (e₂,lam₂)+
          c18Period lam₂ →

      let Θ (e lam : ℝ) :=
        tempoUnwrappedPhase q
          (d38Action B X (e,lam))
          (L (e,lam))

      let Θlit (e lam : ℝ) :=
        tempoUnwrappedPhase q
          (A (e,lam)) (L (e,lam))

      let E := q*C*G*e₀+N

      |Θ e₂ lam₂-Θ e₁ lam₁+2*B|
        ≤ 2*B*δ+E*((2+δ)/q) ∧

      Θlit e₂ lam₂-Θlit e₁ lam₁ =
        Θ e₂ lam₂-Θ e₁ lam₁+2*Real.pi ∧

      Complex.exp (L (e₁,lam₁)) =
        d17P B (X (e₁,lam₁)) ∧

      Complex.exp (L (e₂,lam₂)) =
        d17P B (X (e₂,lam₂)) := by

  obtain ⟨C,hC,H38⟩ :=
    d38_action_germ_slopes B α hα X hX hX0

  -- Bound the SAME logarithm, not a new one.
  obtain ⟨N,hN,HL⟩ :=
    tempoSaddle_remainder_uniform_C1 hL

  obtain ⟨r,hr,Hball⟩ :=
    Metric.eventually_nhds_iff_ball.mp
      (H38.and (HL.and hExp))

  refine ⟨C,hC,N,hN,r,hr,?_⟩

  intro q e₀ l e₁ e₂ lam₁ lam₂ G δ
    hq hG hδ hsmall
    he₁ he₂ hmove hlam hmesh hMotion
    hRect A hA₁ hA₂ Θ Θlit E

  let S := d38Action B X

  let DE (e lam : ℝ) :=
    q*(fderiv ℝ S (e,lam) (1,0)).im+
      (fderiv ℝ L (e,lam) (1,0)).im

  let DL (e lam : ℝ) :=
    q*(fderiv ℝ S (e,lam) (0,1)).im+
      (fderiv ℝ L (e,lam) (0,1)).im

  have hPoint (e lam : ℝ)
      (he : e ∈ Icc l e₀)
      (hl : lam ∈ Icc lam₁ lam₂) :

      (e,lam) ∈ ball ((0,1):TempoParam) r :=
    mem_ball.mpr
      ((hRect e he lam hl).trans_lt hsmall)

  -- Actual phase slopes on the whole rectangle.
  have hBoth (e lam : ℝ)
      (he : e ∈ Icc l e₀)
      (hl : lam ∈ Icc lam₁ lam₂) :

      HasDerivAt (fun t => Θ t lam)
        (DE e lam) e ∧

      HasDerivAt (fun t => Θ e t)
        (DL e lam) lam ∧

      |DE e lam+2*B*q| ≤ E ∧
      |DL e lam| ≤ E := by

    obtain ⟨⟨hSa,hSe,hSl⟩,
      ⟨hLd,_,hLn⟩,_⟩ :=
      Hball (e,lam) (hPoint e lam he hl)

    have hpathE :
        HasDerivAt (fun t : ℝ => (t,lam))
          (1,0) e :=
      (hasDerivAt_id' e).prodMk
        (hasDerivAt_const e lam)

    have hpathL :
        HasDerivAt (fun t : ℝ => (e,t))
          (0,1) lam :=
      (hasDerivAt_const lam e).prodMk
        (hasDerivAt_id' lam)

    have hSd :
        HasFDerivAt S
          (fderiv ℝ S (e,lam)) (e,lam) :=
      hSa.differentiableAt.hasFDerivAt

    have hLd' :
        HasFDerivAt L
          (fderiv ℝ L (e,lam)) (e,lam) :=
      hLd.hasFDerivAt

    have hSE :=
      hSd.comp_hasDerivAt
        (f := fun t : ℝ => (t,lam)) e hpathE

    have hSL :=
      hSd.comp_hasDerivAt
        (f := fun t : ℝ => (e,t)) lam hpathL

    have hLE :=
      hLd'.comp_hasDerivAt
        (f := fun t : ℝ => (t,lam)) e hpathE

    have hLL :=
      hLd'.comp_hasDerivAt
        (f := fun t : ℝ => (e,t)) lam hpathL

    have hSEi :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt
        e hSE

    have hSLi :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt
        lam hSL

    have hLEi :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt
        e hLE

    have hLLi :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt
        lam hLL

    have hLogDir (v : TempoParam)
        (hv : ‖v‖ ≤ 1) :

        |(fderiv ℝ L (e,lam) v).im| ≤ N := by

      exact (Complex.abs_im_le_norm _).trans
        (((fderiv ℝ L (e,lam)).le_opNorm_of_le
          hv).trans (by simpa using hLn))

    have hNe := hLogDir (1,0)
      (by norm_num [Prod.norm_def])

    have hNl := hLogDir (0,1)
      (by norm_num [Prod.norm_def])

    have hDist :=
      mul_le_mul_of_nonneg_left
        (hRect e he lam hl)
        (mul_nonneg hq.le hC.le)

    have h₁ := (abs_le.mp hSe).1
    have h₂ := (abs_le.mp hSe).2
    have h₃ := (abs_le.mp hSl).1
    have h₄ := (abs_le.mp hSl).2

    have h₁' := mul_le_mul_of_nonneg_left h₁ hq.le
    have h₂' := mul_le_mul_of_nonneg_left h₂ hq.le
    have h₃' := mul_le_mul_of_nonneg_left h₃ hq.le
    have h₄' := mul_le_mul_of_nonneg_left h₄ hq.le

    refine ⟨
      (hSEi.const_mul q).add hLEi,
      (hSLi.const_mul q).add hLLi,
      ?_,?_⟩

    · dsimp only [DE,E,S]
      exact abs_le.mpr
        ⟨by nlinarith only [
          h₁',hDist,(abs_le.mp hNe).1],
         by nlinarith only [
          h₂',hDist,(abs_le.mp hNe).2]⟩

    · dsimp only [DL,E,S]
      exact abs_le.mpr
        ⟨by nlinarith only [
          h₃',hDist,(abs_le.mp hNl).1],
         by nlinarith only [
          h₄',hDist,(abs_le.mp hNl).2]⟩

  have hl₁ : lam₁ ∈ Icc lam₁ lam₂ :=
    left_mem_Icc.mpr hlam.le

  have hl₂ : lam₂ ∈ Icc lam₁ lam₂ :=
    right_mem_Icc.mpr hlam.le

  have hSub (t : ℝ) (ht : t ∈ Icc e₁ e₂) :
      t ∈ Icc l e₀ :=
    ⟨he₁.1.trans ht.1,ht.2.trans he₂.2⟩

  -- Two MVT applications, not a derivative
  -- along an implicitly chosen zero curve.
  obtain ⟨u,hu,huEq⟩ :=
    exists_hasDerivAt_eq_slope
      (fun t => Θ t lam₂)
      (fun t => DE t lam₂)
      hmove
      (fun t ht =>
        (hBoth t lam₂ (hSub t ht) hl₂).1.continuousAt.continuousWithinAt)
      (fun t ht =>
        (hBoth t lam₂
          (hSub t ⟨ht.1.le,ht.2.le⟩) hl₂).1)

  obtain ⟨v,hv,hvEq⟩ :=
    exists_hasDerivAt_eq_slope
      (fun t => Θ e₁ t)
      (fun t => DL e₁ t)
      hlam
      (fun t ht =>
        (hBoth e₁ t he₁ ht).2.1.continuousAt.continuousWithinAt)
      (fun t ht =>
        (hBoth e₁ t he₁
          ⟨ht.1.le,ht.2.le⟩).2.1)

  have huProd :=
    (eq_div_iff
      (sub_ne_zero.mpr hmove.ne')).mp huEq

  have hvProd :=
    (eq_div_iff
      (sub_ne_zero.mpr hlam.ne')).mp hvEq

  have hΔ :
      Θ e₂ lam₂-Θ e₁ lam₁ =
        DE u lam₂*(e₂-e₁)+
        DL e₁ v*(lam₂-lam₁) := by
    linarith only [huProd,hvProd]

  have huErr :=
    (hBoth u lam₂
      (hSub u ⟨hu.1.le,hu.2.le⟩)
      hl₂).2.2.1

  have hvErr :=
    (hBoth e₁ v he₁
      ⟨hv.1.le,hv.2.le⟩).2.2.2

  -- D48 motion, scaled by the adjacent mesh.
  have hScaled :
      |q*(e₂-e₁)-1| ≤ δ := by

    calc
      _ = |q*((e₂-e₁)-(lam₂-lam₁))| := by
        congr 1
        nlinarith only [hmesh]
      _ = q*|(e₂-e₁)-(lam₂-lam₁)| := by
        rw [abs_mul,abs_of_pos hq]
      _ ≤ q*(δ*(lam₂-lam₁)) :=
        mul_le_mul_of_nonneg_left hMotion hq.le
      _ = δ := by
        calc
          _ = δ*(q*(lam₂-lam₁)) := by ring
          _ = δ := by rw [hmesh,mul_one]

  have hLength :
      (e₂-e₁)+(lam₂-lam₁) ≤ (2+δ)/q := by

    apply (le_div_iff₀ hq).mpr

    nlinarith only [(abs_le.mp hScaled).2,hmesh]

  have hErrE :
      |(DE u lam₂+2*B*q)*(e₂-e₁)|
        ≤ E*(e₂-e₁) := by

    rw [abs_mul,abs_of_pos (sub_pos.mpr hmove)]

    exact mul_le_mul_of_nonneg_right
      huErr (sub_nonneg.mpr hmove.le)

  have hErrL :
      |DL e₁ v*(lam₂-lam₁)|
        ≤ E*(lam₂-lam₁) := by

    rw [abs_mul,abs_of_pos (sub_pos.mpr hlam)]

    exact mul_le_mul_of_nonneg_right
      hvErr (sub_nonneg.mpr hlam.le)

  have hErrMotion :
      |(-2*B)*(q*(e₂-e₁)-1)| ≤ 2*B*δ := by

    rw [abs_mul,
      show -2*B = -(2*B) by ring,
      abs_neg,abs_of_nonneg
        (show 0 ≤ 2*B by positivity)]

    exact mul_le_mul_of_nonneg_left
      hScaled (by positivity)

  have hCombined :
      |Θ e₂ lam₂-Θ e₁ lam₁+2*B|
        ≤ E*((e₂-e₁)+(lam₂-lam₁))+2*B*δ := by

    rw [hΔ]

    rw [show
      DE u lam₂*(e₂-e₁)+
        DL e₁ v*(lam₂-lam₁)+2*B =
      (DE u lam₂+2*B*q)*(e₂-e₁)+
        DL e₁ v*(lam₂-lam₁)+
        (-2*B)*(q*(e₂-e₁)-1) by ring]

    have J₁ := abs_add_le
      ((DE u lam₂+2*B*q)*(e₂-e₁))
      (DL e₁ v*(lam₂-lam₁))

    have J₂ := abs_add_le
      ((DE u lam₂+2*B*q)*(e₂-e₁)+
        DL e₁ v*(lam₂-lam₁))
      ((-2*B)*(q*(e₂-e₁)-1))

    linarith only [
      J₁,J₂,hErrE,hErrL,hErrMotion]

  have hEnonneg : 0 ≤ E :=
    (abs_nonneg _).trans huErr

  have hFinal :
      |Θ e₂ lam₂-Θ e₁ lam₁+2*B|
        ≤ 2*B*δ+E*((2+δ)/q) := by

    have J :=
      mul_le_mul_of_nonneg_left
        hLength hEnonneg

    linarith only [hCombined,J]

  -- Exact literal period, retained separately.
  have hPeriod (lam : ℝ) :
      (c18Period lam).im = 2*Real.pi*lam := by

    simp [c18Period,Complex.mul_re,
      Complex.mul_im] <;> ring

  have hLit₁ :
      Θlit e₁ lam₁ =
        Θ e₁ lam₁+2*Real.pi*q*lam₁ := by

    dsimp only [Θlit,Θ,tempoUnwrappedPhase]

    rw [hA₁,Complex.add_im,hPeriod]

    ring

  have hLit₂ :
      Θlit e₂ lam₂ =
        Θ e₂ lam₂+2*Real.pi*q*lam₂ := by

    dsimp only [Θlit,Θ,tempoUnwrappedPhase]

    rw [hA₂,Complex.add_im,hPeriod]

    ring

  have hPeriodStep :
      2*Real.pi*q*(lam₂-lam₁) =
        2*Real.pi := by

    calc
      _ = (2*Real.pi)*(q*(lam₂-lam₁)) := by ring
      _ = _ := by rw [hmesh,mul_one]

  refine ⟨hFinal,?_,?_,?_⟩

  · rw [hLit₁,hLit₂]
    linarith only [hPeriodStep]

  · exact
      (Hball (e₁,lam₁)
        (hPoint e₁ lam₁ he₁ hl₁)).2.2

  · exact
      (Hball (e₂,lam₂)
        (hPoint e₂ lam₂ he₂ hl₂)).2.2

end
end Nuttall.DeficitII
