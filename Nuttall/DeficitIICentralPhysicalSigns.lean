import Nuttall.DeficitIICentralEndpointBrackets
import Nuttall.DeficitIISaddlePhysicalComposition
import Nuttall.DeficitIIPhysicalPrefactorBudget
import Nuttall.DeficitIICentralAmplitudeScale
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Metric Filter
open scoped Topology

noncomputable section

/-- Literal action, at the selected D33 root. -/
def d34Action {e lam : ℝ}
    (B : ℝ) (S : TempoA16Saddle e lam)
    (χ : ℝ → ℝ) (z : ℂ) : ℂ :=
  let w := c18W S.a S.b z
  c18LiteralPhi
    S.a S.b S.u S.h S.R lam e χ w -
      ((B*e:ℝ):ℂ)*w

/-- The exact regular prefactor D17. -/
def d34Prefactor {e lam : ℝ}
    (B : ℝ) (S : TempoA16Saddle e lam)
    (z : ℂ) : ℂ :=
  d17P B
    (c18Params S.a S.b S.u S.h S.R e,z)

/-- Physical endpoint signs, before any
continuity or intermediate-value argument. -/
theorem d34_physical_endpoint_signs
    (t₀ B : ℝ)
    (hB : 0 < B)
    (α : ℂ)
    (hα : α^2 = I) :

    ∃ s > 0,

    ∀ᶠ q : ℕ in atTop,
      ∀ (hq : 0 < q) (lam : ℝ),

      let e₀ := tempoPhysicalEps q hq t₀

      |lam-(1+e₀*tempoA16CentralU e₀)| ≤
        10/(q:ℝ) →

      let l := d18Left B e₀

      ∀ χ : ℝ → ℝ → ℝ,

      ∃ A P : ℝ → ℂ,

        (∀ e ∈ Icc l e₀,
          ∃ (S : TempoA16Saddle e lam) (z : ℂ),
            z ∈ closedBall (0:ℂ) s ∧
            z*tempoSaddleH
              S.a S.b S.u S.h S.R e (z^2) =
                ((B*e:ℝ):ℂ) ∧
            (7/16:ℝ)*‖z‖ ≤ ‖((B*e:ℝ):ℂ)‖ ∧
            c18ActualLift S.a S.b (χ e)
              (c18W S.a S.b z) = z ∧
            A e = d34Action B S (χ e) z ∧
            P e = d34Prefactor B S z) ∧

        (∀ e ∈ Icc l e₀,
          P e ≠ 0 ∧
          |Real.log ‖P e‖| ≤ d24LogBudget B) ∧

        0 < (B^3/6)*(q:ℝ)*e₀^4 ∧

        (B^3/6)*(q:ℝ)*e₀^4 ≤
          d18Amplitude (q:ℝ) A P l ∧

        d18Amplitude (q:ℝ) A P e₀ ≤
          -((B^3/6)*(q:ℝ)*e₀^4) := by

  classical

  let M := 2*B^2

  have hM : 0 ≤ M := by
    dsimp [M]
    positivity

  obtain ⟨a,_,H29⟩ :=
    d29_physical_endpoint_brackets t₀ B hB

  obtain ⟨r,hr,hr1,s,hs,hsr,N,hN,E,hE,H33⟩ :=
    d33_physical_saddle_composition
      t₀ M B hM hB α hα

  refine ⟨s,hs,?_⟩

  filter_upwards [
    H29,H33,

    eventually_d26_physical_prefactor_budget
      t₀ M B hM hB,

    eventually_tempo_amplitude_scale
      t₀ (d24LogBudget B)
      (show 0 < B^3/6 by positivity),

    eventually_tempo_physicalEps_small t₀
      (show 0 < 1/(4*B^2) by positivity),

    eventually_tempo_physicalEps_small t₀
      (show 0 < B^3/(6*(E+1)) by positivity)]
    with q H29' H33' H26 Hscale HB HE

  intro hq lam e₀ hnear l χ

  obtain ⟨he₀,he₀1,hmesh,hscale⟩ :=
    Hscale hq

  obtain ⟨hlpos,hlt,_,haR,haL,hGeom,_⟩ :=
    H29' hq lam hnear

  have hqR : (1:ℝ) ≤ (q:ℝ) := by
    exact_mod_cast (show 1 ≤ q by omega)

  have hqpos : 0 < (q:ℝ) := by
    linarith only [hqR]

  have hsmall : 2*B^2*e₀^2 ≤ 1/2 := by

    have J := (lt_div_iff₀
      (show 0 < 4*B^2 by positivity)).mp
        (HB hq)

    have K := mul_le_mul_of_nonneg_left
      (show e₀^2 ≤ e₀ by
        nlinarith only [
          mul_nonneg he₀.le
            (sub_nonneg.mpr he₀1)])
      (show 0 ≤ 2*B^2 by positivity)

    nlinarith only [J,K]

  have hEs : E*e₀ ≤ B^3/6 := by

    have J := (lt_div_iff₀
      (show 0 < 6*(E+1) by positivity)).mp
        (HE hq)

    nlinarith only [J,he₀.le]

  have hhalf : e₀/2 ≤ l :=
    (d18_left_bounds hB he₀ hsmall).1

  have hclose (e : ℝ) (he : e ∈ Icc l e₀) :
      |e-e₀| ≤ (M+1)*e₀^3 := by

    rw [abs_of_nonpos (sub_nonpos.mpr he.2)]

    have J := he.1
    change d18Left B e₀ ≤ e at J

    unfold d18Left at J
    dsimp [M]

    nlinarith only [J,pow_nonneg he₀.le 3]

  -- Actual physical data at every point.
  -- No regularity of a pointwise choice assumed.

  have hdata (v : Icc l e₀) :
      ∃ (S : TempoA16Saddle v.val lam) (z : ℂ),

        z ∈ closedBall (0:ℂ) s ∧

        z*tempoSaddleH S.a S.b S.u S.h S.R
          v.val (z^2) = ((B*v.val:ℝ):ℂ) ∧

        (7/16:ℝ)*‖z‖ ≤ ‖((B*v.val:ℝ):ℂ)‖ ∧

        c18ActualLift S.a S.b (χ v.val)
          (c18W S.a S.b z) = z ∧

        |(d34Action B S (χ v.val) z).re +
          B*v.val*(a (v.val,lam)+
            (2/3)*B^2*v.val^3)| ≤ E*v.val^5 ∧

        d34Prefactor B S z ≠ 0 ∧

        |Real.log ‖d34Prefactor B S z‖| ≤
          d24LogBudget B := by

    have hv := hclose v.val v.property

    obtain ⟨_,_,⟨S⟩,hAll⟩ :=
      H33' hq v.val lam hv hnear

    obtain ⟨_,_,hBranch⟩ := hAll S

    obtain ⟨z,⟨hz,hstat,hsize,_,_,_,
        hLift,_,_,herr⟩,_⟩ :=
      hBranch (χ v.val)

    have ha := (hGeom v.val v.property).2 S

    have hErr :
        |(d34Action B S (χ v.val) z).re +
          B*v.val*(a (v.val,lam)+
            (2/3)*B^2*v.val^3)| ≤ E*v.val^5 := by

      simpa only [d34Action,ha] using herr

    obtain ⟨_,_,hPne,hPlog⟩ :=
      H26 hq v.val lam hv hnear S z hsize

    exact ⟨S,z,hz,hstat,hsize,hLift,
      hErr,hPne,hPlog⟩

  choose T Z hZ using hdata

  -- Totalization outside the interval only
  -- accommodates d18_action_endpoint_signs.

  let A (e : ℝ) : ℂ :=
    if h : e ∈ Icc l e₀ then
      d34Action B (T ⟨e,h⟩) (χ e) (Z ⟨e,h⟩)
    else 0

  let P (e : ℝ) : ℂ :=
    if h : e ∈ Icc l e₀ then
      d34Prefactor B (T ⟨e,h⟩) (Z ⟨e,h⟩)
    else 0

  have hErr (e : ℝ) (he : e ∈ Icc l e₀) :
      |(A e).re+B*e*(a (e,lam)+
        (2/3)*B^2*e^3)| ≤ E*e^5 := by

    obtain ⟨_,_,_,_,J,_,_⟩ :=
      hZ ⟨e,he⟩

    simpa only [A,dif_pos he] using J

  have hP (e : ℝ) (he : e ∈ Icc l e₀) :
      P e ≠ 0 ∧
      |Real.log ‖P e‖| ≤ d24LogBudget B := by

    obtain ⟨_,_,_,_,_,J,K⟩ :=
      hZ ⟨e,he⟩

    simpa only [P,dif_pos he] using
      And.intro J K

  -- Reuse D18: actual action signs.

  obtain ⟨hAL,hAR⟩ :=
    d18_action_endpoint_signs
      (fun e => a (e,lam)) A
      hB he₀ hsmall hE hEs haR haL hErr

  -- D19a + D26: logarithmic correction cost.
  have hcost (e : ℝ) (he : e ∈ Icc l e₀) :
      |-(Real.log (q:ℝ)/2) -
        (3/2)*Real.log e + Real.log ‖P e‖|
          ≤ 2*Real.log (q:ℝ)+d24LogBudget B := by

    have hlogq := Real.log_nonneg hqR

    have hloge := Real.log_nonpos
      (hlpos.le.trans he.1) (he.2.trans he₀1)

    have hlo := Real.log_le_log
      (one_div_pos.mpr hqpos)
      (hmesh.trans (hhalf.trans he.1))

    rw [one_div,Real.log_inv] at hlo

    obtain ⟨hPL,hPR⟩ :=
      abs_le.mp (hP e he).2

    exact abs_le.mpr
      ⟨by linarith only [hlogq,hloge,hlo,hPL],
       by linarith only [hlogq,hloge,hlo,hPR]⟩

  have hbudget :
      2*Real.log (q:ℝ)+d24LogBudget B ≤
        (B^3/6)*(q:ℝ)*e₀^4 :=
    (le_abs_self _).trans hscale.le

  have hlMem : l ∈ Icc l e₀ :=
    left_mem_Icc.mpr hlt.le

  have hrMem : e₀ ∈ Icc l e₀ :=
    right_mem_Icc.mpr hlt.le

  have hleft :
      (B^3/6)*(q:ℝ)*e₀^4 ≤
        d18Amplitude (q:ℝ) A P l := by

    have J := mul_le_mul_of_nonneg_left
      hAL hqpos.le

    have K := (abs_le.mp (hcost l hlMem)).1

    unfold d18Amplitude tempoLogAmplitude
    rw [Complex.log_re]

    nlinarith only [J,K,hbudget]

  have hright :
      d18Amplitude (q:ℝ) A P e₀ ≤
        -((B^3/6)*(q:ℝ)*e₀^4) := by

    have J := mul_le_mul_of_nonneg_left
      hAR hqpos.le

    have K := (abs_le.mp (hcost e₀ hrMem)).2

    unfold d18Amplitude tempoLogAmplitude
    rw [Complex.log_re]

    nlinarith only [J,K,hbudget]

  refine ⟨A,P,?_,hP,by positivity,hleft,hright⟩

  intro e he

  obtain ⟨hz,hstat,hsize,hLift,_,_,_⟩ :=
    hZ ⟨e,he⟩

  exact ⟨T ⟨e,he⟩,Z ⟨e,he⟩,
    hz,hstat,hsize,hLift,
    by simp only [A,dif_pos he],
    by simp only [P,dif_pos he]⟩

end
end Nuttall.DeficitII
