import Nuttall.DeficitIIPhysicalNeighboringWindow
import Nuttall.DeficitIISaddlePhysicalSignedSlopes
import Nuttall.DeficitIICentralPhysicalIVT
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Metric Filter
open scoped Topology

noncomputable section

/-- One common physical amplitude on the D29
rectangle, with both derivative families.

Literal zeros of D36 are preserved by exact
action and prefactor identification. -/
theorem d51_common_tuning_rectangle
    (t₀ B : ℝ)
    (hB : 0 < B)
    (X : TempoParam → TempoJointSpace)
    (hX : AnalyticAt ℝ X (0,1))
    (hX0 : X (0,1) = tempoJointBase)
    (s : ℝ)
    (hs : 0 < s)
    (α : ℂ)
    (hα : α^2 = I)

    -- Retain the uniqueness receipt of the
    -- SAME D35 germ used by D36.
    (h35 : ∀ᶠ p in 𝓝 ((0,1):TempoParam),

      0 ≤ p.1 →
      0 < p.2 →
      p.2 ≤ 4/3 →

      ∀ (S : TempoA16Saddle p.1 p.2)
        (z : ℂ),

        z ∈ ball (0:ℂ) s →

        z*tempoSaddleH S.a S.b S.u S.h S.R
          p.1 (z^2) = ((B*p.1:ℝ):ℂ) →

        X p =
          (c18Params
            S.a S.b S.u S.h S.R p.1,z)) :

    ∃ K > 0, ∃ N > 0,

    ∀ᶠ q : ℕ in atTop,
      ∀ hq : 0 < q,

      let e₀ := tempoPhysicalEps q hq t₀
      let l := d18Left B e₀

      ∀ χ : TempoParam → ℝ → ℝ,

      ∃ A P : TempoParam → ℂ,

        let H (e lam : ℝ) :=
          tempoLogAmplitude (q:ℝ) e
            (A (e,lam))
            (Complex.log (P (e,lam)))

        let DE (e lam : ℝ) :=
          deriv (fun t => H t lam) e

        let DL (e lam : ℝ) :=
          deriv (fun t => H e t) lam

        e₀/2 ≤ l ∧

        ∀ lam₁ lam₂ : ℝ,

          lam₁ < lam₂ →

          |lam₁-(1+e₀*tempoA16CentralU e₀)|
            < 10/(q:ℝ) →

          |lam₂-(1+e₀*tempoA16CentralU e₀)|
            < 10/(q:ℝ) →

          -- Strict containment of the closed
          -- rectangle in the original window.
          (∀ e ∈ Icc l e₀,
            ∀ lam ∈ Icc lam₁ lam₂,

              (e,lam) ∈
                d50OpenWindow e₀ (q:ℝ)
                  (2*B^2)) ∧

          -- Both D48 derivative receipts.
          (∀ e ∈ Icc l e₀,
            ∀ lam ∈ Icc lam₁ lam₂,

              (HasDerivAt (fun t => H t lam)
                (DE e lam) e ∧

               |DE e lam+2*B*(q:ℝ)*e|
                 ≤ K*(q:ℝ)*e^2+(N+2)/e ∧

               DE e lam ≤ -B*(q:ℝ)*e) ∧

              (HasDerivAt (fun t => H e t)
                (DL e lam) lam ∧

               |DL e lam-2*B*(q:ℝ)*e|
                 ≤ K*(q:ℝ)*e^2+N ∧

               B*(q:ℝ)*e ≤ DL e lam)) ∧

          -- Preserve any actual D36 zero
          -- supplied with its exact identities.
          (∀ e ∈ Icc l e₀,
            ∀ lam ∈ Icc lam₁ lam₂,

            ∀ A₀ P₀ : ℝ → ℂ,

              A₀ e =
                c18JointPhi (X (e,lam))+
                  c18Period lam-
                  ((B*e:ℝ):ℂ)*
                    c18JointW (X (e,lam)) →

              P₀ e = d17P B (X (e,lam)) →

              d18Amplitude (q:ℝ) A₀ P₀ e = 0 →

              A (e,lam) = A₀ e ∧
              P (e,lam) = P₀ e ∧
              H e lam = 0) := by

  let M := 2*B^2

  have hM : 0 ≤ M := by
    dsimp [M]
    positivity

  obtain ⟨r,hr,hr1,H50⟩ :=
    d50_physical_neighboring_window
      t₀ M B hM hB X s hs α hα h35

  obtain ⟨K,hK,N,hN,H47⟩ :=
    d47_physical_signed_slopes
      t₀ M B hM hB X hX hX0 α hα

  refine ⟨K,hK,N,hN,?_⟩

  filter_upwards [
    H50,H47,

    eventually_tempo_physicalEps_small t₀
      (show 0 < 1/(2*(B+1)) by positivity)]
    with q H50' H47' Hsmall

  intro hq e₀ l χ

  have he₀ : 0 < e₀ :=
    tempo_physicalEps_pos q hq t₀

  -- Left endpoint guard required by D48.
  have hBe : B*e₀ ≤ 1/2 := by

    have J :=
      (lt_div_iff₀
        (show 0 < 2*(B+1) by positivity)).mp
          (Hsmall hq)

    nlinarith only [J,he₀.le]

  have hsmall : 2*B^2*e₀^2 ≤ 1/2 := by

    have J :=
      pow_le_pow_left₀
        (mul_nonneg hB.le he₀.le) hBe 2

    nlinarith only [J]

  have hhalf : e₀/2 ≤ l :=
    (d18_left_bounds hB he₀ hsmall).1

  -- ONE literal family for the entire window.
  obtain ⟨A,P,hNear⟩ :=
    H50' hq χ

  refine ⟨A,P,?_⟩

  intro H DE DL

  refine ⟨hhalf,?_⟩

  intro lam₁ lam₂ hlam hnear₁ hnear₂

  -- The closed D29 rectangle is strictly
  -- contained in the existing open window.
  have hInside
      (e : ℝ) (he : e ∈ Icc l e₀)
      (lam : ℝ) (hl : lam ∈ Icc lam₁ lam₂) :

      (e,lam) ∈
        d50OpenWindow e₀ (q:ℝ) M := by

    change
      |e-e₀| < (M+1)*e₀^3 ∧

      |lam-(1+e₀*tempoA16CentralU e₀)|
        < 10/(q:ℝ)

    constructor

    · rw [abs_of_nonpos
        (sub_nonpos.mpr he.2)]

      have J := he.1

      change d18Left B e₀ ≤ e at J

      unfold d18Left at J

      dsimp [M]

      nlinarith only [J,pow_pos he₀ 3]

    · apply abs_lt.mpr

      exact ⟨
        by linarith only [
          (abs_lt.mp hnear₁).1,hl.1],

        by linarith only [
          (abs_lt.mp hnear₂).2,hl.2]⟩

  -- Apply D47 with the exact D50 receipt.
  -- No new amplitude or saddle is selected.
  have hSlopes
      (e : ℝ) (he : e ∈ Icc l e₀)
      (lam : ℝ) (hl : lam ∈ Icc lam₁ lam₂) :

      (HasDerivAt (fun t => H t lam)
        (DE e lam) e ∧

       |DE e lam+2*B*(q:ℝ)*e|
         ≤ K*(q:ℝ)*e^2+(N+2)/e ∧

       DE e lam ≤ -B*(q:ℝ)*e) ∧

      (HasDerivAt (fun t => H e t)
        (DL e lam) lam ∧

       |DL e lam-2*B*(q:ℝ)*e|
         ≤ K*(q:ℝ)*e^2+N ∧

       B*(q:ℝ)*e ≤ DL e lam) := by

    have hp := hInside e he lam hl

    have hwin :
        |e-e₀| < (M+1)*e₀^3 ∧

        |lam-(1+e₀*tempoA16CentralU e₀)|
          < 10/(q:ℝ) := hp

    obtain ⟨de,dl,hde,hdl,hErrE,hErrL,
      hNeg,hPos,_,_⟩ :=

      H47' hq e lam
        hwin.1.le hwin.2.le
        r A P (hNear (e,lam) hp)

    -- Canonical derivatives of ONE H,
    -- rather than pointwise derivative choices.
    have hdeEq : DE e lam = de :=
      hde.deriv

    have hdlEq : DL e lam = dl :=
      hdl.deriv

    rw [hdeEq,hdlEq]

    exact ⟨⟨hde,hErrE,hNeg⟩,
      ⟨hdl,hErrL,hPos⟩⟩

  refine ⟨hInside,hSlopes,?_⟩

  -- Transfer the literal D36 zero, preserving
  -- both the complex action and prefactor.
  intro e he lam hl A₀ P₀ hA₀ hP₀ hzero

  have hp := hInside e he lam hl

  have hHere :=
    (hNear (e,lam) hp).self_of_nhds

  have hAe : A (e,lam) = A₀ e :=
    hHere.1.1.trans hA₀.symm

  have hPe : P (e,lam) = P₀ e :=
    hHere.1.2.trans hP₀.symm

  refine ⟨hAe,hPe,?_⟩

  change
    tempoLogAmplitude (q:ℝ) e
      (A (e,lam))
      (Complex.log (P (e,lam))) = 0

  rw [hAe,hPe]

  exact hzero

end
end Nuttall.DeficitII
