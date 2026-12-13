import Nuttall.DeficitIIBetaLimit
import Nuttall.DeficitIITuningParameterGuards
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Metric Filter
open scoped Topology ComplexConjugate

noncomputable section

local notation "B" => (2*Real.log 2)

/-- Points of the original physical windows.
The centers are retained from D55. -/
structure D60WindowPoint
    (t₀ : ℝ)
    (center : ℕ → Fin 5 → ℝ) where

  q : ℕ
  hq : 0 < q
  j : Fin 5
  e : ℝ

  close :
    |center q j-tempoPhysicalEps q hq t₀|
      ≤ 2*B^2*(tempoPhysicalEps q hq t₀)^3

  window :
    e ∈ Icc
      (center q j-10/(q:ℝ))
      (center q j+10/(q:ℝ))

abbrev d60Eps0
    {t₀ : ℝ}
    {center : ℕ → Fin 5 → ℝ}
    (i : D60WindowPoint t₀ center) : ℝ :=
  tempoPhysicalEps i.q i.hq t₀

/-- Uniform in every admissible window point,
with the original integer rank index retained. -/
def d60WindowFilter
    (t₀ : ℝ)
    (center : ℕ → Fin 5 → ℝ) :
    Filter (D60WindowPoint t₀ center) :=
  Filter.comap
    (fun i : D60WindowPoint t₀ center => i.q)
    atTop

/-- Transfer the literal C10 beta asymptotic
to the epsilon0 scale used by D58.

The primitive kernel asymptotics are explicit.
No determinant or quotient remainder is assumed. -/
theorem eventually_d60_physical_beta_margin
    (t₀ dA : ℝ)
    (ht₀ : 0 < t₀)
    (hdA : 0 ≤ dA)
    (hdAB : dA < B)
    (center : ℕ → Fin 5 → ℝ)

    (z v g h gp D Dm :
      D60WindowPoint t₀ center → ℂ)

    (n : D60WindowPoint t₀ center → ℤ) :

    let F := d60WindowFilter t₀ center

    let β (i : D60WindowPoint t₀ center) :=
      c10Beta
        (c10Diagonal (gp i) (D i))
        (c10Off (z i) (v i)
          (g i) (h i) (D i) (Dm i))

    -- Exactly the primitive C10 inputs,
    -- now on the common physical window filter.
    Tendsto
      (fun i => ‖Complex.exp (g i)‖^2/i.e)
      F (𝓝 (B/2)) →

    Tendsto
      (fun i =>
        ((i.e^2:ℝ):ℂ)*(I*gp i))
      F (𝓝 ((1/(4*B^2):ℝ):ℂ)) →

    Tendsto
      (fun i => ‖v i-z i‖)
      F (𝓝 4) →

    (∀ᶠ i in F,
      h i = -conj (g i)+
        n i • (2*(Real.pi:ℂ)*I)) →

    (∀ᶠ i in F, Dm i = conj (D i)) →

    (∀ᶠ i in F,
      v i-z i ≠ 0 ∧
      gp i ≠ 0 ∧ D i ≠ 0) →

    let b := (B+dA)/2

    dA < b ∧ b < B ∧

    ∀ᶠ q : ℕ in atTop,

      ∀ i : D60WindowPoint t₀ center,

        i.q = q →

        b*d60Eps0 i < β i := by

  intro F β hExp hDerivative hGap
    hReflection hDReflection hNZ b

  have hB : 0 < B := c10_B_pos

  have hdb : dA < b := by
    dsimp [b]
    linarith only [hdAB]

  have hbB : b < B := by
    dsimp [b]
    linarith only [hdAB]

  let a := (B+b)/2
  let η := (a-b)/a

  have hb : 0 < b :=
    hdA.trans_lt hdb

  have hba : b < a := by
    dsimp [a]
    linarith only [hbB]

  have haB : a < B := by
    dsimp [a]
    linarith only [hbB]

  have ha : 0 < a :=
    hb.trans hba

  have hη : 0 < η :=
    div_pos (sub_pos.mpr hba) ha

  -- A15: exact physical comparison on every
  -- point of the original tuning windows.
  have Hguard :=
    eventually_tempo_tuning_parameter_guards
      t₀ (2*B^2) 128 1 η
      ht₀ (by positivity)
      (by norm_num) zero_lt_one hη

  have hPhys :
      ∀ᶠ i in F,

        0 < i.e ∧

        |i.e/d60Eps0 i-1| ≤ η ∧

        i.e/d60Eps0 i ≤ 3/2 := by

    dsimp only [F,d60WindowFilter]

    apply Filter.eventually_comap.mpr

    filter_upwards [Hguard] with q Hq

    intro i hi
    subst q

    obtain ⟨he,_,_,_,hrel,_,hupper,_⟩ :=
      Hq i.hq (center i.q i.j) i.e
        i.close i.window

    exact ⟨he,hrel,hupper⟩

  -- The physical epsilon tends uniformly to 0.
  have hε :
      Tendsto (fun i => i.e) F (𝓝 0) := by

    apply Metric.tendsto_nhds.mpr

    intro r hr

    have Hsmall :=
      eventually_tempo_physicalEps_small
        t₀ (show 0 < r/2 by positivity)

    have hSmall :
        ∀ᶠ i in F,
          d60Eps0 i < r/2 := by

      dsimp only [F,d60WindowFilter]

      apply Filter.eventually_comap.mpr

      filter_upwards [Hsmall] with q Hq

      intro i hi
      subst q

      exact Hq i.hq

    filter_upwards [hPhys,hSmall]
      with i hi hs

    have he₀ : 0 < d60Eps0 i :=
      tempo_physicalEps_pos i.q i.hq t₀

    have hu :=
      (div_le_iff₀ he₀).mp hi.2.2

    rw [Real.dist_eq,sub_zero,
      abs_of_pos hi.1]

    linarith only [hu,hs,hr]

  -- Reuse the literal C10 beta limit.
  have hBeta :
      Tendsto
        (fun i => β i/i.e)
        F (𝓝 B) :=

    c10_beta_div_epsilon_limit
      F (fun i => i.e)
      z v g h gp D Dm n B
      hB hε
      (hPhys.mono (fun _ hi => hi.1))
      hExp hDerivative hGap
      hReflection hDReflection hNZ

  have hLower :
      ∀ᶠ i in F, a < β i/i.e :=
    hBeta.eventually (Ioi_mem_nhds haB)

  have hFactor :
      a*(1-η) = b := by

    dsimp only [η]
    field_simp [ha.ne'] <;> ring

  have hBound :
      ∀ᶠ i in F,
        b*d60Eps0 i < β i := by

    filter_upwards [hPhys,hLower]
      with i hi hβ

    have he₀ : 0 < d60Eps0 i :=
      tempo_physicalEps_pos i.q i.hq t₀

    have hratio :
        1-η ≤ i.e/d60Eps0 i := by

      linarith only [(abs_le.mp hi.2.1).1]

    have heLower :
        (1-η)*d60Eps0 i ≤ i.e :=
      (le_div_iff₀ he₀).mp hratio

    calc
      b*d60Eps0 i =
          a*((1-η)*d60Eps0 i) := by
        rw [← hFactor]
        ring

      _ ≤ a*i.e :=
        mul_le_mul_of_nonneg_left
          heLower ha.le

      _ < β i :=
        (lt_div_iff₀ hi.1).mp hβ

  refine ⟨hdb,hbB,?_⟩

  -- Uniform threshold for ALL window points,
  -- not just one selected sequence.
  simpa only [
    F,d60WindowFilter,
    Filter.eventually_comap]
    using hBound

end
end Nuttall.DeficitII
