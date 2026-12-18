import Nuttall.DeficitIILiteralWindowTransport
import Nuttall.DeficitIISaddleCurvature
import Nuttall.DeficitIIRemainderAsymptotics
import Mathlib.Tactic

namespace Nuttall.DeficitII

open MeasureTheory Set Filter Asymptotics
open Nuttall.DeficitI
open scoped Topology

noncomputable section

/-! C15: quantitative budget for the two literal
saddle masses. No assumption of (15) or (17). -/

theorem c15_scale_le_one
    {q : ℕ} (hq : 0 < q) :
    c13Scale (q : ℝ) ≤ 1 := by
  unfold c13Scale
  apply Real.rpow_le_one_of_one_le_of_nonpos
  · exact_mod_cast hq
  · norm_num

theorem c15_scale_four
    {q : ℕ} (hq : 0 < q) :
    (q : ℝ) * (c13Scale (q : ℝ))^4 =
      1 / c13Scale (q : ℝ) := by

  have hqR : 0 < (q : ℝ) := by
    exact_mod_cast hq

  have hs := c13_scale_pos hqR
  have H := c13_scale_identity hqR

  apply (eq_div_iff hs.ne').mpr

  calc
    _ = (q : ℝ) *
        (c13Scale (q : ℝ))^5 := by ring
    _ = 1 := H

/-! Literal amplitude, including the complete
Dirichlet tail. -/

def c15AmpBase (c P L : ℝ) : ℝ :=
  P * (129 / (4*c)) + L

def c15AmpConst (c P L : ℝ) : ℝ :=
  c15AmpBase c P L +
    (P + c15AmpBase c P L) *
      (5 / (2*c*Real.log (3/2)))

theorem c15_literal_amplitude
    (q : ℕ) (ε c P L : ℝ)
    (z : ℂ) (u : ℝ)
    (hq : 0 < q)
    (hc : 0 < c)
    (hP : 0 ≤ P)
    (hL : 0 ≤ L)
    (he : c13Scale (q : ℝ) ≤ ε)
    (hx : c * ε^3 ≤ z.re)
    (hguard : 32 ≤ 4*(q : ℝ)*c*ε^4)
    (hu : |u| ≤ c13Width (q : ℝ))
    (hPz : ‖z ^ (7/4 : ℂ)‖ ≤ P)
    (hPw :
      ‖(c13Vertical z u) ^ (7/4 : ℂ)‖ ≤ P)
    (hmove :
      ‖(c13Vertical z u) ^ (7/4 : ℂ) -
        z ^ (7/4 : ℂ)‖ ≤
          L * c13Width (q : ℝ)) :
    ‖c13Amplitude q ε z u -
      z ^ (7/4 : ℂ)‖ ≤
        c15AmpConst c P L *
          c13Scale (q : ℝ) := by

  let s := c13Scale (q : ℝ)
  let d := 4*(q : ℝ)*ε
  let w := c13Vertical z u
  let V := 5 / (2*c*Real.log (3/2))
  let U₀ := c15AmpBase c P L

  have hqR : 0 < (q : ℝ) := by
    exact_mod_cast hq

  have hs : 0 < s :=
    c13_scale_pos hqR

  have hs1 : s ≤ 1 :=
    c15_scale_le_one hq

  have he0 : 0 < ε :=
    hs.trans_le he

  have hd : 0 < d := by
    dsimp [d]
    positivity

  have hV : 0 ≤ V := by
    dsimp [V]
    positivity

  have hU₀ : 0 ≤ U₀ := by
    dsimp [U₀, c15AmpBase]
    positivity

  have hwre : w.re = z.re := by
    simp [w, c13Vertical, Complex.mul_re]

  have hw0 : 0 ≤ w.re := by
    rw [hwre]
    exact (by positivity : 0 ≤ c*ε^3).trans hx

  have hden :
      4*(q : ℝ)*c*ε^4 ≤ d*‖w‖ := by

    have hw : c*ε^3 ≤ ‖w‖ := by
      rw [← hwre] at hx
      exact hx.trans (Complex.re_le_norm w)

    calc
      _ = d*(c*ε^3) := by
        dsimp [d]
        ring
      _ ≤ _ :=
        mul_le_mul_of_nonneg_left hw hd.le

  have hlarge : 32 ≤ d*‖w‖ :=
    hguard.trans hden

  have hdenpos : 0 < d*‖w‖ := by
    linarith only [hlarge]

  have hqe : 1/s ≤ (q : ℝ)*ε^4 := by
    rw [← c15_scale_four hq]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hs.le he 4) hqR.le

  have hinv :
      4*c/s ≤ d*‖w‖ := by
    calc
      _ = (4*c)*(1/s) := by ring
      _ ≤ (4*c)*((q : ℝ)*ε^4) :=
        mul_le_mul_of_nonneg_left hqe
          (by positivity)
      _ = 4*(q : ℝ)*c*ε^4 := by ring
      _ ≤ _ := hden

  have hrat :
      129/(d*‖w‖) ≤ (129/(4*c))*s := by

    apply (div_le_iff₀ hdenpos).mpr

    calc
      (129 : ℝ) =
          ((129/(4*c))*s)*(4*c/s) := by
        field_simp [hc.ne', hs.ne'] <;> ring
      _ ≤ _ :=
        mul_le_mul_of_nonneg_left hinv
          (by positivity)

  have htail :
      ‖c13RelativeTail d w‖ ≤ V*s :=
    c13_relative_tail_linear
      q ε c z.re s w hq hc hs he
      (c13_scale_identity hqR)
      hx
      (by rw [hwre])
      (by linarith only [hguard])

  have hs2 : s^2 ≤ s := by
    nlinarith only [
      mul_nonneg hs.le (sub_nonneg.mpr hs1)]

  have hbase :
      P*(129/(d*‖w‖)) +
        L*s^2 ≤ U₀*s := by

    calc
      _ ≤ P*((129/(4*c))*s) + L*s :=
        add_le_add
          (mul_le_mul_of_nonneg_left hrat hP)
          (mul_le_mul_of_nonneg_left hs2 hL)
      _ = _ := by
        dsimp [U₀, c15AmpBase]
        ring

  have hbase₁ :
      P*(129/(d*‖w‖)) +
        L*s^2 ≤ U₀ :=
    hbase.trans
      (mul_le_of_le_one_right hU₀ hs1)

  have H :=
    c13_literal_amplitude_error
      d z w P L (s^2) (V*s)
      hd hw0 hlarge hPw hmove htail

  change
    ‖firstModePrefactor d w *
      (1+c13RelativeTail d w) -
        z ^ (7/4 : ℂ)‖ ≤
      c15AmpConst c P L*s

  refine H.trans ?_

  calc
    _ ≤ U₀*s + (P+U₀)*(V*s) :=
      add_le_add hbase
        (mul_le_mul_of_nonneg_right
          (add_le_add hPz hbase₁)
          (mul_nonneg hV hs.le))
    _ = _ := by
      dsimp [U₀, V, c15AmpConst]
      ring

/-! Exact conversion of a cubic local phase
bound to the remainder appearing in C13d. -/

theorem c15_scaled_cubic
    (q : ℕ) (ε T : ℝ)
    (φ : ℂ → ℂ) (z κ : ℂ)
    (u : ℝ)
    (hq : 0 < q)
    (hT : 0 ≤ T)
    (hu : |u| ≤ c13Width (q : ℝ))
    (hTaylor :
      ‖c13Action ε φ (c13Vertical z u) -
        c13Action ε φ z +
          κ/2*(u : ℂ)^2‖ ≤ T*|u|^3) :
    ‖c13Remainder q ε φ z
      ((q : ℂ)*κ/2) u‖ ≤
        T*c13Scale (q : ℝ) := by

  let s := c13Scale (q : ℝ)

  have hqR : 0 < (q : ℝ) := by
    exact_mod_cast hq

  have hs := c13_scale_identity hqR

  have heq :
      c13Remainder q ε φ z
        ((q : ℂ)*κ/2) u =
      (q : ℂ) *
        (c13Action ε φ (c13Vertical z u) -
          c13Action ε φ z +
            κ/2*(u : ℂ)^2) := by
    unfold c13Remainder
    ring

  rw [heq, norm_mul, Complex.norm_natCast]

  calc
    _ ≤ (q : ℝ)*(T*|u|^3) :=
      mul_le_mul_of_nonneg_left
        hTaylor hqR.le
    _ ≤ (q : ℝ)*(T*(s^2)^3) := by
      have hu' : |u| ≤ s ^ 2 := by simpa only [s, c13Width] using hu
      gcongr
    _ = T*((q : ℝ)*s^5)*s := by ring
    _ = T*s := by rw [hs, mul_one]

/-! Gaussian estimates with their absolute
normalization retained. -/

theorem c15_gaussian_scaled
    (q b D : ℝ)
    (hq : 0 ≤ q)
    (hb : 0 < b)
    (hqb : q ≤ D*b) :
    Real.sqrt q * Real.sqrt (Real.pi/b) ≤
      Real.sqrt (Real.pi*D) := by

  rw [← Real.sqrt_mul hq]

  apply Real.sqrt_le_sqrt

  rw [← mul_div_assoc]

  apply (div_le_iff₀ hb).mpr

  calc
    _ ≤ (D*b)*Real.pi :=
      mul_le_mul_of_nonneg_right
        hqb Real.pi_pos.le
    _ = _ := by ring

theorem c15_gaussian_tail_linear
    (q : ℕ) (b B : ℝ)
    (hq : 0 < q)
    (hB : 0 < B)
    (hqb : (q : ℝ) ≤ 4*B*b) :
    Real.exp
      (-b*(c13Width (q : ℝ))^2/2) ≤
        8*B*c13Scale (q : ℝ) := by

  let s := c13Scale (q : ℝ)

  have hqR : 0 < (q : ℝ) := by
    exact_mod_cast hq

  have hs : 0 < s :=
    c13_scale_pos hqR

  have H :=
    mul_le_mul_of_nonneg_right
      hqb (show 0 ≤ s^4 by positivity)

  have H' :
      1/s ≤ 4*B*b*s^4 := by
    rw [← c15_scale_four hq]
    exact H

  have H'' :=
    (div_le_iff₀ hs).mp H'

  have hx :
      1/(8*B*s) ≤ b*(s^2)^2/2 := by

    apply (div_le_iff₀
      (show 0 < 8*B*s by positivity)).mpr

    nlinarith only [H'']

  have hexp :
      1/(8*B*s) ≤ Real.exp (b*(s^2)^2/2) :=
    hx.trans (by
      linarith [Real.add_one_le_exp
        (b*(s^2)^2/2)])

  change Real.exp (-b*(s^2)^2/2) ≤ 8*B*s

  rw [show -b*(s^2)^2/2 =
    -(b*(s^2)^2/2) by ring,
    Real.exp_neg, ← one_div]

  apply (div_le_iff₀ (Real.exp_pos _)).mpr

  calc
    (1 : ℝ) =
        (8*B*s)*(1/(8*B*s)) := by
      field_simp [hB.ne', hs.ne']
    _ ≤ _ :=
      mul_le_mul_of_nonneg_left
        hexp (by positivity)

/-- Explicit coefficient of q^(-1/5).
Affine, not quadratic, in the cubic budget T. -/
def c15Coeff (A B P U T : ℝ) : ℝ :=
  ‖c12Normalizer‖ * A *
    ((U+2*T*(P+U)) *
        Real.sqrt (4*Real.pi*B) +
      P*(8*B)*Real.sqrt (8*Real.pi*B))

theorem c15_gauss_budget
    (q : ℕ)
    (ε A B P U T : ℝ)
    (φ : ℂ → ℂ) (z κ : ℂ)
    (hq : 0 < q)
    (hA : 0 ≤ A)
    (hB : 0 < B)
    (hP : 0 ≤ P)
    (hU : 0 ≤ U)
    (hT : 0 ≤ T)
    (hκ : 1/(2*B) ≤ κ.re)
    (hf : ‖z ^ (7/4 : ℂ)‖ ≤ P)
    (hAmp :
      ‖Complex.exp
        ((q : ℂ)*c13Action ε φ z)‖ ≤
          A*Real.sqrt (q : ℝ)) :
    c14GaussBudget q ε φ z κ
      (U*c13Scale (q : ℝ))
      (T*c13Scale (q : ℝ)) ≤
        c15Coeff A B P U T *
          c13Scale (q : ℝ) := by

  let s := c13Scale (q : ℝ)
  let β := (q : ℂ)*κ/2
  let a := Complex.exp
    ((q : ℂ)*c13Action ε φ z)
  let f := z ^ (7/4 : ℂ)
  let J := c12LocalError f (U*s) (T*s)

  have hqR : 0 < (q : ℝ) := by
    exact_mod_cast hq

  have hs : 0 < s :=
    c13_scale_pos hqR

  have hs1 : s ≤ 1 :=
    c15_scale_le_one hq

  have hκ0 : 0 < κ.re :=
    (by positivity : 0 < 1/(2*B)).trans_le hκ

  have hβeq :
      β.re = (q : ℝ)*κ.re/2 := by
    dsimp [β]
    rw [show (2 : ℂ) =
      ((2 : ℝ) : ℂ) by norm_num,
      Complex.div_ofReal_re]
    simp [Complex.mul_re]

  have hβ : 0 < β.re := by
    rw [hβeq]
    positivity

  have hκ' : 1 ≤ 2*B*κ.re := by
    have H :=
      (div_le_iff₀
        (show 0 < 2*B by positivity)).mp hκ
    nlinarith only [H]

  have hqβ :
      (q : ℝ) ≤ 4*B*β.re := by

    rw [hβeq]

    have H :=
      mul_le_mul_of_nonneg_left hκ' hqR.le

    nlinarith only [H]

  have hqβ₂ :
      (q : ℝ) ≤ 8*B*(β.re/2) := by
    convert hqβ using 1 <;> ring

  have hg₁ :=
    c15_gaussian_scaled
      (q : ℝ) β.re (4*B)
      hqR.le hβ hqβ

  have hg₂ :=
    c15_gaussian_scaled
      (q : ℝ) (β.re/2) (8*B)
      hqR.le (by positivity) hqβ₂

  have hG₁ :
      ‖a‖*Real.sqrt (Real.pi/β.re) ≤
        A*Real.sqrt (4*Real.pi*B) := by

    calc
      _ ≤ (A*Real.sqrt (q : ℝ)) *
          Real.sqrt (Real.pi/β.re) :=
        mul_le_mul_of_nonneg_right
          hAmp (Real.sqrt_nonneg _)
      _ = A*(Real.sqrt (q : ℝ) *
          Real.sqrt (Real.pi/β.re)) := by ring
      _ ≤ A*Real.sqrt (Real.pi*(4*B)) :=
        mul_le_mul_of_nonneg_left hg₁ hA
      _ = _ := by
        congr 1
        congr 1
        ring

  have hG₂ :
      ‖a‖*Real.sqrt (Real.pi/(β.re/2)) ≤
        A*Real.sqrt (8*Real.pi*B) := by

    calc
      _ ≤ (A*Real.sqrt (q : ℝ)) *
          Real.sqrt (Real.pi/(β.re/2)) :=
        mul_le_mul_of_nonneg_right
          hAmp (Real.sqrt_nonneg _)
      _ = A*(Real.sqrt (q : ℝ) *
          Real.sqrt (Real.pi/(β.re/2))) := by ring
      _ ≤ A*Real.sqrt (Real.pi*(8*B)) :=
        mul_le_mul_of_nonneg_left hg₂ hA
      _ = _ := by
        congr 1
        congr 1
        ring

  have htail :=
    c15_gaussian_tail_linear q β.re B
      hq hB hqβ

  have hJ0 : 0 ≤ J := by
    dsimp [J, c12LocalError]
    positivity

  have hJ :
      J ≤ (U+2*T*(P+U))*s := by

    have H : ‖f‖+U*s ≤ P+U :=
      add_le_add hf
        (mul_le_of_le_one_right hU hs1)

    unfold J c12LocalError

    calc
      _ ≤ U*s + 2*(T*s)*(P+U) := by
        gcongr
      _ = _ := by ring

  change
    ‖c12Normalizer‖ * ‖a‖ *
      (J*Real.sqrt (Real.pi/β.re) +
        ‖f‖ *
          Real.exp
            (-β.re*(c13Width (q : ℝ))^2/2) *
          Real.sqrt (Real.pi/(β.re/2))) ≤ _

  calc
    _ = ‖c12Normalizer‖ *
      (J*(‖a‖*Real.sqrt (Real.pi/β.re)) +
        ‖f‖ *
          Real.exp
            (-β.re*(c13Width (q : ℝ))^2/2) *
          (‖a‖*Real.sqrt (Real.pi/(β.re/2)))) := by
      ring

    _ ≤ ‖c12Normalizer‖ *
      (((U+2*T*(P+U))*s) *
          (A*Real.sqrt (4*Real.pi*B)) +
        P*(8*B*s) *
          (A*Real.sqrt (8*Real.pi*B))) := by
      gcongr

    _ = c15Coeff A B P U T*s := by
      unfold c15Coeff
      ring

/-! C13d + D14a + C14, with no hypothesis
asserting the Gaussian mass approximation. -/

theorem c15_literal_mass_error
    (q : ℕ)
    (ε A B P U T E : ℝ)
    (φ : ℂ → ℂ)
    (z κ mass : ℂ)
    (hq : 0 < q)
    (he : 0 < ε)
    (he1 : ε ≤ 1)
    (hA : 0 ≤ A)
    (hB : 0 < B)
    (hP : 0 ≤ P)
    (hU : 0 ≤ U)
    (hT : 0 ≤ T)

    -- Actual input of D14a.
    (hsmall : E*ε ≤ 1)
    (hcurv :
      |2*B*ε*κ.re-2*ε| ≤ E*ε^2)

    (hf : ‖z ^ (7/4 : ℂ)‖ ≤ P)

    -- C15 amplitude estimate above.
    (hAmplitude :
      ∀ u ∈ c12Window (c13Width (q : ℝ)),
        ‖c13Amplitude q ε z u -
          z ^ (7/4 : ℂ)‖ ≤
            U*c13Scale (q : ℝ))

    -- The concrete remaining local phase input.
    (hCubic :
      ∀ u ∈ c12Window (c13Width (q : ℝ)),
        ‖c13Action ε φ (c13Vertical z u) -
          c13Action ε φ z +
            κ/2*(u : ℂ)^2‖ ≤ T*|u|^3)

    (hTs : T*c13Scale (q : ℝ) ≤ 1)

    -- Only the upper bound in tuning condition (14).
    (h14 :
      ‖Complex.exp
        ((q : ℂ)*c13Action ε φ z)‖ ≤
          A*Real.sqrt (q : ℝ) *
            ε^(3/2 : ℝ))

    -- Exact C14 receipts, not an asymptotic formula.
    (hTransport : mass = c13Mass q ε φ z)
    (hI : IntegrableOn
      (c13Density q ε φ z)
      (c12Window (c13Width (q : ℝ))) volume) :

    ‖mass-c14GaussMass q ε φ z κ‖ ≤
      c15Coeff A B P U T *
        c13Scale (q : ℝ) := by

  let s := c13Scale (q : ℝ)

  have hqR : 0 < (q : ℝ) := by
    exact_mod_cast hq

  have hs : 0 < s :=
    c13_scale_pos hqR

  obtain ⟨hκ, hκ0⟩ :=
    tempoSaddle_curvature_positive
      hB he hsmall hcurv

  have hb :
      0 < ((q : ℂ)*κ/2).re := by
    rw [show (2 : ℂ) =
      ((2 : ℝ) : ℂ) by norm_num,
      Complex.div_ofReal_re]
    simp only [Complex.mul_re,
      Complex.natCast_re, Complex.natCast_im,
      zero_mul, sub_zero]
    positivity

  have hTaylor :
      ∀ u ∈ c12Window (c13Width (q : ℝ)),
        ‖c13Remainder q ε φ z
          ((q : ℂ)*κ/2) u‖ ≤ T*s := by

    intro u hu

    exact c15_scaled_cubic
      q ε T φ z κ u hq hT
      (abs_le.mpr hu) (hCubic u hu)

  have hAmp :
      ‖Complex.exp
        ((q : ℂ)*c13Action ε φ z)‖ ≤
          A*Real.sqrt (q : ℝ) :=
    h14.trans
      (mul_le_of_le_one_right
        (by positivity)
        (Real.rpow_le_one he.le he1
          (by norm_num)))

  have H :=
    c13_literal_mass_gaussian
      q ε φ z κ hq hb
      (U*s) (T*s)
      (mul_nonneg hU hs.le)
      (mul_nonneg hT hs.le)
      hTs hAmplitude hTaylor hI

  have H' :
      ‖c13Mass q ε φ z -
        c14GaussMass q ε φ z κ‖ ≤
      c14GaussBudget q ε φ z κ
        (U*s) (T*s) := by
    simpa only [
      c14GaussMass, c14GaussBudget] using H

  rw [hTransport]

  exact H'.trans
    (c15_gauss_budget q ε A B P U T φ z κ
      hq hA hB hP hU hT hκ hf hAmp)

end
end Nuttall.DeficitII

namespace Nuttall.DeficitII

open Filter Asymptotics

noncomputable section

/-- Absorb the cubic logarithmic loss into
the existing common C11 envelope. -/
theorem c15_coeff_envelope
    (A B P U T T₀ D : ℝ)
    (hA : 0 ≤ A)
    (hB : 0 ≤ B)
    (hP : 0 ≤ P)
    (hU : 0 ≤ U)
    (hT : 0 ≤ T)
    (hT₀ : 0 ≤ T₀)
    (hD : 1 ≤ D)
    (hTD : T ≤ T₀*D) :
    c15Coeff A B P U T ≤
      c15Coeff A B P U T₀ * D := by

  have H :
      c15Coeff A B P U T ≤
        c15Coeff A B P U (T₀*D) := by
    unfold c15Coeff
    gcongr

  have h₀ :
      0 ≤ c15Coeff A B P U 0 := by
    unfold c15Coeff
    positivity

  have he :
      c15Coeff A B P U (T₀*D) =
        c15Coeff A B P U T₀ * D -
          c15Coeff A B P U 0 * (D-1) := by
    unfold c15Coeff
    ring

  rw [he] at H

  exact H.trans (by
    linarith only [
      mul_nonneg h₀ (sub_nonneg.mpr hD)])

/-- Exactly the argument h15 of
c11_uniform_remainder.

The two pointwise errors are supplied by
c15_literal_mass_error, not by (15). -/
theorem c15_c11_h15
    {ι : Type*}
    (l : Filter ι)
    (q : ι → ℕ)
    (Ap Am mp mm : ι → ℂ)
    (A B P U T₀ A₀ : ℝ)
    (T : ι → ℝ)
    (N : ℕ)
    (hA : 0 ≤ A)
    (hB : 0 ≤ B)
    (hP : 0 ≤ P)
    (hU : 0 ≤ U)
    (hT₀ : 0 ≤ T₀)
    (hA₀ : c15Coeff A B P U T₀ ≤ A₀)

    (hphysical :
      ∀ᶠ i in l,
        0 < q i ∧
        1 ≤ Real.log (q i : ℝ) ∧
        0 ≤ T i ∧
        T i ≤
          T₀*(Real.log (q i : ℝ))^N)

    (hplus :
      ∀ᶠ i in l,
        ‖Ap i-mp i‖ ≤
          c15Coeff A B P U (T i) *
            c13Scale (q i : ℝ))

    (hminus :
      ∀ᶠ i in l,
        ‖Am i-mm i‖ ≤
          c15Coeff A B P U (T i) *
            c13Scale (q i : ℝ)) :

    ∀ᶠ i in l,

      let η :=
        c15Coeff A B P U (T i) *
          c13Scale (q i : ℝ)

      ‖Ap i-mp i‖ ≤ η ∧
      ‖Am i-mm i‖ ≤ η ∧
      η ≤ c11Envelope A₀ N (q i : ℝ) *
        c11Scale (q i : ℝ) := by

  filter_upwards [hphysical, hplus, hminus]
    with i hi hp hm

  obtain ⟨hqi, hlog, hTi, hTrate⟩ := hi

  let D := (Real.log (q i : ℝ))^N

  have hD : 1 ≤ D := by
    exact one_le_pow₀ hlog

  have H :=
    c15_coeff_envelope
      A B P U (T i) T₀ D
      hA hB hP hU hTi hT₀ hD hTrate

  have hcoeff :
      c15Coeff A B P U (T i) ≤
        c11Envelope A₀ N (q i : ℝ) :=
    H.trans
      (mul_le_mul_of_nonneg_right hA₀
        (zero_le_one.trans hD))

  have hqR : 0 < (q i : ℝ) := by
    exact_mod_cast hqi

  refine ⟨hp, hm, ?_⟩

  change
    c15Coeff A B P U (T i) *
      c13Scale (q i : ℝ) ≤
    c11Envelope A₀ N (q i : ℝ) *
      c13Scale (q i : ℝ)

  exact mul_le_mul_of_nonneg_right hcoeff
    (c13_scale_pos hqR).le

end

end Nuttall.DeficitII

#print axioms Nuttall.DeficitII.c15_literal_amplitude
#print axioms Nuttall.DeficitII.c15_scaled_cubic
#print axioms Nuttall.DeficitII.c15_gaussian_tail_linear
#print axioms Nuttall.DeficitII.c15_gauss_budget
#print axioms Nuttall.DeficitII.c15_literal_mass_error
#print axioms Nuttall.DeficitII.c15_coeff_envelope
#print axioms Nuttall.DeficitII.c15_c11_h15
