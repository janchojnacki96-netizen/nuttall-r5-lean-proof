import Nuttall.DeficitIISamePairBetaSzego
import Nuttall.DeficitIIModel17
import Nuttall.DeficitIISaddleWindowMass
import Nuttall.DeficitIISaddlePrefactorLiteral
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set
open Nuttall.DeficitI.TruncatedDeformation
open scoped Matrix ComplexConjugate

noncomputable section

/-- Identify the two existing principal
square-root conventions. -/
private theorem d72_half_eq_prefactor_root
    {z : ℂ} (hz : z ≠ 0) :
    c12Half z = tempoPrefactorRoot z := by

  unfold c12Half tempoPrefactorRoot

  rw [Complex.cpow_def_of_ne_zero hz]

  congr 1

  ring

/-- Exact normalization of the product
of the C12 model mass and C10 diagonal.

No estimate of either replacement error. -/
theorem d72_mass_diagonal_normalization
    (q e : ℝ)
    (w A P D gp Q : ℂ)
    (hq : 0 < q)
    (he : 0 < e)
    (hD : D ≠ 0)
    (hQ : Q ≠ 0)

    (hP :
      P =
        ((e^(3/2:ℝ):ℝ):ℂ) *
        w^(7/4:ℂ) * (I*gp) /
          (D^2 *
            tempoPrefactorRoot
              (4*(Real.pi:ℂ)*Q))) :

    c12ModelMass
        ((q:ℂ)*Q/2)
        (Complex.exp ((q:ℂ)*A))
        (w^(7/4:ℂ)) *
      c10Diagonal gp D =

      Complex.exp ((q:ℂ)*A)*P /
        (((Real.sqrt q:ℝ):ℂ) *
          ((e^(3/2:ℝ):ℝ):ℂ)) := by

  have hπ : (Real.pi:ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr
      Real.pi_ne_zero

  have hqC : (q:ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hq.ne'

  have hQ₀ : 4*(Real.pi:ℂ)*Q ≠ 0 :=
    mul_ne_zero
      (mul_ne_zero (by norm_num) hπ) hQ

  have hQq : 4*(Real.pi:ℂ)*(q:ℂ)*Q ≠ 0 :=
    mul_ne_zero
      (mul_ne_zero
        (mul_ne_zero (by norm_num) hπ)
        hqC) hQ

  have hScale :
      c12Half
        (4*(Real.pi:ℂ)*(q:ℂ)*Q) =

      ((Real.sqrt q:ℝ):ℂ) *
        tempoPrefactorRoot
          (4*(Real.pi:ℂ)*Q) := by

    rw [d72_half_eq_prefactor_root hQq,

      show
        4*(Real.pi:ℂ)*(q:ℂ)*Q =
          (q:ℂ)*(4*(Real.pi:ℂ)*Q)
        by ring,

      tempoPrefactorRoot_scale hq hQ₀,

      ← Real.sqrt_eq_rpow]

  have hE :
      ((e^(3/2:ℝ):ℝ):ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr
      (Real.rpow_pos_of_pos he _).ne'

  have hSqrt :
      ((Real.sqrt q:ℝ):ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos.2 hq).ne'

  have hRoot :
      tempoPrefactorRoot
        (4*(Real.pi:ℂ)*Q) ≠ 0 :=
    tempoPrefactorRoot_ne _

  rw [c12_model_at_curvature,
    hScale,hP]

  unfold c10Diagonal

  field_simp [hD,hE,hSqrt,hRoot] <;> ring

/-- The actual C55 mixed entry, the C12 model
mass and the D17 normalization give precisely
the C10 model on the supplied saddle pair.

Only exact identities are used here. -/
theorem d72_same_saddle_model_eq17
    {e lam r s N : ℝ}
    {α : ℂ}

    (q : ℕ)
    (hq : 0 < q)

    (S : TempoA16Saddle e lam)
    (f : ℝ → ℝ)
    (ζ : ℂ)

    (hDisk :
      A59D33WindowData
        S f ζ (2*Real.log 2) r s N α)

    (h71 : D71C55Receipt S f ζ) :

    let B := 2*Real.log 2

    let w := c18W S.a S.b ζ
    let v := conj w

    let H :=
      tempoSaddleH
        S.a S.b S.u S.h S.R e

    let Q :=
      (H (ζ^2)+2*ζ^2*deriv H (ζ^2)) /
        (2*I*ζ)

    let g := d62ExteriorLog S.a S.b w
    let h := d62ExteriorLog S.a S.b v

    let gp :=
      deriv (d62ExteriorLog S.a S.b) w

    let D := d63Szego S.a S.b f w
    let Dm := d63Szego S.a S.b f v

    let A := d34Action B S f ζ
    let P := d34Prefactor B S ζ

    -- The exact physical D17 identity.
    0 < Q.re →

    P =
      ((e^(3/2:ℝ):ℝ):ℂ) *
        w^(7/4:ℂ)*(I*gp) /
          (D^2 *
            tempoPrefactorRoot
              (4*(Real.pi:ℂ)*Q)) →

    let k := c10Diagonal gp D

    let c :=
      cdColumnDet
        (c55OuterColumn S.a S.b f
          (fun x => (7/4:ℂ)*Complex.log x) w)
        (c55OuterColumn S.a S.b f
          (fun x => (7/4:ℂ)*Complex.log x) v) /
          (v-w)

    let mp :=
      c12ModelMass
        ((q:ℂ)*Q/2)
        (Complex.exp ((q:ℂ)*A))
        (w^(7/4:ℂ))

    let Z :=
      Complex.exp ((q:ℂ)*A)*P /
        (((Real.sqrt (q:ℝ):ℝ):ℂ) *
          ((e^(3/2:ℝ):ℝ):ℂ))

    let K : Matrix (Fin 2) (Fin 2) ℂ :=
      !![k,c;c,conj k]

    mp*k = Z ∧

    c11Saddle mp (conj mp) K =
      (c10Model Z (c10Beta k c):ℂ) := by

  intro B w v H Q g h gp D Dm A P
    hQre hP k c mp Z K

  have he : 0 < e :=
    hDisk.eps_pos

  have hw : S.b < w.im :=
    hDisk.above

  have hRight : S.a < w.re :=
    hDisk.right

  have hD : D ≠ 0 :=
    h71.2.1

  have hReflection : Dm = conj D :=
    h71.1

  have hMixed :
      c = c10Off w v g h D Dm :=
    h71.2.2.2

  have hQ : Q ≠ 0 := by
    intro E
    rw [E,Complex.zero_re] at hQre
    exact (lt_irrefl _ hQre)

  have hqR : 0 < (q:ℝ) := by
    exact_mod_cast hq

  -- The exact normalized diagonal product.
  have hZ : mp*k = Z := by

    simpa only [mp,k,Z,Complex.ofReal_natCast]
      using d72_mass_diagonal_normalization
        (q:ℝ) e w A P D gp Q
        hqR he hD hQ hP

  -- D62: literal logarithmic reflection.
  have hLog :
      h = -conj g :=
    (d62_exterior_log_pair
      (a:=S.a) (χ:=f)
      S.b_pos hw).2.2

  have ht : -2*w.im ≠ 0 := by
    have Hpos := S.b_pos.trans hw
    linarith

  have hReal : conj c = c := by

    rw [hMixed]

    exact c10_off_real
      w v g h D Dm
      (-2*w.im) ht
      (c10_conj_gap w)
      hD hReflection 0
      (by simpa using hLog)

  -- The diagonal MODEL kernel is nonzero.
  have hA : w-cartPoint S.a S.b ≠ 0 := by

    intro E

    have J :=
      congrArg Complex.im
        (sub_eq_zero.mp E)

    rw [cartPoint_im] at J

    linarith only [J,hw]

  have hAm : w-cartPoint S.a (-S.b) ≠ 0 := by

    intro E

    have J :=
      congrArg Complex.im
        (sub_eq_zero.mp E)

    rw [cartPoint_im] at J

    linarith only [J,hw,S.b_pos]

  have hgDeriv :
      gp =
        I*(S.b:ℂ) /
          (2*(w-cartPoint S.a S.b)*
            (w-cartPoint S.a (-S.b))) :=

    (tempoUpperG_hasDerivAt
      S.b_pos hw hRight).deriv

  have hgp : gp ≠ 0 := by

    rw [hgDeriv]

    exact div_ne_zero
      (mul_ne_zero I_ne_zero
        (Complex.ofReal_ne_zero.mpr
          S.b_pos.ne'))
      (mul_ne_zero
        (mul_ne_zero (by norm_num) hA)
        hAm)

  have hk : k ≠ 0 :=
    c10_diagonal_ne_zero gp D hgp hD

  -- Existing C11 -> C10 exact model identity.
  have hModel :=
    c11_model_eq17
      mp (conj mp) K rfl
      (by simp [K])
      (by simp [K])
      (by simpa [K] using hReal)
      (by simpa [K] using hk)

  refine ⟨hZ,?_⟩

  simpa only [
    show K 0 0 = k by simp [K],
    show K 0 1 = c by simp [K],
    hZ] using hModel

end
end Nuttall.DeficitII
