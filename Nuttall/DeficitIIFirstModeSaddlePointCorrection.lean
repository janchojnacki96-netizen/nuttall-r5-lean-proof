import Nuttall.DeficitIIFirstModeFullForcing
import Nuttall.DeficitIIInhomogeneousPointCorrection
import Nuttall.DeficitIIFirstModeStoppedRow
import Nuttall.DeficitIISameStationaryShift
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set MeasureTheory Filter
open Nuttall.DeficitI
open Nuttall.DeficitI.LensCommonCollar

open scoped BigOperators InnerProductSpace
open scoped Matrix.Norms.Operator ENNReal

noncomputable section

/-- Literal C61 factors, with the original
    source-row norm factored out. -/
def c76RayFactor (q e Cv : ℝ) : ℝ :=
  (Cv/Real.sqrt (e^8)) *
    Real.exp (-(q*(e/960)*(e^8)^(3/2:ℝ))) *
    Real.exp (-(e^8))

def c76CircleFactor (q e Ac : ℝ) : ℝ :=
  Real.sqrt (8*Real.pi)*Ac/(q*e^12)

def c76LipFactor (q e aL BL Λ : ℝ) : ℝ :=
  Real.sqrt 2*Real.sqrt Λ*(BL/e^4) *
    Real.exp (-(q*aL*e^12))

def c76ForcingConstant (Cv Ac BL Λ : ℝ) : ℝ :=
  2*Cv^2 + 8*Real.pi*Ac^2 + 2*Λ*BL^2

/-- Quadratic exponential absorption at the
    actual thirteenth-power decay scale. -/
private theorem c76_exp_absorb
    {q e a : ℝ}
    (hq : 0 < q) (he : 0 < e)
    (ha : 0 < a)
    (hSize : 2 ≤ q*a^2*e^18) :

    Real.exp (-(q*a*e^13)) ≤
      1/(q*e^8) := by

  have H :=
    Real.pow_div_factorial_le_exp
      (q*a*e^13) (by positivity) 2

  norm_num [Nat.factorial] at H

  have hM :=
    mul_le_mul_of_nonneg_right hSize
      (show 0 ≤ q*e^8 by positivity)

  have hP : q*e^8 ≤ (q*a*e^13)^2/2 := by
    nlinarith only [hM]

  rw [Real.exp_neg,← one_div]

  exact div_le_div_of_nonneg_left
    (by norm_num) (by positivity) (hP.trans H)

/-- C61 forcing energy, with its exact
    multiplicities, at the common q ε¹² scale. -/
theorem c76_forcing_energy_absorbed
    {q e aL Cv Ac BL Λ : ℝ}
    (hq : 0 < q)
    (he : 0 < e) (he₁ : e ≤ 1)
    (haL : 0 < aL)
    (hCv : 0 ≤ Cv) (hAc : 0 ≤ Ac)
    (hBL : 0 ≤ BL) (hΛ : 0 ≤ Λ)
    (hSizeV : 2 ≤ q*(1/960:ℝ)^2*e^18)
    (hSizeL : 2 ≤ q*aL^2*e^18) :

    2*(c76RayFactor q e Cv)^2 +
      (c76CircleFactor q e Ac)^2 +
      (c76LipFactor q e aL BL Λ)^2
    ≤ c76ForcingConstant Cv Ac BL Λ /
        (q*e^12)^2 := by

  have hSqrt : Real.sqrt (e^8) = e^4 := by
    rw [show e^8 = (e^4)^2 by ring,
      Real.sqrt_sq (by positivity)]

  have hPow : (e^8)^(3/2:ℝ) = e^12 := by
    calc
      _ = e^((8:ℝ)*(3/2:ℝ)) :=
        (Real.rpow_natCast_mul he.le 8 _).symm
      _ = e^(12:ℝ) := by norm_num
      _ = _ := Real.rpow_natCast e 12

  have hExpV :=
    c76_exp_absorb hq he
      (by norm_num : 0 < (1/960:ℝ)) hSizeV

  have hExpR : Real.exp (-(e^8)) ≤ 1 := by
    simpa only [Real.exp_zero] using
      Real.exp_le_exp.mpr
        (neg_nonpos.mpr (pow_nonneg he.le 8))

  have hV :
      c76RayFactor q e Cv ≤
        Cv/(q*e^12) := by

    unfold c76RayFactor

    rw [hSqrt,hPow,
      show q*(e/960)*e^12 =
        q*(1/960:ℝ)*e^13 by ring]

    calc
      _ ≤ (Cv/e^4)*(1/(q*e^8))*1 :=
        mul_le_mul
          (mul_le_mul_of_nonneg_left
            hExpV (by positivity))
          hExpR (by positivity) (by positivity)

      _ = _ := by
        field_simp [hq.ne',he.ne'] <;> ring

  have h13 : e^13 ≤ e^12 := by
    calc
      _ = e^12*e := by ring
      _ ≤ e^12*1 :=
        mul_le_mul_of_nonneg_left
          he₁ (by positivity)
      _ = _ := mul_one _

  have hExpL :
      Real.exp (-(q*aL*e^12)) ≤
        1/(q*e^8) := by

    refine le_trans
      (Real.exp_le_exp.mpr ?_)
      (c76_exp_absorb hq he haL hSizeL)

    exact neg_le_neg
      (mul_le_mul_of_nonneg_left
        h13 (by positivity))

  have hLip :
      c76LipFactor q e aL BL Λ ≤
        (Real.sqrt 2*Real.sqrt Λ*BL)/
          (q*e^12) := by

    unfold c76LipFactor

    calc
      _ ≤ Real.sqrt 2*Real.sqrt Λ*(BL/e^4) *
            (1/(q*e^8)) :=
        mul_le_mul_of_nonneg_left
          hExpL (by positivity)

      _ = _ := by
        field_simp [hq.ne',he.ne'] <;> ring

  have hV₂ :=
    pow_le_pow_left₀
      (show 0 ≤ c76RayFactor q e Cv by
        unfold c76RayFactor
        positivity)
      hV 2

  have hLip₂ :=
    pow_le_pow_left₀
      (show 0 ≤ c76LipFactor q e aL BL Λ by
        unfold c76LipFactor
        positivity)
      hLip 2

  calc
    _ ≤ 2*(Cv/(q*e^12))^2 +
          (c76CircleFactor q e Ac)^2 +
          ((Real.sqrt 2*Real.sqrt Λ*BL)/
            (q*e^12))^2 := by
      linarith only [hV₂,hLip₂]

    _ = _ := by
      unfold c76CircleFactor c76ForcingConstant

      simp only [div_pow,mul_pow,
        Real.sq_sqrt hΛ,
        Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),
        Real.sq_sqrt
          (by positivity : 0 ≤ 8*Real.pi)]

      ring

/-- The complete Euclidean row, not two
    separate coordinate majorants.

    Reuse C56's exact inner products and the
    existing coordinate energy decomposition. -/
theorem c76_row_point_energy
    {ι : Type*} [Fintype ι]
    (A : ι → CauchyAnalyticSource)
    (σ : ι → ℂ) (w : ℂ)
    (hw : ∀ i, w ∉ (A i).closedSource)
    (Y Hinf : D8Row)
    (g : D8TraceRows ι (Fin 2))

    (hRep : ∀ k : Fin 2,
      Y.ofLp k-Hinf.ofLp k =
        ∑ i, (A i).apply (σ i)
          ((d8TraceRowCoordinate g k).ofLp i)
          w) :

    ‖Y-Hinf‖^2 ≤
      ‖c56ContourTest A σ w hw‖^2*‖g‖^2 := by

  classical

  let T := c56ContourTest A σ w hw

  have hEq (k : Fin 2) :
      (Y-Hinf).ofLp k =
        inner ℂ T (d8TraceRowCoordinate g k) := by

    change Y.ofLp k-Hinf.ofLp k = _

    rw [hRep k,PiLp.inner_apply]

    apply Finset.sum_congr rfl
    intro i _

    exact c56_apply_eq_inner
      (A i) (σ i) w (hw i)
      ((d8TraceRowCoordinate g k).ofLp i)

  change ‖Y-Hinf‖^2 ≤ ‖T‖^2*‖g‖^2

  calc
    _ = ∑ k : Fin 2,
          ‖(Y-Hinf).ofLp k‖^2 :=
      EuclideanSpace.norm_sq_eq _

    _ ≤ ∑ k : Fin 2,
          (‖T‖*‖d8TraceRowCoordinate g k‖)^2 := by

      apply Finset.sum_le_sum
      intro k _

      rw [hEq k]

      exact pow_le_pow_left₀
        (norm_nonneg _)
        (norm_inner_le_norm T
          (d8TraceRowCoordinate g k)) 2

    _ = _ := by
      simp_rw [mul_pow]
      rw [← Finset.mul_sum,
        ← d8TraceRows_norm_sq_coordinate]

abbrev C76Trace
    (stop : D10ActualStoppedContour) :=
  D8TraceRows
    (D8StoppedArcIndex stop.E stop.N stop.R)
    (Fin 2)

/-- Both actual adjacent ranks share the same
    constants, physical ε and q.

    The represented row is firstModeStoppedH
    at the actual C18 stationary point.

    No division by Hinf, no nonvanishing
    premise, no quotient-error assumption. -/
theorem c76_adjacent_saddle_correction
    (q p : ℕ)
    (Q : Scales)
    (e CT aL Cv Ac BL C₀ dlo dhi : ℝ)

    (hq : 0 < q)
    (he : 0 < e) (he₁ : e ≤ 1)
    (hCT : 0 ≤ CT)
    (haL : 0 < aL)
    (hCv : 0 ≤ Cv) (hAc : 0 ≤ Ac)
    (hBL : 0 ≤ BL) (hC₀ : 0 ≤ C₀)

    (hSizeV :
      2 ≤ (q:ℝ)*(1/960:ℝ)^2*e^18)
    (hSizeL :
      2 ≤ (q:ℝ)*aL^2*e^18) :

    let Λ := C₀*c60LengthConstant
      dlo dhi Q.C₁

    let CF := c76ForcingConstant Cv Ac BL Λ

    ∀ (r : ℕ), (r=p ∨ r=p-1) →

    ∀ (stop : D10ActualStoppedContour),
      stop.Q = Q →

    ∀ (S : TempoA16Saddle e ((r:ℝ)/(q:ℝ)))
      (z : ℂ)
      (χ : ℝ → ℝ)
      (c : Fin r → ℂ)
      (ell : ℂ)
      (Hinf : D8Row)
      (circle : Bool → ℝ)

      (Cminus : C76Trace stop →L[ℂ] C76Trace stop)
      (g g₀ h : C76Trace stop)

      (Δ : D8StoppedArcIndex
        stop.E stop.N stop.R → ℝ → D8JumpMatrix)

      (η : ℝ),

      let A := d10StoppedSource
        stop.E stop.N stop.R

      let σ (i : D8StoppedArcIndex
          stop.E stop.N stop.R) : ℂ :=
        (d10StoppedOrientation
          (E := stop.E)
          (N := stop.N)
          (R := stop.R)
          circle
          (fun _ => d8StoppedLipParent_direction)
          i : ℝ)

      let w := c18W S.a S.b z

      let H := firstModeStoppedH
        stop q r S.a S.b S.u S.h S.R
        ((r:ℝ)/(q:ℝ))
        (4*(q:ℝ)*e) e (e^8) χ c ell

      ∀ hw : ∀ i, w ∉ (A i).closedSource,

      -- Exact C75 receipt.
      ‖c56ContourTest A σ w hw‖^2 ≤ CT/e^3 →

      -- The actual C61 forcing density.
      (∀ i,
        (g₀.ofLp i : ℝ → D8Row) =ᵐ[volume]
          (A i).support.indicator
            (fun s => d8RowMul Hinf (Δ i s))) →

      -- Exact C61 energy, with Hinf retained.
      ‖g₀‖^2 ≤
        2*(‖Hinf‖*c76RayFactor (q:ℝ) e Cv)^2 +
        (‖Hinf‖*c76CircleFactor (q:ℝ) e Ac)^2 +
        (‖Hinf‖*c76LipFactor (q:ℝ) e aL BL
          (C₀*c60LengthConstant dlo dhi
            stop.Q.C₁))^2 →

      -- The actual inhomogeneous C56 equation.
      0 ≤ η →
      h = Cminus g →

      (∀ i, ∀ᵐ s ∂volume,
        (g-g₀).ofLp i s =
          d8RowMul (h.ofLp i s) (Δ i s)) →

      (∀ i, ∀ᵐ s ∂volume, ‖Δ i s‖ ≤ η) →

      ‖Cminus‖*(Real.sqrt 2*η) ≤ 1/2 →

      -- Remaining literal representation from B.
      (∀ k : Fin 2,
        (H w).ofLp k-Hinf.ofLp k =
          ∑ i, (A i).apply (σ i)
            ((d8TraceRowCoordinate g k).ofLp i)
            w) →

      ‖H w-Hinf‖ ≤
        2*Real.sqrt (CT*CF)*‖Hinf‖ /
          ((q:ℝ)*e^12*Real.sqrt (e^3)) := by

  classical

  intro Λ CF r hr stop hQ S z χ c ell Hinf
    circle Cminus g g₀ h Δ η A σ w H hw
    hTest hForceRep hForce hη hFixed
    hJump hCap hSmall hRep

  have hqR : 0 < (q:ℝ) := by exact_mod_cast hq

  have hΛ : 0 ≤ Λ := by
    unfold Λ c60LengthConstant
    exact mul_nonneg hC₀
      (zero_le_one.trans
        ((le_max_left _ _).trans
          (le_max_left _ _)))

  have hCF : 0 ≤ CF := by
    unfold CF c76ForcingConstant
    positivity

  rw [hQ] at hForce

  have hScalar :=
    c76_forcing_energy_absorbed
      hqR he he₁ haL hCv hAc hBL hΛ
      hSizeV hSizeL

  have hG₀ :
      ‖g₀‖^2 ≤ ‖Hinf‖^2 *
        (CF/((q:ℝ)*e^12)^2) := by

    calc
      _ ≤
        2*(‖Hinf‖*c76RayFactor (q:ℝ) e Cv)^2 +
        (‖Hinf‖*c76CircleFactor (q:ℝ) e Ac)^2 +
        (‖Hinf‖*c76LipFactor
          (q:ℝ) e aL BL Λ)^2 := hForce

      _ = ‖Hinf‖^2 *
          (2*(c76RayFactor (q:ℝ) e Cv)^2 +
          (c76CircleFactor (q:ℝ) e Ac)^2 +
          (c76LipFactor (q:ℝ) e aL BL Λ)^2) :=
        by ring

      _ ≤ _ :=
        mul_le_mul_of_nonneg_left
          hScalar (sq_nonneg _)

  -- Verified C56 contraction.
  have hg :=
    (c56_inhomogeneous_jump_bound
      Cminus g g₀ h Δ η hη
      hFixed hJump hCap hSmall).1

  have hG :
      ‖g‖^2 ≤
        4*(‖Hinf‖^2 *
          (CF/((q:ℝ)*e^12)^2)) := by

    calc
      _ ≤ (2*‖g₀‖)^2 :=
        pow_le_pow_left₀
          (norm_nonneg _) hg 2

      _ = 4*‖g₀‖^2 := by ring

      _ ≤ _ :=
        mul_le_mul_of_nonneg_left
          hG₀ (by norm_num)

  have hRow :=
    c76_row_point_energy
      A σ w hw (H w) Hinf g hRep

  apply (sq_le_sq₀
    (norm_nonneg _) (by positivity)).mp

  calc
    _ ≤ ‖c56ContourTest A σ w hw‖^2*‖g‖^2 :=
      hRow

    _ ≤ (CT/e^3) *
          (4*(‖Hinf‖^2 *
            (CF/((q:ℝ)*e^12)^2))) :=
      mul_le_mul hTest hG
        (sq_nonneg _) (by positivity)

    _ = _ := by

      simp only [div_pow,mul_pow,
        Real.sq_sqrt (mul_nonneg hCT hCF),
        Real.sq_sqrt (pow_nonneg he.le 3)]

      field_simp [hqR.ne',he.ne'] <;> ring

end
end Nuttall.DeficitII
