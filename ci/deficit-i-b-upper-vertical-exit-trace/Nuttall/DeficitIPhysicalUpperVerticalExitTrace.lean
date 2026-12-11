import Nuttall.DeficitIPhysicalTipHActual

/-! The actual upper outgoing vertical is below the auxiliary positive
model ray. Both of its local unshifted traces use lowerRight; the actual
plus trace is the shifted one. This algebra is separate from proving
which contour side is in that wedge and proving trace existence. -/
namespace Nuttall.DeficitI

open Complex Set
open Nuttall.DeficitI.OuterLog
open Nuttall.DeficitI.Airy
open Nuttall.DeficitI.Airy.Saddle
open scoped Matrix
noncomputable section

theorem physical_scaled_chart_polar_phase
    {q : ℝ} {l φ : ℂ} (hq : 0 < q) (hl : l ≠ 0)
    (hφ : φ = -(4/3:ℂ)*Complex.exp ((3/2:ℂ)*Complex.log l)) :
    let z := ((q^(2/3:ℝ):ℝ):ℂ)*l
    z ≠ 0 ∧ -(4/3:ℂ)*d7PolarPower ‖z‖ z.arg (3/2) = (q:ℂ)*φ := by
  intro z
  have hq23 : 0 < q^(2/3:ℝ) := Real.rpow_pos_of_pos hq _
  have hz : z ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hq23.ne') hl
  have hzn : ‖z‖ = q^(2/3:ℝ)*‖l‖ := by
    dsimp only [z]
    rw [Complex.norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hq23]
  have hza : z.arg = l.arg := Complex.arg_real_mul l hq23
  have hlPolar : (‖l‖:ℂ)*d7Phase l.arg = l := Complex.norm_mul_exp_arg_mul_I l
  have hPolar := d7_polar_cpow ‖l‖ l.arg (3/2)
    (norm_pos_iff.mpr hl) ⟨Complex.neg_pi_lt_arg l,Complex.arg_le_pi l⟩
  rw [hlPolar,Complex.cpow_def_of_ne_zero hl] at hPolar
  have hLog : d7PolarPower ‖l‖ l.arg (3/2) = Complex.exp ((3/2:ℂ)*Complex.log l) := by
    rw [← hPolar]
    congr 1 <;> push_cast <;> ring
  have hqPow : (q^(2/3:ℝ))^(3/2:ℝ) = q := by
    rw [← Real.rpow_mul hq.le,show (2/3:ℝ)*(3/2)=1 by norm_num,Real.rpow_one]
  have hScaled : d7PolarPower ‖z‖ z.arg (3/2) =
      (q:ℂ)*d7PolarPower ‖l‖ l.arg (3/2) := by
    simp only [d7PolarPower,hzn,hza,Real.mul_rpow hq23.le (norm_nonneg l),
      hqPow,Complex.ofReal_mul,mul_assoc]
  refine ⟨hz,?_⟩
  rw [hScaled,hLog,hφ]
  ring

/-- If the two unshifted traces are the same lower-right model,
the plus wedge shear is on the right of P and its *negative* is
on the left of the inverse. Exact cancellation for H follows for
any actual physical row with the same trace jump. -/
theorem physical_upper_vertical_exit_trace_algebra
    (N : Matˣ) {d q : ℝ} {w l φ : ℂ} (hq : 0 < q)
    (hRe : 0 < l.re) (hIm : l.im < 0)
    (hφ : φ = -(4/3:ℂ)*Complex.exp ((3/2:ℂ)*Complex.log l)) :
    let z := ((q^(2/3:ℝ):ℝ):ℂ)*l
    let f := Complex.exp (weightLog d w)
    let t := Complex.exp (weightLog d w / 2)
    let v := d7ExitCoefficient f φ q
    let F := physicalTipHalfWeightUnit d w
    let P₀ := d7PhysicalParametrix N F .lowerRight z z.arg
    let Pplus := d7ShiftExit true P₀ v
    let Pminus := d7ShiftExit false P₀ v
    d7SectorAngle .lowerRight z.arg ∧
    (d7TailInverse z z.arg t * Ray.positive.jump * d7Tail z z.arg t = d7ExitShear v) ∧
    Pplus = Pminus*d7ExitShear v ∧
    Pplus⁻¹ = d7ExitShear (-v)*Pminus⁻¹ ∧
    (∀ Sminus : Fin 2 → ℂ,
      Matrix.vecMul (Matrix.vecMul Sminus (d7ExitShear v)) Pplus⁻¹ =
        Matrix.vecMul Sminus Pminus⁻¹) := by
  intro z f t v F P₀ Pplus Pminus
  have hl₀ : l ≠ 0 := by intro he; rw [he,Complex.zero_re] at hRe; linarith
  obtain ⟨hz,hphase⟩ := physical_scaled_chart_polar_phase hq hl₀ hφ
  have hq23 : 0 < q^(2/3:ℝ) := Real.rpow_pos_of_pos hq _
  have hArg : z.arg = l.arg := Complex.arg_real_mul l hq23
  have hLo : -(Real.pi/2)<l.arg := Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl hRe)
  have hHi : l.arg < 0 := (Complex.arg_neg_iff).2 hIm
  have hSector : d7SectorAngle .lowerRight z.arg := by
    rw [hArg]
    change -(2*Real.pi/3) ≤ l.arg ∧ l.arg ≤ 0
    exact ⟨by linarith only [hLo,Real.pi_pos],hHi.le⟩
  have ht : t ≠ 0 := Complex.exp_ne_zero _
  have htf : t^2=f := by
    dsimp only [t,f]
    rw [pow_two,← Complex.exp_add]
    congr 1 <;> ring
  have hTail := d7_exit_tail_jump z z.arg t f φ q ht htf hphase
  have hp : Pplus = Pminus*d7ExitShear v := d7_exit_shift_new_trace P₀ P₀ v rfl
  let Pi := (F:Mat)*d7Right z z.arg*(physicalAiryMatrix z .lowerRight)⁻¹*
    d7B0 z z.arg*(↑F⁻¹:Mat)*(↑N⁻¹:Mat)
  have hPair : P₀*Pi=1 ∧ Pi*P₀=1 := d7PhysicalParametrix_inverse_pair_tip N F .lowerRight z z.arg hz
  have hm : Pminus⁻¹ = Pi := Matrix.inv_eq_left_inv hPair.2
  have hpp : Pplus⁻¹ = d7ExitShear (-v)*Pi :=
    Matrix.inv_eq_left_inv (d7ShiftExit_inverse_pair_tip true P₀ Pi v hPair).2
  have hinv : Pplus⁻¹ = d7ExitShear (-v)*Pminus⁻¹ := by rw [hpp,hm]
  refine ⟨hSector,hTail,hp,hinv,?_⟩
  intro Sminus
  rw [Matrix.vecMul_vecMul,hinv,←mul_assoc,(d7ExitShear_inverse v).1,one_mul]

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.physical_scaled_chart_polar_phase
#print axioms Nuttall.DeficitI.physical_upper_vertical_exit_trace_algebra
