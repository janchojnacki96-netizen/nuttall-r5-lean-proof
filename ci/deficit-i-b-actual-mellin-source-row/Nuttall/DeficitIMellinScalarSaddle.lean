import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
The scalar Mellin saddle equation at prescribed real parameters.
The inputs are C, λ and ε. No Mellin index, sign of a, or physical
contour is constructed here.
-/
namespace Nuttall.DeficitI.MellinScalarSaddle

open Set

noncomputable section

set_option autoImplicit false

def scalarH (lam ε R : ℝ) : ℝ := lam*R/(2+ε*R)

def scalarU (lam ε R : ℝ) : ℝ := R*(1-lam/(2+ε*R))

def scalarA (lam ε R : ℝ) : ℝ := scalarU lam ε R-scalarH lam ε R

def scalarB (lam ε R : ℝ) : ℝ :=
  Real.sqrt (4*scalarU lam ε R*scalarH lam ε R)

def scalarResidual (C lam ε R : ℝ) : ℝ :=
  2/R-(1+ε*(Real.log (scalarU lam ε R)+1-C))

private theorem denominator_pos {ε R : ℝ} (hε : 0≤ε) (hR : 0<R) :
    0<2+ε*R := by
  have h := mul_nonneg hε hR.le
  linarith only [h]

theorem scalarU_eq_sub (lam ε R : ℝ) : scalarU lam ε R=R-scalarH lam ε R := by
  unfold scalarU scalarH
  ring

/-- The log argument lies between R/3 and R on the prescribed λ box. -/
theorem scalarU_bounds {lam ε R : ℝ}
    (hlam : 0<lam) (hlamU : lam≤4/3) (hε : 0≤ε) (hR : 0<R) :
    R/3≤scalarU lam ε R ∧ scalarU lam ε R≤R := by
  have hd := denominator_pos hε hR
  have hz := mul_nonneg hε hR.le
  have hRatio : lam/(2+ε*R)≤(2/3:ℝ) :=
    (div_le_iff₀ hd).2 (by linarith only [hlamU,hz])
  have hRatio₀ := div_nonneg hlam.le hd.le
  have hFactorL : (1/3:ℝ)≤1-lam/(2+ε*R) := by linarith only [hRatio]
  have hFactorU : 1-lam/(2+ε*R)≤1 := by linarith only [hRatio₀]
  constructor
  · calc
      R/3 = R*(1/3:ℝ) := by ring
      _ ≤ R*(1-lam/(2+ε*R)) := mul_le_mul_of_nonneg_left hFactorL hR.le
      _ = scalarU lam ε R := rfl
  · calc
      scalarU lam ε R = R*(1-lam/(2+ε*R)) := rfl
      _ ≤ R*1 := mul_le_mul_of_nonneg_left hFactorU hR.le
      _ = R := mul_one R

theorem scalarU_pos {lam ε R : ℝ}
    (hlam : 0<lam) (hlamU : lam≤4/3) (hε : 0≤ε) (hR : 0<R) :
    0<scalarU lam ε R :=
  (div_pos hR (by norm_num : (0:ℝ)<3)).trans_le (scalarU_bounds hlam hlamU hε hR).1

theorem scalarU_strictMonoOn {lam ε : ℝ}
    (hlam : 0<lam) (hlamU : lam≤4/3) (hε : 0≤ε) :
    StrictMonoOn (scalarU lam ε) (Ioi 0) := by
  intro x hx y hy hxy
  change 0<x at hx
  change 0<y at hy
  have hdx := denominator_pos hε hx
  have hdy := denominator_pos hε hy
  have hεxy := mul_le_mul_of_nonneg_left hxy.le hε
  have hxy' : 2+ε*x≤2+ε*y := by linarith only [hεxy]
  have hRatio : lam/(2+ε*y)≤lam/(2+ε*x) :=
    (div_le_div_iff₀ hdy hdx).2 (mul_le_mul_of_nonneg_left hxy' hlam.le)
  have hfac : 1-lam/(2+ε*x)≤1-lam/(2+ε*y) := by linarith only [hRatio]
  have hz := mul_nonneg hε hx.le
  have hRatioU : lam/(2+ε*x)≤(2/3:ℝ) :=
    (div_le_iff₀ hdx).2 (by linarith only [hlamU,hz])
  have hpos : 0<1-lam/(2+ε*x) := by linarith only [hRatioU]
  unfold scalarU
  exact (mul_lt_mul_of_pos_right hxy hpos).trans_le
    (mul_le_mul_of_nonneg_left hfac hy.le)

theorem scalarResidual_continuousOn {C lam ε : ℝ}
    (hlam : 0<lam) (hlamU : lam≤4/3) (hε : 0≤ε) :
    ContinuousOn (scalarResidual C lam ε) (Ioi 0) := by
  intro R hR
  change 0<R at hR
  have hd := denominator_pos hε hR
  have hu : ContinuousAt (scalarU lam ε) R := by
    unfold scalarU
    exact continuousAt_id.mul (continuousAt_const.sub
      (continuousAt_const.div (continuousAt_const.add (continuousAt_const.mul continuousAt_id))
        hd.ne'))
  have hlog : ContinuousAt (fun x => Real.log (scalarU lam ε x)) R :=
    (Real.continuousAt_log (scalarU_pos hlam hlamU hε hR).ne').comp hu
  have hf : ContinuousAt (scalarResidual C lam ε) R := by
    unfold scalarResidual
    exact (continuousAt_const.div continuousAt_id hR.ne').sub
      (continuousAt_const.add (continuousAt_const.mul
        ((hlog.add continuousAt_const).sub continuousAt_const)))
  exact hf.continuousWithinAt

/-- The reciprocal is strictly decreasing, including ε=0. The log
term subtracted from it is nondecreasing. -/
theorem scalarResidual_strictAntiOn {C lam ε : ℝ}
    (hlam : 0<lam) (hlamU : lam≤4/3) (hε : 0≤ε) :
    StrictAntiOn (scalarResidual C lam ε) (Ioi 0) := by
  intro x hx y hy hxy
  have hu := scalarU_strictMonoOn hlam hlamU hε hx hy hxy
  change 0<x at hx
  change 0<y at hy
  have hlog := Real.log_lt_log (scalarU_pos hlam hlamU hε hx) hu
  have hLog : Real.log (scalarU lam ε x)+1-C ≤ Real.log (scalarU lam ε y)+1-C := by
    linarith only [hlog]
  have hPenalty := mul_le_mul_of_nonneg_left hLog hε
  have hRec : 2/y<2/x :=
    (div_lt_div_iff₀ hy hx).2 (by linarith only [hxy])
  unfold scalarResidual
  linarith only [hRec,hPenalty]

/-- Explicit finite bracket, valid even at ε=0; no large-rank limits
or estimates for the logarithm at infinity are used. -/
theorem scalarResidual_finite_bracket {C lam ε : ℝ}
    (hlam : 0<lam) (hlamU : lam≤4/3) (hε : 0≤ε) :
    let L := min 1 (Real.exp (C-1)/2)
    let U := max 3 (4*Real.exp (C-1))
    0<L ∧ L<U ∧ 0<scalarResidual C lam ε L ∧ scalarResidual C lam ε U<0 := by
  let s := Real.exp (C-1)
  let L := min 1 (s/2)
  let U := max 3 (4*s)
  change 0<L ∧ L<U ∧ 0<scalarResidual C lam ε L ∧ scalarResidual C lam ε U<0
  have hs : 0<s := Real.exp_pos _
  have hL : 0<L := lt_min (by norm_num) (div_pos hs (by norm_num))
  have hL₁ : L≤1 := min_le_left _ _
  have hLs : L<s := (min_le_right _ _).trans_lt (by linarith only [hs])
  have hU₃ : 3≤U := le_max_left _ _
  have hUs : 4*s≤U := le_max_right _ _
  have hU : 0<U := by linarith only [hU₃]
  have hLU : L<U := by linarith only [hL₁,hU₃]
  have hLs' : scalarU lam ε L<s := (scalarU_bounds hlam hlamU hε hL).2.trans_lt hLs
  have hUs' : s<scalarU lam ε U :=
    (show s<U/3 by linarith only [hs,hUs]).trans_le
      (scalarU_bounds hlam hlamU hε hU).1
  have hlogL := Real.log_lt_log (scalarU_pos hlam hlamU hε hL) hLs'
  have hlogU := Real.log_lt_log hs hUs'
  have hlogs : Real.log s=C-1 := Real.log_exp _
  rw [hlogs] at hlogL hlogU
  have hRecL : 1<2/L := (lt_div_iff₀ hL).2 (by linarith only [hL₁])
  have hRecU : 2/U<1 := (div_lt_iff₀ hU).2 (by linarith only [hU₃])
  have hPenL : ε*(Real.log (scalarU lam ε L)+1-C)≤0 :=
    mul_nonpos_of_nonneg_of_nonpos hε (by linarith only [hlogL])
  have hPenU : 0≤ε*(Real.log (scalarU lam ε U)+1-C) :=
    mul_nonneg hε (by linarith only [hlogU])
  refine ⟨hL,hLU,?_,?_⟩ <;> unfold scalarResidual
  · linarith only [hRecL,hPenL]
  · linarith only [hRecU,hPenU]

/-- For the supplied λ and ε in the real box there is exactly one
positive R solving the scalar equation. This does not prescribe
which λ and ε arise from a given determinant. -/
theorem existsUnique_scalar_radius {C lam ε : ℝ}
    (hlam : 0<lam) (hlamU : lam≤4/3) (hε : 0≤ε) :
    ∃! R : ℝ, 0<R ∧ 2/R=1+ε*(Real.log (scalarU lam ε R)+1-C) := by
  let L := min 1 (Real.exp (C-1)/2)
  let U := max 3 (4*Real.exp (C-1))
  have hbracket : 0<L ∧ L<U ∧ 0<scalarResidual C lam ε L ∧ scalarResidual C lam ε U<0 :=
    scalarResidual_finite_bracket hlam hlamU hε
  obtain ⟨hL,hLU,hleft,hright⟩ := hbracket
  have hSub : Icc L U ⊆ Ioi (0:ℝ) := fun _ hR => hL.trans_le hR.1
  have hCont : ContinuousOn (scalarResidual C lam ε) (Icc L U) :=
    (scalarResidual_continuousOn (C:=C) hlam hlamU hε).mono hSub
  obtain ⟨R,hR,hzero⟩ := (intermediate_value_Icc' hLU.le hCont)
    (show (0:ℝ)∈Icc (scalarResidual C lam ε U) (scalarResidual C lam ε L) from
      ⟨hright.le,hleft.le⟩)
  have hRp : 0<R := hL.trans_le hR.1
  refine ⟨R,⟨hRp,sub_eq_zero.mp hzero⟩,?_⟩
  intro r hr
  have hz : scalarResidual C lam ε r=0 := sub_eq_zero.mpr hr.2
  have hAnti := scalarResidual_strictAntiOn (C:=C) hlam hlamU hε
  rcases lt_trichotomy r R with hl|he|hl
  · have H := hAnti hr.1 hRp hl
    rw [hzero,hz] at H
    exact ((lt_irrefl (0:ℝ)) H).elim
  · exact he
  · have H := hAnti hRp hr.1 hl
    rw [hzero,hz] at H
    exact ((lt_irrefl (0:ℝ)) H).elim

/-- Instantiate all companion saddle variables by their prescribed
formulas. In particular b is the nonnegative square root. No sign
is claimed for a. -/
theorem exists_scalar_saddle {C lam ε : ℝ}
    (hlam : 0<lam) (hlamU : lam≤4/3) (hε : 0≤ε) :
    ∃ R : ℝ,
      let h := scalarH lam ε R
      let u := scalarU lam ε R
      let a := scalarA lam ε R
      let b := scalarB lam ε R
      0<R ∧ 0<h ∧ 0<u ∧ 0<b ∧
      h=lam*R/(2+ε*R) ∧ u=R-h ∧ a=u-h ∧ b^2=4*u*h ∧
      2/R=1+ε*(Real.log u+1-C) := by
  obtain ⟨R,⟨hR,hSolve⟩,_⟩ := existsUnique_scalar_radius (C:=C) hlam hlamU hε
  have hh : 0<scalarH lam ε R :=
    div_pos (mul_pos hlam hR) (denominator_pos hε hR)
  have hu : 0<scalarU lam ε R := scalarU_pos hlam hlamU hε hR
  have hb : 0<4*scalarU lam ε R*scalarH lam ε R := mul_pos (mul_pos (by norm_num) hu) hh
  exact ⟨R,hR,hh,hu,Real.sqrt_pos.mpr hb,rfl,scalarU_eq_sub _ _ _,rfl,
    Real.sq_sqrt hb.le,hSolve⟩

end

#print axioms Nuttall.DeficitI.MellinScalarSaddle.scalarResidual_finite_bracket
#print axioms Nuttall.DeficitI.MellinScalarSaddle.existsUnique_scalar_radius
#print axioms Nuttall.DeficitI.MellinScalarSaddle.exists_scalar_saddle

end Nuttall.DeficitI.MellinScalarSaddle
