import Nuttall.DeficitIMellinPhysicalFactorPrimitives
import Nuttall.DeficitIMellinMoments
import Nuttall.DeficitIOuterLog
import Nuttall.DeficitIPhaseParameters
import Mathlib.Tactic

/-!
The pointwise full Mellin weight in the physical half-plane, with
the exact Lambert normalization. No contour deformation or
Wronskian statement is needed for this identity.
-/
namespace Nuttall.DeficitI

open Complex
open Nuttall.DeficitI.OuterLog
open Nuttall.DeficitI.OuterWeight

noncomputable section

set_option autoImplicit false

private def scalarWeightExponent (q : ℕ) (d : ℝ) : ℝ :=
  (3/4)*Real.log (d/4)-(1/4)*Real.log Real.pi-2*(q:ℝ)*Real.log d

/-- The Jacobian and the linear factor z−1 supply the two powers
of d which are not part of the exponential normalization. -/
private theorem real_weight_prefactor (q : ℕ) {d : ℝ} (hd : 0<d) :
    (d/mellinNormalizer q d)*(d/8)*Real.sqrt (2*Real.pi)*
      Real.exp (scalarWeightExponent q d)=1 := by
  let E := scalarWeightExponent q d
  let S := Real.sqrt (2*Real.pi)
  have h₄ : 0<(4:ℝ) := by norm_num
  have hExp :
      Real.exp (2*Real.log d+E) =
        d^((11:ℝ)/4-2*(q:ℝ))/((4:ℝ)^(3/4:ℝ)*Real.pi^(1/4:ℝ)) := by
    have hLog :
        2*Real.log d+E =
          Real.log d*((11:ℝ)/4-2*(q:ℝ))-
            (Real.log 4*(3/4:ℝ)+Real.log Real.pi*(1/4:ℝ)) := by
      dsimp [E,scalarWeightExponent]
      rw [Real.log_div hd.ne' h₄.ne']
      ring
    simp only [hLog,Real.exp_sub,Real.exp_add,Real.rpow_def_of_pos hd,
      Real.rpow_def_of_pos h₄,Real.rpow_def_of_pos Real.pi_pos]
  have hSquare : d*d*Real.exp E=Real.exp (2*Real.log d+E) := by
    calc
      d*d*Real.exp E = Real.exp (Real.log d)*Real.exp (Real.log d)*Real.exp E := by
        rw [Real.exp_log hd]
      _ = Real.exp ((Real.log d+Real.log d)+E) := by rw [Real.exp_add,Real.exp_add]
      _ = Real.exp (2*Real.log d+E) := by congr 1; ring
  have hK : d*d*S*Real.exp E/8=mellinNormalizer q d := by
    calc
      _ = (S/8)*(d*d*Real.exp E) := by ring
      _ = _ := by
        rw [hSquare,hExp]
        unfold mellinNormalizer S
        have h₄p := Real.rpow_pos_of_pos h₄ (3/4:ℝ)
        have hπp := Real.rpow_pos_of_pos Real.pi_pos (1/4:ℝ)
        field_simp [h₄p.ne',hπp.ne'] <;> ring
  calc
    _ = (d*d*S*Real.exp E/8)/mellinNormalizer q d := by ring
    _ = 1 := by rw [hK,div_self (mellinNormalizer_pos q hd).ne']

/-- The logarithmic potential used with the physical Szegő factor. -/
def physicalMellinPotential (ε : ℝ) (w : ℂ) : ℂ :=
  2*Complex.log w-w-(ε:ℂ)*w*(Complex.log w-((9/4-2*Real.log 2:ℝ):ℂ))

/-- Exact normalization of the full raw Mellin weight on the physical
right half-plane. The real scale X is literally π exp(4t). -/
theorem scaledMellinWeight_eq_physical_exp
    {q : ℕ} (hq : 0<q) (t : ℝ) {w : ℂ}
    (hX : 0<Real.pi*Real.exp (4*t)) :
    let X := Real.pi*Real.exp (4*t)
    let ε := (mellinW q X hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    128≤d*w.re →
      scaledMellinWeight q t d w =
        Complex.exp (weightLog d w-(q:ℂ)*physicalMellinPotential ε w) := by
  intro X ε d hw
  let z : ℂ := (d:ℂ)*w
  let v : ℂ := z/4
  let K := mellinNormalizer q d
  let E := scalarWeightExponent q d
  let S := Real.sqrt (2*Real.pi)
  let A : ℂ := ((d/K:ℝ):ℂ)*((d/8:ℝ):ℂ)*(S:ℂ)
  let G : ℂ := ratFactor d w*zetaFactor d w*gammaFactor d w
  let T : ℂ := Complex.log w + ((v+(3/4:ℂ))*Complex.log v-v) +
      (Real.log Real.pi:ℂ)*(-(z+1)/4) + Complex.log z*(-(2*(q:ℂ))) +
      (-(z)*(t:ℂ))
  have hε : 0<ε := inv_pos.mpr (mellinW_spec hq hX).1
  have hqR : 0<(q:ℝ) := by exact_mod_cast hq
  have hd : 0<d := mul_pos (mul_pos (by norm_num) hqR) hε
  have hd4 : 0<d/4 := by positivity
  have h4 : 0<(4:ℝ) := by norm_num
  obtain ⟨hwpos,hzeta,hlogz,_⟩ := physical_mellin_zeta_log_cpow hd hw (0:ℂ)
  have hw₀ : w≠0 := by
    intro he
    rw [he,Complex.zero_re] at hwpos
    exact (lt_irrefl _ hwpos)
  have hz₀ : z≠0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hd.ne') hw₀
  have hπ₀ : (Real.pi:ℂ)≠0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hS₀ : (S:ℂ)≠0 := Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr (mul_pos (by norm_num) Real.pi_pos)).ne'
  have hvc : v=((d/4:ℝ):ℂ)*w := by
    dsimp [v,z]
    push_cast <;> ring
  have hlogv : Complex.log v=((Real.log (d/4):ℝ):ℂ)+Complex.log w := by
    rw [hvc]
    exact Complex.log_ofReal_mul hd4 hw₀
  have hΓ : Complex.Gamma ((z+5)/4) =
      (S:ℂ)*Complex.exp ((v+(3/4:ℂ))*Complex.log v-v)*gammaFactor d w := by
    have ha : (z+5)/4=v+((5/4:ℝ):ℂ) := by push_cast <;> dsimp [v] <;> ring
    have hShift : v+((5/4:ℝ):ℂ)-1/2=v+(3/4:ℂ) := by push_cast <;> ring
    rw [ha]
    unfold gammaFactor gammaRatio
    change Complex.Gamma (v+((5/4:ℝ):ℂ)) =
      (S:ℂ)*Complex.exp ((v+(3/4:ℂ))*Complex.log v-v)*
        (Complex.Gamma (v+((5/4:ℝ):ℂ)) /
          ((S:ℂ)*Complex.exp ((v+((5/4:ℝ):ℂ)-1/2)*Complex.log v-v)))
    rw [hShift]
    field_simp [hS₀,Complex.exp_ne_zero] <;> ring
  have hRat : (z-1)/8=((d/8:ℝ):ℂ)*Complex.exp (Complex.log w)*ratFactor d w := by
    rw [Complex.exp_log hw₀]
    unfold ratFactor
    change (z-1)/8=((d/8:ℝ):ℂ)*w*(1-z⁻¹)
    push_cast
    field_simp [hz₀] <;> dsimp [z] <;> ring
  have hZ : mellinZ z=zetaFactor d w := hzeta
  have hπ : (Real.pi:ℂ)^(-(z+1)/4) =
      Complex.exp ((Real.log Real.pi:ℂ)*(-(z+1)/4)) := by
    rw [Complex.cpow_def_of_ne_zero hπ₀,←Complex.ofReal_log Real.pi_pos.le]
  have hTail : (z⁻¹)^(2*q)=Complex.exp (Complex.log z*(-(2*(q:ℂ)))) := by
    rw [inv_pow z (2*q),←Complex.cpow_natCast z (2*q),
      ←Complex.cpow_neg z ((2*q:ℕ):ℂ),Complex.cpow_def_of_ne_zero hz₀]
    push_cast <;> ring
  have hRaw : scaledMellinWeight q t d w=A*G*Complex.exp T := by
    unfold scaledMellinWeight
    change ((d/K:ℝ):ℂ)*mellinWeight (2*q) z*Complex.exp (-(z)*(t:ℂ))=_
    unfold mellinWeight
    rw [hRat,hΓ,hπ,hZ,hTail]
    dsimp only [A,G,T]
    simp only [Complex.exp_add] <;> ring
  have hdε : d/4=(q:ℝ)*ε := by dsimp [d]; ring
  have hlogX : Real.log X=Real.log Real.pi+4*t := by
    change Real.log (Real.pi*Real.exp (4*t))=_
    rw [Real.log_mul Real.pi_pos.ne' (Real.exp_ne_zero _),Real.log_exp]
  have hlog4 : Real.log (4:ℝ)=2*Real.log 2 := by
    rw [show (4:ℝ)=2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
    ring
  have hLam :
      ε*(Real.log (d/4)-Real.log Real.pi-4*t-1) =
        1-ε*(9/4-2*Real.log 2) := by
    have hh := mellinW_log_scale hq hX
    change ε*Real.log ((q:ℝ)*ε/X)=1+(Real.log 4-5/4)*ε at hh
    rw [Real.log_div (mul_ne_zero hqR.ne' hε.ne') hX.ne',hlogX,hlog4] at hh
    rw [hdε]
    nlinarith only [hh]
  have hLamC :=
    congrArg (fun x : ℝ => (x:ℂ)) hLam
  push_cast at hLamC
  have hExponent :
      T=(E:ℂ)+(7/4:ℂ)*Complex.log w+
          (-(q:ℂ)*physicalMellinPotential ε w) := by
    have hSplit :
        T=(E:ℂ)+(7/4:ℂ)*Complex.log w+
          (-(2*(q:ℂ))*Complex.log w+
            v*(Complex.log w+((Real.log (d/4)-Real.log Real.pi-4*t-1:ℝ):ℂ))) := by
      dsimp only [T,E,scalarWeightExponent]
      rw [hlogv,hlogz]
      push_cast <;> dsimp only [v,z] <;> ring
    have hV : v=(q:ℂ)*(ε:ℂ)*w := by
      rw [hvc,hdε]
      push_cast
      ring
    rw [hSplit,hV]
    unfold physicalMellinPotential
    push_cast
    linear_combination ((q:ℂ)*w)*hLamC
  have hA : A*Complex.exp (E:ℂ)=1 := by
    dsimp only [A]
    rw [←Complex.ofReal_exp]
    exact_mod_cast real_weight_prefactor q hd
  have hpow : Complex.exp ((7/4:ℂ)*Complex.log w)=w^(7/4:ℂ) := by
    rw [Complex.cpow_def_of_ne_zero hw₀,mul_comm (Complex.log w)]
  have hG : Complex.exp ((7/4:ℂ)*Complex.log w)*G=
      Complex.exp (weightLog d w) := by
    rw [hpow,exp_weightLog hd hw]
    dsimp only [G]
    ring
  calc
    _ = A*G*Complex.exp T := hRaw
    _ = (A*Complex.exp (E:ℂ))*(Complex.exp ((7/4:ℂ)*Complex.log w)*G)*
        Complex.exp (-(q:ℂ)*physicalMellinPotential ε w) := by
      rw [hExponent,Complex.exp_add,Complex.exp_add]
      ring
    _ = _ := by rw [hA,one_mul,hG,←Complex.exp_add,sub_eq_add_neg,neg_mul]

end

#print axioms Nuttall.DeficitI.scaledMellinWeight_eq_physical_exp

end Nuttall.DeficitI
