import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace Nuttall

/-- The angular envelope coming from the symmetric zero-free region. -/
noncomputable def momentSectorEnvelope (c x : ℝ) : ℝ :=
  (1-2/(c*Real.log x))/x

/-- Above log-height 1 the envelope decreases. The proof uses
log(y/x) ≤ y/x − 1 and avoids differentiating the quotient. -/
theorem momentSectorEnvelope_antitone {c x y : ℝ}
    (hc : 4≤c) (hx : 0<x) (hlog : 1≤Real.log x) (hxy : x≤y) :
    momentSectorEnvelope c y ≤ momentSectorEnvelope c x := by
  let L := Real.log x
  let K := Real.log y
  let g (t : ℝ) := 1-2/(c*t)
  have hc' : 0<c := by linarith
  have hy : 0<y := hx.trans_le hxy
  have hL : 1≤L := hlog
  have hLK : L≤K := Real.log_le_log hx hxy
  have hK : 1≤K := hL.trans hLK
  have hL' : 0<L := by linarith
  have hK' : 0<K := by linarith
  have hΔ : 0≤K-L := sub_nonneg.mpr hLK
  have hlogRatio := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hy.ne' hx.ne'] at hlogRatio
  have hq : K-L≤(y-x)/x := by
    change Real.log y-Real.log x ≤ _
    simpa [sub_div,hx.ne'] using hlogRatio
  have hLK' : 1≤L*K := by
    calc
      _ ≤ L := hL
      _ = L*1 := by rw [mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left hK hL'.le
  have hA : g K-g L = (2/c)*((K-L)/(L*K)) := by
    dsimp [g]
    field_simp [hc'.ne',hL'.ne',hK'.ne'] <;> ring
  have hB : 2/c≤g L := by
    have H : c≤c*L := by
      simpa using mul_le_mul_of_nonneg_left hL hc'.le
    have H' : (2:ℝ)/(c*L)≤2/c :=
      div_le_div_of_nonneg_left (by norm_num) hc' H
    have H'' : (2:ℝ)/c≤1/2 := (div_le_iff₀ hc').mpr (by linarith)
    dsimp [g]
    linarith only [H',H'']
  have hC : (K-L)/(L*K)≤(y-x)/x :=
    (div_le_self hΔ hLK').trans hq
  have hD : g K-g L ≤ g L*((y-x)/x) := by
    rw [hA]
    refine (mul_le_mul_of_nonneg_left hC (by positivity)).trans ?_
    exact mul_le_mul_of_nonneg_right hB (div_nonneg (sub_nonneg.mpr hxy) hx.le)
  have hE : g K≤g L*(y/x) := by
    have H : (y-x)/x=y/x-1 := by rw [sub_div,div_self hx.ne']
    rw [H,mul_sub,mul_one] at hD
    linarith only [hD]
  change g K/y≤g L/x
  apply (div_le_iff₀ hy).mpr
  convert hE using 1 <;> ring

#print axioms momentSectorEnvelope_antitone

end Nuttall
