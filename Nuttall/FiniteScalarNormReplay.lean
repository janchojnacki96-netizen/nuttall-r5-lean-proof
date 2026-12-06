import Nuttall.FiniteScalarNormGeometry
import Nuttall.FiniteScalarGeometry
import Nuttall.ShiftCentralEntry
import Nuttall.ShiftScalarPositiveTerm

namespace Nuttall

open scoped Matrix.Norms.L2Operator

/-- Certify the central coefficient bound from a rounded lower square
root and the certificate's choice of Gaussian constant. -/
theorem scalarNormBin_central_of_check {D H j M k half v root : ℕ}
    {d : ℝ} (hD : 0 < D) (hH : 0 < H) (hj : 0 < j) (hjH : j < H)
    (hlo : (j:ℝ)/H ≤ d) (hhi : d ≤ ((j:ℝ)+1)/H) (hd₁ : d < 1)
    (hk : 2*(k-1) ≤ M) (hv : 0 < v) (hvM : v+4*half+8*half^2 ≤ M)
    (hr : 0 < root)
    (hrcheck : root^2*H^4 ≤ scalarNormBinProduct H j*v*D^2)
    (i l : Fin k) (hi : (M:ℝ)/2-i.val ≤ 2*(half:ℝ))
    (hl : (M:ℝ)/2-l.val ≤ 2*(half:ℝ)) :
    |shiftReflectionPower M k d i l| ≤
      ((if 16*H^4 ≤ scalarNormBinProduct H j*v then 585 else 887 : ℕ):ℝ)/
        (1000*((root:ℝ)/D)) := by
  let t : ℝ := 2*(half:ℝ)
  let V : ℝ := (M:ℝ)-2*t-2*t^2
  have hD' : 0 < (D:ℝ) := by exact_mod_cast hD
  have hH' : 0 < (H:ℝ) := by exact_mod_cast hH
  have hd : 0 < d := (by positivity : 0 < (j:ℝ)/H).trans_le hlo
  have hv' : 0 < (v:ℝ) := by exact_mod_cast hv
  have hvV : (v:ℝ) ≤ V := by
    have hc : (v:ℝ)+4*(half:ℝ)+8*(half:ℝ)^2 ≤ M := by exact_mod_cast hvM
    dsimp [V,t]
    nlinarith only [hc]
  have hV : 0 < V := hv'.trans_le hvV
  have hq := scalarNormBinProduct_bound hH hjH hlo hhi
  rw [← scalarCosineProduct_sq_eq hd.le hd₁.le] at hq
  have hgauss :
      (scalarNormBinProduct H j:ℝ)*(v:ℝ)/(H:ℝ)^4 ≤ V*(shiftCosine d*d)^2 := by
    rw [mul_div_right_comm]
    exact (mul_le_mul_of_nonneg_right hq hv'.le).trans
      (by simpa only [mul_comm] using mul_le_mul_of_nonneg_right hvV (sq_nonneg _))
  have hroot : 0 < (root:ℝ)/D := by positivity
  have hsq : ((root:ℝ)/D)^2 ≤ V*(shiftCosine d*d)^2 := by
    apply le_trans _ hgauss
    rw [div_pow]
    exact (div_le_div_iff₀ (by positivity) (by positivity)).2 (by exact_mod_cast hrcheck)
  have hden : (root:ℝ)/D ≤ shiftCosine d*d*Real.sqrt V := by
    apply (sq_le_sq₀ hroot.le (by unfold shiftCosine; positivity)).mp
    rw [mul_pow, Real.sq_sqrt hV.le, mul_comm]
    exact hsq
  split_ifs with hbig
  · have hgauss16 : 16 ≤ V*(shiftCosine d*d)^2 := by
      apply le_trans _ hgauss
      apply (le_div_iff₀ (by positivity)).2
      exact_mod_cast hbig
    apply (abs_shiftReflectionPower_entry_scalar_central_le_585 hd hd₁ hk i l hi hl hV
      hgauss16).trans
    change _ ≤ (585:ℝ)/(1000*((root:ℝ)/D))
    rw [← div_div (585:ℝ) 1000 ((root:ℝ)/D)]
    exact div_le_div_of_nonneg_left (by norm_num) hroot hden
  · apply (abs_shiftReflectionPower_entry_scalar_central hd hd₁ hk i l hi hl hV).trans
    change _ ≤ (887:ℝ)/(1000*((root:ℝ)/D))
    rw [← div_div (887:ℝ) 1000 ((root:ℝ)/D)]
    exact div_le_div_of_nonneg_left (by norm_num) hroot hden

/-- The integer upper square root bounds the actual correction factor. -/
theorem scalarNormBin_correction_of_check {D H j root : ℕ} {d : ℝ}
    (hD : 0 < D) (hH : 0 < H) (hj : 0 < j) (hjH : j < H)
    (hlo : (j:ℝ)/H ≤ d) (hd₁ : d ≤ 1)
    (hcheck :
      ((H-j)^2*j*(H+j)+2*H^2*(H-j)*(H+j))*D^2 ≤ root^2*(8*H^2*j^2)) :
    let s := shiftScale d
    Real.sqrt ((1-d)^2/(4*(1-s^2))+s^2/(1-s^2)^2) ≤ (root:ℝ)/D := by
  have hD' : 0 < (D:ℝ) := by exact_mod_cast hD
  have hH' : 0 < (H:ℝ) := by exact_mod_cast hH
  have hj' : 0 < (j:ℝ) := by exact_mod_cast hj
  have hx : 0 < (j:ℝ)/H := by positivity
  apply (Real.sqrt_le_iff).2 ⟨by positivity, (scalarNormBin_correction_sq hx hlo hd₁).trans ?_⟩
  have hc :
      (((H:ℝ)-j)^2*j*((H:ℝ)+j)+2*(H:ℝ)^2*((H:ℝ)-j)*((H:ℝ)+j))*(D:ℝ)^2 ≤
        (root:ℝ)^2*(8*(H:ℝ)^2*(j:ℝ)^2) := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hjH.le,
      Nat.cast_ofNat] using (Nat.cast_le.mpr hcheck : (_ : ℝ) ≤ (_ : ℝ))
  calc
    _ = (((H:ℝ)-j)^2*j*((H:ℝ)+j)+2*(H:ℝ)^2*((H:ℝ)-j)*((H:ℝ)+j))/
        (8*(H:ℝ)^2*(j:ℝ)^2) := by field_simp; ring
    _ ≤ ((root:ℝ)/D)^2 := by
      rw [div_pow]
      exact (div_le_div_iff₀ (by positivity) (by positivity)).2 hc

/-- Cap the exponent in the upper bound. The base being bounded is
at most one, so increasing the exponent beyond the cap can only help. -/
def scalarNormPower (D x e : ℕ) : ℕ :=
  let m := min e 128
  (x^m*D) ⌈/⌉ D^m

theorem scalarNormPower_sound {D x e : ℕ} {s : ℝ} (hD : 0 < D)
    (hs : 0 ≤ s) (hs₁ : s ≤ 1) (hx : s ≤ (x:ℝ)/D) :
    s^e ≤ (scalarNormPower D x e:ℝ)/D := by
  have hm := pow_le_pow_of_le_one hs hs₁ (min_le_left e 128)
  refine hm.trans ?_
  apply scalarNormBin_power_of_check hD hs hx
  unfold scalarNormPower
  rw [Nat.mul_comm _ (D^min e 128)]
  exact (ceilDiv_le_iff_le_mul (pow_pos hD (min e 128))).mp le_rfl

/-- Round a product or quotient whose numerator is already scaled. -/
private theorem scalarRound_le {D a b : ℕ} (hD : 0 < D) (hb : 0 < b) :
    (a:ℝ)/((b:ℝ)*D) ≤ ((a ⌈/⌉ b : ℕ):ℝ)/D := by
  have hD' : 0 < (D:ℝ) := by exact_mod_cast hD
  have hb' : 0 < (b:ℝ) := by exact_mod_cast hb
  apply (div_le_div_iff₀ (mul_pos hb' hD') hD').2
  have hc : (a:ℝ) ≤ (b:ℝ)*((a ⌈/⌉ b : ℕ):ℝ) := by
    exact_mod_cast (ceilDiv_le_iff_le_mul hb).mp (le_refl (a ⌈/⌉ b))
  nlinarith only [mul_le_mul_of_nonneg_right hc hD'.le]

def scalarNormCorrection (D M₀ ub root : ℕ) : ℕ :=
  (2*ub*root) ⌈/⌉ ((M₀+1)*D)

theorem scalarNormBin_correction_cost_of_check {D H j M M₀ k ub root : ℕ}
    {u d : ℝ} (hD : 0 < D) (hH : 0 < H) (hj : 0 < j) (hjH : j < H)
    (hlo : (j:ℝ)/H ≤ d) (hd₁ : d < 1) (_hu : 0 ≤ u) (hub : u ≤ (ub:ℝ)/D)
    (hM₀ : M₀ ≤ M)
    (hcheck :
      ((H-j)^2*j*(H+j)+2*H^2*(H-j)*(H+j))*D^2 ≤ root^2*(8*H^2*j^2)) :
    let s := shiftScale d
    (2*u/((M:ℝ)+1))*s^(M-2*(k-1))*
      Real.sqrt ((1-d)^2/(4*(1-s^2))+s^2/(1-s^2)^2) ≤
        (scalarNormCorrection D M₀ ub root:ℝ)/D := by
  let s := shiftScale d
  have hD' : 0 < (D:ℝ) := by exact_mod_cast hD
  have hd : 0 ≤ d := (by positivity : 0 ≤ (j:ℝ)/H).trans hlo
  have hs : 0 ≤ s := (shiftScale_pos hd hd₁).le
  have hs₁ : s ≤ 1 := by
    apply (sq_le_sq₀ hs zero_le_one).mp
    rw [one_pow, scalarScale_sq_eq hd hd₁.le]
    exact (div_le_one (by linarith)).2 (by linarith)
  let w := Real.sqrt ((1-d)^2/(4*(1-s^2))+s^2/(1-s^2)^2)
  have hw : w ≤ (root:ℝ)/D := scalarNormBin_correction_of_check hD hH hj hjH hlo hd₁.le hcheck
  have h₀ : (M₀:ℝ)+1 ≤ (M:ℝ)+1 := by exact_mod_cast Nat.add_le_add_right hM₀ 1
  have hU : 2*u/((M:ℝ)+1) ≤ 2*((ub:ℝ)/D)/((M₀:ℝ)+1) := by gcongr
  change (2*u/((M:ℝ)+1))*s^(M-2*(k-1))*w ≤ _
  calc
    _ ≤ (2*((ub:ℝ)/D)/((M₀:ℝ)+1))*1*((root:ℝ)/D) := by
      exact mul_le_mul (mul_le_mul hU (pow_le_one₀ hs hs₁) (by positivity) (by positivity))
        hw (Real.sqrt_nonneg _) (by positivity)
    _ = ((2*ub*root:ℕ):ℝ)/((((M₀+1)*D:ℕ):ℝ)*(D:ℝ)) := by
      push_cast
      field_simp
    _ ≤ _ := scalarRound_le hD (by positivity)

def scalarNormScale (D H j : ℕ) : ℕ := (D*(H-j)) ⌈/⌉ (H+j)

def scalarNormNear (D H j c root : ℕ) : ℕ :=
  (c*D^2*(H+j)^2) ⌈/⌉ (1000*root*4*j*H)

theorem scalarNormBin_base_of_check {D H j M k half v root : ℕ}
    {d : ℝ} (hD : 0 < D) (hH : 0 < H) (hj : 0 < j) (hjH : j < H)
    (hlo : (j:ℝ)/H ≤ d) (hhi : d ≤ ((j:ℝ)+1)/H) (hd₁ : d < 1)
    (hk : 2*(k-1) ≤ M) (hv : 0 < v) (hvM : v+4*half+8*half^2 ≤ M)
    (hr : 0 < root)
    (hrcheck : root^2*H^4 ≤ scalarNormBinProduct H j*v*D^2) :
    let c := if 16*H^4 ≤ scalarNormBinProduct H j*v then 585 else 887
    ‖realMatrixSymmetricPart (shiftCore M k d * shiftSignMatrix k)‖ ≤
      ((scalarNormNear D H j c root+2*scalarNormPower D (scalarNormScale D H j) half:ℕ):ℝ)/D := by
  let c := if 16*H^4 ≤ scalarNormBinProduct H j*v then 585 else 887
  let s := shiftScale d
  let A := (c:ℝ)/(1000*((root:ℝ)/D))
  have hD' : 0 < (D:ℝ) := by exact_mod_cast hD
  have hH' : 0 < (H:ℝ) := by exact_mod_cast hH
  have hj' : 0 < (j:ℝ) := by exact_mod_cast hj
  have hr' : 0 < (root:ℝ) := by exact_mod_cast hr
  have hx : 0 < (j:ℝ)/H := by positivity
  have hd := hx.trans_le hlo
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hs := (shiftScale_pos hd.le hd₁).le
  have hs₂ : s^2 ≤ (scalarNormScale D H j:ℝ)/D :=
    (scalarScale_sq_eq hd.le hd₁.le).le.trans (scalarNormBin_scale_bound hD hH hjH.le hlo)
  have hs₁ : s ≤ 1 := by
    apply (sq_le_sq₀ hs zero_le_one).mp
    rw [one_pow, scalarScale_sq_eq hd.le hd₁.le]
    exact (div_le_one (by linarith)).2 (by linarith)
  have hout := scalarNormPower_sound (e := half) hD (sq_nonneg s)
    (by simpa only [one_pow] using pow_le_pow_left₀ hs hs₁ 2) hs₂
  have hexp : s ^ (2*(half:ℝ)) = (s^2)^half := by
    rw [Real.rpow_mul (show 0 ≤ s from hs), Real.rpow_two, Real.rpow_natCast]
  have hn : A/(1-s^4) ≤ (scalarNormNear D H j c root:ℝ)/D := by
    calc
      _ ≤ A*((1+(j:ℝ)/H)^2/(4*((j:ℝ)/H))) := by
        rw [div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left (scalarNormBin_parity_denominator hx hlo hd₁.le) hA
      _ = ((c*D^2*(H+j)^2:ℕ):ℝ)/((((1000*root*4*j*H:ℕ):ℝ))*(D:ℝ)) := by
        dsimp [A]
        push_cast
        field_simp
      _ ≤ _ := scalarRound_le hD (by positivity)
  have he i l hi hl := scalarNormBin_central_of_check hD hH hj hjH hlo hhi hd₁
    hk hv hvM hr hrcheck i l hi hl
  apply (norm_realMatrixSymmetricPart_shiftCore_le hd hd₁ hk hA he).trans
  change A/(1-s^4)+2*s^(2*(half:ℝ)) ≤ _
  rw [hexp]
  push_cast
  rw [add_div, mul_div_assoc]
  exact add_le_add hn (mul_le_mul_of_nonneg_left hout (by norm_num))

def scalarNormLarge (D H j R coarse : ℕ) : ℕ :=
  (coarse*scalarNormPower D (scalarNormScale D H j) (R/40)) ⌈/⌉ D

theorem scalarNormBin_large_of_bound {D H j R M k coarse : ℕ}
    {u d : ℝ} (hD : 0 < D) (hH : 0 < H) (hj : 0 < j) (hjH : j < H)
    (hlo : (j:ℝ)/H ≤ d) (hd₁ : d < 1) (hu : 0 ≤ u)
    (hk : 2*(k-1) ≤ M) (hh : R/20 ≤ M-2*(k-1))
    (hc : 1+u*(1/((M:ℝ)+1)+Real.sqrt (Real.pi/((M:ℝ)+1))) ≤ (coarse:ℝ)/D) :
    ‖realMatrixSymmetricPart (correctedShiftCore M k u d * shiftSignMatrix k)‖ ≤
      (scalarNormLarge D H j R coarse:ℝ)/D := by
  let s := shiftScale d
  have hd : 0 ≤ d := (by positivity : 0 ≤ (j:ℝ)/H).trans hlo
  have hs := (shiftScale_pos hd hd₁).le
  have hs₁ : s ≤ 1 := by
    apply (sq_le_sq₀ hs zero_le_one).mp
    rw [one_pow, scalarScale_sq_eq hd hd₁.le]
    exact (div_le_one (by linarith)).2 (by linarith)
  have hs₂ : s^2 ≤ (scalarNormScale D H j:ℝ)/D :=
    (scalarScale_sq_eq hd hd₁.le).le.trans (scalarNormBin_scale_bound hD hH hjH.le hlo)
  have hb := (scalarRankBlock_largeDeficit_pow_le hs hs₁ hh).trans
    (scalarNormPower_sound hD (sq_nonneg s)
      (by simpa only [one_pow] using pow_le_pow_left₀ hs hs₁ 2) hs₂)
  apply (norm_scalarCorrected_coarse_le hk hu hd hd₁).trans
  calc
    _ ≤ ((coarse:ℝ)/D)*((scalarNormPower D (scalarNormScale D H j) (R/40):ℝ)/D) :=
      mul_le_mul hc hb (pow_nonneg hs _) (by positivity)
    _ = ((coarse*scalarNormPower D (scalarNormScale D H j) (R/40):ℕ):ℝ)/((D:ℝ)*D) := by
      rw [Nat.cast_mul, div_mul_div_comm]
    _ ≤ _ := scalarRound_le hD hD

#print axioms scalarNormBin_base_of_check
#print axioms scalarNormBin_large_of_bound
#print axioms scalarNormBin_correction_cost_of_check
#print axioms scalarNormBin_central_of_check
#print axioms scalarNormBin_correction_of_check

end Nuttall
