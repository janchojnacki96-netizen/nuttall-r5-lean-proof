import Nuttall.LimitTwoFirstModeTailMoment
import Nuttall.SignedTailDeterminant

/-!
Physical first-mode Hankel bridge for the model used in §§4–8.
The level condition includes the two fixed deficits below 2p.
-/

namespace Nuttall.LimitTwo

open MeasureTheory Set Matrix

/-- Reverse only one index to absorb the Hankel orientation, including the corner at tail level zero. -/
theorem signed_firstMode_wronskian_eq_tail_det {p m : ℕ}
    (hm : 2*(p-1) ≤ m) (t : ℝ) :
    (-1 : ℝ)^(p*(p-1)/2) * wronskian (psiFirstMode m) p t =
      (Matrix.of (fun (i j : Fin p) => psiFirstMode (m-(p-1)+i.val-j.val) t)).det := by
  let A : Matrix (Fin p) (Fin p) ℝ :=
    Matrix.of (fun (i j : Fin p) => psiFirstMode (m-(i.val+j.val)) t)
  have he : wronskian (psiFirstMode m) p t =
      (Matrix.of (fun (i j : Fin p) => (-1 : ℝ)^(i.val+j.val) * A i j)).det := by
    unfold wronskian
    congr 1
    apply Matrix.ext
    intro i j
    have hi := i.isLt
    have hj := j.isLt
    exact iteratedDeriv_psiFirstMode (by omega) t
  have hw : wronskian (psiFirstMode m) p t = A.det :=
    he.trans (det_remove_entry_signs A)
  have hrev : A.submatrix Fin.revPerm id =
      Matrix.of (fun (i j : Fin p) => psiFirstMode (m-(p-1)+i.val-j.val) t) := by
    apply Matrix.ext
    intro i j
    have hi := i.isLt
    have hj := j.isLt
    have hindex : m-((i.rev).val+j.val) = m-(p-1)+i.val-j.val := by rw [Fin.val_rev]; omega
    simp only [Matrix.submatrix_apply, Fin.revPerm_apply, id_eq, Matrix.of_apply, A, hindex]
  have hsign : (((Equiv.Perm.sign (@Fin.revPerm p) : ℤˣ) : ℤ) : ℝ) =
      (-1 : ℝ)^(p*(p-1)/2) := by
    rw [sign_revPerm]
    norm_num [Units.val_pow_eq_pow_val]
  rw [hw, ← hrev, Matrix.det_permute, hsign]

/-- Equality between the signed physical first-mode Wronskian and the integral
used for the first-mode comparisons. The only inherited literature input is
Andréief. In particular `m = 2p−1` and `m = 2p−2` are covered for large p. -/
theorem firstMode_wronskian_eq_todaFullMass {p m : ℕ}
    (hp : 0 < p) (hm : 2*(p-1) ≤ m) (hn : 2 < m-p-1) {t : ℝ} (ht : 0 ≤ t) :
    (p.factorial : ℝ) *
      ((2 : ℝ)^p * ((-1 : ℝ)^(p*(p-1)/2) * wronskian (psiFirstMode m) p t)) =
      firstModeDensityConstant p (m-p-1) * todaFullMass p (m-p-1) t := by
  let n := m-p-1
  let A : Matrix (Fin p) (Fin p) ℝ :=
    Matrix.of (fun (i j : Fin p) => psiFirstMode (m-(p-1)+i.val-j.val) t)
  rw [signed_firstMode_wronskian_eq_tail_det hm t]
  change (p.factorial : ℝ) * ((2 : ℝ)^p * A.det) =
    firstModeDensityConstant p n * todaFullMass p n t
  have hscale : (2 : ℝ)^p * A.det = ((2 : ℝ) • A).det := by
    rw [Matrix.det_smul, Fintype.card_fin]
  rw [hscale]
  have he : (2 : ℝ) • A = Matrix.of (fun (i j : Fin p) => firstModeSeparatedEntry (n+i.val) j.val t) := by
    apply Matrix.ext
    intro i j
    have hj := j.isLt
    have hindex : n+i.val+2-j.val = m-(p-1)+i.val-j.val := by dsimp [n]; omega
    have havailable : j.val ≤ n+i.val+2 := by dsimp [n]; omega
    change 2 * psiFirstMode (m-(p-1)+i.val-j.val) t = firstModeSeparatedEntry (n+i.val) j.val t
    rw [firstModeSeparatedEntry_eq_twice_tail havailable ht, hindex]
  rw [he]
  exact firstMode_moment_det_eq_fullMass hn ht

/-- The quantitative central/tail comparison is now about the physical
first-mode Wronskian, with the normalization completely fixed. The conditions
on B are explicit and no asymptotic cutoff is assumed. -/
theorem firstMode_wronskian_relative_tail {p m : ℕ}
    (hp : 0 < p) (hm : 2*(p-1) ≤ m) (hn : 2 < m-p-1) {B t : ℝ} (ht : 0 < t)
    (hB : 2 ≤ B-t) (hcut : B-t ≤ (((m-p-1)+p+1:ℕ):ℝ)/4*Real.exp (-2))
    (hstart : 4*((↑(m-p-1):ℝ)+6+10*p)*B ≤ Real.pi*Real.exp (4*B)) :
    let n := m-p-1
    let D := (n:ℝ)+6+10*p
    let P := (p:ℝ)*((n:ℝ)+1)
    let U := Real.exp (D*Real.log (1+D)/4-Real.pi/2)/(2*Real.pi)
    let J := Real.exp (-(3/4)*(Real.pi*Real.exp (4*B)))/(3*(Real.pi*Real.exp (4*B)))
    let K := (1+P)^2*((p:ℝ)*J*U^(p-1)*(2:ℝ)^(p+1))
    let D₀ := Real.exp (-6-(p:ℝ)*(Real.pi*Real.exp (4*t))*Real.exp 8) *
      (1/(2*(p:ℝ)))^(p*p)/(2*((n+p).factorial:ℝ))
    let Z₀ := firstModeDensityConstant p n / ((p.factorial:ℝ) * (2:ℝ)^p) *
      todaCentralMass p n B t
    0 < Z₀ ∧
      |(-1 : ℝ)^(p*(p-1)/2) * wronskian (psiFirstMode m) p t - Z₀| / Z₀ ≤ K/D₀ := by
  intro n D P U J K D₀ Z₀
  let Z := ∫ z, todaTailDensity p n z t ∂todaTailMeasure p B
  let M := todaCentralMass p n B t
  let S : ℝ := (p.factorial:ℝ) * (2:ℝ)^p
  let F : ℝ := firstModeDensityConstant p n / S
  let W := (-1 : ℝ)^(p*(p-1)/2) * wronskian (psiFirstMode m) p t
  have hS : 0 < S := by unfold S; positivity
  have hF : 0 < F := div_pos (firstModeDensityConstant_pos p n) hS
  have H := todaTail_relative_to_central hp hn ht hB hcut hstart
  have hM : 0 < M := H.1
  have hZ : |Z| / M ≤ K / D₀ := H.2.1
  have hmass : todaFullMass p n t = M + Z := todaFullMass_eq_central_add_tail hn ht.le
  have hW : W = F * (M+Z) := by
    unfold F
    rw [div_mul_eq_mul_div]
    apply (eq_div_iff hS.ne').mpr
    have H := firstMode_wronskian_eq_todaFullMass hp hm hn ht.le
    change (p.factorial:ℝ) * ((2:ℝ)^p * W) = firstModeDensityConstant p n * todaFullMass p n t at H
    rw [hmass] at H
    calc
      W * S = (p.factorial:ℝ) * ((2:ℝ)^p * W) := by unfold S; ring
      _ = _ := H
  change 0 < F * M ∧ |W - F * M| / (F * M) ≤ K / D₀
  refine ⟨mul_pos hF hM, ?_⟩
  rw [hW, ← mul_sub, add_sub_cancel_left, abs_mul, abs_of_pos hF,
    mul_div_mul_left _ _ hF.ne']
  exact hZ


end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.firstMode_wronskian_eq_todaFullMass
#print axioms Nuttall.LimitTwo.firstMode_wronskian_relative_tail
