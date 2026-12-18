import Nuttall.AnalyticUpperBound
import Nuttall.Literature.Andreief
import Nuttall.ProductTailTranslation
import Mathlib.Data.Fin.Tuple.Sort

namespace Nuttall

open MeasureTheory Set
open scoped BigOperators

/-- The strict step kernel used in Tempo.tex, §10. -/
noncomputable def deficitIITailStep (y s : ℝ) : ℝ :=
  if y < s then 1 else 0

noncomputable def deficitIITailStepMatrix {p : ℕ} (s y : Fin p → ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of (fun i j => deficitIITailStep (y j) (s i))

/-- The staircase determinant is zero or one, even for weakly ordered nodes. -/
theorem deficitII_tailStep_det (p : ℕ) :
    ∀ (s y : Fin p → ℝ), Monotone s → Monotone y →
      (deficitIITailStepMatrix s y).det = 0 ∨
        (deficitIITailStepMatrix s y).det = 1 := by
  classical
  induction p with
  | zero =>
    intro s y hs hy
    exact Or.inr (by simp)
  | succ n ih =>
    intro s y hs hy
    let B := deficitIITailStepMatrix s y
    change B.det = 0 ∨ B.det = 1
    by_cases h0 : y 0 < s 0
    · by_cases hmore : ∃ j : Fin n, y j.succ < s 0
      · obtain ⟨j, hj⟩ := hmore
        apply Or.inl
        apply Matrix.det_zero_of_column_eq (show (0 : Fin (n+1)) ≠ j.succ from
          (Fin.succ_ne_zero j).symm)
        intro i
        have hi : s 0 ≤ s i := hs (Fin.zero_le i)
        have h1 : y 0 < s i := h0.trans_le hi
        have h2 : y j.succ < s i := hj.trans_le hi
        simp [B, deficitIITailStepMatrix, deficitIITailStep, h1, h2]
      · have h00 : B 0 0 = 1 := by
          simp [B, deficitIITailStepMatrix, deficitIITailStep, h0]
        have hz (j : Fin n) : B 0 j.succ = 0 := by
          have hj : ¬ y j.succ < s 0 := fun h => hmore ⟨j, h⟩
          simp [B, deficitIITailStepMatrix, deficitIITailStep, hj]
        have hsub : B.submatrix Fin.succ (0 : Fin (n+1)).succAbove =
            deficitIITailStepMatrix (fun i : Fin n => s i.succ)
              (fun j : Fin n => y j.succ) := by
          ext i j
          simp [B, deficitIITailStepMatrix, Matrix.submatrix_apply, Fin.zero_succAbove]
        have hdet : B.det = (deficitIITailStepMatrix (fun i : Fin n => s i.succ)
            (fun j : Fin n => y j.succ)).det := by
          rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
          simp only [Fin.val_zero, pow_zero, h00, one_mul, hz, mul_zero,
            zero_mul, Finset.sum_const_zero, add_zero, hsub]
        rw [hdet]
        exact ih _ _ (fun i j hij => hs (show i.succ ≤ j.succ from by
          change i.val + 1 ≤ j.val + 1
          exact Nat.succ_le_succ hij))
          (fun i j hij => hy (show i.succ ≤ j.succ from by
            change i.val + 1 ≤ j.val + 1
            exact Nat.succ_le_succ hij))
    · have hz (j : Fin (n+1)) : B 0 j = 0 := by
        have hj : s 0 ≤ y j := (le_of_not_gt h0).trans (hy (Fin.zero_le j))
        simp [B, deficitIITailStepMatrix, deficitIITailStep, not_lt_of_ge hj]
      apply Or.inl
      rw [Matrix.det_succ_row_zero]
      simp only [hz, mul_zero, zero_mul, Finset.sum_const_zero]

/-- Both matrices in the orientation of Literature.andreief have the nodes
in the columns. The second determinant is the transpose of the step matrix. -/
noncomputable def deficitIITailProduct {p : ℕ} (f : ℝ → ℝ)
    (x y s : Fin p → ℝ) : ℝ :=
  kernelMinorSign p *
    ((Matrix.of (fun i j => f (x i+s j))).det *
      (Matrix.of (fun i j => deficitIITailStep (y i) (s j))).det)

theorem deficitII_tailProduct_permute {p : ℕ} (f : ℝ → ℝ)
    (x y s : Fin p → ℝ) (σ : Equiv.Perm (Fin p)) :
    deficitIITailProduct f x y (s ∘ σ) = deficitIITailProduct f x y s := by
  classical
  let A := Matrix.of (fun i j : Fin p => f (x i+s j))
  let B := Matrix.of (fun i j : Fin p => deficitIITailStep (y i) (s j))
  change kernelMinorSign p * ((A.submatrix id σ).det * (B.submatrix id σ).det) =
    kernelMinorSign p * (A.det * B.det)
  rw [Matrix.det_permute', Matrix.det_permute']
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ | hσ <;>
    simp [hσ] <;> ring

/-- The signed product is nonnegative on the whole positive orthant.
Sorting handles distinct nodes; collisions kill the first determinant. -/
theorem deficitII_tailProduct_nonneg {f : ℝ → ℝ} {r p : ℕ}
    (h : reverseSignRegular f r) (hp : 1 ≤ p) (hpr : p ≤ r)
    (x y : Fin p → ℝ) (hx : StrictMono x) (hy : StrictMono y)
    (hx₀ : ∀ i, 0 < x i) (s : Fin p → ℝ) (hs : ∀ i, 0 < s i) :
    0 ≤ deficitIITailProduct f x y s := by
  classical
  by_cases hinj : Function.Injective s
  · let σ := Tuple.sort s
    have hsm : StrictMono (s ∘ σ) :=
      (Tuple.monotone_sort s).strictMono_of_injective (hinj.comp σ.injective)
    have hA := h p hp hpr x (s ∘ σ) hx hsm hx₀ (fun i => hs (σ i))
    have hB : 0 ≤ (Matrix.of (fun i j : Fin p =>
        deficitIITailStep (y i) ((s ∘ σ) j))).det := by
      change 0 ≤ (deficitIITailStepMatrix (s ∘ σ) y).transpose.det
      rw [Matrix.det_transpose]
      rcases deficitII_tailStep_det p (s ∘ σ) y hsm.monotone hy.monotone with hB | hB <;>
        simp [hB]
    have hprod : 0 ≤ deficitIITailProduct f x y (s ∘ σ) := by
      unfold deficitIITailProduct
      rw [← mul_assoc]
      exact mul_nonneg hA hB
    rw [deficitII_tailProduct_permute] at hprod
    exact hprod
  · obtain ⟨i, j, hij, hneq⟩ := Function.not_injective_iff.mp hinj
    have hA : (Matrix.of (fun i j : Fin p => f (x i+s j))).det = 0 := by
      exact Matrix.det_zero_of_column_eq hneq (fun k => by simp [Matrix.of_apply, hij])
    simp [deficitIITailProduct, hA]

private theorem deficitII_tailTranslation (a b : ℝ) :
    MeasurePreserving (MeasurableEquiv.addRight a)
      (volume.restrict (Ioi b)) (volume.restrict (Ioi (a+b))) := by
  let e := MeasurableEquiv.addRight a
  have hp : MeasurePreserving e volume volume := by
    exact ⟨e.measurable, map_add_right_eq_self volume a⟩
  have hpre : e ⁻¹' Ioi (a+b) = Ioi b := by
    ext x
    change a+b < x+a ↔ b < x
    constructor <;> intro h <;> linarith
  simpa only [hpre] using hp.restrict_preimage (s := Ioi (a+b)) measurableSet_Ioi

private theorem deficitII_tailTranslate_integrable (f : ℝ → ℝ) (a b : ℝ)
    (hf : IntegrableOn f (Ioi (a+b))) :
    IntegrableOn (fun s => f (a+s)) (Ioi b) := by
  have h := (deficitII_tailTranslation a b).integrable_comp_of_integrable hf
  change IntegrableOn (fun s => f (s+a)) (Ioi b) at h
  simpa only [add_comm a] using h

private theorem deficitII_tailTranslate_integral (f : ℝ → ℝ) (a b : ℝ) :
    (∫ s in Ioi b, f (a+s)) = ∫ s in Ioi (a+b), f s := by
  have h := (deficitII_tailTranslation a b).integral_comp' f
  change (∫ s in Ioi b, f (s+a)) = ∫ s in Ioi (a+b), f s at h
  simpa only [add_comm a] using h

/-- Exact weak RR preservation for an absolutely integrable tail kernel.
The only project axiom used is the existing real Andreief identity. -/
theorem deficitII_reverseSignRegular_tail {f : ℝ → ℝ} {r : ℕ}
    (h : reverseSignRegular f r) (hf : ∀ t : ℝ, IntegrableOn f (Ioi t)) :
    reverseSignRegular (fun t => ∫ s in Ioi t, f s) r := by
  classical
  intro p hp hpr x y hx hy hx₀ hy₀
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  have hrestrict (j : Fin p) : μ.restrict (Ioi (y j)) = volume.restrict (Ioi (y j)) := by
    dsimp [μ]
    exact Measure.restrict_restrict_of_subset (Ioi_subset_Ioi (hy₀ j).le)
  have hstep (i j : Fin p) :
      (fun s => f (x i+s) * deficitIITailStep (y j) s) =
        (Ioi (y j)).indicator (fun s => f (x i+s)) := by
    funext s
    by_cases hs : y j < s <;> simp [deficitIITailStep, Set.indicator_apply, hs]
  have hpair (i j : Fin p) : Integrable (fun s =>
      f (x i+s) * deficitIITailStep (y j) s) μ := by
    rw [hstep, integrable_indicator_iff measurableSet_Ioi]
    change Integrable (fun s => f (x i+s)) (μ.restrict (Ioi (y j)))
    rw [hrestrict]
    exact deficitII_tailTranslate_integrable f (x i) (y j) (hf (x i+y j))
  have hentry (i j : Fin p) :
      (∫ s, f (x i+s) * deficitIITailStep (y j) s ∂μ) =
        ∫ s in Ioi (x i+y j), f s := by
    rw [hstep, integral_indicator measurableSet_Ioi]
    change (∫ s, f (x i+s) ∂(μ.restrict (Ioi (y j)))) = ∫ s in Ioi (x i+y j), f s
    rw [hrestrict]
    exact deficitII_tailTranslate_integral f (x i) (y j)
  have hA := Literature.andreief μ (fun i s => f (x i+s))
    (fun j s => deficitIITailStep (y j) s) hpair
  simp_rw [hentry] at hA
  have hspos : ∀ᵐ s ∂Measure.pi (fun _ : Fin p => μ), ∀ j, 0 < s j := by
    rw [ae_all_iff]
    intro j
    exact (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin p => μ) (i := j)).eventually
      (ae_restrict_mem measurableSet_Ioi)
  have hI : 0 ≤ ∫ s : Fin p → ℝ, deficitIITailProduct f x y s
      ∂Measure.pi (fun _ => μ) := by
    apply integral_nonneg_of_ae
    filter_upwards [hspos] with s hs
    exact deficitII_tailProduct_nonneg h hp hpr x y hx hy hx₀ s hs
  let M := Matrix.of (fun i j : Fin p => ∫ s in Ioi (x i+y j), f s)
  change (p.factorial : ℝ) * M.det = _ at hA
  change 0 ≤ kernelMinorSign p * M.det
  have hnonneg : 0 ≤ (p.factorial : ℝ) * (kernelMinorSign p * M.det) := by
    calc
      0 ≤ ∫ s : Fin p → ℝ, deficitIITailProduct f x y s ∂Measure.pi (fun _ => μ) := hI
      _ = kernelMinorSign p * ((p.factorial : ℝ) * M.det) := by
        rw [hA, ← integral_const_mul] <;> rfl
      _ = _ := by ring
  have hfac : 0 < (p.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos p
  exact (mul_nonneg_iff_of_pos_left hfac).mp hnonneg

/-- Preservation at the actual integration levels of the full theta kernel. -/
theorem deficitII_reverseSignRegular_psi_succ {m r : ℕ}
    (h : reverseSignRegular (psi m) r) : reverseSignRegular (psi (m+1)) r := by
  have he : (fun t => ∫ s in Ioi t, psi m s) = psi (m+1) := by
    funext t
    simp only [psi, tailIntegral, integral_Ici_eq_integral_Ioi]
  rw [← he]
  exact deficitII_reverseSignRegular_tail h
    (fun t => (psi_integrableOn m t).mono_set Ioi_subset_Ici_self)

theorem deficitII_reverseSignRegular_psi_of_le {a b r : ℕ}
    (hab : a ≤ b) (h : reverseSignRegular (psi a) r) :
    reverseSignRegular (psi b) r := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  try clear hab
  induction k with
  | zero => simpa using h
  | succ k ih =>
    simpa only [Nat.add_succ] using deficitII_reverseSignRegular_psi_succ ih

/-- Eq. (22) implies a strict lower bound on the least successful level. -/
theorem deficitII_level_lt_kernelIntegrationOrder_of_not_rr {m p r : ℕ}
    (hpr : p ≤ r) (hfail : ¬ reverseSignRegular (psi m) p) :
    (m : ℕ∞) < kernelIntegrationOrder r := by
  obtain ⟨k, hk, hRR⟩ := kernelIntegrationOrder_attained r
  rw [hk]
  have hmk : m < k := by
    by_contra! hle
    exact hfail ((deficitII_reverseSignRegular_psi_of_le hle hRR).mono hpr)
  exact_mod_cast hmk

/-- Explicit finiteness is established before using ENat.toNat. -/
theorem deficitII_kernelIntegrationOrder_ne_top (r : ℕ) :
    kernelIntegrationOrder r ≠ ⊤ := by
  obtain ⟨k, hk, _⟩ := kernelIntegrationOrder_attained r
  rw [hk]
  simp

theorem deficitII_two_mul_lt_m_of_not_rr {q p r : ℕ}
    (hpr : p ≤ r) (hfail : ¬ reverseSignRegular (psi (2*q)) p) :
    2*q < (kernelIntegrationOrder r).toNat := by
  have hfinite := deficitII_kernelIntegrationOrder_ne_top r
  have hcast : ((kernelIntegrationOrder r).toNat : ℕ∞) = kernelIntegrationOrder r :=
    ENat.natCast_toNat hfinite
  have h := deficitII_level_lt_kernelIntegrationOrder_of_not_rr hpr hfail
  rw [← hcast] at h
  exact_mod_cast h

#print axioms deficitII_tailStep_det
#print axioms deficitII_tailProduct_permute
#print axioms deficitII_tailProduct_nonneg
#print axioms deficitII_reverseSignRegular_tail
#print axioms deficitII_reverseSignRegular_psi_succ
#print axioms deficitII_reverseSignRegular_psi_of_le
#print axioms deficitII_level_lt_kernelIntegrationOrder_of_not_rr
#print axioms deficitII_kernelIntegrationOrder_ne_top
#print axioms deficitII_two_mul_lt_m_of_not_rr

end Nuttall
