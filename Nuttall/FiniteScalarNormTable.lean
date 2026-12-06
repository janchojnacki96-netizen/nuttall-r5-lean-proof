import Nuttall.FiniteScalarNormReplay
import Mathlib.Data.Nat.Sqrt

namespace Nuttall

open scoped Matrix.Norms.L2Operator

/-- The integer parameters for the scalar matrix-norm estimates. The
large-deficit estimate begins at deficitScale / 20. All entries use scale D. -/
structure ScalarNormParameters where
  deficitScale : ℕ
  minimumDimension : ℕ
  cutoffUnits : ℕ
  coarse : ℕ
  windows : List ℕ

namespace ScalarNormParameters

def D : ℕ := 2^20
def H : ℕ := 4096

def centralSize (T : ScalarNormParameters) (half : ℕ) : ℕ := T.minimumDimension-4*half-8*half^2

def centralRoot (T : ScalarNormParameters) (j half : ℕ) : ℕ :=
  Nat.sqrt (scalarNormBinProduct H j*T.centralSize half*D^2/H^4)

def centralCost (T : ScalarNormParameters) (j half : ℕ) : ℕ :=
  let v := T.centralSize half
  let root := T.centralRoot j half
  let c := if 16*H^4 ≤ scalarNormBinProduct H j*v then 585 else 887
  if root = 0 then D
  else scalarNormNear D H j c root+2*scalarNormPower D (scalarNormScale D H j) half

def correctionNum (j : ℕ) : ℕ :=
  (H-j)^2*j*(H+j)+2*H^2*(H-j)*(H+j)

def correctionDen (j : ℕ) : ℕ := 8*H^2*j^2

def correctionRoot (j : ℕ) : ℕ :=
  Nat.sqrt ((correctionNum j*D^2) ⌈/⌉ correctionDen j)+1

def smallCost (T : ScalarNormParameters) (j : ℕ) : ℕ :=
  ((T.windows.map (T.centralCost j)).foldr min D)+scalarNormCorrection D T.minimumDimension T.cutoffUnits (correctionRoot j)

def normTable (T : ScalarNormParameters) (j : ℕ) : ℕ :=
  max (T.smallCost j) (scalarNormLarge D H j T.deficitScale T.coarse)

def ValidWindows (T : ScalarNormParameters) : Prop :=
  ∀ x ∈ T.windows, 0 < T.centralSize x ∧
    T.centralSize x+4*x+8*x^2 ≤ T.minimumDimension

attribute [local irreducible] centralRoot correctionRoot centralCost centralSize normTable smallCost

private theorem scalarNormSmall_of_bounds {M k scale base corr : ℕ} {u d : ℝ}
    (hk : 2*(k-1) ≤ M) (hu : 0 ≤ u) (hd : 0 < d) (hd₁ : d < 1)
    (hb : ‖realMatrixSymmetricPart (shiftCore M k d * shiftSignMatrix k)‖ ≤ (base:ℝ)/scale)
    (hc : let s := shiftScale d
      (2*u/((M:ℝ)+1))*s^(M-2*(k-1))*
        Real.sqrt ((1-d)^2/(4*(1-s^2))+s^2/(1-s^2)^2) ≤ (corr:ℝ)/scale) :
    ‖realMatrixSymmetricPart (correctedShiftCore M k u d * shiftSignMatrix k)‖ ≤
      ((base+corr:ℕ):ℝ)/scale := by
  rw [Nat.cast_add,add_div]
  exact (norm_scalarCorrected_of_base_le hk hu hd hd₁ hb).trans
    (add_le_add_right hc ((base:ℝ)/scale))

private theorem centralCost_sound {T : ScalarNormParameters} {j M k x : ℕ} {d : ℝ}
    (hj : 0 < j) (hjH : j < H) (hlo : (j:ℝ)/(H:ℝ) ≤ d)
    (hhi : d ≤ ((j:ℝ)+1)/(H:ℝ)) (hd₁ : d < 1)
    (hk : 2*(k-1) ≤ M) (hM : T.minimumDimension ≤ M)
    (hw : T.ValidWindows) (hx : x ∈ T.windows) :
    ‖realMatrixSymmetricPart (shiftCore M k d * shiftSignMatrix k)‖ ≤
      (T.centralCost j x:ℝ)/(D:ℝ) := by
  have hD : 0 < D := by decide
  have hH : 0 < H := by decide
  have hD' : 0 < (D:ℝ) := Nat.cast_pos.mpr hD
  have hd : 0 ≤ d := (by positivity : 0 ≤ (j:ℝ)/(H:ℝ)).trans hlo
  have hv := hw x hx
  unfold centralCost
  dsimp only
  by_cases hr₀ : T.centralRoot j x = 0
  · simpa only [ite_eq_left hr₀,div_self hD'.ne'] using norm_scalarBase_le_one hk hd hd₁
  · rw [ite_eq_right hr₀]
    have hr : (T.centralRoot j x)^2*H^4 ≤ scalarNormBinProduct H j*T.centralSize x*D^2 := by
      unfold centralRoot
      exact (Nat.le_div_iff_mul_le (pow_pos hH _)).1 (Nat.sqrt_le' _)
    exact scalarNormBin_base_of_check hD hH hj hjH hlo hhi hd₁ hk hv.1
      (hv.2.trans hM) (Nat.pos_of_ne_zero hr₀) hr

private theorem scalarWindowMin_sound {D : ℕ} (hD : 0 < (D:ℝ))
    {a : ℝ} (ha : a ≤ 1) (cost : ℕ → ℕ) (windows : List ℕ)
    (hcost : ∀ x ∈ windows, a ≤ (cost x:ℝ)/(D:ℝ)) :
    a ≤ (((windows.map cost).foldr min D:ℕ):ℝ)/(D:ℝ) := by
  induction windows with
  | nil => simpa only [List.map_nil,List.foldr_nil,div_self hD.ne'] using ha
  | cons x l ih =>
    simp only [List.map_cons,List.foldr_cons,Nat.cast_min]
    rw [← min_div_div_right hD.le]
    exact le_min (hcost x (by simp)) (ih (fun y hy => hcost y (List.mem_cons_of_mem x hy)))

theorem correctionSquare_of_ceil {num den : ℕ} (hden : 0 < den) :
    num ≤ (Nat.sqrt (num ⌈/⌉ den)+1)^2*den := by
  rw [Nat.mul_comm _ den]
  exact ((ceilDiv_le_iff_le_mul hden).1 le_rfl).trans
    (Nat.mul_le_mul_left den (Nat.lt_succ_sqrt' _).le)

private theorem scalarCorrectionSquare (j : ℕ) (hj : 0 < j) :
    correctionNum j*D^2 ≤ (correctionRoot j)^2*correctionDen j := by
  unfold correctionRoot
  have hH : 0 < H := by decide
  have hden : 0 < correctionDen j :=
    Nat.mul_pos (Nat.mul_pos (by decide : 0 < 8) (pow_pos hH 2)) (pow_pos hj 2)
  exact correctionSquare_of_ceil hden

private theorem smallCost_sound {T : ScalarNormParameters} {j M k : ℕ} {u d : ℝ}
    (hj : 0 < j) (hjH : j < H) (hlo : (j:ℝ)/(H:ℝ) ≤ d)
    (hhi : d ≤ ((j:ℝ)+1)/(H:ℝ)) (hd₁ : d < 1)
    (hu : 0 ≤ u) (hub : u ≤ (T.cutoffUnits:ℝ)/(D:ℝ))
    (hk : 2*(k-1) ≤ M) (hM : T.minimumDimension ≤ M) (hw : T.ValidWindows) :
    ‖realMatrixSymmetricPart (correctedShiftCore M k u d * shiftSignMatrix k)‖ ≤
      (T.smallCost j:ℝ)/(D:ℝ) := by
  have hD : 0 < D := by decide
  have hH : 0 < H := by decide
  have hD' : 0 < (D:ℝ) := by exact_mod_cast hD
  have hd : 0 ≤ d := (by positivity : 0 ≤ (j:ℝ)/(H:ℝ)).trans hlo
  have hbase := scalarWindowMin_sound hD' (norm_scalarBase_le_one hk hd hd₁)
    (T.centralCost j) T.windows (fun x hx => centralCost_sound hj hjH hlo hhi hd₁ hk hM hw hx)
  have hcorr := scalarNormBin_correction_cost_of_check (k := k) (ub := T.cutoffUnits) hD hH hj hjH hlo hd₁ hu
    hub hM (scalarCorrectionSquare j hj)
  have hd' : 0 < d := (by positivity : 0 < (j:ℝ)/(H:ℝ)).trans_le hlo
  rw [smallCost]
  exact scalarNormSmall_of_bounds (scale := D)
    (base := (T.windows.map (T.centralCost j)).foldr min D)
    (corr := scalarNormCorrection D T.minimumDimension T.cutoffUnits (correctionRoot j))
    hk hu hd' hd₁ hbase hcorr

theorem normTable_sound {T : ScalarNormParameters} {j M k : ℕ} {u d : ℝ}
    (hj : 0 < j) (hjH : j < H) (hlo : (j:ℝ)/(H:ℝ) ≤ d)
    (hhi : d ≤ ((j:ℝ)+1)/(H:ℝ)) (hd₁ : d < 1)
    (hu : 0 ≤ u) (hub : u ≤ (T.cutoffUnits:ℝ)/(D:ℝ))
    (hk : 2*(k-1) ≤ M) (hw : T.ValidWindows)
    (hcoarse : 1+u*(1/((M:ℝ)+1)+Real.sqrt (Real.pi/((M:ℝ)+1))) ≤ (T.coarse:ℝ)/(D:ℝ))
    (hM : M-2*(k-1) < T.deficitScale/20 → T.minimumDimension ≤ M) :
    ‖realMatrixSymmetricPart (correctedShiftCore M k u d * shiftSignMatrix k)‖ ≤
      (T.normTable j:ℝ)/(D:ℝ) := by
  have hD : 0 < D := by decide
  have hH : 0 < H := by decide
  have hD' : 0 ≤ (D:ℝ) := by exact_mod_cast hD.le
  by_cases hs : M-2*(k-1) < T.deficitScale/20
  · have ht : T.smallCost j ≤ T.normTable j := by unfold normTable; exact le_max_left _ _
    exact (smallCost_sound hj hjH hlo hhi hd₁ hu hub hk (hM hs) hw).trans
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr ht) hD')
  · have ht : scalarNormLarge D H j T.deficitScale T.coarse ≤ T.normTable j := by unfold normTable; exact le_max_right _ _
    have hlarge := scalarNormBin_large_of_bound (coarse := T.coarse) hD hH hj hjH hlo hd₁ hu hk
      (le_of_not_gt hs) hcoarse
    exact hlarge.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr ht) hD')

end ScalarNormParameters

end Nuttall
