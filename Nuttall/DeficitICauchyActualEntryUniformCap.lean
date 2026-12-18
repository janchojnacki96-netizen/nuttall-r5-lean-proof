import Nuttall.DeficitICauchyActualUniformOperatorGeometryInputs
import Nuttall.DeficitICauchyActualMiddleIndexedDispatch

/-! One finite scalar budget for actual directed native entries.
It merely collects the independently proved norms; it assumes
no pair operators and does not use a count as a norm estimate. -/

open Set
open Nuttall.DeficitI.LensCommonCollar
noncomputable section
namespace Nuttall.DeficitI

def d8ActualEntryBudgets (q : Scales) (dlo dhi : ℝ) (Vm : Option Bool → ℝ) : List ℝ :=
  let Cf := max 1 ((9/8 : ℝ)*q.V*q.C₁)
  let K := max 1 (d8LensNativeCellInverseScale dlo dhi q.C₁)⁻¹
  let U := (10/9 : ℝ)*dhi
  let V := d8LensTurnSpeedCap dlo
  let η := min 1 (q.c₁/U)
  let cR := (2*q.c₁)/U
  let cM := 2*min (q.c₁/q.M) 1
  let B := d8MiddleSpeedMax Vm
  [4,104*Cf,Cf,K*Cf,2*K*Cf,(U*V)/2,(U*V)/(2*Real.pi),η⁻¹*K*Cf,
    K/(2*Real.pi*cR),K/(2*Real.pi),d8MiddleOperatorCap Vm cM,
    1/(2*min (q.my/V) B⁻¹),K/(2*Real.pi*(cR/(1+V/q.my+B)))]

def d8ActualEntryCap (q : Scales) (dlo dhi : ℝ) (Vm : Option Bool → ℝ) : ℝ :=
  (d8ActualEntryBudgets q dlo dhi Vm).sum

private theorem d8List_sum_nonneg {l : List ℝ} (h : ∀ a ∈ l, 0 ≤ a) : 0 ≤ l.sum := by
  induction l with
  | nil => simp
  | cons b l ih =>
    rw [List.sum_cons]
    exact add_nonneg (h _ (by simp)) (ih (fun _ hx => h _ (by simp [hx])))

private theorem d8List_le_sum_of_mem {l : List ℝ} {x : ℝ}
    (h : ∀ a ∈ l, 0 ≤ a) (hx : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => simp at hx
  | cons b l ih =>
    rw [List.sum_cons]
    have hT : ∀ a ∈ l, 0 ≤ a := fun a ha => h a (by simp [ha])
    rcases List.mem_cons.mp hx with rfl|ht
    · have hp := d8List_sum_nonneg hT
      linarith only [hp]
    · have hp := h b (by simp)
      linarith only [hp,ih hT ht]

theorem d8ActualEntryBudgets_nonneg
    (q : Scales) {dlo dhi : ℝ} (hdlo : 0 < dlo) (hdhi : 0 < dhi)
    (Vm : Option Bool → ℝ) (hVm : 0 < d8MiddleSpeedMax Vm) :
    ∀ x ∈ d8ActualEntryBudgets q dlo dhi Vm, 0 ≤ x := by
  have hf : 0 ≤ max 1 ((9/8 : ℝ)*q.V*q.C₁) := zero_le_one.trans (le_max_left _ _)
  have hK : 0 ≤ max 1 (d8LensNativeCellInverseScale dlo dhi q.C₁)⁻¹ :=
    zero_le_one.trans (le_max_left _ _)
  have hU : 0 < (10/9 : ℝ)*dhi := mul_pos (by norm_num) hdhi
  have hV : 0 < d8LensTurnSpeedCap dlo := by unfold d8LensTurnSpeedCap; positivity
  have hη : 0 < min 1 (q.c₁/((10/9 : ℝ)*dhi)) := lt_min zero_lt_one (div_pos q.c₁_pos hU)
  have hcR : 0 < (2*q.c₁)/((10/9 : ℝ)*dhi) :=
    div_pos (mul_pos (by norm_num) q.c₁_pos) hU
  have hM : 0 < q.M := by
    unfold Scales.M
    exact add_pos_of_pos_of_nonneg q.U_pos (div_nonneg q.μ_pos.le (by norm_num))
  have hcM : 0 < 2*min (q.c₁/q.M) 1 :=
    mul_pos (by norm_num) (lt_min (div_pos q.c₁_pos hM) zero_lt_one)
  have hN : 0 < min (q.my/d8LensTurnSpeedCap dlo) (d8MiddleSpeedMax Vm)⁻¹ :=
    lt_min (div_pos q.my_pos hV) (inv_pos.mpr hVm)
  have hP : 0 < 1+d8LensTurnSpeedCap dlo/q.my+d8MiddleSpeedMax Vm := by
    positivity [q.my_pos]
  intro x hx
  simp only [d8ActualEntryBudgets,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)
  all_goals first
    | positivity
    | unfold d8MiddleOperatorCap; exact (div_nonneg hVm.le (by norm_num)).trans (le_max_left _ _)

theorem d8ActualEntryCap_le_of_mem
    (q : Scales) {dlo dhi : ℝ} (hdlo : 0 < dlo) (hdhi : 0 < dhi)
    (Vm : Option Bool → ℝ) (hVm : 0 < d8MiddleSpeedMax Vm)
    {b : ℝ} (hb : b ∈ d8ActualEntryBudgets q dlo dhi Vm) :
    b ≤ d8ActualEntryCap q dlo dhi Vm :=
  d8List_le_sum_of_mem (d8ActualEntryBudgets_nonneg q hdlo hdhi Vm hVm) hb

theorem d8ActualEntryCap_pos
    (q : Scales) {dlo dhi : ℝ} (hdlo : 0 < dlo) (hdhi : 0 < dhi)
    (Vm : Option Bool → ℝ) (hVm : 0 < d8MiddleSpeedMax Vm) :
    0 < d8ActualEntryCap q dlo dhi Vm :=
  (by norm_num : (0:ℝ) < 4).trans_le
    (d8ActualEntryCap_le_of_mem q hdlo hdhi Vm hVm (by simp [d8ActualEntryBudgets]))

end Nuttall.DeficitI
