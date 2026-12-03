import W5.FixedPointIntervalMultiplication
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Ring

namespace Nuttall

open W5

/-- Carry one outward interval for exp(j*h) along the whole mesh.
The same initial enclosure of exp(h) is reused at each mesh point. -/
def witnessNativeExpMesh (D : ℤ) (step : FixedIntInterval) : ℕ → FixedIntInterval
  | 0 => ⟨D,D⟩
  | j+1 => (witnessNativeExpMesh D step j).mul D step

theorem witnessNativeExpMesh_containsReal (D : ℤ) (hD : 0 < D)
    {step : FixedIntInterval} {h : ℝ} (hs : (step.asQInterval D).ContainsReal (Real.exp h))
    (j : ℕ) :
    ((witnessNativeExpMesh D step j).asQInterval D).ContainsReal (Real.exp ((j:ℝ)*h)) := by
  induction j with
  | zero =>
    have H : (D:ℝ) ≠ 0 := by exact_mod_cast hD.ne'
    simp [witnessNativeExpMesh,FixedIntInterval.asQInterval,QInterval.ContainsReal,H]
  | succ j ih =>
    rw [Nat.cast_succ,add_mul,one_mul,Real.exp_add]
    exact FixedIntInterval.mul_containsReal D hD _ _ _ _ ih hs

/-- Compute the transformed theta variable π exp(4u) using just the
stored interval of exp(u) and the independently certified interval of π. -/
def witnessNativeMeshThetaX (D : ℤ) (πI expI : FixedIntInterval) : FixedIntInterval :=
  let sq := expI.mul D expI
  πI.mul D (sq.mul D sq)

theorem witnessNativeMeshThetaX_containsReal (D : ℤ) (hD : 0 < D)
    {πI expI : FixedIntInterval} {u : ℝ}
    (hπ : (πI.asQInterval D).ContainsReal Real.pi)
    (he : (expI.asQInterval D).ContainsReal (Real.exp u)) :
    ((witnessNativeMeshThetaX D πI expI).asQInterval D).ContainsReal
      (Real.pi*Real.exp (4*u)) := by
  have H := FixedIntInterval.mul_containsReal D hD _ _ _ _ he he
  have H₂ := FixedIntInterval.mul_containsReal D hD _ _ _ _ H H
  have E : Real.exp (4*u) = (Real.exp u*Real.exp u)*(Real.exp u*Real.exp u) := by
    rw [show (4:ℝ)*u=(u+u)+(u+u) by ring]
    simp only [Real.exp_add]
  rw [E]
  exact FixedIntInterval.mul_containsReal D hD _ _ _ _ hπ H₂

#print axioms witnessNativeExpMesh_containsReal
#print axioms witnessNativeMeshThetaX_containsReal

end Nuttall
