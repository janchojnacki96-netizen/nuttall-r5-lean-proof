import Nuttall.WitnessUniformExpGrid
import Nuttall.WitnessNativeExpMesh
import Nuttall.WitnessNativeNegativeExp

namespace Nuttall

open W5

/-- At each mesh point return a directed box for exp(u), for the
transformed coordinate π exp(4u), and for its Gaussian exp(-π exp(4u)). -/
def witnessNativeMeshThetaInputs (p n s N j : ℕ)
    (πI init step : FixedIntInterval) :
    FixedIntInterval × FixedIntInterval × FixedIntInterval :=
  let D : ℤ := (2:ℤ)^p
  let e := (witnessUniformExpGrid D init step N)[j]?.getD init
  let x := witnessNativeMeshThetaX D πI e
  (e, x, witnessNativeNegativeExp p n s x)

/-- Propagation of the transcendental input enclosures on a shifted
uniform mesh. The Taylor bound is needed only at points that do not
take the verified tiny-Gaussian branch. -/
theorem witnessNativeMeshThetaInputs_containsReal
    {p n s N j : ℕ} (hn : 1 ≤ n) (hj : j ≤ N)
    {t h : ℝ} {πI init step : FixedIntInterval}
    (hπ : (πI.asQInterval ((2:ℤ)^p)).ContainsReal Real.pi)
    (ht : (init.asQInterval ((2:ℤ)^p)).ContainsReal (Real.exp t))
    (hh : (step.asQInterval ((2:ℤ)^p)).ContainsReal (Real.exp h)) :
    let D : ℤ := (2:ℤ)^p
    let u : ℝ := t+(j:ℝ)*h
    let A := witnessNativeMeshThetaInputs p n s N j πI init step
    (¬ (p:ℤ)*D ≤ A.2.1.lo → Real.pi*Real.exp (4*u) ≤ (2:ℝ)^s) →
    (A.1.asQInterval D).ContainsReal (Real.exp u) ∧
    (A.2.1.asQInterval D).ContainsReal (Real.pi*Real.exp (4*u)) ∧
    (A.2.2.asQInterval D).ContainsReal (Real.exp (-(Real.pi*Real.exp (4*u)))) := by
  dsimp only [witnessNativeMeshThetaInputs]
  intro H
  have hD : 0 < (2:ℤ)^p := by positivity
  have he := witnessUniformExpGrid_containsReal hD ht hh N j hj
  have hx := witnessNativeMeshThetaX_containsReal _ hD hπ he
  exact ⟨he,hx,witnessNativeNegativeExp_containsReal hn (by positivity) hx H⟩

#print axioms witnessNativeMeshThetaInputs_containsReal

end Nuttall
