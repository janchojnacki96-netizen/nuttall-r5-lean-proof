import Nuttall.WitnessNativeMassMeshReplay

namespace Nuttall

open W5

/-- Hoist the intermediate array out of the scan so the uniform grid
is constructed once, rather than independently for each node. -/
def witnessNativeMassMeshReplayFast (p n s N : ℕ) (d e : ℤ)
    (πI init δ : FixedIntInterval) (step : QInterval)
    (terms : ℕ → ℕ) (mass : ℕ → ℤ) : Bool :=
  let D : ℤ := (2:ℤ)^p
  let grid := witnessUniformExpGrid D init δ N
  (List.range N).all fun j =>
    let eu := grid[j]?.getD init
    let x := witnessNativeMeshThetaX D πI eu
    let q := witnessNativeNegativeExp p n s x
    let B := witnessNativeMassInterval p (terms j) step (eu.asQInterval D) x q
    (decide ((p:ℤ)*D ≤ x.lo ∨ x.hi ≤ D*(2:ℤ)^s) &&
      witnessNativeThetaLogCut D p (terms j) x) &&
      witnessGridIntervalCheck d (mass j) e B

theorem witnessNativeMassMeshReplayFast_eq (p n s N : ℕ) (d e : ℤ)
    (πI init δ : FixedIntInterval) (step : QInterval)
    (terms : ℕ → ℕ) (mass : ℕ → ℤ) :
    witnessNativeMassMeshReplayFast p n s N d e πI init δ step terms mass =
      witnessNativeMassMeshReplay p n s N d e πI init δ step terms mass := rfl

/-- The scan certifies exactly the original node enclosures, not a
different approximation calculated on the hoisted grid. -/
theorem witnessNativeMassMeshReplayFast_sound
    {p n s N : ℕ} (hn : 1 ≤ n) {d e : ℤ} (hd : 0 < d)
    {t h a : ℝ} (ht : 0 ≤ t) (hh : 0 ≤ h)
    {πI init δ : FixedIntInterval} {step : QInterval}
    (hπ : (πI.asQInterval ((2:ℤ)^p)).ContainsReal Real.pi)
    (hinit : (init.asQInterval ((2:ℤ)^p)).ContainsReal (Real.exp t))
    (hstep : (δ.asQInterval ((2:ℤ)^p)).ContainsReal (Real.exp h))
    (ha : step.ContainsReal a) (terms : ℕ → ℕ) (mass : ℕ → ℤ)
    (H : witnessNativeMassMeshReplayFast p n s N d e πI init δ step terms mass = true) :
    ∀ j < N, |(mass j:ℝ)/(d:ℝ)-a*W5.Phi (t+(j:ℝ)*h)| ≤ (e:ℝ)/(d:ℝ) :=
  witnessNativeMassMeshReplay_sound hn hd ht hh hπ hinit hstep ha terms mass
    ((witnessNativeMassMeshReplayFast_eq p n s N d e πI init δ step terms mass).symm.trans H)

#print axioms witnessNativeMassMeshReplayFast_sound

end Nuttall
