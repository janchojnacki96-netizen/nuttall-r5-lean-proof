import Nuttall.WitnessNativeMassMeshReplaySlices

namespace Nuttall

open W5

/-- A checked slice on the full exponential mesh is enough for the
actual theta inequalities at those indices, without checking its tail. -/
theorem witnessNativeMassMeshReplaySlice_sound
    {p n s N start count : ℕ} (hn : 1 ≤ n) {d e : ℤ} (hd : 0 < d)
    {t h a : ℝ} (ht : 0 ≤ t) (hh : 0 ≤ h)
    {πI init δ : FixedIntInterval} {step : QInterval}
    (hπ : (πI.asQInterval ((2:ℤ)^p)).ContainsReal Real.pi)
    (hinit : (init.asQInterval ((2:ℤ)^p)).ContainsReal (Real.exp t))
    (hstep : (δ.asQInterval ((2:ℤ)^p)).ContainsReal (Real.exp h))
    (ha : step.ContainsReal a) (terms : ℕ → ℕ) (mass : ℕ → ℤ)
    (H : witnessNativeMassMeshReplaySlice p n s N d e πI init δ step terms mass start count = true) :
    ∀ j : ℕ, j < N → start ≤ j → j < start+count →
      |(mass j:ℝ)/(d:ℝ)-a*W5.Phi (t+(j:ℝ)*h)| ≤ (e:ℝ)/(d:ℝ) := by
  intro j hj hstart hcount
  let D : ℤ := (2:ℤ)^p
  let u := t+(j:ℝ)*h
  let A := witnessNativeMeshThetaInputs p n s N j πI init δ
  let x := A.2.1
  let q := A.2.2
  let B := witnessNativeMassInterval p (terms j) step (A.1.asQInterval D) x q
  have hjmem : j ∈ List.range' start count := by
    apply List.mem_range'.2
    exact ⟨j-start,by omega,by omega⟩
  have H' := List.all_eq_true.mp H j hjmem
  simp only [witnessNativeNegativeExpPrepared_eq] at H'
  change ((decide ((p:ℤ)*D ≤ x.lo ∨ x.hi ≤ D*(2:ℤ)^s) &&
    witnessNativeThetaLogCut D p (terms j) x) &&
    witnessGridIntervalCheck d (mass j) e B) = true at H'
  simp only [Bool.and_eq_true,decide_eq_true_eq] at H'
  obtain ⟨⟨hbranch,hcut⟩,hcheck⟩ := H'
  have hD : 0 < D := by dsimp [D]; positivity
  have hDr : 0 < (D:ℝ) := by exact_mod_cast hD
  have he : (A.1.asQInterval D).ContainsReal (Real.exp u) :=
    witnessUniformExpGrid_containsReal hD hinit hstep N j hj.le
  have hx : (x.asQInterval D).ContainsReal (Real.pi*Real.exp (4*u)) :=
    witnessNativeMeshThetaX_containsReal D hD hπ he
  have hrange (hnot : ¬ (p:ℤ)*D ≤ x.lo) : Real.pi*Real.exp (4*u) ≤ (2:ℝ)^s := by
    have Hhi : x.hi ≤ D*(2:ℤ)^s := hbranch.resolve_left hnot
    have HC : (x.hi:ℝ) ≤ (D:ℝ)*(2:ℝ)^s := by exact_mod_cast Hhi
    have Hx : Real.pi*Real.exp (4*u) ≤ (x.hi:ℝ)/(D:ℝ) := by
      simpa only [FixedIntInterval.asQInterval,Rat.cast_div,Rat.cast_intCast] using hx.2
    exact Hx.trans ((div_le_iff₀ hDr).2 (by simpa only [mul_comm] using HC))
  have hs := witnessNativeMeshThetaInputs_containsReal hn hj.le hπ hinit hstep hrange
  have hu : 0 ≤ u := by dsimp [u]; positivity
  exact witnessNativeMassWithLogCut hd hu ha he hx hs.2.2 hcut hcheck

#print axioms witnessNativeMassMeshReplaySlice_sound

end Nuttall
