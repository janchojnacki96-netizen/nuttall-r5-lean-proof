import Nuttall.FourierRoundedRadixTwo

namespace Nuttall

private def gridZero : FourierGridPair := ⟨0,0⟩

/-- Cache the root powers one time rather than repeating j rounded
multiplications when evaluating the j-th butterfly. -/
def fourierGridPowerPrefix (d : ℤ) (w : FourierGridPair) : ℕ → Array FourierGridPair
  | 0 => #[⟨d,0⟩]
  | n+1 =>
      let a := fourierGridPowerPrefix d w n
      a.push ((a[n]?.getD gridZero).roundedProduct d w)

private theorem fourierGridPowerPrefix_size (d : ℤ) (w : FourierGridPair) (n : ℕ) :
    (fourierGridPowerPrefix d w n).size = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [fourierGridPowerPrefix,Array.size_push,ih]

theorem fourierGridPowerPrefix_get (d : ℤ) (w : FourierGridPair) (n j : ℕ)
    (hj : j ≤ n) :
    (fourierGridPowerPrefix d w n)[j]?.getD gridZero = FourierGridPair.powers d w j := by
  induction n generalizing j with
  | zero =>
    have H : j=0 := by omega
    subst j
    rfl
  | succ n ih =>
    by_cases H : j=n+1
    · subst j
      simp only [fourierGridPowerPrefix,Array.getElem?_push,fourierGridPowerPrefix_size,
        ite_true,Option.getD_some,FourierGridPair.powers,ih n le_rfl]
    · have hJ : j≤n := by omega
      simp only [fourierGridPowerPrefix,Array.getElem?_push,fourierGridPowerPrefix_size,if_neg H]
      exact ih j hJ

/-- The executable variant computes both half transforms once,
then reads their entries in all output butterflies. This is the same
rounded computation as the scalar specification, without quadratic
recomputation of whole lower layers. -/
def roundedRadixVector (d : ℤ) (root : ℕ → FourierGridPair) :
    ℕ → (ℕ → FourierGridPair) → Array FourierGridPair
  | 0, a => #[a 0]
  | h+1, a =>
    let n := 2^h
    let x := roundedRadixVector d root h (fun k => a (2*k))
    let y := roundedRadixVector d root h (fun k => a (2*k+1))
    let w := fourierGridPowerPrefix d (root (h+1)) (n-1)
    Array.ofFn fun j : Fin (2^(h+1)) =>
      let j₀ := j.val % n
      let x₀ := x[j₀]?.getD gridZero
      let y₀ := y[j₀]?.getD gridZero
      let v := (w[j₀]?.getD gridZero).roundedProduct d y₀
      if j.val<n then x₀.add v else x₀.sub v

theorem roundedRadixVector_get (d : ℤ) (root : ℕ → FourierGridPair)
    (h j : ℕ) (a : ℕ → FourierGridPair) (hj : j < 2^h) :
    (roundedRadixVector d root h a)[j]?.getD gridZero = roundedRadixDFT d root h a j := by
  induction h generalizing j a with
  | zero =>
    have hJ : j=0 := by simpa using hj
    subst j
    rfl
  | succ h ih =>
    have hn : 0 < (2:ℕ)^h := by positivity
    have hJ := Nat.mod_lt j hn
    have hJ' : j % 2^h ≤ 2^h-1 := by omega
    have hx := ih (j % 2^h) (fun k => a (2*k)) hJ
    have hy := ih (j % 2^h) (fun k => a (2*k+1)) hJ
    have hw := fourierGridPowerPrefix_get d (root (h+1)) (2^h-1) (j % 2^h) hJ'
    simp only [roundedRadixVector,Array.getElem?_ofFn,dite_eq_left hj,Option.getD_some,
      hx,hy,hw,roundedRadixDFT]

#print axioms fourierGridPowerPrefix_get
#print axioms roundedRadixVector_get

end Nuttall
