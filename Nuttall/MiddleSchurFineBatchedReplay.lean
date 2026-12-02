import Nuttall.MiddleSchurFineRankData

namespace Nuttall

open ScalarNormParameters (D)
open ScalarRankBlock (logScale)

def schurFineLowerCheckBatched (Q l K p q N : ℕ) (lo hi out : ℚ) : Bool :=
  (decide (2 ≤ q ∧ 0 < N ∧ 2*q*l ≤ N ∧
    out ≤ lo-5*(hi-lo)/(8*(q:ℚ)^2-10))) &&
  schurNodeExtremaCheckBatched Q l K p N lo hi

theorem schurFineLowerCheckBatched_eq (Q l K p q N : ℕ) (lo hi out : ℚ) :
    schurFineLowerCheckBatched Q l K p q N lo hi out = schurFineLowerCheck Q l K p q N lo hi out := by
  simp only [schurFineLowerCheckBatched,schurFineLowerCheck,schurNodeExtremaCheckBatched_eq]

def SchurFineCellData.checkBatched (c : SchurFineCellData) (R S l K p rate : ℕ)
    (t : Array SchurBinUnits) : Bool :=
  let Q : ℕ := 2^46
  let N := 2*rate*l
  (schurFineWindowCheck logScale K p c.logLo c.logHi &&
  schurFineLowerCheckBatched Q l K p rate N
    ((c.sampleLo:ℚ)/D) ((c.sampleHi:ℚ)/D) ((c.signedLower:ℚ)/D)) &&
  schurWindowCheckWithLower R S K c.logLo c.logHi t (some c.signedLower)

def SchurFineCellData.mixedCheckBatched (c : SchurFineCellData) (R S l K p rate : ℕ)
    (t : Array SchurBinUnits) : Bool :=
  (schurFineWindowCheck logScale K p c.logLo c.logHi &&
    schurCoarseWindowCheck R S K c.logLo c.logHi t) ||
  c.checkBatched R S l K p rate t

theorem SchurFineCellData.mixedCheckBatched_eq (c : SchurFineCellData) (R S l K p rate : ℕ)
    (t : Array SchurBinUnits) :
    c.mixedCheckBatched R S l K p rate t = c.mixedCheck R S l K p rate t := by
  simp only [SchurFineCellData.mixedCheckBatched,SchurFineCellData.mixedCheck,
    SchurFineCellData.checkBatched,SchurFineCellData.check,schurFineLowerCheckBatched_eq]

def MiddleSchurFineRankData.checkBatched (d : MiddleSchurFineRankData) : Bool :=
  let t := schurCoarseCache d.rank
  (decide (16 ≤ d.rank ∧ d.lastIndex ≤ 100) &&
    checkScalarCutoffIndex d.cutoffHundredths d.lastIndex) &&
  (List.range' 2 (d.lastIndex-1)).all fun K =>
    schurCoarseCellCheck d.rank d.rank K t ||
      (List.range 4).all fun p =>
        (d.cell K p).mixedCheckBatched d.rank d.rank (d.rank-1) K p 12 t

theorem MiddleSchurFineRankData.checkBatched_eq (d : MiddleSchurFineRankData) :
    d.checkBatched = d.check := by
  simp only [MiddleSchurFineRankData.checkBatched,MiddleSchurFineRankData.check,
    SchurFineCellData.mixedCheckBatched_eq]

#print axioms MiddleSchurFineRankData.checkBatched_eq

end Nuttall
