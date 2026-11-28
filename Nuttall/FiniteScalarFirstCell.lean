import Nuttall.FiniteScalarLog
import Nuttall.FiniteScalarScore
import Mathlib.Analysis.Real.Pi.Bounds

namespace Nuttall

open scoped BigOperators

private structure FirstScalarEntry where
  log : ℕ
  weight : ℕ
  normBound : ℕ
  deriving Inhabited

/-- The K=97 group of the first scalar row. Fields are the fixed-point
logarithm, the upper weight, and the candidate maximum from the norm table.
The entries correspond to n=2,…,97, in order. -/
private def firstScalarEntries : Array FirstScalarEntry := #[
  ⟨2977044471, 741456, 284428⟩, ⟨4718503850, 605396, 112656⟩,
  ⟨5954088943, 524289, 74982⟩, ⟨6912483198, 468938, 57722⟩,
  ⟨7695548322, 428080, 48987⟩, ⟨8357620451, 396325, 43757⟩,
  ⟨8931133415, 370728, 40291⟩, ⟨9437007701, 349526, 37814⟩,
  ⟨9889527670, 331589, 35939⟩, ⟨10298881775, 316158, 33884⟩,
  ⟨10672592794, 302698, 32317⟩, ⟨11016373606, 290823, 31082⟩,
  ⟨11334664922, 280244, 30115⟩, ⟨11630987049, 270742, 29334⟩,
  ⟨11908177887, 262145, 28707⟩, ⟨12168558655, 254318, 28177⟩,
  ⟨12414052173, 247152, 27748⟩, ⟨12646269120, 240560, 27391⟩,
  ⟨12866572142, 234469, 27092⟩, ⟨13076124301, 228819, 26845⟩,
  ⟨13275926247, 223558, 26636⟩, ⟨13466845114, 218644, 26409⟩,
  ⟨13649637266, 214040, 26210⟩, ⟨13824966397, 209716, 26048⟩,
  ⟨13993418078, 205643, 25919⟩, ⟨14155511552, 201799, 25819⟩,
  ⟨14311709394, 198163, 25744⟩, ⟨14462425465, 194716, 25689⟩,
  ⟨14608031521, 191443, 25657⟩, ⟨14748862738, 188330, 25641⟩,
  ⟨14885222359, 185364, 25645⟩, ⟨15017385626, 182534, 25666⟩,
  ⟨15145603127, 179830, 25702⟩, ⟨15270103649, 177242, 25750⟩,
  ⟨15391096645, 174763, 25810⟩, ⟨15508774343, 172385, 25885⟩,
  ⟨15623313592, 170102, 25968⟩, ⟨15734877457, 167907, 26067⟩,
  ⟨15843616614, 165795, 26172⟩, ⟨15949670577, 163761, 26287⟩,
  ⟨16053168773, 161799, 26417⟩, ⟨16154231490, 159907, 26556⟩,
  ⟨16252970719, 158079, 26707⟩, ⟨16349490900, 156313, 26865⟩,
  ⟨16443889586, 154605, 27038⟩, ⟨16536258034, 152951, 27216⟩,
  ⟨16626681738, 151349, 27410⟩, ⟨16715240902, 149797, 27605⟩,
  ⟨16802010869, 148292, 27818⟩, ⟨16887062506, 146831, 28044⟩,
  ⟨16970462549, 145412, 28275⟩, ⟨17052273924, 144033, 28520⟩,
  ⟨17132556024, 142694, 28744⟩, ⟨17211364974, 141390, 28938⟩,
  ⟨17288753866, 140122, 29171⟩, ⟨17364772971, 138888, 29396⟩,
  ⟨17439469937, 137685, 29663⟩, ⟨17512889969, 136513, 29934⟩,
  ⟨17585075993, 135371, 30230⟩, ⟨17656068804, 134257, 30553⟩,
  ⟨17725907209, 133170, 30903⟩, ⟨17794628152, 132109, 31257⟩,
  ⟨17862266830, 131073, 31640⟩, ⟨17928856805, 130060, 32053⟩,
  ⟨17994430098, 129071, 32502⟩, ⟨18059017290, 128104, 32952⟩,
  ⟨18122647598, 127159, 33433⟩, ⟨18185348965, 126234, 33996⟩,
  ⟨18247148121, 125329, 34518⟩, ⟨18308070665, 124444, 35128⟩,
  ⟨18368141117, 123576, 35791⟩, ⟨18427382984, 122727, 36453⟩,
  ⟨18485818815, 121895, 37171⟩, ⟨18543470248, 121080, 37953⟩,
  ⟨18600358064, 120280, 38806⟩, ⟨18656502227, 119497, 39741⟩,
  ⟨18711921928, 118728, 40677⟩, ⟨18766635627, 117975, 41803⟩,
  ⟨18820661086, 117235, 42945⟩, ⟨18874015403, 116509, 44209⟩,
  ⟨18926715049, 115796, 45618⟩, ⟨18978775896, 115097, 47202⟩,
  ⟨19030213245, 114410, 48996⟩, ⟨19081041854, 113735, 50847⟩,
  ⟨19131275962, 113071, 53189⟩, ⟨19180929316, 112420, 55666⟩,
  ⟨19230015191, 111779, 58572⟩, ⟨19278546411, 111149, 62041⟩,
  ⟨19326535372, 110530, 66279⟩, ⟨19373994057, 109921, 71609⟩,
  ⟨19420934057, 109322, 78588⟩, ⟨19467366588, 108733, 88269⟩,
  ⟨19513302505, 108153, 101154⟩, ⟨19558752319, 107582, 125730⟩,
  ⟨19603726209, 107020, 268738⟩, ⟨19648234041, 106467, 1048595⟩
]

private def firstScalarEntry (n : ℕ) : FirstScalarEntry :=
  firstScalarEntries[n-2]?.getD default

def firstScalarLog (n : ℕ) : ℕ := (firstScalarEntry n).log

private def firstScalarWeight (n : ℕ) : ℕ := (firstScalarEntry n).weight

def firstScalarNormBound (n : ℕ) : ℕ := (firstScalarEntry n).normBound

private def firstScalarNextLog : ℕ := 19692285374

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem firstScalarInputs_checked :
    ∀ i : Fin 96, checkScalarLogBin (2^32) (i.val+2) (firstScalarLog (i.val+2)) = true ∧
      (2^20:ℕ)^2 ≤ (i.val+2) * firstScalarWeight (i.val+2)^2 := by decide +kernel

theorem firstScalarLog_bounds {n : ℕ} (hn : 2 ≤ n) (hK : n ≤ 97) :
    (firstScalarLog n:ℝ) ≤ (2^32:ℝ)*Real.log n ∧
      (2^32:ℝ)*Real.log n ≤ (firstScalarLog n:ℝ)+1 := by
  let i : Fin 96 := ⟨n-2, by omega⟩
  have he : i.val+2 = n := by dsimp [i]; omega
  have h := (firstScalarInputs_checked i).1
  rw [he] at h
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using scalarLogBin_bounds h

private theorem firstScalarWeight_bound {n : ℕ} (hn : 2 ≤ n) (hK : n ≤ 97) :
    1/Real.sqrt (n:ℝ) ≤ (firstScalarWeight n:ℝ)/(2^20:ℝ) := by
  let i : Fin 96 := ⟨n-2, by omega⟩
  have he : i.val+2 = n := by dsimp [i]; omega
  have h := (firstScalarInputs_checked i).2
  rw [he] at h
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using
    scalarWeight_sound (D := 2^20) (by decide) (by omega : 0 < n) h

/-- The exact archived score for the first row's largest-scoring cell. -/
theorem firstScalarCell_score :
    scalarNormScore (2^20) 57542 97 firstScalarWeight firstScalarNormBound = 1037025 := by
  decide +kernel

def firstScalarBinLo (n : ℕ) : ℕ :=
  4096*firstScalarLog n/(firstScalarNextLog+1)

def firstScalarBinHi (n : ℕ) : ℕ :=
  min 4096 (4096*(firstScalarLog n+1)/firstScalarLog 97)

/-- The integers used to choose the interval of norm-table entries in the
first row's K=97 cell contain the actual geometric bin. -/
theorem firstScalarCell_lookup_bounds {u : ℝ} (hu : 0 < u) (hK : lastActiveTheta u = 97)
    {n : ℕ} (hn : 2 ≤ n) (hn' : n ≤ 97) :
    let bin := ⌊(4096:ℝ)*(thetaKnot n/u)⌋₊
    firstScalarBinLo n ≤ bin ∧ bin ≤ firstScalarBinHi n := by
  have hN := firstScalarLog_bounds hn hn'
  have hF := firstScalarLog_bounds (n := 97) (by decide) le_rfl
  have hL := scalarLogBin_bounds (J := 2^32) (n := 98) (L := firstScalarNextLog)
    (by decide +kernel)
  refine scalarLookupBin_bounds (J := 2^32) (first := 97) (last := 97)
    (by decide) (by decide) hu (by decide) hK.ge hK.le (by omega) (by omega)
    (by decide) ?_ ?_ ?_ ?_
  · simpa only [Nat.cast_pow, Nat.cast_ofNat] using hN.1
  · simpa only [Nat.cast_pow, Nat.cast_ofNat] using hN.2
  · simpa only [Nat.cast_pow, Nat.cast_ofNat] using hF.1
  · simpa only [Nat.cast_ofNat, Nat.cast_pow, show (97:ℝ)+1 = 98 by norm_num] using hL.2

/-- The cutoff of the first row lies strictly before knot 98, and a
point with K=97 lies strictly after knot 97. -/
theorem firstScalarCell_off_knots {u : ℝ} (hub : u ≤ 229/100)
    (hK : lastActiveTheta u = 97) (n : ℕ) (hn : 0 < n) : u ≠ thetaKnot n := by
  have h97 : Real.log 97 < 2*u := (scalarIndexWindow (first := 97) (last := 97)
    (by decide) hK.ge hK.le).1
  have h98 := (scalarLogBin_bounds (J := 2^32) (n := 98) (L := firstScalarNextLog)
    (by decide +kernel)).1
  have hcut : (2:ℝ)*(229/100) < Real.log 98 := by
    have hscaled : (2:ℝ)^32*(2*(229/100)) < (firstScalarNextLog:ℝ) := by
      norm_num [firstScalarNextLog]
    have h := hscaled.trans_le (by simpa only [Nat.cast_pow,Nat.cast_ofNat] using h98)
    exact (mul_lt_mul_iff_right₀ (by positivity : 0 < (2:ℝ)^32)).1 (by simpa only [mul_comm] using h)
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  unfold thetaKnot
  by_cases h : n ≤ 97
  · have hlog := Real.log_le_log hn' (by exact_mod_cast h : (n:ℝ) ≤ 97)
    intro he
    linarith only [he,hlog,h97]
  · have hlog := Real.log_le_log (by norm_num : (0:ℝ) < 98)
      (by exact_mod_cast Nat.succ_le_of_lt (Nat.lt_of_not_ge h) : (98:ℝ) ≤ n)
    intro he
    linarith only [he,hlog,hcut,hub]

theorem firstScalarCell_firstTerm_bound :
    (229/100:ℝ)*(1/1450+Real.sqrt (Real.pi/1450)/2) ≤ (57542:ℝ)/(2^20:ℝ) := by
  let R : ℝ := 2*((57542:ℝ)/(2^20:ℝ)/(229/100)-1/1450)
  have hR : 0 ≤ R := by norm_num [R]
  have hs : Real.sqrt (Real.pi/1450) ≤ R := by
    refine (Real.sqrt_le_iff).2 ⟨hR, ?_⟩
    exact (div_le_div_of_nonneg_right Real.pi_lt_d6.le (by norm_num)).trans (by norm_num [R])
  dsimp [R] at hs
  linarith only [hs]

/-- The first row's K=97 cell reaches a strict central bound once the
matrix norms have been bounded by their proposed table entries. -/
theorem firstScalarCell_margin_of_normBounds {e : ℝ} {norm : ℕ → ℝ}
    (he : e ≤ (229/100:ℝ)*(1/1450+Real.sqrt (Real.pi/1450)/2))
    (hn : ∀ n ∈ Finset.Icc 2 97, 0 ≤ norm n ∧ norm n ≤ (firstScalarNormBound n:ℝ)/(2^20:ℝ)) :
    e + (∑ n ∈ Finset.Icc (2:ℕ) 97, 1/Real.sqrt (n:ℝ) * norm n) < 1 := by
  apply scalarNormScore_lt_one (D := 2^20) (E := 57542) (K := 97) (last := 97)
    (weights := firstScalarWeight) (norms := firstScalarNormBound) (by decide) le_rfl
  · simpa only [Nat.cast_pow, Nat.cast_ofNat] using he.trans firstScalarCell_firstTerm_bound
  · intro n h
    have h' := Finset.mem_Icc.mp h
    refine ⟨by positivity, ?_⟩
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using firstScalarWeight_bound h'.1 h'.2
  · simpa only [Nat.cast_pow, Nat.cast_ofNat] using hn
  · rw [firstScalarCell_score]
    decide

#print axioms firstScalarCell_score
#print axioms firstScalarCell_lookup_bounds
#print axioms firstScalarCell_margin_of_normBounds

end Nuttall
