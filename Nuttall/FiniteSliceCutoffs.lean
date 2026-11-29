import Nuttall.FiniteRankBlockCover
import Nuttall.FiniteScalarLog
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

namespace Nuttall

/-- The upper rank, the cutoff in hundredths, and a rational upper
bound for log of the cutoff in units of 10⁻⁷. -/
structure FiniteSliceCutoff where
  firstRank : ℕ
  lastRank : ℕ
  cutoffHundredths : ℕ
  logUpper : ℕ

noncomputable def FiniteSliceCutoff.cutoff (row : FiniteSliceCutoff) : ℝ :=
  (row.cutoffHundredths:ℝ)/100

/-- Check the two scalar conditions of §4.3 by rational lower bounds
for exponentials, a rational lower bound for π, and a dyadic bound for
the logarithm of the prefactor. -/
def checkFiniteSliceCutoff (row : FiniteSliceCutoff) : Bool :=
  let S := row.lastRank
  let b := (row.cutoffHundredths:ℚ)/100
  let c := (row.logUpper:ℚ)/10^7
  let E := (scalarExpLower (2*b))^2
  let P := (3141592/1000000:ℚ)
  decide (1 ≤ b ∧ b ≤ (S:ℚ) ∧ 2*b ≤ 16 ∧ c ≤ 16) &&
    decide (b ≤ scalarExpLower c ∧ 4 ≤ E) &&
    decide (6*(S:ℚ)+4 < 4*P*E) &&
    decide ((7+3*((S.log2:ℚ)+1))*(7/10:ℚ)+(4*(S:ℚ)+2)*b+2*(S:ℚ)*c+9*(S:ℚ) <
      P*(E-4))

private theorem finiteSliceCutoff_log_prefactor {S : ℕ} {b : ℝ} (hb : 1 ≤ b)
    (hbS : b ≤ (S:ℝ)) :
    Real.log (24*(S:ℝ)^2*(2*(S:ℝ)+b)) ≤
      (7+3*((S.log2:ℝ)+1))*(7/10:ℝ) := by
  let d := S.log2+1
  have hS : (S:ℝ) ≤ (2:ℝ)^d := by
    exact_mod_cast (Nat.lt_log2_self (n := S)).le
  have hprod : 24*(S:ℝ)^2*(2*(S:ℝ)+b) ≤ (2:ℝ)^(7+3*d) := by
    calc
      _ ≤ 24*(S:ℝ)^2*(3*(S:ℝ)) := by gcongr; linarith
      _ = 72*(S:ℝ)^3 := by ring
      _ ≤ 128*((2:ℝ)^d)^3 := by gcongr; norm_num
      _ = (2:ℝ)^7*((2:ℝ)^d)^3 := by norm_num
      _ = _ := by rw [← pow_mul (2:ℝ) d 3, ← pow_add, Nat.mul_comm d 3]
  have harg : 0 < 24*(S:ℝ)^2*(2*(S:ℝ)+b) := by
    have hS' : (0:ℝ) < S := by linarith
    positivity
  refine (Real.log_le_log harg hprod).trans ?_
  rw [Real.log_pow]
  have hcast : ((7+3*d:ℕ):ℝ) = 7+3*((S.log2:ℝ)+1) := by norm_num [d]
  rw [hcast]
  have hlog : Real.log 2 ≤ (7/10:ℝ) := Real.log_two_lt_d9.le.trans (by norm_num)
  exact mul_le_mul_of_nonneg_left hlog (by positivity)

theorem finiteSliceCutoff_sound {row : FiniteSliceCutoff}
    (h : checkFiniteSliceCutoff row = true) :
    let S := row.lastRank
    let b := row.cutoff
    1 ≤ b ∧ 6*(S:ℝ)+4 < 4*Real.pi*Real.exp (4*b) ∧
      Real.log (24*(S:ℝ)^2*(2*(S:ℝ)+b))+(4*(S:ℝ)+2)*b+
        2*(S:ℝ)*Real.log b+9*(S:ℝ)-Real.pi*(Real.exp (4*b)-4) < 0 := by
  let S := row.lastRank
  let bq := (row.cutoffHundredths:ℚ)/100
  let cq := (row.logUpper:ℚ)/10^7
  let Eq := (scalarExpLower (2*bq))^2
  let Pq := (3141592/1000000:ℚ)
  let b := row.cutoff
  have hbq : (bq:ℝ) = b := by simp [bq, b, FiniteSliceCutoff.cutoff]
  simp only [checkFiniteSliceCutoff, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hb₁,hbS,hb₁₆,hc₁₆⟩,hlog,hE₄⟩,hslope⟩,hscore⟩ := h
  have h₁ : 1 ≤ b := by rw [← hbq]; exact_mod_cast hb₁
  have hS : b ≤ (S:ℝ) := by rw [← hbq]; exact_mod_cast hbS
  have hc : 0 ≤ cq := by positivity
  have hb₀ : 0 < b := by linarith
  have hlog' : Real.log b ≤ (cq:ℝ) := by
    have hL := (scalarExp_bounds hc hc₁₆).1
    apply (Real.log_le_iff_le_exp hb₀).2
    rw [← hbq]
    exact (by exact_mod_cast hlog : (bq:ℝ) ≤ (scalarExpLower cq:ℝ)).trans hL
  have hE₄' : 4 ≤ (Eq:ℝ) := by exact_mod_cast hE₄
  have hE : (Eq:ℝ) ≤ Real.exp (4*b) := by
    have hbq₁ : 1 ≤ bq := hb₁
    have he := (scalarExp_bounds (q := 2*bq) (by linarith only [hbq₁]) hb₁₆).1
    have hcast : (((2*bq:ℚ):ℝ)) = 2*b := by push_cast; rw [hbq]
    rw [hcast] at he
    have hnonneg : 0 ≤ (scalarExpLower (2*bq):ℝ) := by unfold scalarExpLower; push_cast; positivity
    calc
      _ = (scalarExpLower (2*bq):ℝ)^2 := Rat.cast_pow _ _
      _ ≤ Real.exp (2*b)^2 := pow_le_pow_left₀ hnonneg he _
      _ = _ := by rw [pow_two, ← Real.exp_add]; congr 1; ring
  have hP : (Pq:ℝ) ≤ Real.pi := by
    have hpi := Real.pi_gt_d6.le
    norm_num [Pq] at hpi ⊢
    exact hpi
  have hP₀ : 0 ≤ (Pq:ℝ) := by positivity
  have hslope' : 6*(S:ℝ)+4 < 4*(Pq:ℝ)*(Eq:ℝ) := by exact_mod_cast hslope
  have hscore' : (7+3*((S.log2:ℝ)+1))*(7/10:ℝ)+(4*(S:ℝ)+2)*b+
      2*(S:ℝ)*(cq:ℝ)+9*(S:ℝ) < (Pq:ℝ)*((Eq:ℝ)-4) := by
    have hq : (7+3*((S.log2:ℚ)+1))*(7/10:ℚ)+(4*(S:ℚ)+2)*bq+
        2*(S:ℚ)*cq+9*(S:ℚ) < Pq*(Eq-4) := hscore
    have hcast := (Rat.cast_lt (K := ℝ)).mpr hq
    push_cast at hcast
    rwa [hbq] at hcast
  refine ⟨h₁, hslope'.trans_le ?_, ?_⟩
  · gcongr
  have hleft := finiteSliceCutoff_log_prefactor h₁ hS
  have hright : (Pq:ℝ)*((Eq:ℝ)-4) ≤ Real.pi*(Real.exp (4*b)-4) := by gcongr
  have hmul := mul_le_mul_of_nonneg_left hlog' (show 0 ≤ 2*(S:ℝ) by positivity)
  change Real.log (24*(S:ℝ)^2*(2*(S:ℝ)+b))+(4*(S:ℝ)+2)*b+
    2*(S:ℝ)*Real.log b+9*(S:ℝ)-Real.pi*(Real.exp (4*b)-4) < 0
  exact sub_neg.mpr (((add_le_add (add_le_add (add_le_add hleft le_rfl) hmul) le_rfl).trans_lt
    hscore').trans_le hright)

/-- The checked logarithmic inequality controls the outer prefactor
uniformly at every theta scale X at least π. -/
theorem finiteTail_prefactor_lt {S : ℕ} (hS : 0 < S) {b X : ℝ} (hb : 1 ≤ b)
    (hX : Real.pi ≤ X)
    (hcut : Real.log (24*(S:ℝ)^2*(2*(S:ℝ)+b))+(4*(S:ℝ)+2)*b+
      2*(S:ℝ)*Real.log b+9*(S:ℝ)-Real.pi*(Real.exp (4*b)-4) < 0) :
    (24*(S:ℝ)^2*(2*(S:ℝ)+b))*b^(2*S)*
      Real.exp ((4*(S:ℝ)+2)*b-X*Real.exp (4*b)) <
      Real.exp (-9*(S:ℝ)-4*X) := by
  let A := 24*(S:ℝ)^2*(2*(S:ℝ)+b)
  have hS' : (0:ℝ) < S := Nat.cast_pos.mpr hS
  have hb' : 0 < b := by linarith
  have hA : 0 < A := by dsimp [A]; positivity
  have hE : 4 ≤ Real.exp (4*b) := by linarith only [Real.add_one_le_exp (4*b),hb]
  have hπ := mul_le_mul_of_nonneg_right hX (sub_nonneg.mpr hE)
  have hcut' : Real.log A+(4*(S:ℝ)+2)*b+
      2*(S:ℝ)*Real.log b+9*(S:ℝ)-Real.pi*(Real.exp (4*b)-4) < 0 := hcut
  have hlog : Real.log A + ((2*S:ℕ):ℝ)*Real.log b +
      ((4*(S:ℝ)+2)*b-X*Real.exp (4*b)) < -9*(S:ℝ)-4*X := by
    push_cast
    linarith only [hcut', hπ]
  have hbpow : Real.exp (((2*S:ℕ):ℝ)*Real.log b) = b^(2*S) := by
    rw [Real.exp_nat_mul, Real.exp_log hb']
  calc
    _ = Real.exp (Real.log A + ((2*S:ℕ):ℝ)*Real.log b +
        ((4*(S:ℝ)+2)*b-X*Real.exp (4*b))) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_log hA, hbpow]
    _ < _ := Real.exp_lt_exp.2 hlog

/-- Cutoffs for all 116 intermediate rank blocks, in the order of the
preprint's rank cover. Each row is checked below using exact rationals. -/
def preprintFiniteSliceCutoffs : List FiniteSliceCutoff := [
  ⟨1450, 1454, 229, 8285520⟩,
  ⟨1455, 1459, 229, 8285520⟩,
  ⟨1460, 1464, 229, 8285520⟩,
  ⟨1465, 1469, 229, 8285520⟩,
  ⟨1470, 1474, 229, 8285520⟩,
  ⟨1475, 1479, 229, 8285520⟩,
  ⟨1480, 1484, 229, 8285520⟩,
  ⟨1485, 1489, 229, 8285520⟩,
  ⟨1490, 1494, 229, 8285520⟩,
  ⟨1495, 1499, 229, 8285520⟩,
  ⟨1500, 1504, 229, 8285520⟩,
  ⟨1505, 1509, 230, 8329093⟩,
  ⟨1510, 1514, 230, 8329093⟩,
  ⟨1515, 1519, 230, 8329093⟩,
  ⟨1520, 1524, 230, 8329093⟩,
  ⟨1525, 1529, 230, 8329093⟩,
  ⟨1530, 1534, 230, 8329093⟩,
  ⟨1535, 1539, 230, 8329093⟩,
  ⟨1540, 1544, 230, 8329093⟩,
  ⟨1545, 1549, 230, 8329093⟩,
  ⟨1550, 1554, 230, 8329093⟩,
  ⟨1555, 1559, 230, 8329093⟩,
  ⟨1560, 1564, 231, 8372477⟩,
  ⟨1565, 1569, 231, 8372477⟩,
  ⟨1570, 1574, 231, 8372477⟩,
  ⟨1575, 1579, 231, 8372477⟩,
  ⟨1580, 1584, 231, 8372477⟩,
  ⟨1585, 1589, 231, 8372477⟩,
  ⟨1590, 1594, 231, 8372477⟩,
  ⟨1595, 1599, 231, 8372477⟩,
  ⟨1600, 1680, 232, 8415673⟩,
  ⟨1681, 1765, 234, 8501511⟩,
  ⟨1766, 1854, 235, 8544155⟩,
  ⟨1855, 1947, 236, 8586618⟩,
  ⟨1948, 2045, 238, 8671006⟩,
  ⟨2046, 2148, 239, 8712935⟩,
  ⟨2149, 2256, 240, 8754689⟩,
  ⟨2257, 2369, 242, 8837677⟩,
  ⟨2370, 2488, 243, 8878914⟩,
  ⟨2489, 2613, 244, 8919982⟩,
  ⟨2614, 2744, 245, 8960882⟩,
  ⟨2745, 2882, 247, 9042183⟩,
  ⟨2883, 3027, 248, 9082587⟩,
  ⟨3028, 3179, 249, 9122829⟩,
  ⟨3180, 3339, 251, 9202829⟩,
  ⟨3340, 3507, 252, 9242591⟩,
  ⟨3508, 3683, 253, 9282195⟩,
  ⟨3684, 3868, 255, 9360935⟩,
  ⟨3869, 4062, 256, 9400074⟩,
  ⟨4063, 4266, 257, 9439060⟩,
  ⟨4267, 4480, 258, 9477895⟩,
  ⟨4481, 4705, 260, 9555116⟩,
  ⟨4706, 4941, 261, 9593504⟩,
  ⟨4942, 5189, 262, 9631745⟩,
  ⟨5190, 5449, 264, 9707791⟩,
  ⟨5450, 5722, 265, 9745598⟩,
  ⟨5723, 6009, 266, 9783263⟩,
  ⟨6010, 6310, 268, 9858169⟩,
  ⟨6311, 6626, 269, 9895413⟩,
  ⟨6627, 6958, 270, 9932519⟩,
  ⟨6959, 7306, 271, 9969488⟩,
  ⟨7307, 7672, 273, 10043018⟩,
  ⟨7673, 8056, 274, 10079581⟩,
  ⟨8057, 8459, 275, 10116011⟩,
  ⟨8460, 8883, 277, 10188475⟩,
  ⟨8884, 9328, 278, 10224511⟩,
  ⟨9329, 9795, 279, 10260417⟩,
  ⟨9796, 10285, 280, 10296196⟩,
  ⟨10286, 10800, 282, 10367370⟩,
  ⟨10801, 11341, 283, 10402769⟩,
  ⟨11342, 11909, 284, 10438042⟩,
  ⟨11910, 12505, 286, 10508218⟩,
  ⟨12506, 13131, 287, 10543122⟩,
  ⟨13132, 13788, 288, 10577904⟩,
  ⟨13789, 14478, 289, 10612567⟩,
  ⟨14479, 15202, 291, 10681532⟩,
  ⟨15203, 15963, 292, 10715838⟩,
  ⟨15964, 16762, 293, 10750026⟩,
  ⟨16763, 17601, 295, 10818053⟩,
  ⟨17602, 18482, 296, 10851894⟩,
  ⟨18483, 19407, 297, 10885621⟩,
  ⟨19408, 20378, 298, 10919235⟩,
  ⟨20379, 28530, 307, 11216777⟩,
  ⟨28531, 39943, 316, 11505722⟩,
  ⟨39944, 55921, 325, 11786551⟩,
  ⟨55922, 78290, 334, 12059710⟩,
  ⟨78291, 109607, 343, 12325604⟩,
  ⟨109608, 153451, 351, 12556162⟩,
  ⟨153452, 214832, 360, 12809340⟩,
  ⟨214833, 300766, 369, 13056266⟩,
  ⟨300767, 421073, 378, 13297242⟩,
  ⟨421074, 589503, 387, 13532547⟩,
  ⟨589504, 825305, 395, 13737157⟩,
  ⟨825306, 1155428, 404, 13962448⟩,
  ⟨1155429, 1964229, 418, 14303114⟩,
  ⟨1964230, 3339191, 432, 14632556⟩,
  ⟨3339192, 5676626, 446, 14951489⟩,
  ⟨5676627, 9650265, 459, 15238802⟩,
  ⟨9650266, 16405452, 473, 15539254⟩,
  ⟨16405453, 27889270, 487, 15830941⟩,
  ⟨27889271, 47411760, 501, 16114361⟩,
  ⟨47411761, 80599993, 514, 16370532⟩,
  ⟨80599994, 137019989, 528, 16639262⟩,
  ⟨137019990, 232933983, 542, 16900960⟩,
  ⟨232933984, 395987772, 555, 17137981⟩,
  ⟨395987773, 673179214, 569, 17387104⟩,
  ⟨673179215, 1144404665, 583, 17630172⟩,
  ⟨1144404666, 1945487932, 596, 17850706⟩,
  ⟨1945487933, 3307329486, 610, 18082889⟩,
  ⟨3307329487, 5622460127, 624, 18309803⟩,
  ⟨5622460128, 9558182217, 637, 18515996⟩,
  ⟨9558182218, 16248909770, 651, 18733396⟩,
  ⟨16248909771, 27623146610, 665, 18946170⟩,
  ⟨27623146611, 46959349238, 678, 19139773⟩,
  ⟨46959349239, 79830893706, 692, 19344159⟩,
  ⟨79830893707, 99999999999, 698, 19430491⟩
]

theorem preprintFiniteSliceCutoffs_ranks :
    preprintFiniteSliceCutoffs.map (fun row => (row.firstRank, row.lastRank)) =
      preprintRankBlocks := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem preprintFiniteSliceCutoffs_checked :
    preprintFiniteSliceCutoffs.all checkFiniteSliceCutoff = true := by decide +kernel

theorem preprintFiniteSliceCutoff_checked {row : FiniteSliceCutoff}
    (hrow : row ∈ preprintFiniteSliceCutoffs) : checkFiniteSliceCutoff row = true :=
  List.all_eq_true.mp preprintFiniteSliceCutoffs_checked row hrow

/-- Every rank in the intermediate range is covered by an archived
cutoff whose two numeric tests have been checked. -/
theorem exists_preprintFiniteSliceCutoff {r : ℕ} (hlo : 1450 ≤ r) (hhi : r < 10^11) :
    ∃ row ∈ preprintFiniteSliceCutoffs,
      row.firstRank ≤ r ∧ r ≤ row.lastRank ∧ checkFiniteSliceCutoff row = true := by
  obtain ⟨p, hp, hp₁, hp₂⟩ := preprintRankBlocks_cover hlo hhi
  rw [← preprintFiniteSliceCutoffs_ranks] at hp
  obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hp
  exact ⟨row, hrow, hp₁, hp₂, preprintFiniteSliceCutoff_checked hrow⟩

#print axioms finiteSliceCutoff_sound
#print axioms finiteTail_prefactor_lt
#print axioms exists_preprintFiniteSliceCutoff

end Nuttall
