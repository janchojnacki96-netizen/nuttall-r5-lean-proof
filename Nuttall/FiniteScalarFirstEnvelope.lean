import Nuttall.FiniteScalarFirstNormData

namespace Nuttall

open FirstScalarNormData

/-- A checked predicate on a half-open integer interval. Keeping the
interval in the proposition lets independent kernel checks be joined. -/
def scalarCheckedInterval (P : ℕ → Prop) [DecidablePred P] (lo hi : ℕ) : Prop :=
  ∀ i ∈ Finset.Ico lo hi, P i

/-- Compute in Boolean arithmetic before recovering the proposition
for individual indices. -/
def scalarCheckInterval (P : ℕ → Prop) [DecidablePred P] (lo hi : ℕ) : Bool :=
  (List.range' lo (hi-lo)).all fun i => decide (P i)

theorem scalarCheckedInterval_of_check {P : ℕ → Prop} [DecidablePred P] {lo hi : ℕ}
    (h : scalarCheckInterval P lo hi = true) : scalarCheckedInterval P lo hi := by
  intro i hi'
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hi'
  have hmem : i ∈ List.range' lo (hi-lo) := by
    rw [List.mem_range']
    omega
  exact of_decide_eq_true (List.all_eq_true.mp h i hmem)

theorem scalarCheckedInterval_append {P : ℕ → Prop} [DecidablePred P] {lo mid hi : ℕ}
    (left : scalarCheckedInterval P lo mid) (right : scalarCheckedInterval P mid hi) :
    scalarCheckedInterval P lo hi := by
  intro i hi
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hi
  by_cases h : i < mid
  · exact left i (Finset.mem_Ico.mpr ⟨hlo, h⟩)
  · exact right i (Finset.mem_Ico.mpr ⟨Nat.le_of_not_gt h, hhi⟩)

/-- Four adjacent norm bins share one integer upper bound. The two
parts of the table are descending and ascending, respectively. -/
private def firstScalarEnvelopeTable : Array ℕ := #[
  284544, 280832, 277248, 273664, 270208, 266752, 263424, 260224, 257024, 253824, 250752, 247808, 244864, 241920, 239104,
  236288, 233600, 230912, 228224, 225664, 223104, 220672, 218112, 215808, 213376, 211072, 208768, 206464, 204160, 201728,
  199424, 197248, 194944, 192768, 190720, 188544, 186496, 184448, 182528, 180480, 178560, 176640, 174848, 173056, 171264,
  169472, 167680, 166016, 164352, 162688, 161024, 159360, 157824, 156288, 154752, 153216, 151808, 150272, 148864, 147456,
  146176, 144768, 143360, 142080, 140800, 139520, 138240, 136960, 135808, 134656, 133376, 132224, 131072, 129920, 128896,
  127744, 126720, 125568, 124544, 123520, 122496, 121472, 120576, 119552, 118656, 117632, 116736, 115840, 114944, 114048,
  113152, 112256, 111488, 110592, 109824, 108928, 108160, 107392, 106496, 105728, 104960, 104320, 103552, 102784, 102016,
  101376, 100608, 99968, 99328, 98560, 97920, 97280, 96640, 96000, 95360, 94720, 94080, 93440, 92928, 92288,
  91776, 91136, 90624, 89984, 89472, 88832, 88320, 87808, 87296, 86784, 86272, 85760, 85248, 84736, 84224,
  83712, 83328, 82816, 82304, 81920, 81408, 80896, 80512, 80000, 79616, 79232, 78720, 78336, 77952, 77440,
  77056, 76672, 76288, 75904, 75392, 74880, 74496, 73984, 73600, 73216, 72704, 72320, 71936, 71424, 71040,
  70656, 70272, 69888, 69504, 69120, 68736, 68352, 67968, 67584, 67200, 66816, 66432, 66176, 65792, 65408,
  65024, 64768, 64384, 64128, 63744, 63488, 63104, 62848, 62464, 62208, 61824, 61568, 61312, 60928, 60672,
  60416, 60160, 59776, 59520, 59264, 59008, 58752, 58496, 58240, 57856, 57600, 57344, 57088, 56832, 56576,
  56448, 56192, 55936, 55680, 55424, 55168, 54912, 54784, 54528, 54272, 54016, 53888, 53632, 53376, 53120,
  52992, 52736, 52480, 52352, 52096, 51968, 51712, 51584, 51328, 51072, 50944, 50688, 50560, 50304, 50176,
  50048, 49792, 49664, 49408, 49280, 49152, 48896, 48768, 48512, 48384, 48256, 48128, 47872, 47744, 47616,
  47360, 47232, 47104, 46976, 46720, 46592, 46464, 46336, 46208, 46080, 45824, 45696, 45568, 45440, 45312,
  45184, 45056, 44928, 44672, 44544, 44416, 44288, 44160, 44032, 43904, 43776, 43648, 43520, 43392, 43264,
  43136, 43008, 42880, 42752, 42624, 42496, 42368, 42240, 42240, 42112, 41984, 41856, 41728, 41600, 41472,
  41344, 41216, 41216, 41088, 40960, 40832, 40704, 40576, 40448, 40448, 40320, 40192, 40064, 39936, 39936,
  39808, 39680, 39552, 39552, 39424, 39296, 39168, 39168, 39040, 38912, 38784, 38784, 38656, 38528, 38528,
  38400, 38272, 38144, 38144, 38016, 37888, 37888, 37760, 37632, 37632, 37504, 37376, 37376, 37248, 37248,
  37120, 36992, 36992, 36864, 36736, 36736, 36608, 36608, 36480, 36352, 36352, 36224, 36224, 36096, 36096,
  35968, 35840, 35712, 35712, 35584, 35456, 35328, 35200, 35200, 35072, 34944, 34816, 34816, 34688, 34560,
  34432, 34432, 34304, 34176, 34048, 34048, 33920, 33792, 33792, 33664, 33536, 33536, 33408, 33280, 33280,
  33152, 33024, 33024, 32896, 32896, 32768, 32640, 32640, 32512, 32512, 32384, 32256, 32256, 32128, 32128,
  32000, 32000, 31872, 31744, 31744, 31616, 31616, 31488, 31488, 31360, 31360, 31232, 31232, 31104, 31104,
  30976, 30976, 30848, 30848, 30720, 30720, 30720, 30592, 30592, 30464, 30464, 30336, 30336, 30208, 30208,
  30208, 30080, 30080, 29952, 29952, 29824, 29824, 29824, 29696, 29696, 29696, 29568, 29568, 29440, 29440,
  29440, 29312, 29312, 29312, 29184, 29184, 29184, 29056, 29056, 28928, 28928, 28928, 28928, 28800, 28800,
  28800, 28672, 28672, 28672, 28544, 28544, 28544, 28416, 28416, 28416, 28288, 28288, 28288, 28288, 28160,
  28160, 28160, 28160, 28032, 28032, 28032, 27904, 27904, 27904, 27904, 27776, 27776, 27776, 27776, 27648,
  27648, 27648, 27648, 27648, 27520, 27520, 27520, 27520, 27392, 27392, 27392, 27392, 27392, 27264, 27264,
  27264, 27264, 27264, 27136, 27136, 27136, 27136, 27136, 27008, 27008, 27008, 27008, 27008, 27008, 26880,
  26880, 26880, 26880, 26880, 26880, 26752, 26752, 26752, 26752, 26752, 26752, 26752, 26624, 26624, 26624,
  26624, 26624, 26496, 26496, 26496, 26496, 26496, 26496, 26368, 26368, 26368, 26368, 26368, 26368, 26240,
  26240, 26240, 26240, 26240, 26240, 26240, 26112, 26112, 26112, 26112, 26112, 26112, 26112, 26112, 25984,
  25984, 25984, 25984, 25984, 25984, 25984, 25984, 25984, 25856, 25856, 25856, 25856, 25856, 25856, 25856,
  25856, 25856, 25856, 25856, 25856, 25856, 25856, 25728, 25728, 25728, 25728, 25728, 25728, 25728, 25728,
  25728, 25728, 25728, 25728, 25728, 25728, 25728, 25728, 25728, 25728, 25728, 25728, 25728, 25728, 25728,
  25728, 25728, 25728, 25728, 25728, 25728, 25728, 25728, 25728, 25728, 25728, 25728, 25728, 25728, 25728,
  25728, 25728, 25728, 25728, 25728, 25728, 25728, 25728, 25856, 25856, 25856, 25856, 25856, 25856, 25856,
  25856, 25856, 25856, 25856, 25856, 25856, 25984, 25984, 25984, 25984, 25984, 25984, 25984, 25984, 25984,
  26112, 26112, 26112, 26112, 26112, 26112, 26112, 26240, 26240, 26240, 26240, 26240, 26240, 26240, 26368,
  26368, 26368, 26368, 26368, 26496, 26496, 26496, 26496, 26496, 26496, 26624, 26624, 26624, 26624, 26752,
  26752, 26752, 26752, 26880, 26880, 26880, 26880, 27008, 27008, 27008, 27008, 27136, 27136, 27136, 27136,
  27264, 27264, 27264, 27392, 27392, 27392, 27520, 27520, 27520, 27648, 27648, 27648, 27776, 27776, 27776,
  27904, 27904, 28032, 28032, 28032, 28160, 28160, 28288, 28288, 28288, 28416, 28416, 28544, 28544, 28672,
  28672, 28800, 28800, 28800, 28928, 28928, 28928, 29056, 29056, 29184, 29184, 29312, 29312, 29440, 29440,
  29568, 29568, 29696, 29696, 29824, 29824, 29952, 29952, 30080, 30208, 30208, 30336, 30336, 30464, 30592,
  30720, 30720, 30848, 30976, 31104, 31104, 31232, 31360, 31488, 31616, 31616, 31744, 31872, 32000, 32128,
  32256, 32384, 32512, 32640, 32768, 32896, 33024, 33280, 33408, 33536, 33664, 33792, 34048, 34176, 34304,
  34560, 34688, 34944, 35072, 35328, 35456, 35712, 35968, 36096, 36352, 36608, 36864, 36992, 37248, 37504,
  37760, 38144, 38400, 38656, 38912, 39296, 39552, 39936, 40192, 40576, 40960, 41344, 41728, 42112, 42496,
  42880, 43392, 43776, 44288, 44800, 45312, 45824, 46336, 46976, 47616, 48256, 48896, 49536, 50304, 51072,
  51968, 52736, 53760, 54656, 55680, 56832, 57984, 59264, 60672, 62080, 63744, 65408, 67328, 69376, 71680,
  74240, 77056, 80384, 83968, 88320, 93440, 99456, 107008, 116608, 129408, 147712, 268800, 360192, 804096, 1048704
]

private def firstScalarEnvelopeBucket (i : ℕ) : ℕ :=
  firstScalarEnvelopeTable[i]?.getD 0

def firstScalarEnvelope (j : ℕ) : ℕ :=
  firstScalarEnvelopeBucket ((j-619)/4)

private def envelopeBinCondition (j : ℕ) : Prop :=
  firstScalarNormTable j ≤ firstScalarEnvelope j

private instance : DecidablePred envelopeBinCondition := fun j =>
  inferInstanceAs (Decidable (firstScalarNormTable j ≤ firstScalarEnvelope j))

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private theorem envelopeBins0 : scalarCheckedInterval envelopeBinCondition 619 683 := by
  apply scalarCheckedInterval_of_check
  decide +kernel

private theorem envelopeBins1 : scalarCheckedInterval envelopeBinCondition 683 747 := by
  apply scalarCheckedInterval_of_check
  decide +kernel

private theorem envelopeBins2 : scalarCheckedInterval envelopeBinCondition 747 811 := by
  apply scalarCheckedInterval_of_check
  decide +kernel

private theorem envelopeBins3 : scalarCheckedInterval envelopeBinCondition 811 875 := by
  apply scalarCheckedInterval_of_check
  decide +kernel

private theorem envelopeBins4 : scalarCheckedInterval envelopeBinCondition 875 939 := by
  apply scalarCheckedInterval_of_check
  decide +kernel

private theorem envelopeBins5 : scalarCheckedInterval envelopeBinCondition 939 1003 := by
  apply scalarCheckedInterval_of_check
  decide +kernel

private theorem envelopeBins6 : scalarCheckedInterval envelopeBinCondition 1003 1067 := by
  apply scalarCheckedInterval_of_check
  decide +kernel

private theorem envelopeBins7 : scalarCheckedInterval envelopeBinCondition 1067 1131 := by
  apply scalarCheckedInterval_of_check
  decide +kernel

private theorem envelopeBins8 : scalarCheckedInterval envelopeBinCondition 1131 1195 := by
  apply scalarCheckedInterval_of_check
  decide +kernel

private theorem envelopeBins9 : scalarCheckedInterval envelopeBinCondition 1195 1259 := by
  apply scalarCheckedInterval_of_check
  decide +kernel

private theorem envelopeBins10 : scalarCheckedInterval envelopeBinCondition 1259 1323 := by
  apply scalarCheckedInterval_of_check
  decide +kernel

private theorem envelopeBins11 : scalarCheckedInterval envelopeBinCondition 1323 1387 := by
  apply scalarCheckedInterval_of_check
  decide +kernel

private theorem envelopeBins12 : scalarCheckedInterval envelopeBinCondition 1387 1451 := by
  apply scalarCheckedInterval_of_check
  decide +kernel

private theorem envelopeBins13 : scalarCheckedInterval envelopeBinCondition 1451 1515 := by
  apply scalarCheckedInterval_of_check
  decide +kernel

private theorem envelopeBins14 : scalarCheckedInterval envelopeBinCondition 1515 1579 := by
  apply scalarCheckedInterval_of_check
  decide +kernel

private theorem envelopeBins15 : scalarCheckedInterval envelopeBinCondition 1579 1643 := by
  apply scalarCheckedInterval_of_check
  decide +kernel

private theorem envelopeBins16 : scalarCheckedInterval envelopeBinCondition 1643 1707 := by
  apply scalarCheckedInterval_of_check
  decide +kernel

private theorem envelopeBins17 : scalarCheckedInterval envelopeBinCondition 1707 1771 := by
  apply scalarCheckedInterval_of_check
  decide +kernel

private theorem envelopeBins18 : scalarCheckedInterval envelopeBinCondition 1771 1835 := by
  apply scalarCheckedInterval_of_check
  decide +kernel

private theorem envelopeBins19 : scalarCheckedInterval envelopeBinCondition 1835 1899 := by
  apply scalarCheckedInterval_of_check
  decide +kernel

private theorem envelopeBins20 : scalarCheckedInterval envelopeBinCondition 1899 1963 := by
  apply scalarCheckedInterval_of_check
  decide +kernel

private theorem envelopeBins21 : scalarCheckedInterval envelopeBinCondition 1963 2027 := by
  apply scalarCheckedInterval_of_check
  decide +kernel

private theorem envelopeBins22 : scalarCheckedInterval envelopeBinCondition 2027 2091 := by
  apply scalarCheckedInterval_of_check
  decide +kernel

private theorem envelopeBins23 : scalarCheckedInterval envelopeBinCondition 2091 2155 := by
  apply scalarCheckedInterval_of_check
  decide +kernel

private theorem envelopeBins24 : scalarCheckedInterval envelopeBinCondition 2155 2219 := by
  apply scalarCheckedInterval_of_check
  decide +kernel

private theorem envelopeBins25 : scalarCheckedInterval envelopeBinCondition 2219 2283 := by
  apply scalarCheckedInterval_of_check
  decide +kernel

private theorem envelopeBins26 : scalarCheckedInterval envelopeBinCondition 2283 2347 := by
  apply scalarCheckedInterval_of_check
  decide +kernel

private theorem envelopeBins27 : scalarCheckedInterval envelopeBinCondition 2347 2411 := by
  apply scalarCheckedInterval_of_check
  decide +kernel

private theorem envelopeBins28 : scalarCheckedInterval envelopeBinCondition 2411 2475 := by
  apply scalarCheckedInterval_of_check
  decide +kernel

private theorem envelopeBins29 : scalarCheckedInterval envelopeBinCondition 2475 2539 := by
  apply scalarCheckedInterval_of_check
  decide +kernel

private theorem envelopeBins30 : scalarCheckedInterval envelopeBinCondition 2539 2603 := by
  apply scalarCheckedInterval_of_check
  decide +kernel

private theorem envelopeBins31 : scalarCheckedInterval envelopeBinCondition 2603 2667 := by
  apply scalarCheckedInterval_of_check
  decide +kernel

private theorem envelopeBins32 : scalarCheckedInterval envelopeBinCondition 2667 2731 := by
  apply scalarCheckedInterval_of_check
  decide +kernel

private theorem envelopeBins33 : scalarCheckedInterval envelopeBinCondition 2731 2795 := by
  apply scalarCheckedInterval_of_check
  decide +kernel

private theorem envelopeBins34 : scalarCheckedInterval envelopeBinCondition 2795 2859 := by
  apply scalarCheckedInterval_of_check
  decide +kernel

private theorem envelopeBins35 : scalarCheckedInterval envelopeBinCondition 2859 2923 := by
  apply scalarCheckedInterval_of_check
  decide +kernel

private theorem envelopeBins36 : scalarCheckedInterval envelopeBinCondition 2923 2987 := by
  apply scalarCheckedInterval_of_check
  decide +kernel

private theorem envelopeBins37 : scalarCheckedInterval envelopeBinCondition 2987 3051 := by
  apply scalarCheckedInterval_of_check
  decide +kernel

private theorem envelopeBins38 : scalarCheckedInterval envelopeBinCondition 3051 3115 := by
  apply scalarCheckedInterval_of_check
  decide +kernel

private theorem envelopeBins39 : scalarCheckedInterval envelopeBinCondition 3115 3179 := by
  apply scalarCheckedInterval_of_check
  decide +kernel

private theorem envelopeBins40 : scalarCheckedInterval envelopeBinCondition 3179 3243 := by
  apply scalarCheckedInterval_of_check
  decide +kernel

private theorem envelopeBins41 : scalarCheckedInterval envelopeBinCondition 3243 3307 := by
  apply scalarCheckedInterval_of_check
  decide +kernel

private theorem envelopeBins42 : scalarCheckedInterval envelopeBinCondition 3307 3371 := by
  apply scalarCheckedInterval_of_check
  decide +kernel

private theorem envelopeBins43 : scalarCheckedInterval envelopeBinCondition 3371 3435 := by
  apply scalarCheckedInterval_of_check
  decide +kernel

private theorem envelopeBins44 : scalarCheckedInterval envelopeBinCondition 3435 3499 := by
  apply scalarCheckedInterval_of_check
  decide +kernel

private theorem envelopeBins45 : scalarCheckedInterval envelopeBinCondition 3499 3563 := by
  apply scalarCheckedInterval_of_check
  decide +kernel

private theorem envelopeBins46 : scalarCheckedInterval envelopeBinCondition 3563 3627 := by
  apply scalarCheckedInterval_of_check
  decide +kernel

private theorem envelopeBins47 : scalarCheckedInterval envelopeBinCondition 3627 3691 := by
  apply scalarCheckedInterval_of_check
  decide +kernel

private theorem envelopeBins48 : scalarCheckedInterval envelopeBinCondition 3691 3755 := by
  apply scalarCheckedInterval_of_check
  decide +kernel

private theorem envelopeBins49 : scalarCheckedInterval envelopeBinCondition 3755 3819 := by
  apply scalarCheckedInterval_of_check
  decide +kernel

private theorem envelopeBins50 : scalarCheckedInterval envelopeBinCondition 3819 3883 := by
  apply scalarCheckedInterval_of_check
  decide +kernel

private theorem envelopeBins51 : scalarCheckedInterval envelopeBinCondition 3883 3947 := by
  apply scalarCheckedInterval_of_check
  decide +kernel

private theorem envelopeBins52 : scalarCheckedInterval envelopeBinCondition 3947 4011 := by
  apply scalarCheckedInterval_of_check
  decide +kernel

private theorem envelopeBins53 : scalarCheckedInterval envelopeBinCondition 4011 4075 := by
  apply scalarCheckedInterval_of_check
  decide +kernel

private theorem envelopeBins54 : scalarCheckedInterval envelopeBinCondition 4075 4096 := by
  apply scalarCheckedInterval_of_check
  decide +kernel

private theorem envelopeBins : scalarCheckedInterval envelopeBinCondition 619 4096 :=
  scalarCheckedInterval_append (scalarCheckedInterval_append (scalarCheckedInterval_append (scalarCheckedInterval_append (scalarCheckedInterval_append envelopeBins0 (scalarCheckedInterval_append envelopeBins1 envelopeBins2)) (scalarCheckedInterval_append envelopeBins3 (scalarCheckedInterval_append envelopeBins4 envelopeBins5))) (scalarCheckedInterval_append (scalarCheckedInterval_append envelopeBins6 (scalarCheckedInterval_append envelopeBins7 envelopeBins8)) (scalarCheckedInterval_append (scalarCheckedInterval_append envelopeBins9 envelopeBins10) (scalarCheckedInterval_append envelopeBins11 envelopeBins12)))) (scalarCheckedInterval_append (scalarCheckedInterval_append (scalarCheckedInterval_append envelopeBins13 (scalarCheckedInterval_append envelopeBins14 envelopeBins15)) (scalarCheckedInterval_append (scalarCheckedInterval_append envelopeBins16 envelopeBins17) (scalarCheckedInterval_append envelopeBins18 envelopeBins19))) (scalarCheckedInterval_append (scalarCheckedInterval_append envelopeBins20 (scalarCheckedInterval_append envelopeBins21 envelopeBins22)) (scalarCheckedInterval_append (scalarCheckedInterval_append envelopeBins23 envelopeBins24) (scalarCheckedInterval_append envelopeBins25 envelopeBins26))))) (scalarCheckedInterval_append (scalarCheckedInterval_append (scalarCheckedInterval_append (scalarCheckedInterval_append envelopeBins27 (scalarCheckedInterval_append envelopeBins28 envelopeBins29)) (scalarCheckedInterval_append (scalarCheckedInterval_append envelopeBins30 envelopeBins31) (scalarCheckedInterval_append envelopeBins32 envelopeBins33))) (scalarCheckedInterval_append (scalarCheckedInterval_append envelopeBins34 (scalarCheckedInterval_append envelopeBins35 envelopeBins36)) (scalarCheckedInterval_append (scalarCheckedInterval_append envelopeBins37 envelopeBins38) (scalarCheckedInterval_append envelopeBins39 envelopeBins40)))) (scalarCheckedInterval_append (scalarCheckedInterval_append (scalarCheckedInterval_append envelopeBins41 (scalarCheckedInterval_append envelopeBins42 envelopeBins43)) (scalarCheckedInterval_append (scalarCheckedInterval_append envelopeBins44 envelopeBins45) (scalarCheckedInterval_append envelopeBins46 envelopeBins47))) (scalarCheckedInterval_append (scalarCheckedInterval_append envelopeBins48 (scalarCheckedInterval_append envelopeBins49 envelopeBins50)) (scalarCheckedInterval_append (scalarCheckedInterval_append envelopeBins51 envelopeBins52) (scalarCheckedInterval_append envelopeBins53 envelopeBins54)))))


/-- Every bin reachable by a lookup in the first block satisfies the
pointwise norm majorant. -/
theorem firstScalarNormTable_le_envelope {j : ℕ} (hlo : 619 ≤ j) (hhi : j < 4096) :
    firstScalarNormTable j ≤ firstScalarEnvelope j :=
  envelopeBins j (Finset.mem_Ico.mpr ⟨hlo, hhi⟩)

private def envelopeStepCondition (i : ℕ) : Prop :=
  (i < 592 → firstScalarEnvelopeBucket (i+1) ≤ firstScalarEnvelopeBucket i) ∧
    (592 ≤ i → firstScalarEnvelopeBucket i ≤ firstScalarEnvelopeBucket (i+1))

private instance : DecidablePred envelopeStepCondition := fun i =>
  inferInstanceAs (Decidable
    ((i < 592 → firstScalarEnvelopeBucket (i+1) ≤ firstScalarEnvelopeBucket i) ∧
     (592 ≤ i → firstScalarEnvelopeBucket i ≤ firstScalarEnvelopeBucket (i+1))))

private theorem envelopeSteps0 : scalarCheckedInterval envelopeStepCondition 0 96 := by
  apply scalarCheckedInterval_of_check
  decide +kernel

private theorem envelopeSteps1 : scalarCheckedInterval envelopeStepCondition 96 192 := by
  apply scalarCheckedInterval_of_check
  decide +kernel

private theorem envelopeSteps2 : scalarCheckedInterval envelopeStepCondition 192 288 := by
  apply scalarCheckedInterval_of_check
  decide +kernel

private theorem envelopeSteps3 : scalarCheckedInterval envelopeStepCondition 288 384 := by
  apply scalarCheckedInterval_of_check
  decide +kernel

private theorem envelopeSteps4 : scalarCheckedInterval envelopeStepCondition 384 480 := by
  apply scalarCheckedInterval_of_check
  decide +kernel

private theorem envelopeSteps5 : scalarCheckedInterval envelopeStepCondition 480 576 := by
  apply scalarCheckedInterval_of_check
  decide +kernel

private theorem envelopeSteps6 : scalarCheckedInterval envelopeStepCondition 576 672 := by
  apply scalarCheckedInterval_of_check
  decide +kernel

private theorem envelopeSteps7 : scalarCheckedInterval envelopeStepCondition 672 768 := by
  apply scalarCheckedInterval_of_check
  decide +kernel

private theorem envelopeSteps8 : scalarCheckedInterval envelopeStepCondition 768 864 := by
  apply scalarCheckedInterval_of_check
  decide +kernel

private theorem envelopeSteps9 : scalarCheckedInterval envelopeStepCondition 864 869 := by
  apply scalarCheckedInterval_of_check
  decide +kernel

private theorem envelopeSteps : scalarCheckedInterval envelopeStepCondition 0 869 :=
  scalarCheckedInterval_append (scalarCheckedInterval_append (scalarCheckedInterval_append envelopeSteps0 envelopeSteps1) (scalarCheckedInterval_append envelopeSteps2 (scalarCheckedInterval_append envelopeSteps3 envelopeSteps4))) (scalarCheckedInterval_append (scalarCheckedInterval_append envelopeSteps5 envelopeSteps6) (scalarCheckedInterval_append envelopeSteps7 (scalarCheckedInterval_append envelopeSteps8 envelopeSteps9)))


private theorem firstScalarEnvelopeBucket_antitone {i j : ℕ} (hij : i ≤ j) (hj : j ≤ 592) :
    firstScalarEnvelopeBucket j ≤ firstScalarEnvelopeBucket i := by
  induction j with
  | zero =>
    have h : i = 0 := by omega
    subst i
    exact le_rfl
  | succ j ih =>
    by_cases h : i = j+1
    · subst i
      exact le_rfl
    · have hs := envelopeSteps j (Finset.mem_Ico.mpr ⟨Nat.zero_le _, by omega⟩)
      exact (hs.1 (by omega)).trans (ih (by omega) (by omega))

private theorem firstScalarEnvelopeBucket_monotone {i j : ℕ} (hij : i ≤ j)
    (hi : 592 ≤ i) (hj : j ≤ 869) :
    firstScalarEnvelopeBucket i ≤ firstScalarEnvelopeBucket j := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases h : i = j+1
    · subst i
      exact le_rfl
    · have hs := envelopeSteps j (Finset.mem_Ico.mpr ⟨Nat.zero_le _, by omega⟩)
      exact (ih (by omega) (by omega)).trans (hs.2 (by omega))

/-- The common maximum of the endpoint bounds is valid throughout any
lookup interval contained in the checked table. -/
theorem firstScalarEnvelope_le_max {lo hi j : ℕ} (hlo : lo ≤ j) (hhi : j ≤ hi)
    (hh : hi < 4096) :
    firstScalarEnvelope j ≤ max (firstScalarEnvelope lo) (firstScalarEnvelope hi) := by
  let a := (lo-619)/4
  let b := (hi-619)/4
  let i := (j-619)/4
  have hai : a ≤ i := Nat.div_le_div_right (Nat.sub_le_sub_right hlo _)
  have hib : i ≤ b := Nat.div_le_div_right (Nat.sub_le_sub_right hhi _)
  have hb : b ≤ 869 := by dsimp [b]; omega
  change firstScalarEnvelopeBucket i ≤ max (firstScalarEnvelopeBucket a) (firstScalarEnvelopeBucket b)
  by_cases h : i ≤ 592
  · exact (firstScalarEnvelopeBucket_antitone hai h).trans (le_max_left _ _)
  · exact (firstScalarEnvelopeBucket_monotone hib (by omega) hb).trans (le_max_right _ _)

#print axioms firstScalarNormTable_le_envelope
#print axioms firstScalarEnvelope_le_max

end Nuttall
