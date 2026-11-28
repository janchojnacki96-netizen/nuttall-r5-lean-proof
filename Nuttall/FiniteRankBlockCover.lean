import Mathlib.Data.List.Basic

namespace Nuttall

/-- Each row is an inclusive interval of integer ranks. The checker keeps
the first uncovered rank and checks that the last row ends at past - 1. -/
def checkRankBlockCover (first past : ℕ) : List (ℕ × ℕ) → Bool
  | [] => first == past
  | (lo, hi) :: rows =>
    (lo == first) && decide (lo ≤ hi) && checkRankBlockCover (hi + 1) past rows

theorem exists_rankBlock_of_check {first past r : ℕ} {rows : List (ℕ × ℕ)}
    (h : checkRankBlockCover first past rows = true) (hfirst : first ≤ r) (hpast : r < past) :
    ∃ row ∈ rows, row.1 ≤ r ∧ r ≤ row.2 := by
  induction rows generalizing first with
  | nil =>
    simp [checkRankBlockCover] at h
    omega
  | cons pair rows ih =>
    obtain ⟨lo, hi⟩ := pair
    simp only [checkRankBlockCover, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, _⟩, hcheck⟩ := h
    by_cases hr : r ≤ hi
    · exact ⟨(lo, hi), by simp, hfirst, hr⟩
    · obtain ⟨row, hmem, hlo, hhi⟩ := ih hcheck (by omega)
      exact ⟨row, List.mem_cons_of_mem _ hmem, hlo, hhi⟩

/-- Inclusive rank endpoints from the 116 rows in upper/wyniki/1450.log. -/
def preprintRankBlocks : List (ℕ × ℕ) := [
  (1450, 1454), (1455, 1459), (1460, 1464), (1465, 1469),
  (1470, 1474), (1475, 1479), (1480, 1484), (1485, 1489),
  (1490, 1494), (1495, 1499), (1500, 1504), (1505, 1509),
  (1510, 1514), (1515, 1519), (1520, 1524), (1525, 1529),
  (1530, 1534), (1535, 1539), (1540, 1544), (1545, 1549),
  (1550, 1554), (1555, 1559), (1560, 1564), (1565, 1569),
  (1570, 1574), (1575, 1579), (1580, 1584), (1585, 1589),
  (1590, 1594), (1595, 1599), (1600, 1680), (1681, 1765),
  (1766, 1854), (1855, 1947), (1948, 2045), (2046, 2148),
  (2149, 2256), (2257, 2369), (2370, 2488), (2489, 2613),
  (2614, 2744), (2745, 2882), (2883, 3027), (3028, 3179),
  (3180, 3339), (3340, 3507), (3508, 3683), (3684, 3868),
  (3869, 4062), (4063, 4266), (4267, 4480), (4481, 4705),
  (4706, 4941), (4942, 5189), (5190, 5449), (5450, 5722),
  (5723, 6009), (6010, 6310), (6311, 6626), (6627, 6958),
  (6959, 7306), (7307, 7672), (7673, 8056), (8057, 8459),
  (8460, 8883), (8884, 9328), (9329, 9795), (9796, 10285),
  (10286, 10800), (10801, 11341), (11342, 11909), (11910, 12505),
  (12506, 13131), (13132, 13788), (13789, 14478), (14479, 15202),
  (15203, 15963), (15964, 16762), (16763, 17601), (17602, 18482),
  (18483, 19407), (19408, 20378), (20379, 28530), (28531, 39943),
  (39944, 55921), (55922, 78290), (78291, 109607), (109608, 153451),
  (153452, 214832), (214833, 300766), (300767, 421073), (421074, 589503),
  (589504, 825305), (825306, 1155428), (1155429, 1964229), (1964230, 3339191),
  (3339192, 5676626), (5676627, 9650265), (9650266, 16405452), (16405453, 27889270),
  (27889271, 47411760), (47411761, 80599993), (80599994, 137019989), (137019990, 232933983),
  (232933984, 395987772), (395987773, 673179214), (673179215, 1144404665), (1144404666, 1945487932),
  (1945487933, 3307329486), (3307329487, 5622460127), (5622460128, 9558182217), (9558182218, 16248909770),
  (16248909771, 27623146610), (27623146611, 46959349238), (46959349239, 79830893706), (79830893707, 99999999999)
]

theorem preprintRankBlocks_cover {r : ℕ} (hlo : 1450 ≤ r) (hhi : r < 10^11) :
    ∃ row ∈ preprintRankBlocks, row.1 ≤ r ∧ r ≤ row.2 :=
  exists_rankBlock_of_check (first := 1450) (past := 10^11) (by decide) hlo hhi

#print axioms preprintRankBlocks_cover

end Nuttall
