import Nuttall.FiniteSliceCutoffs

namespace Nuttall

/-- Cutoff and upper logarithm parameters for the slice estimate at ranks 9–32. -/
private def smallRankCutoffParameters : Array (ℕ × ℕ) := #[
  (100, 1), (100, 1), (100, 1), (102, 198028),
  (104, 392209), (106, 582691), (108, 769612), (110, 953103),
  (111, 1043602), (112, 1133288), (114, 1310284), (115, 1397621),
  (116, 1484202), (117, 1570039), (119, 1739535), (120, 1823217),
  (121, 1906205), (122, 1988510), (123, 2070143), (124, 2151115),
  (124, 2151115), (125, 2231437), (126, 2311119), (127, 2390171)
]

def smallRankFiniteSliceCutoff (r : ℕ) : FiniteSliceCutoff :=
  let params := smallRankCutoffParameters[r-9]?.getD (0, 0)
  ⟨r, r, params.1, params.2⟩

end Nuttall
