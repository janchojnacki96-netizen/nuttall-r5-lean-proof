import Nuttall.DeficitIIKernelReplacement
import Nuttall.DeficitIISaddleConjugation

namespace Nuttall.DeficitII

open scoped ComplexConjugate

noncomputable section

theorem c11_model_eq17
    (mp mm : ℂ)
    (K : Matrix (Fin 2) (Fin 2) ℂ)
    (hm : mm = conj mp)
    (hd : K 1 1 = conj (K 0 0))
    (hs : K 1 0 = K 0 1)
    (hr : conj (K 0 1) = K 0 1)
    (hk : K 0 0 ≠ 0) :
    c11Saddle mp mm K =
      (c10Model
        (mp * K 0 0)
        (c10Beta (K 0 0) (K 0 1)) : ℂ) := by
  unfold c11Saddle c9MassModel
  rw [Matrix.det_fin_two, hm, hd, hs]
  exact c10_conjugate_pair_exact
    mp (K 0 0) (K 0 1) hk hr

end

end Nuttall.DeficitII
