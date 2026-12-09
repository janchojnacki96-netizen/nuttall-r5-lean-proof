import Nuttall.MomentXiUpperZeroEnumeration

namespace Nuttall.Literature

/-- D. Platt and T. Trudgian, Bull. Lond. Math. Soc. 53 (2021),
792–797, Theorem 1 and §2, DOI 10.1112/blms.12460.
The published abstract explicitly asserts simplicity; Theorem 1
gives the exact verified height and count. The sign changes counted
in §2 exhaust the Turing count with multiplicity, so each accounts
for exactly one simple zero in that verified prefix.
https://arxiv.org/abs/2004.09765
https://doi.org/10.1112/blms.12460 -/
axiom plattTrudgian_verified_simple_prefix (e : ℕ ≃ RiemannUpperZeroTag) :
  (∀ p : RiemannUpperZeroTag, riemannUpperTagHeight p≤3000175332800 →
    riemannUpperTagSimpleLine p) ∧
  12363153437138≤(riemannUpperTagHeightSection e 3000175332800).card

end Nuttall.Literature
