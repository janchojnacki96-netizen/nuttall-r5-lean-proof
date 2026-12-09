import W5.FixedPointIntervalMultiplication
import W5.ThetaAudited768IntervalMatrices

/-!
Specialization of the generic interval multiplication to the audited 768-bit data.
-/

namespace W5

/-- The exact integer scale and the large imported rational audit
data share precisely the same denominator. -/
theorem thetaAuditScale_eq_data_scale :
    (thetaAuditScale : ℚ) = thetaAuditScaleQ := by
  norm_num [thetaAuditScale, thetaAuditScaleQ]

/-- Specialize the full real soundness result to the actual 768-bit
scale, without duplicating the generic four-corner proof. -/
theorem FixedIntInterval.auditMul_containsReal
    (a b : FixedIntInterval) (x y : ℝ)
    (ha : QInterval.ContainsReal (a.asQInterval thetaAuditScale) x)
    (hb : QInterval.ContainsReal (b.asQInterval thetaAuditScale) y) :
    QInterval.ContainsReal
      ((a.mul thetaAuditScale b).asQInterval thetaAuditScale)
      (x*y) :=
  FixedIntInterval.mul_containsReal
    thetaAuditScale thetaAuditScale_pos a b x y ha hb

end W5
