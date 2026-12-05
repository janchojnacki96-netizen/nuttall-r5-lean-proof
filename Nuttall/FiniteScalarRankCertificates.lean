import Nuttall.FiniteScalarRowCertificate

namespace Nuttall

set_option maxRecDepth 8192 in
/-- The native check evaluates only the finite integer certificates. -/
theorem preprintScalarRankCertificates_checked :
    preprintScalarRankBlocks.all ScalarRankBlock.checkCertificate = true := by
  native_decide

end Nuttall
