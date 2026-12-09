import OptimalOTS.Riscv
import Submissions.UpperRiscv.Admissible
import Submissions.UpperRiscv.Security
import Submissions.UpperRiscv.Refine

/-! Upper bound in RISC-V cycles: an OTS and a machine image implementing its verifier
(`Riscv.lean`), certified at 613 cycles with an image of 368 bytes (< 1 MiB). -/

namespace OptimalOTS.Challenge.UpperRiscv

/-- The OTS, the machine image and the termination witness. -/
noncomputable def submission : Riscv.Submission :=
  Submissions.UpperRiscv.rvSubmission

/-- Admissibility and strong security of the OTS, exact implementation of its verifier by the
image, and at most `613` cycles on every execution. -/
theorem certificate : submission.Certificate 613 where
  admissible := Submissions.UpperRiscv.scheme_admissible
  secure := Submissions.UpperRiscv.scheme_secure
  implements := Submissions.UpperRiscv.rvSubmission_implements
  cycles := Submissions.UpperRiscv.rvSubmission_cycles

/-- Instructions and embedded data together occupy strictly less than 1 MiB. -/
theorem image_size : submission.image.byteSize < 1048576 :=
  Submissions.UpperRiscv.verifierImage_byteSize_lt

end OptimalOTS.Challenge.UpperRiscv
