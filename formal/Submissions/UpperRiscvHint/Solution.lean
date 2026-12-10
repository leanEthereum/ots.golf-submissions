import OptimalOTS.RiscvHint
import Submissions.UpperRiscvHint.Admissible
import Submissions.UpperRiscvHint.Secure
import Submissions.UpperRiscvHint.Verify

/-! Upper bound in hinted RISC-V cycles: 495-cycle certificate for the
42-chain WOTS+C scheme with hinted digit-sum preimage views. -/

namespace OptimalOTS.Challenge.UpperRiscvHint

open Submissions.UpperRiscvHint

/-- The OTS, the machine image, the view-to-signature projection, the honest prover's expansion
and the honest run's fuel. -/
noncomputable def submission : RiscvHint.Submission :=
  wotsSubmission

/-- Admissibility and strong security of the OTS, a valid image, agreement of the honest
prover's run with the verifier, soundness against every view, and at most `495` cycles
on every accepting execution. -/
theorem certificate : submission.Certificate 495 :=
  ⟨wotsScheme_admissible,
   wotsScheme_secure,
   wotsImage_valid,
   wotsSubmission_expands,
   wotsSubmission_faithful,
   wotsSubmission_sound,
   wotsSubmission_cycles⟩

/-- Instructions and embedded data together occupy strictly less than 1 MiB. -/
theorem image_size : submission.image.byteSize < 1048576 :=
  wotsImage_byteSize

end OptimalOTS.Challenge.UpperRiscvHint
