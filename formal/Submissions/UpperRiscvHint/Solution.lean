-- SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0
import OptimalOTS.RiscvHint
import Submissions.UpperRiscvHint.OtsRiscvHint309

namespace OptimalOTS.Challenge.UpperRiscvHint

/-- Single-domain 137-bit 34-chain SaltCtr OTS scheme, 243,728-instruction fixed-stride RV64IM
image, escape-view compression/expansion pair, and fuel witness. -/
noncomputable def submission : RiscvHint.Submission :=
  OtsRiscvHint309._H.sub

/-- Admissibility and 127-bit strong security of the OTS, valid RV64IM image, agreement of the
honest prover's run with the Lean verifier, soundness against every view, and at most `309` cycles
on every accepting execution. -/
theorem certificate : submission.Certificate 309 :=
  ⟨OtsRiscvHint309.hintedScheme_admissible,
   OtsRiscvHint309.hintedScheme_secure,
   OtsRiscvHint309.P.img_valid,
   OtsRiscvHint309._H.sE,
   OtsRiscvHint309._H.sF,
   OtsRiscvHint309._H.sS,
   OtsRiscvHint309._H.sC⟩

/-- Instructions and embedded data occupy strictly less than 1 MiB. -/
theorem image_size : submission.image.byteSize < 1048576 :=
  OtsRiscvHint309.P.img_sz

end OptimalOTS.Challenge.UpperRiscvHint
