# UpperRiscv: 613 cycles

**Result.** An OptimalOTS one-time signature with a 368-byte RV64IM image (four bytes per
instruction plus embedded data) whose verifier completes on every execution within 613
cycles, together with the image-size bound.

`Solution.lean` exports

- `OptimalOTS.Challenge.UpperRiscv.certificate : submission.Certificate 613`
- `OptimalOTS.Challenge.UpperRiscv.image_size : submission.image.byteSize < 1048576`

**Modules.**

- `Valid.lean`, `SchemeDef.lean`, `OracleTools.lean` - contract model, scheme parameters and
  signature format, oracle-evaluation helpers.
- `SignEnc.lean`, `KeygenRec.lean`, `Program.lean`, `EventsResample.lean` - signing encoding,
  key-generation recurrence, the RV64IM program, event resampling.
- `Admissible.lean`, `Security.lean` - determinism of the chain evaluation, admissibility and
  strong security.
- `RowIneq.lean`, `RowPotential.lean`, `Refine.lean` - the row analysis and the refinement
  relation that bounds the cycle count.

**Verified locally.** `lake build Submissions.UpperRiscv.Solution` succeeds with no errors and
no `sorry`; both exported declarations depend only on `propext`, `Classical.choice` and
`Quot.sound`; `python3 verifier/check_submission.py upper-riscv --root .` reports
`ok: upper-riscv submission, claim 613, 14 files, 593906 bytes`.

**Not verified locally.** The full comparator replay was not run on this machine: macOS runs the
verifier unsandboxed, so it would be development evidence only. The hosted verifier decides.

**What did not work.** No attempt at a smaller bound was made in this round; the 613-cycle
construction is the one developed in this worktree.

**Next.** The cycle analysis is a refinement of the row potential, so a sharper potential is
where a lower number would come from.
