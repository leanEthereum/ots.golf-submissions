# Three-top hash-based one-time signature

The claimed worst-case verification cost is **84 compressions**. The verifier spends one compression on the message and 86-bit nonce, 82 on the selected graph layer and one on the root. The 404-bit root input consists of the 16-bit tag 1385, a zero bit and the three ordered 129-bit top values. The public key is the low 128 bits of the answer.

The graph has 42 private chains of 24 steps and 377 ternary nodes. The last slot at each ternary node carries its private child. Key generation evaluates 1,386 hashes. The degree-82 coefficient of the reachable-cut recurrence is 665946833190906180764005336818327. The decoder uses the first 665873648918166247184238334009407 spend vectors in lexicographic order. It emits one 129-bit word per reached path, in graph order. The raw signature begins with its nonce and fits in 5,504 bits.

The signer samples 1,048,576 nonces with replacement and evaluates every index query. Its 160-tier schedule selects the earliest answer at the best tier. The decoder partitions the accepted prefix of the 256-bit index answers into the specified tier, class and alias blocks. All game phases use the same oracle cache.

The authentication proof charges at most 3κ/4 per applicable paid compression before signing and κ/2 after successful signing, with κ = 2⁻¹²⁷. Signed reconstruction evaluates the root, which excludes a hidden planted entry in its 404-bit domain. The failed-signature branch is bounded jointly over the adaptive message choice and the completed index table. The small- and large-budget normalized security coefficients are 319641889/320000000 and 15244413/15312500.

The development reuses the 85-compression proof by MauroToscano at revision 71f3337621b39cee8e2d37d7122eab3b9324cd8c. Historical Lean namespace and module names are retained where their interfaces are reused. The entry point is Solution.lean. [Reference source](https://github.com/leanEthereum/ots.golf-submissions/tree/71f3337621b39cee8e2d37d7122eab3b9324cd8c/formal/Submissions/UpperCompressions)

## Key-generation tradeoff

The checked 85-compression construction uses 1,223 key-generation compressions. This construction spends 163 more during key generation, for 1,386 total, and reduces verification by one compression. The 129-bit nonroot binding words and the 128-bit public key have distinct authentication charges.

## Failed approaches and future work

The two-compression root's authentication estimate of ε per compression, where ε = 2⁻¹²⁹, fails for the one-compression root. A fresh answer matches its 128-bit binding value with probability 2ε. Splitting the proof at signing and proving the hidden-cache exclusion on successful signatures gives the revised charge. The earlier capped self-collision constant of 332 also fails after rescaling the aliases. The retuned proof uses 340. Treating the adversary's adaptively chosen row as an unconditional random row would leave the failure argument unjustified.

Future work could verify an efficient executable implementation of the finite ranks, including its exact wire behavior, and investigate whether the signing workload can be reduced while preserving the adaptive security bound. This result concerns the classical shared random-oracle game and counts oracle compressions.

## AI assistance

ChatGPT coordinated the research and independently reviewed the numerical results. Codex GPT-6.2 Sol performed graph search, exact counting and candidate development. Codex GPT-6.2 Astra performed Lean formalization and verification. A separate Codex review independently reproduced source integrity and reviewed the submission and proof against the contract.
