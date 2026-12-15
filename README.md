# Prescribing private points in irreducible covering sets

**Research software · [Zenodo v0.2.0](https://doi.org/10.5281/zenodo.25226209) · [GitHub release](https://github.com/matebenyovszky/prescribed-private-sets/releases/tag/v0.2.0)**

Máté Benyovszky · [ORCID](https://orcid.org/0009-0001-5301-6140)

A point is private to a congruence when no other row of the cover contains it. Can one prescribe exactly which points are private to a selected row, even when the moduli must be indispensable under all reassignments?

[The note](Prescribed.md) gives a construction for every nonempty prescribed subset of the selected row in one period, at all sufficiently large input sizes for each fixed split size and period ratio. For a fixed number of private points, even the input and output moduli can be kept unchanged. The resulting corollary determines all counts of essential new rows after a split, with the displayed residues fixed.

### What Lean proves in v0.2.0

Start at [the main theorem](Prescribed.lean), `Deletion.GridCover.prescribed`. For fixed split size $u$, period ratio $w$, admissible input size $k$ and private size $z$, it chooses the moduli **before** quantifying over the private set. Irreducibility of the input allows arbitrary reassignment of residues. Essentiality of an output row tests deletion while the other residues remain fixed.

The [statement guide](SCOPE.md) connects the note to the Lean proofs of the explicit threshold, construction, irreducibility, legal split, exact range, fibre sizes, lift counts and period-120 example. In the construction $u$ divides the period $N$. Section 1 clarifies the role of coprimality in the earlier text. We make no existence claim under an additional requirement that $u$ and $N$ be coprime.

### Start with period 120

Section 4 of the note gives two covers on the same eleven moduli. Splitting the modulus 30 into 4 and 60 produces two essential new rows in one case and one in the other. Only two old residues change. Both input covers have two points private to the row modulo 30.

### Reproduce the formal proof

Use Python 3.12, Git and elan from this directory. Use `python3` if needed.

~~~sh
python -I -B verify.py
lake exe cache get
lake env python -I -B replay.py
~~~

The first command checks [file hashes](SHA256SUMS.txt), imports and the archived [kernel log](kernel.log) offline. Keep the original line endings. The next two prepare the dependencies and check the proof from source. Lean 4.33.1 and [Mathlib](lake-manifest.json) at `0df444a360eaa60ab8c11dca51a86af692955474` are pinned. The release run used prebuilt dependencies at the pinned revisions with Lean on PATH and LEAN_PATH pointing to the dependency build directories. A fresh network installation was not tested.

[replay.py](replay.py) compiles 21 local modules from scratch in an empty temporary directory and checks the printed axiom reports. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. For each local module the script calls [LeanChecker’s kernel replay routine](https://github.com/leanprover/lean4/blob/v4.33.1/src/LeanChecker.lean) against its imports. Look for 21 replay lines and a final `PASS`. The archived run includes 51 distinct axiom reports. Verification assumes the Lean kernel and installed dependencies. [Grid.log](Grid.log) is the historical single-lemma log.

### Reproduce the finite tests

Use Python 3.12 with assertions enabled and no third-party packages.

~~~sh
python -B -W error prescribed.py
~~~

Compare stdout with [prescribed.log](prescribed.log). The program checks all eleven single deletions of the example under arbitrary reassignment, both orientations of both examples, and 3,514 choices of parameters and private sets. For the general examples it checks the grid and the selected congruence. The two programs test concrete instances separately from the Lean proof.

The [JavaScript verifier](cross.mjs) and [input exporter](cases.py) were added after v0.1.1. The exporter calls the released Python constructor without supplying expected answers. The Node.js 22 verifier reads the actual congruences, reconstructs the prime-power steps, checks all lifts of the old hole at each step, and scans the final grid. It checks which new rows are indispensable by direct enumeration. For the period-120 example it branches on a missed point and tries each remaining modulus that could cover it. The original Python search branches on a modulus and tries its residues.

~~~sh
python -B cases.py | node cross.mjs
~~~

Both implementations reproduced all 3,514 cases, 275 distinct joint outcomes and the impossibility of all 11 single deletions in the small example. The two programs share the constructor and were developed by the same AI system. This checks finite instances. The proof in the note supplies the general argument.

The original export contained all 3,514 different requests. In a separate test, replacing the complete record for (u, w, mask) = (2, 4, 2) with a copy of (2, 4, 1) preserved both the row count and the set of joint outcomes. The first JavaScript checker accepted this altered input. The current checker requires each expected request exactly once and also tests that the intact period-120 example admits a cover. Neither JavaScript checker is part of the v0.1.1 archive.

### Research process

This software arose from Máté Benyovszky’s investigation of AI-driven research. He selected the research direction, coordinated the work across AI systems and required checks of prior work, executable tests and cross-verification. OpenAI ChatGPT Codex developed the construction and proof, wrote the programs, formalized the results listed in the statement guide and drafted the text. Anthropic Claude Opus 5.5 reviewed earlier related results and identified the question concerning the upper endpoint when the two parameters share a factor. That earlier review does not certify this new theorem. No human peer review or priority determination is claimed.

Máté Benyovszky uses “Astra GPT-6.3” as a project label for the Codex session. The exact OpenAI model revision is unverified. Claude identified its model in its review. Both systems are credited as tools.

### Scope and prior work

The split comes from [Ege Öztürk, Problem 10.2](https://doi.org/10.13140/RG.2.2.16138.63684). The digit bound for minimal covers is classical. See [R. J. Simpson, Regular coverings of the integers by arithmetic progressions](https://doi.org/10.4064/aa-45-2-145-152). The prefix uses the digit framework in [Paratelligent Research Agent and Jeff Pickhardt, §5](https://paratelligent.com/research/papers/irreducible-covering-sets-a-solution-of-erds-problem-1189-N4zQ0x6W/pdf). Section 1 of the note explains why their sufficient irreducibility certificate cannot apply here for composite period ratios. The target here is exact prescription of private sets and the resulting range of essential rows. The enumeration and extremal questions in [Erdős Problem 1189](https://www.erdosproblems.com/latex/1189) are separate. The additional condition of equality in the digit bound remains outside the general construction for composite period ratios.

Please identify the exact revision in any report of an error or earlier theorem.

### Citation

Benyovszky, M. (2026). *Prescribing private points in irreducible covering sets* (Version 0.2.0) [Computer software]. Zenodo. [10.5281/zenodo.25226209](https://doi.org/10.5281/zenodo.25226209)

The [earlier v0.1.1 archive](https://doi.org/10.5281/zenodo.25166702) includes only the finite grid lemma in Lean. Version 0.2.0 includes the full proof and the subsequent JavaScript cross-check.

### Licenses

The note, README and statement guide use [CC BY 4.0](LICENSE-text.md). Code, build files and verification logs use the [MIT License](LICENSE).
