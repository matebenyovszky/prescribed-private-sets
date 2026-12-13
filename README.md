# Prescribing private points in irreducible covering sets

**Research software · [Zenodo v0.1.1](https://doi.org/10.5281/zenodo.25166702) · [GitHub release](https://github.com/matebenyovszky/prescribed-private-sets/releases/tag/v0.1.1)**

Máté Benyovszky · [ORCID](https://orcid.org/0009-0001-5301-6140)

A point is private to a congruence when no other row of the cover contains it. Can one prescribe exactly which points are private to a selected row, even when the moduli must be indispensable under all reassignments?

[The note](Prescribed.md) gives a construction for every nonempty prescribed subset of the selected row in one period, at all sufficiently large input sizes for each fixed split size and period ratio. For a fixed number of private points, even the input and output moduli can be kept unchanged. The resulting corollary determines all counts of essential new rows after a split, with the displayed residues fixed.

### Start with period 120

Section 4 of the note gives two covers on the same eleven moduli. Splitting the modulus 30 into 4 and 60 produces two essential new rows in one case and one in the other. Only two old residues change. Both input covers have two points private to the row modulo 30.

### Reproduce the checks

Use Python 3.12 with assertions enabled and no third-party packages.

~~~sh
python -B -W error prescribed.py
~~~

Compare stdout with [prescribed.log](prescribed.log). The program checks all eleven single deletions of the example under arbitrary reassignment, both orientations of both examples, and 3,514 choices of parameters and private sets. For the general examples it checks the grid and the selected congruence. The proof for unbounded parameters is in the note.

[Grid.lean](Grid.lean) formalizes the finite grid obstruction used in the proof. The number-theoretic construction and full theorem have not been formalized. With elan, Git and network access use the pinned toolchain and Mathlib revision.

~~~sh
lake update
lake exe cache get
lake env lean Grid.lean
~~~

[Grid.log](Grid.log) records the Lean version and the axiom report in an existing environment with the pinned revision.

### Second implementation on the main branch

The [JavaScript verifier](cross.mjs) and [input exporter](cases.py) were added after v0.1.1. The exporter calls the released Python constructor without supplying expected answers. The Node.js 22 verifier reads the actual congruences, reconstructs the prime-power steps, checks all lifts of the old hole at each step, and scans the final grid. It checks which new rows are indispensable by direct enumeration. For the period-120 example it branches on a missed point and tries each remaining modulus that could cover it. The original Python search branches on a modulus and tries its residues.

~~~sh
python -B cases.py | node cross.mjs
~~~

Both implementations reproduced all 3,514 cases, 275 distinct joint outcomes and the impossibility of all 11 single deletions in the small example. The two programs share the constructor and were developed by the same AI system. This checks finite instances. The proof in the note supplies the general argument.

The original export contained all 3,514 different requests. In a separate test, replacing the complete record for (u, w, mask) = (2, 4, 2) with a copy of (2, 4, 1) preserved both the row count and the set of joint outcomes. The first JavaScript checker accepted this altered input. The current checker requires each expected request exactly once and also tests that the intact period-120 example admits a cover. Neither JavaScript checker is part of the v0.1.1 archive.

### Research process

This software arose from Máté Benyovszky’s investigation of AI-driven research. He selected the research direction, coordinated the work across AI systems and required checks of prior work, executable tests and cross-verification. OpenAI ChatGPT Codex developed the construction and proof, wrote the programs, formalized the grid lemma and drafted the text. Anthropic Claude Opus 5.5 reviewed earlier related results and identified the question concerning the upper endpoint when the two parameters share a factor. That earlier review does not certify this new theorem. No human peer review or priority determination is claimed.

Máté Benyovszky uses “Astra GPT-6.3” as a project label for the Codex session. The exact OpenAI model revision is unverified. Claude identified its model in its review. Both systems are credited as tools.

### Scope and prior work

The split comes from [Ege Öztürk, Problem 10.2](https://doi.org/10.13140/RG.2.2.16138.63684). The digit bound for minimal covers is classical. See [R. J. Simpson, Regular coverings of the integers by arithmetic progressions](https://doi.org/10.4064/aa-45-2-145-152). The prefix uses the digit framework in [Paratelligent Research Agent and Jeff Pickhardt, §5](https://paratelligent.com/research/papers/irreducible-covering-sets-a-solution-of-erds-problem-1189-N4zQ0x6W/pdf). Section 1 of the note explains why their sufficient irreducibility certificate cannot apply here for composite period ratios. The target here is exact prescription of private sets and the resulting range of essential rows. The enumeration and extremal questions in [Erdős Problem 1189](https://www.erdosproblems.com/latex/1189) are separate. The additional condition of equality in the digit bound remains outside the general construction for composite period ratios.

Please identify the exact revision in any report of an error or earlier theorem.

### Citation

Benyovszky, M. (2026). *Prescribing private points in irreducible covering sets* (Version 0.1.1) [Computer software]. Zenodo. [10.5281/zenodo.25166702](https://doi.org/10.5281/zenodo.25166702)

The version DOI identifies the Python and Lean archive with the written mathematical argument. For work using the later JavaScript tests, also cite the [specific checker revision](https://github.com/matebenyovszky/prescribed-private-sets/tree/8000b1da8497ad1c61356d881eea1f3feee6a7b3).

### Licenses

The note and README use [CC BY 4.0](LICENSE-text.md). The code, build files and verification logs use the [MIT License](LICENSE). Version 0.1.1 adds license and citation information. The proof and verification programs are unchanged from 0.1.0.
