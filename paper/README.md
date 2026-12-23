# Paper on EFX₀ with at most four relevant goods per agent

The paper states and proves one theorem. Every instance with nonnegative additive valuations in which each agent
positively values at most four goods has a complete EFX₀ allocation. EFX₀ is also called strong EFX. It asks for
v_i(X_i) ≥ v_i(X_j ∖ {h}) for all agents i ≠ j and every good h in X_j, including goods that i values at 0.

The proof gives an algorithm that works in rounds. The text of the proof was read by AI-assisted referees, which also
tested it with programs. There was no human referee, and the paper has not been peer reviewed. The theorem is
also proved in Lean 4 for natural-number values, by a closely related proof that is not a line-by-line check of the
text. Appendix I of the paper says how the two differ.

## Files

- `main.tex` is the paper, in Springer's LLNCS format at 11pt. It reads `preamble.tex` and one file per part.
  `sec-red2.tex` is Section 2 (reduction and perturbation), `sec-states2.tex` is Section 3 (states, the scale and the
  key), `sec-tour2.tex` is Section 4 (overview of the proof) and `sec-concl2.tex` is Section 5 (related work,
  verification, open problems). `app2-proofs.tex` is Appendix A (proofs of Sections 2 and 3). `app2-3.tex` to
  `app2-8.tex` are Appendices B to G with the full proof. `app-rw2.tex` is Appendix H (related work in a table and an
  instance that no earlier result covers). `app-ver2.tex` is Appendix I (the Lean proof, a lemma on real values, the
  table from the text to Lean, and the tests).
- `main.pdf` is the built paper. It has 39 pages. The body is pages 1 to 12, the references are on pages 12 and 13,
  the proof appendices take pages 13 to 33, and Appendices H and I take pages 34 to 39.
- `refs.bib` is the bibliography. `llncs.cls` and `splncs04.bst` are Springer's files, unmodified.
- `examples/check_examples.py` runs the algorithm of the proof and recomputes the examples and numbers of the paper.
  `examples/check_output.txt` is the output of one run.

## Build

It needs pdflatex and bibtex. On Debian or Ubuntu the packages `texlive-latex-base`, `texlive-latex-recommended`,
`texlive-latex-extra`, `texlive-fonts-recommended`, `texlive-pictures`, `texlive-science` and `lmodern` are enough.

    pdflatex main && bibtex main && pdflatex main && pdflatex main

## The script

    python3 examples/check_examples.py > examples/check_output.txt

It needs Python 3 and no packages. It uses exact integer arithmetic and fixed seeds. One run takes about two minutes
on one core. The exit status is 0 only if every check passes. The stored run has no failure.

The script runs the algorithm of Appendices B to F as the text states it. A separate part of the script, which uses
only the values, the bases and the commit system, checks every round from the definitions. It checks that the state is
admissible, valid and regular, that the commit system is one, that the key is strictly larger after an improvement,
that a split is valid, and that the final allocation is EFX₀ for the original values.

| part | what | size in the stored run |
|---|---|---|
| PAPER, PAPER2 | the instance of Appendix H with its allocation, rounds and keys, and the example of the introduction | 10 checks |
| GEN | general random instances, from the start state of the text and from random regular states | 7,000 and 3,000 instances |
| STR | critical agents with shared tops | 9,000 and 9,000 instances. GEN and STR have 70,138 rounds |
| PLANT | stored and planted states that reach the path | 74 stored states with 3 seeds each, 38,000 planted states, 87,697 rounds |
| BRANCH | how often each case of the text occurred | cases 1 to 6 occur 260, 468, 553, 1,161, 4,522 and 5,855 times |
| VAR | seven broken variants of the algorithm. The checks must report failures for each | all seven are caught |
| EXH | exhaustive search without the proof, 3 agents, 5 goods, values in {0, 1, 2} | 1,587,986 instances |

What it does not reach. Four branches never occurred. They are Lemma 6.3 of the text with a cheap leg, two of the
forms of Lemma 6.3 (h2) in which only the cycle is carried out, and a path with four or more legs that still goes on.
Where the text leaves a choice the script makes one choice and does not try all. The generator of planted states
follows the one in the test code that came with the written proof, so that family is not independent of it. The
instances are small. Tests are not a proof.

## Limits

- References. Titles and authors of all arXiv entries were checked against arXiv, and all entries with a DOI
  against Crossref, on 23 December 2026. The notes on conference versions, the Zenodo entry and the two GitHub
  entries were not checked again. dblp could not be reached. The header of `refs.bib` has the details.
- The statement on earlier work rests on a literature search up to 23 December 2026. Google Scholar could not be reached
  in that search.
- The Lean sentences refer to the Lean proof in `lean/` of this repository, checked with `lean/check.sh`. The bound on
  the number of rounds in Remark G.1 refers to `lean_rounds/`, checked with `lean_rounds/check_rounds.sh`.
