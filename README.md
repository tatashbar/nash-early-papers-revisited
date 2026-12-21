# Nash's Early Papers Revisited: Existence, Poker, and What an Equilibrium Forecast Assumes

Tohid Atashbar. Version v1.0, 15 December 2026. Not yet peer reviewed.

Archived on Zenodo: https://doi.org/10.5281/zenodo.25253437 (all versions). Version 1.0: https://doi.org/10.5281/zenodo.25253438 .

## What this is

A note (`paper/nash_early_papers_revisited.pdf`, with its LaTeX source), the programs behind its computations
with their saved outputs (`code/`, `outputs/`), the Lean files that check some of its statements (`lean/`), and
four written proofs that are too long for the note (`proofs/`).

## Summary

A Nash equilibrium identifies strategies that are mutually optimal. The note asks how much that tells us about
the choices people will make and the payoffs they can guarantee. It examines Nash's three early existence
arguments, runs sixteen strategic tests and reconstructs the three-person poker calculations of Nash and
Shapley.

- **The original texts.** The three existence arguments are correct. The texts contain a few printed slips that do not affect them: a reversed dominance comparison, cross-references in the 1951 article left stale when the dissertation's equations were renumbered, and a payoff formula inconsistent with conservation of chips.
- **Poker.** In the three-person poker game with an ante of at least four bets, all three players break even in the
  always-bet equilibrium, yet two of them cannot guarantee that outcome against coordinated opponents. The note gives their
  exact security levels. So a guarantee stated in a footnote of Nash and Shapley does not hold as printed. For the second seat this was
  shown earlier in a public problem report of 1 December 2026, which the note credits; the exact levels are added here.
- **What an equilibrium forecast assumes.** When a game's unique equilibrium uses every action, any choice is
  optimal against the forecast, while requiring the predicted payoff ties to hold against actual play identifies
  the forecast exactly. This observation is elementary.
- **Learning.** Nash's population argument assumes that experience teaches the returns to all actions. The note
  shows why a rational player may decline to acquire this information and gives a sampling rule that recovers
  the returns under explicit stability conditions.
- **Two sharp bounds.** One bounds the probability of exact balance when players randomize independently with
  probabilities of bounded spread. The other bounds the smallest total-variation step of Nash's fixed-point map
  for one player, with payoffs scaled to [0,1], at a given incentive to deviate.

Limits. The printed slips do not affect Nash's theorems. The exact security levels are for antes of at least
four bets. For the solo poker example the existence of equilibria outside the identified best-reply faces is not
decided. The bound for Nash's map concerns one player with the opponents fixed. The best probability of balance
at a regret budget below the stated threshold is not determined. For six rows of the table of strategic tests
(rows 5, 6, 11, 12, 13 and 16) the programs only restate the arithmetic of the example, and the statement rests
on the argument in the text. The program for the bound on Nash's map tests its lower bound for two to four
actions only. The two bounds and the selection proposition are proved in the
text and are not formalized in Lean. The last section of the note lists what is proved in the text, what is
proved in the repository files, what is computer-assisted and what is only computed.

## How to run

Python 3.10 or newer, standard library only (the saved outputs were made with Python 3.11.0). From `code/`:

    python run_all.py

runs the 26 programs and compares each output with its saved copy in `outputs/` (about three minutes in all).
`code/README.md` gives the command, the run time and the statement supported by each program. The Lean files
need Lean 4.33.1, and twelve of the sixteen need Mathlib at the revision pinned in `lean/lakefile.toml`;
`lean/README.md` gives the commands, the axioms used and the saved logs. `proofs/README.md` says what each proof
file shows. To rebuild the note: `pdflatex nash_early_papers_revisited.tex`, three times, in `paper/`; the
reference list is written out in the source, so no bibliography program is needed.

## How this work was carried out

The modeling work in this note was carried out by the author with the use of an AI system, Astra 6.2 (OpenAI),
under the author's direction and step-by-step guidance; see the section of that name in the note. The author has read the statements of the results and followed the overall structure of the proofs, but has not checked every argument line by line. The author is
responsible for the content and for any errors.

The views expressed are those of the author and do not necessarily represent the views of the IMF, its Executive
Board, or IMF management.

## Licence

Note, saved outputs, proof files and text: CC BY 4.0. Programs and Lean files: MIT License. See `LICENSE`.

## How to cite

Atashbar, T. (2026). *Nash's Early Papers Revisited: Existence, Poker, and What an Equilibrium Forecast Assumes.* Version 1.0, 15 December 2026. https://doi.org/10.5281/zenodo.25253437 (all versions); https://github.com/tatashbar/nash-early-papers-revisited.

> This repository is part of the **experiments** I run in [my AI Studio](https://github.com/tatashbar/Economic-Modeling-Studio) using different AI models. I choose each problem, propose an approach, and guide the work step by step. I follow the main reasoning and decide whether to accept it, reject it, or suggest an alternative. I generally review the text and code at a high level, looking more closely when needed. So if you ask me about a specific detail later, I'll probably need to revisit it to refresh my memory. Any errors are mine. The results have not yet been peer reviewed.
