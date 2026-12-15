# Lean files for "Nash's Early Papers Revisited"

Each `.lean` file is a standalone Lean 4 file: it imports only Lean core, `Std`, or
Mathlib, never another file of this folder. Each contains `#print axioms` commands for
its main theorems (a few also `#check` commands); the full standard output of a check is
saved in `logs/<Name>.txt`.

## Versions

- Lean 4.33.1 (`lean-toolchain`: `leanprover/lean4:v4.33.1`)
- Mathlib at commit `0df444a360eaa60ab8c11dca51a86af692955474` (pinned in `lakefile.toml`)

`PredictedTies.lean`, `NashMapIdentities.lean`, `historical/ProofLogic.lean` and
`historical/PureToMixed.lean` need Lean core or `Std` only; the others need Mathlib.

## How to check a file

With `lake` (from this folder; the first command fetches the compiled Mathlib):

    lake exe cache get
    lake env lean NashExistence.lean
    lake env lean historical/DegreeChecks.lean

Or with Lean 4.33.1 directly, if a compiled Mathlib at the commit above is available:
set `LEAN_PATH` to the `.lake/build/lib/lean` folders of Mathlib and its dependencies
(batteries, aesop, Qq, proofwidgets, plausible, importGraph, LeanSearchClient, Cli),
separated by the system path separator, and run

    lean NashExistence.lean

A file passes if Lean reports no error and its standard output equals `logs/<Name>.txt`.
The saved logs were produced in the second way. Each file takes between about 5 seconds
and one minute.

## Axioms

No file contains `sorry`, `admit`, a new `axiom`, `native_decide` or `decide` in its code.
Every theorem listed by `#print axioms` depends on at most the three standard axioms of
Lean and Mathlib (`propext`, `Classical.choice`, `Quot.sound`):

- `PredictedTies.lean`: its four theorems depend on no axioms at all.
- `historical/PureToMixed.lean`: two of its three theorems use only `propext` and
  `Quot.sound`.
- All other listed theorems use exactly the three standard axioms.

## Final files (this folder)

None of these files assumes a fixed-point theorem or the existence of equilibrium.
Proposition and theorem numbers are those of the note.

| File | What is proved, in plain words |
|---|---|
| `NashExistence.lean` | The fixed-point theorem for continuous maps of the probability simplex into itself (`Tri.simplex_fixed`), proved by a combinatorial argument with flags and signed counts, and from it the existence of a mixed Nash equilibrium in every finite game with real payoffs (`Tri.nash_profile`). This is an independent proof, not a transcription of Brouwer's degree argument. |
| `PredictedTies.lean` | Proposition 2 in abstract form: when a game has a unique equilibrium and that equilibrium uses every action, optimizing against the forecast restricts nothing, while requiring the predicted payoff ties (or full payoff scores) to be accurate identifies the forecast exactly. |
| `ReturnsAndBeliefs.lean` | The three-signed-action game: its unique equilibrium is strict, yet beliefs at any total-variation distance from it give exactly the same returns. |
| `WeakConformity.lean` | Weak conformity coincides with Nash equilibrium; ties, solvability and strong solutions; Nash's Example 1 forecast (9/16, 7/17) and the payoff ties it produces. |
| `StrictEquilibriumBeliefs.lean` | The H/T/Safe game: the unique equilibrium is strict, and the sharp threshold relating the calibration error of beliefs to the parameter d. |
| `BalanceAndDominance.lean` | The algebraic steps in the proof of Theorem 3 (namespace `Tilt`) and the step of the dominance argument on pp. 292-293 of Nash (1951) (namespace `Dominance`). |
| `NashMapIdentities.lean` | Identities of Nash's maps of 1950 and 1951: the best-reply face, the sum-of-squares identity for the 1951 update, and that a profile is fixed exactly when no player gains by deviating. Pure algebra over any linearly ordered commutative ring; no topology. |
| `WeakMesh.lean` | The weak-mesh example: the piecewise-linear interpolant of Nash's gain map has the spurious fixed point (2/5, 1/2) while the true fixed point is (1/3, 1/2), with gain 1/10, and the mesh facts used. |

## Historical reconstructions (`historical/`)

These files check individual steps of the original existence arguments of Nash and of
Brouwer's fixed-point proofs. They are kept for the record; the note's conclusions do not
rest on them. Several theorems are **conditional**: they take a fixed-point or degree
statement as an explicit hypothesis of the theorem (it appears in the theorem statement,
never as a Lean `axiom`).

| File | What is proved | Conditional on |
|---|---|---|
| `ProofLogic.lean` | The inference steps of Nash's original proof paragraphs (PNAS 1950, Annals 1951, dissertation), as finite algebra over a commutative ring. | No fixed-point hypothesis; the topology is not formalized. |
| `PureToMixed.lean` | The extension from pure to mixed strategies of Nash (1951, pp. 286-287): existence, determination and uniqueness of the multilinear extension. | None. |
| `FixedPointReductions.lean` | Nash's three existence arguments reduce to fixed-point theorems: from Kakutani's theorem (1950) and from Brouwer's theorem (1951 and dissertation) to an equilibrium. | `KakutaniOn` / `BrouwerOn`, stated as explicit hypotheses. |
| `OriginalProofs.lean` | Checks of the original fixed-point arguments: the limit step from fine interpolants to a fixed point of a correspondence (Kakutani), Brouwer's hemisphere argument, and their composition. | `BrouwerOn`, `Interpolants` and `DegreeFacts` (properties of a degree function on spheres), stated as explicit hypotheses. |
| `DegreeChecks.lean` | Finite signed counts of labeled facets on a closed triangulation and their invariance under small changes; the reflection homotopy used near a cap. | Finite hypotheses stated in each theorem (for example, that the triangulation's boundary cancels); no topological degree theorem. |
| `FixedInterior.lean` | Signed counts of cells covering a regular interior point agree for two nearby labelings. | Finite hypotheses on the cells (matching, regularity, small oscillation), stated in each theorem. |
| `MeshHypotheses.lean` | Conditions on a mesh under which the signed count is well defined and agrees for nearby data, and a common ordinary test point for countably many cells. | Mesh hypotheses (injective cells, unique neighbors, cancelling orientations), stated in each theorem. |
| `VertexRepair.lean` | Moving vertex images slightly to make a cell ordinary changes neither coverage nor the signed counts. | Finite hypotheses on the cells, stated in each theorem. |

## Names

Namespaces as in the files: `Tri`, `Origin`, `Beliefs`, `Forecast` and `PrintedOne`,
`SafeGame`, `Tilt` and `Dominance`, `Nash`, `MeshTest` and `NashMesh`; in `historical/`:
`ProofLogic`, `PureToMixed`, `FPReduction`, `Original`, `DegreeCheck`, `Interior` (used
by two files), `Repair`.
