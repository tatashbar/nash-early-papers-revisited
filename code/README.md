# Programs for "Nash's Early Papers Revisited"

Every program here is plain Python, version 3.10 or newer, using the standard library
only. Nothing needs to be installed. Arithmetic is exact (fractions, integers, or an exact
quadratic field) unless a program says otherwise; floating point appears only in printed
decimals and in the optional illustration at the end.

Run all programs and compare their output with the saved copies in `../outputs`:

    python run_all.py

`run_all.py` runs each program with the same interpreter, compares its standard output
with `../outputs/<name>.txt`, prints one line per program and a final count, and exits
with status 0 only if every output matches. One full run takes about three minutes (the times
below were measured with Python 3.11, one program at a time).

To run one program, use `python <name>.py` from this folder. Assertions must be enabled
(do not use `python -O`); most programs stop with a message if they are not. The programs
also run in isolated mode (`python -I <name>.py`).

Sections, theorems and tables below are those of the note (Theorem 1, Proposition 2,
Theorem 3 and Proposition 4 share one counter). Four longer proofs used by the note are
in `../proofs`; they are named below where a program concerns them.

## What the programs do not do

- **Some entries of Table 3 are supported by the note, not by a program.** Rows 5, 6, 11,
  12, 13 and 16 of Table 3 are supported by the arguments in the note.
  `strategic_tests.py` prints a line for each of them, but for these rows it only restates
  the arithmetic of the example; it does not verify the general statement.
- **The residual bound is tested for small games only.** `residual_bound.py` tests the
  lower bound of Theorem 1 on an exact grid for players with 2, 3 and 4 actions, and checks
  the two examples exactly. The bound for larger numbers of actions rests on the proof in
  the note.
- **Finite checks do not replace proofs.** Grid searches and truncations test formulas and
  find counterexamples; they do not by themselves establish statements about continuous
  strategy sets, infinite families or limits. Where a program prints a remark of this
  kind, the general statement is proved in the note or in the file of `../proofs` named
  in the table below.

## Data files

`payoffs.csv` (used by `one_cell_transfer.py`) and `five.csv`, `seven.csv` (used by
`singular_examples.py`) are payoff tables of the examples. Each program rebuilds its table
and checks that the file on disk is byte-for-byte identical; if a file is missing, the
program writes it.

## The programs

| Program | Time | What it computes | Supports |
|---|---|---|---|
| `paper_checks.py` | 0.5 s | Table 5 with rational arithmetic and half-up rounding, cross-checked by an independent convolution; 800 high-precision checks of the mixtures attaining the bound of Theorem 1; the step-size example 4/409; selected poker amounts; the experimentation bound -9/80. | Table 5 ("How much does symmetry cost?"); Theorem 1 ("A sharp test of approximate fixed points") |
| `residual_bound.py` | 4.0 s | The two examples of Theorem 1 (mass moved 4/15 and 4/409) and 10,000 exact grid tests of its lower bound for 2 to 4 actions. | Theorem 1, "A sharp test of approximate fixed points" |
| `limit_map_controls.py` | 6.5 s | Exact checks of the identities of Nash's 1951 map on all 2x2 games with entries -1, 0, 1 and on 242,630 small cases; the limiting best-reply map in the dominance and zero-sum examples. | "What the existence proofs require" (Three routes to a fixed point) |
| `poker_solo_equilibrium.py` | 4.0 s | Nash's 1951 three-person poker example in the field Q(sqrt 321): the equilibrium parameters, the three payoffs, the printed expression for player III and its discrepancy 0.01452; all 256 plans per seat with 9, 25 and 2 tied best plans. Also checks Nash's Example 3, label duplication and the modular example. | "Poker, where equilibrium and a guarantee part company" (A slip in a payoff formula of the solo example); Table 3 row 8 |
| `poker_plan_fibers.py` | 2.9 s | The set of full-plan equilibria behind the behavioral equilibrium: class sizes, fiber dimensions 7 + 22 + 0 = 29 and 640 vertices. Uses `poker_solo_equilibrium.py`. The proof that this set is an isolated component, including the boundary case the program does not test, is in `../proofs/poker_equilibrium_component.md`. | "Poker, ..." (Which object could be unique?) |
| `poker_security.py` | 16.0 s | Exact certificate of the three individual security levels for every ante of at least four bets: 3 x (65,536 + 256) inequalities with polynomial slack whose coefficients are all nonnegative. | "Poker, ..." (A guarantee that does not hold under the published rules) |
| `poker_bluff_seat1.py` | 30.5 s | The counterexample to footnote 18 (a loss of 1/16 of a bet), the guaranteed interval 3/16 <= x <= 9/16, and the security value -1/6 of seat I. | "Poker, ..." (A guarantee that does not hold under the published rules) |
| `poker_partnerships.py` | 5.7 s | The equal-ante table at two chips per bet: partnership payoffs, the outsider earns -5/44 and 1/32 under the corrected prescriptions, against 5/44 and 3/8 under the printed ones. | "Poker, ..." (The equal-ante table at two chips per bet) |
| `poker_coalition_values.py` | 31.6 s | Exact values -1/6, -5/44, 1/32 for each sole opponent under the coalition rules, with two different optimal coalition strategies in each case. | "Poker, ..." (The equal-ante table at two chips per bet) |
| `bargaining_threat.py` | 1.1 s | Finite truncations of the threat example, their gaps to the supremum, the improvement 1/12 at the limiting rank, and the off-path re-encoding gain 3b/8. | "A boundary case in the later bargaining theory" (What fails without joint continuity); "Poker, ..." |
| `strategic_tests.py` | 1.8 s | One block per row of Table 3 except rows 1 and 8 (which have their own programs); Table 4 (equilibrium sets of Nash's six examples). See the caveat above for rows 5, 6, 11, 12, 13 and 16. The properties of the set of strategies that are not strictly dominated (row 4) are proved in `../proofs/dominance_and_nerve.md`, not by this program. | Table 3; Table 4 ("Printed slips and the propositions they leave intact"); "Selection, sensitivity and the cost of extra assumptions" (Additional strategic tests and their limits) |
| `majority_path.py` | 4.2 s | The six example games again; the regret cost on the majority path, minimum joint jump 1 - 2^-n for n = 2, 4, 6, 10; Lipschitz budgets. The proof of min J = 1 - 2^-n for every even n is in `../proofs/majority_path_jump.md`. | Proposition 4 and "What changes on the solvable domain?", both in "Selection, sensitivity and the cost of extra assumptions" |
| `balance_bound.py` | 11.9 s | Theorem 3 on 273,368 exact grid profiles, including the equality cases. | Theorem 3, "How much does symmetry cost?" |
| `balance_regret.py` | 5.7 s | The balance value B and the regret r(d) at d = 1/3 for several even populations; a grid check of a conjectured extension (no violation). | "How much does symmetry cost?" |
| `forecast_learning.py` | 2.4 s | Nash's Example 1 forecast (9/16, 7/17), values -5/17 and 1/2, gain 7; identical histories; the minimax information cost; the experimentation bound -9/80. | "What an equilibrium forecast assumes" (The test in Nash's own first example); "Can rational experience generate accurate returns?" |
| `private_records.py` | 1.7 s | The periodic private-record example, classification error 1/k. | "Can rational experience generate accurate returns?" (Even a long private record can mislead) |
| `private_means.py` | 0.3 s | The private-means table and the gain m(m-1)/(m+1)^2. | "Can rational experience generate accurate returns?" (Even a long private record can mislead) |
| `returns_beliefs.py` | 0.5 s | The three-signed-action game: returns (-2, 0, -1), the rank condition, and equal returns at any total-variation distance. | "What an equilibrium forecast assumes" (Accurate returns can leave beliefs entirely wrong) |
| `strict_equilibrium.py` | 5.8 s | The H/T/Safe game: strict margins, the joint probability d^2, total-variation bounds, at d = 1/100. | "What an equilibrium forecast assumes" (Even a strict equilibrium may predict the wrong population) |
| `cyclic_labels.py` | 2.0 s | The cyclic-labels family: probability of (Safe, Safe) and the gain per player. | "What an equilibrium forecast assumes" (Even a strict equilibrium may predict the wrong population) |
| `one_cell_transfer.py` | 0.4 s | Two games that differ in one cell by a transfer below 4e-12 while equilibrium payoffs move from about 0.015 to about 0.985. Uses `payoffs.csv`. | "Selection, sensitivity and the cost of extra assumptions" (Additional strategic tests and their limits) |
| `nash_map_cycles.py` | 2.5 s | Two-cycles of Nash's 1951 map with independent players, including a three-player family with gain 0.99 at 800 actions. | "Selection, sensitivity and the cost of extra assumptions" (Additional strategic tests and their limits) |
| `thesis_bound.py` | 6.4 s | Exact tests of the three proof mechanisms on small games; the sharp finite bound is attained for every size and scale tested. | "What the existence proofs require" (Three routes to a fixed point) |
| `singular_examples.py` | 0.6 s | The seven-player sign example (-(2q^2 - 1)^3, Jacobian rank 6 of 7) and its five-player variant. Uses `seven.csv` and `five.csv`. | "What the existence proofs require" (What an incomplete numerical search can miss) |
| `weak_mesh.py` | 11.8 s | The weak-mesh example: true fixed point (1/3, 1/2) against the piecewise-linear candidate (2/5, 1/2), gain 1/10, for meshes up to 128. | "What the existence proofs require" (Testing the inherited topology) |
| `demand_smoothing_illustration.py` | 2.8 s | Optional numerical illustration (floating point). No number of the note depends on it. The proof is in `../proofs/demand_smoothing_proof.md`. | "A boundary case in the later bargaining theory" (Why a unique product maximum cannot establish unique play) |

Total for all 26 programs: about 165 to 175 seconds.
