# Counterexamples to three conjectures on Pyramid Nim

**BLUF.** S. J. Curran, D. Gray, S. C. Locke and R. M. Low, "Pyramid Nim", *Integers* 22 (2022),
Paper G2, stated three conjectures on the Grundy values of the triangular pyramid T_n and of the
digraphs T_n^j and M_n(k, l) derived from it. All three are false. Conjectures 1 and 3 first fail
at n = 14, where Gr(T_14) = 13 rather than 14; these n = 14 values are proved in Lean 4 with Mathlib
and checked by the Lean kernel. Conjecture 2 first fails at n = 21. That result is computer-assisted:
three separately written exact programs agree on it, and it is not formally verified. Status:
preprint draft, not peer reviewed.

Author: Finnegan Norris, Independent researcher.
Paper: [`paper/paper.pdf`](paper/paper.pdf) (source `paper/paper.tex`).

## Main results

Notation follows Curran et al. Gr is the Sprague-Grundy value. T_n^j is T_n with its top j rows
removed (their Definition 6). M_n(k, l) is T_n with its left edge shortened to k squares and its
right edge to l squares (their Definition 9, read as in Section 2 of the paper).

**Theorem.**

1. Gr(M_14(13, 10)) = 15, whereas Conjecture 3 predicts 11. Hence Conjecture 3 is false.
2. Gr(T_14^2) = 10, whereas Conjecture 1 (with n = 14, k = 6) predicts 12. Hence Conjecture 1 is
   false.
3. Gr(T_14) = 13. Hence the conclusion of Theorem 6 of Curran et al. (Gr(T_n) = n for even n)
   fails at n = 14. Their Theorem 6 is conditional on Conjectures 2 and 3, so it is not itself
   contradicted.
4. Gr(M_21(8, 8)) = 4, whereas Conjecture 2 predicts 1. Hence Conjecture 2 is false. The full
   diagonal is Gr(M_21(k, k)) = 4, 5, 0, 4 for k = 8, 9, 12, 13 and 1 for every other k <= 19.

The conjectured statement Gr(T_n) = 1 for odd n is still open. It holds for every odd n <= 21.

Two structural lemmas make the computation possible, and both are proved for every n in the paper.
The positions reachable from T_n are exactly T_n minus a Young diagram contained in a staircase,
so there are Catalan(n+1) of them. A legal path never changes direction, so every move lengthens
one row or one column of that diagram. The second lemma is also proved in Lean for every n
(`move_pos_iff` in `lean/PyrNim/Moves.lean`).

## Verification status

| Claim | How it is verified |
|---|---|
| Parts 1-3 (n = 14): Gr(M_14(13, l)) = 15, 11, 12, 10 for l = 10..13; Gr(T_14^1) = Gr(T_14^2) = 10; Gr(T_14) = 13; negations of Conjectures 1 and 3 and of the conclusion of Theorem 6 | Lean 4 kernel-checked (`lean/`). Standard axioms only (`propext`, `Classical.choice`, `Quot.sound`); no `sorry`, no `native_decide`. The full table of all 9,694,845 positions reachable from T_14 is checked entry by entry by the kernel. |
| Lemma on moves (no path turns), all n | Proved on paper and in Lean (`move_pos_iff`). |
| Lemma on positions (Young diagrams, Catalan count), all n | Proved on paper. Confirmed by the literal programs, which do not assume it: (B) for n <= 10 and (C) for n = 5, 8 and 10..15. |
| Part 4 (n = 21): Conjecture 2 fails | Computer-assisted, not formally verified. Programs (A) `verify/pyr.cpp`, (D) `conjecture2/pyrbig*.cpp` and (E) `conjecture2/pyr2.cpp` give the same values; (A) shares no code with (D) or (E). The full table of (D) was checked against the definition by (F) `conjecture2/verify.cpp` for all widths <= 19, and on a random sample of 2 x 10^7 components for widths 20-22. |
| Conjecture 2 holds for every odd n <= 19 | Computer-checked: full definition-level check by (F) of every component of width <= 19. |
| All other values for n <= 20 (Tables in `verify/REPORT.md`) | Computer-checked by (A); (A) = (B) on all positions for n <= 10; (A) = (C) on all positions for n = 5, 8 and 10..15. |
| Values for n = 22 | One program (D) only, plus the sampled check by (F). |
| The reading of Definition 9 | A modelling choice, stated in the paper. Two Lean theorems support it: `options_T14` (the options of T_14 are exactly the M_14(13, l) and their mirror images, as the proof of Theorem 6 of Curran et al. says) and `M_14_13_10_two_moves`. Conjecture 1 and Gr(T_14) do not depend on it. |

No part of this work has been checked line by line by a human referee.

## Guide to this repository

```
README.md            this file
paper/               the paper
  paper.tex          LaTeX source (build with tectonic, see below)
  paper.pdf          compiled draft
  anc/tables.py      re-derives every table of the paper from conjecture2/run22.out (no solving)
verify/              first computation, n <= 20, and the n = 14 certificate
  pyr.cpp            program (A): Young-diagram solver, one byte per position
  brute.py           program (B): literal rule in Python (all directed paths, no pruning)
  validate.py        runs (B) against the paper's proved results and against (A); log: validate.log
  literal.cpp        program (C): literal rule in C++, memoised, own ranking; compares with (A)
  checkcert.py       re-checks the n = 14 table locally with the literal rule of (B)
  analyze.py         builds out/analysis.md from out/n*.txt
  cert/G14.bin.gz    full table of Grundy values for n = 14 (9,694,845 bytes uncompressed)
  out/               outputs: n<N>.txt from (A) for N = 1..20, lit<N>.txt from (C),
                     checkcert14.log, analysis.md, pyr21_methodA.out.gz (program (A) at n = 21)
  REPORT.md          detailed report, rules quoted from the paper, full value tables
conjecture2/         second computation, components up to width 22; Conjecture 2 at n = 21
  pyrbig.cpp, pyrbig2.cpp, pyrtab.h   program (D): component solver (pyrbig2 adds matrices,
                                       fingerprints and the sampled check)
  pyr2.cpp           program (E): separately written component solver
  verify.cpp, verifyfn.h              program (F): definition-level checker of a component table
  run17.out, run21.out, run22.out, pyr2_21.out, verify19.out          recorded outputs
  reduction.py, expl*.py, pt.py, fam.cpp, symw.cpp                     exploration (not needed for any claim)
  notes.md           notes: lemmas argued on paper, ranges checked, open questions
lean/                Lean 4 + Mathlib formalisation of parts 1-3 (n = 14)
  PyrNim/Game.lean     the game: undominated set, directed path, move, mex, Grundy value
  PyrNim/Pyramid.lean  T_n, T_n^j, M_n(k, l), Young-diagram positions
  PyrNim/Moves.lean    move characterisation for every n
  PyrNim/Code.lean     the bit-parallel checker; Load.lean, Data.lean load the bitmaps
  PyrNim/Sound.lean    soundness: passing checks imply the stated Grundy values
  PyrNim/Check00..19.lean, CheckCover.lean   the kernel evaluations (one decide +kernel each)
  PyrNim/Main.lean     main theorems, conjecture statements, #print axioms
  gen/                 untrusted generator of the bitmaps (mkdata.cpp, game.h); size.cpp, reach.cpp
                       were used to show a sparse certificate would not be smaller
  data/ptab.txt        rank table written by the generator (the bitmaps data/B*.bin are regenerated)
  build.sh, lc.sh      full rebuild / single-file check
  faithfulness.md      the paper's definitions quoted next to the Lean definitions
  STATUS.md            what is kernel-checked, trusted base, caveats, build record
CITATION.cff, LICENSE, LICENSE-paper
```

## How to verify

Requirements: a C++17 compiler with OpenMP (g++), Python 3 (standard library only), and for the
formal part Lean 4.33.1 with Mathlib. Times below are wall-clock times measured on a 32-core
x86-64 machine; they will vary.

### Formal verification (parts 1-3)

The scripts compile each file directly with `lean` inside an existing Mathlib project. Set `FC` to
a directory containing a Lean 4.33.1 + Mathlib project in which `lake env` works (for example a
fresh `lake new <name> math` project pinned to `leanprover/lean4:v4.33.1`, after
`lake exe cache get`):

```sh
cd lean
FC=/path/to/mathlib-project ./build.sh            # full rebuild plus leanchecker replay
FC=/path/to/mathlib-project REPLAY=0 ./build.sh   # without the leanchecker replay
```

`build.sh` compiles `gen/mkdata.cpp`, regenerates `data/B00.bin .. B19.bin` (24 MB), compiles all
29 modules in dependency order into `olean/`, prints the axioms of the main theorems, scans the
sources for forbidden constructs (`sorry`, `admit`, `native_decide`, `implemented_by`, `extern`,
`axiom`) and, unless `REPLAY=0`, replays every module through `leanchecker` one at a time.
`PyrNim/Data.lean` is committed with `<repo>/lean/data/...` placeholder paths; `build.sh`
substitutes the absolute path of `lean/data/` while it runs and restores the placeholders on exit.
To compile a single file by hand with `lc.sh`, substitute the path the same way first.

Expected output: one `built PyrNim.<Module>` line per module, then 14 lines of the form

```
'PyrNim.not_conjecture3' depends on axioms: [propext, Classical.choice, Quot.sound]
```

then `forbidden-construct scan: clean`, `leanchecker replay PyrNim.<Module>: OK` for every module,
and a final `total <seconds> s`.

Resources (recorded run, 2026-12-18): about 8 minutes in total, one core, about 16 GB maximum
resident memory for the whole script. Each `CheckNN.lean` needs about 21 GB on its own, and the
files must be compiled one at a time, which `build.sh` does. Do not run `leanchecker` on all
modules at once: it checks them in parallel and needs more than 100 GB. The main theorems are in
`lean/PyrNim/Main.lean`; `lean/faithfulness.md` maps every definition to the text of the paper.

### Computations (part 4 and the tables)

All commands are run from the directory named. Expected outputs are the files already in the
repository; the `time=` fields and the `moves=` work counters of (D) differ from run to run.

```sh
cd verify
g++ -O2 -march=native -o pyr pyr.cpp && g++ -O2 -o literal literal.cpp
for n in $(seq 1 18); do ./pyr $n > new_n$n.txt; done   # compare with out/n$n.txt (n <= 18: about 3 min)
python3 validate.py 10              # (B) vs the paper and vs (A); compare with validate.log (7 s)
python3 analyze.py                  # rewrites out/analysis.md from out/n*.txt (seconds)
./pyr 14 dump cert/G14.bin          # sha256 b9d6f09eb2ce978bce0e60457f76223213e5c769cf29b807417d1974242bd694
./literal 14 cert/G14.bin           # last line: COMPARE states=9694845 mismatches=0 non-Young=0 (about 50 s)
python3 checkcert.py 3000           # local mex checks with the literal rule; compare with out/checkcert14.log (about 4 min)
```

`checkcert.py` reads `cert/G14.bin` if present, otherwise `cert/G14.bin.gz`. Program (A) needs one
byte per position: n = 19 takes about 7 minutes and 6.6 GB, n = 20 about 25 minutes and 24.5 GB,
n = 21 about 82 minutes and 89 GB (output in `out/pyr21_methodA.out.gz`).

```sh
cd conjecture2
for p in pyrbig pyrbig2 pyr2 verify; do g++ -O2 -march=native -fopenmp -o $p $p.cpp; done
./pyrbig 19 6 - tab19.bin 19 > new19.out   # (D) up to n = 19, writes tab19.bin (656 MB); about 2 min
./pyr2 19 6 > pyr2_19.out                  # (E) up to n = 19; fingerprints equal pyr2_21.out lines 1-19
./verify tab19.bin 19 6 0                  # (F) full check, widths <= 19: compare verify19.out (about 35 min)
./pyrbig 21 6 - tab19.bin 19 > run21.out   # (D) n = 21: about 9 GB, 25 min on 6 cores
./pyr2 21 6 > pyr2_21.out                  # (E) n = 21: about 9 GB, 18 min
./pyrbig2 22 6 tab19.bin > run22.out       # (D) n = 22 with matrices and sampled (F) check: 33 GB, 95 min
python3 ../paper/anc/tables.py run22.out   # re-derives every table of the paper from the log
```

In `run21.out` and `run22.out` the line for n = 21 ends its Conjecture 2 field with
`Conj2 M(k,k) k=0..n-2: 1 1 1 1 1 1 1 1 4 5 1 1 0 4 1 1 1 1 1 1 ; M(n-1,n-1)=0 Conj2 FAILS`.
The second argument of each program is the number of threads.

## How to build the paper

```sh
tectonic paper/paper.tex
```

This writes `paper/paper.pdf` (9 pages). Tectonic downloads its TeX bundle on first use.

## Prior work and credit

**Prior-work audit (audited 19 December 2026).**

No prior refutation of [Curran–Gray–Locke–Low’s three conjectures](https://math.colgate.edu/~integers/wg2/wg2.pdf#page=12) (2022) surfaced, but the citing-work search was incomplete and one index missed a [known citation](https://arxiv.org/pdf/2611.16153#page=2). So we state novelty only as far as that search went.

The game, the digraphs T_n^j and M_n(k, l), Theorems 1-6 and all three conjectures are due to
S. J. Curran, D. Gray, S. C. Locke and R. M. Low, "Pyramid Nim", *Integers* 22 (2022), Paper G2,
doi:10.5281/zenodo.10999630. Their paper is not redistributed here. The conjectures were well
supported by the data available to them: Conjectures 1 and 3 hold for every n <= 13 and
Conjecture 2 for every odd n <= 19, and the smallest counterexamples require searches over about
10^7 and 10^11 positions. Y. Binyamin and E. Kniffen (arXiv:2611.16153) independently studied the
same game under the name Pyranim, counting positions up to isomorphism; they do not compute Grundy
values. We found no other work on these conjectures.

## What remains open

- Is Gr(T_n) = 1 for every odd n? True for odd n <= 21. The route through Conjecture 2 is closed
  from n = 21 on.
- For odd n, do the bottom m rows of T_n always have value m mod 2 (the odd half of Conjecture 1)?
  True for odd n <= 21.
- For even n and fixed m, is Gr(T_n^{n-m}) = 2 floor(m/2) for all n >= m? Proved by Curran et al.
  for m <= 3; true for m <= 9 and even n <= 22. Is Conjecture 3 true for each fixed k (true for
  k <= 7 and even n <= 22)?
- Even n: Gr(T_n) for n = 2, 4, ..., 22 is 2, 4, 6, 8, 10, 12, 13, 16, 10, 9, 10. Is Gr(T_n) = n
  for infinitely many even n?
- Formal verification of the n = 21 counterexample. A full check of the width-21 table by (F) is
  feasible but was not done.

## AI-use disclosure

The proofs, the programs, the cross-checks and the Lean formalisation in this repository, and the
first draft of the paper, were produced by AI agents (Anthropic's Claude models) under the
author's direction. The author chose the problem, directed the work and set the verification
requirements. Correctness does not rest on the agents' own claims: the n = 14 results are checked
by the Lean kernel, and the n = 21 result rests on the agreement of separately written programs and
an independent definition-level checker, all included here so that anyone can re-run them. No
human mathematician has refereed this work.

## How to cite

```bibtex
@misc{Norris2026PyramidNim,
  author       = {Norris, Finnegan},
  title        = {Counterexamples to three conjectures on Pyramid Nim},
  year         = {2026},
  note         = {Preprint draft, not peer reviewed},
  howpublished = {\url{https://github.com/12fn/pyramid-nim-conjectures}}
}
```

See also `CITATION.cff`.

## License

Code, Lean sources, scripts and data: Apache License 2.0 (`LICENSE`), copyright 2026 Finnegan
Norris. Paper text (`paper/`): CC BY 4.0 (`LICENSE-paper`).
