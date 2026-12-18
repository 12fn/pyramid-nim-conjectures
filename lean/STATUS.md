# Pyramid Nim, n = 14: Lean 4 kernel check, 2026-12-18

Paper: Curran, Gray, Locke, Low, "Pyramid Nim", INTEGERS 22 (2022) #G2.
The paper's definitions mapped to the Lean ones: `faithfulness.md`.
Rebuild: `FC=<Lean 4.33.1 + Mathlib project> ./build.sh`. Runtime and peak memory are at the end of this file.

## What is kernel-checked (Lean 4.33.1 + Mathlib, `decide +kernel` only)

All theorems are in `PyrNim/Main.lean`. The statements use only the honest definitions in
`PyrNim/Game.lean` and `PyrNim/Pyramid.lean`. Each `#print axioms` is exactly
`[propext, Classical.choice, Quot.sound]`.

* `not_conjecture3 : ¬ Conjecture3`. Witness: `Gr_M_14_13_10 : Gr (M 14 13 10) = 15`, where the
  conjecture says 11.
* `conjecture3_fails_14`: all four failures at n = 14. Gr(M_14(13,10)) = 15 (conjectured 11),
  Gr(M_14(13,11)) = 11 (conjectured 10), Gr(M_14(13,12)) = 12 (conjectured 13),
  Gr(M_14(13,13)) = 10 (conjectured 12).
* `Gr_T14 : Gr (T 14) = 13` (stretch goal) and `not_theorem6Conclusion`. The conclusion of
  Theorem 6, Gr(T_n) = n for even n, fails at n = 14.
* `not_conjecture1`. Witness: `Gr_T14_2 : Gr (Ttrunc 14 2) = 10`, where the conjecture says 12
  (n = 14, k = 6). Also `Gr_T14_1 : Gr (Ttrunc 14 1) = 10`, conjectured 12.
* Checks that Definition 9 is read correctly:
  * `M_14_13_10_two_moves`: M_14(13,10) is T_14 after two legal moves, the top square and then
    the right-edge squares of rows 1 to 3.
  * `options_T14`: the options of T_14 are exactly M_14(13, ℓ) and their mirror images. The
    paper's proof of Theorem 6 says the same.
* Proved for every n, not only n = 14: `move_pos_iff` (`PyrNim/Moves.lean`). From T_n minus a
  Young diagram, the moves are exactly the row moves and the column moves, because an undominated
  directed path never turns.
* `Gr_pos_of_bit`: for every one of the 9,694,845 positions reachable from T_14, the Grundy
  value is the one recorded in the certificate.

## How (design)

* **Honest definitions.**
  * `Undominated`, `IsDirPath` and `Move` follow Section 2 of the paper.
  * `grundy` is the mex of the options' values (Definition 2), by well-founded recursion on the
    number of vertices.
  * T_n is built from a geometric "sits partially on top of" (Definition 3).
  * `Ttrunc` is Definition 6 and `M` is Definition 9.
* **Certificate.** For each value v = 0..19, `bv v` is a bitmap over the lexicographic ranks of
  the Young diagrams (`data/B*.bin`, 1.2 MB each). It is produced by the untrusted generator
  `gen/mkdata.cpp`. The full table equals `../verify/cert/G14.bin.gz`; both have sha256 `b9d6f09e…`.
* **Kernel checks.**
  * `PyrNim/Check00..19.lean` contain one `decide +kernel` each. Each is a bit-parallel identity
    on natural numbers with 9.7 Mbit: for value v, no position of `bv v` has an option in `bv v`,
    and every position of a larger value has an option in `bv v`.
  * Options are computed for all 1,120 move kinds as a shift by a fixed rank offset, AND a mask.
    The masks are built in the kernel from the block structure of the ranks.
  * `CheckCover.lean`: every rank lies in some bitmap.
  * The kernel evaluates every entry. No entry is trusted.
* **Link to the honest definition.** `PyrNim.Code.sound` (`PyrNim/Sound.lean`) shows that if
  the checks pass, the bit of `rank λ` in `bv v` implies `Gr (pos 14 λ) = v`. It is proved by
  strong induction on the number of squares, from `move_pos_iff`, the rank arithmetic and the
  mask semantics. Every property of the rank table that it uses is checked by `decide`.
* **Independent replay.** `build.sh` replays every PyrNim declaration through the kernel a
  second time with `leanchecker`, one module at a time.
* **Mutation test.** A test file (not included in this repository) moved M_14(13,10), rank 4,
  from the value-15 bitmap to the value-11 bitmap. The check for value 11 was then rejected by
  the kernel.

## What is computer-checked outside Lean only

* All the other values in `../verify/REPORT.md`. This includes n = 16, 18 and 20, where
  Theorem 6's conclusion and Conjecture 3 also fail, and Conjecture 2 for odd n ≤ 19. None of
  these is kernel-checked here.

## Gaps and caveats (honest list)

1. **Only n = 14 is kernel-checked.** It is the smallest counterexample. The move
   characterization is proved for all n. The rank table, the masks and the checks are
   specialized to n = 14.
2. **Trusted base.**
   * The Lean kernel, including its GMP-accelerated `Nat` operations (`land`, `lor`, shifts,
     `beq`). These do all of the heavy lifting here.
   * The Mathlib checkout, which is used read-only.
3. **The data loader is a metaprogram.** `PyrNim/Load.lean` is an `elab` command that reads
   `data/B*.bin` at build time and adds `def B.. : ℕ := <literal>`. It cannot affect soundness:
   the soundness theorem assumes nothing about the literals, and a wrong literal only makes a
   kernel check fail. Still, it is code that runs during the build. The literals are not
   written in the source because Lean parses numerals quadratically.
4. **Interpretation.**
   * "Sits partially on top of" is formalized as: the row directly below, with horizontal
     overlap of positive length.
   * The left and right sides in Definition 9 are taken to be the left and right edges.
   * `options_T14` and `M_14_13_10_two_moves` support this reading, but it is still a reading.
   * Positions are vertex sets of T_n, so a digraph is its subdigraph induced on the remaining
     squares, which is how the paper uses it.
   * Grundy invariance under isomorphism (the mirror image) is not proved. It is not needed.
5. **Scope of the refutations.**
   * Theorem 6 is conditional on Conjectures 2 and 3, so only its conclusion is refuted.
   * Conjecture 2 is not addressed.
   * `Conjecture3` in Lean also covers n = 2, where Definition 9 (n ⩾ 3) does not define M_n.
     This is irrelevant to the witness n = 14.
6. **Resources.**
   * Each `CheckNN` file needs about 21 GB of RAM in the kernel. The files run one at a time,
     on one core.
   * Do not run `leanchecker` on all modules at once. It checks them in parallel, and on
     2026-12-18 a first attempt reached 139 GB and was OOM-killed. `build.sh` now replays one
     module at a time.

## Files

* `PyrNim/Game.lean`: the generic game, mex and Grundy value.
* `PyrNim/Pyramid.lean`: T_n, T_n^j, M_n(k,ℓ), Young positions and moves.
* `PyrNim/Moves.lean`: the move characterization.
* `PyrNim/Code.lean`: the efficient checker. `PyrNim/Load.lean` and `PyrNim/Data.lean` load the
  data.
* `PyrNim/Sound.lean`: the link lemma.
* `PyrNim/Check*.lean`: the kernel checks.
* `PyrNim/Main.lean`: the results and the conjecture statements.
* `gen/`: the untrusted generator.
  * `game.h` and `mkdata.cpp` produce the data.
  * `size.cpp` and `reach.cpp` were used to show that a sparse certificate would be no smaller.
    Proof trees from M_14(13,10) need about 9.2 M claims, so the full table is used.
* `lc.sh` checks a single file. `build.sh` does a full rebuild. `faithfulness.md` maps the
  definitions to the paper.

## Build record

Final run, 2026-12-18, command `./build.sh`:

* `EXIT 0`, wall clock 7 min 51 s.
  * Generator and Lean compile: about 3 min 50 s. Each `CheckNN` takes 8–9 s.
  * `leanchecker` replay of all 29 modules: 242 s.
* Peak memory of one process: about 16 GB as reported by `time -v` for `build.sh`. A single
  `CheckNN` measured on its own peaked at about 21 GB.
* Disk: the directory is 59 MB in total.
* The axioms of every main theorem are `[propext, Classical.choice, Quot.sound]`.
* The scan for forbidden constructs (sorry, admit, native_decide, axiom, implemented_by, extern)
  found nothing.
* `REPLAY=0 ./build.sh` skips the leanchecker replay.

## Independent re-run (2026-12-18)
A clean rebuild in a separate directory: data regenerated from `gen/mkdata.cpp` (byte-identical to this copy), all 29 modules compiled, and all 29 replayed through `leanchecker`. EXIT 0 in 436 s.
The forbidden-construct scan is clean, and all 14 axiom lines are [propext, Classical.choice, Quot.sound].
`Game.lean` (Undominated, IsDirPath, Move, grundy = mex) and `Pyramid.lean` (SitsOn, T, Ttrunc, M) were read against the paper. `Conjecture1` and `Conjecture3` in Main.lean match the paper's text.
`Load.lean` only adds safe `defnDecl`s with raw nat literals, so the kernel checks them.
