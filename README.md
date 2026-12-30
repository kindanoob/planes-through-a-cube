# How many planes cut every small cube?

[![DOI](https://zenodo.org/badge/github/1515102285.svg)](https://doi.org/10.5281/zenodo.25717794)

Take a big cube of cheese, marked as n × n × n small cubes. You cut it with straight cuts (planes). The pieces stay where they are. Every small cube must be cut somewhere through its inside. How many cuts do you need?

n − 1 cuts are enough if n is at least 3. Is it possible with far fewer? This repository proves a new lower limit: **you need at least 0.6055n − 36 cuts, and also at least 0.5825n − 9 cuts, for every n.** For large n, this improves the best limit I could find, which was about 0.5n. The true number is still unknown.

| n | From Ball's theorem: at least | Now: at least | Enough |
|---|---|---|---|
| 1,000 | 501 | **584** | 999 |
| 10,000 | 5,001 | **6,029** | 9,999 |
| very large | about 0.5 n | **about 0.6055 n** | n − 1 |

Before rounding up, the first limit is the better one from n = 1174 on, the second one below that. For every n from 121 on, the second one is better than the old limit, which is n/2 rounded down, plus 1. (The numbers 584 and 6,029 use a slightly sharper form of the first limit: formula (2) in PROOF.md for 992 and 9,984, the nearest multiples of 32 below.)

In section 6 of [Piercing the chessboard](https://arxiv.org/abs/2111.09702) (2021, [published 2023](https://doi.org/10.1137/21M146048X)), Gergely Ambrus, Imre Bárány, Péter Frankl and Dániel Varga extend the question from the flat board to three and more dimensions: how few planes cut all small cubes? For the number of cuts they state a limit of about 4/9 n for large n. But n/2 also follows from their paper, as explained below, so this is the limit to beat. In searches on 28 December 2026 I found no earlier limit for the cube of the form c·n with c larger than 1/2. A search cannot prove that there is none, so please tell me if you know one.

The result was found and proved with extensive help from AI (see [How AI was used](#how-ai-was-used)). It is a [written proof](PROOF.md) together with a computer calculation. Both limits are also [proved in Lean 4](lean/), a program that checks proofs. No mathematician has reviewed the work yet.

## The old limits

**Counting gives about 4/9 n.** For large n, one plane can cut only about 9/4 n² of the n³ small cubes. So you need at least about n³ divided by 9/4 n² planes, which is 4/9 n.

**A theorem on planks gives n/2.** Keith Ball's plank theorem of 1991 shows that fewer than n/2 planes always leave a small cube that they don't even touch. Ambrus, Bárány, Frankl and Varga prove this for the flat board and note that it holds in every dimension. A plane that cuts a small cube also touches it, so at least n/2 cuts are needed. A closer look gives a little more than n/2. This is a short addition here, not a statement from their paper (see the remarks in PROOF.md). It gives the 501 and 5,001 in the table, instead of 500 and 5,000.

![A plane through a cube of 6 × 6 × 6](pictures/section.svg)

*A plane through a cube of 6 × 6 × 6. Each polygon is the cut through one small cube. This plane cuts 79 of the 216 small cubes. Dark: small cubes at the surface.*

## The idea: some small cubes count more

A plane that cuts very many small cubes passes near the middle of the big cube. If all planes do that, it is hard to reach all the small cubes near the surface. This is only a rough picture, and the proof does not use it, but it shows which small cubes should count more.

Give every small cube a number of points, mostly more points near the surface. Choose the points so that the most points that one plane can collect are few, compared with the sum of all points. Then divide the sum by the most points that one plane can collect. This is a limit for the number of planes, too, and a better one. Such points are not a new idea: Ambrus, Bárány, Frankl and Varga already used them for the flat board in [Piercing the chessboard](https://arxiv.org/abs/2111.09702) (2021). Here they are used for the cube.

![The points in some layers of the cube](pictures/weights.svg)

*The points for 0.6055. The big cube is divided into 32 × 32 × 32 blocks (here n is a multiple of 32), and all small cubes in a block get the same number. Darker means more points. The middle of the cube and its corners get none.*

A computer found good points. That is not the proof. The proof is that **no** plane collects too many points, and there are infinitely many planes. The program divides all planes into boxes of similar planes. For each box it computes a limit that holds for every plane in it. If the limit is too high, it divides the box into smaller boxes and tries again. After about 5 million boxes nothing is left. The programs use only whole numbers. Where a division does not come out even, they round in the safe direction, so rounding cannot make a false claim look true.

## Check it yourself

### 1. The exact numbers, in less than a minute

You need Python 3.6 or newer and nothing else. In this folder:

```
python check.py weights-32.txt 0.6055
python check.py weights-8.txt 0.5825
```

This prints the SHA-256 check sum of the file, which you can compare with `logs/sha256.txt`. It checks the symmetry of the points, computes the constants (about 35.84 and 8.09, rounded up to 36 and 9 above) with exact fractions, and tests the integral, the count and Lemma 1 with some planes, most of them random. Claims that are a little too high, like 0.6056 for the first file, fail. Each command ends with `ALL SAMPLE CHECKS PASSED`. This is only a test with samples, so it does not prove the limits. The next step covers all planes.

### 2. All planes

You need a 64-bit C++ compiler with OpenMP and the type `__int128`, for example `g++`. On Windows you can get it from [winlibs.com](https://winlibs.com/).

```
g++ -std=c++17 -O3 -fopenmp -o bound bound.cpp
./bound weights-8.txt 0.5825
./bound weights-32.txt 0.6055
```

On Windows write `.\bound` instead of `./bound`. The first run takes less than a second, the second one about half a minute on 4 cores. Each one ends with `none left: PROVED`. If you claim too much, for example 0.606 with `weights-32.txt`, the program answers with a line that starts with `NOT PROVED`. That can also mean only that the program did not manage to prove the claim.

### 3. The second program

This program in [Go](https://go.dev/) (1.21 or newer) bounds the boxes in another way:

```
cd second
go build -o ../bound2 .
cd ..
./bound2 weights-8.txt 0.5825
./bound2 weights-32.txt 0.6055
```

On Windows write `-o ../bound2.exe` and `.\bound2`. The last run takes about two minutes on 4 cores.

### 4. Both limits in Lean

The folder `lean/` has a proof of both limits that [Lean 4](https://lean-lang.org/) checks. One finite calculation for each limit runs as a compiled program (see below), and Lean's kernel checks everything else. If you have Lean (install it with elan):

```
cd lean
lake exe cache get
lake build
```

On Windows, use a folder with a short path, for example `C:\cube`. Otherwise the build can fail, because some file names get longer than 260 characters.

What is proved in Lean, for the smallest number P(n) of planes that together cut every small cube:

- **P(n) ≥ 0.6055n − 36 for every n**
- **P(n) ≥ 0.5825n − 9 for every n**
- P(1000) ≥ 584 and P(10000) ≥ 6029, the numbers in the table above
- P(n) > n/2 for every n from 110 on, so it is better than n/2
- P(n) ≤ n

`lake build` takes about five minutes on 4 cores, most of it for the first limit.

**Not in Lean:** the older limits by other people, that more than n/2 cuts are needed for n below 110, that n − 1 cuts are enough, and the remarks on how far the two tables and the method can go.

At the end Lean lists the axioms that the proofs use. For each limit, three of them are the usual ones. The fourth comes from `native_decide`: the search over boxes of planes (about 5.9 million for the first limit) and the finite sums for the rounding error run as a compiled program, so for this step you also trust Lean's compiler, the C compiler that it uses and Lean's runtime library. Lean's kernel checks everything else, also that the boxes cover all planes. [lean/README.md](lean/README.md) explains the statement line by line.

## What was known before

- **Bárány and Frankl** proved in [How (not) to cut your cheese](https://doi.org/10.1080/00029890.2021.1901463) (2021) that one plane cuts at most 9/4 n² + 2n + 1 small cubes. The paper asks how many lines cut all squares of a flat n × n board. Their paper [Cells in the box and a hyperplane](https://doi.org/10.4171/JEMS/1252) (2023) studies one plane in every dimension. The section of the cube behind the number 9/4 goes back to work on sections of cubes, see [Aliev](https://arxiv.org/abs/2004.00873).
- **Tyler B. Hughes** ([hexagon:2612.00068](https://hexagonmath.org/2612.00068v1), December 2026) gives the exact number for one plane: ⌊(9n² + 4n − 17)/4⌋ for n ≥ 3, checked with the proof program Lean and not refereed yet. For the number of planes, simple counting still gives only about 4/9 n.
- **The flat board** is older than these papers. In 1980 T. Keller posed the problem to show that n − 1 lines are enough for n ≥ 3, and asked whether n − 1 lines are necessary ([Problem E2862](https://doi.org/10.2307/2320798), *American Mathematical Monthly* 87, page 823). Eyal Ackerman and Rom Pinchasi (*Discrete Mathematics* 313, 2013) heard it from the student Lapid Harel, who asked it independently in 2012. They proved that exactly ⌈2n/3⌉ staircase walks are needed to cover the board. The squares that a line cuts lie on such a walk, so at least ⌈2n/3⌉ lines are needed, too. [Giedrius Alkauskas](https://arxiv.org/abs/2611.12329) (November 2026) tells this history and proves that n − 1 lines are needed if each line has a slope in (−∞, −1] or in (0, 1]. Both kinds may occur together.
- **Ambrus, Bárány, Frankl and Varga** ([Piercing the chessboard](https://arxiv.org/abs/2111.09702), 2021) proved for the flat board that at least 0.7n lines are needed if n is large, with a weighted count, and that n − 1 lines are enough for n ≥ 3. They conjecture that n − 1 lines are also necessary. In section 6 they turn to three and more dimensions. For cutting the cube they give a limit of about 4/9 n for large n. For touching they show that exactly ⌈n/2⌉ planes are needed, in every dimension. The limit ⌈n/2⌉ then also holds for cutting.
- **Keith Ball** proved the plank theorem behind the limit n/2 (The plank problem for symmetric bodies, *Inventiones Mathematicae* 104, 1991).
- **Matić and Radoičić** ([arXiv 2611.19816](https://arxiv.org/abs/2611.19816), November 2026) improved the flat board to about 0.752n for large n, with a computer (preprint, not refereed yet).
- **Varga** ([hexagon:2612.08161](https://hexagonmath.org/2612.08161v1), 26 December 2026) improved it to about 0.75354n for large n, with a computer, and proved that weights alone cannot give more than 0.75355n there (preprint, not refereed yet). The same limit then holds for this method on the cube (PROOF.md, Section 4).

New here, as far as I know, are the weighted count for the cube with explicit numbers for the error, the limits 0.6055n − 36 and 0.5825n − 9, and the calculation that covers all planes. Weighted counting itself is not new.

## Limits

- **No mathematician has reviewed the proof.** The first thing to check is that the statement in `lean/PlanesThroughCube/Statement.lean` says what it should. If you read the written proof instead, start with Lemma 1 in PROOF.md and with whether the programs do what Section 3 says.
- **It is a proof by computer.** The programs check the table of points that you give them. The two programs bound a box in different ways, but they use the same points and the same formula for the weight of a plane. AI wrote both. The Lean proof does not depend on these two programs.
- **The question is not settled.** The true number may be close to n, but I know of no proof. This method gives perhaps 0.61n with more blocks (an estimate), and never more than 0.7536n, if a theorem in Varga's preprint is right (see PROOF.md, Section 4). That is a limit for the method, not for the number of cuts.

## Files

| File | What it is |
|---|---|
| `PROOF.md` | The proof |
| `weights-32.txt`, `weights-8.txt` | The points for 0.6055 and 0.5825. First the number of blocks along one side, then the points of all blocks times 2²⁰, last index fastest |
| `check.py` | Exact checks and constants |
| `bound.cpp` | The calculation for all planes |
| `second/` | The second program, in Go |
| `lean/` | The proof of both limits in Lean 4, with its own README |
| `logs/` | The output of the checking programs, and check sums (SHA-256) of the tables and programs |
| `tools/` | The programs that found the points (need numpy and highspy) and the program that drew the pictures |
| `.gitattributes` | Tells Git not to change the line ends, so that the check sums also match after `git clone` on Windows |
| `LICENSE` | MIT licence: anyone may reuse the files if they keep the notice |

## Credits

- **Gergely Ambrus, Imre Bárány, Péter Frankl and Dániel Varga** raised the question for the cube, found the exact number for touching in every dimension, which gives the limit n/2, and used weights on the flat board.
- **Imre Bárány and Péter Frankl** worked out how one plane cuts the small cubes. **Keith Ball** proved the plank theorem.
- **Ivan Matić, Radoš Radoičić and Dániel Varga** developed the weighted count on the flat board further, and Varga showed almost exactly how far it can go.

## How AI was used

This repository was developed under my direction with extensive assistance from AI: Claude (Anthropic) and OpenAI Codex.

- **Claude** had the idea to use weights on the cube, found the points, and wrote the proof, the Python, C++, Go and Lean code, and these texts.
- **OpenAI Codex** contributed the exact count, which improved our first limit 0.605n − 162 to 0.6055n − 85, the method of `bound.cpp`, the remark P(n) > n/2 and the limits of the method. It also had the idea for a smaller error, which Claude worked out and which gave 0.6055n − 36. Codex checked the proof several times and proved the inequality for all planes again with its own program. The points it found are corrected.
- **I** chose the problem, directed the work, asked for a better limit and for the Lean proof, ran the checks by Codex, and decided what to publish.

A further check of version 1.4 by Claude, in a separate session, with its own programs and a Lean build, found no error in the proof, and its points on the wording are taken into account.

I read the formal problem statement and the proof, ran `check.py` and looked through the code. I did not verify every step of the proof myself. I take full responsibility for this repository.

What is checked by machine:

- `lake build` checks the proof of both limits, and of P(1000) ≥ 584 and P(10000) ≥ 6029, in Lean 4. For the search over boxes of planes and the finite sums for the rounding error, it relies on Lean's compiler, the C compiler that it uses and Lean's runtime library (one `native_decide` axiom for each limit). Lean's kernel checks everything else.
- `check.py` computes the constants of the written proof with exact fractions and tests some of its steps with samples. `bound.cpp` and `second/main.go` check the inequality for all planes.

No mathematician has reviewed it yet.

Author: Evgenii Pavlov
