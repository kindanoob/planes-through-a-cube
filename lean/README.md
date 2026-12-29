# At least 0.6055n − 36 planes, in Lean 4

Cut the cube [0,n]³ into n³ unit cells. P(n) is the smallest number of planes that together go through the inside of every cell. This folder has proofs, checked by Lean, that for every n

- **P(n) ≥ 0.6055 n − 36** (better for large n, from about n = 1174 on),
- **P(n) ≥ 0.5825 n − 9** (better for smaller n).

These are both parts of the theorem in `PROOF.md`.

## How to check it

Install Lean (elan), then run in this folder:

```
lake exe cache get
lake build
```

On Windows, use a folder with a short path, for example `C:\cube`. Otherwise the build can fail, because some file names get longer than 260 characters.

The first command downloads the finished Mathlib. The second one takes about five minutes on a computer with 4 cores. Most of that is one search over about 5.9 million boxes. At the end it lists the axioms:

- for the first limit, `P_1000` and `P_10000`: `propext`, `Classical.choice`, `Quot.sound` and `Cube.check32._native.native_decide.ax_1_1`,
- for the second limit: the same three and `Cube.check8._native.native_decide.ax_1_1`.

The first three are the usual ones. The last one says that a finite check ran as a compiled program. So for this one step you trust Lean's compiler, the C compiler that it uses and Lean's runtime library, not only its small kernel. Everything else is checked by the kernel, also the proof that the search covers all planes.

## What to read

To know what is proved, you only need `PlanesThroughCube/Statement.lean` and the end of `PlanesThroughCube.lean`.

| Lean | In plain words |
|---|---|
| `structure Plane`: `a b c t : ℝ`, `ne` | the plane ax + by + cz = t, where a, b, c are real numbers and not all 0. Multiples of the same equation count as different elements; this does not change the smallest number |
| `p.Cuts i j k` | some point (x,y,z) of the plane has i < x < i+1, j < y < j+1, k < z < k+1, so the plane goes through the inside of the cell with lowest corner (i,j,k) |
| `CutAll n planes` | every cell with i, j, k from 0 to n − 1 is cut by one of the planes |
| `P n`: `sInf {K \| …}` | the smallest K such that some K planes cut every cell |
| `planes_ge`, `planes_ge'` | planes that cut every cell are at least 0.6055n − 36 many, and at least 0.5825n − 9 many |
| `P_ge`, `P_ge'` | the same for P(n) |
| `P_le` | P(n) ≤ n |
| `P_spec` | some P(n) planes really cut every cell |
| `P_1000`, `P_10000` | P(1000) ≥ 584 and P(10000) ≥ 6029, the numbers in the table of the main README |
| `P_gt_half` | P(n) > n/2 for n ≥ 110: better than the old limit n/2 |

The weights in `CubeCheck/Data.lean` do not have to be trusted. The theorems do not mention them.

## The proof, file by file

| File | What it does | In `PROOF.md` |
|---|---|---|
| `CubeCheck/Table.lean`, `Data.lean` | the weights of `weights-32.txt` and `weights-8.txt` | Section 0 |
| `CubeCheck/Rounding.lean` | the finite sums for the rounding error | Section 1 |
| `CubeCheck/Box.lean`, `Check.lean` | the search over boxes of planes, with whole numbers only | `second/main.go` |
| `PlanesThroughCube/Tables.lean` | simple facts about the tables | |
| `PlanesThroughCube/Count.lean`, `Core.lean` | the weighted count for one kind of lowest corner | Section 1 |
| `PlanesThroughCube/Ladder.lean` | the rounding: what a ladder can collect | Section 1, "Step 1" |
| `PlanesThroughCube/Sound.lean` | if the search ends, the inequality holds for all real planes of the boxes | Section 3 |
| `PlanesThroughCube/Tilt.lean` | planes that are almost flat | Section 3, Lemma 2 |
| `PlanesThroughCube/OnePlane.lean` | the limit for one plane with 0 < a ≤ b ≤ 1, c = 1 | Lemma 1 |
| `PlanesThroughCube/AnyPlane.lean` | all other planes, by symmetry | start of Section 1 |
| `PlanesThroughCube/Final.lean` | from one plane to the number of planes | Section 2 |
| `PlanesThroughCube/Search.lean` | runs the two finite checks | Section 3 |

The proof works for a table of any size. The number of blocks on each side of the cube, 32 or 8, is a variable `M`.

## Differences from the written proof

- **No integrals.** The integral of the weight over a plane is written as a finite sum of squares.
- **No faces.** The three kinds of lowest corners become a splitting of one interval into three parts. So the plane does not have to be moved away from the corners of cells.
- **The rounding error is split differently.** At heights inside a layer of blocks, Lean goes through all fractions with denominators up to `M`, like the written proof, but it only checks a rounded upper bound for E₁: about 902.61 instead of 902.60 for the first table, and 57.36 instead of 55.16 for the second one. At the few heights between two layers it only uses that the steps of a ladder are at most, or at least, one column wide. For the difference between mean and area (Step 2) it adds up the worst case of every wall, without a ladder. So the part of the error that does not grow with n is larger in Lean than E₀ in `PROOF.md`: about 711 instead of 127 for the first table, and 14.2 instead of 10.8 for the second one. Lean does not check the smaller numbers, but 36 and 9 also hold with the larger ones.
- **Other boxes.** The search divides the planes into boxes in its own way, so the number of boxes is not the same as in the logs of the two other programs.
