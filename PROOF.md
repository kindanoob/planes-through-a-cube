# Proof: at least 0.6055n − 36 planes

Cut the cube [0,n]³ into n³ unit cells, where n is a positive integer. A plane *cuts* a cell if it meets the interior of the cell. Let P(n) be the smallest number of planes that together cut every cell.

> **Theorem.** For every n ≥ 1,\
> (a) P(n) ≥ 0.6055 n − 36,\
> (b) P(n) ≥ 0.5825 n − 9.

(b) is better for n ≤ 1173, (a) is better for n ≥ 1174. Both have the same proof with different tables of weights. The proof has three parts: a weighted count with an explicit error (Section 1), the theorem from one inequality (Section 2), and the inequality itself, which a computer checks for all planes at once with whole numbers only (Section 3).

**The idea.** One plane can cut about 9/4 n² cells, so about 4/9 n planes are needed at least. (A better known bound is n/2. It follows from Ball's plank theorem, see README.md.) A plane that cuts so many cells runs near the middle of the cube, and many cells near the surface are far away from it. (This is only a picture that explains the choice. The proof does not use it.) So we give each cell a weight, with more weight near the surface, and keep the largest weight that one plane can get small compared with the total. Then we divide the total weight by the largest weight that one plane can get.

![The weights for part (a) in five of the 32 layers](pictures/weights.svg)

*The weights for part (a) in five of the 32 layers of blocks. Darker blocks have more weight.*

## 0. Weights

Let M ≥ 2 be a power of 2 and h = 1/M. Divide the unit cube [0,1]³ into M³ blocks of side h. Let f ≥ 0 be a function on ℝ³ that is constant inside every block, 0 outside the unit cube and on all walls of the blocks (also on the outer faces of the cube), not 0 everywhere, and that does not change when the coordinates are permuted or when x is replaced by 1 − x. (So it does not change under y → 1 − y and z → 1 − z either.) The file `weights-32.txt` contains M = 32 and then the numbers 2²⁰ f, all of them integers, in the order (0,0,0), (0,0,1), …, so that the last index changes fastest. `weights-8.txt` has M = 8.

Write I for the integral of f, and for a, b ≥ 0 and real t

G(a,b,t) = (1 + a + b) · ∬ f(x, y, t − ax − by) dx dy, over 0 ≤ x, y ≤ 1.

Lemma 1 shows that n² G(a,b,T/n) is the main part of an upper bound for the weight of the cells that the plane z = T − ax − by cuts. (A plane through many corners of cells can cut much less. The proof moves such a plane a little, so that it loses no cell.) For a + b > 0 the walls do not matter here, because the plane meets them only over a set of area 0.

**Lemma 1.** Let n be a multiple of M. Give each unit cell of [0,n]³ the value of f in the block that contains the interior of the cell after shrinking by the factor n. Let S be the supremum of G(a,b,t) over 0 < a, b < 1 and all t. Then the cells that one plane cuts have together a weight of at most

n² S + (n/M) E₁ + E₀.

Here E₁ and E₀ are two numbers that come from the jumps of f. They are defined now.

**The numbers E₁ and E₀.** Let J(i,j,k) be the value of f on block (i,j,k) minus the value on block (i,j,k−1), for 0 ≤ i, j < M and 0 ≤ k ≤ M, where blocks outside the cube count as 0. This is the jump of f in the direction z. Let also J(i,j,k) = 0 if i or j is −1 or M. By the symmetry z → 1 − z we have J(i,j,k) = −J(i,j,M−k).

Take a number d > 0 that is not rational, and a real number p. The M + 1 numbers p, p − d, p − 2d, …, p − Md are the steps of a *ladder*. The step p − kd lies in *column* c if c < p − kd < c + 1. We only look at ladders without whole numbers among the steps. Now let g(r,k,c) be numbers for some rows r, for 0 ≤ k ≤ M and for the columns 0 ≤ c < M. For every row take the ladder that collects the most, and add up over the rows:

\[g\](d) = Σᵣ max over p of Σₖ g(r, k, column of p − kd),

where steps outside the columns 0, …, M − 1 count as 0. We need this for three choices of g:

| name | g(r,k,c) | rows r |
|---|---|---|
| F(d) | \|J(c,r,k)\| | 0, …, M − 1 |
| K(d) | the largest of J(c,r,k), −J(c,r−1,k) and 0 | 0, …, M |
| H(d) | the larger one of J(r,c,k) − J(r−1,c,k) and 0 | 0, …, M |

Now let

E₁ = ½ · sup [ F(1/β₁) + F(β₁) + F(β₂) ],\
E₀ = ½ · sup [ (K − F)(1/β₁) + (K − F)(β₁) + (K − F)(β₂) ] + ⅛ · [ 2 · sup H(d) over d > 1, plus sup H(d) over d < 1 ],

where the first two suprema are over all β₁, β₂ that are not rational with 0 < β₂ < β₁ < 1.

**These are finite calculations.** Which columns the steps can have at the same time depends only on the order of the numbers i + kd with 0 ≤ i, k ≤ M. This order can change only at a d with i + kd = i′ + k′d, so at a fraction d = (i − i′)/(k′ − k) with numerator and denominator at most M. So F, K and H do not change as long as d (or 1/d if d > 1) stays between two neighbouring fractions of the Farey sequence of order M, the list of all fractions from 0 to 1 with denominators up to M. `check.py` tries one d in each of these gaps, 324 for M = 32 and 22 for M = 8. This d is a fraction, but the order of the numbers i + kd is the same as for the d in this gap that are not rational. For each d the program lets p run over all values, with whole numbers only: when p grows past the number i + kd, the step k moves from column i − 1 to column i, and nothing else changes. So in each row the program adds up these changes in order and keeps the largest value. Then it adds the largest values of all rows. K − F is computed for each d after that. If d₁ < d₂ < … are the numbers d of the gaps, then for X = F and for X = K − F the largest value of X(1/β₁) + X(β₁) + X(β₂) is the largest value of X(1/d_q) + X(d_q) + X(d_r) over all q and all r ≤ q. Here r = q is allowed, because β₂ < β₁ can lie in the same gap.

## 1. Proof of Lemma 1

**The plane.** If the plane cuts no cell, there is nothing to show. Permute the coordinates so that the last coefficient of the plane is the largest in absolute value, and reflect x or y or both if needed. This does not change the weights. So the plane is z = T − ax − by with 0 ≤ a, b ≤ 1. It cuts the cell with lowest corner (i,j,k) exactly if ai + bj + k < T < ai + bj + k + 1 + a + b. These are finitely many strict inequalities, so they stay true if a, b and T change a little. So we may assume 0 < a, b < 1 and that the plane contains no point with three integer coordinates: first choose a and b, then T outside the countable set of all numbers ai + bj + k. We may also assume that (T − ai − k)/b and (T − bj − k)/a are never integers for integers i, j, k, which says the same, and that a, b and a/b are not rational. The plane may cut more cells than before, and their weights are ≥ 0.

**Faces.** For a cell that is cut, the plane meets the closed cell in a convex polygon, which we call its face. A corner of a face lies on an edge of the cell, and not at an end of the edge. So exactly two of its three coordinates are integers. (All cells count here, also those at the surface of the big cube.)

Choose a linear function ℓ on ℝ³ that is not constant on any line in which the plane meets a plane x = const, y = const or z = const. The sides of the faces are parallel to these lines. So every face has exactly one lowest corner with respect to ℓ. We count the faces by their lowest corners.

**Lowest corners with x and y integers.** Use x and y as coordinates in the plane, so that ℓ = αx + βy + const. with α, β ≠ 0. Let q = (i, j, z) be a corner of a face, with z not an integer. Seen from above, the cell is a unit square and q is one of its four corners. Near q the face fills this whole corner of the square, because z lies strictly between the bottom and the top of the cell. So q is the lowest corner of the face near q, and then of the whole convex face, exactly if the square lies on the side x > i if α > 0 and x < i if α < 0, and in the same way for y. So for all faces of this type the lowest corner lies over the same *fixed* corner of the unit square (lower left, lower right, upper left or upper right). Conversely, take any unit square Q in [0,n]² with the fixed corner c(Q). If the plane over c(Q) has a height strictly between 0 and n, then this height is not an integer, the cell over Q at this height is cut, and the point over c(Q) is the lowest corner of its face. So the weight of all faces of this type is exactly

W₁ = Σ over all n² unit squares Q of the weight of the cell over Q at the height of the plane over c(Q),

with 0 if the height is outside [0,n]. In the same way the faces whose lowest corner has integers x and z give W₂, and those with integers y and z give W₃. Every face has exactly one lowest corner, so

weight of the cells that the plane cuts = W₁ + W₂ + W₃. (1)

**Both directions.** (1) also holds for −ℓ instead of ℓ, and then the fixed corner is the opposite one in all three types. So the weight is also the mean of both. Let W̄₁ be the mean of W₁ for ℓ and for −ℓ.

**Comparison with the integral.** Let m = n/M. Then the blocks of the big cube have side m. We treat the three types together. The weights do not change if the coordinates are permuted. So for each type we name the coordinates u, v, w, where w is the one that is not an integer at the lowest corner, and write the plane as

c₁u + c₂v + cw = T with c₁ > c₂ > 0.

Let β₁ be the larger one and β₂ the smaller one of a and b. The three coefficients are 1 > β₁ > β₂. So the three types are

| c | c₁ | c₂ | c/c₁ | c/c₂ |
|---|---|---|---|---|
| 1 | β₁ | β₂ | 1/β₁ | 1/β₂ |
| β₁ | 1 | β₂ | β₁ | β₁/β₂ |
| β₂ | 1 | β₁ | β₂ | β₂/β₁ |

For a wall w = km let D = D(k) be the half-plane c₁u + c₂v < T − ckm, that is, the points over which the plane is above the wall. Let B(i,j) be the square of side m under the block column (i,j). A square Q always belongs to the column that contains its interior, even if the corner c(Q) lies on a wall between two columns. The corner only gives the height. As f is the sum of its jumps in every column (for the integral: except on a set of area 0),

W̄ = Σ J(i,j,k) · N(i,j,k), where N(i,j,k) is the mean, over the two opposite corners, of the number of unit squares Q in B(i,j) with c(Q) in D(k),\
𝓘 = Σ J(i,j,k) · A(i,j,k), where A(i,j,k) is the area of D(k) ∩ B(i,j).

Here W̄ is the mean weight of the type for ℓ and −ℓ, and 𝓘 is the integral of f over the plane (in the big cube) with respect to du dv.

Fix k. At the height v the half-plane D(k) is everything to the left of its *end* u = eₖ(v) = (T − ckm − c₂v)/c₁. For a column i let s(v) be the length of the part of D(k) at this height between u = im and u = (i+1)m. This is eₖ(v) − im, cut off at 0 and at m. In a row of unit squares between the heights v₀ and v₀ + 1 let s₀ = s(v₀) and s₁ = s(v₀ + 1). If s₀ or s₁ is not 0 or m, it is not an integer. The number of squares of the row with the corner c(Q) in D is

| lower left | upper right | lower right | upper left |
|---|---|---|---|
| s₀ rounded up | s₁ rounded down | s₀ rounded down | s₁ rounded up |

![The half-plane D(k) in two blocks](pictures/half-plane.svg)

*The half-plane D(k) in two blocks, here with m = 5. The dots are its ends eₖ(v) at the integer heights v. The red line is s(v) for the column i at one height. Only the column that contains the end is affected by rounding.*

So the mean over two opposite corners is half of (one of s₀, s₁ rounded up plus the other one rounded down). We compare it with (s₀ + s₁)/2, and this with the area.

*Step 1: rounding.* Look at one height v that is an integer, 0 ≤ v ≤ n. For each k only the column that contains the end eₖ(v) has an s strictly between 0 and m, so only this column is rounded. (An end outside [0,n] lies in no column and costs nothing.) The ends for k = 0, …, M have equal distances: eₖ(v)/m = p − kd with p = e₀(v)/m and d = c/c₁. So they are the steps of a ladder. This is why the walls are not independent of each other: only the combinations of columns count that a ladder can have.

Take first the case that s₀ is rounded up and s₁ down. Let φ be the part of eₖ(v) after the decimal point, 0 < φ < 1. Rounding up adds 1 − φ, rounding down takes away φ.
- If v lies inside a row j of blocks, jm < v < (j+1)m, then it is the lower height of one row of squares and the upper height of another one, both in B(i,j). Together they change the mean by ½(1 − φ − φ), which is at most ½ in absolute value. With the factor J this costs at most ½|J(i,j,k)|. For all k together this is at most half of the largest sum that a ladder collects from |J(c,j,k)|. There are m − 1 such heights in every row j. So all these heights together cost at most (m − 1) · ½F(d).
- If v = jm with 0 ≤ j ≤ M, then it is the lower height of a row of squares in B(i,j) and the upper height of one in B(i,j−1) (one of them is missing for j = 0 and j = M). The cost is ½[(1 − φ)J(i,j,k) − φJ(i,j−1,k)]. This is at most half of the largest of J(i,j,k), −J(i,j−1,k) and 0. So all these heights together cost at most ½K(d).

In the other case s₀ is rounded down and s₁ up. The first bound is the same. If v = jm, the cost is now ½[−φJ(i,j,k) + (1 − φ)J(i,j−1,k)], which is at most half of the largest of −J(i,j,k), J(i,j−1,k) and 0. This is the second bound with −J in place of J. But the largest sums do not change: put M − k for k, M − 1 − c for the column c, and M + Md − p for p. This turns a ladder into a ladder, and J into −J because f does not change under u → 1 − u and under w → 1 − w (so J(i,j,M−k) = −J(i,j,k)).

Together Step 1 costs at most (m − 1) · ½F(d) + ½K(d) = m · ½F(d) + ½(K − F)(d) with d = c/c₁.

*Step 2: mean against area.* The area in the row is the integral of s from v₀ to v₀ + 1. If s changes its slope by σ at the height v₀ + x with 0 < x < 1, then the mean (s₀ + s₁)/2 is larger than the integral by σ x(1 − x)/2 because of this change. For column i the slope changes by +c₂/c₁ where the end eₖ(v) reaches the wall u = im, and by −c₂/c₁ where it reaches the wall u = (i+1)m. (With a negative σ the mean is smaller than the integral.) So at the wall u = im the columns i and i − 1 together cost

(c₂/c₁) · x(1 − x)/2 · [J(i,j,k) − J(i−1,j,k)] ≤ ⅛ · max(J(i,j,k) − J(i−1,j,k), 0),

because c₂ < c₁. Here j is the row of blocks in which this happens. The outer walls i = 0 and i = M are included, with 0 for the missing column. For a fixed wall i the end eₖ(v) reaches the wall at the height v = (T − ckm − c₁im)/c₂. Divided by m, these heights are again the steps of a ladder, now with d = c/c₂. So Step 2 costs at most ⅛H(c/c₂).

So W̄ ≤ 𝓘 + m · ½F(c/c₁) + ½(K − F)(c/c₁) + ⅛H(c/c₂) for each type.

**The sum of the three types.** On the plane, du dv = c dx dy. So the three integrals 𝓘 together are (1 + a + b) n² ∬ f(x, y, T/n − ax − by) dx dy = n² G(a, b, T/n). The table above shows the numbers c/c₁ and c/c₂. For c/c₂ two of them are larger than 1 and one is smaller. So the errors add up to at most mE₁ + E₀. Together: weight ≤ n² G(a, b, T/n) + mE₁ + E₀. ∎

## 2. From one inequality to the theorem

Suppose that for some θ > 0

**(∗)** G(a,b,t) ≤ L for all 0 < a, b < 1 and all t, where L = I/θ.

Let n be a multiple of M, and let P planes cut all cells. All cells together have the weight n³ I. By Lemma 1, n³ I ≤ P · (n² L + nE₁/M + E₀). With A = E₁/(ML) and B = E₀/L this gives

P ≥ θn / (1 + A/n + B/n²) ≥ θ(n − A). (2)

The last step is clear for n ≤ A. For n > A it follows from (1 − A/n)(1 + A/n + B/n²) = 1 + [B(1 − A/n) − A²]/n² ≤ 1, because 0 < 1 − A/n < 1 and because B ≤ A² in both cases below.

For any n ≥ M, let n₀ be the largest multiple of M with n₀ ≤ n. Planes that cut all cells of the n-cube also cut all cells of an n₀-cube in its corner, so P(n) ≥ P(n₀), and n₀ ≥ n − (M − 1). For n < M the right side of (3) is negative. Hence for all n ≥ 1

**P(n) ≥ θn − C, where C = θ(M − 1 + A).** (3)

`check.py` computes these numbers with exact fractions:

| file | M | θ | I | L = I/θ | E₁ | E₀ | A | B | C |
|---|---|---|---|---|---|---|---|---|---|
| weights-32.txt | 32 | 0.6055 | 0.6057483 | 1.0004100 | 902.6016 | 126.7173 | 28.1947 | 126.6654 | 35.84241… |
| weights-8.txt | 8 | 0.5825 | 0.5837079 | 1.0020736 | 55.1603 | 10.8482 | 6.8808 | 10.8258 | 8.08555… |

The decimals in this table are rounded, only those of C are cut off. The theorem uses 36 and 9, which are larger than the exact values of C. So the theorem follows if (∗) holds for the two files with θ = 0.6055 and θ = 0.5825. For a single n ≥ M the first bound in (2) is stronger. It holds for multiples of M, so use it for n₀ and then P(n) ≥ P(n₀). With `weights-32.txt`, n₀ = 992 gives P(1000) ≥ 584 and n₀ = 9984 gives P(10000) ≥ 6029, both rounded up.

## 3. The inequality (∗) for all planes at once

**Symmetry.** Exchanging x and y exchanges a and b. Replacing (x,y,z) by (1−x, 1−y, 1−z) turns t into 1 + a + b − t. Both leave G unchanged. So we may assume a ≤ b and t ≤ (1 + a + b)/2. For t ≤ 0 we have G = 0.

**Lemma 2.** We may also assume a + b ≥ 1/M.

*Proof.* Let a, b > 0, a + b < 1/M and G(a,b,t) > 0. Over the unit square the height z = t − ax − by takes the values from t − a − b to t. This interval is shorter than 1/M, and it meets [0,1] because G > 0. So there is at most one wall z = w = k/M in it. Tilt the plane: replace a, b and t − w by λa, λb and λ(t − w) with λ > 1. This multiplies z − w by λ at every point. Increase λ until a + b = 1/M. The interval always contains w and its length is at most 1/M, so it does not go beyond the neighbours of w. So every point of the plane stays in its block, except for points of area 0, and the integral of f does not change. (Points outside the cube stay outside.) If there is no wall in the interval, do the same with any height w in the interval, until the interval reaches a wall. Until then it lies inside one layer, so this happens at the latest when its length is 1/M. If the length is 1/M at this moment, we are done. Otherwise go on with this wall as w. In both cases 1 + a + b grows, so G does not get smaller. ∎

(The condition a + b ≥ 1/M is used before the two symmetries, which do not change a + b.)

So it is enough to show (∗) on the closed set K of all (a,b,t) with 0 ≤ a ≤ b ≤ 1, a + b ≥ 1/M and 0 ≤ t ≤ (1 + a + b)/2. There b ≥ 1/(2M) > 0.

**G as a sum of convex functions with signs.** Divide the unit cube into the strips i/M ≤ x ≤ (i+1)/M. For a grid line y = j/M, z = k/M with 0 ≤ j, k ≤ M let

D(i,j,k) = f(i,j,k) − f(i,j,k−1) − f(i,j−1,k) + f(i,j−1,k−1),

where f(i,j,k) is the value on block (i,j,k), and 0 for blocks outside the cube. For b > 0 and s real, the set of all y in [j/M, (j+1)/M] with by < s − k/M has length (1/b) · [(s − k/M − bj/M)⁺ − (s − k/M − b(j+1)/M)⁺], where u⁺ = max(u, 0). As f is the sum of its jumps in the direction z, integration over y gives

G(a,b,t) = (1 + a + b)/b · N(a,b,t), N = Σ D(i,j,k) · φ(a,b,t), φ = ∫ (t − ax − bj/M − k/M)⁺ dx over the strip i.

So (∗) says that (1 + a + b) · N(a,b,t) ≤ L · b.

Let q = Mt − ia − jb − k. This is M times the height of the plane over the left end of the strip, measured from the grid line. The height falls by a/M along the strip. So φ = ψ(q,a)/(2M²) with

ψ(q,a) = 2 ∫₀¹ (q − as)⁺ ds = 0 for q ≤ 0, 2q − a for q ≥ a, and q²/a for 0 < q < a.

**Two facts about ψ.**
- ψ is a convex function of (q,a), as an integral of functions u⁺ with u linear. As q is linear in (a,b,t) up to a constant, ψ is also convex in (a,b,t). The factors D have both signs, so this does not show that the sum N is convex. The terms with D < 0 need their own upper bound.
- For every λ with 0 ≤ λ ≤ 1 and all real q and a ≥ 0: ψ(q,a) ≥ 2 ∫₀^λ (q − as) ds = 2λq − λ²a. This is a linear function. No derivative is needed. For a > 0 the two sides are equal if λ is q/a, cut off at 0 and 1. For a = 0 they are equal for λ = 1 if q > 0, and for λ = 0 otherwise.

**A box of planes.** Take a box of planes with centre (a,b,t) and write (a + δ₁, b + δ₂, t + δ₃) for its planes, |δ₁| ≤ r₁, |δ₂| ≤ r₂, |δ₃| ≤ r₃. Let S = 1 + a + b. The two programs bound N in different ways.

*`bound.cpp`* (all three r are the same number r). For each term with D < 0 it takes the λ of the centre and replaces ψ by the linear function 2λq − λ²a. This makes D·ψ larger. The terms with D > 0 stay as they are. The sum H of all terms is convex and 2M²N ≤ H on the box. For the other side, 1/(S + e) ≥ 1/S − e/S² for e = δ₁ + δ₂. Multiply by b + δ₂ ≥ 0 and use δ₂e ≤ 2r²:

(b + δ₂)/(1 + a + δ₁ + b + δ₂) ≥ ((b + δ₂)S − be − 2r²)/S² = K/S², where K is linear up to a constant.

So it is enough that H ≤ 2M²L · K/S² on the box. The left side is convex and the right side is linear up to a constant. So it is enough to check it at the 8 corners. The program rounds single terms of H up, so it gets a number that is at least H. This is safe, because if this number is small enough, H is small enough, too.

*`second/main.go`.* For every term it takes a λ that is a multiple of 1/1024 near the best one for the centre, and the linear function ψ₀ = 2λq − λ²a. For D < 0 it uses D·ψ ≤ D·ψ₀. Only for D > 0 a rest is needed: D·ψ ≤ D·ψ₀ + D·R, where R is the largest value of ψ − ψ₀ on the box or a larger number. As ψ − ψ₀ is convex, its largest value is at one of the 8 corners of the box, where the program computes it and rounds it up. (If q ≥ a on the whole box, then ψ = ψ₀ with λ = 1 and R = 0.) So 2M²N ≤ V + δ₁V₁ + δ₂V₂ + δ₃V₃ on the box, where V contains the rests D·R. (If a side of the box has the length 1 in the units of the program, the centre is rounded down and the r of this side is 1. Then the numbers with |δ| ≤ r cover more than the box, which is safe. The two runs below never reached such a box.) With L′ = 2M²L, and because 1 + a′ + b′ > 0,

(S + δ₁ + δ₂)(V + δ₁V₁ + δ₂V₂ + δ₃V₃) − L′(b + δ₂)\
≤ SV − L′b + |SV₃| r₃ + |SV₁ + V| r₁ + |SV₂ + V − L′| r₂ + (r₁ + r₂)(|V₃| r₃ + |V₁| r₁ + |V₂| r₂).

If this is at most 0, then (∗) holds for all planes of the box with b′ > 0.

**The search.** Both programs start with 32 × 32 × 48 closed boxes, which cover 0 ≤ a, b ≤ 1 and 0 ≤ t ≤ 3/2 and so the set K. A box is dropped only if its smallest a is larger than its largest b, or twice its smallest t is larger than 1 plus its largest a and b, or its largest a and b have a sum less than 1/M. Then the closed box contains no point of K, not even at its edge. The inequality is tried for every other box. If it fails, the box is divided: `bound.cpp` makes 8 cubes of half the side, `second/main.go` cuts the longest side in half. The parts are closed and cover the box. If a box of the smallest size fails, the program stops with `NOT PROVED`. This alone does not show that the claim is false. If a small cube fails (half side at most 64 units), `bound.cpp` also tests the plane at its centre. It names this plane only if the claim is false there even after all rounding is taken into account. At the end both programs compare the number of boxes with the number of divisions. If no box is left, (∗) is proved on K.

**The last inequality in the programs.** This is what the two programs compare in the end, with whole numbers only. Names in `this font` are the numbers in the programs. `P` is 2¹⁸, the claim θ is `num/den`, and `total` is the sum of the M³ weights in the file, without the number M at its beginning. So I = `total`/(2²⁰M³) and 2M²L = 2·`total`·`den`/(2²⁰·M·`num`). The numbers a, b, t, S and the δ are stored times `P`, and D is stored times 2²⁰.
- `bound.cpp`: `K` is `P`²K, and `upper` is 2²⁰·`P`·H at a corner, or a little more, because single terms are rounded up. So H ≤ 2M²L · K/S² follows from

  `upper · M · num · S² ≤ 2 · P · den · total · K`, where `K = (B + db) · S − B · (da + db) − 2r²`.
- `second/main.go`: let `h` = 1024. `V` is h² · 2²⁰ · `P` · V, and `Ca`, `Cb`, `Ct` are V₁, V₂, V₃ times h² · 2²⁰. With `left` = M · `num` and `right` = 2 · `P` · `den` · `total` · h², the right side of the inequality for a box is at most 0 exactly if

  `left · (S·V + |S·Ct|·rt + |S·Ca + V|·ra + (ra + rb)·(|Ct|·rt + |Ca|·ra + |Cb|·rb)) + |left·(S·Cb + V) − right|·rb ≤ right · b`.

**Whole numbers.** The programs do not use floating-point numbers. The numbers a, b, t are multiples of 2⁻¹⁸, and the weights and D are multiples of 2⁻²⁰. The claim θ is a fraction of two integers. Both sides of each inequality are multiplied by the denominators. Some divisions are not exact: the ones for q²/a, and in `bound.cpp` the ones for the linear functions. They are always rounded in the safe direction, so the programs compute upper bounds and not exact values. In `second/main.go` also λ is rounded, up or down, but every λ between 0 and 1 is allowed.

**Size of the numbers.** The programs refuse a file if the numbers 2²⁰|D| add up to 2³⁴ or more (for M = 32 they add up to 1.08 · 10¹⁰ < 2³⁴) and if a weight has more than 7 digits, so 2²⁰|D| < 2²⁶. In units of 2⁻¹⁸ all heights q are below 3M · 2¹⁸ < 2²⁵ in absolute value.
- `bound.cpp`: a term with D > 0 and 0 < q < a has a numerator below 2²⁶ · 2³⁶ = 2⁶² (it is computed with 128 bits anyway). The numerators for D < 0 have 128 bits and are below 2⁹⁰. All sums of terms are below 2³⁴ · 2²⁷ = 2⁶¹, and the last two products are below 2¹²⁶ and have 128 bits.
- `second/main.go`: the values ψ₀ and R are below 2⁴⁸ in units of 2⁻³⁸. They are split into an upper part and 24 lower bits, and both parts are added separately, with sums below 2⁶⁰. The three other sums are below 2⁶¹. The last inequality uses integers without a limit.

`bound.cpp` was also run with the compiler option `-ftrapv`, which stops the program if a signed sum, difference or product overflows. This is only an extra test. The bounds above are the reason why nothing overflows.

**Results** (complete output in `logs/`):

| file | θ | `bound.cpp`: cubes tested | smallest side | `second/main.go`: boxes tested | left |
|---|---|---|---|---|---|
| weights-32.txt | 0.6055 | 5,016,323 | 2⁻¹⁷ | 5,796,489 | 0 and 0 |
| weights-8.txt | 0.5825 | 45,978 | 2⁻¹¹ | 42,351 | 0 and 0 |

This proves (∗) for both files, and the theorem. ∎

## 4. Remarks

**Where do the weights come from?** The flat board has been treated with weights before (Ambrus, Bárány, Frankl and Varga; Matić and Radoičić; Varga), and the factor 1 + a + b corresponds to the measure |dx| + |dy| used there. The weights here come from a linear program (`tools/make_weights.py`): find f with the largest integral such that G ≤ 1 for a finite list of planes, look for planes where G is larger than 1, add them to the list, and repeat. That search uses floating-point numbers and samples. The proof does not depend on it.

**How far do these two tables go?** Not further than 0.60556 and 0.58262. Two planes show it, with exact values: for `weights-32.txt`, G = 772001787/771751936 at a = 0, b = 1/23, t = 15/368 (a limit of planes with a > 0), so I/G < 0.605553. For `weights-8.txt`, G(0.0477, 0.1259, 0.1674) = 11216012093172569/11194932920320000, so I/G < 0.582611. These are upper bounds. The exact limits of the two tables could be a little lower, but not below 0.6055 and 0.5825.

**How far does the method go?** Other tables could give a little more. In numerical searches (not proofs) the best values seem to approach a number near 0.61. A rigorous limit is 2 − √2 · log(1 + √2) = 0.7535…: add up f along x. This gives a weight g(y,z) on the unit square with the same integral I. After reflections and an exchange of y and z, the weight that g gives to a line, with the measure |dy| + |dz|, is G(0,b,t) with 0 ≤ b ≤ 1. This is at most S, because it is a limit of values G(a′,b′,t) with 0 < a′, b′ < 1. (The walls have area 0 on these planes. The only exception is a horizontal line on a wall, and there g is 0.) Varga proved (Theorem 1.1 of the preprint [hexagon:2612.08161](https://hexagonmath.org/2612.08161v1), December 2026) that for every weight on the square the integral is at most 0.7535… times the supremum of the weights of all lines. So this method alone cannot reach the upper bound n − 1. This says nothing about the true value of P(n).

**A small improvement of the old bound.** This is a short addition, not a statement from the older papers. P(n) > n/2, so P(n) ≥ ⌊n/2⌋ + 1. Write each plane as u·x = t with |u₁| + |u₂| + |u₃| = 1. For each cell choose one plane that cuts it. If this plane cuts the cell with centre c, then |u·c − t| < 1/2. There are finitely many cells, so |u·x − t| ≤ 1 − ε holds for all points x of the cell with one ε > 0 for all cells. So the planks |u·x − t| ≤ 1 − ε cover the cube, and the numbers u·x take values in an interval of length n on the cube. By Ball's theorem 2(1 − ε)P(n)/n ≥ 1.

**Upper bound.** n planes are always enough: the planes in the middle of the n layers. For n ≥ 3, n − 1 are enough. On the n × n board, n − 1 lines can cut all squares (Ambrus, Bárány, Frankl and Varga, Theorem 3; T. Keller posed this as a problem in 1980, for n ≥ 3), and the vertical planes over these lines cut all cells.

**Open questions.** Is P(n) = n − 1 for all n ≥ 3? I know of no argument that gives P(n) ≥ (1 − o(1)) · n. For the flat board Keller asked in 1980 whether n − 1 lines are necessary, and Ambrus, Bárány, Frankl and Varga conjecture that they are (Conjecture 5).

## 5. Numbers for repeating the calculation

README.md has the commands. This section has the numbers that should come out.

**The constants.** Let X be the first supremum in the definition of E₁ and E₀, the one for F, and let Y be the one for K − F. Let H₋ and H₊ be the suprema of H(d) over d < 1 and over d > 1. All four are given times 2²⁰, so they are integers. Then E₁ = X/2²¹ and E₀ = (4Y + 2H₊ + H₋)/2²³.

| M | X | Y | H₋ | H₊ | E₁ | E₀ |
|---|---|---|---|---|---|---|
| 32 | 1,892,892,740 | 42,026,771 | 351,442,798 | 271,716,044 | 473223185/524288 | 531490985/4194304 |
| 8 | 115,679,608 | 7,284,890 | 22,182,898 | 19,839,472 | 14459951/262144 | 45500701/4194304 |

The sum of the weights in the file, `total`, is 20,813,351,392 for M = 32 and 313,375,792 for M = 8.

**The boxes.** "Passed" boxes satisfy the inequality, "outside" boxes contain no point of K, and all other boxes were divided.

| program | file | tested | passed | outside | time |
|---|---|---|---|---|---|
| `bound.cpp` | weights-32.txt | 5,016,323 | 4,366,081 | 234,765 | 20 s |
| `bound.cpp` | weights-8.txt | 45,978 | 41,930 | 35,558 | less than 1 s |
| `second/main.go` | weights-32.txt | 5,796,489 | 2,862,879 | 119,883 | 98 s |
| `second/main.go` | weights-8.txt | 42,351 | 29,715 | 32,073 | less than 1 s |

No box was lost: in every row, tested + outside = 49,152 + z · (tested − passed). Here 49,152 = 32 · 32 · 48 is the number of boxes at the start, and z is the number of parts of a divided box, 8 for `bound.cpp` and 2 for `second/main.go`. The times are from one run on a virtual machine with 4 cores (Intel Xeon, 2.3 GHz), with g++ 13.3 and Go 1.27.5.

**In Lean.** The Lean proof uses larger error constants. For a plane, Lean allows the error ((m − 1)E + Z)/2²¹ instead of mE₁ + E₀, with these integers (the decimals are rounded up):

| M | E | Z | factor of m: here | in Lean | constant part: here | in Lean |
|---|---|---|---|---|---|---|
| 32 | 1,892,900,000 | 3,385,000,000 | 902.602 | 902.606 | 126.718 | 711.489 |
| 8 | 120,290,000 | 150,000,000 | 55.161 | 57.359 | 10.849 | 14.167 |

The numbers 36 and 9 also hold with the larger constants. Lean does not check the sharper constants or the two programs.
