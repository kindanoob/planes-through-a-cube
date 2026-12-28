"""Exact checks with whole numbers and fractions (no rounding).   python check.py weights-32.txt 0.6055
1. the weights have the symmetries that the proof uses      2. the constants of the theorem
3. some planes: G <= I/theta                                 4. random planes on real boards: both parts of Lemma 1
Steps 3 and 4 are samples. That G <= I/theta holds for ALL planes is what bound.cpp and second/main.go prove."""
import hashlib, random, re, sys
from fractions import Fraction as Q
from math import ceil

def need(ok, what):                                     # not an assert: python -O would skip asserts
    if not ok: sys.exit("CHECK FAILED: " + what)

need(len(sys.argv) == 3, "usage: python check.py weights-32.txt 0.6055")
name, claim = sys.argv[1], sys.argv[2]
need(re.fullmatch(r"0\.\d{1,6}", claim) and Q(claim) > 0, "the claim must look like 0.6055")
data = open(name, "rb").read()
need(not set(data) - set(b"0123456789 \t\r\n"), "the file must hold only digits, spaces, tabs and line ends")
words = data.decode("ascii").split()
need(words, "empty file")
need(all(re.fullmatch(r"0|[1-9]\d{0,6}", x) for x in words), "the file must hold plain whole numbers only")
M, *w = map(int, words)
need(M in (2, 4, 8, 16, 32) and len(w) == M**3 and sum(w) > 0, "wrong size")
R, theta, S = range(M), Q(claim), 1 << 20
f = lambda i, j, k: w[(i * M + j) * M + k] if 0 <= k < M else 0
for i in R:
    for j in R:
        for k in R:
            need(f(i, j, k) == f(j, i, k) == f(i, k, j) == f(M - 1 - i, j, k), "symmetry")
I = Q(sum(w), S * M**3)
L = I / theta
def jumps(sign): return Q(sum(max(max(0, sign * (f(i, j, k) - f(i, j, k - 1))) for j in R) for k in range(M + 1) for i in R), S)
U = jumps(1); need(U == jumps(-1), "U")
A, B = 3 * U / (M * L), 3 * U / (4 * L)
need(B <= A * A, "B <= A^2")
print(f"{name}: SHA-256 {hashlib.sha256(data).hexdigest()}")
C = theta * (M - 1 + A)
print(f"symmetric: yes.  I = {float(I):.7f}  L = I/theta = {float(L):.7f}  U = {float(U):.4f}  A = {float(A):.4f}  B = {float(B):.4f}")
print(f"C = {C} = {float(C):.5f}")
print(f"IF bound and bound2 prove the claim {claim}: P(n) >= {claim} n - {ceil(C)} for every n >= 1")
for n in (1000, 10000):
    m = n - n % M; print(f"   and P({n}) >= {ceil(theta * m / (1 + A / m + B / m**2))}")

def area(a, b, u, h):                                   # {(x,y) in [0,h]^2: ax+by<u}, by inclusion and exclusion
    p = lambda v: v * v if v > 0 else 0
    if a and b: return Q(p(u) - p(u - a * h) - p(u - b * h) + p(u - (a + b) * h)) / (2 * a * b)
    c = a or b
    return h * min(h, max(Q(0), u / c)) if c else (h * h if u > 0 else Q(0))
def G(a, b, t):
    if a == b == 0 and M * t % 1 == 0: return Q(0)       # the plane is a wall between blocks, and f is 0 there
    h, s = Q(1, M), Q(0)
    for i in R:
        for j in R:
            for k in range(M + 1):
                J = f(i, j, k) - f(i, j, k - 1)
                if J: s += J * area(a, b, t - k * h - a * i * h - b * j * h, h)
    return s * (1 + a + b) / S
def board(n, a, b, d, T):                               # weight of the cells of the n-cube that ax+by+dz=T cuts, times S
    m, s = n // M, 0
    for i in range(n):
        for j in range(n):
            r = T - a * i - b * j                       # cell k is cut iff  d k < r < d k + a + b + d
            for k in range(max(0, (r - a - b - d) // d + 1), min(n, -(-r // d))): s += f(i // m, j // m, k // m)
    return s
def corners(n, a, b, d, T, l):                          # the same weight, counted by lowest corners with respect to l
    m, s = n // M, 0
    for u, v, z, lu, lv, lz in ((a, b, d, l[0], l[1], l[2]), (a, d, b, l[0], l[2], l[1]), (b, d, a, l[1], l[2], l[0])):
        need(lu * z != lz * u and lv * z != lz * v, "the direction is not in general position")
        x0, y0 = int(lu * z < lz * u), int(lv * z < lz * v)      # which corner of the unit square is the fixed one
        for i in range(n):
            for j in range(n):
                r = T - u * (i + x0) - v * (j + y0)
                need(r % z, "the plane is not in general position")
                if 0 < r < n * z: s += f(i // m, j // m, r // z // m)
    return s
# A fixed plane for each table that needs almost all of the limit. With it the wrong claims 0.606 and 0.584 fail here, too.
for a, b, t in {32: [(8160, 8224, 14560)], 8: [(32704, 32832, 54208)]}.get(M, []):
    need(G(Q(a, 1 << 18), Q(b, 1 << 18), Q(t, 1 << 18)) <= L, "G > I/theta at a fixed plane")
random.seed(1); top = Q(0)
for _ in range(20):
    a, b = Q(random.randint(0, 60), 60), Q(random.randint(0, 60), 60)
    top = max(top, G(a, b, Q(random.randint(1, 999), 1000) * (1 + a + b)) / L)
need(top <= 1, "G <= I/theta")
print(f"20 random planes: G is at most {float(top):.4f} of the limit")
for n in (M, 2 * M, 3 * M):
    top, tried = Q(-10**9), 0
    while tried < 8:
        d = 1000003; a, b = random.choice([(random.randint(1, d), random.randint(1, d)), (random.randint(1, 60), random.randint(1, d)), (1, 2)])
        T = random.randint(1, n * (a + b + d) - 1)
        a, b, d, T = 2 * a, 2 * b, 2 * d, 2 * T + 1         # the same slopes; T is odd, so the plane contains no corner of a cell
        l = [random.randint(-10**9, 10**9) for _ in range(3)]
        W = board(n, a, b, d, T); tried += 1
        need(W == corners(n, a, b, d, T, l), f"count by lowest corners {(n, a, b, d, T)}")
        over = Q(W, S) - n * n * G(Q(a, d), Q(b, d), Q(T, d * n))
        need(over <= 3 * U * n / M + 3 * U / 4, f"Lemma 1 {(n, a, b, d, T)}")
        top = max(top, over)
    print(f"8 random planes on the board n = {n}: lowest corners give exactly the weight; weight - n^2 G is at most {float(top):.2f}, allowed {float(3 * U * n / M + 3 * U / 4):.2f}")
print("ALL SAMPLE CHECKS PASSED")
