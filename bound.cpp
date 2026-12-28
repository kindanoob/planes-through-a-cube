// Proves  G(a,b,t) <= I/theta  for all planes z = t-ax-by with 0<=a<=b<=1, a+b>=1/M, 0<=t<=(1+a+b)/2.   See PROOF.md, Section 3.
// Only whole numbers, no floating point.  Where a division is not exact, it is rounded in the safe direction.  The way to bound a box is due to the outside review of 28 December 2026.
//   g++ -std=c++17 -O3 -fopenmp -o bound bound.cpp        (needs __int128 and OpenMP; with -ftrapv it stops if a signed sum or product overflows)
//   ./bound weights-32.txt 0.6055
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iterator>
#include <sstream>
#include <string>
#include <vector>
using std::max; using std::min; using std::string; using std::vector;
using Z = int64_t; using Wide = __int128;
static const int P = 1 << 18, MAXM = 32;                 // a, b, t are whole multiples of 1/P
static int M; static Z total, num, den;                  // sum of the weights times 2^20, theta = num/den
struct Strip { int i, j; Z d[MAXM + 1], sum[MAXM + 2], moment[MAXM + 2]; };   // the numbers D(i,j,k) times 2^20, sums of d and of k*d from below
static vector<Strip> strips;

[[noreturn]] static void stop(const string& why) { printf("NOT PROVED: %s\n", why.c_str()); fflush(stdout); _Exit(2); }
static Z number(const string& s, size_t digits) {        // a plain whole number, nothing else
    if (s.empty() || s.size() > digits || s.find_first_not_of("0123456789") != string::npos || (s.size() > 1 && s[0] == '0')) stop("bad number '" + s + "'");
    return std::stoll(s);
}
static Z ceilDiv(Wide z, Z q) { return Z((z > 0 ? z + q - 1 : z) / q); }

// The cube of planes with centre (A,B,T)/P and half side r/P. rounded counts the divisions (each one adds less than 1).
static bool holds(int A, int B, int T, int r, Wide* gap = nullptr) {
    Z base = 0, ca = 0, cb = 0, ct = 0, corner[8] = {}, rounded = 0;
    for (const Strip& e : strips) {
        const int i = e.i, j = e.j, u = M * T - i * A - j * B, rho = (M + i + j + 1) * r;
        if (u + rho <= 0) continue;                                              // the strip is above every plane of the cube
        const int stopK = min(M + 1, (u + rho - 1) / P + 1);
        const int start = u >= A + rho ? min(M + 1, 1 + (u - A - rho) / P) : 0;  // below: under every plane, psi is linear
        const Z s = e.sum[start];
        base += s * (2 * Z(u) - A) - 2 * Z(P) * e.moment[start]; ca -= (2 * i + 1) * s; cb -= 2 * j * s; ct += 2 * M * s;
        for (int k = start; k < stopK; k++) {
            const Z d = e.d[k]; if (!d) continue;
            const int q = u - k * P;
            if (d < 0 && q <= 0) continue;
            if (d < 0 && q >= A) { base += d * (2 * Z(q) - A); ca -= (2 * i + 1) * d; cb -= 2 * j * d; ct += 2 * M * d; continue; }
            for (int v = 0; v < 8; v++) {
                const int da = v & 1 ? r : -r, db = v & 2 ? r : -r, dt = v & 4 ? r : -r;
                const Z x = q + M * dt - i * da - j * db, y = A + da;
                if (d < 0) corner[v] += ceilDiv(Wide(d) * q * (2 * x * A - y * q), Z(A) * A);   // linear lower bound for psi
                else if (x >= y) corner[v] += x > 0 ? d * (2 * x - y) : 0;
                else if (x > 0) corner[v] += ceilDiv(Wide(d) * x * x, y);
            }
            rounded++;
        }
    }
    const Z S = P + A + B; bool ok = true;
    for (int v = 0; v < 8; v++) {
        const int da = v & 1 ? r : -r, db = v & 2 ? r : -r, dt = v & 4 ? r : -r;
        const Z upper = base + ca * da + cb * db + ct * dt + corner[v];
        const Z K = (B + db) * S - Z(B) * (da + db) - 2 * Z(r) * r;
        const Wide left = Wide(upper) * M * num * S * S, right = Wide(2) * P * den * total * K;
        if (left > right) ok = false;
        if (gap) *gap = Wide(upper - rounded) * M * num * S * S - right;         // for r = 0: positive only if this plane breaks the claim
    }
    return ok;
}
struct Count { Z tested = 0, passed = 0, outside = 0; int smallest = P; };
static void check(int A, int B, int T, int r, Count& c) {
    if (A - r > B + r || 2 * (T - r) > P + A + B + 2 * r || A + B + 2 * r < P / M) { c.outside++; return; }   // no plane to check, not even on the edge
    c.tested++; c.smallest = min(c.smallest, r);
    if (holds(A, B, T, r)) { c.passed++; return; }
    Wide gap = 0;
    if (r <= 64) { holds(A, B, T, 0, &gap); if (gap > 0) stop("the plane z = t - ax - by with a, b, t = " + std::to_string(min(A, B)) + ", " + std::to_string(max(A, B)) + ", " + std::to_string(T) + " over " + std::to_string(P) + " breaks the claim"); }
    if (r == 1) stop("a smallest cube stays open (this does not show that the claim is false)");
    const int s = r / 2;
    for (int a : {A - s, A + s}) for (int b : {B - s, B + s}) for (int t : {T - s, T + s}) check(a, b, t, s, c);
}
int main(int argc, char** argv) {
    if (argc != 3) { puts("usage: bound weights-32.txt 0.6055"); return 2; }
    const string claim = argv[2]; const size_t dot = claim.find('.');
    if (claim.size() < 3 || claim.size() > 8 || dot != 1 || claim[0] != '0' || claim.find_first_not_of("0123456789", 2) != string::npos) stop("the claim must look like 0.6055");
    den = 1; for (size_t q = 2; q < claim.size(); q++) den *= 10;
    num = std::stoll(claim.substr(2)); if (num <= 0) stop("the claim must be positive");
    std::ifstream in(argv[1], std::ios::binary); if (!in) stop("cannot open the file");       // binary: otherwise Windows stops reading at a Ctrl-Z
    const string text{std::istreambuf_iterator<char>(in), std::istreambuf_iterator<char>()}; if (in.bad()) stop("cannot read the file");
    if (text.find_first_not_of("0123456789 \t\r\n") != string::npos) stop("the file must hold only digits, spaces, tabs and line ends");
    std::istringstream list(text);
    const vector<string> word{std::istream_iterator<string>(list), std::istream_iterator<string>()};
    if (word.empty()) stop("empty file");
    M = int(number(word[0], 2)); if (M < 2 || M > MAXM || (M & (M - 1))) stop("M must be 2, 4, 8, 16 or 32");
    if (word.size() != size_t(M) * M * M + 1) stop("wrong number of weights");
    vector<Z> w; for (size_t q = 1; q < word.size(); q++) { w.push_back(number(word[q], 7)); total += w.back(); }
    if (!total) stop("all weights are 0");
    auto f = [&](int i, int j, int k) -> Z { return min({i, j, k}) < 0 || max({i, j, k}) >= M ? 0 : w[(size_t(i) * M + j) * M + k]; };
    for (int i = 0; i < M; i++) for (int j = 0; j < M; j++) for (int k = 0; k < M; k++)
        if (f(i, j, k) != f(j, i, k) || f(i, j, k) != f(i, k, j) || f(i, j, k) != f(M - 1 - i, j, k)) stop("weights are not symmetric");
    Z variation = 0;
    for (int i = 0; i < M; i++) for (int j = 0; j <= M; j++) {
        Strip e{}; e.i = i; e.j = j;
        for (int k = 0; k <= M; k++) {
            const Z d = f(i, j, k) - f(i, j, k - 1) - f(i, j - 1, k) + f(i, j - 1, k - 1);
            e.d[k] = d; e.sum[k + 1] = e.sum[k] + d; e.moment[k + 1] = e.moment[k] + k * d; variation += std::llabs(d);
        }
        strips.push_back(e);
    }
    if (variation >= Z(1) << 34) stop("weights too large for 64 bits");           // see PROOF.md, "Size of the numbers"
    const int unit = P / 64, cells = 32 * 32 * 48; Z tested = 0, passed = 0, outside = 0; int smallest = P;
#pragma omp parallel for schedule(dynamic, 4) reduction(+ : tested, passed, outside) reduction(min : smallest)
    for (int q = 0; q < cells; q++) {
        Count c; check((2 * (q / 48 % 32) + 1) * unit, (2 * (q / 48 / 32) + 1) * unit, (2 * (q % 48) + 1) * unit, unit, c);
        tested += c.tested; passed += c.passed; outside += c.outside; smallest = min(smallest, c.smallest);
    }
    if (tested + outside != cells + 8 * (tested - passed)) stop("the cubes do not add up");
    printf("%s, claim %lld/%lld: sum of the weights %lld, %lld cubes tested, %lld passed, %lld outside, smallest half side %d/%d, none left: PROVED\n",
           argv[1], (long long)num, (long long)den, (long long)total, (long long)tested, (long long)passed, (long long)outside, smallest, P);
}
