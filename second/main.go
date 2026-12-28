// Second program for the inequality of PROOF.md, Section 3.  Only whole numbers, rounded in the safe direction where a division is not exact.
// It bounds a box in another way than bound.cpp: every psi is replaced by one linear lower bound psi0. For terms with d > 0
// a constant R is added, the largest value of psi - psi0 at the 8 corners of the box (psi - psi0 is convex).  Boxes are cut in half, not into 8 cubes.
// Only the list of the terms with d != 0 is prepared in advance: every term is computed again for every box.
package main

import (
	"fmt"
	"math/big"
	"os"
	"regexp"
	"runtime"
	"strconv"
	"strings"
	"sync"
	"sync/atomic"
)

const (
	P  = int64(1) << 18 // a, b, t are whole multiples of 1/P
	LA = int64(1) << 10 // lambda is a multiple of 1/LA
)

type term struct{ i, j, k, d int64 } // d = D(i,j,k) * 2^20

var (
	M, num, den, total int64
	terms              []term
	left, right        *big.Int // the claim is left*(1+a+b)*sum <= right*b
)

func fail(s string) {
	fmt.Println("NOT PROVED:", s)
	os.Exit(2)
}
func number(s string, digits int) int64 {
	if len(s) > digits || !regexp.MustCompile(`^(0|[1-9][0-9]*)$`).MatchString(s) {
		fail("bad number '" + s + "'")
	}
	v, err := strconv.ParseInt(s, 10, 64)
	if err != nil {
		fail("bad number '" + s + "'")
	}
	return v
}

// LA^2 * 2 * integral of max(0, x-y*s) for 0<=s<=1, rounded up
func psi(x, y int64) int64 {
	if x <= 0 {
		return 0
	}
	if x >= y {
		return LA * LA * (2*x - y)
	}
	return (LA*LA*x*x + y - 1) / y
}
func abs(x int64) int64 {
	if x < 0 {
		return -x
	}
	return x
}

type box struct{ a1, a2, b1, b2, t1, t2 int64 } // edges, multiples of 1/P

// good reports whether the inequality is shown for the whole box
func good(B box) bool {
	// the centre; for a side of length 1 it is rounded down, and then the radius is rounded up
	a, b, t := (B.a1+B.a2)/2, (B.b1+B.b2)/2, (B.t1+B.t2)/2
	ra, rb, rt := max(a-B.a1, B.a2-a), max(b-B.b1, B.b2-b), max(t-B.t1, B.t2-t)
	var hi, lo, ca, cb, ct, restHi, restLo int64 // hi*2^24+lo and restHi*2^24+restLo are two sums that need more than 64 bits
	for n := range terms {
		q := &terms[n]
		if M*B.t2-q.i*B.a1-q.j*B.b1-q.k*P <= 0 {
			continue // zero for every plane of the box
		}
		x := M*t - q.i*a - q.j*b - q.k*P // height of the plane over the left end of the strip, times M*P; it falls by a
		l := int64(0)
		if x >= a {
			l = LA
		} else if x > 0 {
			l = (LA*x + a/2) / a
		}
		// psi >= psi0 = 2*LA*l*x - l*l*y for every l between 0 and LA
		v := 2*LA*l*x - l*l*a
		hi += q.d * (v >> 24)
		lo += q.d * (v & (1<<24 - 1))
		ct += q.d * 2 * l * M
		cb -= q.d * 2 * l * q.j
		ca -= q.d * (2*l*q.i*LA + l*l)
		if q.d > 0 && M*B.t1-q.i*B.a2-q.j*B.b2-q.k*P < B.a2 { // not linear on the whole box
			r := int64(0)
			for c := 0; c < 8; c++ {
				a_, b_, t_ := B.a2, B.b2, B.t2 // the true corners of the box
				if c&1 != 0 {
					a_ = B.a1
				}
				if c&2 != 0 {
					b_ = B.b1
				}
				if c&4 != 0 {
					t_ = B.t1
				}
				x_ := M*t_ - q.i*a_ - q.j*b_ - q.k*P
				r = max(r, psi(x_, a_)-(2*LA*l*x_-l*l*a_))
			}
			restHi += q.d * (r >> 24)
			restLo += q.d * (r & (1<<24 - 1))
		}
	}
	// sum <= V + ct' dt + ca da + cb db on the box, with V = value + rest
	I := big.NewInt
	V := I(hi + restHi)
	V.Lsh(V, 24).Add(V, I(lo)).Add(V, I(restLo))
	Ct, Ca, Cb := I(ct), I(ca), I(cb)
	Ct.Mul(Ct, I(LA))
	Cb.Mul(Cb, I(LA))
	S := I(P + a + b)
	mul := func(x, y *big.Int) *big.Int { return new(big.Int).Mul(x, y) }
	add := func(x, y *big.Int) *big.Int { return new(big.Int).Add(x, y) }
	absb := func(x *big.Int) *big.Int { return new(big.Int).Abs(x) }
	// left*(S+da+db)*(V+...) - right*(b+db), every product bounded on its own
	e := mul(left, mul(S, V))
	e.Sub(e, mul(right, I(b)))
	e.Add(e, mul(left, mul(absb(mul(S, Ct)), I(rt))))
	e.Add(e, mul(left, mul(absb(add(mul(S, Ca), V)), I(ra))))
	w := mul(left, add(mul(S, Cb), V))
	e.Add(e, mul(absb(w.Sub(w, right)), I(rb)))
	u := add(mul(absb(Ct), I(rt)), add(mul(absb(Ca), I(ra)), mul(absb(Cb), I(rb))))
	e.Add(e, mul(left, mul(I(ra+rb), u)))
	return e.Sign() <= 0
}

func solve(B box, boxes, passed, outside *int64) {
	if B.a1 > B.b2 || 2*B.t1 > P+B.a2+B.b2 || (B.a2+B.b2)*M < P {
		*outside++
		return // no plane with a<=b, t<=(1+a+b)/2, a+b>=1/M, not even on the edge of the box
	}
	*boxes++
	if good(B) {
		*passed++
		return
	}
	C, D := B, B
	da, db, dt := B.a2-B.a1, B.b2-B.b1, B.t2-B.t1
	if da <= 1 && db <= 1 && dt <= 1 {
		fail(fmt.Sprintf("a smallest box stays open (this does not show that the claim is false) near a, b, t = %d, %d, %d over %d", B.a1, B.b1, B.t1, P))
	}
	if dt >= da && dt >= db {
		C.t2 = (B.t1 + B.t2) / 2
		D.t1 = C.t2
	} else if da >= db {
		C.a2 = (B.a1 + B.a2) / 2
		D.a1 = C.a2
	} else {
		C.b2 = (B.b1 + B.b2) / 2
		D.b1 = C.b2
	}
	solve(C, boxes, passed, outside)
	solve(D, boxes, passed, outside)
}

func main() {
	if len(os.Args) != 3 {
		fmt.Println("usage: bound2 weights-32.txt 0.6055")
		os.Exit(2)
	}
	claim := os.Args[2]
	if !regexp.MustCompile(`^0\.[0-9]{1,6}$`).MatchString(claim) {
		fail("the claim must look like 0.6055")
	}
	den = 1
	for range claim[2:] {
		den *= 10
	}
	num, _ = strconv.ParseInt(claim[2:], 10, 64)
	if num <= 0 {
		fail("the claim must be positive")
	}
	data, err := os.ReadFile(os.Args[1])
	if err != nil {
		fail("cannot read the file")
	}
	for _, c := range data {
		if !strings.ContainsRune("0123456789 \t\r\n", rune(c)) {
			fail("the file must hold only digits, spaces, tabs and line ends")
		}
	}
	word := strings.Fields(string(data))
	if len(word) == 0 {
		fail("empty file")
	}
	M = number(word[0], 2)
	if M < 2 || M > 32 || M&(M-1) != 0 {
		fail("M must be 2, 4, 8, 16 or 32")
	}
	if int64(len(word)) != M*M*M+1 {
		fail("wrong number of weights")
	}
	w := make([]int64, M*M*M)
	for i := range w {
		w[i] = number(word[i+1], 7)
		total += w[i]
	}
	if total == 0 {
		fail("all weights are 0")
	}
	f := func(i, j, k int64) int64 {
		if i < 0 || j < 0 || k < 0 || i >= M || j >= M || k >= M {
			return 0
		}
		return w[(i*M+j)*M+k]
	}
	variation := int64(0)
	for i := int64(0); i < M; i++ {
		for j := int64(0); j <= M; j++ {
			for k := int64(0); k <= M; k++ {
				if v := f(i, j, k); v != f(j, i, k) || v != f(i, k, j) || v != f(M-1-i, j, k) {
					fail("weights are not symmetric")
				}
				if d := f(i, j, k) - f(i, j-1, k) - f(i, j, k-1) + f(i, j-1, k-1); d != 0 {
					terms = append(terms, term{i, j, k, d})
					variation += abs(d)
				}
			}
		}
	}
	if variation >= 1<<34 {
		fail("weights too large for 64 bits")
	}
	left = big.NewInt(M * num)
	right = big.NewInt(2 * P * den)
	right.Mul(right, big.NewInt(total)).Mul(right, big.NewInt(LA*LA))
	const n = 32
	var boxes, passed, outside int64
	next := int64(-1)
	var wg sync.WaitGroup
	for c := 0; c < runtime.NumCPU(); c++ {
		wg.Add(1)
		go func() {
			defer wg.Done()
			var b, p, o int64
			for {
				q := atomic.AddInt64(&next, 1)
				if q >= n*n*n*3/2 {
					break
				}
				u := P / n
				a, y, t := q%n*u, q/n%n*u, q/n/n*u
				solve(box{a, a + u, y, y + u, t, t + u}, &b, &p, &o)
			}
			atomic.AddInt64(&boxes, b)
			atomic.AddInt64(&passed, p)
			atomic.AddInt64(&outside, o)
		}()
	}
	wg.Wait()
	if boxes+outside != n*n*n*3/2+2*(boxes-passed) {
		fail("the boxes do not add up")
	}
	fmt.Printf("%s, claim %d/%d: sum of the weights %d, %d terms, %d boxes tested, %d passed, %d outside, none left: PROVED\n", os.Args[1], num, den, total, len(terms), boxes, passed, outside)
}
