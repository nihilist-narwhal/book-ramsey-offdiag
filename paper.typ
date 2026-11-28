// Sharp Bounds, Universal Partial-Spread Families, and Extremal Dichotomies for Off-Diagonal Book Ramsey Numbers
// Compile with: typst compile paper.typ paper.pdf

#set document(
  title: "Sharp Bounds, Universal Partial-Spread Families, and Extremal Dichotomies for Off-Diagonal Book Ramsey Numbers",
  author: "David Ardila",
)

#set page(
  paper: "us-letter",
  margin: (x: 0.95in, y: 0.9in),
  numbering: "1",
)

#set text(
  font: ("New Computer Modern", "Libertinus Serif", "Times New Roman"),
  size: 10.2pt,
  lang: "en",
)

#set par(
  justify: true,
  leading: 0.6em,
  first-line-indent: 1.2em,
)

#set math.equation(numbering: "(1)")
#show math.equation.where(block: true, numbering: "(1)"): it => {
  if not it.has("label") {
    counter(math.equation).update(v => v - 1)
    math.equation(it.body, block: true, numbering: none)
  } else {
    it
  }
}

#set heading(numbering: "1.1.")
#show heading.where(level: 1): it => {
  v(1.05em, weak: true)
  set text(size: 11.8pt, weight: "bold")
  block(sticky: true, it)
  v(0.4em, weak: true)
}
#show heading.where(level: 2): it => {
  v(0.8em, weak: true)
  set text(size: 10.5pt, weight: "bold")
  block(sticky: true, it)
  v(0.3em, weak: true)
}

#let thm-counter = counter("thm")
#let lem-counter = counter("lem")
#let cor-counter = counter("cor")
#let rem-counter = counter("rem")

#let theorem-box(title: none, body) = {
  thm-counter.step()
  v(0.6em, weak: true)
  block(breakable: true, width: 100%, {
    set par(first-line-indent: 0em)
    strong[Theorem #context thm-counter.display("1")#if title != none [ (#title)]. ]
    emph(body)
  })
}

#let lemma-box(title: none, body) = {
  lem-counter.step()
  v(0.55em, weak: true)
  block(breakable: true, width: 100%, {
    set par(first-line-indent: 0em)
    strong[Lemma #context lem-counter.display("1")#if title != none [ (#title)]. ]
    emph(body)
  })
}

#let corollary-box(title: none, body) = {
  cor-counter.step()
  v(0.5em, weak: true)
  block(breakable: true, width: 100%, {
    set par(first-line-indent: 0em)
    strong[Corollary #context cor-counter.display("1")#if title != none [ (#title)]. ]
    emph(body)
  })
}

#let remark-box(title: none, body) = {
  rem-counter.step()
  v(0.5em, weak: true)
  block(breakable: true, width: 100%, {
    set par(first-line-indent: 0em)
    strong[Remark #context rem-counter.display("1")#if title != none [ (#title)]. ]
    body
  })
}

#let proof(title: "Proof", body) = {
  v(0.25em, weak: true)
  block(breakable: true, width: 100%, {
    set par(first-line-indent: 0em)
    emph[#title. ]
    body
    h(1fr)
    $square$
  })
  v(0.55em, weak: true)
}

#let QR = math.op("QR")
#let NQR = math.op("NQR")
#let codeg = math.op("codeg")
#let tr = math.op("tr")
#let srg = math.op("srg")
#let PAF = math.op("PAF")
#let PCC = math.op("PCC")
#let Cay = math.op("Cay")
#let Aut = math.op("Aut")
#let Seidel = math.op("Seidel")

// ============================================================================
// Title Block
// ============================================================================
#align(center)[
  #text(size: 13.6pt, weight: "bold")[
    Sharp Bounds, Universal Partial-Spread Families,#linebreak()
    and Extremal Dichotomies for Off-Diagonal Book Ramsey Numbers
  ]
  #v(0.6em)
  #text(size: 10.8pt)[
    David Ardila
  ]
  #v(0.25em)
  #text(size: 9.4pt, style: "italic")[
    November 2026
  ]
]

#v(0.6em)

#pad(x: 1.5em)[
  #set text(size: 9.3pt)
  #set par(first-line-indent: 0em)
  *Abstract.* Let $B_n = K_2 + overline(K_n)$ denote the triangular book graph on $n + 2$ vertices. For off-diagonal book Ramsey numbers $R(B_(n-k), B_n)$, Parsons (1978) and Rousseau and Sheehan (1978) proved the classical upper bound $R(B_(n-k), B_n) <= 4n - 2k + 2$ whenever $n > (k^2 + 6k - 3)/12$. Building on recent advances by Dai and Lin (`arXiv:2606.07214v2`), Chung and Wesley (`arXiv:2610.36522v1`), and our companion paper (`book-ramsey-diag`), we establish six theorems that resolve the principal open fronts across upper bounds, extremal strongly regular graphs, exact non-square $k = 3$ families, general odd $k$, even-$n$ $k = 2$, and algebraic tensor obstructions:
  1. *Sharp $k = 4$ even-$n$ upper bound (Theorem 1):* $R(B_(n-4), B_n) <= 4n - 7$ for every even $n >= 4$ with $n != 70$ (the first uniform improvement over Parsons--Rousseau--Sheehan for any $k >= 4$, with unique candidate $srg(273, 136, 65, 70)$ at $n = 70$, immediately sharpening Radziszowski's DS1.18 Table IXa: $R(B_4, B_8) <= 25$, $R(B_6, B_10) <= 33$, $R(B_8, B_12) <= 41$), alongside an exact neighborhood double-counting law forcing even vertex book-deficiency for all $n >= 5$.
  2. *Zero-deficiency SRG dichotomy & infinite exact $4n - 2k + 2$ families (Theorem 2):* A complete Class I/II factorization dichotomy proves that extremal SRGs at $4n - 2k + 1$ are finite for every fixed $k != 3$, while orthogonal polar families $overline(O^+(2m, 2))$ ($m >= 3$) and $O^-(2m, 2)$ ($m >= 4$) achieve exact equality $R(B_(n-k), B_n) = 4n - 2k + 2$ for infinitely many $k -> infinity$, yielding new exact values starting at $R(B_121, B_142) = 528$ and $R(B_110, B_137) = 496$ beyond Nikiforov--Rousseau (2005) / DS1.18 Table IXb ($v <= 280$).
  3. *Unconditional exact non-square $k = 3$ families (Theorem 3):* An elementary zero-Dirichlet pure-Cayley $m = 3^(2k)$ family ($19, 163, 1459, dots$) and a back-circulant partial-spread product over $FF_q^2$ for all prime powers $q equiv 3 mod 4$ (Dirichlet $q equiv 19, 23 mod 28$ and elementary $q = p^(6k+1)$; 32 exact values for $q <= 300$, e.g., $R(B_59, B_62) = 243$, $R(B_179, B_182) = 723$, $R(B_479, B_482) = 1923$) prove exact $R(B_(n-3), B_n) = 4n - 5$, complemented by 8 new sporadic exact values ($n = 8, 9, 12, 13, 14, 16, 20, 22$).
  4. *Universal partial-spread odd-$k$ & disjoint 8-block Szekeres $k = 2$ families (Theorem 4):* Generalizing the partial-spread product yields the first unconditional infinite family hitting $4n - 2k + 1$ for *every* odd $1 <= k <= q$ (including composite odd $k = 15$) across all prime powers $q equiv 3 mod 4$, pinning $2q^2 + 1 <= R(B_((q^2-k)/2), B_((q^2+k)/2)) <= 2q^2 + 2$; an 8-block Szekeres $k = 2$ family proves $R(B_(Q-2), B_Q) = 4Q - 3$ for all prime powers $Q equiv 3 mod 4$ ($Q equiv 23 mod 72$ provably disjoint from Dai--Lin Lemma 1.1 and our companion Theorem 5: $R(B_21, B_23) = 89$, $R(B_77, B_79) = 313$, $R(B_165, B_167) = 665$).
  5. *Even-$n$ $k = 2$ obstructions, 5 new exact values, & Parabola--Paley family (Theorem 5):* Three all-even-$n$ parity obstructions, spectral/trace and exhaustive $t = 4$, $H_12$ ($23,849$ branches), and $R_q$-reflected Szekeres ($864$ quads) barriers explain the even-$n$ bottleneck; a Paley-fixed single-sequence PAF reduction resolves *five new exact even-$n$ values* beyond $n <= 21$: $R(B_20, B_22) = 85$, $R(B_22, B_24) = 93$, $R(B_24, B_26) = 101$, $R(B_26, B_28) = 109$, and $R(B_28, B_30) = 117$; and a bonus closed-form Parabola--Paley construction proves $R(B_(m^2), B_(m^2)) >= 4m^2 + 1$.
  6. *Mod-4 parity law & HCS trace obstruction (Theorem 6):* Any symmetric conference tensor $M times.o C_N + E times.o I_N$ ($N >= 6$) forces $k equiv r - 2 mod 4$ ($r = 2 => k = 0$, ruling out infinite families for all $k equiv 0 mod 4$ and odd $k >= 1$), and any unbordered or bordered HCS matrix obeys $|sum (sigma_i - k)| <= t/2$.

  All symbolic proofs and $76$ raw full-$binom(V, 2)$ bitset graph audits (up to $V = 1,458$) are verified by a zero-dependency Python verifier, alongside $7$ general reduction/infinite-family theorems and $16$ concrete pure-kernel Lean 4.33.1 formal certificates up to $V = 722$ (zero `sorry`, zero `native_decide`).

  #v(0.35em)
  *MSC 2020:* 05C55, 05D10, 05E30, 11T22. #h(1.2em) *Keywords:* Off-diagonal book Ramsey numbers, partial spreads, orthogonal polar graphs, strongly regular graphs, Szekeres Legendre pairs, Lean 4.
]

#v(0.5em)

= Introduction

For graphs $G_1, G_2$, the _Ramsey number_ $R(G_1, G_2)$ is the smallest positive integer $N$ such that every red/blue edge-coloring of $K_N$ contains either a red copy of $G_1$ or a blue copy of $G_2$. The _book graph_ $B_n = K_2 + overline(K_n)$ consists of $n$ triangles sharing a common edge. A graph $G$ on $V$ vertices is a _Ramsey $(B_r, B_s; V)$ graph_ if every edge of $G$ has at most $r - 1$ common neighbors in $G$ and every non-edge of $G$ has at most $s - 1$ common neighbors in $overline(G)$.

Following Goodman @Goo59, Parsons @Par78 and Rousseau and Sheehan @RS78 established the foundational off-diagonal upper bound
$ R(B_(n-k), B_n) <= 4n - 2k + 2 quad "whenever" n > (k^2 + 6k - 3)/12, $ <eq-prs>
together with $R(B_(n-1), B_n) <= 4n - 1$, $R(B_(n-2), B_n) <= 4n - 3$ for $n equiv 2 mod 3$ (with exception $R(B_4, B_6) = 22$), and small values including $R(B_2, B_5) = 16$ and $R(B_1, B_5) = 13$. Faudree, Rousseau, and Sheehan @FRS82 and Nikiforov and Rousseau @NR05a @NR05b later connected strongly regular graphs (SRGs) to exact values meeting @eq-prs (compiled up to $v <= 280$ in Radziszowski's Dynamic Survey DS1.18 @Rad26[Tables IXa--IXb]) and resolved the strongly asymmetric linear regime $R(B_m, B_n) = 2n + 3$ ($n >= c m$), while Conlon @Con19 settled the diagonal asymptotics $R(B_n, B_n) = (4 + o(1))n$.

In 2025--2026, exact book Ramsey theory experienced rapid progress across multiple fronts: Lidický, McKinley, Pfender, and Van Overberghe @LMPV25, Wesley @Wes26, and Kalfus and Lidický @KL26 determined small values for $n <= 21$ on $k in {0, 1, 2}$ (plus $R(B_3, B_6) = 19$ and $R(B_3, B_7) = 20$); Dai and Lin @DL26 proved $R(B_(n-2), B_n) <= 4n - 3$ for all $n >= 3, n != 6$ and constructed $k = 2$ lower bounds from diagonal-$+1$ symmetric Hadamard matrices of order $2n - 2 = 4m^2$; and Chung and Wesley @CW26 (see also @CDW26) resolved broad families for $R(B_(n-1), B_n) = 4n - 1$. In our companion paper @Ard26, we introduced a zero-loss *Goodman--Variance Identity*, proved the sharp $k = 3$ bound $R(B_(n-3), B_n) <= 4n - 4$ with $R(B_(n-3), B_n) <= 4n - 5$ whenever $n - 1$ is non-square (and a Menon bijection at $n = m^2 + 1$), resolved all four odd residue classes $n equiv 1, 3, 5, 7 mod 8$ for $R(B_(n-2), B_n) = 4n - 3$, and obtained unconditional infinite families reaching $4n - 2k + 1$ for every $k equiv 2 mod 4$.

Six sharp questions remained open in the off-diagonal landscape:
(i) Can @eq-prs be uniformly improved below $4n - 2k + 2$ for any $k >= 4$?
(ii) Does $R(B_(n-k), B_n) <= 4n - 2k + 1$ hold uniformly for large $k$, or is $4n - 2k + 2$ achieved for infinitely many $k -> infinity$?
(iii) Does any infinite family match the non-square bound $R(B_(n-3), B_n) = 4n - 5$ of @Ard26[Theorem 1]?
(iv) Does any unconditional infinite family reach $4n - 2k + 1$ for odd $k >= 5$ (including composite odd $k$), and can $k = 2$ be resolved outside conference-matrix orders?
(v) Why has the *even-$n$* slice $R(B_(n-2), B_n) = 4n - 3$ ($V equiv 4 mod 8$) resisted all classical block-matrix constructions, and can exact even-$n$ values be pushed beyond $n <= 20$?
(vi) What general algebraic laws govern symmetric conference tensors and Hadamard--Conference--Seidel (HCS) matrices across all offsets $k$?

This paper resolves all six questions through Theorems 1--6:
- *Section 2 (Theorems 1 & 2):* Sharp $k = 4$ even-$n$ upper bound $R(B_(n-4), B_n) <= 4n - 7$ ($n != 70$), exact neighborhood double-counting law, complete Class I/II SRG dichotomy at $4n - 2k + 1$, and two unconditional infinite exact $4n - 2k + 2$ families via $overline(O^+(2m, 2))$ and $O^-(2m, 2)$.
- *Section 3 (Lemma 1, Theorems 3 & 4):* Odd-order two-block complement-block reduction, two unconditional infinite exact non-square $k = 3$ families ($3^(2k)$ and back-circulant partial-spread over $FF_q^2$) plus $8$ new sporadic values, universal partial-spread lower bounds for *every* odd $1 <= k <= q$, and a positive-density disjoint $8$-block Szekeres $k = 2$ family ($Q equiv 23 mod 72$).
- *Section 4 (Theorem 5):* Complete parity, spectral, and exhaustive block-algebra obstructions for even-$n$ $k = 2$, Paley-fixed single-sequence PAF reduction yielding *five new exact even-$n$ values* ($n = 22, 24, 26, 28, 30$), and a bonus closed-form Parabola--Paley diagonal family ($R(B_(m^2), B_(m^2)) >= 4m^2 + 1$).
- *Section 5 (Theorem 6):* General Mod-4 Parity Law $k equiv r - 2 mod 4$ for symmetric conference tensors and exact HCS Trace Obstruction $|sum (sigma_i - k)| <= t/2$.
- *Section 6:* Zero-dependency Python verification ($76$ raw full-$binom(V, 2)$ bitset audits up to $V = 1,458$) and standalone pure-kernel Lean 4.33.1 formal certificates (`BookRamseyOffDiag`).

= Sharp $k = 4$ Even-$n$ Upper Bound and Zero-Deficiency SRG Dichotomy

Throughout this paper, for a graph $G$ on $V$ vertices with adjacency matrix $A_G$, its symmetric zero-diagonal _Seidel matrix_ $S = J_V - I_V - 2 A_G$ has entries $S_(u v) = -1$ on red edges, $+1$ on blue non-edges, and row sums $sigma_u = sum_w S_(u w) = (V - 1) - 2 d_u$. By inclusion--exclusion (cf. @CW26[Lemma 1] @Ard26), for all $u != v$,
$
  codeg_G (u, v) &= 1/4 (V - 4 - sigma_u - sigma_v + (S^2)_(u v)) &&quad (S_(u v) = -1), \
  codeg_(overline(G)) (u, v) &= 1/4 (V - 4 + sigma_u + sigma_v + (S^2)_(u v)) &&quad (S_(u v) = +1).
$ <eq-seidel-codeg>
In particular, when $V = 4n - 2k$, $G$ is a Ramsey $(B_(n-k), B_n; 4n - 2k)$ graph if and only if for all $u != v$,
$ (S^2)_(u v) <= -S_(u v) (sigma_u + sigma_v - 2k). $ <eq-seidel-k>

We also recall the zero-loss *Goodman--Variance Identity* (@Ard26[Theorem 1]): for any Ramsey $(B_(n-k), B_n; N)$ graph $G$ ($M = N - 1$) with nonnegative _book-deficiency_ $Delta_("book") = frac(1, 2) sum_(v=1)^N (Delta_R (v) + Delta_B (v)) = frac(1, 2) sum_(v=1)^N Delta(v)$, where $Delta_R (v) = sum_(u in N(v)) ((n - k - 1) - codeg_G (v, u))$ and $Delta_B (v) = sum_(w in overline(N)(v)) ((n - 1) - codeg_(overline(G)) (v, w))$,
$ 3 sum_(v=1)^N (d_v - frac(3M - k, 6))^2 + sum_(v=1)^N Delta(v) = frac(k^2 - 3M(M - (4n - 2k)), 12) N. $ <eq-goodman-var>
At $N = 4n - 2k + 1$ ($M = 4n - 2k$), the right-hand side equals $(k^2/12) N$, which matches the integrality floor $3 op("dist")(7k/6, ZZ)^2 N$ only for $k in {0, 1, 2, 3}$. At $k = 4$, however, pairing @eq-goodman-var with a *Local Handshaking Parity Lemma* on both neighborhoods breaks through the 1978 Parsons--Rousseau--Sheehan barrier for every even $n != 70$.

#theorem-box(title: [Sharp $k = 4$ Even-$n$ Upper Bound and Exact Neighborhood Double-Counting Law])[
  1. *(Uniform Improvement over Parsons--Rousseau--Sheehan at $k = 4$):* For every even integer $n >= 4$ with $n != 70$,
     $ R(B_(n-4), B_n) <= 4n - 7. $ <eq-k4-even>
     At $n = 70$, $R(B_66, B_70) = 274$ if and only if there exists $srg(273, 136, 65, 70)$. In particular, @eq-k4-even is tight at $n = 6$ ($R(B_2, B_6) = 17$ @Rad26) and immediately sharpens open entries of Radziszowski's DS1.18 Table IXa: $R(B_4, B_8) <= 25$, $R(B_6, B_10) <= 33$, $R(B_8, B_12) <= 41$.
  2. *(Exact Neighborhood Double-Counting Law for all $n >= 5$):* Let $G$ be any Ramsey $(B_(n-4), B_n; 4n - 7)$ graph with adjacency matrix $A$, degrees $d_v = (2n - 5) + x_v$, $S_x = sum_v x_v$, and vertex book-deficiency $Delta(v) = Delta_R (v) + Delta_B (v)$. Then $S_x$ is odd, $Delta(v)$ is *even* for every vertex $v$, and
     $ 2 A bold(x) = (S_x + 1) bold(1) - bold(w), wide w_v := x_v^2 + x_v + Delta(v). $ <eq-k4-dc>
]

#proof[
  For $n = 4$, $R(B_0, B_4) = 6 <= 9 = 4(4) - 7$ trivially ($B_0 = K_2$). Assume $n >= 5$ and let $G$ be a Ramsey $(B_(n-4), B_n; N)$ graph on $N = 4n - 7$ vertices ($M = 4n - 8$). Writing $d_v = (2n - 5) + x_v$ ($x_v in ZZ$) in @eq-goodman-var at $k = 4$ gives
  $ 3 sum_(v=1)^N (x_v - 1/3)^2 + sum_(v=1)^N Delta(v) = 4/3 N <==> sum_(v=1)^N (3 x_v^2 - 2 x_v + Delta(v)) = N. $ <eq-k4-gv>

  *Part 1 ($n >= 6$ even).* Inspect the per-vertex contribution $c(v) := 3 x_v^2 - 2 x_v + Delta(v)$ in @eq-k4-gv:
  - If $x_v = 0$, then $d_v = 2n - 5$ is *odd*, and every vertex in $G[N(v)]$ has degree at most $n - 5$, which is also *odd* (since $n$ is even). By the Handshaking Lemma in $G[N(v)]$, $2|E(G[N(v)])| = (2n - 5)(n - 5) - Delta_R (v)$ is even, forcing $Delta_R (v) >= 1$. Simultaneously, $overline(G)[overline(N)(v)]$ has $M - d_v = 2n - 3$ (odd) vertices of maximum degree $n - 1$ (odd), so Handshaking in $overline(G)[overline(N)(v)]$ forces $Delta_B (v) >= 1$. Hence $Delta(v) >= 2$, giving $c(v) = Delta(v) >= 2 > 1$.
  - If $x_v = 1$, then $c(v) = 1 + Delta(v) >= 1$, with equality iff $Delta(v) = 0$.
  - If $x_v <= -1$ or $x_v >= 2$, then $3 x_v^2 - 2 x_v >= 5 > 1$.

  Summing over all $N$ vertices in @eq-k4-gv forces $x_v = 1$ ($d_v = 2n - 4$) and $Delta(v) = 0$ for every $v$, so $G = srg(4n - 7, 2n - 4, n - 5, n)$. Its discriminant is $(lambda - mu)^2 + 4(d - mu) = (-5)^2 + 4(n - 4) = 4n + 9$. Setting $s = sqrt(4n + 9)$ (odd integer $>= 5$), the eigenvalue multiplicities are
  $ f, g = (2n - 4) plus.minus frac(8(n - 2), s) = (2n - 4) plus.minus (2s - 34/s). $
  Integrality forces odd $s divides 34$, hence $s in {1, 17}$. Only $s = 17$ yields $n >= 6$, uniquely giving $n = (17^2 - 9)/4 = 70$ and $srg(273, 136, 65, 70)$.

  *Part 2 (all $n >= 5$).* Double-counting red edges between $N(v)$ and $overline(N)(v)$ gives: from $N(v)$, $sum_(u in N(v)) (d_u - 1) - (d_v (n - 5) - Delta_R (v)) = d_v (2n - 6) + (A bold(x))_v - d_v (n - 5) + Delta_R (v)$; from $overline(N)(v)$, $sum_(w in overline(N)(v)) d_w - ((M - d_v)(M - d_v - 1) - (M - d_v)(n - 1) + Delta_B (v))$. Subtracting simplifies identically to $2(A bold(x))_v - S_x + Delta(v) + x_v^2 + x_v - 1 = 0$, proving @eq-k4-dc. Since $sum_v d_v = N(2n - 5) + S_x$ is even and both $N = 4n - 7$ and $2n - 5$ are odd, $S_x$ is odd. As $2(A bold(x))_v$ and $x_v^2 + x_v$ are always even, $Delta(v) equiv S_x + 1 equiv 0 mod 2$ for every vertex $v$.
]

Given Theorem 1, it is natural to ask whether $R(B_(n-k), B_n) <= 4n - 2k + 1$ holds uniformly for larger $k$. The next theorem answers this definitively in the negative while completely classifying all zero-deficiency SRGs at $v = 4n - 2k + 1$.

#theorem-box(title: [Complete Zero-Deficiency SRG Dichotomy and Infinite Exact $4n - 2k + 2$ Orthogonal Polar Families])[
  1. *(Complete Zero-Deficiency SRG Dichotomy):* An $srg(v, d, lambda, mu)$ achieves $v = 2(r + s) + 1 = 4n - 2k + 1$ (with $r = lambda + 1$, $s = v - 1 - 2d + mu$, $k = s - r$) if and only if $v = 4d - 2 lambda - 2 mu - 1$, in which case the SRG feasibility equation factors identically as
     $ (v - 1 - d) mu - d(d - lambda - 1) = -(d - 2 mu)(d - lambda - mu - 1) = 0. $ <eq-srg-fact>
     Consequently, every extremal zero-deficiency SRG falls into one of two classes:
     - *Class I ($d = lambda + mu + 1 <==> d = 2n - k$):* Empty for every odd $k >= 1$ (since $v d$ is odd); for every fixed even $k >= 2$, multiplicity integrality forces $s = sqrt(4n + (k - 1)^2) divides k(k^2 + 1)$, leaving *at most finitely many $n$* (unique $n = 6$ at $k = 2$; unique candidate $n = 70$ at $k = 4$).
     - *Class II ($d = 2 mu <==> d = 2n - 4k/3$):* Requires $3 divides k$ ($k = 3t$). At $t = 1$ ($k = 3$) this recovers the infinite Menon bijection $n = m^2 + 1$ @GS70 @Ard26[Theorem 1]; for every fixed $t >= 2$ ($k = 3t >= 6$), multiplicity integrality forces $s = sqrt(4n + t^2 - 6t + 1) divides t(t^2 - 1)$, leaving *at most finitely many $n$*.
  2. *(Two Unconditional Infinite Exact $4n - 2k + 2$ Families as $k -> infinity$):* Over $FF_2^(2m)$, both orthogonal polar families @BVM22[§2.6] lie in Class II and achieve exact equality in @eq-prs:
     - *Hyperbolic quadric complements $overline(O^+(2m, 2))$ ($m >= 3$):* $srg(2^(2m-1) + 2^(m-1) - 1, 2^(2m-2), 2^(2m-3) - 2^(m-2), 2^(2m-3))$ has $k = 3(2^(m-2) - 1) in {3, 9, 21, 45, dots}$ and strictly satisfies $n > (k^2 + 6k - 3)/12$ for all $m >= 3$, proving
       $ R(B_(2^(2m-3) - 2^(m-2) + 1), B_(2^(2m-3) + 2^(m-1) - 2)) = 2^(2m-1) + 2^(m-1) = 4n - 2k + 2 quad (forall m >= 3). $
     - *Elliptic quadric graphs $O^-(2m, 2)$ ($m >= 4$):* $srg(2^(2m-1) - 2^(m-1) - 1, 2^(2m-2) - 2^(m-1) - 2, 2^(2m-3) - 2^(m-1) - 3, 2^(2m-3) - 2^(m-2) - 1)$ has $k = 3(2^(m-2) + 1) in {15, 27, 51, dots}$ and strictly satisfies $n > (k^2 + 6k - 3)/12$ for all $m >= 4$ (meeting the boundary at $m = 3$, the Schläfli graph, where $R(B_2, B_11) = 28$ @FRS82 @Wes26), proving
       $ R(B_(2^(2m-3) - 2^(m-1) - 2), B_(2^(2m-3) + 2^(m-2) + 1)) = 2^(2m-1) - 2^(m-1) = 4n - 2k + 2 quad (forall m >= 4). $
]

#proof[
  *Part 1.* From $r = lambda + 1$ and $s = v - 1 - 2d + mu$, $v = 2(r + s) + 1$ rearranges to $v = 4d - 2 lambda - 2 mu - 1$. Substituting $v - 1 - d = 3d - 2 lambda - 2 mu - 2$ into $(v - 1 - d) mu - d(d - lambda - 1)$ yields $-d^2 + d(lambda + 3 mu + 1) - 2 mu(lambda + mu + 1) = -(d - 2 mu)(d - lambda - mu - 1)$, proving @eq-srg-fact.
  - In *Class I*, $d = lambda + mu + 1$ with $lambda = n - k - 1$ and $s - r = k$ gives $mu = n$ and $d = 2n - k$. Since $v = 4n - 2k + 1$ is odd, Handshaking forces $d$ even, hence $k$ even. The SRG discriminant is $(lambda - mu)^2 + 4(d - mu) = (k + 1)^2 + 4(n - k) = 4n + (k - 1)^2 = s^2$, and the multiplicity numerator $2d + (v - 1)(lambda - mu) = -k(4n - 2k) = -k(s^2 - (k^2 + 1))$ requires $s divides k(k^2 + 1)$, bounding $n$ finitely for each fixed even $k$.
  - In *Class II*, $d = 2 mu$ with $v = 4d - 2 lambda - 2 mu - 1 = 3d - 2 lambda - 1$ and $v = 4n - 2k + 1$, $lambda = n - k - 1$ gives $3d = 6n - 4k$, forcing $3 divides k$ ($k = 3t$), $d = 2n - 4t$, and $mu = n - 2t$. The discriminant is $(t + 1)^2 + 4(n - 2t) = 4n + t^2 - 6t + 1 = s^2$, and the multiplicity numerator $2d + (v - 1)(lambda - mu) = -t(4n - 6t + 2) = -t(s^2 - (t^2 - 1))$ vanishes identically at $t = 1$ (recovering the Menon family $n = m^2 + 1$) and forces $s divides t(t^2 - 1)$ for every fixed $t >= 2$, bounding $n$ finitely.

  *Part 2.* The classical SRG parameters of $overline(O^+(2m, 2))$ and $O^-(2m, 2)$ (@BVM22[§2.6]) satisfy $d = 2 mu$ and $v = 4n - 2k + 1$ identically. For $overline(O^+(2m, 2))$, $12n - (k^2 + 6k - 3) = 3 dot 2^(2m-4)(2^3 - 3) + 6 dot 2^(m-2) > 0$ for all $m >= 3$. For $O^-(2m, 2)$, $12n - (k^2 + 6k - 3) = 15 dot 2^(2m-4) - 30 dot 2^(m-2) = 15 dot 2^(m-2)(2^(m-2) - 2)$, which is strictly positive for all $m >= 4$ and $0$ at $m = 3$. Applying @eq-prs yields exact equality $R(B_(n-k), B_n) = v + 1 = 4n - 2k + 2$ for every such $m$.
]

Theorem 2 unifies the isolated $m = 4$ orthogonal polar entries in Nikiforov and Rousseau @NR05b / DS1.18 Table IXb ($v <= 280$) into two unconditional infinite families and immediately yields new exact values starting at $R(B_121, B_142) = 528$ and $R(B_110, B_137) = 496$ (@tab-polar).

#figure(
  {
    set text(size: 8.4pt)
    table(
      columns: 6,
      align: (left, center, right, left, left, left),
      stroke: (x, y) => if y == 0 { (bottom: 0.8pt, top: 1pt) } else if y == 6 { (bottom: 1pt) } else { none },
      inset: 3.3pt,
      [*Polar Graph*], [$m$], [$k$], [*SRG $(v, d, lambda, mu)$*], [*Exact $R(B_(n-k), B_n) = 4n - 2k + 2$*], [*Status vs. DS1.18 Table IXb*],
      [$overline(O^+(6, 2))$], [3], [3], [$(35, 16, 6, 8)$], [$R(B_7, B_10) = 36$], [Known (@RS78, @Ard26)],
      [$overline(O^+(8, 2))$], [4], [9], [$(135, 64, 28, 32)$], [$R(B_29, B_38) = 136$], [Isolated in Table IXb @NR05b],
      [$overline(O^+(10, 2))$], [5], [21], [$(527, 256, 120, 128)$], [*$R(B_121, B_142) = 528$*], [*New ($v > 280$)*],
      [$O^-(6, 2)$], [3], [9], [$(27, 10, 1, 5)$], [$R(B_2, B_11) = 28$], [Known (Schläfli @FRS82 @Wes26)],
      [$O^-(8, 2)$], [4], [15], [$(119, 54, 21, 27)$], [$R(B_22, B_37) = 120$], [Isolated in Table IXb @NR05b],
      [$O^-(10, 2)$], [5], [27], [$(495, 238, 109, 119)$], [*$R(B_110, B_137) = 496$*], [*New ($v > 280$)*],
    )
  },
  caption: [First three members of both infinite exact $4n - 2k + 2$ orthogonal polar families in Theorem 2 (all six raw full-$binom(V, 2)$ bitset verified in `verify.py`).],
) <tab-polar>

= Exact Non-Square $k = 3$ Families, Universal Odd-$k$ Partial Spreads, and Disjoint Szekeres $k = 2$

In @Ard26[Theorem 1], the Goodman--Variance Identity proved $R(B_(n-3), B_n) <= 4n - 5$ whenever $n - 1$ is not a perfect square, yet no infinite family matching $4n - 5$ was known—only small values $R(B_1, B_4) = 11$ and $R(B_3, B_6) = 19$ @LMPV25 @Wes26. More broadly, no unconditional infinite family reaching $4n - 2k + 1$ was known for any odd $k >= 5$. We resolve both problems simultaneously via a unified odd-order two-block Seidel reduction.

#lemma-box(title: [Odd-Order Two-Block Complement-Block Reduction])[
  Let $k >= 1$ and $m = 2n - k$ be odd integers. Let $U$ be a symmetric zero-diagonal $plus.minus 1$ matrix of order $m$ with $U bold(1)_m = u bold(1)_m$ ($u$ even), and let $W$ be a $plus.minus 1$ matrix of order $m$ with $W bold(1)_m = W^top bold(1)_m = k bold(1)_m$ satisfying $U W = W U$. Form the $2m times 2m$ symmetric Seidel matrix $S = mat(U, W; W^top, -U)$.
  1. Every cross pair has $(S^2)_(u v) = 0$ and $sigma_1 + sigma_2 = (u + k) + (k - u) = 2k$, achieving exact red co-degree $n - k - 1$ and exact blue co-degree $n - 1$.
  2. $S$ defines a Ramsey $(B_(n-k), B_n; 2m)$ graph if and only if for all $i != j$,
     $ (U^2 + W W^top)_(i j) <= -2 u U_(i j) wide "and" wide (U^2 + W^top W)_(i j) <= -2 u U_(i j). $ <eq-odd-cb>
  3. *(Conference Specialization, $u = 0$):* If $U$ is the Seidel matrix of a conference graph of order $m equiv 1 mod 4$ ($U^2 = m I_m - J_m$, $U bold(1)_m = bold(0)$), then $S$ is a $(2n - k - 2)$-regular Ramsey $(B_(n-k), B_n; 2m)$ graph if and only if
     $ (W W^top)_(i j) <= +1 wide "and" wide (W^top W)_(i j) <= +1 wide (forall i != j). $ <eq-odd-cb-conf>
]

#proof[
  Since $U = U^top$ and $U W = W U$, we have $W^top U = (U W)^top = (W U)^top = U W^top$, so $S^2 = op("diag")(U^2 + W W^top, U^2 + W^top W)$. Top-block vertices have row sum $sigma_1 = u + k$ ($sigma_1 + sigma_1 - 2k = 2u$, $S = +U$) and bottom-block vertices have $sigma_2 = k - u$ ($sigma_2 + sigma_2 - 2k = -2u$, $S = -U$). Plugging into @eq-seidel-k immediately yields Parts 1 and 2, and substituting $(U^2)_(i j) = -1$ ($i != j$) at $u = 0$ yields @eq-odd-cb-conf (connecting $(B_(n-3), B_n; 2m)$ to optimal-autocorrelation binary sequences of period $m equiv 1 mod 4$ @ADHKM01).
]

== Unconditional Exact Non-Square $k = 3$ Families

#theorem-box(title: [Unconditional Infinite Exact Non-Square $k = 3$ Families and Eight New Sporadic Values])[
  1. *(Elementary Zero-Dirichlet Pure-Cayley $3^(2k)$ Family):* For every integer $k >= 1$, set $m = 3^(2k)$ and $n = (3^(2k) + 3)/2$. Over $G = (FF_(3^(2k)), +) tilde.equiv ZZ_3^(2k) = (FF_(3^(2k-1)), +) times ZZ_3$, let $A = QR(FF_(3^(2k)))$ and $C = (QR(FF_(3^(2k-1))) times {0, 1}) union (NQR(FF_(3^(2k-1))) times {2})$. Then the two-block complement Cayley graph $Gamma(A, overline(A), C)$ on $V = 2 dot 3^(2k) = 4n - 6$ vertices proves unconditionally (with zero analytic number theory)
     $ R(B_((3^(2k) - 3)/2), B_((3^(2k) + 3)/2)) = 2 dot 3^(2k) + 1 = 4n - 5 quad (forall k >= 1), $
     yielding $R(B_3, B_6) = 19$, $R(B_39, B_42) = 163$, $R(B_363, B_366) = 1459$, $R(B_3279, B_3282) = 13123, dots$
  2. *(Back-Circulant Partial-Spread Product Family for ALL Prime Powers $q equiv 3 mod 4$):* For every prime power $q >= 3$ with $q equiv 3 mod 4$ ($m = q^2$, $n = (q^2 + 3)/2$), pairing an $(x, y) |-> (-x, y)$-invariant partial-spread conference graph $U$ on $FF_q^2$ with $W = A_2 times.o I_q + (I_q + T) R times.o T$ gives a $(q^2 - 2)$-regular Ramsey $(B_((q^2-3)/2), B_((q^2+3)/2); 2q^2)$ graph, proving
     $ R(B_((q^2 - 3)/2), B_((q^2 + 3)/2)) >= 2 q^2 + 1 = 4n - 5, $
     with *exact equality* $R(B_((q^2-3)/2), B_((q^2+3)/2)) = 2 q^2 + 1$ whenever $(q^2 + 1)/2$ is not a square—that is, for every prime power $q equiv 3 mod 4$ outside the sparse negative-Pell solutions $q^2 - 2 y^2 = -1$ (only $q = 7, 239$ for $q <= 8000$). In particular:
     - *(Dirichlet positive-density primes, both $n equiv 2, 6 mod 8$):* Every prime $q equiv 19, 23 mod 28$ has $(q^2 + 1)/2 equiv 6 mod 7$ (non-square), with $q equiv 19, 51 mod 56 => n equiv 6 mod 8$ and $q equiv 23, 47 mod 56 => n equiv 2 mod 8$.
     - *(Elementary zero-Dirichlet prime powers):* $q = p^(6k+1)$ ($k >= 0$) for any fixed prime $p equiv 19, 23 mod 28$.
     For $q <= 300$, this resolves $32$ exact values, starting at $R(B_3, B_6) = 19$, $R(B_59, B_62) = 243$, $R(B_179, B_182) = 723$, $R(B_263, B_266) = 1059$, $R(B_363, B_366) = 1459$, and $R(B_479, B_482) = 1923$.
  3. *(Eight New Sporadic Exact Non-Square Values):* Direct two-block complement-block witnesses on $ZZ_(2n-3)$ (including odd $n$ with $u = plus.minus 2$ and $n equiv 0 mod 4$) establish
     $ R(B_5, B_8) = 27, quad R(B_6, B_9) = 31, quad R(B_9, B_12) = 43, quad R(B_10, B_13) = 47, $
     $ R(B_11, B_14) = 51, quad R(B_13, B_16) = 59, quad R(B_17, B_20) = 75, quad R(B_19, B_22) = 83. $
]

#proof[
  *Part 1.* Set $m_1 = 3^(2k-1) equiv 3 mod 4$. Both the Paley conference Seidel matrix $U = J_m - I_m - 2 Cay(G, A)$ and $W = J_m - 2 Cay(G, C)$ are abelian Cayley matrices on $ZZ_3^(2k)$, hence $U W = W U$. Letting $T_1$ be the skew-conference Paley matrix on $(FF_(m_1), +)$ ($T_1^top = -T_1$, $T_1 bold(1) = bold(0)$, $T_1 T_1^top = m_1 I_(m_1) - J_(m_1)$) and $M_3 = op("circ")(-1, -1, +1)$ on $ZZ_3$ ($M_3 bold(1) = M_3^top bold(1) = -bold(1)$, $M_3 M_3^top = M_3^top M_3 = 4 I_3 - J_3$), we have $W = J_3 times.o I_(m_1) + M_3 times.o T_1$ with $W bold(1) = W^top bold(1) = +3 bold(1)$. Since $M_3 J_3 = J_3 M_3^top = -J_3$, the linear $T_1$ cross-term cancels identically:
  $ W W^top = W^top W = 3 J_3 times.o I_(m_1) + (4 I_3 - J_3) times.o (m_1 I_(m_1) - J_(m_1)). $
  Its off-diagonal entries are $-3$ (same $ZZ_3$-block, $a != 0$), $4 - m_1 <= +1$ (different $ZZ_3$-blocks, $a = 0$, as $m_1 >= 3$), and $+1$ (different $ZZ_3$-blocks, $a != 0$). Lemma 1(3) gives $R(B_(n-3), B_n) >= 4n - 5$. Since $2(n - 1) = 3^(2k) + 1 equiv 1 mod 3 => n - 1 equiv 2 mod 3$ is never a square, @Ard26[Theorem 1(2)] forces equality.

  *Part 2.* This is the $k = 3$ specialization of Theorem 4(1) proved immediately below, combined with @Ard26[Theorem 1(2)] whenever $(q^2 + 1)/2$ is non-square. For $q equiv 19, 23 mod 28$, $q equiv 3 mod 4$ and $q equiv plus.minus 2 mod 7 => (q^2 + 1)/2 equiv 6 mod 7$, which is a quadratic non-residue mod $7$; the same congruence holds for $q = p^(6k+1)$ by Fermat's Little Theorem.

  *Part 3.* Explicit generating pairs $(A, C)$ on $ZZ_(2n-3)$ for $n in {8, 9, 12, 13, 14, 16, 20, 22}$ are listed and raw full-$binom(V, 2)$ bitset verified in `verify.py` (Step 3); each has non-square $n - 1$, so @Ard26[Theorem 1(2)] yields exact equality. (At $n = 7, m = 11$, exhaustive search confirms $0$ cyclic two-block CB witnesses; $R(B_4, B_7) in {22, 23}$ @LMPV25 remains open.)
]

#remark-box(title: [Structural Classifications for $(B_(n-3), B_n; 4n - 6)$])[
  Four sharp structural obstructions explain why Lemma 1 is the natural mechanism at $k = 3$: (i) *Complete SRG classification:* Any $srg(4n - 6, d, lambda, mu)$ realizing $(B_(n-3), B_n; 4n - 6)$ ($n >= 5$) has $lambda = n - 4$, $mu = n - 1 - 2 delta$ ($d = 2n - 4 - delta$), forcing $n - 1 = 3 delta^2$ and $(4 delta - 1) divides 15$, leaving *uniquely* $n = 4$ (Petersen / $K_(5,5)$) and the isolated parameter set $srg(190, 90, 45, 40)$ at $n = 49$ (`verify.py`, Step 3); (ii) *Bordered obstructions:* Exhaustive asymptotic checks confirm $0$ solutions for bordered $4$-block conference $P$, bordered $4$-block Szekeres, bordered $4$-block $C_N$, and bordered $t = 8, b = 6$ ($U^top U = 8 I_6$ leaves $0$ of $32,768$ valid $6 times 6$ Seidel $W$); (iii) *$(2r)$-block conference parity:* No symmetric $M in {plus.minus 1}^(2r times 2r)$ ($r >= 3$ odd) satisfies $(M^2)_(a b) <= 0$ off-diagonal @Ard26; and (iv) *Imbalance-$+3$ autocorrelation floor:* Cauchy--Schwarz on $W bold(1)_m = +3 bold(1)_m$ forces $max_(u != v)(W W^top)_(u v) >= +1$ ($m equiv 1 mod 4$, tight in Theorem 3!) and $>= +3$ ($m equiv 3 mod 4$).
]

== Universal Partial-Spread Odd-$k$ Family and Disjoint 8-Block Szekeres $k = 2$

#theorem-box(title: [Universal Partial-Spread Odd-$k$ Family, Disjoint 8-Block Szekeres $k = 2$, and Complementary Bounds])[
  1. *(Universal Partial-Spread Family for EVERY Odd $k >= 1$):* For every prime power $q >= 3$ with $q equiv 3 mod 4$ and *every* odd integer $k$ with $1 <= k <= q$, there exists an explicit $(q^2 - (k + 1)/2)$-regular Ramsey $(B_((q^2-k)/2), B_((q^2+k)/2); 2q^2)$ graph, proving
     $ R(B_((q^2 - k)/2), B_((q^2 + k)/2)) >= 2 q^2 + 1 = 4n - 2k + 1. $ <eq-univ-oddk>
     This is exact at $k = 1$ ($R(B_((q^2-1)/2), B_((q^2+1)/2)) = 2q^2 + 1$ @RS78) and at non-square $k = 3$ (Theorem 3(2)); for every odd $k >= 5$ (prime, prime power, or composite, e.g. $k = 15$) and every prime power $q >= k$ with $q equiv 3 mod 4$, the threshold $n > (k^2 + 6k - 3)/12$ holds automatically ($6q^2 >= 6k^2 > k^2 - 3$), pinning
     $ 2 q^2 + 1 <= R(B_((q^2 - k)/2), B_((q^2 + k)/2)) <= 2 q^2 + 2. $
  2. *(Disjoint Positive-Density 8-Block Szekeres $k = 2$ Family):* For every prime power $Q >= 7$ with $Q equiv 3 mod 4$, replacing $W_4$ by $W = -epsilon H$ in the $8$-block Szekeres matrix of @Ard26[Theorem 3] proves
     $ R(B_(Q - 2), B_Q) = 4Q - 3. $ <eq-szek8-k2>
     In particular, for every Dirichlet prime $Q equiv 23 mod 72$, $n = Q$ is provably *100% disjoint* from both @DL26[Lemma 1.1] and every conference-order and recursive family in @Ard26[Theorem 5], yielding strictly new exact values starting at $R(B_21, B_23) = 89$ ($Q = 23$), $R(B_77, B_79) = 313$ ($Q = 79$), and $R(B_165, B_167) = 665$ ($Q = 167$).
  3. *(Complementary Odd-$k$ and Non-Square $k = 3$ Families):*
     - *Baer-coset switching ($k = q$ odd prime power $>= 3$):* Seidel-switching the bordered Paley conference matrix $C_(q^2+1)$ on $(q - 1)/2$ additive cosets of $FF_q subset.eq FF_(q^2)$ (@GS67 @Sei73 @BVM22[§10.4]) yields $R(B_((q-1)^2/4), B_((q+1)^2/4)) >= q^2 + 2 = 4n - 2k + 1$ at smaller vertex order $V = q^2 + 1$.
     - *Menon $H_4 times.o P_q$ positive-density non-square $k = 3$ family:* For every conference graph $P_q$ ($q equiv 1 mod 4$), $S = (2 I_4 - J_4) times.o P_q + (J_4 - I_4) times.o I_q$ yields $4q + 1 <= R(B_(q-1), B_(q+2)) <= 4q + 3$ (strictly beating monotonicity bounds on this residue class).
]

#proof[
  *Part 1.* Let $q = p^r equiv 3 mod 4$ be any prime power, so $-1 in.not (FF_q^*)^2$ and $FF_q^*$ partitions into $(q - 1)/2$ opposite pairs ${s, -s}$.
  1. *$(x, y) |-> (-x, y)$-invariant partial-spread conference graph $U$ on $FF_q^2$:* Choose $(q - 3)/4$ opposite pairs ${s, -s} subset.eq FF_q^*$, set $cal(S) = union {s, -s}$, and let $A = L_0 union L_infinity union union.big_(s in cal(S)) L_s subset.eq FF_q^2 without {(0, 0)}$ be the union of $(q + 1)/2$ lines through the origin (a classical partial spread of order $q^2$). Then $U = J_(q^2) - I_(q^2) - 2 Cay(FF_q^2, A)$ satisfies $U = U^top$, $U bold(1) = bold(0)$, and $U^2 = q^2 I_(q^2) - J_(q^2)$. Because $L_0, L_infinity$ are fixed and $L_s <-> L_(-s)$ under $(x, y) |-> (-x, y)$ while $cal(S) = -cal(S)$, $U$ commutes with $R times.o I_q$, where $R_(u, v) = bold(1)_(u + v = 0)$ is additive negation on $FF_q$.
  2. *Skew-Paley $T$ and symmetric back-circulant factor $B$:* Let $T_(u, v) = chi_q (v - u)$ ($T^top = -T$, $T bold(1) = bold(0)$, $T^2 = -q I_q + J_q$, $R T R = -T$) and set $B = (I_q + T) R$. Then $B^top = R(I_q - T) = (I_q + T) R = B$, $B bold(1) = bold(1)$, and $B^2 = (I_q + T)(I_q - T) = (q + 1) I_q - J_q$.
  3. *Arbitrary symmetric Cayley matrix $A_k$ of row sum $+k$:* Since $1 <= k <= q$ and $k, q$ are odd, $m_0 := (q - k)/2 in {0, dots, (q - 1)/2}$. Form a negation-invariant subset $D subset.eq FF_q$ of size $m_0$ using $0$ (if $m_0$ is odd) plus $floor(m_0/2)$ opposite pairs ${d, -d} subset.eq FF_q^*$, and set $(A_k)_(x_1, x_2) = -1$ if $x_2 - x_1 in D$ and $+1$ otherwise. Then $A_k = A_k^top$, $A_k bold(1)_q = k bold(1)_q$, and $A_k$ commutes with both $T$ and $R$, hence $A_k B = B A_k = B A_k^top$.
  4. *Verification of Lemma 1(3):* Set $W = A_k times.o I_q + B times.o T$. Because $U$ is Cayley on $FF_q^2$ and commutes with $R times.o I_q$, we have $U W = W U$. Also $W bold(1)_(q^2) = W^top bold(1)_(q^2) = k bold(1)_(q^2)$. Since $A_k B = B A_k^top$ and $T^top = -T$, the linear $T$ cross-term cancels identically:
     $ W W^top = W^top W = A_k^2 times.o I_q + B^2 times.o (-T^2) = A_k^2 times.o I_q + ((q + 1) I_q - J_q) times.o (q I_q - J_q). $
     Checking all three off-diagonal entry types $((x_1, y_1) != (x_2, y_2))$:
     - $x_1 = x_2, y_1 != y_2$: $-q <= +1$;
     - $x_1 != x_2, y_1 != y_2$: $+1 <= +1$;
     - $x_1 != x_2, y_1 = y_2$: $(A_k^2)_(x_1, x_2) - (q - 1) <= q - (q - 1) = +1$, holding *uniformly for every odd $1 <= k <= q$* by Cauchy--Schwarz on $plus.minus 1$ rows of length $q$!
     Lemma 1(3) yields @eq-univ-oddk, and @eq-prs gives the upper bound $2q^2 + 2$ ($2q^2 + 1$ at $k = 1$).

  *Part 2.* Let $q = (Q - 1)/2$ (odd), let $(X_0, Y_0)$ be Szekeres's zero-diagonal Legendre pair @Sze69 with $epsilon = chi(2) in {-1, +1}$ ($X_0^2 - Y_0^2 = 2q I_q - 2 J_q - 2 epsilon X_0$), and set $H = J_4 - 2 J_("anti")$ ($epsilon = -1$) or $H = 2 I_4 - J_4$ ($epsilon = +1$), so $H = H^top$, $H_(a a) = +1$, $H^2 = 4 I_4$, $H bold(1)_4 = -2 epsilon bold(1)_4$. Setting $W = -epsilon H$ gives $W = W^top$, $H W = W H$, $W^2 = 4 I_4$, and $W bold(1)_4 = +2 bold(1)_4$. Forming $U = H times.o X_0 + epsilon(H - I_4) times.o I_q$, $V = -epsilon H times.o Y_0 + W times.o I_q$, and $S = mat(U, V; V^top, -U)$ yields $U V = V U$, $U bold(1)_(4q) = epsilon bold(1)_(4q)$, $V bold(1)_(4q) = +2 bold(1)_(4q)$, hence $sigma_("top") = 2 + epsilon$, $sigma_("bot") = 2 - epsilon$. Cross-blocks of $S^2$ vanish with $sigma_("top") + sigma_("bot") = 4$, while on both diagonal blocks,
  $ U^2 + V V^top = (8q + 5) I_(4q) - 8 I_4 times.o J_q - 2 epsilon H times.o X_0 + (-2H + 4 I_4) times.o I_q, $
  satisfying $(U^2 + V V^top)_(u v) <= -2 epsilon U_(u v)$ on every off-diagonal pair ($a = b, i != j$: $-8 - 2 epsilon (X_0)_(i j)$; $a != b, i != j$: $-2 epsilon U_(u v)$; $a != b, i = j$: $-2 H_(a b) = -2 epsilon U_(u v)$). Thus $R(B_(Q-2), B_Q) >= 4Q - 3$, and @DL26[Theorem 1.2] forces equality @eq-szek8-k2. For $Q equiv 23 mod 72$, $Q equiv 7 mod 8$ gives $2(Q - 1) equiv 12 mod 16$ (non-square, excluding @DL26[Lemma 1.1]) and excludes $H_4 times.o P$ ($3 mod 8$), $t = 4, 12$ ($5 mod 8$), $t = 8, 16$ ($1 mod 8$), and recursive amplification ($1 mod 8$) in @Ard26[Theorem 5], while $Q equiv 5 mod 9 => 3 parallel (Q - 2)$, so $Q - 2$ is never a sum of two squares (excluding $t = 2$ conference orders). (Note: $Q = 47, 67$ have Mathon/Gritsenko conference orders $Q - 2 in {45, 65}$ @Mat78 @Gri21, and $Q = 71$ overlaps Table IXb's $R(B_69, B_71) = 281$; strictly new exact values begin at $Q = 23, 79, 167$.)

  *Part 3.* For Baer-coset switching, $(q^2 - 1)/(q - 1) = q + 1$ is even, so $chi_(q^2)$ is $+1$ on each nonzero difference inside any additive coset $a + FF_q$ and sums to $-1$ on $a + FF_q$ from outside; switching on $(q - 1)/2$ cosets yields a regular symmetric conference matrix $S'$ of order $q^2 + 1$ with $(S')^2 = q^2 I$ and row sum $+q$, giving $R(B_((q-1)^2/4), B_((q+1)^2/4)) >= q^2 + 2$. For Menon $H_4 times.o P_q$, $S bold(1)_(4q) = 3 bold(1)_(4q)$ and $S^2 = 4 I_4 times.o (q I_q - J_q) + (-4 J_4 - 2(2 I_4 - J_4)) times.o P_q + (3 I_4 + 2(J_4 - I_4)) times.o I_q$, giving max red co-degree $q - 2$ and max blue co-degree $q + 1$; since $n - 1 = q + 1 equiv 2 mod 4$ is non-square, @Ard26[Theorem 1(2)] gives $R(B_(q-1), B_(q+2)) <= 4q + 3$.
]

= Even-$n$ Slice $R(B_(n-2), B_n) = 4n - 3$: Obstructions, Five New Exact Values, and Parabola--Paley Family

While @Ard26[Theorem 5] and Theorem 4(2) resolve all four *odd* residue classes $n equiv 1, 3, 5, 7 mod 8$ for $R(B_(n-2), B_n) = 4n - 3$, the *even-$n$* slice ($V = 4n - 4 = 4q equiv 4 mod 8$, $q = n - 1$ odd) remained open beyond $n <= 20$ @LMPV25 @Wes26 @KL26 @DL26. Theorem 5 gives a complete structural diagnosis of why every classical abelian, conference-tensor, and Szekeres block algebra fails for even $n$, introduces a Paley-fixed single-sequence reduction settling *five new exact even-$n$ values* ($n = 22, 24, 26, 28, 30$), and uncovers a bonus closed-form diagonal family sitting at exact zero autocorrelation violation.

#theorem-box(title: [Even-$n$ $k = 2$: Parity and Exhaustive Obstructions, Five New Exact Values, and Parabola--Paley Family])[
  Let $n >= 4$ be even and $q = n - 1 >= 3$ be odd ($V = 4n - 4 = 4q$).
  1. *(Seidel Anatomy, Unique $n = 6$ Exception, and Non-Circulant Regularity):* A graph $G$ on $V = 4q$ vertices is Ramsey $(B_(q-1), B_(q+1); 4q)$ iff $(S^2)_(u v) <= S_(u v)(4 - sigma_u - sigma_v)$ ($u != v$). Goodman--Variance gives exact book-deficiency $Delta_("book") = 2q^2$ (regular $sigma equiv +1$), $2q^2 - 4q$ (balanced Even Complement-Block $sigma in {+1, +3}$), and $2q^2 - 8q$ (regular $sigma equiv +3$). The unique exception to $R(B_(n-2), B_n) <= 4n - 3$ is $n = 6$ ($R(B_4, B_6) = 22$ via $overline(T(7))$). At $n = 4$, the $5$-regular *non-circulant* graph $L(Q_3) + M_6$ (cuboctahedron plus $6$ antipodal edges) is Ramsey $(B_2, B_4; 12)$.
  2. *(Three Unconditional All-Even-$n$ Parity Obstructions):* For *every* even $n >= 4$, no Ramsey $(B_(n-2), B_n; 4n - 4)$ graph exists in any of the following three classes:
     - *(a)* any $1$-block abelian Cayley graph $Cay(G, A)$ on any abelian group $|G| = 4q$ (any degree $k$);
     - *(b)* any $2$-block regular ($B = A$) abelian Cayley graph on any abelian group $|G| = 2q$ (any $k_A, |C|$);
     - *(c)* any symmetric--symmetric $2$-block Even Complement-Block graph $Gamma(A, J - I - A, C)$ on $|G| = 2q$ with both $A = -A$ and $C = -C$ (any $k_A$).
  3. *(Spectral, Trace, and Exhaustive Block-Algebra Obstructions):*
     - *(a)* Any conference tensor $S = M_P times.o P_p + M_I times.o I_p$ ($M_P$ symmetric Hadamard of order $t = 4q_0$) forces $overline(sigma) in [3/2, 5/2]$, ruling out all regular solutions ($sigma equiv +1, +3$).
     - *(b)* Exhaustive searches confirm $0$ solutions at $t = 4$ (all $108 times 64$ pairs, min $S^2$-viol $+4$) and at $t = 12$ across all signed-diagonal switchings $D H_12 D$ of $H_12 = C_6 times.o A_2 + I_6 times.o B_2$ with balanced $sigma_a in {+1, +3}$ (all $23,849$ skew $(Z, W)$ pairs / $429$ $Aut(C_6) slash {plus.minus I}$ orbits $times$ all even $c$: $18,469$ valid $plus.minus 1$ matrices $K$, $237$ with $(K^2)_(a b) <= 0$ off-diagonal, $0$ hits).
     - *(c)* Exhaustive $4$-block Szekeres audits confirm $0$ universal solutions both unreflected ($108 times 64$, min viol $+4$) and $R_q$-reflected ($864 times 64$, $0$ universal hits for $epsilon = plus.minus 1$).
     - *(d)* Master-HCS at $t = 1$ ($K_2 times.o C_(2q) + P_2 times.o I_(2q)$) and the non-abelian Frobenius graph on $FF_q times.r ZZ_4$ ($q equiv 5 mod 8$) both hit an exact $+1$ co-degree barrier (blue co-degree $q + 1$ on red edges for $t = 1$; red co-degree $q - 1$ solely on block pairs ${0, 2}, {1, 3}$ for Frobenius).
  4. *(Paley-Fixed PAF Reduction and Five Brand-New Exact Even-$n$ Values):* Setting $k_A = q - 1$ in the $2$-block Even Complement-Block reduction (@Ard26[Lemma 1(2)]) reduces $(B_(q-1), B_(q+1); 4q)$ without loss to $a, c : G -> {plus.minus 1}$ ($|G| = 2q$) with $a(-x) = a(x)$, $a(0) = +1$, $sum a = sum c = +2$, and $PAF_a (d) + PAF_c (d) <= 0$ ($forall d != 0$). For prime powers $q equiv 1 mod 4$, fixing Paley $a(0, x) = delta_0(x) + chi(x)$, $a(1, x) = delta_0(x) - chi(x)$ on $ZZ_2 times FF_q$ cuts the search space to a *single* sequence $c = (c_0, c_1)$ satisfying $(sum c_0)^2 + (sum c_1)^2 <= 4q - 2$. Combining explicit $2$-block ECB witnesses (including Paley-fixed at $q = 29, V = 116$) with @DL26[Theorem 1.2] establishes *five new exact even-$n$ values* beyond @LMPV25 and @Wes26 ($n <= 21$):
     $
       R(B_20, B_22) = 85, quad R(B_22, B_24) = 93, quad R(B_24, B_26) = 101, \
       R(B_26, B_28) = 109, quad R(B_28, B_30) = 117.
     $ <eq-five-even>
  5. *(Bonus Unconditional Parabola--Paley Diagonal Family):* For every prime power $m equiv 3 mod 4$, on $G = ZZ_2 times FF_m^2$ ($q = m^2 equiv 1 mod 8$), pairing norm-Paley $a(0, x, y) = delta_(0,0) + chi(x^2 + y^2)$, $a(1, x, y) = delta_(0,0) - chi(x^2 + y^2)$ with the parabola--Legendre pair $c_0(x, y) = -delta_(y, x^2) + chi(y - x^2)$, $c_1(x, y) = +delta_(y, x^2) + chi(y - x^2)$ achieves $PAF_a (d) + PAF_c (d) <= 0$ identically for all $d != 0$ at $sum c = 0$, giving an elementary closed-form proof of
     $ R(B_(m^2), B_(m^2)) >= 4 m^2 + 1 quad (forall "prime powers" m equiv 3 mod 4). $ <eq-parabola-paley>
]

#proof[
  *Part 1.* Plugging $V = 4q, k = 2$ into @eq-seidel-k and @eq-goodman-var yields the Seidel criterion and exact slacks $Delta_("book") = 2q^2, 2q^2 - 4q, 2q^2 - 8q$ directly; $L(Q_3) + M_6$ is raw bitset verified in `verify.py` (Step 5).

  *Part 2 (Parity Obstructions).*
  - *(a)* Any abelian group $G$ of order $4q$ ($q$ odd) has Sylow $2$-subgroup $ZZ_4$ or $ZZ_2^2$, so $|G without 2G| >= 2q$. For every $d in G without 2G$, $x |-> d - x$ is a fixed-point-free involution on ${x in A : x - d in A}$, forcing $A A[d]$ *even*. Both required bounds—$q - 2$ ($d in A$) and $2k - 3q + 2$ ($d in.not A$)—are *odd*, incurring parity loss $>= 1$ on all $|G without 2G| >= 2q$ elements. Writing $k = 2q - 1 + delta$, total slack is $k(q - 2) + (4q - 1 - k)(2k - 3q + 2) - k(k - 1) = -3 delta^2 + delta + q <= q < 2q$, contradiction.
  - *(b)* In a $2$-block regular abelian Cayley graph ($B = A$, $d = k_A + c$), $A C = C A$ makes every cross co-degree $2 dot A C[t]$ even against odd bounds $q - 2$ and $2d - 3q + 2$, losing $>= 2q$ per vertex against total per-vertex slack $2 Delta_("book")/(4q) = -3(d - (2q - 1))^2 + (d - (2q - 1)) + q <= q < 2q$, contradiction.
  - *(c)* In $Gamma(A, J - I - A, C)$ on $|G| = 2q$, cross bounds force $|C| = q - 1$. Let $H = 2G tilde.equiv ZZ_q$ be the unique index-$2$ subgroup. If $A = -A$ and $C = -C$, then every $d in G without H$ ($q$ elements) has even $A A[d] + C C[d]$ against odd bounds $q - 2$ and $2 k_A - q$ (@Ard26[Lemma 1(2)]), losing $>= q$. Writing $k_A = q - 1 + delta$, intra-block slack is $-3 delta(delta - 1) + (q - 2) <= q - 2 < q$, contradiction.

  *Part 3.* Part (a) is the $k = 2, b = 0$ case of Theorem 6(2) below. For (b), at $t = 12$ with $sigma_a in {+1, +3}$, setting $K = M_I + op("diag")(sigma - 2)$ reduces the off-diagonal Seidel equations to $H_12 K + K H_12 = D$ with $H_12 D = D H_12$; since $H_12$ has no zeros, $D = c I_12$ ($c$ even, $|c| <= 12$). Decomposing $K = X times.o A_2 + Y times.o B_2 + Z times.o S_2 + W times.o I_2$ forces $W = -frac(1, 2)(C_6 Z - Z C_6)$, yielding $23,849$ valid skew $(Z, W)$ ($429$ orbits under $Aut(C_6) slash {plus.minus I}$ of order $60$); exhaustive backtracking over all even $c$ finds $18,469$ $plus.minus 1$ matrices $K$, $237$ with $(K^2)_(a b) <= 0$ off-diagonal, and $0$ matching $(D K D) bold(1) = 2 + 2 op("diag")(K)$. Parts (c)--(d) are verified exhaustively in `verify.py` (Step 5 and `--exhaustive`).

  *Part 4.* At $k_A = q - 1$, both bounds in @Ard26[Lemma 1(2)] equalize to $q - 2$, and $a = 1 - 2 bold(1)_A, c = 1 - 2 bold(1)_C$ satisfy $PAF_a (d) + PAF_c (d) = 8 - 4q + 4(A A[d] + C C[d]) <= 0$. For $q equiv 1 mod 4$, Paley-fixed $a$ has exact $PAF_a (0, r) = -2$, $PAF_a (1, 0) = 4 - 2q$, $PAF_a (1, r) = +2$ ($r != 0$), reducing the system to $PAF_c (0, r) <= +2$, $PAF_c (1, 0) <= 2q - 4$, $PAF_c (1, r) <= -2$ ($r != 0$); summing $PAF_(c_0) (r) + PAF_(c_1) (r) <= 2$ over $r != 0$ gives $(sum c_0)^2 + (sum c_1)^2 <= 4q - 2$. Explicit witnesses for every even $n = 4..30$ (including Paley-fixed at $n = 6, 14, 18, 30$ and the five new values @eq-five-even) are raw full-$binom(V, 2)$ bitset verified in `verify.py` (Step 5), and @DL26[Theorem 1.2] establishes equality.

  *Part 5.* Since $m equiv 3 mod 4$, $-1 in NQR_m$, so $x^2 + y^2 = 0 <==> (x, y) = (0, 0)$ and $chi(x^2 + y^2)$ is the quadratic character of $FF_(m^2)$, giving $PAF_a (0, r) = -2$, $PAF_a (1, 0) = 4 - 2m^2$, $PAF_a (1, r) = +2$ ($r != 0$). For $c_0(x, y) = -delta_(y, x^2) + chi(y - x^2)$ ($sum c_0 = -m$) and $c_1(x, y) = +delta_(y, x^2) + chi(y - x^2)$ ($sum c_1 = +m$):
  - At $d x = 0, d y != 0$: setting $z = y - x^2$, $chi(d y) + chi(-d y) = 0$ cancels boundary terms in $PAF_(c_0), PAF_(c_1)$, giving $PAF_c (0, (0, d y)) = -2m$; in cross-correlations, $PCC_(c_0, c_1) (0, d y) + PCC_(c_1, c_0) (0, d y) = m(-1 - 2 chi(d y)) + m(-1 + 2 chi(d y)) = -2m$.
  - At $d x = d y = 0$: $PAF_c (1, (0, 0)) = 2(m^2 - 2m)$.
  - At $d x != 0$: the parabola $S = {(x, x^2)}$ satisfies $S S[d x, d y] = 1$, $PAF_h (d x, d y) = 0$ for $h(x, y) = chi(y - x^2)$, and linear cross-terms vanish via $sum_x chi(x - z) = 0$, yielding $PAF_(c_0) = PAF_(c_1) = +1$, $PCC_(c_0, c_1) = PCC_(c_1, c_0) = -1$, hence $PAF_c (0, (d x, d y)) = +2$ and $PAF_c (1, (d x, d y)) = -2$.
  Thus $PAF_a (d) + PAF_c (d) <= 0$ identically for all $d != 0$, yielding $A A[d] + C C[d] <= m^2 - 1$ at $|A| = m^2 - 1, |C| = m^2$. By @Ard26[Lemma 1(1)], $Gamma(A, J - I - A, C)$ is Ramsey $(B_(m^2), B_(m^2); 4m^2)$, proving @eq-parabola-paley. (Note that lifting $|C| = m^2 -> m^2 - 1$, i.e., $sum c = 0 -> +2$, while preserving the exact autocorrelation bounds $(<= +2, <= -2)$ is the sharpest remaining target for an unconditional infinite even-$n$ theorem.)
]

#pagebreak(weak: true)
= General Algebraic Obstructions for Symmetric Conference Tensors and HCS Matrices

To map the exact boundaries of block-tensor methods across *all* off-diagonal offsets $k >= 0$—explaining why $k equiv 2 mod 4$ works in @Ard26[Theorems 5--6] whereas $k equiv 0 mod 4$ ($k >= 4$) and odd $k >= 1$ resist symmetric conference tensors—we establish two general algebraic laws.

#theorem-box(title: [Mod-4 Parity Law for Symmetric Conference Tensors and HCS Trace Obstruction])[
  1. *(Mod-4 Parity Law):* Let $C_N$ be any symmetric conference matrix of order $N >= 6$, let $M in {plus.minus 1}^(r times r)$ be symmetric with $M bold(1)_r = bold(0)$ ($r$ even), and let $E in {plus.minus 1}^(r times r)$ be symmetric zero-diagonal with arbitrary row sums $sigma_1, dots, sigma_r$ ($D_sigma = op("diag")(sigma_1, dots, sigma_r)$). If $S = M times.o C_N + E times.o I_N$ defines a Ramsey $(B_(n-k), B_n; 4n - 2k)$ graph ($V = r N = 4n - 2k$), then
     $ M(E + D_sigma - k I_r) + (E + D_sigma - k I_r) M = 0 wide "and" wide k equiv r - 2 mod 4. $ <eq-mod4-law>
     In particular, $r = 2 => k = 0$, and no odd $k >= 1$ ever occurs. Moreover, no *infinite* symmetric conference tensor family $M times.o C_N + E times.o I_N$ ($N -> infinity$) can ever reach $4n - 2k + 1$ for any $k equiv 0 mod 4$ ($k >= 4$) or any odd $k >= 1$.
  2. *(HCS Trace Obstruction):* Let $P_q$ be a conference graph of order $q equiv 1 mod 4$, let $H$ be a symmetric Hadamard matrix of order $t$, let $C$ ($t times t$) and $W$ ($b times b$, $b >= 0$) be symmetric zero-diagonal $plus.minus 1$, and let $U in {plus.minus 1}^(t times b)$ satisfy $U^top bold(1)_t = bold(0)$ and $(U U^top)_(i j) <= 0$ ($i != j$). If the unbordered ($b = 0$) or bordered ($b > 0$) HCS matrix
     $ Sigma = mat(H times.o P_q + C times.o I_q, U times.o bold(1)_q; U^top times.o bold(1)_q^top, W) $
     is Ramsey $(B_(n-k), B_n; t q + b)$ ($V = t q + b = 4n - 2k$) for large $q$ with top-block row sums $sigma_i = (C bold(1)_t + U bold(1)_b)_i$, then
     $ |sum_(i=1)^t (sigma_i - k)| <= t / 2. $ <eq-hcs-trace>
     Consequently, *no regular even-$k$ HCS graph* ($sigma_i equiv k plus.minus 1$) can ever exist (for any $b >= 0$). For unbordered HCS ($b = 0$) with two-class row sums $sigma_i = k plus.minus 1$ and symmetric Hadamard $X = C + op("diag")(sigma - k)$, we further obtain $tr(H) = 0$, $sum_i (sigma_i - k) = 0$, and $t = k^2 + 4$ (explaining $t = 8$ at $k = 2$ and ruling out $t = 16$ at $k = 4$).
]

#proof[
  *Part 1.* For $p, q in {1, dots, r}$ and $u != v$, $(S^2)_((p, u), (q, v)) = (M E + E M)_(p q) (C_N)_(u v)$ while $S_((p, u), (q, v)) = M_(p q) (C_N)_(u v)$. Since $N >= 6$, $(C_N)_(u v)$ takes both signs $plus.minus 1$, so @eq-seidel-k requires both $-M_(p q)(M E + E M)_(p q) <= sigma_p + sigma_q - 2k$ and $+M_(p q)(M E + E M)_(p q) <= 2k - (sigma_p + sigma_q)$, forcing exact equality $(M E + E M)_(p q) = M_(p q)(2k - sigma_p - sigma_q)$, i.e., $M(E + D_sigma - k I_r) + (E + D_sigma - k I_r) M = 0$. Reading the $(p, p)$ diagonal entry gives $M_(p p)(sigma_p - k) + sum_(q != p) M_(p q) E_(p q) = 0$, hence
  $ k = sigma_p + M_(p p) sum_(q != p) M_(p q) E_(p q) = sum_(q != p) (1 + M_(p p) M_(p q)) E_(p q) = sum_(q != p \ M_(p q) = M_(p p)) 2 E_(p q). $
  Because $M bold(1)_r = bold(0)$, exactly $r/2 - 1$ off-diagonal entries in row $p$ of $M$ equal $M_(p p)$, so $k$ is a sum of $r/2 - 1$ terms in ${plus.minus 2}$, forcing $k equiv 2(r/2 - 1) = r - 2 mod 4$ (and $k = 0$ at $r = 2$). On $u = v, p != q$, $(S^2)_((p, u), (q, u)) = (N - 1)(M^2)_(p q) + (E^2)_(p q) <= -E_(p q)(sigma_p + sigma_q - 2k)$, which for large $N$ forces $(M^2)_(p q) <= 0$ ($p != q$). Since no symmetric zero-row-sum $M in {plus.minus 1}^(r times r)$ with $(M^2)_(p q) <= 0$ ($p != q$) exists for any $r equiv 2 mod 4, r >= 6$ (@Ard26[Remark 2]), no infinite family exists for any $k equiv 0 mod 4$ ($k >= 4$) or odd $k >= 1$.

  *Part 2.* Set $X = C + op("diag")(sigma_1 - k, dots, sigma_t - k)$. The $u != v$ Seidel inequalities on the upper-left block of $Sigma^2$ (whose $J_q$-coefficient is $U U^top - t I_t$) give $|(H X + X H)_(i i)| <= t - b$ and $|(H X + X H)_(i j)| <= -(U U^top)_(i j)$ ($i != j$). Multiplying $H X + X H$ on the left by $H$ ($H^2 = t I_t$) and taking the trace yields
  $ 2 t sum_(i=1)^t (sigma_i - k) = tr(t X + H X H) = sum_(i=1)^t sum_(j=1)^t H_(i j) (H X + X H)_(i j). $
  Since $U^top bold(1)_t = bold(0)$, $sum_(i != j) (-(U U^top)_(i j)) = sum_(i=1)^t (U U^top)_(i i) = t b$, whence $|2 t sum_i (sigma_i - k)| <= t(t - b) + t b = t^2$, proving @eq-hcs-trace. Regular even-$k$ matrices have $|sigma_i - k| = 1$ with uniform sign, giving $|sum (sigma_i - k)| = t > t/2$, impossible. At $b = 0$ with $X^2 = t I_t$, $(H X + X H)_(i j) = 0$ ($i != j$) forces $H X + X H = c I_t$, and decomposing into the $plus.minus sqrt(t)$ eigenspaces of $H$ forces $n_+ = n_- = t/2$, $tr(H) = 0$, $sum(sigma_i - k) = 0$, and $t = k^2 + 4$.
]

= Computational and Pure-Kernel Lean 4.33.1 Verification

All symbolic proofs across Theorems 1--6 together with *$76$ independent raw full-$binom(V, 2)$ bitset adjacency-matrix audits* (making zero algebraic assumptions in the graph checker, up to $V = 1,458$ vertices and $1,062,153$ pairs, including non-prime finite fields $FF_9, FF_27, FF_81$) execute in $approx 5.4$ seconds via `python3 -B verify.py` (`--fast` runs all symbolic proofs plus $71$ raw graphs up to $V = 722$ in $approx 1.1$ seconds; `--exhaustive` additionally verifies the $23,849$-branch $H_12$ enumeration). Selected newly established exact values and tight bounds appear in @tab-summary.

In addition, the standalone pure-kernel *Lean 4.33.1* package in `lean/` (9 modules, 3,884 lines, namespace `BookRamseyOffDiag`) formalizes *7 general reduction and infinite-family theorems* in full generality (`oddCB_bookFree`, `oddCB_conf_bookFree`, `compBlock_bookFree`, `evenCB_bookFree`, `szekeres8_k2_bookFree` covering both $epsilon = plus.minus 1$, `partialSpread_oddK_bookFree` for arbitrary finite fields $FF_q$ with $q equiv 3 mod 4$ and odd $1 <= k <= q$, and `orthOplus_bookFree` for all $m >= 3$ via Walsh--Hadamard character sums over $FF_2^(2m)$) together with *16 concrete graph-level* `SimpleGraph (Fin V)` certificates up to $V = 722$ bundled in `bookRamseyOffDiag_certified_suite` (@tab-lean). The entire package builds cleanly via `lake build` in 19.1 s wall time (1,945 jobs, cached Mathlib v4.33.1) with zero errors, zero warnings, zero `sorry`, zero `native_decide` (`Lean.ofReduceBool`), and zero option overrides; `#print axioms` confirms that all 24 exported theorems depend strictly on `[propext, Classical.choice, Quot.sound]`.

#figure(
  {
    set text(size: 7.7pt)
    table(
      columns: 5,
      align: (left, left, right, left, left),
      stroke: (x, y) => if y == 0 { (bottom: 0.8pt, top: 1pt) } else if y == 16 { (bottom: 1pt) } else { none },
      inset: (x: 4pt, y: 3.1pt),
      [*Lean Theorem*], [*Family / Param.*], [$V$], [*Certified Lower Bound*], [*Status*],
      [`ramsey_orth_Oplus8_29_38_ge_136`], [Thm 2, $overline(O^+(8, 2))$, $k=9$], [135], [$R(B_29, B_38) >= 136$], [Exact ($= 136$, Table IXb)],
      [`ramsey_orth_Oplus10_121_142_ge_528`], [Thm 2, $overline(O^+(10, 2))$, $k=21$], [527], [$R(B_121, B_142) >= 528$], [New exact ($= 528$, $v > 280$)],
      [`ramsey_k3_5_8_ge_27`], [Thm 3, sporadic $ZZ_13$], [26], [$R(B_5, B_8) >= 27$], [New $k=3$ exact ($= 27$)],
      [`ramsey_k3_6_9_ge_31`], [Thm 3, sporadic $ZZ_15$ (odd $n$)], [30], [$R(B_6, B_9) >= 31$], [New $k=3$ exact ($= 31$)],
      [`ramsey_k3_39_42_ge_163`], [Thm 3, elem. $3^(2k)$ ($k=2$)], [162], [$R(B_39, B_42) >= 163$], [Zero-Dirichlet exact ($= 163$)],
      [`ramsey_k3_59_62_ge_243`], [Thm 3, part.-spread $q=11$], [242], [$R(B_59, B_62) >= 243$], [Partial-spread exact ($= 243$)],
      [`ramsey_k3_179_182_ge_723`], [Thm 3, part.-spread $q=19$], [722], [$R(B_179, B_182) >= 723$], [Dirichlet $19 mod 28$ ($= 723$)],
      [`ramsey_k5_58_63_ge_243`], [Thm 4, univ. $q=11, k=5$], [242], [$R(B_58, B_63) >= 243$], [1st infinite $k=5$ ($<= 244$)],
      [`ramsey_k7_57_64_ge_243`], [Thm 4, univ. $q=11, k=7$], [242], [$R(B_57, B_64) >= 243$], [1st infinite $k=7$ ($<= 244$)],
      [`ramsey_k2_21_23_ge_89`], [Thm 4, 8-blk Szekeres $Q=23$], [88], [$R(B_21, B_23) >= 89$], [1st $23 mod 72$ exact ($= 89$)],
      [`ramsey_k2_77_79_ge_313`], [Thm 4, 8-blk Szekeres $Q=79$], [312], [$R(B_77, B_79) >= 313$], [Disjoint non-conf. ($= 313$)],
      [`ramsey_even_k2_20_22_ge_85`], [Thm 5, even-$n$ ECB ($n=22$)], [84], [$R(B_20, B_22) >= 85$], [New exact even-$n$ ($= 85$)],
      [`ramsey_even_k2_22_24_ge_93`], [Thm 5, even-$n$ ECB ($n=24$)], [92], [$R(B_22, B_24) >= 93$], [New exact even-$n$ ($= 93$)],
      [`ramsey_even_k2_24_26_ge_101`], [Thm 5, even-$n$ ECB ($n=26$)], [100], [$R(B_24, B_26) >= 101$], [New exact even-$n$ ($= 101$)],
      [`ramsey_even_k2_26_28_ge_109`], [Thm 5, even-$n$ ECB ($n=28$)], [108], [$R(B_26, B_28) >= 109$], [New exact even-$n$ ($= 109$)],
      [`ramsey_even_k2_28_30_ge_117`], [Thm 5, Paley-fixed ($q=29$)], [116], [$R(B_28, B_30) >= 117$], [New exact even-$n$ ($= 117$)],
    )
  },
  caption: [All $16$ concrete pure-kernel Lean 4.33.1 formal certificates in `lean/` (namespace `BookRamseyOffDiag`, combined in `bookRamseyOffDiag_certified_suite` alongside $7$ general reduction/infinite-family theorems). Each proves $exists Gamma :$ `SimpleGraph (Fin V)` satisfying `NoRedBook` $Gamma r$ and `NoBlueBook` $Gamma s$, using strictly `[propext, Classical.choice, Quot.sound]`.],
) <tab-lean>

#figure(
  {
    set text(size: 8.1pt)
    table(
      columns: 6,
      align: (center, left, right, right, left, left),
      stroke: (x, y) => if y == 0 { (bottom: 0.8pt, top: 1pt) } else if y == 19 { (bottom: 1pt) } else { none },
      inset: (x: 3.4pt, y: 3.4pt),
      [*Thm*], [*Family / Param.*], [$k$], [$V$], [*New Exact Value / Bound*], [*Novelty / Status*],
      [Thm 1], [Even-$n$ $k=4$ UB], [4], [---], [$R(B_4, B_8) <= 25$, $R(B_6, B_10) <= 33$], [1st uniform UB $< 4n - 2k + 2$ ($k >= 4$)],
      [Thm 2], [$overline(O^+(10, 2))$], [21], [527], [$R(B_121, B_142) = 528$], [Exact $4n - 2k + 2$ beyond Table IXb],
      [Thm 2], [$O^-(10, 2)$], [27], [495], [$R(B_110, B_137) = 496$], [Exact $4n - 2k + 2$ beyond Table IXb],
      [Thm 3], [Elem. $3^(2k)$ ($k=2$)], [3], [162], [$R(B_39, B_42) = 163$], [Zero-Dirichlet non-sq $4n - 5$],
      [Thm 3], [Elem. $3^(2k)$ ($k=3$)], [3], [1,458], [$R(B_363, B_366) = 1459$], [Zero-Dirichlet non-sq $4n - 5$],
      [Thm 3], [Part.-Spread $q=11$], [3], [242], [$R(B_59, B_62) = 243$], [Back-circulant $FF_11^2$ exact],
      [Thm 3], [Part.-Spread $q=19$], [3], [722], [$R(B_179, B_182) = 723$], [Dirichlet $19 mod 28$ ($n equiv 6 mod 8$)],
      [Thm 3], [Part.-Spread $q=23$], [3], [1,058], [$R(B_263, B_266) = 1059$], [Dirichlet $23 mod 28$ ($n equiv 2 mod 8$)],
      [Thm 3], [Sporadic $ZZ_(2n-3)$], [3], [26--82], [$R(B_5, B_8)=27, R(B_6, B_9)=31, dots, 83$], [8 new exact values (incl. odd $n$)],
      [Thm 4], [Univ. Odd-$k$, $q=11$], [5], [242], [$243 <= R(B_58, B_63) <= 244$], [1st infinite $4n - 2k + 1$ ($k = 5$)],
      [Thm 4], [Univ. Odd-$k$, $q=19$], [15], [722], [$723 <= R(B_173, B_188) <= 724$], [Composite odd $k = 15$],
      [Thm 4], [Univ. Odd-$k$, $q=27$], [15], [1,458], [$1459 <= R(B_357, B_372) <= 1460$], [Non-prime $FF_27^2$, composite $k = 15$],
      [Thm 4], [8-blk Szekeres $Q=23$], [2], [88], [$R(B_21, B_23) = 89$], [1st $23 mod 72$ disjoint from @DL26/@Ard26],
      [Thm 4], [8-blk Szekeres $Q=79$], [2], [312], [$R(B_77, B_79) = 313$], [Disjoint non-conf. ($7 parallel 77$)],
      [Thm 4], [8-blk Szekeres $Q=167$], [2], [664], [$R(B_165, B_167) = 665$], [Dirichlet $23 mod 72$ exact],
      [Thm 5], [Even-$n$ ECB ($n=22..28$)], [2], [84--108], [$R(B_20,B_22)=85, dots, R(B_26,B_28)=109$], [4 new exact even-$n$ beyond $n <= 21$],
      [Thm 5], [Paley-fixed ($q=29$)], [2], [116], [$R(B_28, B_30) = 117$], [5th new exact even-$n$ ($V = 116$)],
      [Thm 5], [Parabola--Paley $m=11$], [0], [484], [$R(B_121, B_121) >= 485$], [Closed-form $ZZ_2 times FF_m^2$ diagonal],
      [Thm 6], [Mod-4 & HCS Trace], [all], [---], [$k equiv r - 2 mod 4$; $|sum(sigma_i - k)| <= t/2$], [General tensor & HCS barriers],
    )
  },
  caption: [Selected headline new exact off-diagonal book Ramsey values, sharp bounds, and obstructions from Theorems 1--6 (all concrete graphs raw full-$binom(V, 2)$ bitset verified in `verify.py`).],
) <tab-summary>

#v(0.4em)
*Acknowledgements / Methodology Note.* The constructions and obstructions in Theorems 1--6, their symbolic proofs, and the accompanying Lean 4.33.1 formal certificates were developed with assistance from a multi-agent AI research workflow (Gemini 4 Neon) and independently verified by exact symbolic algebra, raw full-matrix Python verification, and official Lean 4.33.1 kernel checking with standard axioms only. Code and certificates are available at `https://github.com/nihilist-narwhal/book-ramsey-offdiag`.

#pagebreak(weak: true)
#[
  #set text(size: 9.5pt)
  #bibliography("refs.bib", title: "References", style: "springer-mathphys")
]
