# Statements formalized for the interval-chromatic-4 ordered 5-cycles

An ordered graph is a simple graph on {1, ..., n} with the usual order. It
contains H when some order-preserving injection of the vertices of H sends
edges to edges. ex_<(n, H) is the largest number of edges of an ordered graph
on n vertices that does not contain H. The interval chromatic number of H is
the least number of consecutive intervals, each without an edge, into which
the vertices of H can be divided.

The patterns have edge sets H1 = {12, 13, 24, 35, 45},
H2 = {12, 13, 25, 34, 45} and H2rev = {12, 14, 23, 35, 45}.

- P0. The ordered graphs H1, H2 and H2rev are 5-cycles and are pairwise
  distinct.
- T1. An ordered 5-cycle has interval chromatic number 4 if and only if it is
  H1, H2 or H2rev.
- T2. Every ordered 5-cycle of interval chromatic number 4 has an edge whose
  removal gives an ordered graph of interval chromatic number 3.
- T3. For every n >= 1 and every ordered 5-cycle H of interval chromatic
  number 4, ex_<(n, H) is the integer part of (n^2 + n - 1)/3.
- T4. For every n >= 1 the integer part of (n^2 + n - 1)/3 equals the integer
  part of n^2/3 plus the integer part of (n - 1)/3.
- L1. Fix nonnegative integers n, a, b >= 0, and partition [n] = {1, ..., n}
  into three contiguous (possibly empty) intervals I_1 := {v in [n] : v <= a},
  I_2 := {v in [n] : a < v <= a + b} and I_3 := {v in [n] : v > a + b}. Let
  K(I_1, I_2, I_3) be the complete 3-partite ordered graph on [n] containing
  every pair {u, v} with u and v in distinct intervals. Define G_1(n; a, b) by
  adding to K(I_1, I_2, I_3) the consecutive path edges inside I_2, namely
  {{i, i + 1} : i, i + 1 in I_2}. Set G_1(n) := G_1(n; floor(n/3),
  floor((n + 2)/3)) and f(n) := floor(max(0, n^2 + n - 1)/3). For every
  integer n >= 0 and all a, b >= 0, the ordered graph G_1(n; a, b) is H1-free,
  where H1 is the ordered graph on [5] with edges 12, 13, 24, 35, 45.
  Moreover, with balanced sizes a = floor(n/3) and b = floor((n + 2)/3),
  e(G_1(n)) = f(n), where e(G) is the number of edges of G.
- L2. Fix nonnegative integers n, a, b >= 0, and partition [n] = {1, ..., n}
  into three contiguous (possibly empty) intervals I_1 := {v in [n] : v <= a},
  I_2 := {v in [n] : a < v <= a + b} and I_3 := {v in [n] : v > a + b}. Let
  K(I_1, I_2, I_3) be the complete 3-partite ordered graph on [n] containing
  every pair {u, v} with u and v in distinct intervals. Define G_2(n; a, b) by
  adding to K(I_1, I_2, I_3) the left-centered star edge set
  {{a + 1, j} : j in I_2, j > a + 1} inside I_2 (empty when |I_2| <= 1, and
  rooted at m_2 := a + 1 whenever I_2 is nonempty). Set G_2(n) :=
  G_2(n; floor(n/3), floor((n + 2)/3)) and
  f(n) := floor(max(0, n^2 + n - 1)/3). Whenever n >= 0 and a, b >= 0, the
  star-augmented graph G_2(n; a, b) avoids H2, the ordered graph on [5] with
  edges 12, 13, 25, 34, 45. Choosing the balanced split a = floor(n/3) and
  b = floor((n + 2)/3) yields e(G_2(n)) = f(n), where e(G) is the number of
  edges of G.
- L3. Let G be an H1-free ordered graph on [n] containing at least one
  4-clique, where H1 is the ordered graph on [5] with edges 12, 13, 24, 35,
  45. Then there exists a 4-clique Q = {x_1 < x_2 < x_3 < x_4} in G such that
  no vertex v in [n] \ {x_3} is adjacent to all three vertices of
  T := {x_1, x_2, x_4}.
- L4. If an ordered graph G on [n] avoids H2, the ordered graph on [5] with
  edges 12, 13, 25, 34, 45, and spans a 4-clique, then G contains a 4-clique
  Q = {x_1 < x_2 < x_3 < x_4} whose triangle T := {x_1, x_3, x_4} has no
  common neighbor outside {x_2}.
- L5. Let f(n) := floor(max(0, n^2 + n - 1)/3), and let H1 and H2 be the
  ordered graphs on [5] with edges 12, 13, 24, 35, 45 and 12, 13, 25, 34, 45.
  For every integer n >= 0, every ordered graph G on [n] that is H1-free or
  H2-free satisfies e(G) <= f(n), where e(G) is the number of edges of G.
- L6. For all integers k, n, m >= 0 and every ordered graph H on [k], if H
  admits an H-free ordered graph on [n] with maximum edge count
  ex_<(n, H) = m, then ex_<(n, H^rev) = m, where the order-reversal H^rev is
  the ordered graph on [k] with edge set
  {{k + 1 - i, k + 1 - j} : {i, j} an edge of H}.

In addition to the 11 numbered results above (P0, T1–T4, L1–L6), the
formalization exports 5 further compared theorems in `Challenge.lean` and
`comparator.json` (16 compared theorems in total):

- `OrderedC5.critical_one`: Deleting edge 12 from H1 gives an ordered graph on
  [5] with interval chromatic number 3.
- `OrderedC5.critical_two`: Deleting edge 34 from H2 gives an ordered graph on
  [5] with interval chromatic number 3.
- `OrderedC5.critical_two_rev`: Deleting edge 23 from H2rev gives an ordered
  graph on [5] with interval chromatic number 3.
- `OrderedC5.pattern_reversals`: Order-reversal fixes H1 and exchanges H2 and
  H2rev: H1^rev = H1, H2^rev = H2rev, and (H2rev)^rev = H2.
- `OrderedC5.reversed_star_construction`: For every integer n >= 0, the
  order-reversal (G_2(n))^rev of the balanced star graph
  G_2(n) = G_2(n; floor(n/3), floor((n + 2)/3)) avoids H2rev and has
  e((G_2(n))^rev) = f(n) = floor(max(0, n^2 + n - 1)/3) edges.

In Lean the vertices are numbered from 0, so every label drops by one. The
Lean forms of T3 and T4 also cover n = 0, where truncated subtraction makes
both sides 0, the true value for the graph without vertices.
