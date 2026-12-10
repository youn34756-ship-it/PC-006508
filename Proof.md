# A nonrigid stationary square-lattice perturbation with finite second moment

This construction is for the nonrigidity question in PC-6508. Every lattice site supplies one point, and the construction gives a stationary bijection from the shifted square lattice to the points. The squared distance of the point supplied by a typical site has finite expectation. The number of points in a fixed bounded square cannot be recovered from the exterior configuration.

## Nested squares and disjoint routes

Use an auxiliary integer grid with coordinates `(a,b)`. At level k ≥ 0 let L_k = 4^(k+5) and take the squares of side L_k with integer boundaries and lower corners in A_k + L_k ℤ². Choose the offsets A_k uniformly and coherently, so that A_(k+1) reduces to A_k modulo L_k in both coordinates. Each level k+1 square is the disjoint union of 16 children of level k. Write c(B) for the center of B. Let w_k = (k+2)(k+3).

Each auxiliary site provides four actual sites with coordinates (2a+i, 2b+j), where i,j are 0 or 1. Add an independent uniform common parity shift from {0,1}² to all these actual sites. Before this parity shift, use the even-even sites for horizontal routes, odd-odd sites for vertical routes and even-odd sites for reservoirs. The remaining parity class stays at its lattice sites.

A level k square B has a reservoir made up of the w_k sites (2(c_x(B)+l), 2c_y(B)+1) for 0 ≤ l < w_k. Its anchor is the first site in this list. Each reservoir is contained in its square. Distinct reservoirs in the same level are disjoint. A reservoir row in the auxiliary grid has residue 2^(2(k+5)-1) modulo L_k relative to A_(k,y). For a coarser reservoir row, the residue relative to A_(k,y) is zero modulo L_k, by coherence. Reservoirs in different levels are therefore disjoint.

Reserve w_k separate routes from each child B of level k to its parent P. Write p_k = 2^(k+1), H_k = 16 w_k. A route in a given P uses an auxiliary row y_h and column x_v with

```text
y_h - A_(k+1,y) = 2^k mod p_k
x_v - A_(k+1,x) = 2^k mod p_k.
```

Index the children by (i,j) with 0 ≤ i,j < 4, ordered from the lower-left corner along the two axes. For lane 0 ≤ l < w_k choose

```text
y_h = c_y(B) + 2^k + (i w_k + l) p_k
x_v = c_x(P) + 2^k + ((4j+i) w_k + l) p_k .
```

The centers are multiples of p_k relative to the parent offset in each coordinate. This gives the required congruences. The rows are in distinct child bands for different j, and the row offsets differ for each pair (i,l) within a band. The columns are distinct by the injectivity of the mixed-radix index (4j+i) w_k + l. The offsets are strictly below H_k p_k ≤ L_k/4. The latter bound follows from w_k ≤ 2^(k+3), using w_0 = 6 and w_(k+1) ≤ 2 w_k. Thus the choices stay in P and the row stays within its child's vertical range.

The horizontal part of the route consists of consecutive even-even sites at auxiliary row y_h, from auxiliary column c_x(B) through x_v, in the direction from B toward x_v. The vertical part consists of consecutive odd-odd sites at auxiliary column x_v, from auxiliary row y_h through c_y(P). Connect the last horizontal site to the first vertical site. Both parts include their endpoints, even when they consist of just one site. All routes in a given level are disjoint, since different parent squares are disjoint, rows and columns within a parent are unique, and horizontal and vertical sites have different parities. For k < l, a row or column used by level l has residue zero modulo p_k relative to A_(k+1), whereas a level k row or column has residue 2^k. Thus routes in different levels are disjoint. The sites used by routes are also disjoint from all reservoirs.

## The matching

Independently on each edge B → parent(B), choose F_B uniformly from {0,…,w_k} if B is a level k square. Use the first F_B of its w_k routes. Move the original points at the first F_B reservoir sites of B to the first sites of these respective routes. Send each route site's original point to the next site of that route. Send the original point at the last site to the parent reservoir as described below. An inactive route keeps its original points in place. In either case, every route site has exactly one output point in its original location.

At B retain the w_k − F_B points originating in the unused reservoir sites. Add the incoming points from the active routes of its children, with no incoming points at level zero. The total number of these points is

```text
N_B = w_k - F_B + sum_{C child of B} F_C .
```

Place them at the first N_B slots of a deterministic list in the open unit cell at the reservoir anchor. Take points at offsets (j/(M_k+1),1/4) for 1 ≤ j ≤ M_k, where M_0 = w_0 and M_k = w_k + 16w_(k-1) for k ≥ 1. Assign the retained local labels first, in their original order, then assign the incoming labels in route order. The occupied slots depend only on the reservoir location, its level and the total N_B. All sites outside reservoirs and routes keep their original points. The operation labels one output point per original site. Distinct outputs occupy distinct lattice sites or distinct slots, and a bounded region meets only finitely many unit cells. The resulting configuration is simple and locally finite.

## Stationarity, intensity and cost

The coherently uniform offsets are invariant under a common auxiliary integer translation. The random actual parity shift converts this to invariance under every actual integer translation: adding an integer vector changes the parity shift modulo two, with the carry giving an auxiliary integer translation. Conditional on the offsets, translation only reindexes the independent F_B within each level, preserving their joint distribution. Every layout and assignment rule commutes with translating all squares and the parity classes together. Each labeled displacement is a measurable function of this countable collection of discrete choices: search the levels for reservoir or route membership and evaluate the finite rules at the matching level, or keep the site fixed if there is none.

Add an independent uniform shift U in [0,1)² to both endpoints of the labeled matching. For a real translation t, the new shift is the fractional part of U+t and the integer part translates the displacement field. Conditional on U, this integer translation preserves the law of the field. The fractional part also preserves the uniform law, giving the required joint stationarity. In particular the output intensity is one. Indeed, for each Borel set D, a sum over lattice sites and integration over U replace the site-dependent displacement by a single random displacement D_0 in law:

```text
E[count(D)] = E[sum_{z in Z²} integral_{[0,1)²} 1_D(z+u+D_0) du]
            = E[ integral_{R²} 1_D(v+D_0) dv ]
            = area(D).
```

These exchanges hold by Tonelli for nonnegative functions, including unbounded D.

For the mean squared displacement, put an upper bound on the cost of every label that could move at level k. Each route site gets a charge of 8, bounding the squared length of an internal step. Each child reservoir site and each final route site gets an additional charge of (8J_k^2), where (J_k=H_k p_k+w_k+2). Each coordinate of a move out of a child reservoir or into a parent slot changes by at most (2J_k). This follows at the child from the row choice and the reservoir width, and at the parent from the column choice and the slot location. The bound also covers a retained point moving within its reservoir. All charged source sites for a route and for its corresponding reservoir label lie in the route's parent square.

Each parent has (H_k) routes with at most (2L_{k+1}) sites per route and two sites bearing the additional charge. In actual lattice coordinates the fixed window ([0,2L_{k+1})^2) intersects at most four parent squares, because the physical offset is between (0) and (2L_{k+1}-1) in each coordinate. Thus the summed charge in the window is at most (4H_k(16L_{k+1}+16J_k^2)) for every offset and flow field. The charge translates with the environment, so every site has the same mean charge. Dividing the expected window charge by its (4L_{k+1}^2) lattice sites bounds the mean charge at zero. Since (J_kle 20w_kp_k), (p_k^2le L_{k+1}), and (w_kle(k+3)^2), this bound is (O((k+3)^6 4^{-k})). Summing these nonnegative bounds over the levels gives a finite second moment.

## Failure of number rigidity

After sampling the two shifts and the nested grid, select the level zero square containing the auxiliary origin. Its anchor cell lies in a fixed bounded square D in actual coordinates, independent of the sampled offsets and shifts. For example, D = [−2L_0−4,2L_0+4]² suffices. Follow the unique chain of ancestors from that square. Conditional on the geometry, along this chain the edge values have the independent uniform laws on {0,…,w_k}. By the union bound the probability that some edge is at capacity is at most

```text
sum_{k>=0} 1/(w_k+1) <= sum_{k>=0} (1/(k+2)-1/(k+3)) = 1/2 .
```

Define a transformation on the whole probability space by incrementing every chain edge value cyclically modulo w_k+1. Conditional on the geometry it preserves the product law, since each cyclic increment preserves the corresponding uniform law. When all chain edges are below capacity, an event of probability at least 1/2, each increment increases its argument by one. The pushforward of the original law restricted to this event is absolutely continuous with respect to the original law.

The count in the starting reservoir decreases by one. At every higher reservoir on the chain, both the incoming and outgoing counts increase by one, so its total remains unchanged. All other reservoirs remain unchanged and the route sites retain one point each at their original positions. The slot rule therefore preserves every output point except the last slot at the starting reservoir. That slot lies in D. If an almost-sure measurable reconstruction of the count in D from the exterior existed, its identity would hold both before and after the shift on a full-measure subset of the positive-probability event. Equal exterior configurations would force equal counts, a contradiction.

## Relation to prior work

The question is posed in [Dereudre and Digneaux, Remark 2.3](https://arxiv.org/pdf/2510.17257v2). [Lachièze-Rey's survey](https://arxiv.org/html/2510.18392v2) discusses related transport and linear rigidity results. This argument uses dependent displacements and the change of a single point under absolutely continuous modification of the source randomness.

The registered checker accepted the exact Lean target with grade A and milestone L4. See [check_output.txt](check_output.txt).
