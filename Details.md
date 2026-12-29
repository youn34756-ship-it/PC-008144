# Details of the proof of the classification

See [the theorem and main argument](submission/Proof.md). Throughout, a site is a base square, a face is a 2 by 2 block of sites, and a window is a 3 by 3 block. Each named Lean file includes the derivation it uses or imports the earlier derivations.

## A. Layers and the row formula

### Legal paths and physical flips

Each site is a grid point, and color is true for even coordinate sum at the bottom. Fix the set C of such sites. A vertex at a layer entrance is a Boolean occupation s, obtained from the layer's white sites by toggling the incoming vertical plug. A directed horizontal dimer p moves a token from its source to its target. The empty matching changes phase and keeps s fixed. [Plugs](submission/Plugs.lean) and [Cylinder](submission/Cylinder.lean) check this equivalence at each site and for the final plugs. List order among disjoint dimers within a layer is immaterial.

The [fixed-height relation](submission/Runs.lean) has three local rules and is closed under reversal of the equivalence, transitivity and concatenating legal blocks. The rules are reordering, changing the two matchings of a face, and exchanging two consecutive horizontal copies of the same edge (opposite directions) for the two vertical dimers. Both sides are legal and have the same incoming and outgoing data. Disjoint spectators are allowed. Any actual flip can be written in this way by reordering the horizontal lists. Each vertical insertion is legal because the surrounding plugs agree and both sites are available at the entrance to the two layers. A second matching with the same two sources and swapped targets is necessarily a unit grid face, as checked by [squareShape](submission/SquareField.lean).

In [Delay](submission/Delay.lean), a level split into a list l, one hop p and a list r gives the following identity of three consecutive levels, with [] denoting the empty horizontal matching.

    [l+p, [], r]  ~  [l+p, reverse(p), p+r]  ~  [l, [], p+r].

The middle entry reverse(p) denotes a singleton. Each transition is one vertical flip. Repetition slides two blank levels across any matching. This proves that padding only at the end permits composition at intermediate boundaries. [Normal](submission/Normal.lean) then separates each hop into a two-level schedule with exactly one blank, putting its source on the white sublattice. At either end of a segment one blank is used if needed to restore the base phase.

[Routes](submission/Routes.lean) defines legal words modulo spur removal, disjoint interchange and face matching. [Realize](submission/Realize.lean) implements all three moves in the schedule. For disjoint hops of opposite colors, commute the reversed first hop with the second and remove two spurs. [Universal](submission/Universal.lean) constructs the actual loop group Motion from this equivalence. For each reachable s choose a path from C to s, empty at C. Label an edge by going out along the chosen path, traversing the edge and returning by the chosen path of its endpoint in reverse. For unreachable initial states use the identity. These labels satisfy all three laws, and their product around a loop is its class, with no commutativity assumption. Thus testing arbitrary group labels loses no information. [Bridge](submission/Bridge.lean) proves both implications, surjectivity from real cylinders and compatibility with stacking. In particular equality in Motion is exactly physical padded flip equivalence.

### A row formula for twist

For a directed hop p from (x,y) to (x+dx,y+dy) define

    f_p(u,v) = sign(u−x) dy ( [v=y] + [v=y+dy] ).

Write f_p(S) for its sum over the tokens in S. The edge weight is w(S,p)=f_p(C)−f_p(S). The official determinant sum with the upper vector first equals twice the sum of these weights along a closed path. To see this, put F equal to the sum of f_q over the steps already taken. The sum of the new determinants when adding p is

    F(target) − F(source) − (f_p(S) − f_p(C)).

The identity follows for each old step q by separating horizontal and vertical directions and telescoping over the old steps. Since f_p vanishes on both endpoints of p, the change in the boundary term F(S)−F(C), with F updated as well, is

    F(target) − F(source) + f_p(S) − f_p(C).

Subtract and sum. The boundary term is zero at both ends. See [Field](submission/Field.lean).

The sum of w is even. Let R(S) count unordered pairs of occupied sites on the same row. At a site v let b(v) be its row coordinate plus the initial number of tokens on its row. Modulo two, w is the increment of

    sum of b(v) over occupied v − R(S).

Indeed horizontal moves do not change this expression. For a vertical move, every spectator on either of the two rows contributes one modulo two to the change of R and to f_p(S). For C, exactly one endpoint is initially occupied. Its missing contribution is accounted for by the unit change of row coordinate in b. This proves integer twist. [Parity](submission/Parity.lean) proves this without assuming an earlier integrality theorem. [Law](submission/Law.lean) shows directly that w satisfies all token laws. In a horizontal flip, the sum of the two potentials on either matching is constant on the four sites and zero elsewhere. Both C and the current state contain two of those four sites. The intermediate update contributes zero to the other potential. These identities also show invariance in the presence of spectators.

### A unit loop and the short-word bound

Choose a center o with three distinct neighbours X,Y,Z and with an extra site W adjacent to X, different from o. Such a choice exists. Otherwise the center and all its neighbours form the whole connected board. A star with at least three tips is unbalanced. The tip with the extension can be selected first. The site W has the color of the center and therefore differs from Y and Z.

Suppose o is occupied initially. Move W to X, then make six moves

    o→Y, X→o, o→Z, Y→o, o→X, Z→o,

and undo the preparation. If o is a hole, interchange particles and holes, reversing each arrow while keeping chronological order. Each arm is traversed once in each direction, so the interactions with the preparation cancel. The six-step determinant sum is ±4 for every ordered triple of distinct grid directions. The [access](submission/Tripod.lean), [exchange](submission/Exchange.lean) and [unit](submission/Unit.lean) proofs give an eight-hop loop w of twist ε=±1 and hence a height-16 realization. In particular the twist is always onto for the boards under consideration.

Put n = |D|, K = 2n²+1 and H = 16nK.

A token can be moved to any specified vacancy, restoring all other occupancies, in at most n hops. Grow the set reachable by such moves one edge at a time. To extend a route through an occupied intermediate site, first move its token to the final vacancy and then refill the intermediate site. If the intermediate site is vacant, use the reverse order. Connectivity forces an increase at every step until the target is reached. Each such transfer corrects at least one excess token compared with any target occupation of the same size. Consequently every reachable occupation admits a path from C of length at most n². See [Relocate](submission/Relocate.lean) and [Diameter](submission/Diameter.lean).

Insert these short paths and their inverses between consecutive hops of an arbitrary loop. It becomes a product of loops with at most K hops. Thus regularity is equivalent to each such short loop lying in the cyclic subgroup generated by w. [ShortLoops](submission/ShortLoops.lean) proves this by cancellation in Motion. For a short loop the absolute twist is at most Kn, since each f_p has modulus at most one sitewise and twist is half the sum of the weights. Its twist z is matched by εz copies of w, using inverse words for negative powers. This uses at most 8Kn hops. Schedule both loops and extend with vertical layers to height H. The hypothesis of completeness for equal-twist pairs at H makes them equal in Motion. Conversely an isomorphism of course identifies every equal-twist pair. See [Length](submission/Length.lean) and [OneHeight](submission/OneHeight.lean).

## B. Three ways to disprove completeness

### Statements

Let the board be a finite connected grid graph on a list D of distinct sites with k black and k white sites. In the centre graph, a face means a filled unit square, using four sites. Consider the following three tests.

* A vertex deletion leaves at least three components.
* Some edge belongs to a face, yet after its endpoints are deleted every component containing the opposite side of an incident face has fewer than k sites.
* An oriented face and two edges carry the pair of sets specified below.

[Obstructed.fails](submission/Negative.lean) proves that any one of these tests rules out the twist isomorphism. On a board with a vertex of degree at least three, [Obstructed.tilings](submission/Negative.lean) also gives two actual cylinder tilings of equal twist at height 16n(2n²+1), n = 2k, which stay inequivalent under arbitrary vertical padding. There is no disk assumption for these three conclusions.

The common argument uses [two additive invariants](submission/RankTwo.lean). On two based loops find labels F,G with F(x) nonzero, F(y) zero and G(y) nonzero. This is impossible in an infinite cyclic group. A label defined by transition costs must respect inverse cancellation, interchange of disjoint moves and the two matchings of a unit face. Costs on a path to a chosen state cancel with those on the reverse path. Reachability of the required occupations is proved from connectivity.

### A cut vertex

Choose three different components at o and three incident edges p,q,r into them. Use the first two component indicators a,b on sites, with value zero at o. Write m for the occupied count in the second component. Charge each hop the change of a, multiplied by H(m) for an integer function H. Only a hop at o can change either count, and no single hop changes both. A square through o connects its other three sites off o. [CutFlow](submission/CutFlow.lean) checks the relations.

Starting with o and the tip of p occupied and the other two tips vacant, the six-step exchange has value H(m)−H(m+1). If two arms extend past their tips, choose those for p and q. Swapping a spectator between the extensions supplies two different levels m. The two threshold functions then separate the exchanges. If two tips are leaves, [TwoLeaves](submission/TwoLeaves.lean) uses balance to force a different vertex of degree at least three. An exchange there has zero first label and nonzero row weight. The branch analysis and reduction from actual components are [Separation](submission/Separation.lean).

### A narrow edge

An edge has at most two incident faces. Group the components visible across them into two disjoint sets A,C, allowing the second to be empty if only one component is visible. Each has size less than k. Charge a crossing of the edge in its forward direction +1 and its reverse −1 when all of A is full and all of C empty. Exchange full and empty for the second label. A disjoint hop preserves the test. If the edge participates in a matching, the opposite edge forces a token and a vacancy in one of these sets. Both labels thus respect matching. The size bounds give room for the two opposite occupations and a face tour in each. See [NeckTest](submission/NeckTest.lean) and [Neck](submission/Neck.lean).

### Two edges with equal exterior sets in size

Orient a face edge e and the detour along the other three sides from its source to its target. Let f be another oriented edge. Outside the four sites take a partition into A,C with |A| = |C| = k−2 ≥ 2. A is closed after deleting the ends of e and avoids those ends. The analogous requirement holds for C and f.

For two matchings with the same sources and targets, let the curl of an edge be its signed count in the first matching minus its signed count in the second. [Paired](submission/Bags.lean) requires the following for every ordered pair of matchings.

* For each marked edge its curl is zero or its assigned set contains a source and a target. These need not be joined in the first matching.
* Alternatively, the four sites are precisely the complement of A and C and the two curls sum to zero.

Charge e when A is full and f when C is empty, only at total occupation k. The complementary label reverses the two tests. On the middle face in matching position the two exterior counts add to k−2, so the tests agree. In the first case a nonzero curl is masked by the mixed occupation. For the two distinguishing returns take A full with one token in C, or A empty with one hole in C. These leave respectively one token or one hole on the face. See [TwoEdges](submission/TwoEdges.lean).

### Direct exterior-connectivity version

[Solid.required](submission/Grow.lean) now proves the same necessary conditions for every nonempty board using connectivity of the exterior lattice sites in place of the Euler identity. If there is no endpoint, grow a path by a different edge at each step. When that edge enters the already visited connected set, close through that set. Its current on the entering edge has magnitude one. Some lattice face has nonzero winding and is full by [Exterior](submission/Exterior.lean). Termination uses the strictly decreasing number of unvisited sites. This also covers the low-degree case without invoking an Euler calculation.

## C. Why an assembly order exists

Take the induced edge-neighbour graph on a nonempty finite set D of lattice sites. Solid means the complement in the infinite grid is connected. An assembly adds one vertex at a time, starting with a point. When adding x, choose an earlier neighbour y such that the earlier graph stays connected on deleting y. Every other earlier neighbour z of x must be joined to y by the other two sides of a unit square through an earlier site. The empty graph satisfies our connectivity convention.

### No separating vertex

[Prune.build](submission/BuildDisk.lean) constructs an assembly whenever D and its exterior are connected, and deleting any one site preserves connectivity. Call these three conditions firmness. The statement does not require checkerboard balance.

* [Pocket](submission/Pocket.lean) chooses a smallest nonempty set S inside D whose only possible exits go to the ends of an edge disjoint from S. Initially take all of D and an edge beyond the bounding box. The two endpoints need not belong to D.
* [Peak](submission/Peak.lean) maximizes the taxicab distance of a site x in S from the first endpoint. The maximum is at least one. Both possible exit sites have distance at most one, so every neighbour of x in D strictly decreases the distance. There are at most two such neighbours, with a neighbour outside D.
* For at least three sites every edge of a firm D belongs to a full elementary face. [CornerExist](submission/CornerExist.lean) closes the edge by a return path avoiding it, using connectivity after single deletions. The unit current on the edge gives different winding numbers on the incident faces. A face with a missing vertex has winding number zero by connectivity of the exterior. Thus x has exactly two neighbours y and z, with fourth vertex c in D.
* [PruneCorner](submission/PruneCorner.lean) deletes x. The detour through c keeps the graph connected, including after an additional deletion other than c. If one of y and z has been deleted, x has at most one surviving neighbour and is dispensable. Exterior connectivity follows from the exposed side of x. If c can also be deleted without disconnecting the remainder, induction applies directly.
* Otherwise a predicate constant along edges of D minus x and c separates y and z. The surviving gate endpoints in D have the same value if both survive. Name the neighbour on the other side y, choosing either side if neither endpoint survives. Then y belongs to S. Consider the sites of S on this side, excluding x, c and y. The only possible exits are now y and c. Indeed x has no neighbour in this new set and any surviving old gate outside S has the wrong predicate value. Minimality, applied to the edge yc, makes the set empty. Hence y has no neighbours except x and c.
* Remove both x and y. For additional deletions other than c one can delete x as above, then discard the remaining leaf y if present. In the exceptional case delete c first, leaving y a leaf at x and then x a leaf at z. The two removed sites are exposed in sequence. Firmness is restored. [Restore](submission/Restore.lean) and [BuildDisk](submission/BuildDisk.lean) add y back at c and then x at y. In the one-site case only the final step is needed. The small bases of one and two vertices are direct.

### With pendant paths

[Passed.buildAll](submission/BuildGeneral.lean) assumes a connected solid balanced board passing the branch, neck and twin exclusions in Negative. Write 2k for the number of sites.

1. A [wing](submission/Wing.lean) at o through a neighbour x is its component after deleting o. Distinct wings at o are disjoint and at least one of any two has at most k sites.
2. If two neighbours of o lie in this wing, the edge ox is on a full face by the winding argument. Each component visible from ox through an incident face is contained in the wing and misses x. See [WingGate](submission/WingGate.lean). The neck test therefore forces a wing of size at most k to have a unique neighbour of o.
3. If a retained subboard has no leaves, both ends of any edge ox in it must have a wing of size greater than k in the direction of that edge. Indeed if the wing at o through x were small, take a second neighbour y of x in the subboard. The wing at x through y cannot exit through o, by uniqueness above. It is strictly smaller. [Retreat](submission/Retreat.lean) rules out this descent. Consequently all retained neighbours of o are connected in D minus o.
4. [Trim](submission/Trim.lean) peels leaves while preserving solidity, connectivity, and the connections between retained sites after any one deletion. A path entering a removed leaf can return only by its anchor. When no leaves remain, step 3 and this preservation imply firmness.
5. In the reverse direction each leaf can be attached at its anchor. If the earlier board split on deleting that anchor, the isolated leaf would give a third component. The preserved connections would then contradict the branch test on D. This completes the induction.

## D. Generation from turns

### A criterion proved in Lean

Admit an order of the sites as follows. Start at one site. On adding x choose an old neighbour a. Require the old graph with a removed to be connected, allowing the empty graph. For each further old neighbour b of x there must be a fourth, old site w completing the face x,a,w,b. This is Assembly.

For any board with this order and no repetitions, the twist homomorphism is an isomorphism exactly when there exists a central element of twist −1 whose integer multiples include the following elements. At every reachable state take the four-hop tours of each face occupied by one particle or by one hole. Use a fixed approach from the base and return by the reverse approach. Either direction of each tour suffices. The definition RimCyclic uses the two orders of the three-edge detour followed by the reverse of the direct edge. Across all oriented choices of the direct edge this includes both directions.

This is [Assembly.rimTest](submission/RimTest.lean). It applies to noncommutative motion groups. With balance, connectivity and a site of degree at least three, the twist normalization can be dropped by [Assembly.cyclic](submission/Sections.lean). Verifying the group equalities is still necessary. The criterion gives no bound on the padding needed to realize any of them.

### Proof of the reduction

Give all legal directed hops values in an arbitrary group, in additive notation with the order of products preserved. Require the token laws and suppose the indicated four-hop returns have value zero. We construct a potential g on the reachable states such that g(s)+f(s,p)=g(t) for every permitted step p from s to t. Consequently every based loop has value zero.

Suppose g already works on the old board. The step p from a to the new site x can be taken when a is occupied and x vacant. Form the defect

    J(s) = g(t) − (g(s) + f(s,p)).

It is constant along any old route avoiding a, by the interchange law and the two potential equations on opposite sides of each interchange square. If two states permitting p are connected on the old board, they agree at a. Their restrictions after removing a have equal numbers of tokens, and they agree off that smaller board. The old deletion is connected, so the proved diameter lemma gives a route avoiding a. Thus J is well defined on each old component admitting that step. Add it on the left of g throughout that component, using zero when there is no such step. No component with x occupied is changed. This fixes the new step in both directions while preserving all old equations. See [Passage](submission/Passage.lean) and [Leaf](submission/Leaf.lean).

For another old neighbour b, consider the step q from b to x. Write r,t,p for the detour through w,a. If w,a are empty use the ordered path r,t,p. If both are full use p,t,r. The return via the reverse of q is a tour covered by the hypothesis. If w is vacant and a occupied, the two matchings of the square identify q followed by the reverse of t with r followed by p. In the remaining case first use t, apply the preceding matching argument, then commute t back past q. These four cases are proved in [Rim](submission/Rim.lean) and [Border](submission/Border.lean). The induction and telescoping are [Assembly.zero](submission/Assembly.lean).

Apply this argument to any homomorphism out of the actual motion group, using the detector labels defined by closing up each hop via its endpoint approaches. Vanishing on the listed returns forces the homomorphism to vanish everywhere by [Assembly.vanish](submission/Residual.lean). If a central element a of twist −1 generates all these returns, use the homomorphism

    x ↦ x + twist(x) • a.

Its vanishing gives the result. Conversely any isomorphism to the integers gives the criterion. To remove the sign requirement, first take twist modulo the absolute twist of the putative generator. This map annihilates the returns. Its vanishing on the already constructed unit-twist element shows that the modulus divides one, even allowing modulus zero. Negate the generator if necessary.

## E. Reconfiguration of overlapping windows

[PairConnect](submission/PairConnect.lean) proves the following local theorem for the overlap step. The two windows are distinct, meet in at least one site and each consist of nine lattice sites. Fix integers 0 ≤ l ≤ h ≤ 9. Start and finish with **any** configurations agreeing outside their union, with the same number of tokens in the union, and with l through h tokens in each window at both ends. There is a sequence of legal hops inside the union connecting them, with l through h tokens in both windows at every step. There is no hypothesis of balance, connected exterior, or a minimum of four tokens in the union.

A hop moves one token to an adjacent unoccupied site. The inductive relation [Safe](submission/PairSafe.lean) records the test on both sides of every hop and allows concatenation. Safe.run gives a Route in the original token model. The proof first uses the union as the board, then includes it into the ambient board.

### Proof

1. [PairSize](submission/PairSize.lean) lists the intersection by a Cartesian product of common coordinate intervals. It has no repeated sites. Its size m belongs to {1,2,3,4,6} and m ≥ 4 precisely for a common face. Each private part has size 9−m by [PairBoard](submission/PairBoard.lean). [PairPaths](submission/PairPaths.lean) proves all three pieces connected. In a private part at least one of the two rectangular corners combining the coordinates of the endpoints is still private. The two straight paths through it stay private. Each private piece touches the middle by connectivity of its full window.
2. At fixed total t write p,q for the left and right private counts. The middle has t−p−q tokens. Feasibility is exactly

       max(0,t−h) ≤ p,q ≤ min(9−m,t−l)
       t−m ≤ p+q ≤ t.

   [PairMoves](submission/PairMoves.lean) reduces the distance to the target in the sum of the two absolute coordinate differences. If below the upper sum bound, increase a coordinate that needs to increase, if any. Otherwise decrease one that needs to decrease. The two sum boundaries cannot coincide because m>0. Each unit step is an allowed [transfer](submission/PairEntry.lean).
3. To implement a transfer, move a token inside its piece to a gate and clear the opposite site in the other piece. The required token and vacancy exist because both the old and new counts are feasible. Each internal route preserves its own count and every exterior site. [PairHop](submission/PairHop.lean) proves that all intermediate configurations satisfy the required predicate. The hop across the gate changes just the two designated counts. [PairLift](submission/PairLift.lean) combines the four directions and lifts the whole count path. [PairActual](submission/PairActual.lean) relates the count conditions to occupations in the two windows.
4. Once the counts match, [PairMatch](submission/PairMatch.lean) rearranges each piece to agree with the desired final state. These paths stay inside their respective pieces and preserve the occupation tests.

### How the full proof uses this lemma

The main comparison takes l=1 and h=8, so each window is mixed. For consecutive windows the centres belong to a common face. Choose an occupation of this face with one or three particles and fill the rest of the union to the required total. This is possible for any positive total below the union size since the union has at least five sites. The prescribed face keeps both windows mixed. By the lemma the two transported values can be compared there by the same directed turn. See [PairSquare](submission/PairSquare.lean).

For a longer chain compare its two mixed ends while making the penultimate window mixed. If the ends are disjoint one can rearrange within the last window to exhibit two unlike bits on its overlap with the penultimate one. If they intersect, first ensure that at least two of each kind occur in the union. A unique bit of its kind has to be common to both windows. Keep it fixed, use heaviness of the last window to bring in a second one avoiding the first and stop at its first entry into the union. Both windows remain mixed throughout. Now prescribe unlike bits on the overlap with the penultimate window. With two of each kind available one can also keep both end windows mixed. The precise assignments are in [MaskReserve](submission/MaskReserve.lean) and its imported target lemmas. Apply the reconfiguration lemma to the end pair and use induction along the shortened chain. Transport back cancels the common conjugation.

### Auxiliary target choices for the narrower interval

[PairTargets](submission/PairTargets.lean) gives the count argument for l=2 and h=7. Suppose both tokens and holes number at least four in the union. For m=4 or 6 put exactly three tokens in the intersection, dividing the remainder as evenly as possible. For m≤3 take a four-site target in the first window having c sites in the intersection. If c≤2, put no tokens in the intersection and divide the total between the two private parts as evenly as possible. At least two tokens can then be placed in the private part of the target. If c=3, put two tokens in the intersection and split the rest evenly. The formal target lemmas assert count feasibility and reachability.

When there are fewer than four tokens, an entry into the common piece from outside requires m≥3 by [exposed](submission/PairEntry.lean). If the common piece is full in this case, m=3 and one transfer makes room. The complementary count test treats holes.

## F. Comparing local values

Throughout F a slot is a boundary site of a window. An available slot admits a minority bit by a last hop after preparation entirely outside. A heavy window has, after deleting both endpoints of any internal edge, a remaining component meeting the window of size at least k. The set K in this section is the union of the heavy windows connected by successive common faces. Its internal edges must be covered by windows of the chain. A tag is constant along exterior edges. In this case its contacts with K are confined to the ends of a guard from §4 of the main proof.

1. With two marked sites in the window the calculation can use any one available slot to borrow another mark. [MaskMid](submission/MaskMid.lean) supplies four additional elimination certificates, including a different spanning tree at slot 3. [MaskLoose](submission/MaskLoose.lean) gives the certified local calculation from two through seven tokens without any cut hypothesis. All certificates use group multiplication in order, written additively.
2. For just one token in a window, an available slot has a supply along the exterior. Every neighbouring pair of slots can be avoided. Indeed the large component together with the deleted pair contains at least k+2 sites. There is at most one token inside the window, so some exterior token in the component can reach an entrance avoiding that pair. See [MaskHeavy](submission/MaskHeavy.lean). The argument includes vacancies.
3. Turns avoiding a given entry agree. If two sets of turns have no common turn, the slots are opposite side midpoints. A third entry suffices to compare them, or both entries can be supplied at once. If a turn avoids no available entry, the two side midpoints of that turn must both be available and only their common corner is also possible. The corner supply then reaches one of these two midpoint sources by a single exterior edge. [MaskExchange](submission/MaskExchange.lean), [MaskSimul](submission/MaskSimul.lean) and [MaskTwoPorts](submission/MaskTwoPorts.lean) prove simultaneous supply. The exchange used here preserves the final status of every site except its ends.
4. In the blocked case split the turn at the opposite corner. Insert a spectator off each half, use a square relation to replace the two steps, and insert the other spectator. Both halves now form a turn of a single vacancy. The two insertions commute at both ends of the halves. [MaskBend](submission/MaskBend.lean) and [MaskJoinPorts](submission/MaskJoinPorts.lean) prove the ordered identities. For opposite midpoints, [MaskAcross](submission/MaskAcross.lean) moves the first spectator aside before lifting a turn. [MaskSparseOpen](submission/MaskSparseOpen.lean) completes all cases.
5. [MaskLocalLaw](submission/MaskLocalLaw.lean) proves internal comparison and transport for every heavy window. [MaskReserve](submission/MaskReserve.lean) and [MaskChain](submission/MaskChain.lean) allow an arbitrarily long chain, including intermediate windows that are empty or full. [MaskCluster](submission/MaskCluster.lean) and [MaskActive](submission/MaskActive.lean) give one value transported by hops keeping K mixed.
6. At a monochromatic K, consider all paths confined to a single exterior tag plus one gate in K and ending at a mixed K. Transport the final value back along such a path. Any two choices with different tags and different gates give equal values by the commuting square of the two whole paths. After one path, the other always leaves two fixed core sites of opposite colours. [OuterSquare](submission/OuterSquare.lean) and [OuterVisit](submission/OuterVisit.lean) implement this argument. To compare paths with a shared tag or gate, use an entrance outside all gates of the given tag. Such a choice exists by the size bound on the visible side after deleting the two possible gates. [OuterGate](submission/OuterGate.lean) and [OuterCapacity](submission/OuterCapacity.lean) supply it. [OuterExtend](submission/OuterExtend.lean) proves transport across all remaining hops.
7. The resulting value is constant on reachable states using the chosen paths of zero detector value, and central by transport around loops. Every covered turn is a signed copy. The assembly theorem and surjectivity then give the claim. The reverse implication follows from the obstruction theorem.

## G. Transfer across a shared edge

The [window theorem](submission/RimCluster.lean) uses the conditions in F and this finite closure test. The same propagation applies from the single-face patches of H, with the starting faces supplied by the patch.

1. Take all directed cyclic listings of the four sites of each unit face in any heavy window reachable by the chain. Both orientations count.
2. Add cyclic shifts of already listed faces.
3. In any embedded 3 by 2 rectangle with lower row 0,1,2 and upper row 3,4,5, suppose (5,4,1,2) is already listed. If sites 5 and 2 lie in one connected set of at least k sites avoiding 1,4,3,0, add (1,4,3,0). The rectangle can be rotated or reflected. Here k is half the size of the balanced disk. The set may be taken to be the full component after deleting those four sites.
4. Continue to stabilization. Check the two orders of [Exhausts](submission/RimReach.lean) at each grid box.

If this test succeeds then for the given connected nontrivial balanced solid board, padded flip equivalence by twist and surjectivity together are equivalent to passing the three exclusion tests in Negative.lean. The criterion has no variable padding limit.

### Proof of the transfer rule

A directed listing is sound if, in every reachable arrangement with a lone mark at its first site and the other three of the opposite kind, the tour following that listing is a multiple of the fixed central element. Either kind can be the mark. [RimRing](submission/RimRing.lean) handles cyclic shift by a single move and conjugation. The element is central by the global transport of F or H. The base case follows from the window computation with its two orientations.

The [reserve lemma](submission/RimReserve.lean) gives both kinds in the exterior set. Otherwise adjoining an old site of the same kind would exceed the global count k. Rearrange only in that set to make 5 agree with 1 and 2 agree with 4. [RimShift](submission/RimShift.lean) transports the old tour under this rearrangement without changing any of its four vertices. The six sites now have mask 34, taking the majority kind on the old face as zero. Move the exception from 1 to 0, obtaining mask 33. A sequence of seven commuting or matching relations transfers the old circuit to the new one based at 5. [FrameRead](submission/FrameRead.lean), [FrameLaw](submission/FrameLaw.lean) and [FrameTransfer](submission/FrameTransfer.lean) verify the calculation on the actual board for either choice of majority kind. The new tour is a multiple by hypothesis, so the old one is too. This proves the induction. The rim generation theorem now applies directly.

## H. The finite single-face calculations

The [numbered shapes](submission/StarForms.lean) are the patches K from §6.1. Mask bit i refers to site i in the coordinate list, numbered from zero. A gate is a site of K adjacent to an exterior component containing an available mark. The formulas in [StarLayers9](submission/StarLayers9.lean), [StarLayers10](submission/StarLayers10.lean) and [StarLayers12](submission/StarLayers12.lean) specify which combinations of gate access suffice.

### Why the local certificate works

At a fixed exterior assignment mark the less numerous bit on K, using true in a tie. For each mask with k marks give each legal edge a label in an arbitrary additive group, possibly noncommutative. Reversing negates the label. The two paths around a commuting or matching diamond have equal sums. [StarShape](submission/StarShape.lean) derives these identities from physical token laws. [StarDeduce](submission/StarDeduce.lean) changes the labels by potentials along an explicit tree. A closed circuit then changes by conjugation. Each tree edge is checked to lead to the root within the depth budget. The actual root has parent zero, which is outside the positive-occupation state space.

Use the remaining edge of a suitable turn to define a generator. Solve the diamond equations for individual edges. For the smallest occupations additional equations come from moving in a spectator at a gate. [StarSupply](submission/StarSupply.lean) proves that exterior preparation followed by insertion commutes with every internal path avoiding the gate. [StarAccount](submission/StarAccount.lean) shows that exterior counts are preserved by the preparation and reduced by exactly one at entry. The already proved statement for k+1 therefore gives equal turns transported over the punctured patch. For the two exceptional gate pairs at size nine, [StarJoin](submission/StarJoin.lean) obtains simultaneous preparation from independent components. [StarTwin](submission/StarTwin.lean) compares the two orders of insertion at mask 4. At mask 6 or 20 move to 10 or 24 before using the second entry. In the reverse order mask 68 already has a suitable turn. The comparison identifies the bottom and central turns.

The generated Lean terms prove that all normalized edges are multiples of the chosen element and every listed turn is that element. Only the resulting transport and turn identities are needed. [StarIndex](submission/StarIndex.lean) and [StarField](submission/StarField.lean) relate the masks and actual token counts, including complementary occupation and ties. [StarFace](submission/StarFace.lean) handles orientation. [StarMotion](submission/StarMotion.lean) transports the value across a crossing or exterior hop when the patch stays mixed. It first arranges an odd face on the untouched sites, then uses the commuting squares to pull the identity back. The extension to a uniform patch uses the independent-visit argument of §6.1. The established peripheral and generation theorems now apply.

## I. The no-cut specialization

### Resolving the diagonal case

A mark means a token if the window has only one token and a vacancy if it has only one vacancy. Write W for the window. We can take its mark at the centre. The tree normalization in [MaskOne](submission/MaskOne.lean) reduces the calculation to those four turns, regardless of the actual initial location. Internal rearrangement proves that the centred configuration is reachable. Outside data are unchanged.

An available entrance is a boundary site of W to which we can bring a mark from outside by a last hop, with the entire preparation outside W. We need the last hop only for window occupations in which its destination does not already bear a mark. All turns avoiding at least one such entrance agree. If the remaining turn is on a face F, the [three-site confinement lemma](submission/MaskStuck.lean) forces all available entrances into F. Both side midpoints of F are available because we can delete the corner and the other midpoint. [MaskContact](submission/MaskContact.lean) shows there is a second window V centred at the corner of W on F. The intersection of V and W is F.

Let Z consist of the five sites of V outside W. It is connected. Any exterior neighbour of any of the three possible entry sites lies in Z, by the coordinates in [MaskFive](submission/MaskFive.lean).

**Supply.** All five sites of Z can be made marked without moving inside W. Consider the deficit of unmarked sites in Z. If it is positive, some mark lies outside the union of the two windows. Indeed the total number of marks is at least six, W has one and Z has at most four. Along an exterior path from that mark towards W, stop at the first site in Z or W. We can bring a mark to each preceding site without touching either window. If the next site already bears a mark we can use it, otherwise hop, reversing the particle direction if marks are vacancies. The first contact cannot be W because its predecessor would have to lie in Z. At first contact with Z, rearrange Z internally until that contact site lacks a mark. This is possible by connectedness and the positive deficit. Enter it, decreasing the deficit by one. The original restriction on all entries persists since any new external preparation can be prefixed by the one just performed. Induction proves the assertion. [MaskStock](submission/MaskStock.lean) proves the count and the step into Z. [MaskGather](submission/MaskGather.lean) performs the induction using closure under edges as the definition of connectedness.

**Comparison.** Start at the centred configuration with all of Z marked. Thus V has six marks. Bring two marks into W, one at each available side midpoint of F. The two source sites are distinct and in Z. Both steps are internal to V. Hence V stays at six marks, where the certified turn and transport laws hold. At the end W has three marks and F has exactly three. Before the two steps a counterclockwise turn of the solitary mark around F gives the generator of V. After the two steps a counterclockwise turn of the solitary opposite kind around F gives the generators of both V and W. Equality uses the same actual sequence of occupations in the two windows, proved by [MaskWorld](submission/MaskWorld.lean) and [MaskShared](submission/MaskShared.lean). Thus the two-step path transports the originally blocked turn to the final generator of W.

The face opposite F across the centre of W misses both entrance sites. Its initial turn commutes past each of the two steps, and its final turn equals the same generator of W by the three-mark certificate. [MaskOpposite](submission/MaskOpposite.lean) checks these four possibilities with the actual masks. Right cancellation of the common path shows that the two original turns agree. Every exterior step used for preparation commutes with every hop of either turn. Cancelling the exterior path therefore proves equality with the original outside data. See [MaskEqual](submission/MaskEqual.lean). The opposite face has an available entrance outside it, so this proves exactly LastTurn, including the complemented case.

This supplies the diagonal comparison used in the direct [ClearComplete](submission/ClearComplete.lean) proof. The general classification also yields the no-cut statement by the short argument in §1 of the main proof.
