# From a closed topological disk to the grid hypotheses

[TopologicalDisk](submission/TopologicalDisk.lean) starts from a finite list of distinct sites. The tile indexed by $(i,j)$ is the closed unit square with southwest corner $(i,j)$. Translating all tiles by $(-1/2,-1/2)$ puts the sites at their centres, as in [the classification](submission/Proof.md). This convention does not affect checkerboard parity, adjacency or torque. The only topological input is a homeomorphism from the closed complex unit disk onto the union of the tiles.

## Occupied sites

Assume a property passes along every directed edge between occupied sites. Divide the tiles into the two classes according to that property. Both unions are closed. Any point common to the two unions must be a lattice vertex, since two distinct closed grid tiles meeting elsewhere share an edge. See [GridGeometry](submission/GridGeometry.lean).

To obtain a dense connected subset of the disk avoiding all lattice vertices, map the complex plane homeomorphically to the open unit disk and include it in the closed one. Compose with the given homeomorphism. The result is continuous, injective and has dense image. Remove the inverse image of the lattice vertices from the plane. That set is countable by injectivity. Its complement is connected and dense, so the image of this complement has the required properties. Hence it lies entirely in one of the two closed unions. Its closure contains the whole disk. Each square centre belongs to its own tile alone. Thus only one class can occur. This proves [occupied](submission/GridInside.lean).

## Missing sites

Fix a missing site $o=(a,b)$. At the lower endpoint $(x,y)$ of a vertical edge put $c(x,y)=1$ if $x>a$ and $y=b$, zero otherwise. We construct a real function $F$ on the lattice vertices whose increment is zero on horizontal edges of occupied tiles and $c(x,y)$ on their vertical edges oriented upwards. We also arrange that $F$ vanishes at vertices outside the union.

On each occupied tile $(x,y)$ take the real function $c(x,y)(Y-y)$ of a point $(X,Y)$, and reduce modulo one. Along a horizontal side its value modulo one is zero. On vertical contacts the coefficients agree, since the change between columns $a$ and $a+1$ in row $b$ involves the missing tile. These functions therefore glue to a continuous circle-valued function by the finite closed cover. Pulling back to the closed disk, lift through the covering from the real line to the real line modulo one. The disk is convex, hence contractible and locally path connected. Transfer the lift back to the tiles. On each tile its increments agree with those of the local real function by uniqueness of lifts on connected sets. Restrict to vertices and extend by zero outside. See [GridLift](submission/GridLift.lean) and [GridPhase](submission/GridPhase.lean).

Let $u$ be the indicator of any property propagated along every directed edge between missing sites. It can have arbitrary values on occupied sites. Set

$$
H(x,y)=u(x,y)(F(x+1,y)-F(x,y)),\quad
V(x,y)=u(x,y)(F(x,y+1)-F(x,y)-c(x,y)).
$$

The factors in parentheses vanish on all edges incident to occupied tiles. On the other edges, the two possible values of the multiplier agree by propagation in both directions. Thus one may use the same multiplier around each cell. With forward differences, the result is

$$
\Delta_x V=\Delta_y H-u(o)\Delta_x c.
$$

Indeed the two differences of $F$ commute, and the only nonzero $\Delta_x c$ occurs at $o$. See [GridCurl](submission/GridCurl.lean).

Choose integers $L<R$ so the tiles, $o$ and any other missing site being compared lie strictly inside the frame. Sum $V+u(o)c$ over $L\le y<R$ at fixed $x$. Its change from one column to the next is zero because the horizontal terms telescope and $F$ vanishes on the frame. At $x=L$ the sum is zero. At $x=R$ it is $u(o)-u(R,b)$. Consequently $u(o)=u(R,b)$. This is [rowToEast](submission/GridFrame.lean). Every point on the right column is missing, so propagation gives the same value on that entire column. Apply the result to both missing sites with the same frame to prove [missing](submission/TopologicalDisk.lean).

## Final statements

The disk is nonempty, and the two arguments give both graph hypotheses of [classification](submission/PC8144.lean). The resulting theorem `Torque.Geometry.diskClassification` needs only the list without duplicates, the disk homeomorphism and equal checkerboard counts. The same file proves `diskPhysical`, `diskAllHeights`, `diskNoNeck` and `diskNoNeckHeight`. The last two answer the adjacent-deletion question. The conventions for interpreting the finite tiling records are given in [Appendix A](Details.md#a-layers-and-the-row-formula).
