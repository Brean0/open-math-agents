# Shared paths between induced cycles in subdivisions

Anthony Genevois asks whether, in a finite graph of girth at least five whose closed stars do not separate the graph, any two induced cycles can be joined by a chain of induced cycles in which consecutive members share a path of at least three edges. A closed star consists of a vertex and all its neighbors. [Original question, MathOverflow 301586](https://mathoverflow.net/questions/301586)

**Theorem.** Let H be a finite simple 2-vertex-connected graph on at least three vertices. Form G by replacing every edge of H by a path of length at least two, using distinct new internal vertices for each edge. Any two induced cycles in G can be joined by a chain of induced cycles in which consecutive cycles share a path of **at least four edges**. The replacement lengths can differ. The result holds for every such G, independently of what happens under deletion of a closed star.

## Proof

First work in H. Call two simple cycles equivalent if a chain of simple cycles joins them in which consecutive members share two consecutive edges. These intermediate cycles in H may have chords.

Suppose three internally disjoint paths join the same two distinct vertices, with distinct first edges. Each pair of paths forms a simple cycle. At most one of the three paths has length one, since H is simple. Among the three cycles, the two containing any given path of length at least two are equivalent. At least two of the three paths have this length, so these overlaps link all three cycles.

Fix an edge e with endpoints s and t. Let C and D be simple cycles through e. Deleting e from each leaves simple s-to-t paths P and Q. If P differs from Q, let x be the last vertex of their common initial segment, and follow Q from x until its first return to P, at y. Such a return occurs by t. The return lies strictly after x on P because Q is simple and has already visited every vertex of their common initial segment. Replace the x-to-y segment of P by that of Q. The new s-to-t path is simple, avoids e, and agrees with Q for a strictly longer initial segment.

In this move the old segment, the new segment, and the complementary x-to-y path around C through e are three internally disjoint paths. The old and new cycles through e are two of their three cycles, so the preceding paragraph makes them equivalent. Repetition reaches Q in finitely many moves. Thus all cycles through a fixed edge belong to one equivalence class.

To pass between distinct edges, take any two adjacent edges ab and bc in H. The graph obtained by deleting b is connected by 2-vertex-connectivity. A simple a-to-c path there completes the two edges to a simple cycle. Now choose an edge from each of any two given cycles. Since H is connected, join the chosen edges by a sequence of edges in which successive edges meet. Each adjacent pair belongs to a common cycle by the preceding argument. Consecutive cycles built this way share an edge, and all cycles sharing that edge are equivalent by the rerouting argument. Including the two given cycles establishes that all simple cycles of H are equivalent.

Finally, the simple cycles of G are exactly the lifts of simple cycles of H. Every internal vertex of a replacement path has degree two, so a cycle entering that path must traverse it completely. A cycle must encounter an original vertex because the internal vertices alone form a disjoint union of paths. Contracting the traversed paths therefore gives a simple cycle in H. Conversely, lifting any simple cycle of H gives a simple cycle of G. Each lift is induced. A chord cannot have an internal vertex as an endpoint, since the two incident edges of that vertex are already on the cycle. Nor are any two original vertices adjacent in G. Lifting the chain just proved for H thus gives induced cycles throughout. Every shared two-edge subpath lifts to a common path of length at least four. This proves the theorem.

## Finite check with unsubdivided edges allowed

The following search also allows individual edges to retain length one. A length assignment is counted once for each fixed labelling of the core edges, including assignments equivalent under a graph automorphism. The girth column counts assignments with girth at least five. The next column also requires that deleting any closed star leaves at most one connected component. The last column counts qualifying assignments for which the induced cycles fail to connect by shared three-edge paths.

| Core | Edge lengths | Assignments | Girth ≥ 5 | Girth and closed-star tests | Disconnected cycle overlap |
| --- | --- | ---: | ---: | ---: | ---: |
| Cube | 1–2 | 4,096 | 2,902 | 2,902 | 0 |
| K₄ | 1–3 | 729 | 428 | 304 | 0 |
| K₃,₃ | 1–3 | 19,683 | 17,888 | 15,632 | 0 |
| K₅ | 1–2 | 1,024 | 26 | 26 | 0 |
| Triangular prism | 1–3 | 19,683 | 13,962 | 10,656 | 0 |
| K₂,₃ | 1–3 | 729 | 704 | 512 | 0 |
| **Total** | | **45,944** | **35,910** | **30,032** | **0** |

Run `python3 check_subdivisions.py` in this directory with Python 3.10 or later. The checker uses only the standard library. It enumerates all simple cycles of the core by depth-first search, taking the minimum vertex as the start and retaining one orientation. For each length assignment, the sum along a core cycle gives the length of its lift. The checker constructs the expanded graph and tests connectivity by graph search after every closed-star deletion. A lifted cycle is induced precisely when none of its core chords retains length one. For each induced lift, the checker records each consecutive sequence of four vertices, including sequences crossing its starting vertex, and identifies each sequence with its reverse. It joins all cycles sharing a recorded sequence and counts the connected components. A separate vertex-level chordless-cycle enumeration on the expanded graphs gave the same three aggregate counts for the girth test, closed-star test, and failures.

The theorem applies to graphs admitting the stated subdivision representation. For general graphs in Genevois's question, the proof leaves open how to link rerouted cycles when a chord of a core cycle survives as an unsubdivided edge.
