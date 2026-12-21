# Why the ring cannot simply ignore the extra information

**A finite obstruction for the consecutive six-contact signals.** Keep the four signals and the idle matching of Section 7. Allow any two routes of legal pivot commands, joined by a single center command. Require the same endpoint tests and the same prefix guarantee on all sixteen inputs. At the center, leave the pivot return and the marker end open, together with the six target contacts. Give the child only these eight ends, possibly with ordinary dormant reads on the return. Assume that the child moves between its two prescribed passive matchings by pivot commands, each of whose intermediate matchings must pass against both live exteriors.

Under these assumptions no choice of routes and child works. In particular one cannot make the two live exteriors identical just by redesigning the center. The finite part of the proof is [obstruction.py](obstruction.py), which uses the standard Python library. There is no bound on the lengths of the routes or the child walk.

The restriction to pivot commands matters. A chorded ring can change phase without giving a pivot walk of this kind. The construction in Sections 9–10 also exposes two extra wires in the idle X block. Neither mechanism is covered by this negative result.

## How to check an unbounded walk

A matching passes a data matching if their union is a single circuit. For two data matchings keep all contacts at which their mates differ, together with the pivot and its data mate. At every passing stage, contract all the omitted common data pairs, following the paths of the program matching. No closed component is possible since the pivot is retained and the test passes.

A command cuts the edge at the pivot and a second edge. If they lie on different contracted paths, the command induces a pivot command on the retained contacts. Otherwise reconnecting leaves the same pairing or closes a circuit. A passing stage excludes the latter. It follows that the projected endpoints must belong to the same component of the graph of matchings passing both data tests. Generate that component by breadth-first search, trying every possible first label of the command. This test is necessary. Passing it is never taken to prove existence of a full walk.

For the child the two passive matchings are (0,1) plus the two signals in complemented order on contacts 2 through 7. When there are dormant reads, keep the actual pivot and the two ends of the intervening return path. Replace the old occurrence of 0 in the exterior by 8 and add (0,9). The two passive matchings each acquire (8,9). All remaining connections through the dormant reads are common in both exteriors and can be suppressed. The program checks both the eight- and ten-contact versions for every case.

## Enumerating all possible centers

Fix x to zero, so the toggle bit is t. Suppress its fixed signal while keeping the pivot and its mate. This leaves three six-contact signals t, a, y on positions 1–18, the pivot 0 and its data mate 19. The reduced idle matching is consecutive. A command that changes a truth value for some assignment cannot project to a stationary step. Equivalently one can cut the four ends of the center before suppressing the common paths, as follows.

1. First also set t to one. Leave the four center ends and the six contacts of each of a and y open. There is no detached circuit since some completion must pass. The remaining paths give one of 15!! = 2,027,025 matchings on sixteen ends. In the checker, 0 is the pivot return, 1 is the marker, 14 and 15 are the old and new pivot mates. Label y in complemented order on 2–7 and a in natural order on 8–13. For each matching, complete it with (0,14)(1,15) and (0,15)(1,14) in turn. Keep only the 1,728 that give the correct truth tables for both endpoints.
2. Add (14,15) and the signal for a. This gives the live exterior of the child. Of the 1,728 rows, 576 permit the projected child walk for both values of a. Of these, 360 give identical exteriors. The walk test on eight and ten ends gives the same verdict in each case.
3. Restore the six contacts of t. An internal pair between two t contacts can survive only if it is absent from both signals. If fewer than four contacts attach to the sixteen ends, changing t can only preserve the pairing or detach a circuit. Each t value must allow some passing completion and the new truth table depends on t, so this is impossible. Four or six contacts attach. Changing t therefore changes two or three pairs of the live matching, respectively. With six contacts this follows because the two signals form a six-cycle. With four contacts the two pairings must be distinct. Enumerate the pairs to change and the replacement pairing, rejecting an incorrect t = 0 endpoint table. There are 576 choices changing two pairs and 10,368 changing three.
4. For six attaching contacts there are six ways to identify the two alternating cycles, one for each image of the first contact. For four, try every internal pair, trace both signals on the four free contacts and require two distinct matchings. For every valid internal pair there are four identifications. The checker reconstructs each endpoint and recomputes the full truth tables on (a,t,y). This gives 76,032 candidates. Before restoring either signal of t, a fixed internal path between two of the three nonpivot center ends would force one of the old, new or third tests always to fail. The live table requires all three to pass somewhere. This also justifies suppressing the two connected ends in the reconstruction.

## Failure counts

For (a,t,y) give the assignment the index 4a + 2t + y. New accepts 2, 3, 4, 7 and old accepts 4, 6. The first failed connectivity test for each candidate is shown below. Each test retains at most two signals plus the pivot and its data mate.

| Route | Required indices | Candidates first rejected |
| --- | --- | ---: |
| New | 2 and 3 | 18,144 |
| New | 2 and 4 | 46,872 |
| New | 4 and 7 | 1,728 |
| Old | 4 and 6 | 9,288 |
| **Total** | | **76,032** |

All candidates fail before any bound on route length is needed. Since a single common exterior always permits the walk in the enumerated rows, the same check rules out making the live exteriors identical, independently of the kind of child subsequently attached to those eight ends.
