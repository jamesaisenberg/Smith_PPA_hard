# How a second tour reveals a leaf

The one-edge example and all notation follow the [article](../paper/smith.pdf). The film explains the hardness construction. The upper bound uses the classical rotation argument.

[Explore the construction](../explorer/index.html) · [Film source and rendering instructions](README.md)

## 00:00  ·  Finding another Hamiltonian cycle

Take four vertices and connect every pair. The gold route visits every vertex exactly once and returns home. We call this a Hamiltonian cycle, or simply a tour.

Now start somewhere else and travel backwards. The list looks different, but we used the very same edges. In the search problem called SMITH, that answer would be rejected.

Hold the first edge fixed. Exchange the last two vertices and close the cycle again. Two new edges appear. That's a genuine solution, and we found it almost without thinking.

Suppose every vertex has odd degree. A second tour always exists. Could finding it be as hard as any search problem whose existence follows from the same parity principle?

## 00:46  ·  Why parity guarantees an answer

Start with the supplied tour. Remove its closing edge to make a spanning path, and fix its first two vertices in order. We'll change the other end of that path.

If the last vertex can reach an earlier interior vertex, use that edge and reverse the remaining suffix. This rotation is reversible. In our four vertex example there's just one move.

Exclude the previous vertex, and also the starting vertex if adjacent. From an odd degree, that leaves an odd count precisely when the path can be closed.

Pair rotations locally, leaving one unpaired when the count is odd. Unpaired ends come in even numbers. This classical argument puts SMITH in the complexity class PPA. We'll go the other way.

## 01:32  ·  The problem called LEAF

Imagine all binary names of a fixed length. Two circuits each suggest one neighbor. Their descriptions can be short even if drawing the whole graph would take exponential space.

Keep distinct neighbors only if the proposal is mutual. Each name now has degree zero, one, or two. A name with just one neighbor is called a leaf.

The all zero name is our starting point. If it is a leaf, find any other leaf. It may be on a different path. Following the starting path could take a very long time.

If zero has even degree, zero itself is a valid answer. We can build a fixed example instead and return the original zero on decoding. From now on, assume zero is a leaf.

## 02:17  ·  What a reduction must deliver

LEAF is complete for PPA. So our task is to turn the two circuits into an explicit odd degree graph with a tour, in time polynomial in their description.

Someone can hand us any different tour. From that tour and the original input we must recover another leaf efficiently. Even two spurious tours would break the reduction.

We'll first arrange one tour per leaf, provided the tour contains a particular marked edge. Later we'll remove that requirement with two copies and a cut of size two.

Here is the extra degree guarantee. The two hubs are adjacent and have equal odd degree. Every other vertex has degree three. We make no fixed upper bound on the hub degrees.

## 03:00  ·  One edge, eight incidences

Let's keep a single example throughout. The names are zero and one. The circuits always propose one and zero respectively. Removing self proposals leaves just one edge.

Replace the edge by a path with eight edges. Give the even positions to the left side, and the odd positions to the right. Each little edge is one incidence.

Color the five left positions alternately zero and one. Every right position now has one neighbor of each left color. A single bit can tell us which neighbor to choose.

On the right, our example uses zero, one, two, zero. In general, use the edge's rank at the lower endpoint, its complement, two, and its rank at the upper endpoint.

## 03:45  ·  The missing option

Look from the left side. At position two we can choose zero or one. Position four sees one and two. Position six sees two and zero. These are all three possible pairs.

An original vertex with two neighbors sees two different ranks. But either leaf of our example has only one neighbor. Its sole real option is zero.

Supply a formal second option, with color one, to every leaf. It has no corresponding edge. For a moment every left record has exactly two choices.

Delete the formal option at one specific step of a computation. If a tour can report exactly where that test changes from true to false, we can read off a leaf.

## 04:28  ·  Two descriptions of one incidence

Focus on the incidence between positions four and five. We can describe it as left position four choosing right color two. Encode that color by the pair zero, one.

Or take right position five, and choose left color zero. You get back position four. Both descriptions specify exactly the same little edge. We'll need to check this locally.

Store a name in the field for its color. Inactive fields must be zero. The left record has two name fields and the right record has three. A third enable bit recognizes right color zero.

The lookup circuits check the format and compute neighboring names. Store their entire gate traces. Checking each gate is cheap, and fixing the input fixes all the intermediate values, even the unused ones.

## 05:17  ·  Choose, select, and test

We have two right color bits, x and y. The codes for zero, one, and two are shown here. The pair one, one is always forbidden.

Let A say that option one is present, including a formal option. Let T say that option two is present. The first choice admits both values of x when A holds, with y zero.

At position four, we want one or two. We keep the code for one, remove zero, and bring in two. The selection changes exactly when T holds and x is zero, under its guard.

At a leaf, selection leaves zero and one available. The third step rejects the pair one, zero. Only a leaf can lose that option here, and its left tape is uniquely determined.

## 06:01  ·  A sequence of predicates

After the public test come the surviving incidences. Starting with a left tape and a right color, fill in the right name and its gate trace one bit at a time.

Each write checks what has already been written. Positions that come later must still be zero. Keeping these checks makes the end of one write agree exactly with the start of the next.

Do the same construction starting from the right, and play it backwards. Both halves meet on exactly the completed pairs of tapes describing one incidence. That is why we kept the gate traces.

Here's a shift of viewpoint. Freeze one assignment to every bit. We're watching a sequence of tests on that same assignment. Both ends of the sequence are false.

## 06:45  ·  Which changes are private?

Suppose the next destination is w. Before a write, w must be zero. Afterwards it must equal the product of two earlier bits. When the product is zero, nothing changes.

When the product is one, acceptance switches from one value of w to the other. For either fixed value, the answer flips. Whether a change occurs is independent of w.

The choices and selection have this property too. Assign one private event to every stored bit. Our public test is the only event with no target. Its changed assignments correspond exactly to leaves.

We must prevent private changes from producing tours. Each target will get its own storage ring, connected to the location of its change. Understanding that protection is the heart of the construction.

## 07:36  ·  An optional clock

There's a useful connection to Hajiaghayi's work on quadratic Chevalley. His colored cube lemma asks for a special cube with a marked point for each leaf. Our predicates also give such a cube.

Add a tag set to one and a clock with an initial run of ones. At each layer, the incoming and outgoing clock edges indicate the two predicates of the current event.

If exactly one clock edge is present, add a data edge in the private direction, or a mark for the public test. So every occupied point has exactly two incidences.

Give consecutive clock directions alternating colors, and give data edges and marks the third color. This correspondence is also formalized. For the graph, we'll return to the ordered predicates and use them directly.

## 08:24  ·  Three ways to pair four ends

Imagine two parts of a circuit meeting at four loose ends. Outside the box there are two paths connecting the ends in pairs. Inside the box we must put a matching.

Try the pairing already made by the outside paths. Each path closes on itself. Every vertex can have degree two, yet the result is disconnected. Connectivity is doing real work here.

Both remaining matchings give one circuit. If a separate cycle was already trapped outside, all three choices would fail. So the number of successful pairings is always zero or two.

This gives an exclusive or. The third pairing succeeds precisely when the first two connectivity tests disagree. We'll encode the before and after predicates by those first two pairings.

## 09:11  ·  Building a test out of matchings

A stored bit supplies three pairs on six contacts. Here is the zero matching. Add the two gray connections inside the block. There is a single path from contact one to contact six.

Switch the stored bit to one. The path now zigzags, but it still uses all six contacts and has the same ends. This makes an idle read harmless for either input.

A program command selects a matched pair away from the pivot. Join the pivot to the first member of that pair, then join the two remaining loose ends. This is a reversible operation.

Three reads and a few spacers fit into one ordinary block. Fixed lists of commands implement tests and writes. To check a list, follow the paths for all eight input triples and count any detached loops.

## 10:00  ·  Where a change is allowed

Join the blocks in series and close the line. A pass from each block gives a single circuit. Even one detached cycle in one block spoils the entire test.

For each event allocate a boundary test, a copy of its guard, and a main block. Prepare the guard and main while the boundary is still in place. A failing boundary keeps failure visible.

What about an assignment that passes? The command lists have a checked prefix property. Preparing a passing state never crosses failure. Now the prepared blocks can protect the boundary while we remove it.

Execute the center, install the next boundary, and undo the temporary blocks. The argument works backwards on the other side. So a change anywhere in that long word must occur at a center.

## 10:47  ·  A ring records the program

How can a single graph offer all of those comparisons? Take a word of commands and make an even cycle, with two positions per command and two more. This is the root ring.

At each interior command, split the selected terminal's continuation across two sockets. Pairing the sockets continues the old connection. Passing the pivot through the split performs the command.

The wiring is fixed. Only the pairing along the ring changes. A moving boundary determines how many commands have been executed. On the two sides of that boundary, the alternating edges have opposite phases.

Put gaps at zero and the odd position belonging to a command. Keep both incident edges at each gap. After tracing the paths, four socket ends have the third pairing, exactly the exclusive or we need.

## 11:38  ·  How a tour chooses a gap

Here is the graph mechanism behind those gaps. Connect a hub to a start vertex by the marked edge. The start vertex has an entry link to position zero of the root.

Every free end has one wire. Along each wire insert two vertices. Connect both to the hub. Each new vertex is cubic. The hub has odd degree, with two neighbors per wire plus the start vertex.

A marked tour has exactly one other edge at the hub. Suppose it goes to the subdivision vertex near a. The far subdivision vertex must use both of its nonhub edges.

Now the near vertex already uses two edges. It cannot return to a. We call a the hole. The tour goes through the hub instead, effectively redirecting that end of the wire to the start.

## 12:27  ·  Omissions force alternating edges

Examine which core edges the tour leaves out. At a regular ring vertex whose wire is used, one of the two ring edges must be omitted. That forces alternation along the ring.

At a hole, there is no wire attachment left. Both incident ring edges are required. A second gap arises at the entry when the link leading to the ring is omitted.

The remaining vertices must pair off by omitted edges. Each open interval between the two gaps has even length. So with the first gap at zero, the second must have odd index.

We leave the public center free. For the leaf assignment, the before and after tests disagree there. A gap gives one connected circuit. But private changes also exist, and we must deal with them.

## 13:14  ·  One child ring for every bit

Connect each private center to its own child ring. This takes away the free wire at the center. A tour can no longer put its hole directly at that private command.

When the child is passive, the two alternating patterns store zero and one. Read one exactly when the edge from position zero to position one is present. This is how the decoder retrieves the bits.

The passive ring connects the marker back to its original continuation and supplies a six contact matching to every occurrence. One phase fixes all those reads together, however far apart they appear.

There is still a danger. A hole might appear inside the storage ring. The entry link would be omitted, opening the root exactly at the private command. We need a reason why this always fails.

## 14:03  ·  Blocking ordinary private exits

At the private event for a bit, its guard never reads that bit. Other occurrences are sitting in idle blocks, except for a possible destination read in the main write.

From the open center, earlier idle groups are traversed backwards. Later groups are traversed forwards. The main write has its own connection pattern. These give three small cases for the exterior of one group.

For each case choose a short word changing the zero matching to the one matching. Trace every prefix against that exterior. The connectivity test stays constant, even during the change of the stored signal.

So the exclusive or of successive tests is always zero. Any detached component already present would also force failure. This rules out a hole anywhere in an ordinary storage ring.

## 14:53  ·  The exceptional selector

At position four, selection trades zero for two, leaving two nonzero options. At position six it admits zero and two together. When the selector changes, both values of A can occur. The open exterior depends on A.

The child for y uses a special base ring with fifty eight positions and a single chord. Its fixed wires restore the reserved pairs and provide the correct signal in either passive phase.

Keep the chord and there are twenty seven possible odd holes, avoiding the two tips. Omit it and the tips become gaps too. Only positions twenty, twenty two and twenty four remain possible.

For each pattern, follow the permanent wires and kept edges against both exteriors. Every time, at least two components remain. That's a finite check, including the cases where the chord itself is missing.

## 15:46  ·  Repeated reads of the selector

The base handles the selector itself. What about all the other reads of y? Append a cell just before the wrap of the ring, one cell for each ordinary read in reverse spatial order.

In either passive phase, trace the cell between its exposed terminals. It provides the next six contact signal, with no extra circuit, and preserves the connections the old ring needs.

When the hole stays in the old ring, the appended paths restore the old test. If the hole moves into the new cell, the old part behaves like a passive ring.

There are twelve possible odd positions for the new hole. All twelve fail the connectivity test. This induction covers arbitrarily many reads while keeping just the original chord.

## 16:32  ·  Reading the answer

Where can the hole be? At the start, the initial or final predicate would have to pass. Neither does. No child permits a hole. On the root only the public center remains.

Read each child's phase. At a public change the left record is a leaf, with its unique trace. The right tape contains just a one at x. The first name field begins with the answer.

Conversely, supply a leaf. That fixes every phase and the public gap. The kept edges are forced and connected. Each leaf therefore gives exactly one marked tour, counted by its undirected edges.

In our example, call those marked tours C zero and C one. We can build C zero from the starting name. The reduction doesn't have to know the other leaf in order to build the graph.

## 17:21  ·  Remove the marked edge

Make two copies of the marked graph. Remove the marked edge in each copy. Join the two hubs to each other, and join the two start vertices to each other. Every degree stays the same.

Exactly two edges cross between the copies. Any spanning cycle must cross, and must cross evenly. So it uses both. Inside each copy there is a spanning path from hub to start.

Restore each marked edge separately. We recover an ordered pair of marked tours. Conversely, cut any two marked tours at the marks and use the two new edges. This is the doubling construction credited to Leder.

We supply zero, zero. The second half can change alone. The first half can change alone. Or they can both change. In every case, a changed half decodes to leaf one. Rotation or reversal changes neither half's edge set.

## 18:14  ·  How large is the construction?

The number of names can be exponential. We only compute local lookups. Let p be the combined length of the two tapes, including all the gate values. It is polynomial in the circuit description.

There is one private event per bit, and one public test. Each event checks at most a linear number of conditions. Constant size command lists give a quadratic bound on the number of graph vertices.

Our Python implementation uses three hundred and twenty three storage rings for the single edge. One marked graph already has over thirty four million vertices. A different lookup circuit can change these counts.

Doubling gives just over sixty eight million vertices. The program streams the edges, checks vertex degrees and tour membership, and reads the phases. For this demonstration we supplied both leaves to test all four combinations.

## 19:07  ·  What has been proved?

The Lean theorem gives a polynomial time graph builder and decoder. For every input, the supplied tour has an alternative. Every returned tour with different edges decodes to a valid answer.

Our numerical example checks a particular implementation. The general theorem quantifies over all circuits and all valid answers. The proof of hardness needs no assumption about which alternative a solver chooses.

Together with the classical rotation argument from the beginning, this proves PPA completeness for odd degree SMITH, even under the two hub promise. The hardness direction is the one formalized in Lean.

Notice where the degree grows. The hub offers all the possible locations of a hole. Can a cubic graph offer the same choice without creating a single extra solution? That question remains.

---

Proof and references in the [article](../paper/smith.pdf). The concrete sizes refer to the [Python implementation](../python/construction.py). The [Lean theorem](../lean/SmithOdd/TwoHubs.lean) quantifies over all answers. Narration synthesized with [Kokoro 82M](https://huggingface.co/hexgrad/Kokoro-82M), voice af_heart.
