# Odd-degree SMITH is PPA-complete

The one-edge example and all notation follow the [article](../paper/smith.pdf). Chapter 3 covers membership, Chapter 5 gives a roadmap for hardness, and Chapter 28 explains the formal result.

[Explore the construction](https://jamesaisenberg.github.io/Smith_PPA_hard/explorer/) · [Film source and rendering instructions](README.md)

## 00:00  ·  Odd degrees and a given tour

Imagine a map drawn as a simple undirected graph. Someone has traced a route that visits every vertex exactly once, then returns to the start. That's a Hamiltonian cycle. We'll call it a tour. Here's the challenge. Every vertex of the graph has odd degree. Can you find a second tour?

What counts as different? If you trace the route backwards, you use exactly the same edges. Moving the starting point doesn't change them either. To give a new answer, you have to change which edges you use.

Checking the input is easy. We can count the neighbors at each vertex, and check the given tour. Checking a proposed answer is easy too. The surprise is that a second tour always exists.

This search problem is called odd-degree SMITH. How hard can it be to find a tour, when we already know one? That's the question this proof answers.

## 01:00  ·  The main theorem

Odd-degree SMITH is PPA-complete. There are two directions to prove. For membership, we reduce SMITH to a parity problem called LEAF. For hardness, we go the other way. We build a SMITH instance from an instance of LEAF.

PPA is a class of search problems. Here's its central example. Imagine a graph so large that we can only explore it one vertex at a time. Each vertex has at most two neighbors. If one vertex has degree one, there must be another. The hard part is finding it.

Look at how restricted our graphs can be. Every vertex has degree three, with just two exceptions. Those two vertices are adjacent. We'll call them the hubs. They have the same odd degree, greater than three.

How large can that common degree get? Pick any bound. Our construction produces graphs that exceed it. So we can concentrate the difficulty at two vertices. Whether we can make those two vertices cubic as well remains open.

## 02:07  ·  Why a second tour exists

Start with membership. Cut the given tour open, keeping its first edge and the direction we traverse it. Consider all paths that visit every vertex once, and begin with that same directed edge. Call the vertices along one such path v sub one, v sub two, and so on, up to v sub m.

Here's Thomason's rotation. Choose a pivot, v sub i, adjacent to the last vertex. Skip the first vertex and the final two positions. Keep the path up to the pivot. Now follow the gold edge to the far end, and walk the remaining stretch backwards. Rotate again at the same pivot, and you're back where you started.

How many pivots are there? The last vertex has odd degree. We always exclude its predecessor. We also exclude the first vertex if the last vertex can reach it in one step. So we subtract one neighbor for an open path, and two for a path that closes. Exactly the paths that close have an odd number of pivots.

Now use Papadimitriou's pairing idea. Make a node for each path and choice of pivot. One edge connects it to its rotation. For the other edge, list the pivots along the path. Pair the first with the last, the second with the next to last, and keep going. An odd list leaves the middle pivot unpaired. That node is a leaf. We get one leaf per tour through our fixed edge. Give the supplied tour's leaf the all-zero name. Any other leaf gives a different tour.

## 03:44  ·  The source problem LEAF

Now reverse the direction. We start with LEAF. Each vertex has a name of n bits. Two circuits propose possible neighbors. Distinct names are joined only if the proposals are mutual. Repeated proposals count once, so a vertex has at most two neighbors.

The number of bits, n, is given in unary. That keeps the names short compared with the input. If the all-zero name is a leaf, our job is to find a different leaf.

What if zero has even degree? Then zero itself is a valid answer. In that case we substitute a fixed graph consisting of a single edge. Whatever answer comes back, we return zero for the original input. This even covers names of length zero.

From here on, assume zero is a leaf. We need to construct a graph and one known tour, in polynomial time. And we need a way to recover a nonzero leaf from any different tour, also in polynomial time.

## 04:48  ·  The plan in four moves

Here's the plan. First, turn the search for a leaf into a calculation on bits. Picture a test whose rules change one step at a time. At one special step, the public step, exactly one assignment disappears for each leaf.

Second, turn the calculation into a graph with a marked edge. A tour through that edge has to choose a place where the test changes its answer. We'll call that place the hole.

There's a problem. The test changes at other steps as well. So third, we use rings to block every private change. The only possible hole is the public one. That leaves exactly one marked tour per leaf.

Fourth, take two copies of the graph. Splice them together at the marked edges. Now the solver can return any different tour. At least one half will tell us a new leaf. Let's see how these four steps work.

## 05:45  ·  Darts and incidences

Start with an edge between u and v. We can traverse it in two directions. Each direction gives a dart. The tail of a dart is the vertex where it starts.

Put the nonisolated vertices and the unordered edges on the left. Put the darts on the right. Each dart is incident to its tail and to its edge. So one edge of the LEAF graph produces four incidences.

Follow the chain. Start at u. Next comes the dart from u to v, then the edge itself, then the reverse dart, and finally v. Give the vertices color zero, and the edge color one. Each dart sees both colors.

The darts need colors too. Start with two bits. The high bit tells us whether the tail is the larger endpoint. The low bit gives the neighbor's rank at that tail, counting from zero. That gives four colors. To get down to three, recolor every dart of color three. Try one, then zero, then two. At most two colors are forbidden, and no two darts being recolored share a left object.

## 06:55  ·  Two pairings of the same choices

Now each left object sees two darts of distinct colors, with one exception. Each leaf has just one dart, of rank zero, so its color is zero or two. We give each leaf a fictitious extra option of color one. Now every left object has exactly two options.

Group the options by left object. Each group has two members, told apart by dart color. Delete the fictitious options, and exactly the genuine incidences remain.

Now group those incidences by dart. Each dart meets its tail and its edge, one of each left color. So the left color tells the two members apart. The incidences have a second perfect pairing.

Here's the point. On one side we have pairs grouped by left object. On the other side we have pairs grouped by dart. The sets being paired differ by one fictitious option per leaf. We'll change how the options are grouped, one tape bit at a time.

## 07:58  ·  A single Boolean operation

Every logical step uses the same kind of block. We call it a selector. It has four inputs, in order, and three possible states. Idle, old, and new. Keep an eye on the fourth input.

Idle accepts everything. In the old state, the first input must be one and the fourth must be zero. Call that test G. Now make a second test, F. It asks whether the second input is one and the third is zero. The new state takes the exclusive or of G and F. It passes when exactly one of the two tests passes.

Switching between old and new is called a center. It may run in either direction. Each private center has a target bit, always the fourth argument, read once and positively. One special center is public and has no target.

Compare the old and new states. What makes them different? It's precisely the second test, F. The second input must be one, and the third must be zero. Notice which input we didn't mention. The change is independent of the fourth input, the target.

## 09:10  ·  Encoding colors and flags

Here's how we use the selector. Write a color as two bits, x and y. Color zero gets zero zero. Color one gets one zero. Color two gets zero one. Now set two flags. The flag A tells us whether color one is offered. The flag T does the same for color two.

Feed the selector A, T, x, and y, in that order. Read the new test down the table. On zero zero, we get A exclusive or T. On one zero, we get A. On zero one, we get T. And on one one, we always get zero.

Why does the first row work? Each object offers two colors. If just one flag is set, then the other color on offer has to be zero. If both flags are set, there's no room for zero. That's exactly what exclusive or says.

One more test does the deletion. Let D be one at a leaf, and zero elsewhere. Reject an option when D and x are both one. At a leaf that removes code one zero. That's precisely the fictitious option.

## 10:20  ·  Two records on one tape

Give each object a name twice as long as a vertex name. For a vertex, repeat its name. For an edge, put the smaller endpoint first. For a dart, put its tail first. Now set aside a field for each possible color. Only the field for the chosen color carries the name.

On the left, the color bit c chooses between two name fields. On the right, the indicators are x, y, and z. The bit z has its own position. It's one precisely when x and y are both zero. Three name fields follow. Both records have to pass their own lookup checks.

All the lookup gates have places on one tape. Call its length p. Each gate writes the AND of two inputs. We can negate either input, so De Morgan's law gives us OR as well. As in Tseitin's construction, once we fix the inputs, the values of all the gates are forced.

Why keep both records? A genuine incidence has two descriptions. Start on the left, choose a dart by its color, and fill in its record. Or start with the dart on the right, and choose its tail or its edge by the left color. Both descriptions give exactly the same tapes, right down to the gate values.

## 11:39  ·  A schedule of centers

That equality lets us change the tests without changing the set of accepted tapes. Keep the common tests in place. Turn on the new tests one at a time. Only then, turn the old ones off. Every tape that passed before still passes throughout. And a rejected tape never gets through.

Initially, the choice block X rejects every tape. Switch X to its new state. We can now trade it for the old state of the color block Y. They test the same condition. Switch Y to its new state. That gives the two offered choices. Finally, turn on the public test V, and switch it. That's the deletion.

Next we walk forward through the right side. For each forward target, exchange its zero check for its write block, then center the write. Completed equations stay enabled. Then the key identity lets us trade the left description for the right one.

Finally we walk backwards through the left side, turning each write back into a zero check. Last, we reverse the center of the final choice block. The final conjunction is false, just like the first. Every tape bit is targeted exactly once.

## 12:52  ·  Exactly one public change per leaf

Think of the whole run as a sequence of tests applied to tapes. It starts false on every tape and ends false on every tape. So on each tape, the number of steps where the test changes is even.

When the public test changes, the left record and its gate values are correct. All the forward targets are still zero. The public test now rejects precisely when D and x are both one. That's one tape per leaf, with left color zero, and code one zero.

Watch what happens at a private center. Its target bit is the fourth argument of just that block. Every other block that reads the bit is idle at that moment. We insist on this even when a constant would mask the read. We call this property isolation.

A leaf tape changes at the public step. But remember, the number of changes on that tape is even. So there has to be a private change as well. In the graph, we have to make every private change a dead end. That's where we'll use isolation.

## 13:57  ·  Why the color block matters

Why go to all this trouble with colors? Imagine a simpler schedule. Each bit gets one private turn. Either we choose it freely, or we write a function of the other bits, say a NOR gate. All the other tests at that turn ignore this bit. Give each tape a weight. Start at plus one, and flip the sign for each free choice set to one.

Watch the total weight of accepted tapes. A free choice adds or removes two tapes of opposite weight. A write exchanges two tapes of the same weight, whenever it changes anything. In either case the total stays put.

The total starts at zero, and has to end at zero. Suppose our free choices are confined to c, x, and y. On every tape deleted at the public step, those bits are fixed at zero, one, and zero. All the deletions have the same sign. They can't cancel.

So at least one private step has to break the pattern. That's the job of the color block. It tests its target y together with x and both flags. This weight argument explains why we made room for that extra interaction.

## 15:10  ·  The core graph and its rings

Now let's build the graph. The backbone is a path. We'll put one command at every other interior position. If we have L commands, we start at position zero, called s, and end at position R, equal to twice L plus two.

For each tape bit, draw an even cycle. We'll call it a ring. Link position zero on the ring to its own even position inside the path. That's the bit's marker. Then draw one chord inside the ring, joining two odd positions.

Most positions have room for one wire end. The last position, R, has room for two. Pair the ends by wires, reserving one wire from R back to the start. That's the return wire. On every wire, insert two new vertices, as in the picture.

Add a hub, called h. Connect it to the start, and to both new vertices of every wire. Now every vertex except the hub has degree three. At the hub, each wire contributes two edges. One more makes the degree odd. That last edge, to the start, is the one we'll mark.

## 16:19  ·  A tour picks one hole

Imagine tracing a tour through the marked edge. At the hub, you can leave by exactly one other edge. It takes you into the middle of a wire. The other middle vertex can't use the hub. It needs both of its remaining edges. So you're forced down the wire to endpoint B.

Look back at endpoint A. It's lost its wire. We call that position the hole. Every other wire is used in full. So on the path and rings, which edges must we leave out? Exactly one at each position, except the hole. The omitted edges form a matching.

This also works backwards. Move the chosen wire end to the start, then remove the matching. If what's left is one circuit, expanding the wires gives a unique marked tour. Moving an end already at the start changes nothing. Moving the opposite end of the return wire creates a loop, so that choice fails.

Call a position a gap if it needs no further partner in the matching. An even ring loses its link exactly when it contains the hole, by parity. That leaves one gap on the root path. It's the hole itself, or the marker of the ring containing it. The positions on either side must pair off consecutively. So the gap is even.

## 17:40  ·  Passive and active rings

A ring without a hole is passive. It keeps its link. Can it drop its chord? Both tips have odd labels. Between them we'd have an odd number of positions left to pair, which is impossible. So we keep the chord. That leaves two alternating patterns, called phases.

Look at the edge joining positions zero and one. If the ring keeps that edge, its phase is one. Otherwise, it's zero. That's our memory. One edge per ring tells us the entire tape.

A ring containing the hole is active. Now there are gaps at the entry and at the hole. Consecutive gaps around the ring must have opposite parity. Keep the chord, and the hole must be odd. Drop the chord, and both tips become gaps too. The hole must then be even and strictly between the tips.

In each case, the remaining omitted edges are forced. Choose a hole, specify which wire end to move, and give a phase for every passive ring. You've determined a candidate. The only question left is connectivity. Do we get one circuit, or several?

## 18:50  ·  Programs, data and four ends

To test connectivity, imagine a row of terminals. The program pairs them up in one way. The tape supplies a second pairing, called the data. Follow a program edge, then a data edge, and keep alternating. The test passes if you visit every terminal before you get back to the start.

Leave four ends loose. There are three ways to pair them. If there's already a closed circuit elsewhere, all three fail. Otherwise, the outside consists of two paths. One pairing closes them separately. The other two join them. Either way, an even number of pairings pass.

Our command works on four ends. Watch the partner of the pivot, P. At first, it's D. The other pair is A with B. After the command, P goes to A, and D goes to B. That leaves the third option, P with B and D with A. By evenness, this option passes exactly when the command changes the test.

Run the command backwards. We've exchanged the first two pairings, so the third one stays the same. That's useful. If we can make a hole expose that third pairing, we'll detect a change in either direction.

## 20:05  ·  One cut per command

To put commands on the root path, use the spare wire end at R as the pivot. Command k gets position two k. At the first label named in that command, cut the wire. Connect the inner end to the command's position, and the label end to the next position.

First, picture the path just before command k. The path edge after each current or future site bridges its cut. For each earlier site, it's the edge before the site that does the bridging. Together they give the program just before the command, with the pivot at two k minus one.

Now put the hole at two k. Both path edges there survive, joining D to A. The displaced wire goes to the start, which reaches P through the return wire. There's our third pairing. At a site with no marker, the hole succeeds precisely when the test changes.

Could we escape through an endpoint instead? At the start, the return wire stays put. We see the first program, which rejects every tape. At the far end, either we get a loop, or we see the last program. That rejects everything too.

## 21:17  ·  Wiring one selector

How do we feed a bit into a matching? Give it six contacts. For zero, pair neighbors. One with two, three with four, five with six. For one, pair the first half with the second. One with four, two with five, three with six.

Now add two bridges. Join two to three, and four to five. Trace either signal. You get a single path from one to six, visiting every contact. That's how an idle block can contain a read and still ignore the bit.

In the formula, we listed the inputs in the order A, T, x, and y. In the wiring, we put the middle two first. The four signals occupy contacts one through twenty four. One gadget tests T AND NOT x. A second one tests A AND NOT y.

Join the two gadgets and four ends are left. The three pairings give us G, then G exclusive or F, then F itself. Short sequences of commands take us from idle to old, or from idle to new. At the center, switching between old and new takes just one command.

## 22:28  ·  Blocks in series

Lay the blocks out in a chain with a common pivot. A passing block gives a path to the next block. A failing block leaves a closed circuit behind. So the chain passes precisely when every block passes.

Keep track of two different orders. In space, the color block comes first, immediately followed by the choice block. In time, we visit the choice block first. We'll see why they have to be neighbors when we share a read.

To visit a block, we put a frame around its local commands. Two commands bring the block to the pivot. Then we run the local instructions. Two more commands restore the frame. Entering and leaving this way never changes the test.

Now the entire schedule fits on the root path. Each route gets a visit. Each center gets a visit. The path can already detect a change. The challenge is to stop it from accepting a private change.

## 23:26  ·  Opening a private target

At a private center, the tape stays fixed. It's the test that switches, and it might change its answer. So we put a marker at that site, linked to the target bit's ring. We'll study the connections across the boundary, starting at terminal zero.

When the ring is passive, it repairs the wire by joining zero to one. On terminals two through seven, it supplies the complement of the stored bit. The order of the wires complements it once more. So the block sees exactly the bit we stored.

Now put the hole inside that ring. The gap moves to the marker. If F is zero, or another block fails, there's a separate circuit. We can stop. Otherwise the paths outside the ring give one of just two patterns on terminals one through six. The first argument chooses between them.

Terminal seven starts the return through the other blocks. By isolation, every other read of our target lies in an idle block. So we meet those reads in order, even when several lie in one block. Think of one long path, interrupted only at those reads.

## 24:38  ·  One read serves two blocks

The two outside matchings differ. So our ring needs access to the first argument. Usually that's a constant. We simply wire it in. There's one exception. In the color block, that argument is the flag for color one.

Here's where the order of the blocks pays off. The return from the color block enters the choice block, which is idle right now. The very first signal there is the flag we need. We meet it before the next read of y.

Cut the junctions at contacts two and four of the choice block. Bring the four loose ends to terminals eight through eleven of the ring for y. When passive, the ring pairs eight with nine, and ten with eleven. That repairs both cuts, whatever the choice block is doing.

When active, the ring sees the same flag in two places. That flag chooses the outside matching, and supplies the signal on terminals seven through twelve. Now every private center has the same interface. We can build a single ring design for all of them.

## 25:44  ·  A storage ring of thirty-four positions

Here's the design. Number thirty four positions from zero to thirty three. Put the entry at zero, and draw a chord from eleven to seventeen. Wire eleven terminals to fixed positions. Ten more wires pair the remaining free positions.

First try a passive phase. Start at terminal zero, trace its path, then trace the remaining paths. You get the required matching and visit every position. Now switch phases. The paths change, but the matching at the boundary stays the same.

What happens if the hole is inside? Add the outside connections and count circuits. An odd hole away from the chord tips gives two. The allowed even holes, at twelve, fourteen, and sixteen, give two or three. We never get a single circuit.

You can check each entry in the table the same way. Keep the edges forced by the gaps. Move the chosen wire end to terminal zero. Follow one circuit, marking each position. Then start again at any unmarked position. Repeat for both values of the flag.

## 26:54  ·  One more read costs eight positions

There's one more detail. The same bit may be read again on the way back. For each extra read, open the last edge before the entry. Insert eight new positions along it. Join the first and the last of those positions by a wire.

Connect the six middle positions to the read contacts in the order shown. Five and six, then three and four, then one and two. In either phase, the new read gets the stored bit. The rest of the ring behaves just as before.

Have we opened a new way out? For each possible new hole, we can draw a cut between terminal zero and the entry. No kept edge crosses it. So we get at least two circuits. We can repeat the insertion as many times as we need.

Why eight? The two signals share no pair. Each of the six contacts needs a position of its own. And in the phase that keeps the old edge, both ends of the insertion are needed for the through path. Six plus two. That's the minimum for this kind of insertion.

## 28:01  ·  Marked tours are leaves

Let's put the pieces together. Suppose the hole is on the root path. Every ring is passive. The endpoints fail. At any free command site, the four ends rule tells us exactly what to look for — a change in the global test.

The framing commands and exchanges preserve the test. The private centers can change it, but every one of those sites is a marker. And trying to put the hole in a ring gives several circuits. That leaves just the public center.

The public center is command sixty two, counting from one. Double that to get its position on the path, one hundred twenty four. Which tapes work here? Exactly one per leaf, with left color zero and code one zero.

Each such tape determines every phase. With the hole fixed, that gives exactly one marked tour. Going backwards, read edge zero one on each ring. From the first name field on the left, take the first n bits. There's your leaf.

## 29:05  ·  Removing the mark

To remove the mark, use a splice attributed to Leder. Make two disjoint copies of the graph. Remove the two marked edges. Join the hubs to each other, and join the two starting vertices. Every degree stays the same, and now the hubs are neighbors.

A tour has to visit both halves. Every time it crosses from left to right, it must eventually cross back. There are just two edges across the cut. So the tour uses both. Undo the splice, and you recover one marked tour in each half.

This gives an exact correspondence. A tour of the doubled graph is an ordered pair of marked tours. For the supplied tour, use the zero leaf on both sides. We know its tape, so we can build this tour directly.

Now take any other tour. At least one half has changed. That half gives a leaf different from zero. Remember the fallback case. If zero originally had even degree, we used a fixed instance, and we can simply return zero. In either case we've solved LEAF.

## 30:13  ·  Size and efficiency

How much did the construction cost? Let p be the tape length. The name length, D, is twice the original bit width. Count fifteen commands for an old visit, nineteen for a new one, and five for a center. Altogether, that's thirty nine p, plus ninety five D, plus forty seven.

Count the positions first. There's the root path. Add thirty four positions per ring, and eight per extra read. That's the number r on the screen. Each free wire end adds a vertex. Add one more for the hub, and you have the size of one half.

There are fewer than twice as many blocks as bits, and at most four variable reads per block. So the graph size is linear in the tape length. The hub degree grows without bound, while every other degree stays at three.

Finally, the tape itself has polynomial length. The lookups use comparisons, masks, and a bounded number of calls to the original circuits. So we can construct the graph, walk the supplied tour, and decode a returned tour, all in polynomial time.

## 31:22  ·  What Lean proves and what remains open

How much of the argument is formalized? Lean four checks both directions. Rotations and pivot pairing reduce odd-degree SMITH to LEAF. The construction we just followed takes us from LEAF back to odd-degree SMITH.

The formal proof follows the actual wires through the assembled graph. It proves one marked tour per leaf, then one tour per ordered pair of leaves. It checks the size bounds and the running time. The decoder works for every alternative tour, given as a list of vertices.

Here's the whole idea in one picture. The rings store a tape. A marked tour chooses one hole. Every private change is trapped in a ring, so the only way through is the public change, one per leaf. The splice removes the mark. Odd-degree SMITH is PPA-complete.

Look once more at the two hubs. They're adjacent, and their degrees can be arbitrarily large. Each one lets a tour select exactly one wire from many. Can we force that choice using only degree three vertices? The question remains open. Is cubic SMITH PPA-complete?

---

Proof and references in the [article](../paper/smith.pdf). The concrete sizes refer to the [Python implementation](../python/compact_graph.py). The [Lean guide](../guide/smith-statement.pdf) explains which steps are formalized. Narration synthesized with [Kokoro 82M](https://huggingface.co/hexgrad/Kokoro-82M), voice blend of af_heart and af_kore.
