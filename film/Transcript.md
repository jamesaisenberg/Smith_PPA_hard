# How a second tour reveals a leaf

The one-edge example and all notation follow the [article](../paper/smith.pdf). The film explains the hardness construction. The upper bound uses the classical rotation argument.

[Explore the construction](https://jamesaisenberg.github.io/Smith_PPA_hard/) · [Film source and rendering instructions](README.md)

## 00:00  ·  A second Hamiltonian cycle

Follow the gold line. We visit all four vertices, then come back to the start. That's a Hamiltonian cycle. We'll call it a tour.

In the problem called SMITH, every vertex has an odd number of neighbors. Here, each has three. I give you the gold tour. Can you find a different one? Try going backwards. Every edge is still the same.

Now exchange the last two vertices. Watch the diagonals. We've used two new edges. That counts. On any graph with odd degrees, if there's one tour, there must be another.

So how hard is it to find that second tour? Our theorem puts this problem among the hardest in PPA. These are search problems where a parity argument guarantees an answer. Let's see why a second tour has to exist.

## 00:53  ·  Why a second tour must exist

Here's a clue about where to look for the proof. In a graph where every degree is three, Smith showed that each edge lies on an even number of tours. Thomason extended this to all odd degrees. Fix the gold edge. Let's see why the tours through it come in pairs.

Start by traveling from one to two. Take away the closing edge. Now we have a path through every vertex. Connect the last vertex to vertex two and reverse the tail. That's called a rotation. Rotating again at the same place takes us back.

How many rotations are possible? Look at the last vertex. Start with its odd degree. Exclude its previous neighbor. That leaves an even number. Exclude the start too, if it's a neighbor. So we get an odd number of moves exactly when we can close the path.

At each path, pair up the moves in order. A closing path has one move left over. Join each move to its reverse at the next path. Now the unpaired ends come in pairs. Each end is one tour through our fixed edge. This local pairing puts SMITH in PPA.

## 02:05  ·  Why start with LEAF?

Imagine a graph so large we can't write it down. Each vertex has a binary name. Type a name into two small circuits, and each circuit proposes a neighbor. Here we're showing five names out of eight.

Keep a suggestion only if the other name suggests us back. Ignore self proposals, and count a repeated neighbor just once. Each name now has at most two neighbors. A name with exactly one neighbor is a leaf.

We're given the leaf with the all zero name. Somewhere there's another leaf. Why? Every path with at least one edge has two ends. We could follow the path, but it could take exponentially many steps. Any other leaf will do.

This is the problem called LEAF. It's complete for PPA. There's one convention. If zero has even degree, zero itself is an answer. We can give the solver a fixed graph and return zero. So let's assume zero is a leaf.

## 03:06  ·  What must the new graph do?

Suppose we have a machine that always finds a second tour. We want to use it to find another leaf. We control the graph and the tour we hand it. The machine chooses which answer comes back.

Imagine two tours for the very same leaf. What could go wrong? The machine might hand us the second one, and we'd learn nothing new. We want one tour for each leaf, with no extra tours.

Leaves come in pairs. So do tours through a fixed edge. For now, we'll count only tours that use a particular gold edge. We'll call those marked tours. Later we'll remove this restriction. We must build the graph without knowing the other leaf.

Here's the plan for removing the restriction. Build the marked graph twice, then join the two halves. Every tour in the joined graph will encode an ordered pair of leaves. We supply the known leaf on both sides. A different tour must change at least one answer.

## 04:09  ·  Why joining two halves works

Let's settle that last step first. Imagine we already have the marked graph. Make two copies. Remove the gold edge from each. Join hub to hub and start to start. Each endpoint loses one edge and gains one. Its degree stays odd.

Now let the machine pick any tour. To visit every vertex, it must cross to the other side. To get back, it has to cross again. Those two blue edges are the only ways across.

Cut the two blue edges. Each half contains a single path that visits every vertex in that half. Put back the gold edge. We get a marked tour. We can reverse this operation for any ordered pair of marked tours.

Say our leaves are zero and one. We give the machine zero zero. It can return zero one, one zero, or one one. In every case, a changed half tells us the other leaf. So our whole task is to build that marked graph.

## 05:12  ·  Why look for a change?

How could a tour recognize a leaf? Here's the trick that drives the proof. Cut two links in a tour. Two paths remain. Their four ends are the four dots. How many ways can we reconnect them?

First, connect the ends of each path to each other. Every vertex has two edges in the result. But there are two loops. We fail the test of making one tour.

Now connect each path to the other. There are two ways to do it. Trace either one and we visit both paths before coming home. Count the successes. Two out of three.

Call the first pairing before, and the second after. The third succeeds exactly when those answers differ. Even if there's a separate loop trapped outside, the rule still works. All three fail. So we have a way to detect a change.

## 06:08  ·  How can a leaf cause a change?

Suppose you stand at a vertex with two neighbors. You can take the first edge or the second. Now stand at a leaf. You have just one choice. Let's pretend there's a second choice here too.

This extra choice doesn't lead anywhere. It's a placeholder. First allow it. Then take it away. For each leaf, there's exactly one choice that disappears. All real choices stay put.

Picture a slip of paper. It says, I'm at this leaf, and I want the second choice. Keep that slip fixed. Is the choice allowed before the rule changes? Yes. Afterwards? No. This is the disagreement our three pairings can detect.

We'll call that moment the public step. Put the before and after tests on two ways of reconnecting four ends. Let a tour try the third. If we get the wiring right, it will succeed once for each leaf. What's left to prove?

## 07:08  ·  What could go wrong?

Our graph will have to do some bookkeeping. For instance, it must check that a proposed neighbor really points back. What if the answer to a bookkeeping test changes too?

Our detector notices any change. Even a pair of unwanted tours could let the solver avoid every leaf. Knowing that the total is even wouldn't protect us.

Here's the plan. Arrange the bookkeeping so that every change outside the public step comes with a partner. The partners will differ in just one bit. We'll call these steps private.

Later, the ring that stores that bit will physically block the private exit. First we need to see how to organize the choices so the partners exist. Let's work it out on a single edge.

## 07:58  ·  One edge becomes eight short edges

Take two names, zero and one. The first circuit always proposes one. The second always proposes zero. Remove the self proposals, and there's just one edge. Both names are leaves.

We want to describe an edge by naming one end and giving the color of its neighbor. To make room for the colors, stretch our edge into eight steps. Call the upper row the left side, and the lower row the right side.

Watch the upper row. Its colors alternate zero and one. Pick any vertex below. It sees one neighbor of each color. So a single bit tells us which way to go.

Now look in the other direction. The colors below are zero, one, two, zero. Each upper vertex with two neighbors sees different colors. Why did we need that third color?

## 08:51  ·  Why use a third color?

An input edge might be the first suggestion at one end, but the second at the other. We'd like each endpoint to number its own neighbors, using only the two circuits.

Try limiting both rows to colors zero and one. As before, require any two neighbors of a vertex to have different colors. That seems reasonable. But see what else we've just asked for.

Draw an arrow down whenever the two colors agree. Draw it up when they differ. At every internal vertex, one arrow comes in and one goes out. We've given the entire path a consistent direction.

We'd rather avoid having to coordinate directions along a very long path. Instead use the rank at the first end, then its opposite, then color two, then the rank at the other end. In our example, both ranks are zero.

## 09:45  ·  Exactly one loss at each leaf

Read off the choices at the three internal vertices on top. Position two sees zero and one. Four sees one and two. Six sees two and zero. Each has exactly two choices.

In the original graph, a vertex with two neighbors numbers them zero and one. But each leaf has only a first neighbor, numbered zero. That's the missing choice we wanted to expose.

Give every leaf the formal option of choosing color one. We haven't drawn a new edge. We're just allowing a request. Everyone on top now has exactly two options.

Take the formal options away. The middle three lists stay the same. Only the leaves lose a choice. We have our public step. Next we need a unique way to write down each request.

## 10:37  ·  Two records for the same short edge

Take a real choice, so we can follow it in both directions. Stand at position four and ask for color two. Which neighbor does that pick? The vertex below at position five.

Now start at position five. Ask for the upper neighbor of color zero. We're back at four. These two instructions describe the same short edge. We'll use this agreement to join two sequences of tests.

Write each description on its own tape. Give each color a field for a name. Only the field for the vertex's own color gets filled in. All other fields must be zero. That lets us check each bit using a single logic gate.

The circuits that check a record also compute its neighbors. Write down the result of every gate, even if we won't use it later. Why? A single unconstrained bit could give two different tours for the same leaf.

## 11:34  ·  How the two choice bits work

On the right tape, call the first two bits x and y. They're the color request. Both off means color zero. The first bit alone means color one. The second alone means color two. Never turn on both.

Which requests should pass? The flag A tells us whether color one is available. The flag T tells us about color two. Look at position two. Only the first flag is on, so we allow zero zero and one zero.

At position four, both flags are on. Keep the choice of color one. Exchange color zero for color two. Notice which requests change. They differ in just the second bit, y. This is our first example of a private pair.

Back at a leaf, color one is still temporarily available. The public test rejects just that request. It's the pair one zero, with the rest of the right tape blank. The leaf fixes the entire left tape. So there's exactly one loss.

## 12:40  ·  Keep the bits fixed

We still need to organize all the bookkeeping. Remember the slip of paper? This time it specifies every bit on both tapes. Freeze it. We'll use the word write, but what changes is the test we apply to that paper.

Start with a valid left tape and a real request. Require the remaining right bits to be zero. With each write, replace one zero requirement by its correct equation. Check all the earlier equations too, and keep requiring zeros later on.

Do the same thing starting from the right tape. When both tapes are complete, either description singles out the same short edge. So the two tests agree on every assignment. We can run the second sequence backwards without creating a change at the join.

Put this together. Start with a test that always fails. Introduce the choices. Remove the formal option. Complete the other tape. Come back down the other side to a test that always fails. So on any fixed assignment, the answer flips an even number of times.

## 13:52  ·  Why the other changes come in pairs

Look at one write. The destination is the bit w. All the other checks form its guard. Suppose they pass. Before the write, we require zero. Afterwards, we require the product of two earlier bits. If the product is zero, nothing changes.

If the product is one, look at the bottom rows. A zero used to pass and now fails. A one used to fail and now passes. Either way, the answer changes. The direction is different, but the change is there in both rows.

Call the destination the target bit. Its own guard never reads it. Flip just that bit and the change still occurs. The first choice and the color selection have this property too. Each tape bit is the target of exactly one private step.

For our little example, that's three hundred and twenty three private steps and just one public step. The pairing tells us which bit to use when we block a private step. It doesn't block anything yet.

## 14:58  ·  Count the changes on one assignment

Let's follow one particular slip of paper. We've written down a leaf, asked for its temporary option, and filled out every other bit correctly. Leave all of that in place.

The first test rejects everything. The choice step says yes. The selection step still says yes. The public step says no, because our choice was temporary. All the remaining tests keep saying no.

Count the changes. One on the way up, one on the way down. In fact every assignment changes status an even number of times, since the sequence begins and ends with no. Only the downward change here should give a marked tour.

The upward change has a partner. Flip the request bit x. Now we're asking for a real neighbor, and the first step still changes. We must block both of those upward changes. Let's see what a tour can choose.

## 15:58  ·  How a tour chooses one location

Give the graph a hub and a start vertex. Mark the edge between them in gold. A tour uses two edges at each vertex. So a marked tour has room for exactly one more edge at the hub. That's our way of choosing one location.

Take a wire between two locations. Insert two new vertices into it, and join both to the hub. Repeat this for every wire. Each new vertex has degree three. The hub has two neighbors per wire, plus the start. Its degree is odd.

Follow the tour from the start to the hub, then to the new vertex on the left. Can the new vertex on the right also use the hub? No. Both places at the hub are taken. So the right vertex must use both remaining edges.

That forces the middle edge. The left vertex already has two tour edges, so the red link drops out. Look at vertex a. It's lost its wire. We'll call that location the hole. Every other wire stays intact.

## 17:01  ·  How the hole fixes a ring

Place the locations on an even ring. Suppose each location uses its outside attachment. Each needs exactly one ring edge. Choose one edge and the rest are forced to alternate. There are two patterns. We can store a bit this way.

What if a location loses its attachment? It must keep both ring edges. Look at the gold positions. One is the hole. At position zero, the link that enters the ring is missing too.

Between those gaps, every remaining vertex needs exactly one omitted ring edge. These omissions pair off the vertices. So each interval contains an even number of vertices. Starting from zero, the second gap must have an odd number.

Now we can select a position. The hub picks a hole. Alternation forces the nearby edges. But a union of loops still wouldn't be a tour. We have to make the result connected exactly when a test changes.

## 18:07  ·  How to build a test with paths

First, how do we read a bit without disrupting a tour? Give it six contacts. The bit supplies three connections. Here they're set to zero. Add the gray links. Trace the path from contact one to contact six.

Switch the bit to one. Now the path zigzags, but it reaches the same exit and still visits every contact. A test that's switched off can sit in the graph without doing any harm.

To turn a test on, we reconnect pairs. The end labeled zero is our pivot. Pick a pair away from it. Join the pivot to one member and pair off the remaining two ends. That's a single command. Notice the four ends again.

Three reads plus some extra pairs fit into a standard block. That's enough to test a write. Each of the three input bits has two possibilities. For each of the eight triples, follow the paths. Does one path cover the block, or is there a loop left over?

## 19:08  ·  How to avoid a false alarm

Join the blocks end to end. Close the two ends of the line. A single path through every block makes one loop overall. If any block traps a loop, the whole test fails. We can require many conditions at once.

But setting up a test takes many commands. What if the answer changes halfway through the setup? Keep the old test in place while preparing the guard and the main block. If the old test fails, that failure remains visible.

What if the old test passes? We've checked something stronger than the final result of each command list. Whenever we're preparing a passing state, every intermediate state passes too. Now the prepared blocks can take over from the old test.

Make the one reconnection that changes the old condition into the new one. We call this the center command. Install the new test and work backwards to clear the temporary blocks. Only the center could have changed the answer.

## 20:09  ·  A program on a fixed ring

A graph can't literally execute commands. Its edges are fixed. How do we let a tour compare two consecutive states? Here's a small piece of the construction. For four commands, give the ring ten positions. That's two per command, plus two.

The gray wires stay fixed. For the calculation, imagine a green connection from zero to four, and another from one to nine. Pair the remaining sockets consecutively. These green connections are a tracing aid. We won't put those long chords into the graph.

Move the end of the green connection two positions at a time. Following the wires gives the successive program states. The numbers below count loops for one choice of outside connections. Only the state after three commands gives a single loop.

Now use actual ring edges with gaps at zero and five. Trace the loose ends and we get the third pairing for states two and three. Two loops became one, so the gap succeeds. This is the four end rule built into a ring.

## 21:19  ·  Close the private exits

On the main ring, leave the public center free. For each private center, replace its outside wire attachment with a link to a storage ring. Now the hub has no direct way to put its hole at that center.

There's one storage ring per bit. When its entry link is used, the two alternating patterns store the two values. Look at the edge from zero to one. If it's present, read one. Otherwise, read zero.

A single bit might occur in many different tests. One phase of its ring sets all those reads at once. Follow the paths out and you get the same six contact pattern wherever you ask for that bit.

Here's the danger. What if the tour puts its hole inside the storage ring itself? The entry link would drop out. That would open the main ring at precisely the change we tried to block. Why can't this happen?

## 22:16  ·  Why the intermediate steps matter

Imagine the main ring open at a private step. It's testing whether two answers disagree. We proved that flipping the target bit leaves that disagreement unchanged. So the two ends of the storage program give the same result.

Is that enough? Suppose the first state passes, the middle one fails, and the last one passes again. Both ends agree. Yet the hole could choose either change and produce an unwanted tour.

We need a sequence of connections that carries the stored zero to the stored one without changing the answer anywhere. The guard helps us here. It never reads its own target bit.

Apart from the destination in a write, all reads of this bit sit in idle blocks. The surrounding paths run through them either forwards or backwards. Together with the write itself, that's just three small cases to check.

## 23:18  ·  Following one storage change

Remember the little program with four commands? Give it the outside connections for a later read. Start with the first pairing. Make one command at a time. The numbers below count loops. One, one, one, one, one.

An earlier read faces the other way. Use a different command list. Trace from any contact until you're back where you started. At every stage, the path reaches all eight contacts. The loop count stays at one.

Finally, the destination of a write. If there's already a separate loop outside, no reconnection here can help. Otherwise we get the pattern on screen. Once again, every intermediate step gives just one loop.

So the test stays constant as we move through each read in turn. Adjacent states agree. The third pairing always fails, and the hole cannot escape through this ring. There's one bit for which the usual wiring breaks down.

## 24:20  ·  The exception created by the third color

Remember the second color bit, y? The selection step can change in two different settings of the flag A. Try the ordinary write wiring. Look at the red two. A second loop appears. That's just the false alarm we were trying to prevent.

For this one bit, give the storage ring an extra edge. It joins positions nineteen and twenty five. Its ends give up their usual attachments, so both degrees stay three. The base ring still supplies the right signal in both storage states.

But a tour could leave that extra edge out. We have to check both possibilities. Keep the edge, and there are twenty seven possible holes. Omit it, and only three positions work locally. Twenty, twenty two, and twenty four.

Try each of those thirty possibilities against each of the two outside settings. The numbers count connected components. They're always at least two. So none gives a tour. There's just one more issue. How do we supply extra reads of this bit?

## 25:30  ·  What if we read the selector bit many times?

The base ring handles the selection step itself. For each additional read of the bit y, insert the same short section just before the ring closes. Each section adds twenty four positions.

We can check one extension at a time. In either storage state, trace the paths through the new section. They supply the requested bit and restore the connections that the old ring needs. No extra loop appears.

If the hole lies in the old part, those same paths reproduce the old test. We already know it fails. So the only new possibility is a hole inside the section we just added.

There are twelve possible positions for that hole. Checking each one gives two components. This argument works each time we extend the ring. However often we read the bit, no hole in its storage ring can give a tour.

## 26:26  ·  What can the solver return?

Let's take stock. The hole can't be at the start, because the first and last tests both fail. It can't be in storage. On the main ring, only center commands can give a change, and every private center is occupied. That leaves the public center.

All storage rings now have their entry links. Read their first edges. At the public step, the only disappearing choice is a leaf's temporary request. Its left tape tells us which leaf. In our example, read the second square.

Now go the other way. Supply a leaf. It fixes the record, every gate value, and the temporary request. That fixes all the ring patterns. The public change makes the result connected. So each leaf gives exactly one marked tour.

In our example, these are the marked tours for zero and one. We can build the first using just the given name. In general, we never need the other leaf to construct the graph or the supplied tour.

## 27:28  ·  How large is the graph?

Have we secretly listed all the leaves? No. We use the two input circuits to check just one proposed description at a time. The two tapes, including all the gate values, have polynomial length in the input size.

For each tape bit, there's one private step. Add the public step. Each checks at most a linear number of conditions. Each condition uses a bounded amount of wiring. That gives a quadratic bound in the combined tape length.

Polynomial can still be large. For our single edge, the Python implementation uses three hundred and twenty three storage rings. One marked graph has over thirty four million vertices. The separate worked example zooms in on actual edges of that graph.

Join the two halves, and we're past sixty eight million vertices. Only the hubs have degree above three. They're neighbors, and their degrees are equal and odd. The Python checker verified all four tours against this graph.

## 28:33  ·  From any second tour to another leaf

Here's what the Lean theorem guarantees. For every input, we can construct a graph and a supplied tour in polynomial time. For every returned tour with a different edge set, the decoder gives a valid answer in polynomial time.

Let's follow that decoder one last time. The solver hands us a second tour. Cut the two crossing edges, and restore the mark in each half. We've recovered two marked tours.

If both marked tours were the originals, joining them again would give exactly the supplied edge set. At least one must have changed. Its storage rings tell us a leaf. Uniqueness tells us that leaf must be different.

The rotation argument put SMITH in PPA. The reduction from LEAF proves hardness. Together, they give completeness for odd degrees. Our hubs do real work. Can we make every vertex have degree three? Is cubic SMITH complete for PPA? That question remains open.

---

Proof and references in the [article](../paper/smith.pdf). The concrete sizes refer to the [Python implementation](../python/construction.py). The [Lean theorem](../lean/SmithOdd/TwoHubs.lean) quantifies over all answers. Narration synthesized with [Kokoro 82M](https://huggingface.co/hexgrad/Kokoro-82M), voice blend of af_heart and af_kore.
