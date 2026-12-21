# From one edge to a second tour

We follow a single LEAF edge through the compiler and read the answer back from a second tour. At 06:14, follow [the ring for bit 68](https://jamesaisenberg.github.io/Smith_PPA_hard/explorer/#y).

[Explore the construction](https://jamesaisenberg.github.io/Smith_PPA_hard/explorer/) · [Film source and rendering instructions](README.md)

## 00:00  ·  One edge on two names

Let's build a SMITH instance from a single edge. Start with just one bit. There are two names, zero and one. The first proposal circuit always outputs one. The second always outputs zero.

Each name proposes both names. Throw out the self proposals. Zero still proposes one, and one still proposes zero. So there's exactly one undirected edge between them.

Both names have degree one. That makes them both leaves. We're given zero. The only possible answer is one. Let's see how a second tour of a much bigger graph tells us that.

We'll follow the edge through the calculation, locate its two leaf tapes, then zoom all the way down to a single ring. Watch the numbers. Vertices of the graph start at zero, and we'll give the positions in the first half.

## 00:56  ·  Two darts and four incidences

Imagine drawing an arrow along the edge, first one way, then the other. Those are our two darts. Dart zero one starts at zero. Dart one zero starts at one. Each dart belongs both to its starting vertex and to the edge.

Read the chain from left to right. Vertex zero, dart zero one, the edge, dart one zero, and vertex one. Each link is an incidence. That's four in all. The vertices get left color zero. The edge gets left color one.

What color does each dart get? Dart zero one starts at the smaller end, and it's the only dart leaving that end. Both bits of its color are zero. Dart one zero starts at the larger end. Its high bit is one, so its color is two.

Write the low bit first. Color zero becomes zero zero. Color two becomes zero one. That leaves code one zero unused by either dart. We'll give that code to the fictitious option at each leaf.

## 02:02  ·  Options and the two pairings

Start at vertex zero. Its one real dart has color zero. Add the fictitious option, of color one. So the first flag is on and the second is off. The two codes are zero zero and one zero.

Now move to the edge. It sees both darts. Their colors are zero and two, so only the second flag is on. The edge offers zero zero and zero one. Both options are real. Both survive the deletion.

Finally, vertex one has a real dart of color two. Add the fictitious option of color one. Both flags are on. This time we have one zero and zero one. At each leaf, erase the option with code one zero.

Now regroup the survivors by dart. Dart zero one pairs vertex zero with the edge. Dart one zero pairs the edge with vertex one. In either pair, the left color tells the two apart, zero for the vertex and one for the edge.

## 03:05  ·  The tape and the flag bits

The original names used one bit. For the new objects, we need two. Repeat a bit to name a vertex. Zero zero names vertex zero. One one names vertex one. Zero one names the edge. With the gates included, our compiler uses a tape of one hundred twenty seven bits.

On the left, the first bit is the color. Then come two fields for the name. For a vertex, the color is zero. The first field holds the name and the second is blank. At the public step, the name fields on the right are still blank too.

Find bits sixty five through sixty eight. The first two are the flags, A and T. Next come the two bits of the code, x and y. These are the four inputs to the color block, in order. Remember the last one, y. We'll find its ring in the graph.

Compare the two leaf tapes. The flags for vertex zero read one zero. For vertex one, they read one one. On both tapes the code is one zero. That's the fictitious choice we're about to delete.

## 04:13  ·  The public hole

The public step is command sixty two, counting from one. Each command takes two positions on the path. So double sixty two. Position one hundred twenty four is where the hole has to go.

Which tapes change the answer at that position? The left record and its gates must be correct, and all the forward targets must be zero. Now the deletion picks out our two leaf tapes. Each gives one marked tour.

With leaf zero, we can calculate the tape directly and build the marked tour we already know. The tape for leaf one gives us the other marked tour. That's the one we want to recover.

Could another position work? All other changes happen at markers, where the wire has been replaced by a link to a ring. And if we try to put the hole inside that ring, we get several circuits. A tour needs just one.

## 05:10  ·  Counting the marked graph

How large is this graph? In this particular run, the compiler makes five hundred eight variable reads. The schedule contains five thousand one hundred ninety commands. Even with one input bit, each of the tests needs its own wiring.

The root path runs from zero through ten thousand three hundred eighty two. The rings come next. Count the path and all the rings together. That's seventeen thousand seven hundred forty nine positions.

We have seventeen thousand two hundred forty two free wire ends. Each gets a middle vertex connected to the hub. Add the edge from the hub to the start, and the degree goes up by one, to seventeen thousand two hundred forty three.

Add the positions, the wire vertices, and the hub itself. That gives us thirty four thousand nine hundred ninety two vertices in one half. Only the hub has degree greater than three. The marked edge connects it to the start.

## 06:14  ·  Zooming into the y ring

Here's the full graph, with both halves in view. Find the gold arc on the left half. Let's follow it in. These are the positions for bit sixty eight, the bit we called y. They run from seventeen thousand six hundred thirty five through seventeen thousand seven hundred forty eight. Spread them out into a circle. You're looking at one hundred fourteen positions on a single ring.

Start at the top of the circle. That's local position zero. Its link goes back to the marker at position eighty four on the path. This is the private center of the color block. It's well before the public site at one hundred twenty four.

How does this ring see the flag for color one? Four terminals reach into the choice block. They split its first signal at contacts two and four. A passive ring repairs both cuts. An active ring sees the flag through those same connections.

Why does the ring need so many positions? We read y eleven times. One read is in the color block itself. That leaves ten extra reads, each costing eight positions. Add eighty to the original thirty four. There's our hundred and fourteen.

## 07:30  ·  Reading a leaf back

Now imagine someone gives us a marked tour. How do we read the tape? On each ring, look at the edge from zero to one. If the tour uses it, write one. If the edge is missing, write zero. That's one bit per ring.

We only need one of those bits to recover the answer. Count from one on the tape. Bit one is the left color. Bit two starts the first name field. For a vertex, that's the bit we're after.

On the tape for vertex zero, the first name field reads zero zero. The highlighted edge is missing. Bit two is zero, so we've recovered the known leaf.

Switch to the tape for vertex one. The field reads one one, and the highlighted edge is present. Now bit two gives us leaf one. A single edge tells these two marked tours apart.

## 08:24  ·  Two halves and a second tour

Now splice two copies of the marked graph. Join the two hubs, and join the two starts. The result has sixty nine thousand nine hundred eighty four vertices. Counting the edges gives one hundred twenty two thousand two hundred sixteen. Each hub still has degree seventeen thousand two hundred forty three.

Every tour has to cross between the two halves and come back. It uses both new edges. So it splits into two marked tours. For the supplied tour, use the known leaf twice. That's the pair zero zero.

Here's a different tour. Keep the first half fixed. Switch the second half to leaf one. Watch the edges that change. Coral marks the ones we've removed. Mint marks the ones we've added. This tour represents the pair zero one.

Each half has two choices. So we get four tours — zero zero, zero one, one zero, and one one. Set aside the supplied tour. In every remaining pair, at least one half tells us the answer — leaf one.

## 09:32  ·  The whole path in one view

Let's run the whole example once more. One edge becomes two darts and four incidences. Each leaf gets a fictitious option. The public step deletes those two options, one for each leaf.

The tape has one hundred twenty seven bits, and each bit gets a ring. Every private change is hidden inside the rings. The only working hole on the root path is position one hundred twenty four.

There are exactly two marked tours, one for each leaf. Doubling turns them into four tours. One of them is the supplied tour.

Take any of the other three tours. Look at ring two in the half that changed. Its edge from zero to one is present. So the bit we read is one. We started at leaf zero, and we've found leaf one.

---

Proof and references in the [article](../paper/smith.pdf). The concrete sizes refer to the [Python implementation](../python/compact_graph.py). The [Lean guide](../guide/smith-statement.pdf) explains which steps are formalized. Narration synthesized with [Kokoro 82M](https://huggingface.co/hexgrad/Kokoro-82M), voice blend of af_heart and af_kore.
