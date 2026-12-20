# From one edge to a second tour

First we solve a one-bit case directly on eight vertices. Then we follow the same input through the general construction.

[Explore the construction](https://jamesaisenberg.github.io/Smith_PPA_hard/) · [Film source and rendering instructions](README.md)

## 00:00  ·  One edge, two leaves

Let's turn a problem about leaves into a problem about tours. We'll use the smallest interesting input. The only names are zero and one.

Ask either name for its neighbors. The first circuit always suggests one. The second always suggests zero. Cross out every suggestion that points back to the name we asked.

Zero proposes one, and one proposes zero. That gives us a single edge. Each end has exactly one neighbor. Both ends are leaves.

We're given zero. Of course we can see the other leaf. Our goal is to see how a graph can encode the answer. We'll do it twice, first by hand, then with the full construction.

## 00:45  ·  A shortcut for this input alone

Start with four vertices. Join every pair. Each vertex now has three neighbors. For the moment, require the tour to use the gold edge from the hub to the start.

Imagine lifting out that edge. We must walk from the hub to the start and visit both remaining vertices. Let's give leaf zero the route that visits the top vertex first.

For leaf one, visit the bottom vertex first. We still use the middle edge, but the two diagonal edges are new. These are different tours even when we ignore direction.

Have we missed a route? There are only two orders for the two middle vertices. Closing each path with the gold edge gives exactly two marked tours. One for each leaf.

## 01:33  ·  An eight-vertex SMITH instance

SMITH lets the solver use any tour. How can we force the gold edge? Put two identical graphs side by side. Watch the two gold edges.

Remove both gold edges. Now join the two hubs, and join the two starts. Each of those vertices lost one edge and gained one edge. All eight degrees are still three.

A tour must reach the other side, then come back. There are only two ways across, so it uses both. That leaves a path from hub to start in each half.

Choose the route for zero on both sides. Follow the gold line through all eight vertices and back to the beginning. This is the tour we give the solver.

## 02:18  ·  Read a second tour

Suppose the solver switches just the right half. Watch the two new diagonals light up. Starting at the right hub, we now visit the bottom vertex first.

That route means one. Back in the input graph, one has just one neighbor. It really is a leaf, different from the zero we supplied.

What if the solver chooses differently? Here are all four tours. In every alternative to zero zero, at least one half takes the route for one. We can use either changed half.

There's a catch. We assigned routes by hand because we could see both leaves. In a large input, finding a second leaf is the whole problem. How can we build the routes before we know the answer?

## 03:05  ·  Now run the general construction

Let's feed the same two circuits into the general construction. From now on we'll use the actual data from the Python program. We'll zoom in on small regions and label the parts we leave out.

Insert seven vertices into our edge. Label the positions from zero to eight. The original name one now sits at position eight. The positions in between each have two neighbors.

From each even position, look at the colors on the neighboring odd positions. The middle three see two distinct colors apiece. The two ends see just one color, zero.

We want a test that singles out the leaves. Give each endpoint a temporary second choice, color one. Now take those temporary choices away. Only the two endpoints lose a choice.

## 03:56  ·  Freeze one candidate

Follow the right endpoint. Its name is one. Here is the actual record the program builds. Look at the second square. That single bit holds the original name.

The program fills in the results of its logic gates. That gives us the left tape. On the right tape, set just the first bit. This selects color one, our temporary choice.

Freeze all those bits. Before we remove the temporary choice, is this candidate allowed? Yes. After we remove it, is the very same candidate allowed? No. That's the change we want to detect.

Run the same check on the other endpoint. Its second bit is zero, but its temporary choice disappears too. A real choice, like color two at position four, still passes. How does a tour see the difference?

## 04:49  ·  A change becomes a route

Imagine cutting out two little pieces of a tour. The rest consists of two paths. Leave those gray paths alone. We'll reconnect their four ends in three different ways.

On the left, the first connection joins the paths into one loop. On the right, the second closes them separately. One loop means the test passes. Two means it fails.

Now try the third pairing. Follow the bright line. It visits all four ends in one circuit. The crossing in the middle is just a crossing. There's no vertex there.

This is how the program turns a change into a connected route. Of the three pairings, exactly one repeats the outside pairing. If there's already a separate loop outside, all three fail. Either way, the third detects disagreement.

## 05:41  ·  Inside the graph the program built

Let's locate that second bit in the output. The program gives each bit its own ring. Here are the first three vertices of ring number two. The dots stand for the rest of this ring.

For name zero, the first edge is absent from the tour. For name one, the first edge is present. This is a real edge we can look up in the returned tour.

The program puts the comparison we just saw at the highlighted position on a much larger ring. Storage rings block the other changes. The proof film explains why. What does the successful connection look like up close?

Here are the actual vertex numbers. The tour drops the red link, keeps both ring edges at the highlighted vertex, and turns through the hub instead. The gold edge from hub to start is our mark.

## 06:32  ·  Cut, join, and decode

Zoom back out. Each long arc here represents a path through millions of vertices. For the two leaves, we get exactly two marked tours. We can build the gold one from the given name alone.

Use the same cut and join as in the eight vertex example. Each half now has over thirty four million vertices. We supply the tour for zero in each half.

Suppose the answer is zero one. Zoom into the right half and look up the first edge of ring two. It's there. That tells us the right half encodes one.

The Python checker verified all four tours against the generated graph. Every alternative to zero zero gives the same answer. From an edge in a second tour, we've recovered the other leaf.

---

Proof and references in the [article](../paper/smith.pdf). The concrete sizes refer to the [Python implementation](../python/construction.py). The [Lean theorem](../lean/SmithOdd/TwoHubs.lean) quantifies over all answers. Narration synthesized with [Kokoro 82M](https://huggingface.co/hexgrad/Kokoro-82M), voice blend of af_heart and af_kore.
