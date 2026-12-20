# Inside the full SMITH graph

The full graph and the two tour files come from the [same one-bit instance](../python/one-edge.json). See the [reproduction guide](atlas/README.md).

[Explore the construction](https://jamesaisenberg.github.io/Smith_PPA_hard/) · [Film source and rendering instructions](README.md)

## 00:00  ·  One edge becomes 68 million vertices

Remember the input with just one edge? This is the whole graph that the Python construction produces. We drew every edge. Where thousands land on the same pixel, brightness and color show the overlapping layers.

Find the two gold lines in the middle. The upper line joins the hubs. The lower line joins the starts. Those are the only edges between the two halves. Any tour must use both.

Look at the blue fan spreading out from the hub. Every blue spoke joins the hub to one of the new vertices on a wire. A tour uses just one of those spokes. It uses its other place to cross to the second hub.

Here's another way to see every edge. Both axes list the vertices in numerical order. An edge lights up two mirror positions. Each large square is one half. The two crossings are tiny. We've circled their locations.

## 00:58  ·  Where the vertices go

Let's separate the layers of one half. The thin gold rim is the main ring. The little green circles are storage rings. The blue band holds pairs of vertices inserted along wires. Their connections to the hub make the fan.

Why so many rings for one input bit? We're checking descriptions of an edge. The two records take twenty nine bits. We also keep the results of two hundred and ninety one logic gates, plus three control bits. That's three hundred and twenty three bits in all.

Every bit has one private step. Add the public step. At a typical step, we check many of the other bits again. Doing that across the whole tape gives a roughly quadratic cost. Here the program uses over two hundred thousand small blocks.

Here's where the size comes from. Out of nearly six million commands, about ten thousand handle the main condition. Almost all the work checks the surrounding conditions and changes them safely. The main ring needs two positions per command, plus two.

## 02:05  ·  Find the public change

Let's locate the public change. We're moving toward position eighty four thousand, one hundred and forty one. The marker follows that exact location. The surrounding ring has almost twelve million vertices, so even here we're seeing many positions together.

Straighten a few positions on either side of the marker. Now each box is an individual vertex. Follow the gold location. A tour uses both ring edges here. That leaves no room for the wire attachment shown in red.

Where does the rest of that wire go? The two blue vertices are its inserted pair. Instead of going back to the gold location, the first one connects to the hub. The other one continues all the way to a storage ring.

In the intermediate graph, the hub goes to the start. In the final graph, that edge is gone. Follow the hub across to the other hub. This is how the same local choice survives when we join the halves.

## 03:08  ·  Read the answer inside ring 2

Now find the answer inside a second tour. Zoom into the right half. Near the center, we've outlined storage ring number two. Each green circle is a whole ring. This particular one has over twenty thousand vertices.

Find the first vertex and straighten the beginning of the ring. We're using the labels in the final graph. Compared with the left half, each label has increased by exactly the size of one half.

Here are the edges used by the supplied tour. Look between the first two vertices. There's an edge in the graph, but our tour doesn't take it. The alternating pattern tells us the second bit is zero.

Now switch to the other tour. Watch the first edge light up. The second bit has become one. That's the first bit of the original name, and the only one we need for this input. We've recovered leaf one.

## 04:04  ·  How does the size grow?

Let's zoom out again. We compared the two actual tours. Only twenty four storage rings change phase, all on the right. The name changes, and the results of several logic gates change with it. One ring was enough to read the answer.

To measure growth, keep the two constant proposals. Add leading zeros to the names. That gives more possible names, but all the new ones are isolated. These counts come from the program layout. We only drew the full graph for the first row.

Compare the graph size with the square of the tape length. Their ratio stays close to six hundred and fifty in this family. Doubling the tape length would roughly quadruple the output. The exact factor depends on the circuits.

These numbers measure our way of building the graph. They don't say that every reduction needs this much space. Remember the eight vertex shortcut? For a particular input, knowing both leaves makes things easy. The general construction works before we know the other leaf.

---

Proof and references in the [article](../paper/smith.pdf). The concrete sizes refer to the [Python implementation](../python/construction.py). The [Lean theorem](../lean/SmithOdd/TwoHubs.lean) quantifies over all answers. Narration synthesized with [Kokoro 82M](https://huggingface.co/hexgrad/Kokoro-82M), voice blend of af_heart and af_kore.
