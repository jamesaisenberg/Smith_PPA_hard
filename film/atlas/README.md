# Inside the full SMITH graph

The [one-bit LEAF input](../../python/one-edge.json) gives the single undirected edge between 0 and 1. The [worked example](../Worked-example.md) first uses a shortcut that relies on knowing both leaves. This page follows the general construction used in the [full-graph film](../Full-graph.md). It must force *every* second tour to reveal an answer, even on inputs where the other leaf is unknown.

## How to read the graph

Open the generated `Explore.html` locally in a current desktop browser. Both pictures and the wire index are embedded. No server is needed. The circular layout shows the main ring in gold, storage rings in green, and the fan of hub edges in blue. The mirror symmetry uses the two identical halves of the graph. The two horizontal edges are the only way between them. A Hamiltonian cycle meets this cut a positive even number of times, so it uses both edges.

The drawing accumulates **all 119,080,180 undirected edges**. Many land on the same pixels. Coincident projected segments are drawn with their multiplicity and brightness is compressed separately by layer. Drawn intersections carry no graph meaning. The matrix view instead bins vertex labels on both axes and records each edge in both orientations. Its 4,096 by 4,096 cells sum to 238,160,360.

A guided zoom locates a region on the density map. The inspector uses exact integer labels, the stored wire permutation and the two completed tapes. Follow a neighbor to move to that vertex, enter any label, jump to a storage ring, or move to the corresponding vertex in the opposite half. At a hub the range gives every neighbor and the diagram shows the two incident edges used by the tours.

| Stop | What to look for |
|---|---|
| Two crossings | The hubs are 17,011,825 and 51,034,827. The starts are 11,990,162 and 46,013,164. |
| Public position | Both ring edges at 84,141 are used. The edge to 17,122,358 is skipped. |
| Wire detour | The hub reaches 17,122,358. Its mate 17,122,359 leads to 13,785,330 in storage ring 121. |
| Read leaf 1 | Ring 2 begins at 12,066,341 on the left and 46,089,343 on the right. Only the second tour uses the edge from 46,089,343 to 46,089,344. This bit is the original name. |
| Selector chord | The chord joins offsets 19 and 25 on the ring for bit 122. It is used by both tours. |
| 24 changed rings | Switching from 00 to 01 changes phase on 24 right-hand rings. Their lengths sum to 396,408, the size of the symmetric difference of the two edge sets. |

## Why one edge produces 68 million vertices

The circuits are constant, but the reduction checks proposed records and intermediate gate values on *arbitrary* assignments. A partially filled or inconsistent assignment must never create a spurious solution. In particular, before each write, the construction rechecks the equations for earlier positions and checks that later positions are still zero. It also has to change between sets of checks without accidentally introducing another solution.

The two records contain 11 and 18 bits. The two lookup circuits contribute 106 and 185 gate values. With three more bits for A, T and their product, the tape length is **p = 29 + 291 + 3 = 323**. The program has a private event for each bit and one public event.

| Stage in one half | Count | How it arises |
|---|---:|---|
| Guard conditions | 100,736 | All 324 event lists combined |
| Blocks | 202,122 | Guards, boundary checks, main operations and the selector layout |
| Read positions | 604,307 | Nonconstant inputs used by blocks, counted with multiplicity |
| Commands | 5,995,080 | 2,990,120 for guards, 2,994,618 for boundaries and 10,342 for main operations |
| Main ring vertices | 11,990,162 | Two per command plus two |
| Storage ring vertices | 5,021,662 | The 323 rings together |
| Inserted wire vertices | 17,011,176 | Two per expanded wire |
| Start and hub | 2 | One of each |
| **Total vertices per half** | **34,023,002** | Sum of the last four vertex counts |

Doubling and joining the two halves gives **68,046,004 vertices**. Every vertex except the two hubs has degree three. Each hub has degree 17,011,177. Summing these degrees and dividing by two gives **119,080,180 edges**. None of these counts is a lower bound for other reductions.

## Scaling with the input

Let n be the length of a LEAF name and g the combined number of bounded-fan-in gates in the two proposal circuits after translation to signed AND gates. For the direct [lookup implementation](../../python/records.py) the two record widths are 1 + 2d and 3 + 3d, where d = 2n + 3. If the two lookup gate counts sum to h, then **p = 10n + 22 + h**. Each lookup uses only a constant number of proposal evaluations and a constant number of comparisons and field operations on O(n) bits. Thus h = O(n + g), even before sharing repeated expressions. This construction never lists the 2ⁿ possible names. The bound concerns circuit input with width counted explicitly. Gate sharing, constant folding and the normalized fixed-instance branch all affect concrete sizes.

For this particular program layout the number of vertices and edges is **Θ(p²)**. The upper bound follows because there are p + 1 events with O(p) conditions each. Each condition needs a bounded number of reads and commands. The storage rings have size linear in their read counts, and wiring and doubling preserve this bound.

For the matching lower bound on this layout, let f and b be the lengths of the forward and backward write lists F and G. We have f + b = p − 3. Each forward write checks the other f − 1 positions, and each backward write checks the other b − 1. The resulting guard lists alone contain at least

    f(f − 1) + b(b − 1) ≥ (p − 3)²/2 − (p − 3)

entries. Every such occurrence costs at least one command in this compiler. Here f = 201 and b = 119, giving 54,242 checks before the common conditions are counted. See the two lists and the function named `writes` in [records.py](../../python/records.py) and the block visits in [construction.py](../../python/construction.py).

Consequently the graph has **O((n + g)²)** vertices and edges. A binary edge list with consecutive labels uses O(p² log(p + 1)) bits. Different circuit descriptions of the same LEAF graph can have different costs. The [article](../../paper/smith.pdf) and formal development allow other lookup implementations, so the numerical constants here belong to this Python implementation.

| n | p | Commands | Vertices | Vertices / p² |
|---:|---:|---:|---:|---:|
| 1 | 323 | 5,995,080 | 68,046,004 | 652.2 |
| 2 | 555 | 17,822,588 | 201,722,292 | 654.9 |
| 3 | 724 | 30,328,160 | 343,092,744 | 654.5 |
| 4 | 893 | 46,137,204 | 521,772,380 | 654.3 |
| 6 | 1,231 | 87,665,708 | 991,059,204 | 654.0 |
| 8 | 1,569 | 142,408,100 | 1,609,582,764 | 653.8 |

The table keeps the two constant proposals, adding leading zeros to the names. Every additional name is isolated. [count.py](count.py) counts the compiler layout, including the special boundary and selector cases. Only the first row was expanded into graph files. The ratio near 650 is specific to these examples.

## Reproduce the files

Run from this directory on a little-endian machine with Python, NumPy, Pillow, a C++17 compiler, zlib development headers and gzip. Keep Python and C++ assertions enabled. The C++ tools and guided positions are specific to this example. Use a new output directory for a changed build. The exporter reuses existing complete gzip files. The commands run sequentially and need roughly 1.2 GiB on disk for graph data and intermediate images.

~~~sh
src="$PWD"
data="$PWD/../build-atlas/data"
mkdir -p "$data"
python3 export.py "$data"
python3 count.py "$data/scaling.json"
g++ -O3 -std=c++17 check.cpp -lz -o "$data/validate"
g++ -O3 -std=c++17 draw_all.cpp -o "$data/project"
(
    set -e
    cd "$data"
    ./validate matrix
    ./validate given.txt.gz
    ./validate alternative.txt.gz
    sha256sum alternative.txt.gz given.txt.gz graph.txt.gz > SHA256SUMS
    python3 "$src/map.py" "$data/project"
)
python3 build.py "$data"
~~~

[export.py](export.py) uses the packed Python compiler. In graph.txt.gz the first line gives the numbers of vertices and edges. The following lines list the two endpoints of each edge, smaller first, in lexicographic order. Labels begin at zero. In given.txt.gz and alternative.txt.gz the first line gives the number of vertices, followed by one label per line in cyclic order. Join the last label to the first. Use a streaming reader for these files.

[check.cpp](check.cpp) reads the serialized graph, verifies ordering and degrees, and builds the matrix. For each tour it verifies coverage, all edges including closure, both crossings and the deciding bit. [draw_all.cpp](draw_all.cpp) and [map.py](map.py) generate the pictures. [build.py](build.py) embeds the two images and compressed wire index in the [viewer](view.html.in). To render the film, return to the [film instructions](../README.md) with SMITH_FILM set to atlas and SMITH_DATA set to the absolute data directory.
