# One edge, four tours

[Open the interactive construction](https://jamesaisenberg.github.io/Smith_PPA_hard/explorer/) · [Jump to the ring for y](https://jamesaisenberg.github.io/Smith_PPA_hard/explorer/#y)

The six stages follow the two darts and four incidences, the selector, the shared read, the doubled graph, the public hole and the stored bits. Select a leaf pair, then choose **Full graph** and **Changes from 00**. The pair 01 changes 1,762 edges in the symmetric difference. Choose **Find the y ring** to zoom and **Open the y ring** to see it in isolation. To decode 01, select the second half and bit 2.

Run `python3 -B explorer/build.py` from the repository root. It uses the [Python compiler](../python/README.md) to regenerate [graph.js](graph.js), [edges.csv](edges.csv) and the two lists [00](tour-00.txt) and [01](tour-01.txt). The CSV has one row per undirected edge, followed by flags for tours 00, 01, 10 and 11. Each tour file starts with the first vertex and omits the final return to the start. The first half has labels 0–34,991. Add 34,992 for the other half.

The table starts with Y then X. Visits start at X. The public change is command 62, index 61 counting from zero. Board position 123 becomes position 124 on the physical path. In the first half, the ring for bit 68 occupies positions 17,635–17,748 and connects to marker 84. Its 11 reads consist of one initial read and ten extra reads. The general ring size is 34 + 8k with k extra reads.

Run `python3 -B checks/verify.py` to check the exported graph, degrees, all four spanning cycles, public hole and recovered phases independently of the compiler.
