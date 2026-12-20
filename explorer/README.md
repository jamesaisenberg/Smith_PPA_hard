# Construction explorer

[Open the interactive explorer](https://jamesaisenberg.github.io/Smith_PPA_hard/). The standalone build includes the CSS, JavaScript and example data so it also works offline. The buttons and sliders are keyboard accessible.

The incidence and selector controls use the records from [example.json](../checks/example.json). The ten-position ring uses socket pairs and explicitly traced counts. The storage panel rebuilds each degree-two graph from its retained edges, redirected permanent wires and chosen exterior. It checks degrees and recomputes connected components in JavaScript. The splice paths are schematic. The child phases shown below them are the 323 bits in physical child order.

To edit the page, change [page.html.in](page.html.in), [screen.css](screen.css) or [explore.js](explore.js), then run `python3 build.py` in this directory. Rebuild the data first with `python3 -B ../python/example.py` if the construction changes.

The optional offline browser test uses Node.js with Playwright and Chromium installed. Run `node check.cjs`. If using system Chrome, set `SMITH_CHROME` to the browser executable path. Neither Node.js nor Python is needed to view the generated page.
