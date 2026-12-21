"""Generate a self-contained reading score from actual recorded cue metadata."""

from html import escape
import json
import re

from script import D, F, FPS, phrases, scenes, score, title, stem


def marked(group):
    return (
        re.sub(r"\*([^*]+)\*", r"<strong>\1</strong>", escape(group.replace("^","")))
        .replace("[", "<em>")
        .replace("]", "</em>")
    )


def write_score(tim, stamp):
    out = [
        """<!doctype html><html lang=en><meta charset=utf-8>
<meta name=viewport content="width=device-width,initial-scale=1">
<title>"""
        + title
        + """ · Reading score</title>
<style>
body{font:18px/1.5 system-ui,sans-serif;color:#172a41;margin:auto;max-width:64rem;padding:1rem 5vw 8rem;background:#fbfcff}
h1,h2{font-family:Georgia,serif;line-height:1.1} h1{font-size:clamp(2rem,6vw,3.6rem);margin:.4em 0}
h2{border-top:2px solid #365673;padding-top:1em;margin-top:2.4em}h3{font-size:1rem;margin-top:2em;color:#536075}
strong{color:#006456;background:#c9f5e9;border-radius:.25rem;padding:.08rem .15rem}
em{font-style:normal;color:#514389;border-bottom:2px solid #bea3e4}
p{max-width:46em}time,b{color:#546983;font:14px monospace;white-space:nowrap}
article{padding:.6em 0;border-bottom:1px solid #dae4ee} .groups{display:flex;align-items:baseline;flex-wrap:wrap;gap:.35em .6em}
span{border-top:2px solid #99b1cb;border-radius:6px;padding:.3em .45em;background:white}
.player{position:sticky;top:0;z-index:2;background:#fbfcfff5;display:flex;align-items:center;gap:1em;border-bottom:1px solid #99b1cb;padding:.5em 0;font-size:.85em}
audio{flex:1 1 auto;width:0;min-width:130px;height:38px}
h2,article{scroll-margin-top:6rem}
button,.browse{font:inherit;cursor:pointer;color:#105751;background:#e0f2ec;border:none;border-radius:6px;padding:.25rem .65rem}
button:hover,.browse:hover,article.playing button{color:white;background:#136452}
article.playing{background:#eff7ff}
#hint{font-size:.9em;color:#805000}
summary{cursor:pointer;color:#42587c;font-size:.78em;margin-left:5.5rem}
code{overflow-wrap:anywhere;font-size:1rem}a{color:#136452}nav{columns:2;font-size:1rem}nav a{display:block;break-inside:avoid;margin-bottom:.5rem}
@media(max-width:640px){nav{columns:1}time{width:100%}summary{margin:0}}
</style><header id=top><b>SMITH &nbsp; / &nbsp; NARRATION</b><h1>"""
        + title
        + '''</h1>
<p>Each row is one spoken sentence. A top rule groups words read together.
<strong>Highlights</strong> mark intended emphasis and <em>underlines</em> attach a detail to the phrase containing it. A diamond marks a phrasing break. The pause after each sentence is timed separately. Ordinary commas keep their usual role.</p>
<p>Open a row’s phonemes to see the input to the voice model. The phrase groups guide pronunciation. They are editorial choices and do not specify exact pitch or timing.</p></header>
<section class=player><audio id=track controls preload=none src="'''
        + stem
        + """.mp4"></audio>
<label class=browse>Choose local MP4<input id=picker type=file hidden accept="video/mp4"></label></section>
<p id=hint role=status>Use a timestamp to hear one sentence. Keep this file beside """
        + stem
        + """.mp4 or choose the film on your computer.</p><nav>"""
    ]
    for i, scene in enumerate(scenes, 1):
        out.append(f'<a href="#c{i}">{i:02} &nbsp; {escape(scene[0])}</a>')
    out.append("</nav>")
    for i, j, a, _ in tim:
        if not j:
            out.append(
                f'<h2 id=c{i}>{i:02} &nbsp; {escape(scenes[i - 1][0])}</h2><a href="#top">Contents ↑</a>'
            )
        cue, line = scenes[i - 1][j + 1].split("|")
        out.append(f"<h3>{escape(cue)}</h3>")
        meta = json.loads((D / "audio" / f"{i:02}{j}.json").read_text())
        spec = meta["spec"]
        assert spec["score"] == line
        t = a / FPS + (0.34 if j else 0.52)
        for groups, ipa, (n, pause) in zip(
            phrases(line), spec["phrases"], meta["lengths"], strict=True
        ):
            out.append(
                f'<article><div class=groups><time><button type=button aria-label="Play sentence at {stamp(t)}" data-t="{t:.5f}" data-stop="{t + n / 24000:.5f}">▶ {stamp(t)}</button></time>'
            )
            for k, g in enumerate(groups):
                if not k % 2:
                    out.append(f"<span>{marked(g)}</span>")
                elif g == "~":
                    out.append("<b>◆</b>")
            out.append(
                f"</div><details><summary>Phonemes · {n / 24000:.2f} s · {f"{pause / 24000:.2f} s pause" if pause else "diagram transition"}</summary><code>{escape(ipa)}</code></details></article>"
            )
            t += (n + pause) / 24000
    out.append("""<script>
const audio=document.getElementById('track'), hint=document.getElementById('hint');
let current, url, stop=Infinity, tick;
function reset(){
  cancelAnimationFrame(tick);
  current?.classList.remove('playing');
  current=undefined;
  stop=Infinity;
}
function monitor(){
  if(audio.currentTime>=stop){ audio.pause(); reset(); }
  else if(current) tick=requestAnimationFrame(monitor);
}
audio.onpause=reset;
document.getElementById('picker').onchange=event=>{
  const f=event.target.files[0];
  if(!f) return;
  reset();
  if(url) URL.revokeObjectURL(url);
  audio.src=url=URL.createObjectURL(f);
  hint.textContent='Using '+f.name+'. Select any timestamp.';
};
document.addEventListener('click',async event=>{
  const b=event.target.closest('button[data-t]');
  if(!b) return;
  reset();
  current=b.closest('article');
  current.classList.add('playing');
  stop=Number(b.dataset.stop);
  try{
    audio.currentTime=Number(b.dataset.t);
    await audio.play();
    monitor();
  }catch(e){
    reset();
    hint.textContent='Select the matching local MP4 above, then play the sentence again.';
  }
});
</script>""")
    (F / score).write_text("\n".join(out) + "\n</html>\n")
