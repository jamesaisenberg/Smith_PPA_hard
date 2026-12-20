// Exercise the published site or a local build served over HTTP.
const {chromium} = require('playwright');
const assert = require('node:assert/strict');
const base = process.argv[2] || 'https://jamesaisenberg.github.io/Smith_PPA_hard/';
const films = [
  ['film', 29, 517, 1780.333, 9],
  ['worked-example', 9, 127, 442.708, 6],
  ['full-graph', 5, 95, 309.25, 4],
];
(async () => {
  const browser=await chromium.launch({executablePath:process.env.SMITH_CHROME,headless:true,
    args:['--disable-gpu','--disable-background-networking','--disable-dev-shm-usage']});
  try {
    const page=await browser.newPage();
    const errors=[];
    page.on('pageerror',e=>errors.push(e.message));
    page.on('response',r=>{if(r.status()>=400 && !r.url().endsWith('favicon.ico'))errors.push([r.url(),r.status()])});
    page.setDefaultTimeout(30000);
    const start=await page.goto(base,{waitUntil:'domcontentloaded'});
    assert.equal(start.status(),200);
    assert.equal(await page.locator('#paper').getAttribute('href'),'smith.pdf');
    const repository=page.getByRole('link',{name:'GitHub repository'});
    assert.equal(await repository.getAttribute('href'),'https://github.com/jamesaisenberg/Smith_PPA_hard');
    assert((await page.innerText('footer')).includes('ODD-DEGREE SMITH IS PPA-COMPLETE'));
    const pdf=await page.request.get(new URL('smith.pdf',base).href);
    assert.equal(pdf.status(),200);
    assert((await pdf.body()).subarray(0,5).equals(Buffer.from('%PDF-')));
    for (const width of [1360,390,320]){
      await page.setViewportSize({width,height:width>800?920:830});
      await page.click('#exploreNav');
      assert(await repository.isVisible());
      assert(await repository.evaluate(a=>a.getBoundingClientRect().right<=innerWidth));
      for (const [i,n] of [9,12,6,25,27,2].entries()){
        await page.click('[data-key="step"][data-v="'+i+'"]');
        assert.equal(await page.locator('#where a').getAttribute('href'),'#film-'+n);
        assert(await page.evaluate(()=>document.documentElement.scrollWidth<=innerWidth+1),'Explorer overflow '+width);
      }
      await page.click('#reset');
      if(process.env.PREVIEW_DIR)await page.screenshot({path:process.env.PREVIEW_DIR+'/explorer-'+width+'.png'});
      await page.click('#filmNav');
      for(const [id,n] of films){
        await page.click('[data-film="'+id+'"]');
        assert.equal(await page.locator('.cut:visible [data-chapter]').count(),n);
        assert(await page.evaluate(()=>document.documentElement.scrollWidth<=innerWidth+1),'Film overflow '+width+' '+id);
        if(process.env.PREVIEW_DIR)await page.screenshot({path:process.env.PREVIEW_DIR+'/'+id+'-'+width+'.png'});
      }
    }
    await page.setViewportSize({width:1280,height:880});
    await page.click('#exploreNav');
    await page.click('#where a');
    for (const [id,n,cues,duration,jump] of films){
      if(id!=='film'){
        await page.click('[data-film="'+id+'"]');
        await page.click('#cut-'+id+' [data-chapter="'+jump+'"]');
      }
      const video=page.locator('.cut:visible video');
      await video.evaluate(v=>v.textTracks[0].mode='showing');
      await page.waitForFunction(([jump,cues])=>{
        const cut=document.querySelector('.cut:not([hidden])');
        const v=cut.querySelector('video');
        const seek=Number(cut.querySelector('[data-chapter="'+jump+'"]').dataset.time);
        return !v.seeking && !v.paused && v.readyState>=2 && Math.abs(v.currentTime-seek)<15 &&
               v.textTracks[0].cues?.length===cues;
      },[jump,cues]);
      const actual=await video.evaluate(v=>[v.duration,v.videoWidth,v.videoHeight,v.textTracks[0].cues.length]);
      assert(Math.abs(actual[0]-duration)<.05);
      assert.deepEqual(actual.slice(1),[1920,1080,cues]);
      console.log(id,n,'chapters',actual);
      await page.click('#cut-'+id+' [data-chapter="'+n+'"]');
      await page.waitForFunction(n=>{
        const c=document.querySelector('.cut:not([hidden])'),v=c.querySelector('video');
        return !v.seeking && v.readyState>=2 && v.currentTime>=Number(c.querySelector('[data-chapter="'+n+'"]').dataset.time)-.01;
      },n);
      assert.equal(await page.locator('video').evaluateAll(vs=>vs.filter(v=>!v.paused).length),1);
    }
    await page.click('#try');
    assert(await page.isVisible('#explore'));
    assert(await page.locator('video').evaluateAll(vs=>vs.every(v=>v.paused)));
    await page.goto(base+'#full-graph-4');
    await page.reload({waitUntil:'domcontentloaded'});
    assert(await page.isVisible('#cut-full-graph'));
    await page.waitForFunction(()=>Math.abs(document.querySelector('#cut-full-graph video').currentTime-188)<2);
    await page.click('.switch a[href="graph.html"]');
    await page.waitForFunction(()=>document.querySelector('#progress')?.textContent.includes('ready'));
    await page.getByRole('button',{name:'Read leaf 1'}).click();
    assert.equal(await page.innerText('#id'),'46,089,343');
    assert((await page.innerText('#links')).includes('46,089,344'));
    assert.deepEqual(errors,[]);
    console.log('Verified paper, explorer, 3 films, captions, navigation, deep links and full graph.');
  } finally {await browser.close()}
})().catch(e=>{console.error(e);process.exitCode=1});
