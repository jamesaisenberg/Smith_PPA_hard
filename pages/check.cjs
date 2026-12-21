// Run with Playwright and a Chromium build that supports H.264/AAC.
const {chromium} = require('playwright');
const assert = require('node:assert/strict');
const base = process.argv[2] || 'https://jamesaisenberg.github.io/Smith_PPA_hard/';
(async () => {
  const browser = await chromium.launch({executablePath:process.env.SMITH_CHROME, headless:true,
    args:['--disable-gpu','--disable-background-networking','--disable-dev-shm-usage']});
  try {
    const page = await browser.newPage({viewport:{width:1360, height:900}});
    const errors=[];
    page.on('pageerror',e=>errors.push(e.message));
    page.on('response',r=>{if(r.status()>=400 && !r.url().endsWith('favicon.ico')) errors.push([r.url(),r.status()])});
    page.setDefaultTimeout(25000);
    async function open(path) {
      const result = await page.goto(base+path,{waitUntil:'domcontentloaded'});
      if (result) assert.equal(result.status(),200,path);
    }
    async function fit(){
      assert(await page.evaluate(()=>document.documentElement.scrollWidth<=innerWidth+1), page.url());
    }
    await open('');
    await fit();
    if(process.env.SMITH_PREVIEW) await page.screenshot({path:process.env.SMITH_PREVIEW+'home.png',fullPage:true});
    for (const [panel,tag,n,dur,score,lines] of [
      ['film','proof',28,1958,'Speech',561],
      ['worked-example','example',10,623,'Worked-example-speech',188]
    ]) {
      const el = page.locator('#'+panel);
      assert.equal(await el.locator('ol a').count(),n);
      await el.locator('summary').click();
      const ch = page.locator('#'+tag+'-'+(tag==='proof'?5:7));
      const t = Number(await ch.getAttribute('data-start'));
      await ch.click();
      await page.waitForFunction(([id,t,dur])=>{
        const v=document.querySelector('#'+id+' video');
        v.textTracks[0].mode='hidden';
        return Math.abs(v.duration-dur)<1 && v.currentTime>=t && !v.paused &&
          v.readyState>=2 && v.textTracks[0].cues?.length>50;
      }, [panel,t,dur]);
      await el.locator('video').evaluate(v=>v.pause());
      await el.locator('summary').click();
      console.log('Played',tag,'chapter at',t,'with captions.');
    }
    await page.setViewportSize({width:375,height:812});
    await fit();
    if(process.env.SMITH_PREVIEW) await page.screenshot({path:process.env.SMITH_PREVIEW+'mobile.png',fullPage:true});
    for (const [file,n] of [['Speech',561],['Worked-example-speech',188]]){
      await open('film/'+file+'.html');
      assert.equal(await page.locator('button[data-t]').count(),n);
      await page.locator('button[data-t]').first().click();
      await page.waitForFunction(()=>document.querySelector('audio').currentTime>.6&&!document.querySelector('audio').paused);
    }
    await open('explorer/');
    assert.equal(await page.locator('#tabs button').count(),6);
    for(let i=0;i<6;i++){
      await page.locator('#tabs button').nth(i).click();
      await fit();
      assert.equal(await page.locator('#step').innerText(),'Step '+(i+1)+' of 6');
      if(i===1) await page.locator('#options button').first().click();
    }
    assert.equal(await page.locator('#bits button').count(),127);
    await page.setViewportSize({width:1360,height:900});
    for(const v of [1,2,4,8]){
      await page.locator('#tour').selectOption(String(v));
      const detail = await page.locator('#detail').innerText();
      assert(detail.includes(v===1?'supplied pair':v===2?'leaf 1 in the second':'leaf 1 in the first'),detail);
    }
    await page.locator('#tour').selectOption('2');
    await page.locator('#tabs button').nth(3).click();
    const click = name => page.getByRole('button',{name,exact:true}).click();
    await click('Changes from 00');
    assert.match(await page.locator('#legend').innerText(),/1,762/);
    await click('Zoom +');
    await click('Reset');
    await click('Find the y ring');
    assert.match(await page.locator('#status').innerText(),/17,635–17,748 · marker 84/);
    await click('Open the y ring');
    assert.match(await page.locator('#detail').innerText(),/Bit 68 spans vertices 17635–17748/);
    if(process.env.SMITH_PREVIEW) await page.screenshot({path:process.env.SMITH_PREVIEW+'ring.png'});
    await open('#worked-example-2');
    await page.waitForURL('**/earlier/#worked-example-2');
    assert.match(await page.locator('body').innerText(),/Earlier construction/);
    await open('explorer/#y');
    assert.match(await page.locator('#detail').innerText(),/Bit 68/);
    assert.deepEqual(errors,[]);
    console.log('Both players, six stages, four tours, ring zoom, archive links and responsive layouts passed.');
  } finally {
    await browser.close();
  }
})().catch(e=>{console.error(e);process.exitCode=1;});
