// Optional live browser check. Run with Playwright and a local Chromium install.
const path=require("node:path");
const {pathToFileURL}=require("node:url");
const {chromium}=require("playwright");
const assert=require('assert');
(async()=>{
 const browser=await chromium.launch({executablePath:process.env.SMITH_CHROME,headless:true,args:['--disable-gpu','--disable-background-networking','--disable-dev-shm-usage']});
 try{
 const p=await browser.newPage({offline:true});
 let problems=[];
 p.on('pageerror',e=>problems.push(e.message));
 p.on('request',r=>{if(!r.url().startsWith('file:'))problems.push(r.url())});
 await p.goto(pathToFileURL(path.join(__dirname,'index.html')).href);
 const btn=async(k,v)=>p.locator('[data-key="'+k+'"][data-v="'+v+'"]').first().click({timeout:2000});
 for(const w of [1360,390]){
 await p.setViewportSize({width:w,height:w>800?920:830});
 await p.click('#reset');
 for(let i=0;i<6;i++){
  await btn('step',i);
  if(i===1)await p.click('[data-leaf]');
  if(i===3)await btn('wires',1);
  assert(await p.evaluate(()=>document.documentElement.scrollWidth<=innerWidth),'overflow '+w+' '+i);
  assert(await p.locator('#diagram svg').count()===1);
  assert(!(await p.innerText('#board')).includes('undefined'));
  if(i===0){
   await p.locator('#edge').press('ArrowLeft');assert.equal(await p.locator('#edge').inputValue(),'3');
  }
  if(i===1){
   assert((await p.innerText('#body')).includes('1 ⊕ 0 = 1'));
   for(const l of [0,2,4,6,8])for(let j=0;j<4;j++){await btn('left',l);await btn('xy',j);
    assert.equal((await p.innerText('#body')).includes('1 ⊕ 0 = 1'),(l===0||l===8)&&j===1);
   }
  }
  if(i===2){for(let j=0;j<3;j++)await btn('ext',j);await p.click('[data-flag]');assert((await p.innerText('#body')).includes('0 ⊕ 0 = 0'))}
  if(i===2){
   await btn('ring',1);
   for(let k=0;k<2;k++)for(let h=0;h<5;h++){
    await btn('outside',k);await btn('gap',h);
    assert.equal((await p.innerText('#body')).includes('This gap connects'),k===0&&(h===2||h===3));
   }
   await btn('ring',0)
  }
  if(i===3){
   await p.locator('#hole').press('Home');
   for(let k=0;k<30;k++){
    await btn('A',0);await btn('A',1);await p.locator('#hole').press('ArrowRight');
   }
   assert((await p.innerText('#body')).includes('Hole 57'));
  }
  if(i===4){for(let j=0;j<4;j++){await btn('pair',j);await btn('half',0);await btn('half',1);assert.equal((await p.innerText('#body')).includes('Supplied tour'),j===0)}}
  if(i===5)for(let j=0;j<5;j++){await btn('rot',j);assert.equal((await p.innerText('#body')).includes('Different undirected'),j===1||j===4)}
  console.log(w,i,problems);
  assert(!problems.length);
 }
 }
 }finally{await browser.close()}
})().catch(e=>{console.error(e);process.exitCode=1});
