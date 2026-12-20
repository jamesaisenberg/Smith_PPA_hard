(() => {
  const heading=document.querySelector('h1'), original=heading.textContent;
  const films=new Map();
  const activities=['Follow an incidence','Try the selector','Reconnect four ends',
    'Inspect a storage ring','Decode a tour','Rotate a path','Explore the ten-position ring'];
  let active;
  for(const tab of document.querySelectorAll('[data-film]')){
    const id=tab.dataset.film, section=$('cut-'+id);
    const film={tab,section,video:section.querySelector('video'),list:section.querySelector('ol'),
      links:[...section.querySelectorAll('[data-chapter]')],current:-1};
    films.set(id,film);
    film.video.addEventListener('timeupdate',()=>{if(active===film)sync(film)});
    film.video.addEventListener('play',()=>{if(active!==film)film.video.pause()});
  }
  function highlight(f,i,force=false){
    if(i===f.current&&!force)return;
    f.current=i;
    f.links.forEach((a,j)=>j===i?a.setAttribute('aria-current','true'):a.removeAttribute('aria-current'));
    const link=f.links[i], b=f.list.getBoundingClientRect(),r=link.getBoundingClientRect();
    if(force || (!f.list.matches(':hover') && !f.list.contains(document.activeElement))){
      if(r.top<b.top || r.bottom>b.bottom)f.list.scrollTop+=r.top-b.top-f.list.clientHeight/3;
    }
    const stage=Number(link.dataset.stage);
    $('try').href=stage===6?'#stage-2-ring':'#stage-'+stage;
    $('try').textContent=activities[stage]+' →';
  }
  function sync(f,force=false){
    let i=0;
    while(i+1<f.links.length&&Number(f.links[i+1].dataset.time)<=f.video.currentTime+.001)i++;
    highlight(f,i,force);
  }
  function show(hash,play=false){
    const match=hash.match(/^#([a-z-]+?)(?:-(\d{1,2}))?$/);
    const f=match&&films.get(match[1]);
    if(active&&active!==f)active.video.pause();
    active=f;
    for(const item of films.values()){
      item.section.hidden=item!==f;
      if(item===f)item.tab.setAttribute('aria-current','true');
      else item.tab.removeAttribute('aria-current');
    }
    $('film').hidden=!f;
    $('explore').hidden=!!f;
    $(f?'filmNav':'exploreNav').setAttribute('aria-current','page');
    $(f?'exploreNav':'filmNav').removeAttribute('aria-current');
    heading.textContent=f?f.section.dataset.title:original;
    document.title=heading.textContent+' · SMITH';
    if(f){
      const i=Number(match[2])-1;
      if(f.links[i]){
        f.video.currentTime=Number(f.links[i].dataset.time);
        highlight(f,i,true);
        if(play)f.video.play().catch(()=>{ /* Native controls remain available. */ });
        else if(f.video.readyState===0)f.video.preload='metadata';
      }else sync(f,true);
    }else{
      const jump=hash.match(/^#stage-([0-5])(-ring)?$/);
      if(jump){s.ring=jump[2]?1:0;stage(+jump[1])}
    }
  }
  document.addEventListener('click',e=>{
    const a=e.target.closest('a[href^="#"]');
    if(!a||e.metaKey||e.ctrlKey||e.shiftKey||e.altKey||e.button!==0)return;
    e.preventDefault();
    const chapter=a.hasAttribute('data-chapter');
    if(location.hash!==a.hash)history[chapter?'replaceState':'pushState'](null,'',a.hash);
    show(a.hash,true);
    if(!chapter || !active)window.scrollTo(0,0);
    else if(active.video.getBoundingClientRect().top<0)active.video.scrollIntoView({block:'center'});
  });
  window.addEventListener('hashchange',()=>show(location.hash));
  show(location.hash);
  window.addEventListener('load',()=>window.scrollTo(0,0));
})();
