'use strict';
// The previous films had different chapter numbers. Keep their deep links intact.
function locate() {
  const slug = location.hash.slice(1);
  if (slug === 'explore') return location.replace('explorer/');
  if (/^(?:film|worked-example|full-graph|stage)-\d+(?:-ring)?$/.test(slug)) {
    return location.replace('earlier/#' + slug);
  }
  const link = document.getElementById(slug);
  if (!link?.matches('[data-start]')) return;
  const panel = link.closest('article');
  const video = panel.querySelector('video');
  document.querySelectorAll('video').forEach(v => {if (v !== video) v.pause();});
  document.querySelectorAll('[aria-current]').forEach(a => a.removeAttribute('aria-current'));
  link.setAttribute('aria-current', 'true');
  video.currentTime = Number(link.dataset.start);
  panel.scrollIntoView({block: 'start'});
}
document.querySelectorAll('[data-start],a[href="#example-7"]').forEach(a => {
  a.addEventListener('click', e => {
    if (e.ctrlKey || e.metaKey || e.shiftKey || e.altKey) return;
    e.preventDefault();
    history.pushState(null, '', a.hash);
    locate();
    document.getElementById(a.hash.slice(1)).closest('article').querySelector('video').play().catch(() => {});
  });
});
document.querySelectorAll('video').forEach(v => v.addEventListener('play', () => {
  document.querySelectorAll('video').forEach(other => {if (other !== v) other.pause();});
}));
window.addEventListener('hashchange', locate);
locate();
