(() => {
  'use strict';
  const $=selector=>document.querySelector(selector);
  const dialog=$('#reader');
  if(!dialog || !dialog.showModal || !window.IntersectionObserver)return;
  const contents=$('#contents'),pane=$('#scroll'),sheets=$('#sheets'),jump=$('#page');
  const sectionBtn=$('#contents-btn');
  const back=$('#reader-back'),pdf=$('#open-pdf');
  const sectionTop=/* PDF section positions */{};
  const trail=[];
  const narrow=matchMedia('(max-width:880px)');
  const chapters=[
 [
  1,
  "Abstract"
 ],
 [
  2,
  "Contents"
 ],
 [
  3,
  "Previous work"
 ],
 [
  5,
  "Alinhac and geometric blowup"
 ],
 [
  7,
  "Christodoulou and the classical boundary"
 ],
 [
  10,
  "The loss of a derivative"
 ],
 [
  17,
  "From characteristics to levels"
 ],
 [
  19,
  "Plane data and the physical norm"
 ],
 [
  20,
  "Amplitude and spacing"
 ],
 [
  22,
  "Classical development"
 ],
 [
  23,
  "Theorem 1.1"
 ],
 [
  26,
  "Bounds for the first time"
 ],
 [
  27,
  "Differential symmetrization"
 ],
 [
  31,
  "Two energy estimates"
 ],
 [
  34,
  "Changing the time slices"
 ],
 [
  36,
  "Notation and organization"
 ],
 [
  38,
  "2. The plane wave"
 ],
 [
  42,
  "3. Regular time slices"
 ],
 [
  57,
  "4. Amplitude coordinates"
 ],
 [
  72,
  "5. The symmetric system"
 ],
 [
  94,
  "6. Entrance data"
 ],
 [
  107,
  "7. Spacing and weights"
 ],
 [
  121,
  "8. Differentiation errors"
 ],
 [
  135,
  "9. Highest order energy"
 ],
 [
  155,
  "10. Lower order energy"
 ],
 [
  174,
  "11. Closing the estimates"
 ],
 [
  194,
  "12. Transport of the new time"
 ],
 [
  198,
  "13. Comparing time functions"
 ],
 [
  202,
  "14. Covering every line"
 ],
 [
  205,
  "15. The common solution"
 ],
 [
  212,
  "16. Incoming profiles"
 ],
 [
  218,
  "17. The maximal development"
 ],
 [
  229,
  "A. Physical applications"
 ],
 [
  234,
  "Corollary A.1. Compressible Euler"
 ],
 [
  239,
  "Corollary A.2. Ideal MHD"
 ],
 [
  242,
  "Corollary A.3. Kerr dielectric"
 ],
 [
  246,
  "Corollary A.4. Elasticity"
 ],
 [
  254,
  "References"
 ]
];
  const maxPage=255;
  const pageList=[];
  let glyphs=null, zoom=100, current=1,activeChapter=-1,restoreFocus,initial=false;
  const objects=new Map(),pending=new Set();
  const clamp=n=>Math.min(maxPage,Math.max(1,Math.round(n)||1));
  const get=async path=>{
    const res=await fetch('pages/'+path+'.json',{credentials:'same-origin',referrerPolicy:'no-referrer'});
    if(!res.ok)throw new Error('Page unavailable');
    return res.json();
  };
  const text=(node,value)=>{node.textContent=value;return node};
  function discard(n){
    const url=objects.get(n);
    if(!url)return;
    const el=pageList[n];
    el.replaceChildren();
    URL.revokeObjectURL(url);objects.delete(n);
  }
  function clearFar(){
    for(const n of objects.keys()) if(Math.abs(n-current)>5)discard(n);
  }
  // Reconstruct only the visible vector pages, without remote scripts or fonts.
  async function render(n){
    if(n<1||n>maxPage||objects.has(n)||pending.has(n)||!dialog.open)return;
    const el=pageList[n];pending.add(n);
    try{
      if(!glyphs)glyphs=get('glyphs').catch(e=>{glyphs=null;throw e});
      const [paths,[markup,ids,links]]=await Promise.all([glyphs,get(n)]);
      if(!dialog.open||Math.abs(n-current)>5)return;
      const definitions=ids.map(i=>'<path id="g'+i+'" d="'+paths[i]+'"/>').join('');
      const body=markup.replace('<defs>','<defs>'+definitions).replace(/~(\d+),([\d.]+),([\d.-]+),([\d.-]+)~/g,
        '<use xlink:href="#g$1" transform="matrix($2,0,0,-$2,$3,$4)"/>');
      const url=URL.createObjectURL(new Blob([body],{type:'image/svg+xml'}));
      objects.set(n,url);
      const img=document.createElement('img');img.alt='Manuscript page '+n;img.src=url;img.draggable=false;
      img.onerror=()=>{if(objects.get(n)===url){discard(n);error(n)}};
      el.replaceChildren(img);
      for(const [to,x,y,w,h,left,top] of links){
        const a=document.createElement('a');
        a.style.cssText='left:'+x+'%;top:'+y+'%;width:'+w+'%;height:'+h+'%';
        if (Number.isInteger(to) && to>0 && to<=maxPage) {
          a.href='paper.pdf#page='+to;
          a.title='Go to page '+to;
          a.addEventListener('click',e=>{if(e.metaKey||e.ctrlKey||e.shiftKey||e.altKey)return;e.preventDefault();go(to,top,left)});
        } else if (typeof to==='string' && (to.startsWith('https://') || to.startsWith('mailto:'))) {
          a.href=to;a.title=to;a.rel='noreferrer noopener';
          if (to.startsWith('https://')) a.target='_blank';
        } else continue;
        a.setAttribute('aria-label',a.title);
        el.append(a);
      }
    }catch{error(n)}
    finally{pending.delete(n)}
  }
  function error(n){
    const note=text(document.createElement('div'),'Page '+n+' could not be displayed. ');note.className='failure';
    const a=text(document.createElement('a'),'Open the PDF');a.href='paper.pdf#page='+n;
    note.append(a);pageList[n].replaceChildren(note);
  }
  function prepare(){
    if(initial)return;
    initial=true;
    const observer=new IntersectionObserver(rows=>{for(const item of rows) if(item.isIntersecting)render(+item.target.dataset.n)},{root:pane,rootMargin:'320px 0px'});
    const all=document.createDocumentFragment();
    for(let i=1;i<=maxPage;i++){
      const el=document.createElement('div');el.className='sheet';el.dataset.n=i;
      pageList[i]=el;all.append(el);observer.observe(el);
    }
    sheets.append(all);
    for(const [n,name] of chapters){
      const b=document.createElement('button');b.type='button';
      b.append(text(document.createElement('span'),name),text(document.createElement('span'),n));
      b.addEventListener('click',()=>{if(narrow.matches)toggleMenu(false);go(n,sectionTop[n])});
      contents.append(b);
    }
  }
  function highlight(){
    pdf.href='paper.pdf#page='+current;
    const idx=chapters.findLastIndex?chapters.findLastIndex(item=>item[0]<=current):chapters.filter(item=>item[0]<=current).length-1;
    if(activeChapter===idx)return;
    if(activeChapter>=0)contents.children[activeChapter].removeAttribute('aria-current');
    activeChapter=idx;contents.children[idx].setAttribute('aria-current','location');
    if(!contents.hidden) revealChapter();
  }
  function revealChapter(){
    const b=contents.children[activeChapter];if(!b)return;
    const y=b.offsetTop-contents.scrollTop;
    if(y<0||y+b.offsetHeight>contents.clientHeight)contents.scrollTop=Math.max(0,b.offsetTop-contents.clientHeight/3);
  }
  function toggleMenu(show){
    contents.hidden=!show;sectionBtn.setAttribute('aria-expanded',String(show));if(show)revealChapter();
  }
  const stride=()=>pageList[2].getBoundingClientRect().top-pageList[1].getBoundingClientRect().top;
  function bottomSpace(){
    const h=stride();
    if(h) sheets.style.paddingBottom=Math.max(16,pane.clientHeight-h+2)+'px';
  }
  let readingPosition=0,marked,markerTimer;
  function clearMarker(){
    clearTimeout(markerTimer);
    marked?.classList.remove('located');marked=null;
  }
  function land(n,position,across){
    current=clamp(n);jump.value=current;
    pane.scrollTop=position*stride();
    pane.scrollLeft=across*(pane.scrollWidth-pane.clientWidth);
    readingPosition=pane.scrollTop/stride()-(current-1);
    highlight();clearFar();render(current);render(current+1);
    pane.focus({preventScroll:true});
  }
  function go(n,top,left,remember=true){
    const target=clamp(n);
    if(remember){
      // Use page units so that Back still works after zooming or rotating a phone.
      const range=pane.scrollWidth-pane.clientWidth;
      trail.push({n:current,position:pane.scrollTop/stride(),across:range?pane.scrollLeft/range:.5,zoom});
      back.disabled=false;
    }
    clearMarker();bottomSpace();
    let offset=0,across=.5;
    if(Number.isFinite(top)){
      const sheet=pageList[target],rect=sheet.getBoundingClientRect();
      offset=Math.max(0,top*rect.height-Math.min(48,pane.clientHeight*.1));
      const range=pane.scrollWidth-pane.clientWidth;
      if(range>0)across=Math.max(0,Math.min(1,((left??.12)*rect.width-pane.clientWidth*.18)/range));
      // The marker also identifies a reference when the last page cannot scroll higher.
      marked=sheet;sheet.style.setProperty('--destination',top*100+'%');
      sheet.classList.add('located');markerTimer=setTimeout(clearMarker,3500);
    }
    land(target,target-1+offset/stride(),across);
  }
  function resize(z,keep=true){
    const h=stride(), section=h?pane.scrollTop/h:current-1;
    zoom=Math.max(70,Math.min(250,z));
    sheets.style.setProperty('--width','min('+zoom+'%, '+(58*zoom/100)+'rem)');
    bottomSpace();
    $('#scale').textContent=zoom+'%';$('#less').disabled=zoom<=70;$('#more').disabled=zoom>=250;
    if(keep){
      pane.scrollTop=section*stride();
      pane.scrollLeft=Math.max(0,(pane.scrollWidth-pane.clientWidth)/2);
    }
  }
  window.addEventListener('resize',()=>{
    if(!dialog.open)return;
    bottomSpace();
    pane.scrollTop=(current-1+readingPosition)*stride();
  });
  function show(n,from){
    restoreFocus=from;readingPosition=0;dialog.showModal();prepare();
    trail.length=0;back.disabled=true;
    toggleMenu(false);resize(100,false);go(n,sectionTop[from.dataset.section||n],undefined,false);
  }
  for(const link of document.querySelectorAll('a[data-page]')){
    link.addEventListener('click',e=>{
      if(e.metaKey||e.ctrlKey||e.shiftKey||e.altKey)return;
      e.preventDefault();show(Number(link.dataset.page),link);
    });
  }
  let tick=0;
  pane.addEventListener('scroll',()=>{
    if(tick)return;
    tick=requestAnimationFrame(()=>{
      tick=0;if(!dialog.open)return;
      const h=stride();if(!h)return;
      // Keep the target page current even when its last lines are above the fold.
      const n=clamp(1+Math.floor((pane.scrollTop+Math.min(h*.05,24))/h));
      readingPosition=pane.scrollTop/h-(n-1);
      if(n===current)return;
      current=n;if(document.activeElement!==jump)jump.value=current;
      highlight();clearFar();render(n);render(n+1);
    });
  },{passive:true});
  back.onclick=()=>{
    const saved=trail.pop();if(!saved)return;
    back.disabled=!trail.length;
    if(narrow.matches)toggleMenu(false);
    clearMarker();resize(saved.zoom,false);
    land(saved.n,saved.position,saved.across);
  };
  $('#less').onclick=()=>resize(zoom-15);
  $('#more').onclick=()=>resize(zoom+15);
  $('#scale').onclick=()=>resize(100);
  sectionBtn.onclick=()=>{
    const y=pane.scrollTop/stride();toggleMenu(contents.hidden);bottomSpace();
    pane.scrollTop=y*stride();pane.scrollLeft=Math.max(0,(pane.scrollWidth-pane.clientWidth)/2);
  };
  jump.addEventListener('focus',()=>jump.select());
  jump.addEventListener('change',()=>{const n=jump.value?clamp(+jump.value):current;if(n!==current)go(n);else jump.value=current});
  dialog.addEventListener('keydown',e=>{
    if(e.target===jump){if(e.key==='Enter'){e.preventDefault();go(jump.value?+jump.value:current)}return}
    if(e.altKey||e.ctrlKey||e.metaKey)return;
    if(e.key==='ArrowRight'||e.key==='ArrowLeft'){e.preventDefault();go(current+(e.key==='ArrowRight'?1:-1))}
  });
  $('#close-reader').onclick=()=>dialog.close();
  dialog.addEventListener('close',()=>{
    clearMarker();trail.length=0;
    for(const n of objects.keys())discard(n);
    restoreFocus?.focus({preventScroll:true});
  });
})();
