(()=>{
'use strict';
function copyButton(el, label, content) {
 let id;
 const old=label.textContent;
 el.addEventListener("click",async()=>{
  const t=content();
  let ok=false;
  try { await navigator.clipboard.writeText(t); ok=true; }catch {
   const input=document.createElement('textarea');
   input.value=t;
   input.setAttribute('readonly','');
   input.style.cssText='position:fixed;top:0;left:0;opacity:0;font-size:16px;';
   document.body.append(input);input.select();
   try{ok=document.execCommand('copy')}catch{}
   input.remove();el.focus({preventScroll:true});
  }
  if(!ok){window.prompt('Copy the citation below',t);return}
  clearTimeout(id);
  label.textContent='Copied';
  id=setTimeout(()=>label.textContent=old,1900);
 })
}
const pick=x=>document.querySelector(x);
copyButton(pick('#copybib'),pick('#copybib span'),()=>pick('#bib').textContent.trimEnd()+'\n');
const citation=pick('[data-citation-url]');
copyButton(pick('#copyplain'),pick('#copyplain'),()=>citation.textContent.trim()+' '+citation.dataset.citationUrl);
const map=pick('#map');
const buttons=[...document.querySelectorAll('.patterns button')];
function draw(mode){
 const pts=mode==='points',flat=mode==='plane',cantor=mode==='cantor';
 const desc=cantor?'The earliest positions form a Cantor set on the line y₂ = 0.':pts?'Two distinct transverse positions reach the same earliest time.':flat?'Every transverse position reaches contact at the same time.':'The first positions form two closed curves on the transverse torus.';
 pick('#map-desc').textContent=desc;
 for(const b of buttons)b.setAttribute('aria-pressed',String(b.dataset.mode===mode));
 // The fundamental square is [0,1]^2. The projected height is a normalized time delay.
 function z(u,v){
  if(cantor)return (window.cantorModel.onset(u,2*Math.PI*(v-.5))-1)/.48;
  return flat?0:(Math.cos(2*Math.PI*u)**2+(pts ? 0.4*Math.cos(Math.PI*v)**2 : 0))/1.4}
 function xy(u,v,w=z(u,v)){return [(56+363*u+148*v).toFixed(2),(212+66*u-96*v-109*w).toFixed(2)]}
 const proj=(u,v,w)=>xy(u,v,w).join(',');
 const line=(p,q)=>'<path d="M'+p+'L'+q+'"/>';
 const path=(d,c,w,f='none',opacity=1)=>'<path d="'+d+'" stroke="'+c+'" fill="'+f+'" stroke-width="'+w+'" opacity="'+opacity+'"/>';
 let code='<g stroke="#9ca8c1" stroke-width="1.1" fill="none">'+line(proj(0,0,0),proj(1.055,0,0))+line(proj(1,0,0),proj(1,1.15,0))+line(proj(0,0,0),proj(0,0,1.42))+'<g stroke-dasharray="4 4">'+line(proj(0,0,0),proj(0,1,0))+line(proj(0,1,0),proj(1,1,0))+'</g></g>';
 const N=cantor?432:68,M=32;
 const col=flat?'#c81e34':'#295bd8',face=flat?'#fff1ea':'#e5efff';
 for(let j=M;j>0;j--){
  const v=j/M,w=(j-1)/M,trace=(h)=>Array.from({length:N+1},(_,i)=>proj(i/N,h));
  const a=trace(v),b=trace(w);
  code+=path('M'+a.join('L')+'L'+[...b].reverse().join('L')+'Z',col,.68,face,.96);
  for(let i=0;i<=N;i+=(cantor?12:2))code+=path('M'+a[i]+'L'+b[i],col,.79);
 }
 if(cantor){
  const segments=window.cantorModel.kept.map(([l,r])=>'M'+proj(l,.5,0)+'L'+proj(r,.5,0)).join('');
  code+=path(segments,'white',9)+path(segments,'#c81e34',6);
 }else if(!flat)for(let u of [.25,.75]){
  if(pts){const [x,y]=xy(u,.5);code+='<circle cx="'+x+'" cy="'+y+'" r="6.5" stroke="white" stroke-width="2" fill="#c81e34"/>'}
  else code+=path('M'+proj(u,0)+'L'+proj(u,1),'#c81e34',4)
 }
 code+='<g font-family="Georgia,serif" font-size="21" fill="#162a55" font-style="italic"><text x="29" y="48">t</text><text x="446" y="292">y₁</text><text x="584" y="156">y₂</text><text x="30" y="218">T</text></g>';
 map.innerHTML=code;
}
buttons.forEach(b=>b.addEventListener('click',()=>draw(b.dataset.mode)));
draw('cantor');
})();
