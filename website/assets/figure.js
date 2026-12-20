(() => {
'use strict';
// u = y1/(2 pi). On the transverse torus the first set is C x {0}.
// The drawing resolves four iterations. Smaller gaps are below its resolution.
const levels = [[[1/8,7/8]]], depth = 4;
const gaps = [[-1/8,1/8,.30],[7/8,9/8,.30]];
const heights = [0,.26,.126,.055,.024];
for(let k=1;k<=depth;k++){
  const next=[];
  for(const [l,r] of levels[k-1]){
    const d=(r-l)/3;
    gaps.push([l+d,r-d,heights[k]]);
    next.push([l,l+d],[r-d,r]);
  }
  levels.push(next);
}
const kept = levels[depth];
const bound = (x,lo=0,hi=1)=>Math.max(lo,Math.min(hi,x));
const smooth = x=>x*x*(3-2*x);
const delay = u=>{
  for(const [l,r,h] of gaps){
    if(l<u && u<r){
      const v=2*(u-l)/(r-l)-1;
      return h*Math.exp(-1.4*v*v/(1-v*v));
    }
  }
  return 0;
};
const T=1, spread=.18, last=1.48;
const onset = (u,y2=0)=>T+delay(u)+spread*Math.sin(y2/2)**2;
const duration=23, first=7;
function clock(s){
  if(s<first)return smooth(s/first);
  if(s<=11)return T;
  if(s>=21)return last;
  const w=(s-11)/10;
  return T+(last-T)*smooth(w);
}
const C={ink:'#11293b',muted:'#475f72',light:'#cbdadf',rule:'#dbe5e8',green:'#288762',
  deep:'#0b7154',teal:'#007e83',aqua:'#86d6d2',red:'#c81e34',night:'#172b35',tint:'#edf5f8'};
const sans="DM, DM Sans, Arial, sans-serif", serif="DejaVu Serif, Georgia, serif";
const fmt = n=>Math.round(n*100)/100;
const pair = p=>fmt(p[0])+','+fmt(p[1]);
const path = (d,color,width=1,opacity=1,fill='none',dash='')=>d?
  '<path d="'+d+'" fill="'+fill+'" stroke="'+color+'" stroke-width="'+width+'" opacity="'+opacity+'"'+(dash?' stroke-dasharray="'+dash+'"':'')+'/>':'';
const line=(x,y,X,Y,c,w=1,o=1,dash='')=>path('M'+pair([x,y])+'L'+pair([X,Y]),c,w,o,'none',dash);
const chain=pts=>'M'+pts.map(pair).join('L');
const rect=(x,y,w,h,c,o=1)=>'<rect x="'+fmt(x)+'" y="'+fmt(y)+'" width="'+fmt(w)+'" height="'+fmt(h)+'" fill="'+c+'" opacity="'+o+'"/>';
const text=(x,y,value,size=24,color=C.ink,anchor='start',weight=400,math=false)=>
 '<text x="'+fmt(x)+'" y="'+fmt(y)+'" fill="'+color+'" text-anchor="'+anchor+'" font-family="'+(math?serif:sans)+'" font-weight="'+weight+'" font-size="'+size+'"'+(math?' font-style="italic"':'')+'>'+value+'</text>';
const group=(x,y,scale,content)=>'<g transform="translate('+x+' '+y+') scale('+scale+')" stroke-linejoin="round" stroke-linecap="round">'+content+'</g>';
const arr=(count,f)=>Array.from({length:count+1},(_,i)=>f(i/count));
const samples = [...new Set([0,1,...kept.flat(),...gaps.flatMap(([l,r])=>
  arr(Math.max(16,2*Math.ceil((r-l)*140)),x=>bound(l+x*(r-l))))])].sort((a,b)=>a-b);
const data=samples.map(u=>[u,onset(u)]);
const gridData=data.filter((_,i)=>i%5===0||i===data.length-1);
const slab=(t)=>data.map(([u,tau])=>[u,tau,Math.min(t,tau)]);
// Include exact crossings in each resolved gap, even close to first contact.
function reached(t){
  if(t<=T)return [];
  const d=t-T;
  const ranges=[];
  for(const [l,r,h] of gaps){
    const f=d>=h ? .5 : (1-Math.sqrt(Math.log(h/d)/(1.4+Math.log(h/d))))/2;
    for(const [a,b] of [[l,l+(r-l)*f],[r-(r-l)*f,r]]){
      const x=bound(a),y=bound(b);
      if(y>x)ranges.push([x,y]);
    }
  }
  return ranges;
}
function redBars(func,width){
  const d=kept.map(([l,r])=>chain([func(l),func(r)])).join('');
  return '<g stroke-linecap="butt">'+path(d,'white',width+3)+path(d,C.red,width)+'</g>';
}
function contacts(t,func,w){
  if(t<T)return '';
  const lines=reached(t).map(([a,b])=>chain(arr(Math.max(4,Math.ceil((b-a)*230)),p=>{
    const u=a+(b-a)*p;
    return func(u,onset(u));
  }))).join('');
  return path(lines,'white',w+3)+path(lines,C.night,w)+redBars(u=>func(u,T),w+3);
}
function arrow(x,y,X,Y,color,weight=2){
  const d=Math.atan2(Y-y,X-x);
  const point=a=>[X-10*Math.cos(d+a),Y-10*Math.sin(d+a)];
  return line(x,y,X,Y,color,weight)+path(chain([point(-.43),[X,Y],point(.43)]),color,weight);
}
// A cubic chart, not a continuation through a shock. At fixed y, stop every
// amplitude level at its own contact time tau. The Jacobian is 1-t/tau+0.42a^2.
// C0 through C3 lead down to the red C4 on the central sheet.
// Keeping the same horizontal scale makes each removed third visible.
function construction(at,small,seconds){
  let code='';
  for(let i=0;i<depth;i++){
    const alpha=bound((seconds-first-.58*i)/.36);
    if(!alpha)continue;
    const v=48+i*39, x=u=>at(u,T)[0];
    const bars=levels[i].map(([l,r])=>'M'+pair([x(l),v])+'H'+fmt(x(r))).join('');
    const guides=levels[i].flatMap(([l,r])=>[l,r]).map(u=>
      'M'+pair([x(u),v+4])+'V'+fmt(i===3?at(u,T)[1]-5:v+35)).join('');
    code+='<g opacity="'+fmt(alpha)+'" stroke-linecap="butt">'+
      path(guides,C.muted,1.35,.35,'none','3 4')+path(bars,C.red,small?8:6,.54+i*.11)+
      text(x(1/8)-26,v+7,['C₀','C₁','C₂','C₃'][i],small?29:21,C.muted,'end',400,true)+'</g>';
  }
  return code;
}
function sheets(t,small,seconds){
  const P=(u,a,tau,v)=>{
    const x=-.31*v+a*(1-v/tau)+.14*a*a*a;
    return [477+602*(u-.5)+110*x,550-351*v-57*x];
  };
  const foot=(u,a)=>P(u,a,onset(u),0);
  const cap=slab(t);
  const at=(u,v)=>P(u,0,v,v);
  let code='';
  const surface=(a)=>cap.map(([u,tau,v])=>P(u,a,tau,v));
  const base=a=>data.map(([u,tau])=>P(u,a,tau,0));
  const basepath=chain([...base(-1),...base(1).reverse()])+'Z';
  code+=path(basepath,'#a5b9c0',1.7,1,'#f3f8fa','7 6');
  let lines='';
  for(let k=0;k<=10;k++){
    const u=k/10;
    lines+=chain([foot(u,-1),foot(u,1)]);
  }
  code+=path(lines,'#b3c8d1',1.45,.7);
  const N=small?8:12;
  for(let j=N;j>=0;j--){
    const a=2*j/N-1;
    const top=surface(a),bottom=base(a);
    const edge=j===0||j===N;
    const side=chain([...top,...bottom.slice().reverse()])+'Z';
    code+=path(side,'none',0,edge ? .16:.076,'#6ac697');
    code+=path(chain(bottom),C.deep,edge?2:1.2,edge ? .75:.43);
    let grid='',ribs='';
    for(let i=0;i<=8;i++){
      const u=i/8,tau=onset(u);
      const p=foot(u,a),q=P(u,a,tau,Math.min(t,tau));
      if(i===0||i===8)ribs+=chain([p,q]); else if(edge||j===N/2)grid+=chain([p,q]);
    }
    if(edge||j===N/2)
      for(let k=1;k<=9;k++){
        const v=k*.1;
        if(v<t) grid+=chain(gridData.map(([u,tau])=>P(u,a,tau,v)));
      }
    code+=path(grid,C.deep,1.25,.27)+path(ribs,C.deep,edge?2.1:1.55,edge ? .85:.65);
    code+=path(chain(top),C.deep,edge?2.35:1.4,edge ? .92:.61);
  }
  if(t<T){
    const mid=surface(0);
    code+=path(chain(mid),C.deep,3.4);
  }else{
    const [x,y]=at(0,T),[xx]=at(1,T);
    code+=line(x-28,y,xx+45,y,C.red,1.8,.66,'6 6');
    code+=text(x-38,y+8,'T',small?36:26,C.red,'end',400,true);
    if(t===T)code+=construction(at,small,seconds);
    code+=contacts(t,at,small?6:4.8);
  }
  const size=small?36:24;
  const ax=778,ay=small?649:636;
  code+=arrow(ax,ay,ax,ay-60,C.muted,2.4)+arrow(ax,ay,ax+81,ay,C.muted,2.4)+arrow(ax,ay,ax+58,ay-30,C.muted,2.4);
  code+=text(ax-12,ay-52,'t',size,C.ink,'end',400,true)+text(ax+93,ay+9,'y₁',size,C.ink,'start',400,true)+text(ax+65,ay-32,'x',size,C.ink,'start',400,true);
  return code;
}
function profile(t,small){
  const x=u=>52+397*u, y=v=>244-306*(v-.84), size=small?30:21;
  let c=arrow(52,244,478,244,C.muted,1.7)+arrow(52,244,52,24,C.muted,1.7);
  c+=text(37,30,'t',size,C.ink,'end',400,true)+text(471,275,'y₁',size,C.ink,'middle',400,true);
  c+=text(42,273,'0',size,C.muted,'end')+text(250,273,'π',size,C.muted,'middle',400,true);
  c+=text(418,273,'2π',size,C.muted,'middle',400,true);
  c+=line(52,y(T),450,y(T),C.red,1.7,.72,'5 6')+text(37,y(T)+8,'T',size,C.red,'end',400,true);
  c+=path(chain(data.map(([u,tau])=>[x(u),y(tau)])),C.green,small?4:3);
  if(t>=.84&&Math.abs(t-T)>.006){
    c+=line(52,y(t),451,y(t),C.teal,2.5,1,'10 6');
  }
  c+=contacts(t,(u,tau)=>[x(u),y(tau)],small?5.1:4);
  return c;
}
function plane(t,small){
  const X=u=>52+397*u, Y=v=>134-89*v,size=small?30:21;
  const height=tau=>2/Math.PI*Math.asin(Math.sqrt(bound((t-tau)/spread)));
  let c=rect(52,45,397,178,C.tint);
  if(t>T){
    const pts=data.map(([u,tau])=>[X(u),Y(height(tau))]);
    const mirror=pts.map(([x,y])=>[x,268-y]).reverse();
    c+=path(chain([...pts,...mirror])+'Z','none',0,.86,C.aqua);
    // Draw the two edges of the sublevel set only where its width is positive.
    for(const sign of [1,-1]){
      let d='',active=false;
      for(const [u,tau] of data){
        const v=height(tau);
        if(v>0&&v<1){d+=(active?'L':'M')+pair([X(u),Y(sign*v)]);active=true}
        else active=false;
      }
      c+=path(d,C.teal,1.8);
    }
  }
  c+=path('M52,45H449V223H52Z','#9eb6c0',1.65);
  c+=line(52,134,449,134,C.muted,1.5,.58,'6 6');
  c+=contacts(t,u=>[X(u),134],small?5:4.3);
  c+=text(42,27,'y₂',size,C.ink,'end',400,true)+text(42,53,'π',size,C.muted,'end',400,true);
  c+=text(42,142,'0',size,C.muted,'end')+text(42,229,'−π',size,C.muted,'end',400,true);
  c+=text(51,255,'0',size,C.muted,'middle')+text(250,255,'π',size,C.muted,'middle',400,true);
  c+=text(426,255,'2π',size,C.muted,'middle',400,true)+text(482,255,'y₁',size,C.ink,'middle',400,true);
  return c;
}
// A fixed cross-section, its contact-time graph and the transverse sublevel
// set share a single clock. Only the projection changes between layouts.
function phase(t){
  if(t<T)return 'Compression';
  if(t===T)return 'First contact';
  if(t<1.30)return 'Later contacts';
  if(t<last)return 'Beyond the slice';
  return 'Full cusp surface';
}
function describe(t){
  if(t<T)return 'The amplitude levels approach one another. No cusp has formed yet.';
  if(t===T)return 'The first cusps form at t = T. Repeatedly removing the open middle thirds gives the Cantor set C.';
  if(t<1.30)return 'New cusps form in the gaps. The first singular points stay red.';
  if(t<last)return 'Every point on the central slice has reached contact. The transverse region is still growing.';
  return 'Every transverse position has reached contact. The first singular set remains visible in red.';
}
function readout(t){
  if(t===T)return 't = T';
  const value=t===last?last:Math.max(t>T?1.001:0,Math.floor(1000*t)/1000);
  return 't = '+value.toFixed(3);
}
function key(x,y,color,label,size=22,box=false){
  return (box?rect(x,y-15,32,16,color):line(x,y-7,x+32,y-7,color,6))+
    text(x+44,y,label,size,C.muted);
}
function full(t,seconds){
  let c=rect(0,0,1600,1000,'white');
  c+=text(61,51,'CUSP FORMATION',21,C.deep,'start',700)+line(254,43,311,43,C.green,2);
  c+=text(332,51,'Geometric illustration',22,C.muted);
  c+=text(1539,51,readout(t),29,t===T?C.red:C.deep,'end',400,true);
  c+=text(58,114,'A Cantor set of first singularities',53,C.ink,'start',700);
  c+=text(61,159,describe(t),25,C.muted);
  c+=line(60,188,1540,188,C.light,1.8)+line(1004,215,1004,892,C.light,1.5);
  c+=text(62,242,'Amplitude levels',28,C.ink,'start',700)+text(958,242,'y₂ = 0',25,C.muted,'end',400,true);
  c+=text(1040,242,'Time of cusp formation',27,C.ink,'start',700)+text(1539,242,'τ(y₁, 0)',24,C.deep,'end',400,true);
  c+=text(1040,585,'Transverse positions',27,C.ink,'start',700);
  c+=group(42,238,.97,sheets(t,false,seconds));
  c+=group(1040,247,1,profile(t,false));
  c+=line(1040,546,1540,546,C.light,1.5)+group(1040,591,1,plane(t,false));
  c+=key(68,891,C.red,'First cusps',23)+key(310,891,C.night,'Later cusps on the slice',23);
  c+=key(1041,891,C.aqua,'Positions reached by time t',22,true);
  c+=line(60,918,1540,918,C.light,1.6);
  c+=text(60,962,'On the transverse torus the first cusps form on C × {0}. Four steps of the Cantor construction are shown.',21.5,C.muted);
  c+=text(1540,962,'T = 1',24,C.ink,'end',400,true);
  return c;
}
function compact(t,stack,seconds){
  const a=stack?1:.93;
  let c=group(stack?10:0,42,a,sheets(t,true,seconds));
  if(stack){
    c+=line(20,722,960,722,C.rule,2)+line(491,736,491,1025,C.rule,2);
    c+=group(0,772,.96,profile(t,true))+group(500,774,.94,plane(t,true));
    c+=text(237,765,'Contact time',34,C.ink,'middle',700)+text(734,765,'Transverse plane',34,C.ink,'middle',700);
    c+=text(49,45,'Amplitude levels',35,C.ink,'start',700)+text(915,45,'y₂ = 0',36,C.muted,'end',400,true);
  }else{
    c+=line(905,14,905,665,C.light,1.8)+line(938,333,1412,333,C.light,1.8);
    c+=group(925,48,1,profile(t,true))+group(925,391,1,plane(t,true));
    c+=text(1173,37,'Contact time',33,C.ink,'middle',700)+text(1173,381,'Transverse plane',33,C.ink,'middle',700);
    c+=text(40,37,'Amplitude levels',33,C.ink,'start',700)+text(845,37,'y₂ = 0',32,C.muted,'end',400,true);
  }
  return c;
}
function movie(seconds){
  return '<svg xmlns="http://www.w3.org/2000/svg" width="1600" height="1000" viewBox="0 0 1600 1000">'+full(clock(seconds),seconds)+'</svg>';
}
if(typeof module!=='undefined' && module.exports){
  module.exports={movie,clock,delay,onset,levels,duration,first,phase,readout};
  return;
}

window.cantorModel={onset,kept};
const get=id=>document.getElementById(id);
const stage=get('cantor-stage'), figure=get('cantor-figure'), dialog=get('cantor-dialog');
const svg=get('surface'), geometry=get('geometry'), expand=get('expand-cantor');
const play=get('play-time'), seek=get('time'), output=get('time-readout');
const reduced=window.matchMedia('(prefers-reduced-motion: reduce)');
// The initial still shows first contact. Only a deliberate seek makes it a playback position.
let seconds=10, playing=false, visible=false, preview=true;
let frame=0,previous=0,mode='',rendered='';
function refresh(){
  const t=clock(seconds);
  const next=dialog.open&&innerWidth>=730&&innerWidth>innerHeight*.94?'full':
    stage.clientWidth<485||dialog.open?'stack':'inline';
  if(next!==mode){
    mode=next;
    stage.dataset.layout=mode;
    svg.setAttribute('viewBox',mode==='full'?'0 0 1600 1000':mode==='stack'?'0 0 980 1050':'0 0 1430 690');
  }
  const key=mode+' '+(t===T&&seconds<9.2?seconds:t);
  if(key!==rendered){
    geometry.innerHTML=mode==='full'?full(t,seconds):compact(t,mode==='stack',seconds);
    rendered=key;
  }
  seek.value=String(seconds);
  seek.style.setProperty('--amount',(100*seconds/duration)+'%');
  output.textContent=readout(t);
  output.classList.toggle('at-contact',t===T);
  seek.setAttribute('aria-valuetext',phase(t)+', '+readout(t));
}
function loop(now){
  if(!previous)previous=now;
  const dt=now-previous;
  if(dt>=38){
    seconds=Math.min(duration,seconds+Math.min(dt,160)/1000);
    previous=now;
    refresh();
  }
  if(seconds>=duration)setPlaying(false);
  else frame=requestAnimationFrame(loop);
}
function schedule(){
  cancelAnimationFrame(frame);
  previous=0;
  if(playing&&!document.hidden&&(visible||dialog.open))frame=requestAnimationFrame(loop);
}
function setPlaying(active){
  playing=active;
  const label=playing?'Pause animation':seconds>=duration?'Replay animation':'Play animation';
  play.setAttribute('aria-label',label);
  play.title=label;
  play.querySelector('use').setAttribute('href',playing?'#pause':'#play');
  schedule();
}
function jump(to){
  preview=false;
  seconds=to;
  setPlaying(false);
  refresh();
}
play.addEventListener('click',()=>{
  if(!playing&&(seconds>=duration||preview))seconds=0;
  preview=false;
  refresh();
  setPlaying(!playing);
});
seek.addEventListener('input',()=>jump(seek.valueAsNumber));
get('first-contact').addEventListener('click',()=>jump(10));
function zoom(enlarge){
  if(enlarge){
    figure.style.minHeight=figure.offsetHeight+'px';
    dialog.append(stage);
    dialog.showModal();
  }else{
    figure.prepend(stage);
    figure.style.minHeight='';
  }
  expand.title=enlarge?'Close animation':'Expand animation';
  expand.setAttribute('aria-label',expand.title);
  expand.querySelector('path').setAttribute('d',enlarge?'M5 5l14 14M5 19 19 5':'M4 9V4h5m6 0h5v5M4 15v5h5m6 0h5v-5');
  expand.focus({preventScroll:true});
  refresh();
  schedule();
}
expand.addEventListener('click',()=>dialog.open?dialog.close():zoom(true));
dialog.addEventListener('close',()=>zoom(false));
document.addEventListener('visibilitychange',schedule);
reduced.addEventListener('change',()=>{if(reduced.matches&&playing)setPlaying(false)});
new ResizeObserver(refresh).observe(stage);
window.addEventListener('resize',refresh);
refresh();
new IntersectionObserver(([entry])=>{
  visible=entry.isIntersecting;
  if(visible&&preview&&!reduced.matches){
    preview=false;
    seconds=0;
    refresh();
    setPlaying(true);
  }else schedule();
},{threshold:0}).observe(figure);
})();
