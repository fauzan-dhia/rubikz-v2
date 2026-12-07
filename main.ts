const fs=require('node:fs');
// Cubie order URF UFL ULB UBR DFR DLF DBL DRB; UR UF UL UB DR DF DL DB FR FL BL BR
const CP=[[3,0,1,2,4,5,6,7],[4,1,2,0,7,5,6,3],[1,5,2,3,0,4,6,7],[0,1,2,3,5,6,7,4],[0,2,6,3,4,1,5,7],[0,1,3,7,4,5,2,6]],CO=[[0,0,0,0,0,0,0,0],[2,0,0,1,1,0,0,2],[1,2,0,0,2,1,0,0],[0,0,0,0,0,0,0,0],[0,1,2,0,0,2,1,0],[0,0,1,2,0,0,2,1]],EP=[[3,0,1,2,4,5,6,7,8,9,10,11],[8,1,2,3,11,5,6,7,4,9,10,0],[0,9,2,3,4,8,6,7,1,5,10,11],[0,1,2,3,5,6,7,4,8,9,10,11],[0,1,10,3,4,5,9,7,8,2,6,11],[0,1,2,11,4,5,6,10,8,9,3,7]],EO=EP.map((_,f)=>Array.from({length:12},(_,i)=>+(f===2&&[1,5,8,9].includes(i)||f===5&&[3,7,10,11].includes(i))));
const id=n=>Array.from({length:n},(_,i)=>i), zero=n=>Array(n).fill(0), solved=()=>[id(8),zero(8),id(12),zero(12)];
function turn(s,f){return [CP[f].map(i=>s[0][i]),CP[f].map((i,j)=>(s[1][i]+CO[f][j])%3),EP[f].map(i=>s[2][i]),EP[f].map((i,j)=>s[3][i]^EO[f][j])];}
const moves=[];for(let f=0;f<6;f++){let s=solved();for(let k=0;k<3;k++){s=turn(s,f);moves.push(s)}}
function apply(s,m){let [a,b,c,d]=moves[m];return [a.map(i=>s[0][i]),a.map((i,j)=>(s[1][i]+b[j])%3),c.map(i=>s[2][i]),c.map((i,j)=>s[3][i]^d[j])];}
const CF=[[8,9,20],[6,18,38],[0,36,47],[2,45,11],[29,26,15],[27,44,24],[33,53,42],[35,17,51]],EF=[[5,10],[7,19],[3,37],[1,46],[32,16],[28,25],[30,43],[34,52],[23,12],[21,41],[50,39],[48,14]],colors='URFDLB',cc=CF.map(a=>a.map(i=>colors[i/9|0])),ec=EF.map(a=>a.map(i=>colors[i/9|0]));
function parse(str){let s=solved();for(let i=0;i<8;i++){let a=CF[i].map(j=>str[j]),o=a.findIndex(x=>x==='U'||x==='D');s[1][i]=o;s[0][i]=cc.findIndex(c=>c[1]===a[(o+1)%3]&&c[2]===a[(o+2)%3]);}for(let i=0;i<12;i++){let a=EF[i].map(j=>str[j]);s[2][i]=ec.findIndex(c=>c.includes(a[0])&&c.includes(a[1]));s[3][i]=+(ec[s[2][i]][0]!==a[0]);}return s;}
function face(s){let a=Array.from({length:54},(_,i)=>colors[i/9|0]);for(let i=0;i<8;i++)for(let j=0;j<3;j++)a[CF[i][(j+s[1][i])%3]]=cc[s[0][i]][j];for(let i=0;i<12;i++)for(let j=0;j<2;j++)a[EF[i][(j+s[3][i])%2]]=ec[s[2][i]][j];return a.join('');}
function rank(a){let x=0;for(let i=0;i<a.length;i++){let k=0;for(let j=i+1;j<a.length;j++)k+=a[j]<a[i];x=x*(a.length-i)+k;}return x;}
function unrank(x,n){let a=id(n),r=[],ds=[];for(let i=1;i<=n;i++){ds.unshift(x%i);x=x/i|0;}for(let d of ds)r.push(a.splice(d,1)[0]);return r;}
function ori(a,b){let x=0;for(let i=0;i<a.length-1;i++)x=x*b+a[i];return x;}
function unori(x,n,b){let a=zero(n),sum=0;for(let i=n-2;i>=0;i--){a[i]=x%b;sum+=a[i];x=x/b|0;}a[n-1]=(b-sum%b)%b;return a;}
let masks=[0xf00];for(let x=0;x<4096;x++)if(x!==0xf00&&x.toString(2).replace(/0/g,'').length===4)masks.push(x);let mi=new Int16Array(4096);masks.forEach((x,i)=>mi[x]=i);function slice(s){let x=0;for(let i=0;i<12;i++)if(s[2][i]>=8)x|=1<<i;return mi[x];}
const p2=[0,1,2,4,7,9,10,11,13,16],all=id(18);let T,E,S,C,P,Q,TS,ES,CQ,PQ,TE,CM,PM,MC,MP,CE,PC;
function tab(n,ms,fn){let t=new Uint16Array(n*ms.length);for(let i=0;i<n;i++)for(let j=0;j<ms.length;j++)t[i*ms.length+j]=fn(i,moves[ms[j]]);return t;}
function prune(a,b,na,nb,k){let d=new Uint8Array(na*nb);d.fill(255);d[0]=0;let q=new Int32Array(d.length),end=1;for(let h=0;h<end;h++){let x=q[h],i=x/nb|0,j=x%nb,v=d[x]+1;for(let m=0;m<k;m++){let y=a[i*k+m]*nb+b[j*k+m];if(d[y]===255){d[y]=v;q[end++]=y;}}}return d;}
function init(){T=tab(2187,all,(i,m)=>{let a=unori(i,8,3);return ori(m[0].map((v,j)=>(a[v]+m[1][j])%3),3)});E=tab(2048,all,(i,m)=>{let a=unori(i,12,2);return ori(m[2].map((v,j)=>a[v]^m[3][j]),2)});S=tab(495,all,(i,m)=>{let x=0;for(let j=0;j<12;j++)if(masks[i]>>m[2][j]&1)x|=1<<j;return mi[x]});C=tab(40320,p2,(i,m)=>{let a=unrank(i,8);return rank(m[0].map(v=>a[v]))});P=tab(40320,p2,(i,m)=>{let a=unrank(i,8);return rank(m[2].slice(0,8).map(v=>a[v]))});Q=tab(24,p2,(i,m)=>{let a=unrank(i,4);return rank(m[2].slice(8).map(v=>a[v-8]))});TS=prune(T,S,2187,495,18);ES=prune(E,S,2048,495,18);CQ=prune(C,Q,40320,24,10);PQ=prune(P,Q,40320,24,10);
TE=prune(T,E,2187,2048,18);
const masks8=[15];for(let i=0;i<256;i++)if(i!==15&&i.toString(2).replace(/0/g,'').length===4)masks8.push(i);const ix=new Uint8Array(256);masks8.forEach((m,i)=>ix[m]=i);
MC=tab(70,p2,(i,m)=>{let x=0;for(let j=0;j<8;j++)if(masks8[i]>>m[0][j]&1)x|=1<<j;return ix[x]});MP=tab(70,p2,(i,m)=>{let x=0;for(let j=0;j<8;j++)if(masks8[i]>>m[2][j]&1)x|=1<<j;return ix[x]});
CM=new Uint8Array(40320);PM=new Uint8Array(40320);for(let i=0;i<40320;i++){let a=unrank(i,8),x=0;for(let j=0;j<8;j++)if(a[j]<4)x|=1<<j;CM[i]=PM[i]=ix[x];}
CE=prune(C,MP,40320,70,10);PC=prune(P,MC,40320,70,10);initProbe();initBack();initG1();initCornerDense();initSymBack();initEdge4();
}
const skip=(f,last)=>f===last||f+3===last;const inv=m=>m%3===1?m:m%3===0?m+2:m-2;
// Exact reverse BFS within the phase-two group. Distances and next steps.
let backLo,backHi,backMask,backCount;const BACKDEPTH=8;
const p2inv=p2.map(m=>p2.indexOf(inv(m)));
function bHash(lo,q){let h=(Math.imul(lo,0x9e3779b1)^Math.imul(q+1,0x85ebca6b))>>>0;h^=h>>>16;h=Math.imul(h,0x7feb352d);h^=h>>>15;return h&backMask;}
function bFind(c,p,q){let lo=c*40320+p+1,k=bHash(lo,q);while(backLo[k]){if(backLo[k]===lo&&(backHi[k]&31)===q)return backHi[k]>>>5;k=(k+1)&backMask;}return -1;}
function initBack(){let n=1<<(BACKDEPTH===8?23:21);backLo=new Uint32Array(n);backHi=new Uint16Array(n);backMask=n-1;let qlo=new Uint32Array(n/2),qhi=new Uint8Array(n/2),end=0;
 function add(c,p,q,d,m){let lo=c*40320+p+1,k=bHash(lo,q);while(backLo[k]){if(backLo[k]===lo&&(backHi[k]&31)===q)return;k=(k+1)&backMask;}if(backCount>=n*.8)throw Error("table full "+backCount);backLo[k]=lo;backHi[k]=q|(d<<5)|(m<<9);if(d<BACKDEPTH){qlo[end]=lo-1;qhi[end++]=q|(d<<5);}backCount++;}
 backCount=0;add(0,0,0,0,0);for(let h=0;h<end;h++){let x=qlo[h],c=x/40320|0,p=x%40320,q=qhi[h]&31,d=(qhi[h]>>>5)+1,ci=c*10,pi=p*10,qi=q*10;for(let m=0;m<10;m++)add(C[ci+m],P[pi+m],Q[qi+m],d,p2inv[m]);}if(backCount>n*.8)throw Error('table load');
}
function bTail(c,p,q,r){let a=[];while(r&15){let m=r>>>4;a.push(p2[m]);c=C[c*10+m];p=P[p*10+m];q=Q[q*10+m];r=bFind(c,p,q);if(r<0)throw Error('bad back table');}return a;}
function h1(t,e,z){return Math.max(TS[t*495+z],ES[e*495+z],TE[t*2048+e],gh(t,e,z));}
function h2(c,p,q){return Math.max(CQ[c*24+q],PQ[p*24+q],CE[c*70+PM[p]],PC[p*70+CM[c]]);}
// Fast phase-one state tracking: rank three four-edge subsets and merge in phase two.
let C18,E4,pos4,merge,small8,q4;
const pc12=new Uint8Array(4096);for(let i=1;i<4096;i++)pc12[i]=pc12[i>>1]+(i&1);
function rank4(a){let u=0,x=0;for(let i=0;i<4;i++){let p=a[i];x=x*(12-i)+p-pc12[u&((1<<p)-1)];u|=1<<p;}return x;}
function unrank4(x){let a=[],ds=[],u=id(12);for(let i=3;i>=0;i--){ds[i]=x%(12-i);x=x/(12-i)|0;}for(let i=0;i<4;i++)a.push(u.splice(ds[i],1)[0]);return a;}
function initProbe(){C18=tab(40320,all,(i,m)=>{let a=unrank(i,8);return rank(m[0].map(v=>a[v]));});const invp=moves.map(m=>id(12).map(i=>m[2].indexOf(i)));E4=new Uint16Array(11880*18);small8=new Int16Array(11880);small8.fill(-1);q4=new Int16Array(11880);q4.fill(-1);let j=0;for(let i=0;i<11880;i++){let a=unrank4(i);if(a.every(x=>x<8))small8[i]=j++;if(a.every(x=>x>=8)){let b=[];for(let k=0;k<4;k++)b[a[k]-8]=k;q4[i]=rank(b);}for(let m=0;m<18;m++)E4[i*18+m]=rank4(a.map(x=>invp[m][x]));}merge=new Uint16Array(1680*1680);for(let i=0;i<40320;i++){let a=unrank(i,8),x=[],y=[];for(let j=0;j<8;j++)if(a[j]<4)x[a[j]]=j;else y[a[j]-4]=j;merge[small8[rank4(x)]*1680+small8[rank4(y)]]=i;}}
function coord(s){return [ori(s[1],3),ori(s[3],2),slice(s),rank(s[0]),...Array.from({length:3},(_,g)=>rank4([0,1,2,3].map(i=>s[2].indexOf(g*4+i))))];}
const cut1=(t,e,z,d)=>d<=GDEPTH+1?gh(t,e,z)>=d:TS[t*495+z]>=d||ES[e*495+z]>=d||TE[t*2048+e]>=d;
const cut2=(c,p,q,d)=>CQ[c*24+q]>=d||PQ[p*24+q]>=d||CE[c*70+PM[p]]>=d||PC[p*70+CM[c]]>=d;
function solveCoord(root,budget,limit,depth,phase2Max=18,first=false){let best=null,path=[],tail=[],nodes=0,stop=false,max=limit,estimate=99;
function dfs2(c,p,q,d,last){if(d<=BACKDEPTH){let r=bFind(c,p,q);if(r>=0&&(r&15)<=d){tail.push(...bTail(c,p,q,r));return true;}return false;}let ci=c*10,pi=p*10,qi=q*10;for(let j=0;j<10;j++){let m=p2[j],f=m/3|0;if(skip(f,last))continue;if(++nodes>budget){stop=true;return false;}let a=C[ci+j],b=P[pi+j],z=Q[qi+j];if(cut2(a,b,z,d))continue;tail.push(m);if(dfs2(a,b,z,d-1,f))return true;tail.pop();if(stop)return false;}return false;}
function phase2(c,a,b,e,last){let p=merge[small8[a]*1680+small8[b]],q=q4[e];if(q<0||small8[a]<0||small8[b]<0)throw Error('bad subgroup');let min=h2(c,p,q);estimate=Math.min(estimate,path.length+min);let end=Math.min(phase2Max,max-path.length);if(end<min)return;let r=bFind(c,p,q);if(r>=0&&(r&15)<=end){best=path.concat(bTail(c,p,q,r));max=best.length-1;if(first)stop=true;return;}min=Math.max(min,BACKDEPTH+1);for(let d=min;d<=end;d++){tail=[];if(dfs2(c,p,q,d,last)){best=path.concat(tail);max=best.length-1;if(first)stop=true;return;}if(stop)return;}}
function dfs1(t,e,z,c,a,b,g,d,last){if(!d){if(!t&&!e&&!z)phase2(c,a,b,g,last);return;}let ti=t*18,ei=e*18,zi=z*18,ci=c*18,ai=a*18,bi=b*18,gi=g*18;for(let m=0;m<18;m++){let f=m/3|0;if(skip(f,last))continue;if(++nodes>budget){stop=true;return;}let tt=T[ti+m],ee=E[ei+m],zz=S[zi+m];if(cut1(tt,ee,zz,d))continue;if(d===1&&p2.includes(m))continue;path.push(m);dfs1(tt,ee,zz,C18[ci+m],E4[ai+m],E4[bi+m],E4[gi+m],d-1,f);path.pop();if(stop)return;}}
let lower=h1(...root),ds=depth===undefined?Array.from({length:Math.max(0,Math.min(15,limit)-lower+1)},(_,i)=>lower+i):[depth];for(let d of ds){if(d<lower||d>max)continue;dfs1(...root,d,-1);if(stop||best&&best.length<=d+1)break;}return {best,nodes,estimate};}
function solve(s,budget=1000000,limit=25){return solveCoord(coord(s),budget,limit,undefined).best;}
function invert(s){let a=solved();for(let i=0;i<8;i++){a[0][s[0][i]]=i;a[1][s[0][i]]=(3-s[1][i])%3;}for(let i=0;i<12;i++){a[2][s[2][i]]=i;a[3][s[2][i]]=s[3][i];}return a;}
// Proper 120-degree spatial rotation cycles the three opposite-face axes.
const geom=[];for(let f=0;f<6;f++)for(let r=0;r<3;r++)for(let c=0;c<3;c++){let x=c-1,y=1-r;geom.push([[x,1,r-1,0,1,0],[1,y,-x,1,0,0],[x,y,1,0,0,1],[x,-1,1-r,0,-1,0],[-1,y,x,-1,0,0],[-x,y,-1,0,0,-1]][f]);}
const rot=geom.map(a=>geom.findIndex(b=>b.join()=== [a[1],a[2],a[0],a[4],a[5],a[3]].join()));
const rf=[1,2,0,4,5,3];
function rotate(s){let a=face(s),b=[];for(let i=0;i<54;i++)b[rot[i]]=colors[rf[colors.indexOf(a[i])]];return parse(b.join(''));}
function simplify(a){let r=[];for(let m of a){let f=m/3|0,v=m%3+1,axis=f%3,k=r.length-1;while(k>=0&&(r[k]/3|0)%3===axis){if((r[k]/3|0)===f){v=(v+r[k]%3+1)%4;r.splice(k,1);break;}k--;}if(v)r.push(f*3+v-1);}return r;}
function left(s,m){return invert(apply(invert(s),inv(m)));}
function baseline(s,budget=6500000,variant=2){let best=null,a=s,states=[];for(let k=0;k<3;k++){for(let rev=0;rev<2;rev++){let t=rev?invert(a):a,root=coord(t);states.push({s:t,root,k,rev,h:h1(...root),pre:[]});}a=rotate(a);}
function take(b,x){if(!b)return;b=simplify(b.concat(x.pre));if(x.rev)b=b.reverse().map(inv);for(let j=0;j<x.k;j++)b=b.map(m=>rf.indexOf(m/3|0)*3+m%3);if(!best||b.length<best.length)best=b;}
for(let x of states){let r=solveCoord(x.root,Math.max(100000,budget/4),best?best.length-1:28,undefined,18,!best);take(r.best,x);}
if(!best){let r=solveCoord(states[0].root,100000000,30,undefined,20,true);take(r.best,states[0]);}if(!best)throw Error('fallback exhausted');if(best.length<=14)return best;if(best.length===15)budget=Math.floor(budget*.6);if(best.length===16)budget=Math.floor(budget*.85);
const prem=[3,5,6,8,12,14,15,17],tasks=states.slice();for(let x of states)for(let m of prem){let s=left(x.s,m),root=coord(s);tasks.push({...x,s,root,h:h1(...root),pre:[m]});}
for(let x of states)for(let m of prem)for(let n of prem){if(skip(n/3|0,m/3|0))continue;let s=left(left(x.s,m),n),root=coord(s);tasks.push({...x,s,root,h:h1(...root),pre:[n,m]});}
tasks.sort((a,b)=>a.h+a.pre.length-b.h-b.pre.length);let remain=budget*6;
function probe(tasks,work,div,extras){let left=Math.min(work,remain);for(let extra of extras){if(extra)tasks.sort((a,b)=>Math.min((a.est??99)+1,a.h+a.pre.length+11)-Math.min((b.est??99)+1,b.h+b.pre.length+11)||a.h+a.pre.length-b.h-b.pre.length);for(let x of tasks){let d=x.h+extra,lim=best.length-1-x.pre.length;if(d>lim||d>16||best.length<=14)continue;let quota=Math.min(left,Math.max(1000,Math.floor(budget/div))*(extra+1));if(quota<100)break;let r=solveCoord(x.root,quota,lim,d,18);left-=r.nodes;remain-=r.nodes;if(r.estimate<99)x.est=Math.min(x.est??99,r.estimate+x.pre.length);take(r.best,x);if(left<=0||remain<=0)break;}if(left<=0||remain<=0)break;}}
probe(tasks,budget*3.2,64,[0,1,2,3,4]);
let beamTasks=[];for(let x of states){let beam=[x];for(let depth=1;depth<=6;depth++){let next=[],seen=new Set;for(let y of beam)for(let m=0;m<18;m++){if(y.pre.length&&skip(m/3|0,y.pre[0]/3|0))continue;let z=left(y.s,m),root=coord(z),h=h1(...root),pre=[m,...y.pre];if(h+depth>=best.length)continue;let key=root.join(',');if(seen.has(key))continue;seen.add(key);next.push({...x,s:z,root,h,pre});}next.sort((a,b)=>a.h-b.h);beam=next.slice(0,64);if(depth>=2)for(let y of beam)if(!p2.includes(y.pre[0]))beamTasks.push(y);}}
beamTasks.sort((a,b)=>a.h+a.pre.length-b.h-b.pre.length||b.pre.length-a.pre.length);probe(beamTasks,budget*2.0,80,[0,1,2,3]);
probe(states,remain,8,[1,2,3,4,5]);return best;}
// Sixteen UD-axis preserving symmetries; truncated exact phase-1 distance.
let G1,GClass,GNorm,GTw,GSym,GSRot,GERot,GEDelta,GKey;const GDEPTH=8;
function initG1(){
 const gm=new Map(geom.map((v,i)=>[v.join(),i])),sy=[];
 for(let p of [[0,1,2],[2,1,0]])for(let a of [1,-1])for(let b of [1,-1])for(let c of [1,-1]){let sg=[a,b,c],det=(p[0]===0?1:-1)*a*b*c,fm=geom.map(v=>gm.get(p.map((x,i)=>v[x]*sg[i]).concat(p.map((x,i)=>v[x+3]*sg[i])).join())),cp=[],ep=[],eo=[];for(let i=0;i<8;i++){let v=fm[CF[i][0]],j=CF.findIndex(x=>x.includes(v));if(CF[j][0]!==v)throw Error('corner symmetry');cp[i]=j;}for(let i=0;i<12;i++){let v=fm[EF[i][0]],j=EF.findIndex(x=>x.includes(v));ep[i]=j;eo[i]=EF[j].indexOf(v);}sy.push({cp,ep,eo,det,fm,fc:all.slice(0,6).map(f=>fm[9*f+4]/9|0)});}
 GSym=sy;let rinv=sy.map(s=>sy.findIndex(r=>r.ep.every((v,i)=>s.ep[v]===i)&&r.cp.every((v,i)=>s.cp[v]===i)));
 GTw=new Uint16Array(16*2187);GSRot=new Uint16Array(16*495);GERot=new Uint16Array(16*2048);GEDelta=new Uint16Array(16*495);
 for(let r=0;r<16;r++){let s=sy[r];for(let t=0;t<2187;t++){let a=unori(t,8,3),b=zero(8);for(let i=0;i<8;i++)b[s.cp[i]]=s.det===1?a[i]:(3-a[i])%3;GTw[r*2187+t]=ori(b,3);}for(let e=0;e<2048;e++){let a=unori(e,12,2),b=zero(12);for(let i=0;i<12;i++)b[s.ep[i]]=a[i];GERot[r*2048+e]=ori(b,2);}for(let z=0;z<495;z++){let mask=masks[z],dest=0,a=zero(12);for(let i=0;i<12;i++){let selected=mask>>i&1;if(selected)dest|=1<<s.ep[i];a[s.ep[i]]=s.eo[i]^s.eo[selected?8:0];}GSRot[r*495+z]=mi[dest];GEDelta[r*495+z]=ori(a,2);}}
 function tr(e,z,r){return (GERot[r*2048+e]^GEDelta[r*495+z])*495+GSRot[r*495+z];}
 GClass=new Uint16Array(2048*495);GClass.fill(65535);GNorm=new Uint8Array(2048*495);let reps=[],stabs=[];
 for(let x=0;x<GClass.length;x++){if(GClass[x]!==65535)continue;let cl=reps.length,e=x/495|0,z=x%495;reps.push(x);for(let r=0;r<16;r++){let y=tr(e,z,r);if(y===x&&r!==0)(stabs[cl]??=[]).push(r);if(GClass[y]===65535){GClass[y]=cl;GNorm[y]=rinv[r];}}}
 const n=reps.length;if(n!==64430)throw Error('unexpected G1 classes '+n);
 let mc=new Uint32Array(n*18),mr=new Uint8Array(n*18);for(let i=0;i<n;i++){let x=reps[i],e=x/495|0,z=x%495;for(let m=0;m<18;m++){let k=i*18+m,y=E[e*18+m]*495+S[z*18+m];mc[k]=GClass[y]*2187;mr[k]=GNorm[y];}}
 // Store distance+1; 0 is a conservative lower bound of GDEPTH+1.
 const d=new Uint8Array(Math.ceil(n*2187/2)),q=new Uint32Array(GDEPTH===9?10000000:1000000);let end=0,count=0;
 function get(k){return (d[k>>>1]>>>((k&1)*4))&15;}function set(k,v){d[k>>>1]|=v<<((k&1)*4);}function put(cl,base,t,v){let k=base+t;if(get(k))return;set(k,v);count++;if(v<=GDEPTH){if(end===q.length)throw Error('G1 queue full');q[end++]=k;}let ss=stabs[cl];if(ss)for(let r of ss){let y=base+GTw[r*2187+t];if(!get(y)){set(y,v);count++;if(v<=GDEPTH){if(end===q.length)throw Error('G1 queue full');q[end++]=y;}}}}
 put(0,0,0,1);for(let h=0;h<end;h++){let x=q[h],cl=x/2187|0,t=x%2187,v=get(x)+1,ci=cl*18,ti=t*18;for(let m=0;m<18;m++){let k=ci+m,b=mc[k],tt=GTw[mr[k]*2187+T[ti+m]];if(!get(b+tt))put(b/2187|0,b,tt,v);}}
 G1=d;GKey=new Uint32Array(GClass.length);for(let i=0;i<GKey.length;i++)GKey[i]=(GClass[i]*2187)|(GNorm[i]<<28);GClass=null;GNorm=null;
}
function gh(t,e,z){let k=GKey[e*495+z],i=(k&0xfffffff)+GTw[(k>>>28)*2187+t],v=(G1[i>>>1]>>>((i&1)*4))&15;return (v||GDEPTH+2)-1;}
function checkG1(s){let a=face(s),t=ori(s[1],3),e=ori(s[3],2),z=slice(s),h=gh(t,e,z);for(let r=0;r<16;r++){let sy=GSym[r],b=[];for(let i=0;i<54;i++)b[sy.fm[i]]=colors[sy.fc[colors.indexOf(a[i])]];let x=parse(b.join(''));if(ori(x[1],3)!==GTw[r*2187+t]||ori(x[3],2)!==(GERot[r*2048+e]^GEDelta[r*495+z])||slice(x)!==GSRot[r*495+z]||gh(...coord(x))!==h)throw Error('symmetry check '+r);}}

const rotm=all.map(m=>rf[m/3|0]*3+m%3),rotm2=rotm.map(m=>rotm[m]);
const PERM3=[[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]];
const sym=[];const gmap=new Map(geom.map((a,i)=>[a.join(),i]));
for(let p of PERM3)for(let x of [1,-1])for(let y of [1,-1])for(let z of [1,-1]){let sg=[x,y,z],det=1;for(let i=0;i<3;i++)for(let j=i+1;j<3;j++)if(p[i]>p[j])det=-det;let sign=det*x*y*z;let fm=geom.map(a=>gmap.get(p.map((v,i)=>a[v]*sg[i]).concat(p.map((v,i)=>a[v+3]*sg[i])).join()));let cp=[],co=[],ep=[],eo=[];for(let i=0;i<8;i++){let a=fm[CF[i][0]],k=CF.findIndex(q=>q.includes(a));cp[i]=k;co[i]=CF[k].indexOf(a);}for(let i=0;i<12;i++){let a=fm[EF[i][0]],k=EF.findIndex(q=>q.includes(a));ep[i]=k;eo[i]=EF[k].indexOf(a);}sym.push({cp,co,ep,eo,sign,fm:all.slice(0,6).map(f=>fm[9*f+4]/9|0)});}
const invsym=sym.map(r=>sym.findIndex(q=>r.cp.every((v,i)=>q.cp[v]===i)));
let cornerDB,cornerClass,cornerNorm,cornerDelta,twRot,twAdd,edgeDB,edgeClass,edgeNorm,edgeDelta,edgeMoves,edgeRot,diag,epInv;
function rotatePerm(a,r){let b=[];for(let i=0;i<8;i++)b[r.cp[i]]=r.cp[a[i]];return b;}
function twistDelta(a,r){let b=zero(8);for(let i=0;i<8;i++)b[r.cp[i]]=(r.co[i]-r.co[a[i]]+3)%3;return ori(b,3);}
let cornerReps,cornerStabs;
function initCorner(){

 twRot=new Uint16Array(48*2187);for(let r=0;r<48;r++)for(let t=0;t<2187;t++){let a=unori(t,8,3),b=[];for(let i=0;i<8;i++)b[sym[r].cp[i]]=sym[r].sign===1?a[i]:(3-a[i])%3;twRot[r*2187+t]=ori(b,3);}
 twAdd=new Uint16Array(2187*2187);for(let a=0;a<2187;a++)for(let b=0;b<2187;b++){let x=a,y=b,w=1,v=0;for(let k=0;k<7;k++){v+=((x%3+y%3)%3)*w;x=x/3|0;y=y/3|0;w*=3;}twAdd[a*2187+b]=v;}
 cornerClass=new Uint16Array(40320);cornerClass.fill(65535);cornerNorm=new Uint8Array(40320);cornerDelta=new Uint16Array(40320);let reps=[],stabs=[];
 for(let i=0;i<40320;i++){if(cornerClass[i]!==65535)continue;let a=unrank(i,8),cl=reps.length;reps.push(i);for(let r=0;r<48;r++){let b=rotatePerm(a,sym[r]),j=rank(b),rr=invsym[r];if(j===i&&r!==0)(stabs[cl]??=[]).push([r,twistDelta(a,sym[r])]);if(cornerClass[j]===65535){cornerClass[j]=cl;cornerNorm[j]=rr;cornerDelta[j]=twistDelta(b,sym[rr]);}}}
 let n=reps.length,cc=new Uint32Array(n*18),cr=new Uint8Array(n*18),cd=new Uint16Array(n*18);for(let i=0;i<n;i++)for(let m=0;m<18;m++){let j=C18[reps[i]*18+m],k=i*18+m;cc[k]=cornerClass[j]*2187;cr[k]=cornerNorm[j];cd[k]=cornerDelta[j];}
 let d=new Uint8Array(n*2187);d.fill(255);let queue=new Uint32Array(d.length),end=1;d[0]=0;
 function put(cl,base,t,v){let k=base+t;if(d[k]!==255)return;d[k]=v;queue[end++]=k;let ss=stabs[cl];if(ss)for(let [r,off] of ss){let z=base+twAdd[twRot[r*2187+t]*2187+off];if(d[z]===255){d[z]=v;queue[end++]=z;}}}
 for(let h=0;h<end;h++){let x=queue[h],cl=x/2187|0,t=x%2187,v=d[x]+1,ci=cl*18,ti=t*18;for(let m=0;m<18;m++){let k=ci+m,b=cc[k],tt=twAdd[twRot[cr[k]*2187+T[ti+m]]*2187+cd[k]];if(d[b+tt]===255)put(b/2187|0,b,tt,v);}}
 if(end!==d.length)throw Error('corner DB incomplete '+end+'/'+d.length);cornerDB=d;cornerReps=reps;cornerStabs=stabs;
}

let cornerDense;function initCornerDense(){initCorner();cornerDense=new Uint8Array(40320*2187/2);for(let c=0;c<40320;c++){let k=cornerClass[c]*2187,r=cornerNorm[c]*2187,off=cornerDelta[c],base=c*2187;for(let t=0;t<2187;t++){let j=base+t;cornerDense[j>>>1]|=cornerDB[k+twAdd[twRot[r+t]*2187+off]]<<((j&1)*4);}}cornerDB=null;}function ch(c,t){let x=c*2187+t;return cornerDense[x>>>1]>>>((x&1)*4)&15;}


// Full-cube reverse BFS modulo all 48 spatial symmetries. The three edge groups
// are the four edges in each of the coordinate planes, so every symmetry permutes groups.
const groups=[[0,2,4,6],[1,3,5,7],[8,9,10,11]];
let symGroup,symRank,symEDelta,symERot,symCompose,symMoves;
let syLo,syHi,syVal,syMask,syCount;
let canC,canT,canE,canA,canB,canG,canR;
let er=[0,0,0],eeRot=0;
function coordAxis(s){return [ori(s[1],3),ori(s[3],2),slice(s),rank(s[0]),...groups.map(g=>rank4(g.map(i=>s[2].indexOf(i))))];}
function initFullSym(){
 symGroup=new Uint8Array(48*3);symRank=new Uint16Array(48*3*11880);symEDelta=new Uint16Array(symRank.length);symERot=new Uint16Array(48*2048);symCompose=new Uint8Array(48*48);symMoves=new Uint8Array(48*18);
 for(let r=0;r<48;r++){
  let sr=sym[r];for(let m=0;m<18;m++)symMoves[r*18+m]=sr.fm[m/3|0]*3+(sr.sign===1?m%3:2-m%3);
  for(let q=0;q<48;q++){let k=sym.findIndex(x=>x.cp.every((v,i)=>v===sr.cp[sym[q].cp[i]]));if(k<0)throw Error('sym composition');symCompose[r*48+q]=k;}
  for(let e=0;e<2048;e++){let a=unori(e,12,2),v=[];for(let i=0;i<12;i++)v[sr.ep[i]]=a[i]^sr.eo[i];symERot[r*2048+e]=ori(v,2);}
  for(let g=0;g<3;g++){
   let dest=groups.findIndex(x=>groups[g].every(v=>x.includes(sr.ep[v])));if(dest<0)throw Error('sym group');symGroup[r*3+g]=dest;
   let perm=groups[g].map(v=>groups[dest].indexOf(sr.ep[v]));let base=(r*3+g)*11880;
   for(let p=0;p<11880;p++){let a=unrank4(p),v=[],bits=0;for(let j=0;j<4;j++){let d=sr.ep[a[j]];v[perm[j]]=d;if(sr.eo[groups[g][j]]&&d<11)bits|=1<<(10-d);}symRank[base+p]=rank4(v);symEDelta[base+p]=bits;}
  }
 }
 // Verify transformations of complete random cubie states against an independent sticker transform.
 for(let k=0;k<12;k++){let s=solved();for(let i=0;i<13;i++)s=apply(s,(k*7+i*11+i*i)%18);let [t,e,z,c,a,b,g]=coordAxis(s);for(let r=0;r<48;r++){
  // The coordinate transform must commute with the corresponding move.
  let v=transformEdge(r,e,a,b,g),m=(k*13+r)%18,mm=symMoves[r*18+m],f1=transformEdge(r,E[e*18+m],E4[a*18+m],E4[b*18+m],E4[g*18+m]);
  if(f1[0]!==E[v[0]*18+mm]||f1[1]!==E4[v[1]*18+mm]||f1[2]!==E4[v[2]*18+mm]||f1[3]!==E4[v[3]*18+mm])throw Error('edge sym move '+r);
 }}
}
function transE(r,e,a,b,g){let k=r*3,base=k*11880,x=base+a,y=base+11880+b,z=base+23760+g;er[symGroup[k]]=symRank[x];er[symGroup[k+1]]=symRank[y];er[symGroup[k+2]]=symRank[z];eeRot=symERot[r*2048+e]^symEDelta[x]^symEDelta[y]^symEDelta[z];}
function transformEdge(r,e,a,b,g){transE(r,e,a,b,g);return [eeRot,...er];}
function canonical(c,t,e,a,b,g){let cl=cornerClass[c],r=cornerNorm[c],ct=twAdd[twRot[r*2187+t]*2187+cornerDelta[c]],rep=cornerReps[cl];transE(r,e,a,b,g);canC=rep;canT=ct;canE=eeRot;canA=er[0];canB=er[1];canG=er[2];canR=r;
 let ss=cornerStabs[cl];if(ss)for(let i=0;i<ss.length;i++){let st=ss[i],tt=twAdd[twRot[st[0]*2187+ct]*2187+st[1]];if(tt>canT)continue;let rr=symCompose[st[0]*48+r];transE(rr,e,a,b,g);if(tt<canT||eeRot<canE||eeRot===canE&&(er[0]<canA||er[0]===canA&&(er[1]<canB||er[1]===canB&&er[2]<canG))){canT=tt;canE=eeRot;canA=er[0];canB=er[1];canG=er[2];canR=rr;}}
}
function symHashSlot(){let x=(Math.imul(canC*2187+canT,0x9e3779b1)^Math.imul(canE,0x85ebca6b)^Math.imul(canA,0xc2b2ae35)^Math.imul(canB,0x27d4eb2f)^Math.imul(canG,0x165667b1))|1;let y=(Math.imul(canC*2187+canT,0x165667b1)^Math.imul(canE,0x9e3779b1)^Math.imul(canA,0x85ebca6b)^Math.imul(canB,0xc2b2ae35)^Math.imul(canG,0x27d4eb2f))>>>0;let k=(x^(x>>>16))&syMask;while(syLo[k]&&(syLo[k]!==(x>>>0)||syHi[k]!==y))k=(k+1)&syMask;return [k,x>>>0,y];}
const SYDEPTH=7;
function initSymBack(){initFullSym();let n=1<<22;syLo=new Uint32Array(n);syHi=new Uint32Array(n);syVal=new Uint8Array(n);syMask=n-1;syCount=0;let queue=new Uint16Array(6*550000),end=0;
 function add(c,t,e,a,b,g,d,m){canonical(c,t,e,a,b,g);let [k,x,y]=symHashSlot();if(syLo[k])return;if(++syCount>n*.8)throw Error('sym table overflow '+syCount);syLo[k]=x;syHi[k]=y;syVal[k]=(d<<5)|symMoves[canR*18+m];if(d<SYDEPTH){let q=end++*6;if(q+5>=queue.length)throw Error('sym queue overflow '+end);queue[q]=canC;queue[q+1]=canT;queue[q+2]=canE;queue[q+3]=canA;queue[q+4]=canB;queue[q+5]=canG;}}
 let [t,e,z,c,a,b,g]=coordAxis(solved());add(c,t,e,a,b,g,0,0);let head=0;for(let d=0;d<SYDEPTH;d++){let limit=end;while(head<limit){let q=head++*6,ci=queue[q]*18,ti=queue[q+1]*18,ei=queue[q+2]*18,ai=queue[q+3]*18,bi=queue[q+4]*18,gi=queue[q+5]*18;for(let m=0;m<18;m++)add(C18[ci+m],T[ti+m],E[ei+m],E4[ai+m],E4[bi+m],E4[gi+m],d+1,inv(m));}}
 // Deterministic check: thousands of distinct depth-seven scrambles must be recovered.
 for(let i=0;i<512;i++){let s=solved(),last=-1;for(let j=0;j<7;j++){let m=(i*13+j*11+j*j*3)%18;while(skip(m/3|0,last))m=(m+3)%18;last=m/3|0;s=apply(s,m);}let [t,e,z,c,a,b,g]=coordAxis(s),p=symTail(c,t,e,a,b,g,7);if(!p)throw Error('reverse missing');let x=s;for(let m of p)x=apply(x,m);if(face(x)!==face(solved()))throw Error('reverse invalid');}
}
function symFind(c,t,e,a,b,g){canonical(c,t,e,a,b,g);let [k]=symHashSlot();return syLo[k]?syVal[k]:-1;}
function symTail(c,t,e,a,b,g,limit){let q=symFind(c,t,e,a,b,g);if(q<0||(q>>>5)>limit)return null;let ans=[],d=q>>>5;while(d){let m=symMoves[invsym[canR]*18+(q&31)];ans.push(m);c=C18[c*18+m];t=T[t*18+m];e=E[e*18+m];a=E4[a*18+m];b=E4[b*18+m];g=E4[g*18+m];q=symFind(c,t,e,a,b,g);if(q<0||(q>>>5)!==--d)return null;}return ans;}
// Three oriented four-edge databases cheaply rank states near the exact reverse frontier.
let e4pos,e4flip,e4d,eoBits;
function initEdge4(){e4pos=new Uint8Array(11880*4);e4flip=new Uint8Array(11880*18);eoBits=new Uint16Array(2048);for(let e=0;e<2048;e++){let a=unori(e,12,2),v=0;for(let j=0;j<12;j++)v|=a[j]<<j;eoBits[e]=v;}
 for(let p=0;p<11880;p++){let a=unrank4(p);e4pos.set(a,p*4);for(let m=0;m<18;m++){let v=0;for(let j=0;j<4;j++)v|=moves[m][3][moves[m][2].indexOf(a[j])]<<j;e4flip[p*18+m]=v;}}
 e4d=groups.map(g=>{let d=new Uint8Array(11880*16);d.fill(255);let q=new Uint32Array(d.length),end=1,home=rank4(g)*16;d[home]=0;q[0]=home;for(let i=0;i<end;i++){let x=q[i],p=x>>>4,b=x&15,v=d[x]+1;for(let m=0;m<18;m++){let y=(E4[p*18+m]<<4)|(b^e4flip[p*18+m]);if(d[y]===255){d[y]=v;q[end++]=y;}}}return d;});}
function e4h(g,p,e){let i=p*4,b=eoBits[e],bits=(b>>>e4pos[i]&1)|((b>>>e4pos[i+1]&1)<<1)|((b>>>e4pos[i+2]&1)<<2)|((b>>>e4pos[i+3]&1)<<3);return e4d[g][p*16+bits];}
function symBeam(s,inc,width=24000){if(inc.length<=14)return inc;let best=inc,root=coordAxis(s),r2=coord(rotate(s)),r3=coord(rotate(rotate(s))),stride=16,maxN=width*18,curr=new Uint32Array(width*stride),next=new Uint32Array(maxN*stride),link=new Int32Array(maxN),heads=new Int32Array(512),tails=new Int32Array(512),counts=new Uint32Array(512),hn=1<<Math.ceil(Math.log2(maxN*2)),stamp=new Uint32Array(hn),hashes=new Uint32Array(hn),mask=hn-1,generation=0,home=face(solved());
 function decode(a,b,n){let out=[];for(let i=0;i<n;i++)out.push(((i<6?a:b)>>>((i%6)*5))&31);return out;}
 function check(p){p=simplify(p);if(p.length>=best.length)return;let x=s;for(let m of p)x=apply(x,m);if(face(x)===home)best=p;}
 // Search from the original and inverse states. Every viable reverse match is verified.
 for(let rev=0;rev<2;rev++){
  let start=rev?invert(s):s;root=coordAxis(start);r2=coord(rotate(start));r3=coord(rotate(rotate(start)));curr.set(root.concat(r2.slice(0,3),r3.slice(0,3),[0,0,6]));let cnt=1;
  for(let depth=1;depth<=Math.min(11,best.length-1);depth++){
   generation++;heads.fill(-1);tails.fill(-1);counts.fill(0);let nn=0,shift=((depth-1)%6)*5,rem=best.length-depth-1;
   for(let i=0;i<cnt;i++){let j=i*stride,t=curr[j],e=curr[j+1],z=curr[j+2],c=curr[j+3],a=curr[j+4],b=curr[j+5],g=curr[j+6],u=curr[j+7],v=curr[j+8],w=curr[j+9],x=curr[j+10],y=curr[j+11],l=curr[j+12],p0=curr[j+13],p1=curr[j+14],last=curr[j+15];let ti=t*18,ei=e*18,zi=z*18,ci=c*18,ai=a*18,bi=b*18,gi=g*18,ui=u*18,vi=v*18,wi=w*18,xi=x*18,yi=y*18,li=l*18;
    for(let m=0;m<18;m++){let f=m/3|0;if(skip(f,last))continue;let tt=T[ti+m],ee=E[ei+m],zz=S[zi+m],cc=C18[ci+m],hc=ch(cc,tt);if(hc>rem)continue;let h=gh(tt,ee,zz);if(h>rem)continue;let m2=rotm[m],uu=T[ui+m2],vv=E[vi+m2],ww=S[wi+m2],h2=gh(uu,vv,ww);if(h2>rem)continue;let m3=rotm2[m],xx=T[xi+m3],yy=E[yi+m3],ll=S[li+m3],h3=gh(xx,yy,ll);if(h3>rem)continue;let aa=E4[ai+m],bb=E4[bi+m],gg=E4[gi+m],ha=e4h(0,aa,ee),hb=e4h(1,bb,ee),hg=e4h(2,gg,ee),mx=Math.max(h,h2,h3,hc,ha,hb,hg);if(mx>rem)continue;
     let q0=p0,q1=p1;if(depth<=6)q0|=m<<shift;else q1|=m<<shift;
     if(mx<=7){let tail=symTail(cc,tt,ee,aa,bb,gg,Math.min(7,rem));if(tail){let p=decode(q0,q1,depth).concat(tail);check(rev?p.reverse().map(inv):p);continue;}}
     if(depth>=Math.min(11,best.length-1))continue;let val=5*mx+2*(h+h2+h3)+3*hc+ha+hb+hg;if(counts[val]>=width)continue;let hash=(Math.imul(cc*2187+tt,0x9e3779b1)^Math.imul(ee,0x85ebca6b)^Math.imul(aa,0xc2b2ae35)^Math.imul(bb,0x27d4eb2f)^Math.imul(gg,0x165667b1))>>>0,k=hash&mask;while(stamp[k]===generation&&hashes[k]!==hash)k=(k+1)&mask;if(stamp[k]===generation)continue;stamp[k]=generation;hashes[k]=hash;
     let ix=nn++,o=ix*stride;next[o]=tt;next[o+1]=ee;next[o+2]=zz;next[o+3]=cc;next[o+4]=aa;next[o+5]=bb;next[o+6]=gg;next[o+7]=uu;next[o+8]=vv;next[o+9]=ww;next[o+10]=xx;next[o+11]=yy;next[o+12]=ll;next[o+13]=q0;next[o+14]=q1;next[o+15]=f;link[ix]=-1;if(heads[val]===-1)heads[val]=ix;else link[tails[val]]=ix;tails[val]=ix;counts[val]++;
    }
   }
   cnt=0;for(let h=0;h<512&&cnt<width;h++)for(let k=heads[h];k!==-1&&cnt<width;k=link[k])curr.set(next.subarray(k*stride,(k+1)*stride),cnt++*stride);if(!cnt||best.length<=14)break;
  }
 }
 return best;
}
function exactRewrite(s,inc){let best=inc,home=face(solved());function take(p){p=simplify(p);if(p.length>=best.length)return false;let x=s;for(let m of p)x=apply(x,m);if(face(x)!==home)return false;best=p;return true;}
 // Solve any substring of the incumbent from both ends. Exact seven-move tails,
 // with two- or three-move prefixes, provide a bounded local optimality test.
 for(let pass=0;pass<3&&best.length>14;pass++){let changed=false;
  outer:for(let len=Math.min(11,best.length);len>=6;len--)for(let i=0;i+len<=best.length;i++){
   let u=solved();for(let j=i;j<i+len;j++)u=apply(u,best[j]);u=invert(u);let root=coordAxis(u),path=[];
   function search(t,e,z,c,a,b,g,d,last){let p=symTail(c,t,e,a,b,g,Math.min(7,len-path.length-1));if(p&&path.length+p.length<len)return path.concat(p);if(!d)return null;for(let m=0;m<18;m++){let f=m/3|0;if(skip(f,last))continue;let tt=T[t*18+m],ee=E[e*18+m],zz=S[z*18+m],cc=C18[c*18+m];if(ch(cc,tt)>len-path.length-2||gh(tt,ee,zz)>len-path.length-2)continue;path.push(m);let q=search(tt,ee,zz,cc,E4[a*18+m],E4[b*18+m],E4[g*18+m],d-1,f);path.pop();if(q)return q;}return null;}
   let p=search(...root,Math.min(3,Math.max(0,len-8)),-1);if(p&&take(best.slice(0,i).concat(p,best.slice(i+len)))){changed=true;break outer;}
  }if(!changed)break;
 }return best;
}
function ensemble(s,budget=2100000,variant=2){let a=baseline(s,budget,variant);a=exactRewrite(s,a);if(a.length>=19)a=symBeam(s,a,12000);else if(a.length===18)a=symBeam(s,a,2000);return exactRewrite(s,a);}
const notation=m=>colors[m/3|0]+['','2',"'"][m%3];
if(require.main===module){init();for(let name of fs.readdirSync('/input').sort()){let s=parse(fs.readFileSync('/input/'+name+'/cube.txt','utf8').trim()),a=ensemble(s);if(!a)throw Error('no solution');fs.mkdirSync('/output/'+name,{recursive:true});fs.writeFileSync('/output/'+name+'/solution.txt',a.map(notation).join(' ')+'\n');}}
module.exports={init,solve,ensemble,apply,solved,face,parse,notation,rotate};

module.exports.checkG1=checkG1;module.exports.gh=gh;
