/*
Derived in part from min2phase.js (https://github.com/cs0x7f/min2phase.js), used under the MIT license. Modified to support deterministic search work limits.

Copyright (c) 2023 Chen Shuang

    Permission is hereby granted, free of charge, to any person obtaining a copy
    of this software and associated documentation files (the "Software"), to deal
    in the Software without restriction, including without limitation the rights
    to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
    copies of the Software, and to permit persons to whom the Software is
    furnished to do so, subject to the following conditions:

    The above copyright notice and this permission notice shall be included in all
    copies or substantial portions of the Software.

    THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
    IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
    FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
    AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
    LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
    OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
    SOFTWARE.
*/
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
function init(){T=tab(2187,all,(i,m)=>{let a=unori(i,8,3);return ori(m[0].map((v,j)=>(a[v]+m[1][j])%3),3)});E=tab(2048,all,(i,m)=>{let a=unori(i,12,2);return ori(m[2].map((v,j)=>a[v]^m[3][j]),2)});S=tab(495,all,(i,m)=>{let x=0;for(let j=0;j<12;j++)if(masks[i]>>m[2][j]&1)x|=1<<j;return mi[x]});initProbe();initG1();initCornerDense();initSymBack();initEdge4();initJoint();initEJ();initEP();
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
const ur4Cache=new Array(11880);function unrank4(x){if(ur4Cache[x])return ur4Cache[x];let ix=x,a=[],ds=[],u=id(12);for(let i=3;i>=0;i--){ds[i]=x%(12-i);x=x/(12-i)|0;}for(let i=0;i<4;i++)a.push(u.splice(ds[i],1)[0]);return ur4Cache[ix]=a;}
function initProbe(){C18=new Uint16Array(40320*18);let v=new Array(8);for(let i=0;i<40320;i++){let a=unrank(i,8);for(let j=0;j<18;j++){let p=moves[j][0];for(let k=0;k<8;k++)v[k]=a[p[k]];C18[i*18+j]=rank(v);}}const invp=moves.map(m=>id(12).map(i=>m[2].indexOf(i)));E4=new Uint16Array(11880*18);small8=new Int16Array(11880);small8.fill(-1);q4=new Int16Array(11880);q4.fill(-1);let j=0;for(let i=0;i<11880;i++){let a=unrank4(i);if(a.every(x=>x<8))small8[i]=j++;if(a.every(x=>x>=8)){let b=[];for(let k=0;k<4;k++)b[a[k]-8]=k;q4[i]=rank(b);}for(let m=0;m<18;m++)E4[i*18+m]=rank4(a.map(x=>invp[m][x]));}merge=new Uint16Array(1680*1680);for(let i=0;i<40320;i++){let a=unrank(i,8),x=[],y=[];for(let j=0;j<8;j++)if(a[j]<4)x[a[j]]=j;else y[a[j]-4]=j;merge[small8[rank4(x)]*1680+small8[rank4(y)]]=i;}}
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
let G1,GClass,GNorm,GTw,GSym,GSRot,GERot,GEDelta,GKey,GMC,GSMove,GSComp,GTMove;const GDEPTH=8;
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
 GMC=new Uint32Array(mc.length);for(let i=0;i<mc.length;i++)GMC[i]=mc[i]|(mr[i]<<28);
 GSMove=new Uint8Array(16*18);GSComp=new Uint8Array(16*16);GTMove=new Uint16Array(16*18*2187);
 for(let r=0;r<16;r++){for(let m=0;m<18;m++)GSMove[r*18+m]=sy[r].fc[m/3|0]*3+(sy[r].det===1?m%3:2-m%3);for(let q=0;q<16;q++){let k=sy.findIndex(x=>x.fm.every((v,i)=>v===sy[r].fm[sy[q].fm[i]]));if(k<0)throw Error('G1 comp');GSComp[r*16+q]=k;}for(let m=0;m<18;m++)for(let t=0;t<2187;t++)GTMove[(r*18+m)*2187+t]=GTw[r*2187+T[t*18+m]];}
 G1=d;GKey=new Uint32Array(GClass.length);for(let i=0;i<GKey.length;i++)GKey[i]=(GClass[i]*2187)|(GNorm[i]<<28);GClass=null;GNorm=null;for(let i=0;i<2500;i++){let t=(i*527+17)%2187,e=(i*691+3)%2048,z=(i*67+19)%495,k=GKey[e*495+z],r=k>>>28,b=k&0xfffffff,tt=GTw[r*2187+t],c=(b/2187|0)*18;for(let m=0;m<18;m++){let mm=GSMove[r*18+m],kk=GMC[c+mm],rr=kk>>>28,bb=kk&0xfffffff,nt=GTMove[(rr*18+mm)*2187+tt],ix=bb+nt,h=((G1[ix>>>1]>>>((ix&1)*4))&15)||GDEPTH+2;if(h-1!==gh(T[t*18+m],E[e*18+m],S[z*18+m]))throw Error('G1 direct symmetry transition');}}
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
   let v=new Array(4);for(let p=0;p<11880;p++){let a=unrank4(p),bits=0;for(let j=0;j<4;j++){let d=sr.ep[a[j]];v[perm[j]]=d;if(sr.eo[groups[g][j]]&&d<11)bits|=1<<(10-d);}symRank[base+p]=rank4(v);symEDelta[base+p]=bits;}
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
function symFind(c,t,e,a,b,g){canonical(c,t,e,a,b,g);let x=(Math.imul(canC*2187+canT,0x9e3779b1)^Math.imul(canE,0x85ebca6b)^Math.imul(canA,0xc2b2ae35)^Math.imul(canB,0x27d4eb2f)^Math.imul(canG,0x165667b1))|1;let y=(Math.imul(canC*2187+canT,0x165667b1)^Math.imul(canE,0x9e3779b1)^Math.imul(canA,0x85ebca6b)^Math.imul(canB,0xc2b2ae35)^Math.imul(canG,0x27d4eb2f))>>>0;let k=(x^(x>>>16))&syMask;while(syLo[k]){if(syLo[k]===(x>>>0)&&syHi[k]===y)return syVal[k];k=(k+1)&syMask;}return -1;}
function symTail(c,t,e,a,b,g,limit){let q=symFind(c,t,e,a,b,g);if(q<0||(q>>>5)>limit)return null;let ans=[],d=q>>>5;while(d){let m=symMoves[invsym[canR]*18+(q&31)];ans.push(m);c=C18[c*18+m];t=T[t*18+m];e=E[e*18+m];a=E4[a*18+m];b=E4[b*18+m];g=E4[g*18+m];q=symFind(c,t,e,a,b,g);if(q<0||(q>>>5)!==--d)return null;}return ans;}
// Three oriented four-edge databases cheaply rank states near the exact reverse frontier.
let e4pos,e4flip,e4d,eoBits;
function initEdge4(){e4pos=new Uint8Array(11880*4);e4flip=new Uint8Array(11880*18);eoBits=new Uint16Array(2048);for(let e=0;e<2048;e++){let a=unori(e,12,2),v=0;for(let j=0;j<12;j++)v|=a[j]<<j;eoBits[e]=v;}
 for(let p=0;p<11880;p++){let a=unrank4(p);e4pos.set(a,p*4);for(let m=0;m<18;m++){let v=0;for(let j=0;j<4;j++)v|=moves[m][3][moves[m][2].indexOf(a[j])]<<j;e4flip[p*18+m]=v;}}
 e4d=groups.map(g=>{let d=new Uint8Array(11880*16);d.fill(255);let q=new Uint32Array(d.length),end=1,home=rank4(g)*16;d[home]=0;q[0]=home;for(let i=0;i<end;i++){let x=q[i],p=x>>>4,b=x&15,v=d[x]+1;for(let m=0;m<18;m++){let y=(E4[p*18+m]<<4)|(b^e4flip[p*18+m]);if(d[y]===255){d[y]=v;q[end++]=y;}}}return d;});}
function e4h(g,p,e){let i=p*4,b=eoBits[e],bits=(b>>>e4pos[i]&1)|((b>>>e4pos[i+1]&1)<<1)|((b>>>e4pos[i+2]&1)<<2)|((b>>>e4pos[i+3]&1)<<3);return e4d[g][p*16+bits];}
function symBeam(s,inc,width=24000,firstOmittedFace=3,rootAxis=-1){if(inc.length<=14)return inc;let best=inc,root=coordAxis(s),r2=coord(rotate(s)),r3=coord(rotate(rotate(s))),stride=16,maxN=width*18,curr=new Uint32Array(width*stride),next=new Uint32Array(width*stride),link=new Int32Array(width),prev=new Int32Array(width),heads=new Int32Array(512),tails=new Int32Array(512),counts=new Uint32Array(512),hn=1<<Math.ceil(Math.log2(maxN*2)),stamp=new Uint32Array(hn),hashes=new Uint32Array(hn),mask=hn-1,generation=0,home=face(solved());
 function decode(a,b,n){let out=[];for(let i=0;i<n;i++)out.push(((i<6?a:b)>>>((i%6)*5))&31);return out;}
 function check(p){p=simplify(p);if(p.length>=best.length)return;let x=s;for(let m of p)x=apply(x,m);if(face(x)===home)best=p;}
 // Search from the original and inverse states. Every viable reverse match is verified.
 for(let rev=0;rev<2;rev++){
  let start=rev?invert(s):s;root=coordAxis(start);r2=coord(rotate(start));r3=coord(rotate(rotate(start)));curr.set(root.concat(r2.slice(0,3),r3.slice(0,3),[0,0,255]));let cnt=1;
  for(let depth=1;depth<=Math.min(11,best.length-8);depth++){
   generation++;heads.fill(-1);tails.fill(-1);counts.fill(0);let nn=0,kept=0,cut=511,shift=((depth-1)%6)*5,rem=best.length-depth-1;
   for(let i=0;i<cnt;i++){let j=i*stride,t=curr[j],e=curr[j+1],z=curr[j+2],c=curr[j+3],a=curr[j+4],b=curr[j+5],g=curr[j+6],u=curr[j+7],v=curr[j+8],w=curr[j+9],x=curr[j+10],y=curr[j+11],l=curr[j+12],p0=curr[j+13],p1=curr[j+14],last=curr[j+15];let ti=t*18,ei=e*18,zi=z*18,ci=c*18,ai=a*18,bi=b*18,gi=g*18,ui=u*18,vi=v*18,wi=w*18,xi=x*18,yi=y*18,li=l*18;
    for(let m=0;m<18;m++){let f=m/3|0;if(skip(f,last)||depth===1&&(f===firstOmittedFace||rootAxis>=0&&f%3!==rootAxis))continue;let tt=T[ti+m],ee=E[ei+m],zz=S[zi+m],cc=C18[ci+m],hc=ch(cc,tt);if(hc>rem)continue;let h=gh(tt,ee,zz);if(h>rem)continue;let m2=rotm[m],uu=T[ui+m2],vv=E[vi+m2],ww=S[wi+m2],h2=gh(uu,vv,ww);if(h2>rem)continue;let m3=rotm2[m],xx=T[xi+m3],yy=E[yi+m3],ll=S[li+m3],h3=gh(xx,yy,ll);if(h3>rem)continue;let aa=E4[ai+m],bb=E4[bi+m],gg=E4[gi+m],ha=e4h(0,aa,ee),hb=e4h(1,bb,ee),hg=e4h(2,gg,ee),mx=Math.max(h,h2,h3,hc,ha,hb,hg);if(mx>rem)continue;
     let q0=p0,q1=p1;if(depth<=6)q0|=m<<shift;else q1|=m<<shift;
     if(mx<=7){let tail=symTail(cc,tt,ee,aa,bb,gg,Math.min(7,rem));if(tail){let p=decode(q0,q1,depth).concat(tail);check(rev?p.reverse().map(inv):p);continue;}}
     if(depth>=Math.min(11,best.length-8))continue;let val=5*mx+2*(h+h2+h3)+3*hc+ha+hb+hg;if(kept>=width&&val>=cut)continue;let hash=(Math.imul(cc*2187+tt,0x9e3779b1)^Math.imul(ee,0x85ebca6b)^Math.imul(aa,0xc2b2ae35)^Math.imul(bb,0x27d4eb2f)^Math.imul(gg,0x165667b1))>>>0,k=hash&mask;while(stamp[k]===generation&&hashes[k]!==hash)k=(k+1)&mask;if(stamp[k]===generation)continue;stamp[k]=generation;hashes[k]=hash;
     let ix;if(kept<width){ix=kept++;}else{ix=tails[cut];let p=prev[ix];tails[cut]=p;if(p<0)heads[cut]=-1;else link[p]=-1;counts[cut]--;}let o=ix*stride;next[o]=tt;next[o+1]=ee;next[o+2]=zz;next[o+3]=cc;next[o+4]=aa;next[o+5]=bb;next[o+6]=gg;next[o+7]=uu;next[o+8]=vv;next[o+9]=ww;next[o+10]=xx;next[o+11]=yy;next[o+12]=ll;next[o+13]=q0;next[o+14]=q1;next[o+15]=f;link[ix]=-1;prev[ix]=tails[val];if(heads[val]===-1)heads[val]=ix;else link[tails[val]]=ix;tails[val]=ix;counts[val]++;if(kept===width){while(cut>val&&!counts[cut])cut--;}
    }
   }
   cnt=0;for(let h=0;h<512&&cnt<width;h++)for(let k=heads[h];k!==-1&&cnt<width;k=link[k])curr.set(next.subarray(k*stride,(k+1)*stride),cnt++*stride);if(!cnt||best.length<=14)break;
  }
 }
 return best;
}
// Joint pattern database: two oriented corners and three oriented edges.
const JNC=504,JNE=10560,JPAT=4;
let jointD,jcMove,jeMove,jSym,jMove;
const jCorners=[0, 1],jEdges=[0, 1, 2];
function jcRank(p,q,a,b){return ((p*7+q-(q>p?1:0))*3+a)*3+b;}
function jeRank(p,q,r,a,b,c){let used=(1<<p)|(1<<q);return (((p*11+q-(q>p?1:0))*10+r-pc12[used&((1<<r)-1)])<<3)|(a<<2)|(b<<1)|c;}
function jointCoord(s,r){let y=sym[r],cc=jCorners.map(j=>y.cp.indexOf(j)),ee=jEdges.map(j=>y.ep.indexOf(j)),p=cc.map(j=>s[0].indexOf(j)),q=ee.map(j=>s[2].indexOf(j)),co=p.map((v,i)=>(6+y.sign*s[1][v]+y.co[v]-y.co[cc[i]])%3),eo=q.map((v,i)=>s[3][v]^y.eo[v]^y.eo[ee[i]]);return jcRank(y.cp[p[0]],y.cp[p[1]],co[0],co[1])*JNE+jeRank(y.ep[q[0]],y.ep[q[1]],y.ep[q[2]],...eo);}
function initJoint(){
 jcMove=new Uint16Array(JNC*18);jeMove=new Uint16Array(JNE*18);
 let cInv=moves.map(m=>id(8).map(i=>m[0].indexOf(i))),eInv=moves.map(m=>id(12).map(i=>m[2].indexOf(i)));
 for(let p=0;p<8;p++)for(let q=0;q<8;q++)if(p!==q)for(let a=0;a<3;a++)for(let b=0;b<3;b++){let x=jcRank(p,q,a,b)*18;for(let m=0;m<18;m++){let u=cInv[m][p],v=cInv[m][q];jcMove[x+m]=jcRank(u,v,(a+moves[m][1][u])%3,(b+moves[m][1][v])%3);}}
 for(let p=0;p<12;p++)for(let q=0;q<12;q++)if(p!==q)for(let r=0;r<12;r++)if(r!==p&&r!==q)for(let bits=0;bits<8;bits++){let x=jeRank(p,q,r,bits>>2,(bits>>1)&1,bits&1)*18;for(let m=0;m<18;m++){let u=eInv[m][p],v=eInv[m][q],w=eInv[m][r],o=moves[m][3];jeMove[x+m]=jeRank(u,v,w,(bits>>2)^o[u],((bits>>1)&1)^o[v],(bits&1)^o[w]);}}
 let cover=new Int8Array(20),used=new Set; jSym=[];
 for(let i=0;i<JPAT;i++){let best=-1,bv=Infinity,bkey='';for(let r=0;r<48;r++){let sy=sym[r],a=jCorners.map(j=>sy.cp.indexOf(j)),b=jEdges.map(j=>8+sy.ep.indexOf(j)),ps=a.concat(b),key=ps.slice().sort((x,y)=>x-y).join(',');if(used.has(key))continue;let v=ps.reduce((v,x)=>v+cover[x]*cover[x]*3+cover[x],0);if(v<bv){bv=v;best=r;bkey=key;}}jSym.push(best);used.add(bkey);let sy=sym[best];for(let j of jCorners)cover[sy.cp.indexOf(j)]++;for(let j of jEdges)cover[8+sy.ep.indexOf(j)]++;}
 jMove=new Uint8Array(JPAT*18);for(let k=0;k<JPAT;k++)for(let m=0;m<18;m++)jMove[k*18+m]=symMoves[jSym[k]*18+m];
 let d=new Uint8Array(JNC*JNE);d.fill(255);let q=new Uint32Array(d.length),end=1,home=jointCoord(solved(),0);d[home]=0;q[0]=home;
 for(let i=0;i<end;i++){let x=q[i],c=(x/JNE|0)*18,e=(x%JNE)*18,v=d[x]+1;for(let m=0;m<18;m++){let y=jcMove[c+m]*JNE+jeMove[e+m];if(d[y]===255){d[y]=v;q[end++]=y;}}}
 if(end!==d.length)throw Error('joint incomplete '+end+'/'+d.length);jointD=d;
 for(let k=0;k<24;k++){let s=solved();for(let j=0;j<k%18;j++)s=apply(s,(k*7+j*j*11+j)%18);for(let i=0;i<JPAT;i++){let x=jointCoord(s,jSym[i]);for(let m=0;m<18;m++){let y=jointNext(x,m,i);if(y!==jointCoord(apply(s,m),jSym[i]))throw Error('joint transition');}}}
}
function jointNext(x,m,k){let mm=jMove[k*18+m];return jcMove[(x/JNE|0)*18+mm]*JNE+jeMove[(x%JNE)*18+mm];}

// The joint-pattern portfolio deliberately omits D at its root, while the
// existing V9 all-opening search is retained. This is not an input-specific rule.
function jointBeam(s,inc,width=24000){if(inc.length<=14)return inc;let best=inc,root=coordAxis(s),r2=coord(rotate(s)),r3=coord(rotate(rotate(s))),stride=20,maxN=width*18,curr=new Uint32Array(width*stride),next=new Uint32Array(width*stride),link=new Int32Array(width),prev=new Int32Array(width),heads=new Int32Array(512),tails=new Int32Array(512),counts=new Uint32Array(512),hn=1<<Math.ceil(Math.log2(maxN*2)),stamp=new Uint32Array(hn),hashes=new Uint32Array(hn),mask=hn-1,generation=0,home=face(solved());
 function decode(a,b,n){let out=[];for(let i=0;i<n;i++)out.push(((i<6?a:b)>>>((i%6)*5))&31);return out;}
 function check(p){p=simplify(p);if(p.length>=best.length)return;let x=s;for(let m of p)x=apply(x,m);if(face(x)===home)best=p;}
 // Search from the original and inverse states. Every viable reverse match is verified.
 for(let rev=0;rev<2;rev++){
  let start=rev?invert(s):s;root=coordAxis(start);r2=coord(rotate(start));r3=coord(rotate(rotate(start)));curr.set(root.concat(r2.slice(0,3),r3.slice(0,3),[0,0,255],jSym.map(r=>jointCoord(start,r))));let cnt=1;
  for(let depth=1;depth<=Math.min(11,best.length-8);depth++){
   generation++;heads.fill(-1);tails.fill(-1);counts.fill(0);let nn=0,kept=0,cut=511,shift=((depth-1)%6)*5,rem=best.length-depth-1;
   for(let i=0;i<cnt;i++){let j=i*stride,t=curr[j],e=curr[j+1],z=curr[j+2],c=curr[j+3],a=curr[j+4],b=curr[j+5],g=curr[j+6],u=curr[j+7],v=curr[j+8],w=curr[j+9],x=curr[j+10],y=curr[j+11],l=curr[j+12],p0=curr[j+13],p1=curr[j+14],last=curr[j+15],j0=curr[j+16],j1=curr[j+17],j2=curr[j+18],j3=curr[j+19];let ti=t*18,ei=e*18,zi=z*18,ci=c*18,ai=a*18,bi=b*18,gi=g*18,ui=u*18,vi=v*18,wi=w*18,xi=x*18,yi=y*18,li=l*18;
    for(let m=0;m<18;m++){let f=m/3|0;if(skip(f,last)||depth===1&&f===3)continue;let tt=T[ti+m],ee=E[ei+m],zz=S[zi+m],cc=C18[ci+m],hc=ch(cc,tt);if(hc>rem)continue;let h=gh(tt,ee,zz);if(h>rem)continue;let m2=rotm[m],uu=T[ui+m2],vv=E[vi+m2],ww=S[wi+m2],h2=gh(uu,vv,ww);if(h2>rem)continue;let m3=rotm2[m],xx=T[xi+m3],yy=E[yi+m3],ll=S[li+m3],h3=gh(xx,yy,ll);if(h3>rem)continue;let aa=E4[ai+m],bb=E4[bi+m],gg=E4[gi+m],ha=e4h(0,aa,ee),hb=e4h(1,bb,ee),hg=e4h(2,gg,ee),mx=Math.max(h,h2,h3,hc,ha,hb,hg);if(mx>rem)continue;let k0=jointNext(j0,m,0),k1=jointNext(j1,m,1),k2=jointNext(j2,m,2),k3=jointNext(j3,m,3),d0=jointD[k0],d1=jointD[k1],d2=jointD[k2],d3=jointD[k3];mx=Math.max(mx,d0,d1,d2,d3);if(mx>rem)continue;
     let q0=p0,q1=p1;if(depth<=6)q0|=m<<shift;else q1|=m<<shift;
     if(mx<=7){let tail=symTail(cc,tt,ee,aa,bb,gg,Math.min(7,rem));if(tail){let p=decode(q0,q1,depth).concat(tail);check(rev?p.reverse().map(inv):p);continue;}}
     if(depth>=Math.min(11,best.length-8))continue;let val=5*mx+2*(h+h2+h3)+3*hc+ha+hb+hg+2*(d0+d1+d2+d3);if(kept>=width&&val>=cut)continue;let hash=(Math.imul(cc*2187+tt,0x9e3779b1)^Math.imul(ee,0x85ebca6b)^Math.imul(aa,0xc2b2ae35)^Math.imul(bb,0x27d4eb2f)^Math.imul(gg,0x165667b1))>>>0,k=hash&mask;while(stamp[k]===generation&&hashes[k]!==hash)k=(k+1)&mask;if(stamp[k]===generation)continue;stamp[k]=generation;hashes[k]=hash;
     let ix;if(kept<width){ix=kept++;}else{ix=tails[cut];let p=prev[ix];tails[cut]=p;if(p<0)heads[cut]=-1;else link[p]=-1;counts[cut]--;}let o=ix*stride;next[o]=tt;next[o+1]=ee;next[o+2]=zz;next[o+3]=cc;next[o+4]=aa;next[o+5]=bb;next[o+6]=gg;next[o+7]=uu;next[o+8]=vv;next[o+9]=ww;next[o+10]=xx;next[o+11]=yy;next[o+12]=ll;next[o+13]=q0;next[o+14]=q1;next[o+15]=f;next[o+16]=k0;next[o+17]=k1;next[o+18]=k2;next[o+19]=k3;link[ix]=-1;prev[ix]=tails[val];if(heads[val]===-1)heads[val]=ix;else link[tails[val]]=ix;tails[val]=ix;counts[val]++;if(kept===width){while(cut>val&&!counts[cut])cut--;}
    }
   }
   cnt=0;for(let h=0;h<512&&cnt<width;h++)for(let k=heads[h];k!==-1&&cnt<width;k=link[k])curr.set(next.subarray(k*stride,(k+1)*stride),cnt++*stride);if(!cnt||best.length<=14)break;
  }
 }
 return best;
}

function strataBeam(s,inc,width=12000,mode=0,groupsN=18){if(inc.length<=14)return inc;let quota=Math.floor(width/groupsN);let best=inc,root=coordAxis(s),r2=coord(rotate(s)),r3=coord(rotate(rotate(s))),stride=21,maxN=width*18,curr=new Uint32Array(width*stride),next=new Uint32Array(width*stride),link=new Int32Array(width),prev=new Int32Array(width),heads=new Int32Array(512*groupsN),tails=new Int32Array(512*groupsN),counts=new Uint32Array(512*groupsN),cutoffs=new Int32Array(groupsN),kepts=new Int32Array(groupsN),hn=1<<Math.ceil(Math.log2(maxN*2)),stamp=new Uint32Array(hn),hashes=new Uint32Array(hn),mask=hn-1,generation=0,home=face(solved());
 function decode(a,b,n){let out=[];for(let i=0;i<n;i++)out.push(((i<6?a:b)>>>((i%6)*5))&31);return out;}
 function check(p){p=simplify(p);if(p.length>=best.length)return;let x=s;for(let m of p)x=apply(x,m);if(face(x)===home)best=p;}
 // Search from the original and inverse states. Every viable reverse match is verified.
 for(let rev=0;rev<2;rev++){
  let start=rev?invert(s):s;root=coordAxis(start);r2=coord(rotate(start));r3=coord(rotate(rotate(start)));curr.set(root.concat(r2.slice(0,3),r3.slice(0,3),[0,0,255],jSym.map(r=>jointCoord(start,r)),[0]));let cnt=1;
  for(let depth=1;depth<=Math.min(11,best.length-8);depth++){
   generation++;heads.fill(-1);tails.fill(-1);counts.fill(0);cutoffs.fill(511);kepts.fill(0);let nn=0,shift=((depth-1)%6)*5,rem=best.length-depth-1;
   for(let i=0;i<cnt;i++){let j=i*stride,t=curr[j],e=curr[j+1],z=curr[j+2],c=curr[j+3],a=curr[j+4],b=curr[j+5],g=curr[j+6],u=curr[j+7],v=curr[j+8],w=curr[j+9],x=curr[j+10],y=curr[j+11],l=curr[j+12],p0=curr[j+13],p1=curr[j+14],last=curr[j+15],j0=curr[j+16],j1=curr[j+17],j2=curr[j+18],j3=curr[j+19],history=curr[j+20];let ti=t*18,ei=e*18,zi=z*18,ci=c*18,ai=a*18,bi=b*18,gi=g*18,ui=u*18,vi=v*18,wi=w*18,xi=x*18,yi=y*18,li=l*18;
    for(let m=0;m<18;m++){let f=m/3|0;if(skip(f,last))continue;let tt=T[ti+m],ee=E[ei+m],zz=S[zi+m],cc=C18[ci+m],hc=ch(cc,tt);if(hc>rem)continue;let h=gh(tt,ee,zz);if(h>rem)continue;let m2=rotm[m],uu=T[ui+m2],vv=E[vi+m2],ww=S[wi+m2],h2=gh(uu,vv,ww);if(h2>rem)continue;let m3=rotm2[m],xx=T[xi+m3],yy=E[yi+m3],ll=S[li+m3],h3=gh(xx,yy,ll);if(h3>rem)continue;let aa=E4[ai+m],bb=E4[bi+m],gg=E4[gi+m],ha=e4h(0,aa,ee),hb=e4h(1,bb,ee),hg=e4h(2,gg,ee),mx=Math.max(h,h2,h3,hc,ha,hb,hg);if(mx>rem)continue;let k0=jointNext(j0,m,0),k1=jointNext(j1,m,1),k2=jointNext(j2,m,2),k3=jointNext(j3,m,3),d0=jointD[k0],d1=jointD[k1],d2=jointD[k2],d3=jointD[k3];mx=Math.max(mx,d0,d1,d2,d3);if(mx>rem)continue;
     let q0=p0,q1=p1;if(depth<=6)q0|=m<<shift;else q1|=m<<shift;
     if(mx<=7){let tail=symTail(cc,tt,ee,aa,bb,gg,Math.min(7,rem));if(tail){let p=decode(q0,q1,depth).concat(tail);check(rev?p.reverse().map(inv):p);continue;}}
     if(depth>=Math.min(11,best.length-8))continue;let hs=h+h2+h3,es=ha+hb+hg,js=d0+d1+d2+d3,base=5*mx+2*hs+3*hc+es+2*js, hist=history+base;
     let val=mode===0?base:mode===1?(3*mx+hs+2*hc+es+4*js):mode===2?(6*mx+4*hs+hc+2*es+js):mode===3?(base+(hist/(depth*3)|0)):mode===4?(base+((Math.imul(cc+tt,17)^Math.imul(ee+aa,251)^bb^gg)>>>0)%7):mode===5?(5*mx+2*hs+3*hc+es+2*js+Math.max(h,h2,h3)-Math.min(h,h2,h3)):base;let first=q0&31,group=groupsN===18?first:groupsN===6?first/3|0:groupsN===9?first%9:groupsN===54?first*3+((depth>=2?(q0>>>5&31)/3|0:0)%3):groupsN===36?(first/3|0)*6+(depth>=2?(q0>>>5&31)/3|0:0):groupsN===108?first*6+(depth>=2?(q0>>>5&31)/3|0:0):((first/3|0)*3+((depth>=2?q0>>>5&31:0)%3))%groupsN,off=group*512,vi2=off+val;if(kepts[group]>=quota&&val>=cutoffs[group])continue;let hash=(Math.imul(cc*2187+tt,0x9e3779b1)^Math.imul(ee,0x85ebca6b)^Math.imul(aa,0xc2b2ae35)^Math.imul(bb,0x27d4eb2f)^Math.imul(gg,0x165667b1)^Math.imul(group,0x27d4eb2f))>>>0,k=hash&mask;while(stamp[k]===generation&&hashes[k]!==hash)k=(k+1)&mask;if(stamp[k]===generation)continue;stamp[k]=generation;hashes[k]=hash;
     let ix;if(kepts[group]<quota){ix=group*quota+kepts[group]++;}else{let worst=off+cutoffs[group];ix=tails[worst];let p=prev[ix];tails[worst]=p;if(p<0)heads[worst]=-1;else link[p]=-1;counts[worst]--;}let o=ix*stride;next[o]=tt;next[o+1]=ee;next[o+2]=zz;next[o+3]=cc;next[o+4]=aa;next[o+5]=bb;next[o+6]=gg;next[o+7]=uu;next[o+8]=vv;next[o+9]=ww;next[o+10]=xx;next[o+11]=yy;next[o+12]=ll;next[o+13]=q0;next[o+14]=q1;next[o+15]=f;next[o+16]=k0;next[o+17]=k1;next[o+18]=k2;next[o+19]=k3;next[o+20]=hist;link[ix]=-1;prev[ix]=tails[vi2];if(heads[vi2]===-1)heads[vi2]=ix;else link[tails[vi2]]=ix;tails[vi2]=ix;counts[vi2]++;if(kepts[group]===quota){let cut=cutoffs[group];while(cut>val&&!counts[off+cut])cut--;cutoffs[group]=cut;}
    }
   }
   cnt=0;for(let group=0;group<groupsN;group++){let keep=0;for(let h=0;h<512&&keep<quota;h++)for(let k=heads[group*512+h];k!==-1&&keep<quota;k=link[k]){curr.set(next.subarray(k*stride,(k+1)*stride),cnt++*stride);keep++;}}if(!cnt||best.length<=14)break;
  }
 }
 return best;
}

// Three edge slice groups (unlabelled within each group) and all edge flips.
// Exact distances in the symmetry quotient; orientation transform depends only on slice group.
const EJNE=34650;
let ejMap,ejMask,ejKey,ejRot,ejDelta,ejD,ejMove;
function initEJ(){
 ejMask=new Uint16Array(11880);for(let i=0;i<11880;i++){let a=unrank4(i);ejMask[i]=a.reduce((x,v)=>x|(1<<v),0);}
 let mask0=groups[0].reduce((x,v)=>x|(1<<v),0),mask1=groups[1].reduce((x,v)=>x|(1<<v),0),a0=[mask0],a1=[mask1];ejMap=new Uint16Array(495*4096);ejMap.fill(65535);
 for(let a of masks)for(let b of masks)if(!(a&b)&&!(a===mask0&&b===mask1)){a0.push(a);a1.push(b);}for(let i=0;i<EJNE;i++)ejMap[mi[a0[i]]*4096+a1[i]]=i;
 let em=new Uint16Array(495*18),es=new Uint16Array(495*48),delta=new Uint16Array(495*48*3);
 for(let i=0;i<495;i++){let v=masks[i];for(let m=0;m<18;m++){let q=0;for(let j=0;j<12;j++)if(v>>moves[m][2][j]&1)q|=1<<j;em[i*18+m]=q;}for(let r=0;r<48;r++){let q=0,b=0;for(let j=0;j<12;j++)if(v>>j&1){let pos=sym[r].ep[j];q|=1<<pos;if(pos<11)b|=1<<(10-pos);}es[r*495+i]=q;for(let g=0;g<3;g++)delta[(r*3+g)*495+i]=sym[r].eo[groups[g][0]]?b:0;}}
 ejRot=new Uint16Array(EJNE*48);ejDelta=new Uint16Array(ejRot.length);ejMove=new Uint16Array(EJNE*18);
 for(let i=0;i<EJNE;i++){let ai=mi[a0[i]],bi=mi[a1[i]],gi=mi[4095^(a0[i]|a1[i])];for(let m=0;m<18;m++){let a=em[ai*18+m],b=em[bi*18+m];ejMove[i*18+m]=ejMap[mi[a]*4096+b];}for(let r=0;r<48;r++){let q=[0,0,0],j=r*495,k=r*3;q[symGroup[k]]=es[j+ai];q[symGroup[k+1]]=es[j+bi];q[symGroup[k+2]]=es[j+gi];ejRot[r*EJNE+i]=ejMap[mi[q[0]]*4096+q[1]];ejDelta[r*EJNE+i]=delta[k*495+ai]^delta[(k+1)*495+bi]^delta[(k+2)*495+gi];}}
 let cl=new Uint16Array(EJNE);cl.fill(65535);let norm=new Uint8Array(EJNE),reps=[],stabs=[];
 for(let i=0;i<EJNE;i++){if(cl[i]!==65535)continue;let k=reps.length;reps.push(i);for(let r=0;r<48;r++){let j=ejRot[r*EJNE+i];if(j===i&&r)(stabs[k]??=[]).push(r);if(cl[j]===65535){cl[j]=k;norm[j]=invsym[r];}}}
 let n=reps.length;ejKey=new Uint32Array(EJNE);for(let i=0;i<EJNE;i++)ejKey[i]=(cl[i]<<6)|norm[i];let mc=new Uint16Array(n*18),mr=new Uint8Array(n*18),md=new Uint16Array(n*18);for(let c=0;c<n;c++)for(let m=0;m<18;m++){let y=ejMove[reps[c]*18+m],r=norm[y],i=c*18+m;mc[i]=cl[y];mr[i]=r;md[i]=ejDelta[r*EJNE+y];}
 let d=new Uint8Array(n*2048);d.fill(255);let queue=new Uint32Array(d.length),end=0;
 function put(c,e,v){let i=c*2048+e;if(d[i]!==255)return;d[i]=v;queue[end++]=i;let ss=stabs[c];if(ss)for(let r of ss){let ee=symERot[r*2048+e]^ejDelta[r*EJNE+reps[c]],j=c*2048+ee;if(d[j]===255){d[j]=v;queue[end++]=j;}}}
 put(0,0,0);for(let h=0;h<end;h++){let x=queue[h],c=x>>>11,e=x&2047,v=d[x]+1;for(let m=0;m<18;m++){let i=c*18+m,ee=symERot[mr[i]*2048+E[e*18+m]]^md[i];if(d[mc[i]*2048+ee]===255)put(mc[i],ee,v);}}
 if(end!==d.length)throw Error('edge joint incomplete '+end+'/'+d.length);ejD=d;console.error('edge joint entries',end,'classes',n,'max',d[queue[end-1]]);
 let x=solved();for(let k=0;k<100;k++){x=apply(x,(k*k+7*k+11)%18);let [t,e,z,c,a,b,g]=coordAxis(x),h=ejH(a,b,e);for(let r=0;r<48;r++){let q=transformEdge(r,e,a,b,g);if(ejH(q[1],q[2],q[0])!==h)throw Error('edge joint sym');}for(let m=0;m<18;m++){let y=coordAxis(apply(x,m));if(Math.abs(h-ejH(y[4],y[5],y[1]))>1)throw Error('edge joint consistency');}}
}
function ejH(a,b,e){let x=ejMap[mi[ejMask[a]]*4096+ejMask[b]],k=ejKey[x],r=k&63;return ejD[(k>>>6)*2048+(symERot[r*2048+e]^ejDelta[r*EJNE+x])];}


// Exact full edge permutation database, with the four equatorial edges
// normalized under their 16-element spatial symmetry group. The other eight
// edges use two 4-of-8 placement ranks, avoiding 12! raw transition tables.
let epD,epClass,epNorm,epRep,epMask,epSmall,epOrder,epMaps,epMC,epMA,epMB,epSW,epOrd,epBDecode;
const EPCAP=7;
function r48(a,b,c,d){return (((a*7+b-(b>a?1:0))*6+c-(c>a?1:0)-(c>b?1:0))*5+d-(d>a?1:0)-(d>b?1:0)-(d>c?1:0));}
function initEP(){
 const syms=[];for(let r=0;r<48;r++)if(symGroup[r*3+2]===2)syms.push(r);if(syms.length!==16)throw Error('EP sym count');
 epClass=new Uint16Array(11880);epClass.fill(65535);epNorm=new Uint8Array(11880);epRep=[];let stabs=[];
 // Make the solved slice the first representative.
 let home=rank4(groups[2]),seq=[home];for(let g=0;g<11880;g++)if(g!==home)seq.push(g);
 for(let g of seq){if(epClass[g]!==65535)continue;let cl=epRep.length;epRep.push(g);for(let r of syms){let q=symRank[(r*3+2)*11880+g];if(q===g&&r)(stabs[cl]??=[]).push(r);if(epClass[q]===65535){epClass[q]=cl;epNorm[q]=invsym[r];}}}
 let num=epRep.length,N=num*40320;epMask=new Uint16Array(11880);epOrder=new Uint8Array(11880);for(let a=0;a<11880;a++){let q=unrank4(a);epMask[a]=q.reduce((x,v)=>x|(1<<v),0);epOrder[a]=rank(q);}
 // Rank of a four-element placement among eight positions, and the matching
 // 4-of-8 rank for the other group given its internal ordering.
 let pos=new Uint8Array(1680*4),ord=new Uint8Array(1680),bDecode=new Uint16Array(40320),perms=Array.from({length:24},(_,i)=>unrank(i,4));
 for(let a=0;a<8;a++)for(let b=0;b<8;b++)if(b!==a)for(let c=0;c<8;c++)if(c!==a&&c!==b)for(let d=0;d<8;d++)if(d!==a&&d!==b&&d!==c){let k=r48(a,b,c,d),q=[a,b,c,d];pos.set(q,k*4);ord[k]=rank(q);let rem=id(8).filter(i=>!q.includes(i));for(let i=0;i<24;i++){let v=perms[i].map(j=>rem[j]);bDecode[k*24+i]=r48(...v);}}
 // A compressed coordinate transform for each unique induced position and label permutation.
 let maps=[],mapId=new Map();function transformMap(pp,lp){let key=pp.join('')+'/'+lp.join('');if(mapId.has(key))return mapId.get(key);let ix=maps.length,t=new Uint16Array(1680);for(let a=0;a<1680;a++){let q=[];for(let j=0;j<4;j++)q[lp[j]]=pp[pos[a*4+j]];t[a]=r48(...q);}maps.push(t);mapId.set(key,ix);return ix;}
 let moveDest=moves.map(m=>id(12).map(i=>m[2].indexOf(i)));
 function trans(g,m,r,out){let old=id(12).filter(i=>!(epMask[g]>>i&1)),dest=id(12).filter(i=>!(epMask[out]>>i&1)),pp=old.map(i=>dest.indexOf(sym[r].ep[m<0?i:moveDest[m][i]]));if(pp.some(i=>i<0))throw Error('EP transform pos');let a=symGroup[r*3],b=symGroup[r*3+1],am=groups[0].map(i=>groups[a].indexOf(sym[r].ep[i])),bm=groups[1].map(i=>groups[b].indexOf(sym[r].ep[i]));return [transformMap(pp,am),transformMap(pp,bm),a];}
 let mc=new Uint32Array(num*18),ma=new Uint16Array(mc.length),mb=new Uint16Array(mc.length),sw=new Uint8Array(mc.length),st=[];
 for(let cl=0;cl<num;cl++){let g=epRep[cl];for(let m=0;m<18;m++){let q=E4[g*18+m],k=epClass[q],r=epNorm[q],i=cl*18+m,[a,b,x]=trans(g,m,r,epRep[k]);mc[i]=k*40320;ma[i]=a;mb[i]=b;sw[i]=x;}if(stabs[cl])st[cl]=stabs[cl].map(r=>trans(g,-1,r,g));}
 // Lookup from physical coordinates to compressed a rank; b's order is independent of the other occupied positions.
 epSmall=new Uint16Array(495*11880);epSmall.fill(65535);for(let z=0;z<495;z++){let mask=masks[z];for(let a=0;a<11880;a++){if(epMask[a]&mask)continue;let i=a*4,x=e4pos[i],y=e4pos[i+1],v=e4pos[i+2],w=e4pos[i+3];epSmall[z*11880+a]=r48(x-pc12[mask&((1<<x)-1)],y-pc12[mask&((1<<y)-1)],v-pc12[mask&((1<<v)-1)],w-pc12[mask&((1<<w)-1)]);}}
 function coordEP(a,b,g){let cl=epClass[g],r=epNorm[g],k=r*3,aa=symRank[k*11880+a],bb=symRank[(k+1)*11880+b];if(symGroup[k]){let q=aa;aa=bb;bb=q;}let ar=epSmall[mi[epMask[epRep[cl]]]*11880+aa],bo=epOrder[bb];return cl*40320+ar*24+bo;}
 // Validate transitions on actual states before constructing the distance table.
 let x=solved();for(let k=0;k<500;k++){x=apply(x,(k*k+7*k+11)%18);let q=coordAxis(x),ix=coordEP(q[4],q[5],q[6]),cl=ix/40320|0,local=ix%40320,ar=local/24|0,br=bDecode[local],r=epNorm[q[6]];for(let m=0;m<18;m++){let mm=symMoves[r*18+m],i=cl*18+mm,aa=maps[ma[i]][ar],bb=maps[mb[i]][br],next=mc[i]+(sw[i]?bb*24+ord[aa]:aa*24+ord[bb]);let y=coordAxis(apply(x,m)),expected=coordEP(y[4],y[5],y[6]);if(next!==expected){let ec=expected/40320|0,l=expected%40320,found=false;for(let [am,bm,s] of st[ec]||[]){let a=maps[am][l/24|0],b=maps[bm][bDecode[l]],z=ec*40320+(s?b*24+ord[a]:a*24+ord[b]);if(z===next){found=true;break;}}if(!found)throw Error('EP transition '+next+' '+expected);}}}
 epD=new Uint8Array(Math.ceil(N/2));let queue=new Uint32Array(Math.min(N,7000000)),end=0,count=0;
 function get(i){return epD[i>>>1]>>>((i&1)*4)&15;}function set(i,v){epD[i>>>1]|=v<<((i&1)*4);}function put(base,local,v){let i=base+local;if(get(i))return;set(i,v);count++;if(v<=EPCAP){if(end>=queue.length)throw Error('EP queue');queue[end++]=i;}let ss=st[base/40320|0];if(ss){let a=local/24|0,b=bDecode[local];for(let [am,bm,s] of ss){let aa=maps[am][a],bb=maps[bm][b],j=base+(s?bb*24+ord[aa]:aa*24+ord[bb]);if(!get(j)){set(j,v);count++;if(v<=EPCAP){if(end>=queue.length)throw Error('EP queue');queue[end++]=j;}}}}}
 let hx=coordAxis(solved()),root=coordEP(hx[4],hx[5],hx[6]);put(0,root,1);for(let h=0;h<end;h++){let x=queue[h],v=get(x)+1,ci=(x/40320|0)*18,local=x%40320,a=local/24|0,b=bDecode[local];for(let m=0;m<18;m++){let i=ci+m,aa=maps[ma[i]][a],bb=maps[mb[i]][b],l=sw[i]?bb*24+ord[aa]:aa*24+ord[bb];if(!get(mc[i]+l))put(mc[i],l,v);}}
 for(let depth=9;depth<=EPCAP&&count<N;depth++){let v=depth+1,prev=count;for(let c=0;c<num;c++){let base=c*40320,ci=c*18;for(let l=0;l<40320;l++){let x=base+l;if(get(x))continue;let a=l/24|0,b=bDecode[l];for(let m=0;m<18;m++){let i=ci+m,aa=maps[ma[i]][a],bb=maps[mb[i]][b],y=mc[i]+(sw[i]?bb*24+ord[aa]:aa*24+ord[bb]),d=get(y);if(d&&d<v){set(x,v);count++;break;}}}}console.error('EP scan',depth,count,count-prev);}
 epMaps=maps;epMC=mc;epMA=ma;epMB=mb;epSW=sw;epOrd=ord;epBDecode=bDecode;console.error('EP table',N,'populated',count,'classes',num,'maps',maps.length,'root',root);
 let u=solved();for(let k=0;k<200;k++){u=apply(u,(k*k+13*k+7)%18);let q=coordAxis(u),h=epH(q[4],q[5],q[6]);for(let m=0;m<18;m++){let v=coordAxis(apply(u,m));if(Math.abs(h-epH(v[4],v[5],v[6]))>1)throw Error('EP consistency');}for(let r of syms){let v=transformEdge(r,q[1],q[4],q[5],q[6]);if(h!==epH(v[1],v[2],v[3]))throw Error('EP symmetry');}}
}
function epH(a,b,g,rem=99){let cl=epClass[g],r=epNorm[g],k=r*3,aa=symRank[k*11880+a],bb=symRank[(k+1)*11880+b];if(symGroup[k]){let q=aa;aa=bb;bb=q;}let x=cl*40320+epSmall[mi[epMask[epRep[cl]]]*11880+aa]*24+epOrder[bb];let v=epD[x>>>1]>>>((x&1)*4)&15;if(v)return v-1;if(rem<=7)return 8;let i0=cl*18,l=x-cl*40320,ar=l/24|0,br=epBDecode[l];v=10;for(let m=0;m<18;m++){let i=i0+m,aa=epMaps[epMA[i]][ar],bb=epMaps[epMB[i]][br],y=epMC[i]+(epSW[i]?bb*24+epOrd[aa]:aa*24+epOrd[bb]),d=epD[y>>>1]>>>((y&1)*4)&15;if(d&&d<=8){v=9;break;}}epD[x>>>1]|=v<<((x&1)*4);return v-1;}

function ejBeam(s,inc,width=12000,mode=0,groupsN=18){if(inc.length<=14)return inc;let quota=Math.floor(width/groupsN);let best=inc,root=coordAxis(s),r2=coord(rotate(s)),r3=coord(rotate(rotate(s))),stride=21,maxN=width*18,curr=new Uint32Array(width*stride),next=new Uint32Array(maxN*stride),link=new Int32Array(maxN),heads=new Int32Array(512*groupsN),tails=new Int32Array(512*groupsN),counts=new Uint32Array(512*groupsN),cutoffs=new Int32Array(groupsN),kepts=new Int32Array(groupsN),hn=1<<Math.ceil(Math.log2(maxN*2)),stamp=new Uint32Array(hn),hashes=new Uint32Array(hn),mask=hn-1,generation=0,home=face(solved());
 function decode(a,b,n){let out=[];for(let i=0;i<n;i++)out.push(((i<6?a:b)>>>((i%6)*5))&31);return out;}
 function check(p){p=simplify(p);if(p.length>=best.length)return;let x=s;for(let m of p)x=apply(x,m);if(face(x)===home)best=p;}
 // Search from the original and inverse states. Every viable reverse match is verified.
 for(let rev=0;rev<2;rev++){
  let start=rev?invert(s):s;root=coordAxis(start);r2=coord(rotate(start));r3=coord(rotate(rotate(start)));curr.set(root.concat(r2.slice(0,3),r3.slice(0,3),[0,0,255],jSym.map(r=>jointCoord(start,r)),[0]));let cnt=1;
  for(let depth=1;depth<=Math.min(11,best.length-8);depth++){
   generation++;heads.fill(-1);tails.fill(-1);counts.fill(0);cutoffs.fill(511);kepts.fill(0);let nn=0,shift=((depth-1)%6)*5,rem=best.length-depth-1;
   for(let i=0;i<cnt;i++){let j=i*stride,t=curr[j],e=curr[j+1],z=curr[j+2],c=curr[j+3],a=curr[j+4],b=curr[j+5],g=curr[j+6],u=curr[j+7],v=curr[j+8],w=curr[j+9],x=curr[j+10],y=curr[j+11],l=curr[j+12],p0=curr[j+13],p1=curr[j+14],last=curr[j+15],j0=curr[j+16],j1=curr[j+17],j2=curr[j+18],j3=curr[j+19],history=curr[j+20];let ti=t*18,ei=e*18,zi=z*18,ci=c*18,ai=a*18,bi=b*18,gi=g*18,ui=u*18,vi=v*18,wi=w*18,xi=x*18,yi=y*18,li=l*18;
    for(let m=0;m<18;m++){let f=m/3|0;if(skip(f,last))continue;let tt=T[ti+m],ee=E[ei+m],zz=S[zi+m],cc=C18[ci+m],hc=ch(cc,tt);if(hc>rem)continue;let h=gh(tt,ee,zz);if(h>rem)continue;let m2=rotm[m],uu=T[ui+m2],vv=E[vi+m2],ww=S[wi+m2],h2=gh(uu,vv,ww);if(h2>rem)continue;let m3=rotm2[m],xx=T[xi+m3],yy=E[yi+m3],ll=S[li+m3],h3=gh(xx,yy,ll);if(h3>rem)continue;let aa=E4[ai+m],bb=E4[bi+m],gg=E4[gi+m],ha=e4h(0,aa,ee),hb=e4h(1,bb,ee),hg=e4h(2,gg,ee),mx=Math.max(h,h2,h3,hc,ha,hb,hg);if(mx>rem)continue;let k0=jointNext(j0,m,0),k1=jointNext(j1,m,1),k2=jointNext(j2,m,2),k3=jointNext(j3,m,3),d0=jointD[k0],d1=jointD[k1],d2=jointD[k2],d3=jointD[k3];mx=Math.max(mx,d0,d1,d2,d3);if(mx>rem)continue;
     let eh=ejH(aa,bb,ee);mx=Math.max(mx,eh);if(mx>rem)continue;let q0=p0,q1=p1;if(depth<=6)q0|=m<<shift;else q1|=m<<shift;
     if(mx<=7){let tail=symTail(cc,tt,ee,aa,bb,gg,Math.min(7,rem));if(tail){let p=decode(q0,q1,depth).concat(tail);check(rev?p.reverse().map(inv):p);continue;}}
     if(depth>=Math.min(11,best.length-8))continue;let hs=h+h2+h3,es=ha+hb+hg,js=d0+d1+d2+d3,base=5*mx+2*hs+3*hc+es+2*js, hist=history+base;
     let val=mode===0?base+4*eh:mode===1?5*mx+2*hs+hc+es+js+8*eh:mode===2?5*mx+hs+3*hc+es+2*js+5*eh:base+2*eh;val=Math.min(511,val);let first=q0&31,group=groupsN===18?first:groupsN===6?first/3|0:groupsN===9?first%9:groupsN===54?first*3+((depth>=2?(q0>>>5&31)/3|0:0)%3):groupsN===36?(first/3|0)*6+(depth>=2?(q0>>>5&31)/3|0:0):groupsN===108?first*6+(depth>=2?(q0>>>5&31)/3|0:0):((first/3|0)*3+((depth>=2?q0>>>5&31:0)%3))%groupsN,off=group*512,vi2=off+val;if(val>cutoffs[group]||counts[vi2]>=quota)continue;let hash=(Math.imul(cc*2187+tt,0x9e3779b1)^Math.imul(ee,0x85ebca6b)^Math.imul(aa,0xc2b2ae35)^Math.imul(bb,0x27d4eb2f)^Math.imul(gg,0x165667b1)^Math.imul(group,0x27d4eb2f))>>>0,k=hash&mask;while(stamp[k]===generation&&hashes[k]!==hash)k=(k+1)&mask;if(stamp[k]===generation)continue;stamp[k]=generation;hashes[k]=hash;
     let ix=nn++,o=ix*stride;next[o]=tt;next[o+1]=ee;next[o+2]=zz;next[o+3]=cc;next[o+4]=aa;next[o+5]=bb;next[o+6]=gg;next[o+7]=uu;next[o+8]=vv;next[o+9]=ww;next[o+10]=xx;next[o+11]=yy;next[o+12]=ll;next[o+13]=q0;next[o+14]=q1;next[o+15]=f;next[o+16]=k0;next[o+17]=k1;next[o+18]=k2;next[o+19]=k3;next[o+20]=hist;link[ix]=-1;if(heads[vi2]===-1)heads[vi2]=ix;else link[tails[vi2]]=ix;tails[vi2]=ix;counts[vi2]++;let cut=cutoffs[group];if(val<=cut){let kept=++kepts[group];while(cut>0&&kept-counts[off+cut]>=quota){kept-=counts[off+cut];cut--;}kepts[group]=kept;cutoffs[group]=cut;}
    }
   }
   cnt=0;for(let group=0;group<groupsN;group++){let keep=0;for(let h=0;h<512&&keep<quota;h++)for(let k=heads[group*512+h];k!==-1&&keep<quota;k=link[k]){curr.set(next.subarray(k*stride,(k+1)*stride),cnt++*stride);keep++;}}if(!cnt||best.length<=14)break;
  }
 }
 return best;
}
function epBeam(s,inc,width=12000,mode=0,groupsN=18){if(inc.length<=14)return inc;let quota=Math.floor(width/groupsN);let best=inc,root=coordAxis(s),r2=coord(rotate(s)),r3=coord(rotate(rotate(s))),stride=21,maxN=width*18,curr=new Uint32Array(width*stride),next=new Uint32Array(width*stride),link=new Int32Array(width),prev=new Int32Array(width),heads=new Int32Array(512*groupsN),tails=new Int32Array(512*groupsN),counts=new Uint32Array(512*groupsN),cutoffs=new Int32Array(groupsN),kepts=new Int32Array(groupsN),hn=1<<Math.ceil(Math.log2(maxN*2)),stamp=new Uint32Array(hn),hashes=new Uint32Array(hn),mask=hn-1,generation=0,home=face(solved());
 function decode(a,b,n){let out=[];for(let i=0;i<n;i++)out.push(((i<6?a:b)>>>((i%6)*5))&31);return out;}
 function check(p){p=simplify(p);if(p.length>=best.length)return;let x=s;for(let m of p)x=apply(x,m);if(face(x)===home)best=p;}
 // Search from the original and inverse states. Every viable reverse match is verified.
 for(let rev=0;rev<2;rev++){
  let start=rev?invert(s):s;root=coordAxis(start);r2=coord(rotate(start));r3=coord(rotate(rotate(start)));curr.set(root.concat(r2.slice(0,3),r3.slice(0,3),[0,0,255],jSym.map(r=>jointCoord(start,r)),[0]));let cnt=1;
  for(let depth=1;depth<=Math.min(11,best.length-8);depth++){
   generation++;heads.fill(-1);tails.fill(-1);counts.fill(0);cutoffs.fill(511);kepts.fill(0);let nn=0,shift=((depth-1)%6)*5,rem=best.length-depth-1;
   for(let i=0;i<cnt;i++){let j=i*stride,t=curr[j],e=curr[j+1],z=curr[j+2],c=curr[j+3],a=curr[j+4],b=curr[j+5],g=curr[j+6],u=curr[j+7],v=curr[j+8],w=curr[j+9],x=curr[j+10],y=curr[j+11],l=curr[j+12],p0=curr[j+13],p1=curr[j+14],last=curr[j+15],j0=curr[j+16],j1=curr[j+17],j2=curr[j+18],j3=curr[j+19],history=curr[j+20];let ti=t*18,ei=e*18,zi=z*18,ci=c*18,ai=a*18,bi=b*18,gi=g*18,ui=u*18,vi=v*18,wi=w*18,xi=x*18,yi=y*18,li=l*18;
    for(let m=0;m<18;m++){let f=m/3|0;if(skip(f,last))continue;let tt=T[ti+m],ee=E[ei+m],zz=S[zi+m],cc=C18[ci+m],hc=ch(cc,tt);if(hc>rem)continue;let h=gh(tt,ee,zz);if(h>rem)continue;let m2=rotm[m],uu=T[ui+m2],vv=E[vi+m2],ww=S[wi+m2],h2=gh(uu,vv,ww);if(h2>rem)continue;let m3=rotm2[m],xx=T[xi+m3],yy=E[yi+m3],ll=S[li+m3],h3=gh(xx,yy,ll);if(h3>rem)continue;let aa=E4[ai+m],bb=E4[bi+m],gg=E4[gi+m],ha=e4h(0,aa,ee),hb=e4h(1,bb,ee),hg=e4h(2,gg,ee),mx=Math.max(h,h2,h3,hc,ha,hb,hg);if(mx>rem)continue;let k0=jointNext(j0,m,0),k1=jointNext(j1,m,1),k2=jointNext(j2,m,2),k3=jointNext(j3,m,3),d0=jointD[k0],d1=jointD[k1],d2=jointD[k2],d3=jointD[k3];mx=Math.max(mx,d0,d1,d2,d3);if(mx>rem)continue;
     let eh=ejH(aa,bb,ee);mx=Math.max(mx,eh);if(mx>rem)continue;let ph=epH(aa,bb,gg,rem);mx=Math.max(mx,ph);if(mx>rem)continue;let q0=p0,q1=p1;if(depth<=6)q0|=m<<shift;else q1|=m<<shift;
     if(mx<=7){let tail=symTail(cc,tt,ee,aa,bb,gg,Math.min(7,rem));if(tail){let p=decode(q0,q1,depth).concat(tail);check(rev?p.reverse().map(inv):p);continue;}}
     if(depth>=Math.min(11,best.length-8))continue;let hs=h+h2+h3,es=ha+hb+hg,js=d0+d1+d2+d3,base=5*mx+2*hs+3*hc+es+2*js, hist=history+base;
     let val=mode===0?base+4*ph+2*eh:mode===1?5*mx+2*hs+hc+es+js+8*ph+3*eh:mode===2?5*mx+hs+3*hc+es+2*js+5*ph+4*eh:mode===3?base+2*ph:mode===4?5*mx+3*hs+4*hc+6*ph+4*eh:mode===5?5*mx+hs+5*hc+7*ph+5*eh:mode===6?6*mx+3*hc+5*ph+3*eh+js:mode===7?4*mx+2*hs+hc+8*ph+6*eh+3*js:mode===8?5*mx+3*hc+3*ph+4*eh+2*js+Math.floor(hist/(depth*4)):mode===9?base+3*ph+3*eh+((Math.imul(cc+tt,17)^Math.imul(ee+aa,251)^bb^gg)>>>0)%11:base+4*ph+2*eh;val=Math.min(511,val);let first=q0&31,group=groupsN===18?first:groupsN===6?first/3|0:groupsN===9?first%9:groupsN===54?first*3+((depth>=2?(q0>>>5&31)/3|0:0)%3):groupsN===36?(first/3|0)*6+(depth>=2?(q0>>>5&31)/3|0:0):groupsN===108?first*6+(depth>=2?(q0>>>5&31)/3|0:0):((first/3|0)*3+((depth>=2?q0>>>5&31:0)%3))%groupsN,off=group*512,vi2=off+val;if(kepts[group]>=quota&&val>=cutoffs[group])continue;let hash=(Math.imul(cc*2187+tt,0x9e3779b1)^Math.imul(ee,0x85ebca6b)^Math.imul(aa,0xc2b2ae35)^Math.imul(bb,0x27d4eb2f)^Math.imul(gg,0x165667b1)^Math.imul(group,0x27d4eb2f))>>>0,k=hash&mask;while(stamp[k]===generation&&hashes[k]!==hash)k=(k+1)&mask;if(stamp[k]===generation)continue;stamp[k]=generation;hashes[k]=hash;
     let ix;if(kepts[group]<quota){ix=group*quota+kepts[group]++;}else{let worst=off+cutoffs[group];ix=tails[worst];let p=prev[ix];tails[worst]=p;if(p<0)heads[worst]=-1;else link[p]=-1;counts[worst]--;}let o=ix*stride;next[o]=tt;next[o+1]=ee;next[o+2]=zz;next[o+3]=cc;next[o+4]=aa;next[o+5]=bb;next[o+6]=gg;next[o+7]=uu;next[o+8]=vv;next[o+9]=ww;next[o+10]=xx;next[o+11]=yy;next[o+12]=ll;next[o+13]=q0;next[o+14]=q1;next[o+15]=f;next[o+16]=k0;next[o+17]=k1;next[o+18]=k2;next[o+19]=k3;next[o+20]=hist;link[ix]=-1;prev[ix]=tails[vi2];if(heads[vi2]===-1)heads[vi2]=ix;else link[tails[vi2]]=ix;tails[vi2]=ix;counts[vi2]++;if(kepts[group]===quota){let cut=cutoffs[group];while(cut>val&&!counts[off+cut])cut--;cutoffs[group]=cut;}
    }
   }
   cnt=0;for(let group=0;group<groupsN;group++){let keep=0;for(let h=0;h<512&&keep<quota;h++)for(let k=heads[group*512+h];k!==-1&&keep<quota;k=link[k]){curr.set(next.subarray(k*stride,(k+1)*stride),cnt++*stride);keep++;}}if(!cnt||best.length<=14)break;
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

function epFrame(s,inc,width=12000,mode=0,groupsN=18,r=0){if(!r)return epBeam(s,inc,width,mode,groupsN);let y=sym[r];
 let [t,e,z,c,a,b,g]=coordAxis(s),p=rotatePerm(s[0],y),tt=twAdd[twRot[r*2187+t]*2187+twistDelta(s[0],y)],ee=transformEdge(r,e,a,b,g),ep=zero(12);for(let k=0;k<3;k++){let x=unrank4(ee[k+1]);for(let j=0;j<4;j++)ep[x[j]]=groups[k][j];}let x=[p,unori(tt,8,3),ep,unori(ee[0],12,2)],b0=inc.map(m=>symMoves[r*18+m]);if(!verified(x,b0))throw Error('frame check');let ans=epBeam(x,b0,width,mode,groupsN).map(m=>symMoves[invsym[r]*18+m]);return verified(s,ans)&&ans.length<inc.length?ans:inc;}

const fast=(()=>{const module={exports:{}};
"use strict";

var min2phase = (function() {
	var USE_TWST_FLIP_PRUN = true;
	var PARTIAL_INIT_LEVEL = 2;

	var MAX_PRE_MOVES = 20;
	var TRY_INVERSE = true;
	var TRY_THREE_AXES = true;

	var USE_CONJ_PRUN = USE_TWST_FLIP_PRUN;
	var MIN_P1LENGTH_PRE = 7;
	var MAX_DEPTH2 = 13;

	var INVERSE_SOLUTION = 0x2;

	function Search() {
		this.move = [];
		this.moveSol = [];

		this.nodeUD = [];

		this.valid1 = 0;
		this.allowShorter = false;
		this.cc = new CubieCube();
		this.urfCubieCube = [];
		this.urfCoordCube = [];
		this.phase1Cubie = [];

		this.preMoveCubes = [];
		this.preMoves = [];
		this.preMoveLen = 0;
		this.maxPreMoves = 0;

		this.isRec = false;
		for (var i = 0; i < 21; i++) {
			this.nodeUD[i] = new CoordCube();
			this.phase1Cubie[i] = new CubieCube();
		}
		for (var i = 0; i < 6; i++) {
			this.urfCubieCube[i] = new CubieCube();
			this.urfCoordCube[i] = new CoordCube();
		}
		for (var i = 0; i < MAX_PRE_MOVES; i++) {
			this.preMoveCubes[i + 1] = new CubieCube();
		}
	}

	var Ux1 = 0;
	var Ux2 = 1;
	var Ux3 = 2;
	var Rx1 = 3;
	var Rx2 = 4;
	var Rx3 = 5;
	var Fx1 = 6;
	var Fx2 = 7;
	var Fx3 = 8;
	var Dx1 = 9;
	var Dx2 = 10;
	var Dx3 = 11;
	var Lx1 = 12;
	var Lx2 = 13;
	var Lx3 = 14;
	var Bx1 = 15;
	var Bx2 = 16;
	var Bx3 = 17;

	var N_MOVES = 18;
	var N_MOVES2 = 10;
	var N_FLIP = 2048;
	var N_FLIP_SYM = 336;
	var N_TWST = 2187;
	var N_TWST_SYM = 324;
	var N_PERM = 40320;
	var N_PERM_SYM = 2768;
	var N_MPERM = 24;
	var N_SLICE = 495;
	var N_COMB = 140;

	var SYM_E2C_MAGIC = 0x00DDDD00;
	var Cnk = [];
	var fact = [1];
	var move2str = [
		"U ", "U2", "U'", "R ", "R2", "R'", "F ", "F2", "F'",
		"D ", "D2", "D'", "L ", "L2", "L'", "B ", "B2", "B'"
	];
	var ud2std = [Ux1, Ux2, Ux3, Rx2, Fx2, Dx1, Dx2, Dx3, Lx2, Bx2, Rx1, Rx3, Fx1, Fx3, Lx1, Lx3, Bx1, Bx3];
	var std2ud = [];
	var ckmv2bit = [];
	var urfMove = [
		[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17],
		[6, 7, 8, 0, 1, 2, 3, 4, 5, 15, 16, 17, 9, 10, 11, 12, 13, 14],
		[3, 4, 5, 6, 7, 8, 0, 1, 2, 12, 13, 14, 15, 16, 17, 9, 10, 11],
		[2, 1, 0, 5, 4, 3, 8, 7, 6, 11, 10, 9, 14, 13, 12, 17, 16, 15],
		[8, 7, 6, 2, 1, 0, 5, 4, 3, 17, 16, 15, 11, 10, 9, 14, 13, 12],
		[5, 4, 3, 8, 7, 6, 2, 1, 0, 14, 13, 12, 17, 16, 15, 11, 10, 9]
	];

	{ // init util
		for (var i = 0; i < 18; i++) {
			std2ud[ud2std[i]] = i;
		}
		for (var i = 0; i < 10; i++) {
			var ix = ~~(ud2std[i] / 3);
			ckmv2bit[i] = 0;
			for (var j = 0; j < 10; j++) {
				var jx = ~~(ud2std[j] / 3);
				ckmv2bit[i] |= ((ix == jx) || ((ix % 3 == jx % 3) && (ix >= jx)) ? 1 : 0) << j;
			}
		}
		ckmv2bit[10] = 0;
		for (var i = 0; i < 13; i++) {
			Cnk[i] = [];
			fact[i + 1] = fact[i] * (i + 1);
			Cnk[i][0] = Cnk[i][i] = 1;
			for (var j = 1; j < 13; j++) {
				Cnk[i][j] = j <= i ? Cnk[i - 1][j - 1] + Cnk[i - 1][j] : 0;
			}
		}
	}

	function setPruning(table, index, value) {
		table[index >> 3] ^= value << (index << 2); // index << 2 <=> (index & 7) << 2
	}

	function getPruning(table, index) {
		return table[index >> 3] >> (index << 2) & 0xf; // index << 2 <=> (index & 7) << 2
	}

	function getPruningMax(maxValue, table, index) {
		return Math.min(maxValue, table[index >> 3] >> (index << 2) & 0xf);
	}

	function hasZero(val) {
		return ((val - 0x11111111) & ~val & 0x88888888) != 0;
	}

	function ESym2CSym(idx) {
		return idx ^ (SYM_E2C_MAGIC >> ((idx & 0xf) << 1) & 3);
	}

	function getPermSymInv(idx, sym, isCorner) {
		var idxi = PermInvEdgeSym[idx];
		if (isCorner) {
			idxi = ESym2CSym(idxi);
		}
		return idxi & 0xfff0 | SymMult[idxi & 0xf][sym];
	}

	function CubieCube() {
		this.ca = [0, 1, 2, 3, 4, 5, 6, 7];
		this.ea = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11];
	}

	function setNPerm(arr, idx, n) {
		n--;
		var val = 0x76543210;
		for (var i = 0; i < n; ++i) {
			var p = fact[n - i];
			var v = ~~(idx / p);
			idx %= p;
			v <<= 2;
			arr[i] = arr[i] & 0xf0 | val >> v & 0xf;
			var m = (1 << v) - 1;
			val = (val & m) + (val >> 4 & ~m);
		}
		arr[n] = arr[n] & 0xf0 | val & 0xf;
	}

	function getNPerm(arr, n) {
		var idx = 0,
			val = 0x76543210;
		for (var i = 0; i < n - 1; ++i) {
			var v = (arr[i] & 0xf) << 2;
			idx = (n - i) * idx + (val >> v & 0xf);
			val -= 0x11111110 << v;
		}
		return idx;
	}

	function setNPermFull(arr, idx, n) {
		arr[n - 1] = arr[n - 1] & 0xf0;
		for (var i = n - 2; i >= 0; --i) {
			arr[i] = arr[i] & 0xf0 | idx % (n - i);
			idx = ~~(idx / (n - i));
			for (var j = i + 1; j < n; ++j) {
				if ((arr[j] & 0xf) >= (arr[i] & 0xf)) {
					arr[j] += 1;
				}
			}
		}
	}

	function getNPermFull(arr, n) {
		var idx = 0;
		for (var i = 0; i < n; ++i) {
			idx *= n - i;
			for (var j = i + 1; j < n; ++j) {
				if ((arr[j] & 0xf) < (arr[i] & 0xf)) {
					++idx;
				}
			}
		}
		return idx;
	}

	function getComb(arr, mask) {
		var end = arr.length - 1;
		var idxC = 0,
			r = 4;
		for (var i = end; i >= 0; i--) {
			var perm = arr[i] & 0xf;
			if ((perm & 0xc) == mask) {
				idxC += Cnk[i][r--];
			}
		}
		return idxC;
	}

	function setComb(arr, idxC, mask) {
		var end = arr.length - 1;
		var r = 4,
			fill = end;
		for (var i = end; i >= 0; i--) {
			if (idxC >= Cnk[i][r]) {
				idxC -= Cnk[i][r--];
				arr[i] = arr[i] & 0xf0 | r | mask;
			} else {
				if ((fill & 0xc) == mask) {
					fill -= 4;
				}
				arr[i] = arr[i] & 0xf0 | fill--;
			}
		}
	}

	function getNParity(idx, n) {
		var p = 0;
		for (var i = n - 2; i >= 0; i--) {
			p ^= idx % (n - i);
			idx = ~~(idx / (n - i));
		}
		return p & 1;
	}
	CubieCube.EdgeMult = function(a, b, prod) {
		for (var ed = 0; ed < 12; ed++) {
			prod.ea[ed] = a.ea[b.ea[ed] & 0xf] ^ (b.ea[ed] & 0x10);
		}
	}
	CubieCube.CornMult = function(a, b, prod) {
		for (var corn = 0; corn < 8; corn++) {
			var ori = ((a.ca[b.ca[corn] & 0xf] >> 4) + (b.ca[corn] >> 4)) % 3;
			prod.ca[corn] = a.ca[b.ca[corn] & 0xf] & 0xf | ori << 4;
		}
	}
	CubieCube.CornMultFull = function(a, b, prod) {
		for (var corn = 0; corn < 8; corn++) {
			var oriA = a.ca[b.ca[corn] & 0xf] >> 4;
			var oriB = b.ca[corn] >> 4;
			var ori = oriA + ((oriA < 3) ? oriB : 6 - oriB);
			ori = ori % 3 + ((oriA < 3) == (oriB < 3) ? 0 : 3);
			prod.ca[corn] = a.ca[b.ca[corn] & 0xf] & 0xf | ori << 4;
		}
	}
	CubieCube.CornConjugate = function(a, idx, b) {
		var sinv = SymCube[SymMultInv[0][idx]];
		var s = SymCube[idx];
		for (var corn = 0; corn < 8; corn++) {
			var oriA = sinv.ca[a.ca[s.ca[corn] & 0xf] & 0xf] >> 4;
			var oriB = a.ca[s.ca[corn] & 0xf] >> 4;
			var ori = (oriA < 3) ? oriB : (3 - oriB) % 3;
			b.ca[corn] = sinv.ca[a.ca[s.ca[corn] & 0xf] & 0xf] & 0xf | ori << 4;
		}
	}
	CubieCube.EdgeConjugate = function(a, idx, b) {
		var sinv = SymCube[SymMultInv[0][idx]];
		var s = SymCube[idx];
		for (var ed = 0; ed < 12; ed++) {
			b.ea[ed] = sinv.ea[a.ea[s.ea[ed] & 0xf] & 0xf] ^ (a.ea[s.ea[ed] & 0xf] & 0x10) ^ (s.ea[ed] & 0x10);
		}
	}
	CubieCube.prototype.init = function(ca, ea) {
		this.ca = ca.slice();
		this.ea = ea.slice();
		return this;
	}
	CubieCube.prototype.initCoord = function(cperm, twst, eperm, flip) {
		setNPerm(this.ca, cperm, 8);
		this.setTwst(twst);
		setNPermFull(this.ea, eperm, 12);
		this.setFlip(flip);
		return this;
	}
	CubieCube.prototype.isEqual = function(c) {
		for (var i = 0; i < 8; i++) {
			if (this.ca[i] != c.ca[i]) {
				return false;
			}
		}
		for (var i = 0; i < 12; i++) {
			if (this.ea[i] != c.ea[i]) {
				return false;
			}
		}
		return true;
	}
	CubieCube.prototype.setFlip = function(idx) {
		var parity = 0;
		for (var i = 10; i >= 0; i--, idx >>= 1) {
			this.ea[i] = this.ea[i] & 0xf | (idx & 1) << 4;
			parity ^= this.ea[i];
		}
		this.ea[11] = this.ea[11] & 0xf | parity & 0x10;
	}
	CubieCube.prototype.getFlip = function() {
		var idx = 0;
		for (var i = 0; i < 11; i++) {
			idx = idx << 1 | this.ea[i] >> 4 & 1;
		}
		return idx;
	}
	CubieCube.prototype.getFlipSym = function() {
		return FlipR2S[this.getFlip()];
	}
	CubieCube.prototype.setTwst = function(idx) {
		var twst = 15;
		for (var i = 6; i >= 0; i--, idx = ~~(idx / 3)) {
			this.ca[i] = this.ca[i] & 0xf | idx % 3 << 4;
			twst -= this.ca[i] >> 4;
		}
		this.ca[7] = this.ca[7] & 0xf | (twst % 3) << 4;
	}
	CubieCube.prototype.getTwst = function() {
		var idx = 0;
		for (var i = 0; i < 7; i++) {
			idx += (idx << 1) + (this.ca[i] >> 4);
		}
		return idx;
	}
	CubieCube.prototype.getTwstSym = function() {
		return TwstR2S[this.getTwst()];
	}
	CubieCube.prototype.setCPerm = function(idx) {
		setNPerm(this.ca, idx, 8);
	}
	CubieCube.prototype.getCPerm = function() {
		return getNPerm(this.ca, 8);
	}
	CubieCube.prototype.getCPermSym = function() {
		return ESym2CSym(EPermR2S[getNPerm(this.ca, 8)]);
	}
	CubieCube.prototype.setEPerm = function(idx) {
		setNPerm(this.ea, idx, 8);
	}
	CubieCube.prototype.getEPerm = function() {
		return getNPerm(this.ea, 8);
	}
	CubieCube.prototype.getEPermSym = function() {
		return EPermR2S[getNPerm(this.ea, 8)];
	}
	CubieCube.prototype.getSlice = function() {
		return 494 - getComb(this.ea, 8);
	}
	CubieCube.prototype.setSlice = function(idx) {
		setComb(this.ea, 494 - idx, 8);
	}
	CubieCube.prototype.getMPerm = function() {
		return getNPermFull(this.ea, 12) % 24;
	}
	CubieCube.prototype.setMPerm = function(idx) {
		setNPermFull(this.ea, idx, 12);
	}
	CubieCube.prototype.getCComb = function() {
		return getComb(this.ca, 0);
	}
	CubieCube.prototype.setCComb = function(idx) {
		setComb(this.ca, idx, 0);
	}
	CubieCube.prototype.URFConjugate = function() {
		var temps = new CubieCube();
		CubieCube.CornMult(CubieCube.urf2, this, temps);
		CubieCube.CornMult(temps, CubieCube.urf1, this);
		CubieCube.EdgeMult(CubieCube.urf2, this, temps);
		CubieCube.EdgeMult(temps, CubieCube.urf1, this);
	}
	var cornerFacelet = [
		[8, 9, 20],
		[6, 18, 38],
		[0, 36, 47],
		[2, 45, 11],
		[29, 26, 15],
		[27, 44, 24],
		[33, 53, 42],
		[35, 17, 51]
	];
	var edgeFacelet = [
		[5, 10],
		[7, 19],
		[3, 37],
		[1, 46],
		[32, 16],
		[28, 25],
		[30, 43],
		[34, 52],
		[23, 12],
		[21, 41],
		[50, 39],
		[48, 14]
	];
	CubieCube.prototype.toFaceCube = function(cFacelet, eFacelet) {
		cFacelet = cFacelet || cornerFacelet;
		eFacelet = eFacelet || edgeFacelet;
		var ts = "URFDLB";
		var f = [];
		for (var i = 0; i < 54; i++) {
			f[i] = ts[~~(i / 9)];
		}
		for (var c = 0; c < 8; c++) {
			var j = this.ca[c] & 0xf; // cornercubie with index j is at
			var ori = this.ca[c] >> 4; // Orientation of this cubie
			for (var n = 0; n < 3; n++)
				f[cFacelet[c][(n + ori) % 3]] = ts[~~(cFacelet[j][n] / 9)];
		}
		for (var e = 0; e < 12; e++) {
			var j = this.ea[e] & 0xf; // edgecubie with index j is at edgeposition
			var ori = this.ea[e] >> 4; // Orientation of this cubie
			for (var n = 0; n < 2; n++)
				f[eFacelet[e][(n + ori) % 2]] = ts[~~(eFacelet[j][n] / 9)];
		}
		return f.join("");
	}
	CubieCube.prototype.invFrom = function(cc) {
		for (var edge = 0; edge < 12; edge++) {
			this.ea[cc.ea[edge] & 0xf] = edge & 0xf | cc.ea[edge] & 0x10;
		}
		for (var corn = 0; corn < 8; corn++) {
			this.ca[cc.ca[corn] & 0xf] = corn | 0x40 >> (cc.ca[corn] >> 4) & 0x30;
		}
		return this;
	}
	CubieCube.prototype.fromFacelet = function(facelet, cFacelet, eFacelet) {
		cFacelet = cFacelet || cornerFacelet;
		eFacelet = eFacelet || edgeFacelet;
		var count = 0;
		var f = [];
		var centers = facelet[4] + facelet[13] + facelet[22] + facelet[31] + facelet[40] + facelet[49];
		for (var i = 0; i < 54; ++i) {
			f[i] = centers.indexOf(facelet[i]);
			if (f[i] == -1) {
				return -1;
			}
			count += 1 << (f[i] << 2);
		}
		if (count != 0x999999) {
			return -1;
		}
		var col1, col2, i, j, ori;
		for (i = 0; i < 8; ++i) {
			for (ori = 0; ori < 3; ++ori)
				if (f[cFacelet[i][ori]] == 0 || f[cFacelet[i][ori]] == 3)
					break;
			col1 = f[cFacelet[i][(ori + 1) % 3]];
			col2 = f[cFacelet[i][(ori + 2) % 3]];
			for (j = 0; j < 8; ++j) {
				if (col1 == ~~(cFacelet[j][1] / 9) && col2 == ~~(cFacelet[j][2] / 9)) {
					this.ca[i] = j | ori % 3 << 4;
					break;
				}
			}
		}
		for (i = 0; i < 12; ++i) {
			for (j = 0; j < 12; ++j) {
				if (f[eFacelet[i][0]] == ~~(eFacelet[j][0] / 9) && f[eFacelet[i][1]] == ~~(eFacelet[j][1] / 9)) {
					this.ea[i] = j;
					break;
				}
				if (f[eFacelet[i][0]] == ~~(eFacelet[j][1] / 9) && f[eFacelet[i][1]] == ~~(eFacelet[j][0] / 9)) {
					this.ea[i] = j | 0x10;
					break;
				}
			}
		}
	}

	function CoordCube() {
		this.twst = 0;
		this.flip = 0;
		this.slice = 0;
		this.prun = 0;
		this.twstc = 0;
		this.flipc = 0;
	}
	CoordCube.prototype.set = function(node) {
		this.twst = node.twst;
		this.flip = node.flip;
		this.slice = node.slice;
		this.prun = node.prun;
		if (USE_CONJ_PRUN) {
			this.twstc = node.twstc;
			this.flipc = node.flipc;
		}
	}
	CoordCube.prototype.calcPruning = function(isPhase1) {
		this.prun = Math.max(
			getPruningMax(SliceTwstPrunMax, SliceTwstPrun,
				(this.twst >> 3) * N_SLICE + SliceConj[this.slice << 3 | this.twst & 7]),
			getPruningMax(SliceFlipPrunMax, SliceFlipPrun,
				(this.flip >> 3) * N_SLICE + SliceConj[this.slice << 3 | this.flip & 7]),
			USE_CONJ_PRUN ? getPruningMax(TwstFlipPrunMax, TwstFlipPrun,
				(this.twstc >> 3) << 11 | FlipS2RF[this.flipc ^ (this.twstc & 7)]) : 0,
			USE_TWST_FLIP_PRUN ? getPruningMax(TwstFlipPrunMax, TwstFlipPrun,
				(this.twst >> 3) << 11 | FlipS2RF[this.flip ^ (this.twst & 7)]) : 0
		);
	}
	CoordCube.prototype.setWithPrun = function(cc, depth) {
		this.twst = cc.getTwstSym();
		this.flip = cc.getFlipSym();
		this.prun = USE_TWST_FLIP_PRUN ? getPruningMax(TwstFlipPrunMax, TwstFlipPrun,
			(this.twst >> 3) << 11 | FlipS2RF[this.flip ^ (this.twst & 7)]) : 0;
		if (this.prun > depth) {
			return false;
		}
		this.slice = cc.getSlice();
		this.prun = Math.max(this.prun,
			getPruningMax(SliceTwstPrunMax, SliceTwstPrun,
				(this.twst >> 3) * N_SLICE + SliceConj[this.slice << 3 | this.twst & 7]),
			getPruningMax(SliceFlipPrunMax, SliceFlipPrun,
				(this.flip >> 3) * N_SLICE + SliceConj[this.slice << 3 | this.flip & 7]));
		if (this.prun > depth) {
			return false;
		}
		if (USE_CONJ_PRUN) {
			var pc = new CubieCube();
			CubieCube.CornConjugate(cc, 1, pc);
			CubieCube.EdgeConjugate(cc, 1, pc);
			this.twstc = pc.getTwstSym();
			this.flipc = pc.getFlipSym();
			this.prun = Math.max(this.prun,
				getPruningMax(TwstFlipPrunMax, TwstFlipPrun,
					(this.twstc >> 3) << 11 | FlipS2RF[this.flipc ^ (this.twstc & 7)]));
		}
		return this.prun <= depth;
	}
	CoordCube.prototype.doMovePrun = function(cc, m, isPhase1) {
		this.slice = SliceMove[cc.slice * N_MOVES + m];
		this.flip = FlipMove[(cc.flip >> 3) * N_MOVES + Sym8Move[m << 3 | cc.flip & 7]] ^ (cc.flip & 7);
		this.twst = TwstMove[(cc.twst >> 3) * N_MOVES + Sym8Move[m << 3 | cc.twst & 7]] ^ (cc.twst & 7);
		this.prun = Math.max(
			getPruningMax(SliceTwstPrunMax, SliceTwstPrun,
				(this.twst >> 3) * N_SLICE + SliceConj[this.slice << 3 | this.twst & 7]),
			getPruningMax(SliceFlipPrunMax, SliceFlipPrun,
				(this.flip >> 3) * N_SLICE + SliceConj[this.slice << 3 | this.flip & 7]),
			USE_TWST_FLIP_PRUN ? getPruningMax(TwstFlipPrunMax, TwstFlipPrun,
				(this.twst >> 3) << 11 | FlipS2RF[this.flip ^ (this.twst & 7)]) : 0);
		return this.prun;
	}
	CoordCube.prototype.doMovePrunConj = function(cc, m) {
		m = SymMove[3][m];
		this.flipc = FlipMove[(cc.flipc >> 3) * N_MOVES + Sym8Move[m << 3 | cc.flipc & 7]] ^ (cc.flipc & 7);
		this.twstc = TwstMove[(cc.twstc >> 3) * N_MOVES + Sym8Move[m << 3 | cc.twstc & 7]] ^ (cc.twstc & 7);
		return getPruningMax(TwstFlipPrunMax, TwstFlipPrun,
			(this.twstc >> 3) << 11 | FlipS2RF[this.flipc ^ (this.twstc & 7)]);
	}
	Search.prototype.solution = function(facelets, maxDepth, probeMax, probeMin, verbose, firstAxisFilter, lastAxisFilter) {
		initPrunTables();
		var check = this.verify(facelets);
		if (check != 0) {
			return "Error " + Math.abs(check);
		}
		if (maxDepth === undefined) {
			maxDepth = 21;
		}
		if (probeMax === undefined) {
			probeMax = 1e9;
		}
		if (probeMin === undefined) {
			probeMin = 0;
		}
		if (verbose === undefined) {
			verbose = 0;
		}
		this.sol = maxDepth + 1;
		this.probe = 0;
		this.probeMax = probeMax;
		this.probeMin = Math.min(probeMin, probeMax);
		this.verbose = verbose;
		this.moveSol = null;
		this.isRec = false;
		this.firstFilters = [0, 0, 0, 0, 0, 0];
		this.lastFilters = [0, 0, 0, 0, 0, 0];
		for (var i = 0; i < 3; i++) {
			if (firstAxisFilter !== undefined) {
				this.firstFilters[i] |= 0xe07 << (~~(urfMove[(3 - i) % 3][firstAxisFilter * 3] / 3)) * 3;
				this.lastFilters[i + 3] |= 0xe07 << (~~(urfMove[(3 - i) % 3][firstAxisFilter * 3] / 3)) * 3;
			}
			if (lastAxisFilter !== undefined) {
				this.lastFilters[i] |= 0xe07 << (~~(urfMove[(3 - i) % 3][lastAxisFilter * 3] / 3)) * 3;
				this.firstFilters[i + 3] |= 0xe07 << (~~(urfMove[(3 - i) % 3][lastAxisFilter * 3] / 3)) * 3;
			}
		}
		this.initSearch();
		return this.search();
	}

	Search.prototype.initSearch = function() {
		this.conjMask = (TRY_INVERSE ? 0 : 0x38) | (TRY_THREE_AXES ? 0 : 0x36);
		this.maxPreMoves = this.conjMask > 7 ? 0 : Math.min(MAX_PRE_MOVES,this.preLimit??MAX_PRE_MOVES);

		for (var i = 0; i < 6; i++) {
			this.urfCubieCube[i].init(this.cc.ca, this.cc.ea);
			this.urfCoordCube[i].setWithPrun(this.urfCubieCube[i], 20);
			this.cc.URFConjugate();
			if (i % 3 == 2) {
				var tmp = new CubieCube().invFrom(this.cc);
				this.cc.init(tmp.ca, tmp.ea);
			}
		}
	}

	Search.prototype.next = function(probeMax, probeMin, verbose) {
		this.probe = 0;
		this.probeMax = probeMax;
		this.probeMin = Math.min(probeMin, probeMax);
		this.moveSol = null;
		this.isRec = true;
		this.verbose = verbose;
		return this.search();
	}

	Search.prototype.verify = function(facelets) {
		if (this.cc.fromFacelet(facelets) == -1) {
			return -1;
		}
		var sum = 0;
		var edgeMask = 0;
		for (var e = 0; e < 12; e++) {
			edgeMask |= 1 << (this.cc.ea[e] & 0xf);
			sum ^= this.cc.ea[e] >> 4;
		}
		if (edgeMask != 0xfff) {
			return -2; // missing edges
		}
		if (sum != 0) {
			return -3;
		}
		var cornMask = 0;
		sum = 0;
		for (var c = 0; c < 8; c++) {
			cornMask |= 1 << (this.cc.ca[c] & 0xf);
			sum += this.cc.ca[c] >> 4;
		}
		if (cornMask != 0xff) {
			return -4; // missing corners
		}
		if (sum % 3 != 0) {
			return -5; // twisted corner
		}
		if ((getNParity(getNPermFull(this.cc.ea, 12), 12) ^ getNParity(this.cc.getCPerm(), 8)) != 0) {
			return -6; // parity error
		}
		return 0; // cube ok
	}

	Search.prototype.phase1PreMoves = function(maxl, lm, cc) {
		if (--this.workLeft <= 0) return 0;
		if (maxl == this.maxPreMoves - 1 && (this.lastFilter >> lm & 1) != 0) {
			return 1;
		}
		this.preMoveLen = this.maxPreMoves - maxl;
		if (this.preMoveLen>=(this.preMin??0)&&(this.isRec ? (this.depth1 == this.length1 - this.preMoveLen) :
			(this.preMoveLen == 0 || (0x36FB7 >> lm & 1) == 0))) {
			this.depth1 = this.length1 - this.preMoveLen;
			this.phase1Cubie[0].init(cc.ca, cc.ea) /* = cc*/ ;
			this.allowShorter = this.depth1 == MIN_P1LENGTH_PRE && this.preMoveLen != 0;

			if(this.nodeUD[this.depth1+1].setWithPrun(cc,this.depth1)){
    if(this.raw1){let t=0,e=0,z=0;for(let i=0;i<7;i++)t=t*3+(cc.ca[i]>>>4);for(let i=0;i<12;i++){let v=cc.ea[i];if((v&15)>=8)z|=1<<i;if(i<11)e=e*2+(v>>>4);}if(this.rawPhase(t,e,mi[z],this.depth1,-1)===0)return 0;}
    else if(this.phase1(this.nodeUD[this.depth1+1],this.depth1,-1)===0)return 0;
   }
		}

		if (maxl == 0 || this.preMoveLen + MIN_P1LENGTH_PRE >= this.length1) {
			return 1;
		}

		var skipMoves = 0;
		if (maxl == 1 || this.preMoveLen + 1 + MIN_P1LENGTH_PRE >= this.length1) { //last pre move
			skipMoves |= 0x36FB7; // 11 0110 1111 1011 0111
		}

		lm = ~~(lm / 3) * 3;
		for (var m = 0; m < 18; m++) {
			if (m == lm || m == lm - 9 || m == lm + 9) {
				m += 2;
				continue;
			}
			if (this.isRec && m != this.preMoves[this.maxPreMoves - maxl] || (skipMoves & 1 << m) != 0) {
				continue;
			}
			CubieCube.CornMult(moveCube[m], cc, this.preMoveCubes[maxl]);
			CubieCube.EdgeMult(moveCube[m], cc, this.preMoveCubes[maxl]);
			this.preMoves[this.maxPreMoves - maxl] = m;
			var ret = this.phase1PreMoves(maxl - 1, m, this.preMoveCubes[maxl]);
			if (ret == 0) {
				return 0;
			}
		}
		return 1;
	}

	Search.prototype.search = function() {
  if(this.fixedStage){this.length1=this.fixedStage[0];this.urfIdx=this.fixedStage[1];if(this.length1>=this.sol||(this.conjMask&1<<this.urfIdx))return 'Error 7';this.firstFilter=this.firstFilters[this.urfIdx];this.lastFilter=this.lastFilters[this.urfIdx];this.phase1PreMoves(this.maxPreMoves,-30,this.urfCubieCube[this.urfIdx],0);return this.moveSol==null?'Error 7':this.moveSol;}

		for (this.length1 = this.isRec ? this.length1 : 0; this.length1 < this.sol; this.length1++) {
			for (this.urfIdx = this.isRec ? this.urfIdx : 0; this.urfIdx < 6; this.urfIdx++) {
				if ((this.conjMask & 1 << this.urfIdx) != 0) {
					continue;
				}
				this.firstFilter = this.firstFilters[this.urfIdx];
				this.lastFilter = this.lastFilters[this.urfIdx];
				if (this.phase1PreMoves(this.maxPreMoves, -30, this.urfCubieCube[this.urfIdx], 0) == 0) {
					return this.moveSol == null ? "Error 8" : this.moveSol;
				}
			}
		}
		return this.moveSol == null ? "Error 7" : this.moveSol;
	}

	Search.prototype.initPhase2Pre = function() {
		this.isRec = false;
		if (this.probe >= (this.moveSol == null ? this.probeMax : this.probeMin)) {
			return 0;
		}
		++this.probe;

		for (var i = this.valid1; i < this.depth1; i++) {
			CubieCube.CornMult(this.phase1Cubie[i], moveCube[this.move[i]], this.phase1Cubie[i + 1]);
			CubieCube.EdgeMult(this.phase1Cubie[i], moveCube[this.move[i]], this.phase1Cubie[i + 1]);
		}
		this.valid1 = this.depth1;

		var ret = this.initPhase2(this.phase1Cubie[this.depth1]);
		if (this.workLeft <= 0) return 0;
		if (ret == 0 || this.preMoveLen == 0 || ret == 2) {
			return ret;
		}

		var m = ~~(this.preMoves[this.preMoveLen - 1] / 3) * 3 + 1;
		CubieCube.CornMult(moveCube[m], this.phase1Cubie[this.depth1], this.phase1Cubie[this.depth1 + 1]);
		CubieCube.EdgeMult(moveCube[m], this.phase1Cubie[this.depth1], this.phase1Cubie[this.depth1 + 1]);

		this.preMoves[this.preMoveLen - 1] += 2 - this.preMoves[this.preMoveLen - 1] % 3 * 2;
		ret = this.initPhase2(this.phase1Cubie[this.depth1 + 1]);
		this.preMoves[this.preMoveLen - 1] += 2 - this.preMoves[this.preMoveLen - 1] % 3 * 2;
		return ret;
	}
	Search.prototype.initPhase2 = function(phase2Cubie) {
		var p2corn = phase2Cubie.getCPermSym();
		var p2csym = p2corn & 0xf;
		p2corn >>= 4;
		var p2edge = phase2Cubie.getEPermSym();
		var p2esym = p2edge & 0xf;
		p2edge >>= 4;
		var p2mid = phase2Cubie.getMPerm();
		var prun = Math.max(
			getPruningMax(EPermCCombPPrunMax, EPermCCombPPrun,
				p2edge * N_COMB + CCombPConj[(Perm2CombP[p2corn] & 0xff) << 4 | SymMultInv[p2esym][p2csym]]),
			getPruningMax(MCPermPrunMax, MCPermPrun,
				p2corn * N_MPERM + MPermConj[p2mid << 4 | p2csym]));
		var maxDep2 = Math.min(MAX_DEPTH2, this.sol - this.length1);
		if (prun >= maxDep2) {
			return prun > maxDep2 ? 2 : 1;
		}
		var depth2;
		for (depth2 = maxDep2 - 1; depth2 >= prun; depth2--) {
			var ret = this.phase2(p2edge, p2esym, p2corn, p2csym, p2mid, depth2, this.depth1, 10);
			if (ret < 0) {
				break;
			}
			depth2 -= ret;
			this.moveSol = [];
			for (var i = 0; i < this.depth1 + depth2; i++) {
				this.appendSolMove(this.move[i]);
			}
			for (var i = this.preMoveLen - 1; i >= 0; i--) {
				this.appendSolMove(this.preMoves[i]);
			}
			this.sol = this.moveSol.length;
			this.moveSol = this.solutionToString();
		}
		if (this.workLeft <= 0 || (this.stopLen!==undefined&&this.sol<=this.stopLen)) return 0;
		if (depth2 != maxDep2 - 1) { //At least one solution has been found.
			return this.probe >= this.probeMin ? 0 : 1;
		} else {
			return 1;
		}
	}
	Search.prototype.phase1 = function(node, maxl, lm) {
		if (--this.workLeft <= 0) return 0;
		if (maxl == this.depth1 - 1 && (this.firstFilter >> lm & 1) != 0) {
			return 1;
		}
		if (node.prun == 0 && maxl < 5) {
			if (this.allowShorter || maxl == 0) {
				this.depth1 -= maxl;
				var ret = this.initPhase2Pre();
				this.depth1 += maxl;
				return ret;
			} else {
				return 1;
			}
		}
		for (var axis = 0; axis < 18; axis += 3) {
			if (axis == lm || axis == lm - 9) {
				continue;
			}
			for (var power = 0; power < 3; power++) {
				var m = axis + power;

				if (this.isRec && m != this.move[this.depth1 - maxl]) {
					continue;
				}

				var prun = this.nodeUD[maxl].doMovePrun(node, m, true);
				if (prun > maxl) {
					break;
				} else if (prun == maxl) {
					continue;
				}

				if (USE_CONJ_PRUN) {
					prun = this.nodeUD[maxl].doMovePrunConj(node, m);
					if (prun > maxl) {
						break;
					} else if (prun == maxl) {
						continue;
					}
				}
				this.move[this.depth1 - maxl] = m;
				this.valid1 = Math.min(this.valid1, this.depth1 - maxl);
				var ret = this.phase1(this.nodeUD[maxl], maxl - 1, axis);
				if (ret == 0) {
					return 0;
				} else if (ret == 2) {
					break;
				}
			}
		}
		return 1;
	}

 // Raw twist/flip/slice coordinates use the exact joint G1 pruning table.
 // This search is restricted by deterministic node counts and has no instance-specific data.
 Search.prototype.rawPhase=function(t,e,z,maxl,lm){let k=GKey[e*495+z],frame=k>>>28,base=k&0xfffffff,tt=GTw[frame*2187+t],i=base+tt,v=(G1[i>>>1]>>>((i&1)*4))&15;return this.rawPhaseSym(base,tt,frame,(v||GDEPTH+2)-1,maxl,lm);};
 Search.prototype.rawPhaseSym=function(base,t,frame,h,maxl,lm){
  if(--this.workLeft<=0)return 0;
  if(h>maxl)return 1;let d=this.depth1-maxl;
  if(maxl===this.depth1-1&&(this.firstFilter>>lm&1))return 1;
  if(h===0&&maxl<5){if(this.allowShorter||maxl===0){this.depth1-=maxl;let r=this.initPhase2Pre();this.depth1+=maxl;return r;}return 1;}
  if(maxl<=0)return 1;
  let ci=(base/2187|0)*18,fi=frame*18;
  for(let axis=0;axis<18;axis+=3){if(axis===lm||axis===lm-9)continue;for(let m=axis;m<axis+3;m++){
   let mm=GSMove[fi+m],k=GMC[ci+mm],r=k>>>28,bb=k&0xfffffff,tt=GTMove[(r*18+mm)*2187+t],i=bb+tt,v=(G1[i>>>1]>>>((i&1)*4))&15,hh=(v||GDEPTH+2)-1;if(hh>maxl)break;if(hh===maxl)continue;
   this.move[d]=m;this.valid1=Math.min(this.valid1,d);let ans=this.rawPhaseSym(bb,tt,GSComp[(r<<4)+frame],hh,maxl-1,axis);if(ans===0)return 0;if(ans===2)break;
  }}return 1;
 };

	Search.prototype.appendSolMove = function(curMove) {
		if (this.moveSol.length == 0) {
			this.moveSol.push(curMove);
			return;
		}
		var axisCur = ~~(curMove / 3);
		var axisLast = ~~(this.moveSol[this.moveSol.length - 1] / 3);
		if (axisCur == axisLast) {
			var pow = (curMove % 3 + this.moveSol[this.moveSol.length - 1] % 3 + 1) % 4;
			if (pow == 3) {
				this.moveSol.pop();
			} else {
				this.moveSol[this.moveSol.length - 1] = axisCur * 3 + pow;
			}
			return;
		}
		if (this.moveSol.length > 1 &&
			axisCur % 3 == axisLast % 3 &&
			axisCur == ~~(this.moveSol[this.moveSol.length - 2] / 3)) {
			var pow = (curMove % 3 + this.moveSol[this.moveSol.length - 2] % 3 + 1) % 4;
			if (pow == 3) {
				this.moveSol[this.moveSol.length - 2] = this.moveSol[this.moveSol.length - 1];
				this.moveSol.pop();
			} else {
				this.moveSol[this.moveSol.length - 2] = axisCur * 3 + pow;
			}
			return;
		}
		this.moveSol.push(curMove);
	}
	Search.prototype.phase2 = function(edge, esym, corn, csym, mid, maxl, depth, lm) {
		if (--this.workLeft <= 0) return -1;
		if (this.depth1 == 0 && depth == 1 && (this.firstFilter >> ud2std[lm] & 1) != 0) {
			return -1;
		}
		if (edge == 0 && corn == 0 && mid == 0 && (this.preMoveLen > 0 || (this.lastFilter >> ud2std[lm] & 1) == 0)) {
			return maxl;
		}
		var moveMask = ckmv2bit[lm];
		for (var m = 0; m < 10; m++) {
			if ((moveMask >> m & 1) != 0) {
				m += 0x42 >> m & 3;
				continue;
			}
			var midx = MPermMove[mid * N_MOVES2 + m];
			var cornx = CPermMove[corn * N_MOVES2 + SymMoveUD[csym][m]];
			var csymx = SymMult[cornx & 0xf][csym];
			cornx >>= 4;
			if (getPruningMax(MCPermPrunMax, MCPermPrun,
					cornx * N_MPERM + MPermConj[midx << 4 | csymx]) >= maxl) {
				continue;
			}
			var edgex = EPermMove[edge * N_MOVES2 + SymMoveUD[esym][m]];
			var esymx = SymMult[edgex & 0xf][esym];
			edgex >>= 4;
			if (getPruningMax(EPermCCombPPrunMax, EPermCCombPPrun,
					edgex * N_COMB + CCombPConj[(Perm2CombP[cornx] & 0xff) << 4 | SymMultInv[esymx][csymx]]) >= maxl) {
				continue;
			}
			var edgei = getPermSymInv(edgex, esymx, false);
			var corni = getPermSymInv(cornx, csymx, true);
			if (getPruningMax(EPermCCombPPrunMax, EPermCCombPPrun,
					(edgei >> 4) * N_COMB + CCombPConj[(Perm2CombP[corni >> 4] & 0xff) << 4 | SymMultInv[edgei & 0xf][corni & 0xf]]) >= maxl) {
				continue;
			}

			var ret = this.phase2(edgex, esymx, cornx, csymx, midx, maxl - 1, depth + 1, m);
			if (ret >= 0) {
				this.move[depth] = ud2std[m];
				return ret;
			}
		}
		return -1;
	}
	Search.prototype.solutionToString = function() {
		var sb = '';
		var urf = (this.verbose & INVERSE_SOLUTION) != 0 ? (this.urfIdx + 3) % 6 : this.urfIdx;
		if (urf < 3) {
			for (var s = 0; s < this.moveSol.length; ++s) {
				sb += move2str[urfMove[urf][this.moveSol[s]]] + ' ';
			}
		} else {
			for (var s = this.moveSol.length - 1; s >= 0; --s) {
				sb += move2str[urfMove[urf][this.moveSol[s]]] + ' ';
			}
		}
		return sb;
	}

	var moveCube = [];
	var SymCube = [];
	var SymMult = [];
	var SymMultInv = [];
	var SymMove = [];
	var SymMoveUD = [];
	var Sym8Move = [];
	var FlipS2R = [];
	var FlipR2S = [];
	var FlipSelfSym = [];
	var FlipS2RF = [];
	var TwstS2R = [];
	var TwstR2S = [];
	var TwstSelfSym = [];
	var EPermS2R = [];
	var EPermR2S = [];
	var PermSelfSym = [];
	var Perm2CombP = [];
	var PermInvEdgeSym = [];
	var TwstMove = [];
	var FlipMove = [];
	var SliceMove = [];
	var SliceConj = [];
	var SliceTwstPrun = [];
	var SliceFlipPrun = [];
	var TwstFlipPrun = [];

	//phase2
	var CPermMove = [];
	var EPermMove = [];
	var MPermMove = [];
	var MPermConj = [];
	var CCombPMove = [];
	var CCombPConj = [];
	var MCPermPrun = [];
	var EPermCCombPPrun = [];

	var TwstFlipPrunMax = 15;
	var SliceTwstPrunMax = 15;
	var SliceFlipPrunMax = 15;
	var MCPermPrunMax = 15;
	var EPermCCombPPrunMax = 15;

	{ //init move cubes
		for (var i = 0; i < 18; i++) {
			moveCube[i] = new CubieCube()
		}
		moveCube[0].initCoord(15120, 0, 119750400, 0);
		moveCube[3].initCoord(21021, 1494, 323403417, 0);
		moveCube[6].initCoord(8064, 1236, 29441808, 550);
		moveCube[9].initCoord(9, 0, 5880, 0);
		moveCube[12].initCoord(1230, 412, 2949660, 0);
		moveCube[15].initCoord(224, 137, 328552, 137);
		for (var a = 0; a < 18; a += 3) {
			for (var p = 0; p < 2; p++) {
				CubieCube.EdgeMult(moveCube[a + p], moveCube[a], moveCube[a + p + 1]);
				CubieCube.CornMult(moveCube[a + p], moveCube[a], moveCube[a + p + 1]);
			}
		}
		CubieCube.urf1 = new CubieCube().initCoord(2531, 1373, 67026819, 1367);
		CubieCube.urf2 = new CubieCube().initCoord(2089, 1906, 322752913, 2040);
	}

	function initBasic() {
		//init sym cubes
		var c = new CubieCube();
		var d = new CubieCube();
		var t;

		var f2 = new CubieCube().initCoord(28783, 0, 259268407, 0);
		var u4 = new CubieCube().initCoord(15138, 0, 119765538, 7);
		var lr2 = new CubieCube().initCoord(5167, 0, 83473207, 0);
		for (var i = 0; i < 8; i++) {
			lr2.ca[i] |= 3 << 4;
		}
		for (var i = 0; i < 16; i++) {
			SymCube[i] = new CubieCube().init(c.ca, c.ea);
			CubieCube.CornMultFull(c, u4, d);
			CubieCube.EdgeMult(c, u4, d);
			c.init(d.ca, d.ea);
			if (i % 4 == 3) {
				CubieCube.CornMultFull(c, lr2, d);
				CubieCube.EdgeMult(c, lr2, d);
				c.init(d.ca, d.ea);
			}
			if (i % 8 == 7) {
				CubieCube.CornMultFull(c, f2, d);
				CubieCube.EdgeMult(c, f2, d);
				c.init(d.ca, d.ea);
			}
		}

		// gen sym tables
		for (var i = 0; i < 16; i++) {
			SymMult[i] = [];
			SymMultInv[i] = [];
			SymMove[i] = [];
			Sym8Move[i] = [];
			SymMoveUD[i] = [];
		}
		for (var i = 0; i < 16; i++) {
			for (var j = 0; j < 16; j++) {
				SymMult[i][j] = i ^ j ^ (0x14ab4 >> j & i << 1 & 2); // SymMult[i][j] = (i ^ j ^ (0x14ab4 >> j & i << 1 & 2)));
				SymMultInv[SymMult[i][j]][j] = i;
			}
		}

		c = new CubieCube();
		for (var s = 0; s < 16; s++) {
			for (var j = 0; j < 18; j++) {
				CubieCube.CornConjugate(moveCube[j], SymMultInv[0][s], c);
				outloop: for (var m = 0; m < 18; m++) {
					for (var k = 0; k < 8; k++) {
						if (moveCube[m].ca[k] != c.ca[k]) {
							continue outloop;
						}
					}
					SymMove[s][j] = m;
					SymMoveUD[s][std2ud[j]] = std2ud[m];
					break;
				}
				if (s % 2 == 0) {
					Sym8Move[j << 3 | s >> 1] = SymMove[s][j];
				}
			}
		}

		// init sym 2 raw tables
		function initSym2Raw(N_RAW, Sym2Raw, Raw2Sym, SelfSym, coord, setFunc, getFunc) {
			var N_RAW_HALF = (N_RAW + 1) >> 1;
			var c = new CubieCube();
			var d = new CubieCube();
			var count = 0;
			var sym_inc = coord >= 2 ? 1 : 2;
			var conjFunc = coord != 1 ? CubieCube.EdgeConjugate : CubieCube.CornConjugate;

			for (var i = 0; i < N_RAW; i++) {
				if (Raw2Sym[i] !== undefined) {
					continue;
				}
				setFunc.call(c, i);
				for (var s = 0; s < 16; s += sym_inc) {
					conjFunc(c, s, d);
					var idx = getFunc.call(d);
					if (USE_TWST_FLIP_PRUN && coord == 0) {
						FlipS2RF[count << 3 | s >> 1] = idx;
					}
					if (idx == i) {
						SelfSym[count] |= 1 << (s / sym_inc);
					}
					Raw2Sym[idx] = (count << 4 | s) / sym_inc;
				}
				Sym2Raw[count++] = i;
			}
			return count;
		}

		initSym2Raw(N_FLIP, FlipS2R, FlipR2S, FlipSelfSym, 0, CubieCube.prototype.setFlip, CubieCube.prototype.getFlip);
		initSym2Raw(N_TWST, TwstS2R, TwstR2S, TwstSelfSym, 1, CubieCube.prototype.setTwst, CubieCube.prototype.getTwst);
		initSym2Raw(N_PERM, EPermS2R, EPermR2S, PermSelfSym, 2, CubieCube.prototype.setEPerm, CubieCube.prototype.getEPerm);

		var cc = new CubieCube();
		for (var i = 0; i < N_PERM_SYM; i++) {
			setNPerm(cc.ea, EPermS2R[i], 8);
			Perm2CombP[i] = getComb(cc.ea, 0) + getNParity(EPermS2R[i], 8) * 70;
			c.invFrom(cc);
			PermInvEdgeSym[i] = EPermR2S[c.getEPerm()];
		}

		// init coord tables
		c = new CubieCube();
		d = new CubieCube();
		function initSymMoveTable(moveTable, SymS2R, N_SIZE, N_MOVES, setFunc, getFunc, multFunc, ud2std) {
			for (var i = 0; i < N_SIZE; i++) {
				setFunc.call(c, SymS2R[i]);
				for (var j = 0; j < N_MOVES; j++) {
					multFunc(c, moveCube[ud2std ? ud2std[j] : j], d);
					moveTable[i * N_MOVES + j] = getFunc.call(d);
				}
			}
		}

		initSymMoveTable(FlipMove, FlipS2R, N_FLIP_SYM, N_MOVES,
			CubieCube.prototype.setFlip, CubieCube.prototype.getFlipSym, CubieCube.EdgeMult);
		initSymMoveTable(TwstMove, TwstS2R, N_TWST_SYM, N_MOVES,
			CubieCube.prototype.setTwst, CubieCube.prototype.getTwstSym, CubieCube.CornMult);
		initSymMoveTable(EPermMove, EPermS2R, N_PERM_SYM, N_MOVES2,
			CubieCube.prototype.setEPerm, CubieCube.prototype.getEPermSym, CubieCube.EdgeMult, ud2std);
		initSymMoveTable(CPermMove, EPermS2R, N_PERM_SYM, N_MOVES2,
			CubieCube.prototype.setCPerm, CubieCube.prototype.getCPermSym, CubieCube.CornMult, ud2std);

		for (var i = 0; i < N_SLICE; i++) {
			c.setSlice(i);
			for (var j = 0; j < N_MOVES; j++) {
				CubieCube.EdgeMult(c, moveCube[j], d);
				SliceMove[i * N_MOVES + j] = d.getSlice();
			}
			for (var j = 0; j < 16; j += 2) {
				CubieCube.EdgeConjugate(c, SymMultInv[0][j], d);
				SliceConj[i << 3 | j >> 1] = d.getSlice();
			}
		}

		for (var i = 0; i < N_MPERM; i++) {
			c.setMPerm(i);
			for (var j = 0; j < N_MOVES2; j++) {
				CubieCube.EdgeMult(c, moveCube[ud2std[j]], d);
				MPermMove[i * N_MOVES2 + j] = d.getMPerm();
			}
			for (var j = 0; j < 16; j++) {
				CubieCube.EdgeConjugate(c, SymMultInv[0][j], d);
				MPermConj[i << 4 | j] = d.getMPerm();
			}
		}

		for (var i = 0; i < N_COMB; i++) {
			c.setCComb(i % 70);
			for (var j = 0; j < N_MOVES2; j++) {
				CubieCube.CornMult(c, moveCube[ud2std[j]], d);
				CCombPMove[i * N_MOVES2 + j] = d.getCComb() + 70 * ((0xA5 >> j & 1) ^ ~~(i / 70));
			}
			for (var j = 0; j < 16; j++) {
				CubieCube.CornConjugate(c, SymMultInv[0][j], d);
				CCombPConj[i << 4 | j] = d.getCComb() + 70 * ~~(i / 70);
			}
		}
	}

	//init pruning tables
	var InitPrunProgress = -1;

	function initRawSymPrun(PrunTable, N_RAW, N_SYM, RawMove, RawConj, SymMove, SelfSym, PrunFlag) {
		var SYM_SHIFT = PrunFlag & 0xf;
		var SYM_E2C_MAGIC = ((PrunFlag >> 4) & 1) == 1 ? 0x00DDDD00 : 0x00000000;
		var IS_PHASE2 = ((PrunFlag >> 5) & 1) == 1;
		var INV_DEPTH = PrunFlag >> 8 & 0xf;
		var MAX_DEPTH = PrunFlag >> 12 & 0xf;
		var MIN_DEPTH = PrunFlag >> 16 & 0xf;

		var SYM_MASK = (1 << SYM_SHIFT) - 1;
		var ISTFP = RawMove == null;
		var N_SIZE = N_RAW * N_SYM;
		var N_MOVES = IS_PHASE2 ? 10 : 18;
		var NEXT_AXIS_MAGIC = N_MOVES == 10 ? 0x42 : 0x92492;

		var depth = getPruning(PrunTable, N_SIZE) - 1;

		if (depth == -1) {
			for (var i = 0; i < (N_SIZE >> 3) + 1; i++) {
				PrunTable[i] = -1;
			}
			setPruning(PrunTable, 0, 0 ^ 0xf);
			depth = 0;
		} else {
			setPruning(PrunTable, N_SIZE, 0xf ^ (depth + 1));
		}

		var SEARCH_DEPTH = PARTIAL_INIT_LEVEL > 0 ?
			Math.min(Math.max(depth + 1, MIN_DEPTH), MAX_DEPTH) : MAX_DEPTH;

		while (depth < SEARCH_DEPTH) {
			var inv = depth > INV_DEPTH;
			var select = inv ? 0xf : depth;
			var selArrMask = select * 0x11111111;
			var check = inv ? depth : 0xf;
			depth++;
			InitPrunProgress++;
			var xorVal = depth ^ 0xf;
			var done = 0;
			var val = 0;
			for (var i = 0; i < N_SIZE; i++, val >>= 4) {
				if ((i & 7) == 0) {
					val = PrunTable[i >> 3];
					if (!hasZero(val ^ selArrMask)) {
						i += 7;
						continue;
					}
				}
				if ((val & 0xf) != select) {
					continue;
				}
				var raw = i % N_RAW;
				var sym = ~~(i / N_RAW);
				var flip = 0,
					fsym = 0;
				if (ISTFP) {
					flip = FlipR2S[raw];
					fsym = flip & 7;
					flip >>= 3;
				}

				for (var m = 0; m < N_MOVES; m++) {
					var symx = SymMove[sym * N_MOVES + m];
					var rawx;
					if (ISTFP) {
						rawx = FlipS2RF[
							FlipMove[flip * N_MOVES + Sym8Move[m << 3 | fsym]] ^
							fsym ^ (symx & SYM_MASK)];
					} else {
						rawx = RawConj[RawMove[raw * N_MOVES + m] << SYM_SHIFT | symx & SYM_MASK];
					}
					symx >>= SYM_SHIFT;
					var idx = symx * N_RAW + rawx;
					var prun = getPruning(PrunTable, idx);
					if (prun != check) {
						if (prun < depth - 1) {
							m += NEXT_AXIS_MAGIC >> m & 3;
						}
						continue;
					}
					done++;
					if (inv) {
						setPruning(PrunTable, i, xorVal);
						break;
					}
					setPruning(PrunTable, idx, xorVal);
					for (var j = 1, selfSym = SelfSym[symx];
							(selfSym >>= 1) != 0; j++) {
						if ((selfSym & 1) != 1) {
							continue;
						}
						var idxx = symx * N_RAW;
						if (ISTFP) {
							idxx += FlipS2RF[FlipR2S[rawx] ^ j];
						} else {
							idxx += RawConj[rawx << SYM_SHIFT | (j ^ (SYM_E2C_MAGIC >> (j << 1) & 3))];
						}
						if (getPruning(PrunTable, idxx) == check) {
							setPruning(PrunTable, idxx, xorVal);
							done++;
						}
					}
				}
			}
			// console.log(depth, done, InitPrunProgress);
		}
		setPruning(PrunTable, N_SIZE, (depth + 1) ^ 0xf);
		return depth + 1;
	}

	function doInitPrunTables(targetProgress) {
		if (USE_TWST_FLIP_PRUN) {
			TwstFlipPrunMax = initRawSymPrun(
				TwstFlipPrun, N_FLIP, N_TWST_SYM,
				null, null,
				TwstMove, TwstSelfSym, 0x19603
			);
		}
		if (InitPrunProgress > targetProgress) {
			return;
		}
		SliceTwstPrunMax = initRawSymPrun(
			SliceTwstPrun, N_SLICE, N_TWST_SYM,
			SliceMove, SliceConj,
			TwstMove, TwstSelfSym, 0x69603
		);
		if (InitPrunProgress > targetProgress) {
			return;
		}
		SliceFlipPrunMax = initRawSymPrun(
			SliceFlipPrun, N_SLICE, N_FLIP_SYM,
			SliceMove, SliceConj,
			FlipMove, FlipSelfSym, 0x69603
		);
		if (InitPrunProgress > targetProgress) {
			return;
		}
		MCPermPrunMax = initRawSymPrun(
			MCPermPrun, 24, N_PERM_SYM,
			MPermMove, MPermConj,
			CPermMove, PermSelfSym, 0x8ea34
		);
		if (InitPrunProgress > targetProgress) {
			return;
		}
		EPermCCombPPrunMax = initRawSymPrun(
			EPermCCombPPrun, N_COMB, N_PERM_SYM,
			CCombPMove, CCombPConj,
			EPermMove, PermSelfSym, 0x7d824
		);
	}

	function initPrunTables() {
		if (InitPrunProgress < 0) {
			initBasic();
			InitPrunProgress = 0;
		}
		if (InitPrunProgress == 0) {
			doInitPrunTables(99);
		} else if (InitPrunProgress < 54) {
			doInitPrunTables(InitPrunProgress);
		} else {
			return true;
		}
		return false;
	}

	function randomCube() {
		var ep, cp;
		var eo = ~~(Math.random() * 2048);
		var co = ~~(Math.random() * 2187);
		do {
			ep = ~~(Math.random() * fact[12]);
			cp = ~~(Math.random() * fact[8]);
		} while (getNParity(cp, 8) != getNParity(ep, 12));
		var cc = new CubieCube().initCoord(cp, co, ep, eo);
		return cc.toFaceCube();
	}
	function fromScramble(s) {
		var j = 0;
		var axis = -1;
		var c1 = new CubieCube();
		var c2 = new CubieCube();
		for (var i = 0; i < s.length; i++) {
			switch (s[i]) {
				case 'U':
				case 'R':
				case 'F':
				case 'D':
				case 'L':
				case 'B':
					axis = "URFDLB".indexOf(s[i]) * 3;
					break;
				case ' ':
					if (axis != -1) {
						CubieCube.CornMult(c1, moveCube[axis], c2);
						CubieCube.EdgeMult(c1, moveCube[axis], c2);
						c1.init(c2.ca, c2.ea);
					}
					axis = -1;
					break;
				case '2':
					axis++;
					break;
				case '\'':
					axis += 2;
					break;
				default:
					continue;
			}
		}
		if (axis != -1) {
			CubieCube.CornMult(c1, moveCube[axis], c2);
			CubieCube.EdgeMult(c1, moveCube[axis], c2);
			c1.init(c2.ca, c2.ea);
		}
		return c2.toFaceCube();
	}

	return {
		Search: Search,
		solve: function(facelet) {
			return new Search().solution(facelet);
		},
		randomCube: randomCube,
		fromScramble: fromScramble,
		initFull: function() {
			PARTIAL_INIT_LEVEL = 0;
			initPrunTables();
		},
		INVERSE_SOLUTION: INVERSE_SOLUTION
	}
})();

if (typeof module !== 'undefined' && typeof module.exports !== 'undefined') {
	module.exports = min2phase;
}

return module.exports;})();
// Never replace a verified incumbent with an unverified or longer answer.
function verified(s,a){if(!a||!Array.isArray(a)||a.some(m=>!Number.isInteger(m)||m<0||m>17))return false;let x=s;for(const m of a)x=apply(x,m);return face(x)===face(solved());}
function fastTrial(s,budget,limit,first){const sr=new fast.Search();sr.workLeft=budget;sr.raw1=true;if(!first)sr.stopLen=16;const p=sr.solution(face(s),limit,1e9,first?0:1e9);if(p.startsWith('Error'))return null;const a=simplify(p.trim().split(/\s+/).filter(Boolean).map(m=>colors.indexOf(m[0])*3+(m[1]==='2'?1:m[1]==="'"?2:0)));return verified(s,a)?a:null;}
const initGeom=init;init=function(){fast.initFull();initGeom();};
function initial(s){let a=fastTrial(s,500000,25,true);if(!a)a=fastTrial(s,3000000,30,true);if(!a)throw Error('initial solver exhausted');return a;}
function improve(s,a,budget=3000000,beamWork={left:108000},row=null){const take=b=>{if(b&&b.length<a.length&&verified(s,b))a=b;};take(fastTrial(s,budget,a.length-1,false));take(exactRewrite(s,a));function refine(omit){let w=Math.min(beamWork.left,a.length>=19?12000:a.length===18?4000:0);if(w>=2000){beamWork.left-=w;if(row)row.effort+=w;take(symBeam(s,a,w,omit));}}refine(3);take(exactRewrite(s,a));refine(-1);return a;}
function ensemble(s,budget=3000000){return improve(s,initial(s),budget);}

function ensembleBatch(states,answers){const rows=states.map((s,i)=>({s,a:answers?answers[i]:initial(s),effort:0}));let beamWork={left:80000};function take(r,b){if(b&&b.length<r.a.length&&verified(r.s,b))r.a=b;}for(let r of rows){if(r.a.length>16)take(r,fastTrial(r.s,3000000,r.a.length-1,false));take(r,exactRewrite(r.s,r.a));}for(let pass=0;pass<2;pass++){for(let r of rows){let w=Math.min(beamWork.left,r.a.length>=19?(pass===0?12000:8000):r.a.length===18?(pass===0?4000:0):0);if(w>=2000){beamWork.left-=w;r.effort+=w;take(r,symBeam(r.s,r.a,w,pass===0?3:-1));}if(pass===0)take(r,exactRewrite(r.s,r.a));}}let remaining=34000,used=new Set();while(remaining>=2000){let best=null,priority=-Infinity;for(let i=0;i<rows.length;i++){let r=rows[i];if(r.a.length<17||used.has(i))continue;let c=coordAxis(r.s),h=Math.max(ch(c[3],c[0]),gh(...c));let value=2*r.a.length-h*.2;if(value>priority){priority=value;best=i;}}if(best===null)break;used.add(best);let r=rows[best],w=Math.min(remaining,r.a.length>=19?12000:r.a.length===18?5000:2500);if(w<2000)break;remaining-=w;r.effort+=w;let a=jointBeam(r.s,r.a,w);if(a.length<r.a.length&&verified(r.s,a))r.a=a;}let extra=16000;for(let r of rows.slice().sort((a,b)=>b.a.length-a.a.length)){if(r.a.length<19||extra<6000)break;let w=Math.min(extra,16000);extra-=w;r.effort+=w;let a=strataBeam(r.s,r.a,w,0,18);if(a.length<r.a.length&&verified(r.s,a))r.a=a;}rawBatch(rows,5850000,650000,4);let ework=12000;for(let r of rows.filter(r=>r.a.length>=18).sort((a,b)=>b.a.length-a.a.length||a.effort-b.effort)){if(r.a.length<18||ework<6000)break;ework-=6000;let a=epBeam(r.s,r.a,6000,0,18);if(a.length<r.a.length&&verified(r.s,a))r.a=a;}return rows.map(r=>r.a);}


function rawProbe(s,inc,budget,axis,delta=4,pre=1){let sr=new fast.Search();sr.fixedStage=[inc.length-delta,axis];sr.workLeft=budget;sr.raw1=true;sr.preLimit=pre;sr.preMin=pre;let p=sr.solution(face(s),inc.length-1,1e9,0);if(p.startsWith('Error'))return inc;let a=simplify(p.trim().split(/\s+/).filter(Boolean).map(m=>colors.indexOf(m[0])*3+(m[1]==='2'?1:m[1]==="'"?2:0)));return a.length<inc.length&&verified(s,a)?a:inc;}
function rawRefine(s,inc,perView=650000,delta=4,pre=1){let a=inc;for(let r=0;r<6;r++){let b=rawProbe(s,a,perView,r,delta,pre);if(b.length<a.length)return b;}return a;}
function rawBatch(rows,cap=15600000,perView=650000,delta=4){let order=rows.slice().sort((a,b)=>b.a.length-a.a.length),todo=order.filter(r=>r.a.length>=18);let done=new Set();for(let view=0;view<6;view++)for(let r of todo){if(cap<perView||r.a.length<18||done.has(r))continue;cap-=perView;let a=rawProbe(r.s,r.a,perView,view,delta,1);if(a.length<r.a.length){r.a=a;done.add(r);}}}

const notation=m=>colors[m/3|0]+['','2',"'"][m%3];
if(require.main===module){init();const cubes=fs.readdirSync('/input').sort().map(name=>({name,s:parse(fs.readFileSync('/input/'+name+'/cube.txt','utf8').trim())}));function write(c,a){if(!verified(c.s,a))throw Error('invalid answer');fs.mkdirSync('/output/'+c.name,{recursive:true});fs.writeFileSync('/output/'+c.name+'/solution.txt',a.map(notation).join(' ')+'\n');}for(const c of cubes){c.a=initial(c.s);write(c,c.a);}const ans=ensembleBatch(cubes.map(c=>c.s),cubes.map(c=>c.a));for(let i=0;i<cubes.length;i++)write(cubes[i],ans[i]);}
module.exports={init,solve,ensemble,ensembleBatch,apply,solved,face,parse,notation,rotate};

module.exports.checkG1=checkG1;module.exports.gh=gh;
module.exports.ejBeam=ejBeam;module.exports.ejH=ejH;

module.exports.epBeam=epBeam;module.exports.epH=epH;

module.exports.epFrame=epFrame;

module.exports.rawProbe=rawProbe;module.exports.rawRefine=rawRefine;

