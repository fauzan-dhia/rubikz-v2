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
const p2=[0,1,2,4,7,9,10,11,13,16],all=id(18);let T,E,S,C,P,Q,TS,ES,CQ,PQ;
function tab(n,ms,fn){let t=new Uint16Array(n*ms.length);for(let i=0;i<n;i++)for(let j=0;j<ms.length;j++)t[i*ms.length+j]=fn(i,moves[ms[j]]);return t;}
function prune(a,b,na,nb,k){let d=new Uint8Array(na*nb);d.fill(255);d[0]=0;let q=new Int32Array(d.length),end=1;for(let h=0;h<end;h++){let x=q[h],i=x/nb|0,j=x%nb,v=d[x]+1;for(let m=0;m<k;m++){let y=a[i*k+m]*nb+b[j*k+m];if(d[y]===255){d[y]=v;q[end++]=y;}}}return d;}
function init(){T=tab(2187,all,(i,m)=>{let a=unori(i,8,3);return ori(m[0].map((v,j)=>(a[v]+m[1][j])%3),3)});E=tab(2048,all,(i,m)=>{let a=unori(i,12,2);return ori(m[2].map((v,j)=>a[v]^m[3][j]),2)});S=tab(495,all,(i,m)=>{let x=0;for(let j=0;j<12;j++)if(masks[i]>>m[2][j]&1)x|=1<<j;return mi[x]});C=tab(40320,p2,(i,m)=>{let a=unrank(i,8);return rank(m[0].map(v=>a[v]))});P=tab(40320,p2,(i,m)=>{let a=unrank(i,8);return rank(m[2].slice(0,8).map(v=>a[v]))});Q=tab(24,p2,(i,m)=>{let a=unrank(i,4);return rank(m[2].slice(8).map(v=>a[v-8]))});TS=prune(T,S,2187,495,18);ES=prune(E,S,2048,495,18);CQ=prune(C,Q,40320,24,10);PQ=prune(P,Q,40320,24,10);}
const skip=(f,last)=>f===last||f+3===last;const inv=m=>m%3===1?m:m%3===0?m+2:m-2;
function solve(s,budget=2500000){let best=null,path=[],tail=[],nodes=0,stop=false;
function dfs2(c,p,q,d,last){if(++nodes>budget&&best){stop=true;return false}if(CQ[c*24+q]>d||PQ[p*24+q]>d)return false;if(!d)return c===0&&p===0&&q===0;for(let j=0;j<10;j++){let m=p2[j],f=m/3|0;if(skip(f,last))continue;tail.push(m);if(dfs2(C[c*10+j],P[p*10+j],Q[q*10+j],d-1,f))return true;tail.pop();if(stop)return false;}return false;}
function phase2(){let a=s;for(let m of path)a=apply(a,m);let c=rank(a[0]),p=rank(a[2].slice(0,8)),q=rank(a[2].slice(8));let min=Math.max(CQ[c*24+q],PQ[p*24+q]),max=Math.min(18,best?best.length-path.length-1:18);for(let d=min;d<=max;d++){tail=[];if(dfs2(c,p,q,d,path.length?path[path.length-1]/3|0:-1)){best=path.concat(tail);return;}if(stop)return;}}
function dfs1(t,e,z,d,last){if(++nodes>budget&&best){stop=true;return;}if(TS[t*495+z]>d||ES[e*495+z]>d)return;if(!d){if(!t&&!e&&!z)phase2();return;}for(let m=0;m<18;m++){let f=m/3|0;if(skip(f,last))continue;path.push(m);dfs1(T[t*18+m],E[e*18+m],S[z*18+m],d-1,f);path.pop();if(stop)return;}}
let t=ori(s[1],3),e=ori(s[3],2),z=slice(s);for(let d=Math.max(TS[t*495+z],ES[e*495+z]);d<=Math.min(13,best?best.length-1:13);d++){dfs1(t,e,z,d,-1);if(stop||best&&best.length<=d+1)break;}return best;}
function invert(s){let a=solved();for(let i=0;i<8;i++){a[0][s[0][i]]=i;a[1][s[0][i]]=(3-s[1][i])%3;}for(let i=0;i<12;i++){a[2][s[2][i]]=i;a[3][s[2][i]]=s[3][i];}return a;}
// Proper 120-degree spatial rotation cycles the three opposite-face axes.
const geom=[];for(let f=0;f<6;f++)for(let r=0;r<3;r++)for(let c=0;c<3;c++){let x=c-1,y=1-r;geom.push([[x,1,r-1,0,1,0],[1,y,-x,1,0,0],[x,y,1,0,0,1],[x,-1,1-r,0,-1,0],[-1,y,x,-1,0,0],[-x,y,-1,0,0,-1]][f]);}
const rot=geom.map(a=>geom.findIndex(b=>b.join()=== [a[1],a[2],a[0],a[4],a[5],a[3]].join()));
const rf=[1,2,0,4,5,3];
function rotate(s){let a=face(s),b=[];for(let i=0;i<54;i++)b[rot[i]]=colors[rf[colors.indexOf(a[i])]];return parse(b.join(''));}
function ensemble(s,budget=10000000){let best=null,a=s;for(let k=0;k<3;k++){for(let reverse=0;reverse<2;reverse++){let b=solve(reverse?invert(a):a,budget);if(!b)continue;if(reverse)b=b.reverse().map(inv);for(let j=0;j<k;j++)b=b.map(m=>rf.indexOf(m/3|0)*3+m%3);if(!best||b.length<best.length)best=b;}a=rotate(a);}return best;}
const notation=m=>colors[m/3|0]+['','2',"'"][m%3];
if(require.main===module){init();for(let name of fs.readdirSync('/input').sort()){let s=parse(fs.readFileSync('/input/'+name+'/cube.txt','utf8').trim()),a=ensemble(s);if(!a)throw Error('no solution');fs.mkdirSync('/output/'+name,{recursive:true});fs.writeFileSync('/output/'+name+'/solution.txt',a.map(notation).join(' ')+'\n');}}
module.exports={init,solve,ensemble,apply,solved,face,parse,notation,rotate};
