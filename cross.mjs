// Independent audit of the actual outputs of prescribed.build. Node.js 22.
import {createInterface} from 'node:readline';
import assert from 'node:assert/strict';
const gcd=(x,y)=>{while(y)[x,y]=[y,x%y];return x};
const lcm=(x,y)=>x/gcd(x,y)*y;
const indices=n=>Array.from({length:n},(_,j)=>j);
const leastPrime=n=>{for(let p=2;p<=n;p++)if(n%p===0)return p};
const primeAfter=n=>{do{n++}while(leastPrime(n)!==n);return n};
const signatures=new Map(), joint=new Set();
// Each request must occur exactly once, even when two masks give the same outcome.
const pending=new Set();
for(let u=2;u<=8;u++)for(let w=1;w<=8;w++){
  for(let mask=1;mask<2**w;mask++)pending.add(JSON.stringify([u,w,mask]));
}
let count=0;
for await(const line of createInterface({input:process.stdin,crlfDelay:Infinity})){
  const [u,w,mask,pairs,ee,hs]=JSON.parse(line);
  assert([u,w,mask].every(Number.isInteger));
  assert(pending.delete(JSON.stringify([u,w,mask])), 'Duplicate or unexpected request');
  const rows=pairs.map(r=>r.map(BigInt)),e=BigInt(ee),U=BigInt(u),W=BigInt(w);
  const ell=primeAfter(Math.max(u,w)),R=primeAfter(ell),M=e/BigInt(R);
  let base=1n;
  for(let i=2n;i<BigInt(R);i++)base=lcm(base,i);
  assert.equal(M,base**(U+W)*2n**BigInt((u+w)%3));
  const mods=new Set(rows.map(r=>r[1]));
  assert.equal(mods.size,rows.length);
  assert.equal([...mods].reduce(lcm,1n),e*W);
  const old=rows.filter(([a,m])=>m!==e);
  assert.equal(old.length,rows.length-1);
  assert(rows.every(([a,m])=>a>=0n&&a<m&&m>1n));
  // Infer all digit blocks from divisibility. Check the actual lifts of zero.
  const pre=rows.filter(([a,m])=>M%m===0n);
  let P=1n,i=0;
  for(let q=2;q<R;q++)if(leastPrime(q)===q){
    const p=BigInt(q);
    while((M/P)%p===0n){
      const block=pre.slice(i,i+q-1);
      assert.equal(block.length,q-1);
      assert(block.every(([a,m])=>lcm(P,m)===P*p));
      const hits=indices(q).map(j=>block.filter(([a,m])=>(BigInt(j)*P-a)%m===0n).length);
      assert.deepEqual(hits,[0,...Array(q-1).fill(1)]);
      i+=q-1; P*=p;
    }
  }
  assert.equal(P,M);assert.equal(i,pre.length);
  const tail=rows.filter(([a,m])=>M%m!==0n);
  assert.equal(tail.length,R-1+w);
  const privateY=indices(w).filter(j=>mask&(1<<j));
  let seen=0;
  for(let c=0;c<R*w;c++){
    const hits=tail.filter(([a,m])=>(M*BigInt(c)-a)%m===0n);
    assert(hits.length);
    if(c%R===0&&hits.length===1&&hits[0][1]===e)seen|=1<<(c/R);
  }
  assert.equal(seen,mask);
  // Determine the u-part by trial division and check every lift on e.
  let E=e;
  for(let p=2n;p<=U;p++)if(U%p===0n)while(E%p===0n)E/=p;
  const fresh=hs.map(h=>BigInt(h)*U*(e/E));
  assert.equal(new Set(fresh).size,u);assert(fresh.every(m=>!mods.has(m)));
  let needed=new Set();
  for(let j=0;j<u*w;j++){
    const hits=indices(u).filter(b=>(BigInt(j-b)*e)%fresh[b]===0n);
    assert.deepEqual(hits,[j%u]);
    if(privateY.includes(j%w))needed.add(hits[0]);
  }
  const key=[u,w,privateY.length].join('/');
  const sig=[...mods].sort().join(',')+'|'+fresh.join(',');
  if(signatures.has(key))assert.equal(signatures.get(key),sig);
  signatures.set(key,sig);joint.add(key+'/'+needed.size);count++;
}
assert.equal(count,3514);
assert.equal(pending.size,0,'Missing requests');
const expect=new Set();
for(let u=2;u<=8;u++)for(let w=1;w<=8;w++){
  let g=Number(gcd(BigInt(u),BigInt(w)));
  for(let z=1;z<=w;z++)for(let t=Math.ceil(z*g/w);t<=Math.min(z,g);t++)
    expect.add([u,w,z,t*u/g].join('/'));
}
assert.deepEqual(joint,expect);
console.log(count,'constructions,',joint.size,'joint outcomes verified');
// Period 120. Search all residues by branching on an uncovered point.
// Translation lets us assign the first available modulus to zero.

// The example uses 2,3,6,30,5,10,15,40,120,8,24. The 4 is post-split.
const D=[2,3,5,6,8,10,15,24,30,40,120];
const universe=(1n<<120n)-1n;
const masks=new Map(D.map(m=>[m,indices(m).map(r=>{
  let v=0n;for(let j=r;j<120;j+=m)v|=1n<<BigInt(j);return v;
})]));
const bits=x=>{let k=0;while(x){x&=x-1n;k++}return k};
function feasible(list){
  const failed=new Set();
  function visit(missing,rem){
    if(!missing)return true;
    const key=missing.toString(16)+'/'+rem.join(',');
    if(failed.has(key))return false;
    const cap=rem.reduce((v,m)=>v+Math.max(...masks.get(m).map(s=>bits(s&missing))),0);
    if(cap<bits(missing))return false;
    const hole=missing & -missing;
    for(const m of rem){
      const row=masks.get(m).find(s=>s&hole);
      if(visit(missing & ~row,rem.filter(d=>d!==m)))return true;
    }
    failed.add(key);return false;
  }
  return visit(universe & ~masks.get(list[0])[0],list.slice(1));
}
assert(feasible(D),'The full example must admit a cover');
for(const m of D)assert(!feasible(D.filter(d=>d!==m)));
for(const alt of [false,true]){
  const old=[[1,2],[1,3],[2,6],[2,5],[8,10],[9,15],[16,40],[alt?36:6,120],[alt?6:4,8],[18,24]];
  const holes=indices(120).filter(x=>old.every(([a,m])=>(x-a)%m!==0));
  assert.deepEqual(holes,alt?[0,60]:[0,30]);
  for(const b of [0,1]){
    const split=[[2*b,4],[30*(1-b),60]];
    const need=new Set();
    for(const x of holes){
      const hits=split.filter(([a,m])=>(x-a)%m===0);
      assert.equal(hits.length,1);need.add(hits[0][1]);
    }
    assert.equal(need.size,alt?1:2);
  }
}
console.log('Period 120 checked, including all 11 deletions and both orientations. PASS');
