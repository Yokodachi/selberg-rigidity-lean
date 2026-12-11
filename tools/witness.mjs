/** Select a small prime conductor for a quadratic character and a distinct test prime. */
import {solveBatch} from './FLARE.mjs';
import {readFileSync,writeFileSync} from 'node:fs';
const path=new URL('../SelbergRigidity.lean',import.meta.url);
const prime=n=>{for(let k=2;k*k<=n;k++)if(n%k===0)return false;return n>=2;};
const lower=2,upper=31;
const root={loQ:lower,hiQ:upper,loP:lower,hiP:upper};
function feasible(q,p){return prime(q)&&q%2===1&&prime(p)&&q!==p;}
function facts(s){
  const found=feasible(s.loQ,s.loP), score=found?-s.loQ*s.loP:-10000;
  return {score,witness:found?[s.loQ,s.loP]:null,upper:s.loQ===s.hiQ&&s.loP===s.hiP?score:-s.loQ*s.loP};
}
const problem={root,rank:s=>s.hiQ-s.loQ+s.hiP-s.loP,seed:()=>({score:-31*29,witness:[31,29],upper:-4}),inspect:facts,
  split(s){
    const [lo,hi]=s.hiQ-s.loQ>s.hiP-s.loP?['loQ','hiQ']:['loP','hiP'];
    if(s[lo]===s[hi])return [];
    const mid=Math.floor((s[lo]+s[hi])/2);return [{...s,[hi]:mid},{...s,[lo]:mid+1}];
  }};
const {results:[r],evaluations}=solveBatch([problem],{maxEvaluations:256,maxDepth:20,policy:{period:2,weight:0}});
if(!r.certified||!r.witness)throw Error('No certified witness');
const [q,p]=r.witness;
const block=`-- BEGIN FLARE WITNESS
abbrev testModulus : ℕ := ${q}
abbrev testPrime : ℕ := ${p}
theorem small_witness : Nat.Prime testModulus ∧ Nat.ModEq 2 testModulus 1 ∧
    Nat.Prime testPrime ∧ Nat.Coprime testPrime testModulus := by decide

/-- Independent global optimality check, without the upper limit used in the search. -/
theorem small_witness_minimal {q p : ℕ} (hq : q.Prime) (hm : Nat.ModEq 2 q 1) (hp : p.Prime) :
    testModulus * testPrime ≤ q*p := by
  have hq2 := hq.two_le
  have hq3 : 3 ≤ q := by
    change q % 2 = 1 % 2 at hm
    omega
  exact Nat.mul_le_mul hq3 hp.two_le
-- END FLARE WITNESS`;
const old=readFileSync(path,'utf8');
const changed=old.replace(/-- BEGIN FLARE WITNESS[\s\S]*?-- END FLARE WITNESS/,block);
if(!changed.includes(block))throw Error('Missing witness marker');
if(process.argv.includes('--apply'))writeFileSync(path,changed);
else if(old!==changed)throw Error('Committed witness differs from reproducible search');
console.log(JSON.stringify({q,p,product:-r.score,gap:r.gap,evaluations}));
