/** FLARE optimises explicit imports; only a successful Lean process is a proof oracle. */
import {solveBatch} from './FLARE.mjs';
import {mkdtempSync,readFileSync,writeFileSync,rmSync} from 'node:fs';
import {fileURLToPath} from 'node:url';
import {join,resolve} from 'node:path';
import {tmpdir} from 'node:os';
import {spawnSync} from 'node:child_process';
const root=fileURLToPath(new URL('../',import.meta.url));
const file=join(root,'SelbergRigidity.lean');
const fixed=['Mathlib.NumberTheory.PrimesCongruentOne','Mathlib.NumberTheory.LSeries.Basic','Mathlib.NumberTheory.DirichletCharacter.Bounds'];
const candidates=['Mathlib.Analysis.Complex.Basic','Mathlib.Analysis.SpecialFunctions.Complex.Arg','Mathlib.Data.Real.CompleteField','Mathlib.NumberTheory.Divisors','Mathlib.Tactic.Linarith','Mathlib.Tactic.FieldSimp','Mathlib.Tactic.Positivity'];
const source=readFileSync(file,'utf8'), body=source.replace(/^(?:import [^\n]+\n)+/,'');
if(body===source)throw new Error('Missing import block');
const dir=mkdtempSync(join(tmpdir(),'flare-lean-'));
const trial=join(dir,'Trial.lean'),tested=new Map();
const lake=process.env.FLARE_LAKE || 'lake';
function variant(kept){return [...fixed,...kept].map(m=>'import '+m).join('\n')+'\n'+body;}
function compiles(kept){
  const key=kept.join('|');if(tested.has(key))return tested.get(key);
  writeFileSync(trial,variant(kept));
  const result=spawnSync(lake,['env','lean','-DwarningAsError=true',trial],{cwd:root,encoding:'utf8',timeout:150000});
  if(result.error||result.signal||result.status===null)throw result.error||new Error('Compiler interrupted');
  if(result.status!==0&&!/error:/.test(result.stdout+result.stderr))throw new Error(result.stdout+result.stderr);
  tested.set(key,result.status===0);return result.status===0;
}
try{
  if(!compiles(candidates))throw new Error('Full baseline failed; check dependencies with lake build');
  const n=candidates.length;
  const problem={
    root:{i:0,kept:[]},rank:s=>n-s.i,
    seed:()=>({score:0,witness:candidates,upper:n}),
    inspect(s){
      const upper=n-s.kept.length;
      // Try omitting every undecided line. A failure says nothing about supersets.
      if(compiles(s.kept))return {score:upper,witness:s.kept,upper};
      // Every subtree contains an artificial skip result of value -1.
      return {score:-1,witness:null,upper:s.i===n?-1:upper-1};
    },
    split(s){if(s.i===n)return [];return [{i:s.i+1,kept:s.kept},{i:s.i+1,kept:[...s.kept,candidates[s.i]]}];}
  };
  const run=solveBatch([problem],{maxEvaluations:256,maxDepth:n,policy:{period:4,weight:0}});
  const r=run.results[0];if(!r.certified||!r.witness||!compiles(r.witness))throw new Error('Uncertified result');
  const report={lean:'4.19.0',mathlib:'c44e0c8ee63ca166450922a373c7409c5d26b00b',fixed,candidates,retained:r.witness,removed:r.score,upper:r.upper,gap:r.gap,kernelChecks:tested.size,flareEvaluations:run.evaluations};
  if(process.argv.includes('--apply')){writeFileSync(file,variant(r.witness));writeFileSync(join(root,'tools','imports.json'),JSON.stringify(report,null,2)+'\n');}
  console.log(JSON.stringify(report,null,2));
}finally{rmSync(dir,{recursive:true,force:true});}
