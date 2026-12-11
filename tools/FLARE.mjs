/**
 * FLARE — Free Lossless Analytic Ressources Enhancer
 * Recursive, bounded portfolio of maximization problems. ES module, no dependencies.
 *
 * solveBatch(problems, {maxEvaluations, maxDepth, maxMs, order, policy})
 * policy={period:0,weight:0} is the historical depth-first rule. period=1..32
 * reselects globally after at most that many expansions on one path. weight=0..1
 * interpolates between upper bound and feasible score for ordering, never pruning.
 * Each problem is pure and supplies:
 *   seed() -> {score, witness, upper}: cheap feasible initial result and safe global upper.
 *   root: a state; rank(state): nonnegative safe integer, strictly decreasing on each edge.
 *   inspect(state) -> {score, witness, upper}: feasible witness in this subtree, its
 *     objective value, and an admissible upper bound on ANY feasible value therein.
 *   split(state) -> finite array of at most 32 children covering all remaining solutions.
 *     An empty split certifies that the inspected witness is optimal in that subtree.
 * Witnesses and states must remain immutable. A feasible global incumbent can prune
 * any subtree with upper <= incumbent.score. For a minimization problem negate scores
 * and use the negative of a proven lower bound as upper. Use conservative arithmetic.
 *
 * One shared node-evaluation budget includes parent and child inspections across the
 * entire batch; never reset it on recursion. Seed, rank, split, sort and bookkeeping
 * are included in elapsed time, not counted as oracle evaluations. Wall time is a
 * cooperative deadline checked between callbacks. maxDepth counts edges below root.
 * The initial seeds and the final aggregate are always computed. Return is synchronous.
 * A fair initial share is reserved for each remaining task. Unused shares carry over.
 */
const fixedPolicy = Object.freeze({period:0, weight:0});
function policyOf(value=fixedPolicy) {
  const {period,weight}=value;
  if(!Number.isInteger(period)||period<0||period>32||!Number.isFinite(weight)||weight<0||weight>1)
    throw new RangeError('Policy requires period 0..32 and weight 0..1.');
  return {period,weight};
}
// Global queue. After taking its best branch, allow a recursive local dive of
// up to period-1 more edges. All skipped siblings remain available for proof.
function searchFrontier(root,env,policy) {
  const queue=[];
  let cut=-Infinity, serial=0;
  function priority(n){return (1-policy.weight)*n.upper+policy.weight*n.score;}
  function precedes(a,b){
    return a.priority>b.priority || (a.priority===b.priority &&
      (a.score>b.score || (a.score===b.score&&a.serial<b.serial)));
  }
  function push(n){
    let i=queue.length;queue.push(n);
    while(i){const parent=(i-1)>>1;if(!precedes(n,queue[parent]))break;queue[i]=queue[parent];i=parent;}
    queue[i]=n;
  }
  function pop(){
    const first=queue[0],last=queue.pop();
    if(queue.length){
      let i=0;
      while(2*i+1<queue.length){
        let j=2*i+1;if(j+1<queue.length&&precedes(queue[j+1],queue[j]))j++;
        if(!precedes(queue[j],last))break;
        queue[i]=queue[j];i=j;
      }
      queue[i]=last;
    }
    return first;
  }
  function expand(n,more){
    if(n.upper<=env.best()){env.prune();return;}
    if(n.depth===env.maxDepth||!env.allowed()){cut=Math.max(cut,n.upper);return;}
    const states=env.split(n.state), children=[];
    for(const state of states){
      if(n.upper<=env.best())break;
      if(!env.allowed()){cut=Math.max(cut,n.upper);break;}
      const c=env.child(n,state);c.depth=n.depth+1;env.seen(c.depth);
      c.serial=serial++;c.priority=priority(c);children.push(c);
    }
    let next;
    for(const c of children){
      if(c.upper<=env.best()){env.prune();continue;}
      if(more && (!next||precedes(c,next))){if(next)push(next);next=c;}
      else push(c);
    }
    if(next)expand(next,more-1);
  }
  root.depth=0;root.serial=serial++;root.priority=priority(root);push(root);
  while(queue.length&&env.allowed())expand(pop(),policy.period-1);
  // Search priority may differ from the admissible bound. Scan all open nodes.
  for(const n of queue)cut=Math.max(cut,n.upper);
  return Math.max(env.best(),cut);
}

export function solveBatch(problems, options = {}) {
  const started = performance.now();
  const {maxEvaluations=1000, maxDepth=40, maxMs=Infinity, order='bound'} = options;
  if (!Array.isArray(problems)) throw new TypeError('Expected an array of problems.');
  if (!Number.isSafeInteger(maxEvaluations) || maxEvaluations<0) throw new RangeError('Invalid evaluation budget.');
  if (!Number.isInteger(maxDepth) || maxDepth<0 || maxDepth>128) throw new RangeError('Depth must be 0 to 128.');
  if (!(maxMs===Infinity || (Number.isFinite(maxMs) && maxMs>=0))) throw new RangeError('Invalid time budget.');
  if (!['bound','given'].includes(order)) throw new RangeError('Unknown traversal order.');
  const policy=policyOf(options.policy);
  const deadline=started+maxMs;
  let evaluations=0, splits=0, deepest=0, pruned=0;
  function checkedFacts(facts) {
    if (!facts || !Number.isFinite(facts.score) || !Number.isFinite(facts.upper) ||
        facts.upper<facts.score || !Object.hasOwn(facts,'witness'))
      throw new TypeError('Each evaluation needs a feasible witness, finite score and valid upper bound.');
    return facts;
  }
  function checkedRank(n) {
    if (!Number.isSafeInteger(n) || n<0) throw new TypeError('Rank must be a nonnegative safe integer.');
    return n;
  }
  const results=[];
  for(const [index, problem] of problems.entries()) {
    const seed=checkedFacts(problem.seed());
    let best=seed, limited=false;
    const startCount=evaluations;
    const allocation=Math.ceil((maxEvaluations-evaluations)/(problems.length-index));
    const stopAt=evaluations+allocation;
    const allowed=()=>evaluations<stopAt && performance.now()<deadline;
    function inspect(state, inheritedUpper, rank) {
      evaluations++;
      const facts=checkedFacts(problem.inspect(state));
      if(facts.score>inheritedUpper)throw new Error('A feasible score exceeds an ancestor bound.');
      if(facts.score>best.score)best=facts;
      return {state,rank,upper:Math.min(inheritedUpper,facts.upper),score:facts.score};
    }
    function split(state){
      const states=problem.split(state);
      if(!Array.isArray(states) || states.length>32)throw new Error('split must return at most 32 children.');
      splits++;return states;
    }
    function childOf(node,state){
      const rank=checkedRank(problem.rank(state));
      if(rank>=node.rank)throw new Error('Child rank must strictly decrease.');
      return inspect(state,node.upper,rank);
    }
    function visit(node,depth) {
      deepest=Math.max(deepest,depth);
      if(node.upper<=best.score){pruned++;return node.upper;}
      if(depth===maxDepth || !allowed()){limited=true;return node.upper;}
      const states=split(node.state);
      if(!states.length)return node.score;
      const children=[];
      let unresolved=-Infinity;
      for(const state of states) {
        if(node.upper<=best.score)return node.upper;
        if(!allowed()){limited=true;unresolved=node.upper;break;}
        children.push(childOf(node,state));
      }
      if(order==='bound')children.sort((a,b)=>{
        if(policy.weight===0)return b.upper-a.upper || b.score-a.score;
        const pa=(1-policy.weight)*a.upper+policy.weight*a.score;
        const pb=(1-policy.weight)*b.upper+policy.weight*b.score;
        return pb-pa || b.score-a.score;
      });
      // A child cut short returns its own upper, not the incumbent. An uninspected
      // sibling reserves its parent's upper. Both are essential for valid certificates.
      for(const child of children) unresolved=Math.max(unresolved,visit(child,depth+1));
      return Math.min(node.upper,Math.max(node.score,unresolved));
    }
    let upper=seed.upper;
    if(upper>best.score && allowed()){
      const rank=checkedRank(problem.rank(problem.root));
      const root=inspect(problem.root,upper,rank);
      const remainingUpper=policy.period===0?visit(root,0):searchFrontier(root,{
        maxDepth,allowed,best:()=>best.score,split,child:childOf,prune:()=>{pruned++;},
        seen:d=>{deepest=Math.max(deepest,d);}
      },policy);
      if(policy.period && remainingUpper>best.score)limited=true;
      upper=Math.max(best.score,remainingUpper);
    }else if(upper>best.score){limited=true;}
    results.push({score:best.score,witness:best.witness,upper,gap:upper-best.score,
      certified:upper===best.score,limited:limited&&upper>best.score,evaluations:evaluations-startCount});
  }
  return {results,evaluations,splits,pruned,deepest,elapsedMs:performance.now()-started};
}

function policyKey(p){return p.period+'/'+p.weight;}
function neighbourhood(incumbent,level) {
  // Coarse global alternatives, then finer mutations around the best policy.
  const pool=new Map();
  function add(period,weight){
    const p={period:Math.max(0,Math.min(32,period)),weight:Math.max(0,Math.min(1,weight))};
    pool.set(policyKey(p),p);
  }
  if(level===0){
    for(const [k,w] of [[0,0],[4,0],[2,.5],[1,0],[1,.5],[0,.5],[8,0]])add(k,w);
  }else{
    const step=1/2**(level+1),k=incumbent.period,w=incumbent.weight;
    add(k,w);add(k,w-step);add(k+1,w);add(k,w+step);
    add(k-1,w);add(k+1,w+step);add(k-1,w-step);
  }
  add(incumbent.period,incumbent.weight);
  return [...pool.values()];
}
function trialQuality(run, widths, cap) {
  let certificates=0,progress=0;
  run.results.forEach((v,i)=>{
    certificates+=Number(v.certified);
    // For oversized finite endpoints the normalization is evaluated after scaling.
    const [lower,upper]=widths[i],scale=Math.max(1,Math.abs(lower),Math.abs(upper));
    const span=upper/scale-lower/scale, gap=v.upper/scale-v.score/scale;
    progress+=v.certified?1:(span>0?Math.max(0,Math.min(1,1-gap/span)):0);
  });
  return certificates+.75*progress/run.results.length+.125*(1-run.evaluations/cap);
}

// A fresh traversal starts with the best witness and the tightest certified upper
// from the first traversal. Only unfinished problems compete for residual credit.
function polishBatch(problems, first, opts) {
  const idx=[],pending=[];
  first.results.forEach((v,i)=>{
    if(v.certified)return;
    const original=problems[i];
    idx.push(i);
    pending.push({root:original.root,rank:s=>original.rank(s),inspect:s=>original.inspect(s),
      split:s=>original.split(s),seed:()=>({score:v.score,witness:v.witness,upper:v.upper})});
  });
  const second=solveBatch(pending,opts);
  const results=first.results.slice();
  second.results.forEach((v,j)=>{
    const i=idx[j];
    results[i]={...v,evaluations:first.results[i].evaluations+v.evaluations};
  });
  return {results,evaluations:second.evaluations};
}

/** Matched control: spend every residual credit on the same initial policy. */
export function solveFixedAgain(problems,options={}) {
  const started=performance.now(),cap=options.maxEvaluations??1000;
  const first=solveBatch(problems,options);
  const second=polishBatch(problems,first,{...options,maxEvaluations:cap-first.evaluations,
    maxMs:Math.max(0,(options.maxMs??Infinity)-(performance.now()-started))});
  return {results:second.results,evaluations:first.evaluations+second.evaluations,
    elapsedMs:performance.now()-started};
}

/**
 * Apply FLARE to its own branching policy. The three arrays should be independent
 * samples from the same problem family. Only training and validation affect the
 * selected policy. No truth oracle is needed. Sources must satisfy solveBatch's
 * contracts, in particular seed() must be cheap; it may be called more than once.
 * Example: selfImprove(train, validation, targets, {maxEvaluations:6144}).
 * Reuse the returned policy via solveBatch(otherTasks, {policy, maxEvaluations:512}).
 *
 * The fixed total cap covers training.inspect, validation.inspect, target.inspect,
 * and one unit per meta-tree inspection (even a cached policy hit). Seeds, sorting
 * and control logic cost real time; elapsedMs includes them. maxMs is cooperative.
 * The original fixed-policy pass gets the full budget first. Learning uses at most
 * learningFraction of the whole cap and half of unspent credits. Remaining credits
 * refine only unfinished targets. First-pass witnesses and certificates are retained.
 */
export function selfImprove(training, validation, targets, options={}) {
  const started=performance.now();
  const {maxEvaluations=6144,maxDepth=40,maxMs=Infinity,learningFraction=.2,
    generations=2,policy:provided=fixedPolicy}=options;
  for(const a of [training,validation,targets])if(!Array.isArray(a))throw new TypeError('Expected three problem arrays.');
  if(!Number.isSafeInteger(maxEvaluations)||maxEvaluations<0)throw new RangeError('Invalid total budget.');
  if(!Number.isInteger(maxDepth)||maxDepth<0||maxDepth>128)throw new RangeError('Invalid search depth.');
  if(!(maxMs===Infinity||(Number.isFinite(maxMs)&&maxMs>=0)))throw new RangeError('Invalid time budget.');
  if(!Number.isFinite(learningFraction)||learningFraction<0||learningFraction>1)throw new RangeError('Invalid learning fraction.');
  if(!Number.isInteger(generations)||generations<0||generations>8)throw new RangeError('Generations must be 0 to 8.');
  const known=new Set(training), held=new Set(validation);
  if(validation.some(p=>known.has(p))||targets.some(p=>known.has(p)||held.has(p)))
    throw new Error('Training, validation and target sets must be disjoint.');
  if(options.probePerProblem!==undefined && (!Number.isSafeInteger(options.probePerProblem)||options.probePerProblem<1))
    throw new RangeError('Invalid probe size.');
  const initial=policyOf(provided);
  let selected=initial, challenger=initial, decision='budget';
  const remainingMs=()=>Math.max(0,maxMs-(performance.now()-started));
  const first=solveBatch(targets,{maxEvaluations,maxDepth,maxMs:remainingMs(),policy:initial});
  const slack=maxEvaluations-first.evaluations;
  const learningCap=Math.min(Math.floor(maxEvaluations*learningFraction),Math.floor(slack/2));
  const plannedProbes=training.length*(1+3*generations)+2*validation.length;
  const perTask=options.probePerProblem??Math.max(1,Math.min(256,
    Math.floor(maxEvaluations/Math.max(1,targets.length)),
    Math.floor((learningCap-generations)/Math.max(1,plannedProbes))));
  const trainCap=perTask*training.length,validCap=perTask*validation.length;
  const spent={initial:first.evaluations,meta:0,training:0,validation:0,refinement:0};
  const history=[],cache=new Map();
  const trainingSpend=()=>spent.meta+spent.training;
  let validationScores=null;
  function seedBounds(batch){
    return batch.map(p=>{const s=p.seed();return [s.score,s.upper];});
  }
  function probe(batch,scales,cap,policy,phase) {
    const run=solveBatch(batch,{maxEvaluations:cap,maxDepth,maxMs:remainingMs(),policy});
    spent[phase]+=run.evaluations;
    return trialQuality(run,scales,cap);
  }
  // Each meta node can cost one control unit plus at most one full training trial.
  // Reserve two independent validation trials before authorizing any evolution.
  const trainingLimit=learningCap-2*validCap;
  if(first.results.every(r=>r.certified))decision='complete';
  if(decision!=='complete' && generations && targets.length && training.length && validation.length && maxDepth>0 &&
      trainingLimit>=trainCap+generations*(1+trainCap) && remainingMs()>0){
    const scales=seedBounds(training);
    function assess(policy){
      const key=policyKey(policy);
      if(!cache.has(key))cache.set(key,probe(training,scales,trainCap,policy,'training'));
      return cache.get(key);
    }
    let score=assess(initial);
    // The policy found by one generation also directs the meta search in the next.
    function refine(level) {
      if(level>=generations||remainingMs()<=0)return;
      const before=trainingSpend(), strategy=challenger, pool=neighbourhood(strategy,level);
      const share=Math.floor((trainingLimit-before)/(generations-level));
      const nodeCap=Math.floor(share/(trainCap+1));
      if(!nodeCap)return;
      const theoreticalUpper=training.length+1;
      const metaProblem={
        root:[0,pool.length-1],rank:([l,h])=>h-l,
        seed:()=>({score,witness:strategy,upper:theoreticalUpper}),
        inspect:([l,h])=>{
          spent.meta++;
          const p=pool[Math.floor((l+h)/2)],s=assess(p);
          return {score:s,witness:p,upper:l===h?s:theoreticalUpper};
        },
        split:([l,h])=>{if(l===h)return [];const mid=(l+h)>>1;return [[l,mid],[mid+1,h]];}
      };
      const run=solveBatch([metaProblem],{maxEvaluations:nodeCap,maxDepth:8,maxMs:remainingMs(),policy:strategy});
      const result=run.results[0];
      history.push({generation:level+1,from:strategy,to:result.witness,before:score,after:result.score,
        metaNodes:run.evaluations,cost:trainingSpend()-before});
      challenger=result.witness;score=result.score;
      refine(level+1);
    }
    refine(0);
    decision='unchanged';
    if(policyKey(challenger)!==policyKey(initial)){
      decision='deadline';
      if(remainingMs()>0){
        const bounds=seedBounds(validation);
        const reference=probe(validation,bounds,validCap,initial,'validation');
        const candidate=probe(validation,bounds,validCap,challenger,'validation');
        validationScores={reference,candidate};
        if(remainingMs()>0){
          decision=candidate>reference?'accepted':'rejected';
          if(decision==='accepted')selected=challenger;
        }
      }
    }
  }
  const learning=trainingSpend()+spent.validation;
  if(learning>learningCap)throw new Error('Internal learning budget exceeded.');
  const deployment=polishBatch(targets,first,{maxEvaluations:slack-learning,maxDepth,maxMs:remainingMs(),policy:selected});
  spent.refinement=deployment.evaluations;
  const total=first.evaluations+learning+deployment.evaluations;
  return {results:deployment.results,policy:selected,initialPolicy:initial,challenger,decision,history,spent,
    validationScores,distinctTrials:cache.size,first,learningCap,probePerProblem:perTask,
    evaluations:total,unused:maxEvaluations-total,elapsedMs:performance.now()-started};
}

/**
 * Compile a 0–1 knapsack (nonnegative safe integer weights, values and capacity).
 * Items use {w,v}; witness entries are zero-based original row indices.
 * Both variants share immutable item data and the same relaxation and branching.
 */
export function knapsack01(items,capacity) {
  function natural(x){return Number.isSafeInteger(x)&&x>=0;}
  if(!Array.isArray(items)||!natural(capacity))throw new TypeError('Expected items and a nonnegative integer capacity.');
  let total=0;
  const sorted=items.map((it,id)=>{
    if(!it||!natural(it.w)||!natural(it.v)||!natural(total+it.v))throw new RangeError('Weights, values and total value must be nonnegative safe integers.');
    total+=it.v;return {id,w:it.w,v:it.v};
  });
  // Compare ratios exactly, including inputs whose cross-products exceed 2^53.
  sorted.sort((a,b)=>{
    if(!a.w||!b.w)return a.w===b.w?a.id-b.id:(!a.w?-1:1);
    const x=b.v*a.w,y=a.v*b.w;
    if(Number.isSafeInteger(x)&&Number.isSafeInteger(y))return x-y||a.id-b.id;
    const d=BigInt(b.v)*BigInt(a.w)-BigInt(a.v)*BigInt(b.w);
    return d<0n?-1:d>0n?1:a.id-b.id;
  });
  function fractionalValue(room,it){
    const product=room*it.v;
    if(Number.isSafeInteger(product))return (product-product%it.w)/it.w;
    return Number(BigInt(room)*BigInt(it.v)/BigInt(it.w));
  }
  const root=Object.freeze({i:0,w:0,v:0,ids:Object.freeze([])});
  function withBound(rule){
    if(rule!=='fractional'&&rule!=='parity')throw new RangeError('Unknown knapsack bound.');
    return {root,withBound,allValuesEven:()=>sorted.every(it=>it.v%2===0),rank:s=>sorted.length-s.i,seed:()=>({score:0,witness:[],upper:total}),
      inspect:s=>{
        let remaining=capacity-s.w,room=remaining,score=s.v,upper=s.v;
        let sameParity=rule==='parity';
        const witness=s.ids.slice();
        for(let j=s.i;j<sorted.length;j++){
          const it=sorted[j];
          if(sameParity&&it.v%2!==0)sameParity=false;
          if(it.w<=remaining){remaining-=it.w;score+=it.v;witness.push(it.id);}
          if(it.w<=room){room-=it.w;upper+=it.v;}
          else if(room>0){upper+=fractionalValue(room,it);room=0;}
        }
        // Every completion adds an even total to the already fixed value s.v.
        // At a mixed-parity suffix, keep the fractional bound.
        if(sameParity)upper-=(upper-s.v)%2;
        return {score,witness,upper};
      },
      split:s=>{
        if(s.i===sorted.length)return [];
        const it=sorted[s.i],skip={i:s.i+1,w:s.w,v:s.v,ids:s.ids};
        if(it.w>capacity-s.w)return [skip];
        return [skip,{i:s.i+1,w:s.w+it.w,v:s.v+it.v,ids:[...s.ids,it.id]}];
      }};
  }
  return withBound('fractional');
}

/** Reuse a selected bound on a fresh batch using the same node / guard / screen tariff. */
export function solveWithBound(batch,rule,options={}) {
  const started=performance.now(),{maxEvaluations:credits=6144,maxDepth=40,policy=fixedPolicy,maxMs=Infinity}=options;
  if(!['fractional','parity','even-instances'].includes(rule))throw new RangeError('Unknown bound policy.');
  if(!Number.isSafeInteger(credits)||credits<0)throw new RangeError('Invalid bound budget.');
  if(!(maxMs===Infinity||(Number.isFinite(maxMs)&&maxMs>=0)))throw new RangeError('Invalid time budget.');
  if(!Number.isInteger(maxDepth)||maxDepth<0||maxDepth>128)throw new RangeError('Invalid search depth.');
  policyOf(policy);
  const remainingMs=()=>Math.max(0,maxMs-(performance.now()-started));
  const results=[];
  let nodes=0,checks=0,screens=0;
  for(const [i,p] of batch.entries()){
    const available=credits-nodes-checks-screens;
    let allowance=Math.ceil(available/(batch.length-i)),localRule=rule;
    if(rule==='even-instances'){
      localRule='fractional';
      if(allowance>0&&remainingMs()>0){
        screens++;allowance--;
        if(p.allValuesEven())localRule='parity';
      }
    }
    const price=localRule==='parity'?2:1;
    const r=solveBatch([p.withBound(localRule)],{
      maxEvaluations:Math.floor(allowance/price),maxDepth,maxMs:remainingMs(),policy
    });
    nodes+=r.evaluations;checks+=(price-1)*r.evaluations;results.push(r.results[0]);
  }
  const units=nodes+screens+checks;
  return {results,nodes,checks,screens,units,evaluations:units,unused:credits-units,elapsedMs:performance.now()-started};
}

/**
 * Select a certified bound on training instances, confirm it on validation, then
 * solve independent targets. Use knapsack01 to construct each independent instance.
 * One unit per node inspection, one extra unit per parity guard/projection, one
 * per candidate assessment in calibration. The gated policy also pays one unit per
 * instance to check whether all original values are even. Sorting, loops and comparisons are
 * timed normally; a unit is not a CPU instruction. The historical fractional
 * bound is retained on ties and when there is too little budget to learn.
 */
export function learnBounds(training,validation,targets,options={}) {
  const started=performance.now();
  const {maxEvaluations=6144,maxDepth=40,policy=fixedPolicy,maxMs=Infinity}=options;
  if(!Number.isSafeInteger(maxEvaluations)||maxEvaluations<0)throw new RangeError('Invalid total budget.');
  if(!(maxMs===Infinity||(Number.isFinite(maxMs)&&maxMs>=0)))throw new RangeError('Invalid time budget.');
  for(const set of [training,validation,targets]){
    if(!Array.isArray(set)||set.some(p=>typeof p?.withBound!=='function'||typeof p.allValuesEven!=='function'))throw new TypeError('Expected arrays of compiled knapsacks.');
  }
  // Members of one compiled instance share their constructor even after withBound().
  const seen=new Set();
  for(const set of [training,validation,targets]){
    const keys=new Set(set.map(p=>p.withBound));
    if([...keys].some(k=>seen.has(k)))throw new Error('Training, validation and targets must be disjoint.');
    for(const k of keys)seen.add(k);
  }
  const remainingMs=()=>Math.max(0,maxMs-(performance.now()-started));
  const trace=[],limit=Math.floor(maxEvaluations/5);
  const probeCap=Math.min(64,Math.floor((limit-6)/6));
  let spent=0,rule='fractional',decision='insufficient-calibration';
  function run(batch,rule,credits){
    const r=solveWithBound(batch,rule,{maxEvaluations:credits,maxDepth,maxMs:remainingMs(),policy});
    spent+=r.units;
    return r;
  }
  function assess(batch,candidate,phase){
    spent++; // deciding to evaluate a rule is charged separately
    const {results,nodes,checks,screens,units}=run(batch,candidate,probeCap);
    const gap=results.reduce((sum,r)=>sum+BigInt(r.gap),0n);
    const entry={phase,rule:candidate,certified:results.filter(r=>r.certified).length,
      gap:gap.toString(),nodes,checks,screens,units:units+1};
    trace.push(entry);return entry;
  }
  function beats(a,b){
    if(a.certified!==b.certified)return a.certified>b.certified;
    if(a.gap!==b.gap)return BigInt(a.gap)<BigInt(b.gap);
    return a.units<b.units;
  }
  const enough=probeCap>=3*Math.max(training.length,validation.length);
  if(targets.length&&training.length&&validation.length&&enough&&remainingMs()>0){
    const baseline=assess(training,'fractional','training');
    const nominees=['parity','even-instances'].filter(r=>beats(assess(training,r,'training'),baseline));
    decision='training-retained';
    if(nominees.length&&remainingMs()>0){
      let incumbent=assess(validation,'fractional','validation');
      decision='validation-retained';
      for(const r of nominees){
        const tested=assess(validation,r,'validation');
        if(beats(tested,incumbent)){incumbent=tested;rule=r;decision='validated';}
      }
    }
    if(remainingMs()===0){rule='fractional';decision='deadline';}
  }
  const calibration=spent;
  const target=run(targets,rule,maxEvaluations-calibration);
  return {rule,decision,trace,results:target.results,targetNodes:target.nodes,targetChecks:target.checks,targetScreens:target.screens,
    targetUnits:target.units,calibration,evaluations:spent,unused:maxEvaluations-spent,
    elapsedMs:performance.now()-started};
}
