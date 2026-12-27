'use strict';

// Independent exact finite checks for the whole-batch proof. The universal
// induction uses the analytic estimates in paper.tex, not these finite ranges.
function choose(n, k) {
  if (n < k || k < 0) return 0n;
  k = Math.min(k, n - k);
  let z = 1n;
  for (let j = 1; j <= k; j++) z = z * BigInt(n - j + 1) / BigInt(j);
  return z;
}
function assert(b, context) { if (!b) throw new Error(context); }
function* partitions(total, max) {
  if (total === 0) { yield []; return; }
  for (let a = Math.min(total, max); a >= 1; a--)
    for (const q of partitions(total - a, a)) yield [a, ...q];
}
let momentChecks = 0, profileChecks = 0, growthChecks = 0, centralChecks = 0;
for (let b = 2; b <= 100; b++) for (let m = 0; m <= b; m++) {
  assert(b*m*(m-1) <= (b-1)*m*m, 'paired positions');
  momentChecks++;
}
for (let r = 3; r <= 12; r++) for (const n of [2*r-1, 2*r]) {
  const b = choose(n,r), h = n-r;
  for (const parts of partitions(n,h)) {
    let prod = 1n;
    for (const a of parts) prod *= choose(n-a,r);
    assert(4n*b*b*prod >= b**BigInt(parts.length), 'balanced moment mean');
    profileChecks++;
  }
  for (let t = 1; t <= r-1; t++) for (const parts of partitions(t,t)) {
    let prod = 1n;
    for (const a of parts) prod *= choose(n-a,r);
    assert(prod >= b**BigInt(parts.length-1), 'unbalanced probability');
    profileChecks++;
  }
}
for (let r = 2; r <= 1500; r++) {
  assert(BigInt(r+1)*choose(2*r,r)**2n <= 16n**BigInt(r), 'central binomial');
  centralChecks++;
}
for (let t = 2; t <= 300; t++) for (let s = 2; s <= 70; s++) {
  assert(16n*choose(2*s+t-1,s) >= BigInt((t-1)**2)*choose(2*s,s), 'normalized residual growth');
  if (t >= 128) assert((t-1)**2 >= 64*(t+1), 'tail ratio');
  growthChecks++;
}
process.stdout.write(JSON.stringify({momentChecks,profileChecks,growthChecks,centralChecks}) + '\n');
