'use strict';

// Sanity checks of the inequalities used in the union bounds and tail analysis.
// The manuscript proves existence; these checks are not a randomized search.
const choose = (n, k) => {
  if (n < k || k < 0) return 0n;
  let z = 1n;
  for (let j = 1; j <= k; j++) z = z * BigInt(n - j + 1) / BigInt(j);
  return z;
};
const assert = (test, name) => { if (!test) throw new Error(name); };
let cases = 0;
for (let r = 3; r <= 150; r++) for (const n of [2*r-1, 2*r]) {
  const m = 100n * BigInt(r)**2n * 16n**BigInt(r);
  const balancedExponent = m / 4n**BigInt(n) - BigInt(r*n);
  const unbalancedExponent = m / (8n*4n**BigInt(r-1)) - BigInt(r*n+2*r);
  assert(balancedExponent >= 2n && unbalancedExponent >= 2n, 'union bound');
  assert(choose(n, r) <= 4n**BigInt(n-r), 'exclusion geometric mean');
  assert(5*(n-r) >= 2*n, 'first layer');
  for (let t = 4; t <= Math.floor(r/2); t++)
    assert(16n**BigInt(t-1) >= BigInt(2*t)*4n**BigInt(t), 'middle layer');
  cases++;
}
process.stdout.write(JSON.stringify({ cases }) + '\n');
