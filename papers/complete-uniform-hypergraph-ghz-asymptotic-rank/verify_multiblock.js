'use strict';

const choose = (n, k) => {
  if (k < 0 || n < k) return 0n;
  let v = 1n;
  for (let j = 1; j <= k; j++) v = v * BigInt(n - j + 1) / BigInt(j);
  return v;
};
const subsets = (n, k) => {
  const out = [];
  for (let mask = 0; mask < (1 << n); mask++)
    if (mask.toString(2).replace(/0/g, '').length === k) out.push(mask);
  return out;
};
const assert = (ok, msg) => { if (!ok) throw new Error(msg); };
let exclusions = 0, profiles = 0, first = 0;
for (let r = 2; r <= 100; r++) for (const n of [2*r - 1, 2*r])
  for (let t = 0; t <= r - 1; t++) {
    assert(choose(n - t, r) * 4n**BigInt(t) >= choose(n, r), 'exclusion');
    exclusions++;
  }

for (let r = 2; r <= 3; r++) for (const n of [2*r - 1, 2*r]) {
  const H = subsets(n, r), full = (1 << n) - 1;
  for (let code = 0; code < 3**n; code++) {
    let digits = code;
    const classes = [0, 0, 0];
    for (let i = 0; i < n; i++, digits = Math.floor(digits / 3))
      classes[digits % 3] |= 1 << i;
    const sizes = classes.map(x => x.toString(2).replace(/0/g, '').length);
    const g = sizes.indexOf(Math.max(...sizes));
    if (sizes[g] === n) continue;
    const [j, l] = [0, 1, 2].filter(i => i !== g), outside = full ^ classes[g];
    const counts = new Map();
    let hidden = 0;
    for (const A of H) for (const B of H) for (const C of H) {
      const shown = (A & classes[g]) | (B & classes[j]) | (C & classes[l]);
      if (!shown) hidden++;
      if ((A & outside) === outside && !(B & classes[j]) && !(C & classes[l]))
        counts.set(shown, (counts.get(shown) ?? 0) + 1);
    }
    if (sizes[g] <= n-r) {
      assert(hidden > 0, 'balanced cut: hidden coordinate');
    } else {
      const t = n - sizes[g], count = choose(n - sizes[j], r) * choose(n - sizes[l], r);
      for (const U of subsets(n, r-t).filter(U => !(U & ~classes[g])))
        assert(BigInt(counts.get(U) ?? 0) === count, 'retained multiplicity');
      if (t === 1) {
        assert(count * BigInt(n) === BigInt(H.length)**2n * BigInt(n-r), 'first layer');
        first++;
      }
    }
    profiles++;
  }
}
process.stdout.write(JSON.stringify({ exclusions, profiles, first }) + '\n');
