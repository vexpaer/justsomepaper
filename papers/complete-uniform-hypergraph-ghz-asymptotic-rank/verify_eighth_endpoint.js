// Exact finite replays of inequalities used at the 1/8 exponential endpoint.
// The large-r claims use the analytic estimates in the paper, not this grid.
const assert = require('node:assert/strict');
let price = 0, residual = 0, layer = 0;
for (let r = 4n; r <= 260n; ++r) {
  for (let b = 0n; b <= r; ++b) {
    const p = r-b, x = p === 0n || r+p >= 4n*p ? 4n : r+p;
    const y = x === 4n ? 1n : p;
    assert(x**p * 6n**b <= 2n**r * y**p * 5n**b);
    ++price;
  }
  for (let t = 2n; 2n*t <= r; ++t) {
    const u = r-t;
    for (let j = 1n; j <= t; ++j) {
      assert(2n*(2n*u+j) >= 3n*(u+j)); ++residual;
    }
  }
}
for (let t = 2n; t <= 256n; ++t) {
  assert(2n**(t-1n)*10n > 5n*(t+1n)+1n); ++layer;
}
assert(6n**32n > 16n*5n**32n); // enough to cover the exponential K^2 penalty
console.log({price, residual, layer});
