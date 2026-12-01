import math
import numpy as np

def antisymmetric_state(d):
    """Exact normalized antisymmetric projector rho_as^(d) on C^d x C^d."""
    N = d * d
    P = np.zeros((N, N), dtype=np.float64)
    for i in range(d):
        for j in range(i + 1, d):
            v = np.zeros(N, dtype=np.float64)
            v[i * d + j] = 1.0 / math.sqrt(2.0)
            v[j * d + i] = -1.0 / math.sqrt(2.0)
            P += np.outer(v, v)
    rho = P / (d * (d - 1) / 2.0)
    assert abs(np.trace(rho) - 1.0) < 1e-14
    return rho

def check_block_projection(d1, d2):
    d = d1 + d2
    rho = antisymmetric_state(d)
    P1 = np.zeros((d, d)); P1[:d1, :d1] = np.eye(d1)
    P2 = np.zeros((d, d)); P2[d1:, d1:] = np.eye(d2)

    # 1. Outcome (P1, P1) -> p1 * rho_as^(d1)
    op11 = np.kron(P1, P1) @ rho @ np.kron(P1, P1)
    p1_exp = (d1 * (d1 - 1)) / (d * (d - 1))
    p1_got = float(np.trace(op11))
    assert abs(p1_got - p1_exp) < 1e-14
    if d1 >= 2:
        # Embed rho_as^(d1) inside C^d x C^d on indices 0..d1-1
        rho1 = antisymmetric_state(d1)
        emb1 = np.zeros((d, d, d, d))
        emb1[:d1, :d1, :d1, :d1] = rho1.reshape(d1, d1, d1, d1)
        err1 = float(np.max(np.abs(op11 - p1_exp * emb1.reshape(d*d, d*d))))
        assert err1 < 1e-14, f"Block (1,1) mismatch: {err1}"
    else:
        assert float(np.max(np.abs(op11))) < 1e-14

    # 2. Outcome (P2, P2) -> p2 * rho_as^(d2)
    op22 = np.kron(P2, P2) @ rho @ np.kron(P2, P2)
    p2_exp = (d2 * (d2 - 1)) / (d * (d - 1))
    p2_got = float(np.trace(op22))
    assert abs(p2_got - p2_exp) < 1e-14
    if d2 >= 2:
        rho2 = antisymmetric_state(d2)
        emb2 = np.zeros((d, d, d, d))
        emb2[d1:, d1:, d1:, d1:] = rho2.reshape(d2, d2, d2, d2)
        err2 = float(np.max(np.abs(op22 - p2_exp * emb2.reshape(d*d, d*d))))
        assert err2 < 1e-14, f"Block (2,2) mismatch: {err2}"
    else:
        assert float(np.max(np.abs(op22))) < 1e-14

    # 3. Cross-blocks (P1, P2) and (P2, P1) -> exact maximally mixed product states (separable!)
    op12 = np.kron(P1, P2) @ rho @ np.kron(P1, P2)
    op21 = np.kron(P2, P1) @ rho @ np.kron(P2, P1)
    pc_exp = (d1 * d2) / (d * (d - 1))
    prod12 = np.kron(P1 / d1, P2 / d2)
    prod21 = np.kron(P2 / d2, P1 / d1)
    assert float(np.max(np.abs(op12 - pc_exp * prod12))) < 1e-14
    assert float(np.max(np.abs(op21 - pc_exp * prod21))) < 1e-14

    # 4. Exact probability conservation
    assert abs(p1_got + p2_got + float(np.trace(op12)) + float(np.trace(op21)) - 1.0) < 1e-14

# Verify all splits d1 + d2 <= 10!
count = 0
for d in range(2, 11):
    for d1 in range(1, d):
        check_block_projection(d1, d - d1)
        count += 1
print(f"Verified exact operator-level block-projection identity for all {count} splits (2 <= d <= 10) to < 1e-14!")

# Verify exact logarithmic negativity E_N(rho_as^(d)) = log_2(1 + 2/d) for d = 2..10!
for d in range(2, 11):
    rho = antisymmetric_state(d)
    rho_pt = rho.reshape(d, d, d, d).transpose(0, 3, 2, 1).reshape(d*d, d*d)
    trace_norm = float(np.sum(np.abs(np.linalg.eigvalsh(rho_pt))))
    en = math.log2(trace_norm)
    expected = math.log2(1.0 + 2.0 / d)
    assert abs(en - expected) < 1e-13, f"E_N mismatch at d={d}: {en} vs {expected}"
print(f"Verified exact E_N(rho_as^(d)) = log_2(1 + 2/d) for all d = 2..10 to < 1e-13!")
print(f"Asymptotic bounds on L = lim_{{d->inf}} d * E_D(rho_as^(d)): 1 <= L <= 2/ln(2) = {2.0/math.log(2.0):.10f}")
