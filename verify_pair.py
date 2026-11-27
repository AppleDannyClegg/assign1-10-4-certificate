"""Check a group-pricing lower bound for the MIPLIB instance assign1-10-4. Standard library only.

What it proves, from the MPS file alone:
1. Shape (asserted): one N row; the y columns (non-integer) have objective coefficient 1, the x
   columns have none; E rows put every item in exactly one slot and give each slot its size;
   each G row is  y_r + sum_j a[r][j] x[j,k] >= rhs_r  for one item r and one slot k, and the
   coefficients and rhs of item r's row are the SAME for every slot k.
2. Any feasible point: item r sits in exactly one group g (the items of its slot), and that
   slot's row gives y_r >= rhs_r - sum_{j in g} a[r][j]. Summing over all items,
       objective >= sum over the groups g of cost(g),  cost(g) = sum_{r in g} (rhs_r - sum_{j in g} a[r][j]).
3. With integer prices p_i at scale D, for every partition into the slot sizes:
       D * sum_g cost(g) = sum_i p_i + sum_g (D*cost(g) - sum_{i in g} p_i)
                        >= sum_i p_i + sum over slots of q_{size}
   where q_s = min over ALL item sets of size s of (D*cost(g) - p(g)). This file checks q_s by an
   exhaustive branch and bound (sound because every pair term D*(-a_rj - a_jr) is >= 0, asserted).
4. Bound = (sum p + sum over slots q_size) / D. Round up because for any feasible binary assignment
   the minimum of each y is integral: it is the maximum of its lower bound and its integer row requirements.
Certificate format: line 1 D; then 52 lines p_i; last line q5 q6 (num ignored).
Usage: python3 -I verify_pair.py assign1-10-4.mps certificate
"""
import sys
from collections import defaultdict

def read_mps(path):
    rows, order, cols, corder, integer, rhs = {}, [], {}, [], set(), defaultdict(float)
    sec, intmode = None, False
    for line in open(path):
        if not line.strip(): continue
        if not line[0].isspace(): sec = line.split()[0]; continue
        f = line.split()
        if sec == 'ROWS': rows[f[1]] = f[0]; order.append(f[1])
        elif sec == 'COLUMNS':
            if len(f) >= 3 and f[1] == "'MARKER'": intmode = f[2] == "'INTORG'"; continue
            if f[0] not in cols:
                cols[f[0]] = {}; corder.append(f[0])
                if intmode: integer.add(f[0])
            for i in range(1, len(f) - 1, 2): cols[f[0]][f[i]] = float(f[i + 1])
        elif sec == 'RHS':
            for i in range(1, len(f) - 1, 2): rhs[f[i]] = float(f[i + 1])
        elif sec == 'BOUNDS' and f[0] == 'BV': integer.add(f[2])
    return rows, order, cols, corder, integer, rhs

rows, order, cols, corder, integer, rhs = read_mps(sys.argv[1])
obj = [r for r in order if rows[r] == 'N']; assert len(obj) == 1; obj = obj[0]
ys = [c for c in corder if c not in integer]; xs = [c for c in corder if c in integer]
assert all(cols[y].get(obj) == 1.0 for y in ys) and all(obj not in cols[x] for x in xs)
NI = len(ys); NS = len(xs) // NI; assert NI * NS == len(xs)
# x column -> (item, slot) from the E rows, not from column order
byrow = defaultdict(dict)
for c in corder:
    for r, v in cols[c].items(): byrow[r][c] = v
erows = [r for r in order if rows[r] == 'E']
item_of, slot_of, caps = {}, {}, []
for r in erows:
    t = byrow[r]; assert all(v == 1.0 for v in t.values()) and all(c in integer for c in t)
    if len(t) == NS and rhs[r] == 1.0:            # an item row: one item over all slots
        idx = len(set(item_of.values()))
        for c in t: assert c not in item_of; item_of[c] = idx
    else:                                         # a slot row: every item, rhs = the slot's size
        assert len(t) == NI; k = len(caps); caps.append(int(rhs[r]))
        for c in t: assert c not in slot_of; slot_of[c] = k
assert len(set(item_of.values())) == NI and len(caps) == NS and sum(caps) == NI
assert all(c in item_of and c in slot_of for c in xs)
cell = {(item_of[c], slot_of[c]): c for c in xs}; assert len(cell) == NI * NS
# G rows: one y, coefficient 1, all x in one slot
yidx = {y: i for i, y in enumerate(ys)}
A = {}; R = {}
for r in order:
    if rows[r] != 'G': continue
    t = byrow[r]; yy = [c for c in t if c in yidx]; assert len(yy) == 1 and t[yy[0]] == 1.0
    it = yidx[yy[0]]; sl = {slot_of[c] for c in t if c in integer}; assert len(sl) == 1; k = sl.pop()
    a = [0.0] * NI
    for c, v in t.items():
        if c in integer: a[item_of[c]] = v
    assert (it, k) not in A; A[(it, k)] = a; R[(it, k)] = rhs[r]
assert len(A) == NI * NS
for i in range(NI):
    for k in range(NS): assert A[(i, k)] == A[(i, 0)] and R[(i, k)] == R[(i, 0)], 'row differs by slot'
a = [[int(A[(i, 0)][j]) for j in range(NI)] for i in range(NI)]
assert all(A[(i, 0)][j] == a[i][j] for i in range(NI) for j in range(NI)) and all(R[(i, 0)] == int(R[(i, 0)]) for i in range(NI))
b = [int(R[(i, 0)]) for i in range(NI)]
lines = open(sys.argv[2]).read().split('\n')
D = int(lines[0]); p = [int(lines[1 + i]) for i in range(NI)]; q = list(map(int, lines[1 + NI].split()))[:2]
assert D > 0
sizes = sorted(set(caps)); assert sizes == [5, 6]; qof = {5: q[0], 6: q[1]}
pair = [[D * (-a[i][j] - a[j][i]) if i != j else 0 for j in range(NI)] for i in range(NI)]
assert all(pair[i][j] >= 0 for i in range(NI) for j in range(NI)), 'a pair term is negative: the pruning would be unsound'
single = [D * (b[i] - a[i][i]) - p[i] for i in range(NI)]
nodes = 0
def check(s, Q):
    """True iff every item set of size s has D*cost - p >= Q."""
    global nodes
    stack = [((), 0, [single[j] for j in range(NI)])]
    while stack:
        S, acc, inc = stack.pop(); nodes += 1
        d = len(S); last = S[-1] if S else -1
        cand = sorted((inc[j], j) for j in range(last + 1, NI))
        need = s - d
        if len(cand) < need: continue
        if acc + sum(v for v, _ in cand[:need]) >= Q: continue   # no completion can go below Q
        for v, j in cand:
            if need == 1:
                if acc + v < Q: return False                      # a set below the claimed minimum
                continue
            ninc = [inc[x] + pair[j][x] for x in range(NI)]
            stack.append((S + (j,), acc + v, ninc))
    return True
for s in sizes:
    assert check(s, qof[s]), f'some group of size {s} is below the claimed q{s} = {qof[s]}'
num = sum(p) + sum(qof[c] for c in caps)
print(f'checked {nodes} nodes; bound {num}/{D} = {num / D:.6f}, so objective >= {-(-num // D)}')
