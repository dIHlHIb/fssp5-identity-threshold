"""Verify that any successful finite run extends to a model of the archived CNF."""
from itertools import combinations, product

STATES = "LGABF"
WORK = "LGAB"
KEYS = [(l, c, r) for l in "*" + WORK for c in WORK for r in "*" + WORK if (l, r) != ("*", "*")]
TABLE = {key: dict(zip(STATES, range(1 + 5*i, 6 + 5*i))) for i, key in enumerate(KEYS)}

def normal(lits):
    seen = set()
    for x in lits:
        if x is False:
            continue
        if x is True or -x in seen:
            return None
        seen.add(x)
    return tuple(sorted(seen))

def negate(x):
    return not x if isinstance(x, bool) else -x

def audit(full):
    # Terms denote working states in a hypothetical run with no early firing.
    # Identical ordered triples denote identical states by determinism.
    allowed, terms = set(), {}
    def clause(lits):
        norm = normal(lits)
        if norm is not None:
            allowed.add(norm)
    def onehot(xs):
        clause(xs)
        for a,b in combinations(xs, 2):
            clause([negate(a),negate(b)])
    for vs in TABLE.values():
        onehot(list(vs.values()))
    for key in ('LLL','LL*'):
        clause([TABLE[tuple(key)]['L']])
    for x,y,z in product(WORK, repeat=3):
        if y == 'G' and (x,z) != ('G','G'):
            clause([TABLE[x,y,z]['G']])
        for d in STATES:
            clause([-TABLE[x,y,z][d], TABLE[z,y,x][d]])

    def equals(term, state):
        if isinstance(term,str):
            return term == state
        return 481 + 4*term + WORK.index(state)
    def options(term):
        if isinstance(term,str):
            return [(term,True)]
        return [(s,equals(term,s)) for s in WORK]
    def next_cell(key):
        if key in (('L','L','L'),('L','L','*')):
            return 'L'
        if key not in terms:
            terms[key] = len(terms)
            onehot([equals(terms[key],s) for s in WORK])
        return terms[key]

    emitted = set()
    def constrain(key, out):
        if (key,out) in emitted:
            return
        emitted.add((key,out))
        for combo in product(*(options(v) for v in key)):
            inputs, antecedent = zip(*combo)
            guard = [negate(v) for v in antecedent]
            rule = TABLE[inputs]
            if out == 'F':
                clause(guard + [rule['F']])
            else:
                clause(guard + [-rule['F']])
                for d in WORK:
                    clause(guard + [-rule[d],equals(out,d)])

    histories = {}
    for n in range(2,14):
        rows = [['G'] + ['L']*(n-1)]
        for tick in range(1,2*n-1):
            padded = ['*',*rows[-1],'*']
            row = []
            for i in range(n):
                key = tuple(padded[i:i+3])
                out = 'F' if tick == 2*n-2 else next_cell(key)
                constrain(key,out)
                row.append(out)
            rows.append(row)
        histories[n] = rows

    # Interpret every SAT cell bit as a finite-line state predicate. All
    # semantic constraints above came from ordinary rectangular simulations.
    cells = [histories[13][t][i-1] for t in range(1,24)
             for i in range(1,min(t+1,24-t)+1)]
    for n in range(2,14):
        cells.extend(histories[n][t][i-1] for t in range(n-1,2*n-2)
                     for i in range(max(1,2*n-1-t),n+1))
    projection = [None,*range(1,481),*(equals(term,s) for term in cells for s in WORK)]
    assert len(projection) == 2557
    for i,c in enumerate(full,1):
        mapped = normal(projection[v] if v>0 else negate(projection[-v]) for v in c)
        if mapped is not None and mapped not in allowed:
            raise ValueError(f'clause {i} has no direct simulation justification: {c}')
    return len(full)
