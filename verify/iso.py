"""iso.py -- isomorphisms between witnesses by individualisation-refinement backtracking (complete enumeration)."""
import glob, re, sys, collections
def load(f):
    nb = collections.defaultdict(set)
    for a, b in re.findall(r'(\d+)-(\d+)', open(f).read()): nb[int(a)].add(int(b)); nb[int(b)].add(int(a))
    return dict(nb)
def refine(G, H, cg, ch):
    while True:
        sg = {v: (cg[v], tuple(sorted(cg[u] for u in G[v]))) for v in G}; sh = {v: (ch[v], tuple(sorted(ch[u] for u in H[v]))) for v in H}
        if collections.Counter(sg.values()) != collections.Counter(sh.values()): return None
        ids = {s: i for i, s in enumerate(sorted(set(sg.values())))}
        ng = {v: ids[sg[v]] for v in G}; nh = {v: ids[sh[v]] for v in H}
        if len(ids) == len(set(cg.values())): return ng, nh
        cg, ch = ng, nh
def isos(G, H, cg=None, ch=None):
    r = refine(G, H, cg or {v: 0 for v in G}, ch or {v: 0 for v in H})
    if r is None: return
    cg, ch = r; cl = collections.defaultdict(list)
    for v in G: cl[cg[v]].append(v)
    big = [c for c in cl if len(cl[c]) > 1]
    if not big:
        inv = {c: v for v, c in ch.items()}; m = {v: inv[cg[v]] for v in G}
        if all(m[u] in H[m[v]] for v in G for u in G[v]): yield m
        return
    c = min(big, key=lambda c: len(cl[c])); v = cl[c][0]; new = max(cg.values()) + 1
    for w in [w for w in H if ch[w] == c]: yield from isos(G, H, {**cg, v: new}, {**ch, w: new})
if __name__ == '__main__':
    fs = sys.argv[1:]; G = load(fs[0]); A = list(isos(G, G)); print('|Aut| =', len(A))
    for m in A:
        seen = set(); ct = collections.Counter()
        for v in m:
            if v in seen: continue
            n = 0; x = v
            while x not in seen: seen.add(x); x = m[x]; n += 1
            ct[n] += 1
        print('  cycle type', dict(ct))
    orb = {frozenset(m[v] for m in A) for v in G}; print('orbits', len(orb), 'fixed', sorted(next(iter(o)) for o in orb if len(o) == 1))
    for f in fs[1:]: print(f, 'isomorphic to the first:', next(isos(G, load(f)), None) is not None)
