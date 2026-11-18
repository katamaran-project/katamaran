#!/usr/bin/env python3
"""Token-reachability dead-declaration finder (PLAN-cleanup Phase 0).

Usage (from the repository root):
    python3 case_study/RiscvPmp/CFGVer/tools/reach.py [--roots a,b,c] FILE.v [FILE.v ...]

The FILEs are analysed JOINTLY.  A declaration in them is LIVE when its name
occurs as a token
  - in any other .v file listed in _CoqProject (comments stripped), or
  - in a --roots name, or
  - in an always-live declaration of the FILEs (Instance, Hint, Canonical,
    Coercion, Existing Instance, Notation, Tactic Notation, Arguments,
    Opaque/Transparent ...: text that takes effect without being named), or
  - in the body of a live declaration of the FILEs.
Everything else is printed as DEAD: file, first line, length, name.

It is a HEURISTIC over tokens, not over Coq's name resolution:
  - a name that also occurs elsewhere for another reason (a binder called
    like a lemma, a same-named lemma in another module) is kept alive:
    false LIVE, harmless;
  - text between two declarations (comments, Ltac, sections) belongs to the
    declaration before it, so a dead declaration's span can include a
    following comment block or `End`/`Section` line: READ the span before
    deleting it;
  - files outside _CoqProject (ZZ* probes, BlockVer) do not keep anything
    alive; they are listed at the end when they mention a dead name.
So: every name it prints still gets a `command grep -rw` before deletion.
"""
import re, sys, os, subprocess

args = sys.argv[1:]
roots = set()
if args and args[0] == '--roots':
    roots = set(args[1].split(',')); args = args[2:]
files = [os.path.normpath(a) for a in args]

ATTR = r'(?:#\[[^\]]*\]\s*)*(?:(?:Local|Global|Program|Polymorphic|Monomorphic)\s+)*'
DECL = re.compile(r'^\s*' + ATTR +
    r'(Lemma|Theorem|Corollary|Fact|Remark|Proposition|Definition|Fixpoint|'
    r'CoFixpoint|Example|Let|Ltac2?|Record|Structure|Class|Inductive|Variant|'
    r'Equations|Function)\s+(?:\(\s*)?([^\W\d][\w\']*)')
ALWAYS = re.compile(r'^\s*' + ATTR +
    r'(Instance|Existing\s+Instance|Hint|Canonical|Coercion|Notation|'
    r'Tactic\s+Notation|Infix|Arguments|Opaque|Transparent|Typeclasses|'
    r'Derive|Obligation\s+Tactic|Add\s|Declare\s)')
TOK = re.compile(r"[^\W\d][\w']*")

def strip(s):
    # remove (possibly nested) comments, keeping line structure
    out = []; depth = 0; i = 0
    while i < len(s):
        if s.startswith('(*', i): depth += 1; i += 2; continue
        if s.startswith('*)', i) and depth: depth -= 1; i += 2; continue
        if depth == 0 or s[i] == '\n': out.append(s[i])
        i += 1
    return ''.join(out)

def coqproject():
    r = []
    for l in open('_CoqProject'):
        l = l.strip()
        if l.endswith('.v') and not l.startswith('#'):
            r.append(os.path.normpath(l.split()[-1]))
    return r

built = coqproject()
decls = {}      # name -> list of (file, line, length, body)
always = []     # bodies of always-live items
for f in files:
    L = strip(open(f).read()).split('\n')
    starts = []
    for i, l in enumerate(L):
        m = DECL.match(l)
        if m: starts.append((i, m.group(2), False)); continue
        if ALWAYS.match(l): starts.append((i, None, True))
    if starts and starts[0][0] > 0:
        always.append('\n'.join(L[:starts[0][0]]))
    for k, (i, n, alw) in enumerate(starts):
        j = starts[k + 1][0] if k + 1 < len(starts) else len(L)
        body = '\n'.join(L[i:j])
        if alw: always.append(body)
        else: decls.setdefault(n, []).append((f, i + 1, j - i, body))

names = set(decls)
ext = set()
for f in built:
    if f in files or not os.path.exists(f): continue
    ext |= set(TOK.findall(strip(open(f).read()))) & names
for b in always:
    ext |= set(TOK.findall(b)) & names

refs = {n: set().union(*[set(TOK.findall(d[3])) for d in ds]) & names - {n}
        for n, ds in decls.items()}
live = (roots | ext) & names
st = list(live)
while st:
    x = st.pop()
    for y in refs[x]:
        if y not in live: live.add(y); st.append(y)

dead = sorted((d[0], d[1], d[2], n) for n in names - live for d in decls[n])
tot = {}
for f, _, ln, _ in dead: tot[f] = tot.get(f, 0) + ln
for f in files:
    nl = sum(1 for _ in open(f))
    print(f"## {f}: {sum(1 for d in dead if d[0]==f)} dead declarations, "
          f"{tot.get(f,0)} of {nl} lines")
for f, line, ln, n in dead:
    print(f"{f}:{line}\t{ln}\t{n}")

# mentions of dead names in .v files outside _CoqProject
deadnames = {d[3] for d in dead}
if deadnames:
    allv = subprocess.run(['git', 'ls-files', '-co', '--exclude-standard', '*.v'],
                          capture_output=True, text=True).stdout.split()
    print("## dead names mentioned in .v files OUTSIDE _CoqProject:")
    for f in allv:
        f = os.path.normpath(f)
        if f in built or f in files or not os.path.exists(f): continue
        hit = set(TOK.findall(strip(open(f).read()))) & deadnames
        if hit: print(f"{f}\t{' '.join(sorted(hit))}")
