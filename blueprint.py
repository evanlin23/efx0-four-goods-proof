#!/usr/bin/env python3
r"""Write BLUEPRINT.md from the paper and the Lean files, and check it.

    python3 blueprint.py            write BLUEPRINT.md
    python3 blueprint.py --check    fail if BLUEPRINT.md is not up to date

The names are read from the tags in paper/*.tex. \lean{a} is printed in the paper, and \leanx[what]{b,c} is not. In both cases the exit status is 0
only if
  * every definition, lemma, proposition and theorem of the paper has a \lean{...} tag,
  * every name in a tag is a declaration in lean/Lean4k,
  * no section uses a Lean directory that belongs to a later section, and
  * the numbers of the statements, which are counted here as the class of the paper does it, agree with paper/main.aux if this file exists.
It compares names only. Whether a statement of the paper says the same as its Lean version has to be read.
"""
import os
import re
import sys

ROOT = os.path.dirname(os.path.abspath(__file__))
PAPER = os.path.join(ROOT, 'paper')
FILES = ['introduction', 'reduction', 'states', 'exchanges', 'key', 'loading', 'mainagents']
DIRS = ['', 'Reduction', 'States', 'Exchanges', 'Key', 'Loading', 'MainAgents']
KINDS = 'theorem|lemma|corollary|proposition|definition'
TOKEN = re.compile(r'\\begin\{(%s)\}(?:\[([^\]]*)\])?(?:\\label\{([^}]*)\})?|\\end\{(?:%s)\}|\\lean(x?)(?:\[([^\]]*)\])?\{([^}]*)\}' % (KINDS, KINDS))


def lean_names():
    """declaration name -> file; names in the namespaces EFX.K4 and EFX.K4.Core are listed without the namespace"""
    out = {}
    base = os.path.join(ROOT, 'lean', 'Lean4k')
    for d, _, fs in sorted(os.walk(base)):
        for f in sorted(fs):
            if f.endswith('.lean'):
                path = os.path.relpath(os.path.join(d, f), base)
                text = open(os.path.join(d, f), encoding='utf-8').read()
                for m in re.finditer(r'^(?:@\[[^\]]*\] *)?(?:noncomputable |private )*(?:theorem|def|structure|inductive|abbrev|instance) +([^\s:({\[]+)', text, re.M):
                    out.setdefault(m[1], path)
    return out


def main():
    names, errors, rows, used = lean_names(), [], [], set()
    aux = os.path.join(PAPER, 'main.aux')
    number = dict(re.findall(r'\\newlabel\{([^}]*)\}\{\{([^}]*)\}', open(aux, encoding='utf-8').read())) if os.path.exists(aux) else {}
    for sec, f in enumerate(FILES, 1):
        text = open(os.path.join(PAPER, f + '.tex'), encoding='utf-8').read()
        title = re.search(r'\\section\{([^}]*)\}', text)[1]
        rows.append(f'\n## {sec}. {title} (`paper/{f}.tex`' + (f', `lean/Lean4k/{DIRS[sec - 1]}/`' if DIRS[sec - 1] else '') +
                    ')\n\n| Paper | Lean declarations | File in `lean/Lean4k` |\n|---|---|---|')
        entries = []                # [what, names, has a \lean tag, is a statement]
        here, num, stat = 'Section text', 0, None
        for m in TOKEN.finditer(text):
            if m[1]:
                num += 1
                here = f'{m[1].capitalize()} {sec}.{num}'
                if m[3] and number.get(m[3], f'{sec}.{num}') != f'{sec}.{num}':
                    errors.append(f'{here} has the number {number[m[3]]} in main.aux')
                stat = [here + (f' ({m[2]})' if m[2] else ''), [], False, True]
                entries.append(stat)
            elif m[6] is None:
                stat = None
            else:
                ns = m[6].split(',')
                if m[5]:
                    entries.append([f'{here}, {m[5]}', ns, False, False])
                elif stat is not None:
                    stat[1] += ns
                    stat[2] = stat[2] or not m[4]
                else:
                    errors.append(f'{here}: the tag {m[0]} outside a statement needs a description')
        for what, ns, tag, statement in entries:
            if statement and not tag:
                errors.append(f'{what} has no Lean name')
            fs = []
            for n in ns:
                if n not in names:
                    errors.append(f'{what}: {n} is not a declaration')
                    continue
                used.add(n)
                p = names[n]
                if p not in fs:
                    fs.append(p)
                d = p.split('/')[0] if '/' in p else ''
                if sec > 1 and d and DIRS.index(d) >= sec:
                    errors.append(f'{what}: {n} is in {p}, which belongs to a later section')
            rows.append(f'| {what} | {", ".join("`%s`" % n for n in ns)} | {", ".join("`%s`" % p for p in fs)} |')
    text = """# Blueprint

The proof in `paper/` and in Lean. This list names the Lean declarations of every definition, lemma, proposition and theorem of the paper, in the
order of the paper. The paper prints only the main names. Each section of the paper has its own directory in `lean/Lean4k`. The proofs are the same,
step by step. [`lean/DEVIATIONS.md`](lean/DEVIATIONS.md) lists the differences in form and the small facts that were added.

The names are in the namespace `EFX.K4` or `EFX.K4.Core` unless they start with `EFX`. The file is written by `blueprint.py`, which checks that
all statements of the paper have a name, that all names exist and that no section uses a directory of a later one. It does not check that a statement of
the paper means the same as its Lean version. That has to be read. Small helper lemmas in Lean that the paper does not mention are not listed.
""" + '\n'.join(rows) + '\n'
    path = os.path.join(ROOT, 'BLUEPRINT.md')
    if '--check' in sys.argv:
        if not os.path.exists(path) or open(path, encoding='utf-8').read() != text:
            errors.append('BLUEPRINT.md is not up to date')
    else:
        open(path, 'w', encoding='utf-8').write(text)
    for e in errors:
        print('FAILED:', e)
    print(f'{len(used)} Lean declarations are cited, {len(errors)} errors')
    return 1 if errors else 0


if __name__ == '__main__':
    sys.exit(main())
