#!/usr/bin/env python3
"""Write BLUEPRINT.md from the paper and the Lean files, and check it.

    python3 blueprint.py            write BLUEPRINT.md
    python3 blueprint.py --check    fail if BLUEPRINT.md is not up to date

In both cases the exit status is 0 only if
  * every definition, lemma, corollary, proposition and theorem of the paper has a \\lean{...} tag,
  * every name in a tag is a declaration in lean/Lean4k, and
  * no section uses a Lean directory that belongs to a later section.
It compares names only. Whether a statement of the paper says the same as its Lean version has to be read.
"""
import os
import re
import sys

ROOT = os.path.dirname(os.path.abspath(__file__))
FILES = ['introduction', 'reduction', 'states', 'exchanges', 'arcs', 'loading', 'path', 'algorithm']
DIRS = ['', 'Reduction', 'States', 'Exchanges', 'Arcs', 'Loading', 'Path', 'Algorithm']
KINDS = 'theorem|lemma|corollary|proposition|definition'


def lean_names():
    """declaration name -> file; names in the namespaces EFX.K4 and EFX.K4.Core are listed without the namespace"""
    out = {}
    base = os.path.join(ROOT, 'lean', 'Lean4k')
    for d, _, fs in sorted(os.walk(base)):
        for f in sorted(fs):
            if not f.endswith('.lean'):
                continue
            path = os.path.relpath(os.path.join(d, f), base)
            text = open(os.path.join(d, f), encoding='utf-8').read()
            for m in re.finditer(r'^(?:@\[[^\]]*\] *)?(?:noncomputable |private )*(?:theorem|def|structure|inductive|abbrev|instance) +([^\s:({\[]+)', text, re.M):
                out.setdefault(m[1], path)
    return out


def main():
    names, errors, rows, used = lean_names(), [], [], set()
    aux = open(os.path.join(ROOT, 'paper', 'main.aux'), encoding='utf-8').read() if os.path.exists(os.path.join(ROOT, 'paper', 'main.aux')) else ''
    number = dict(re.findall(r'\\newlabel\{([^}]*)\}\{\{([^}]*)\}', aux))
    for k, f in enumerate(FILES):
        text = open(os.path.join(ROOT, 'paper', f + '.tex'), encoding='utf-8').read()
        title = re.search(r'\\section\{([^}]*)\}', text)[1]
        rows.append(f'\n## {k + 1}. {title} (`paper/{f}.tex`)\n\n| Paper | Lean declarations | File in `lean/Lean4k` |\n|---|---|---|')
        envs = []
        for m in re.finditer(r'\\begin\{(%s)\}(?:\[([^\]]*)\])?(?:\\label\{([^}]*)\})?(.*?)\\end\{\1\}' % KINDS, text, re.S):
            envs.append((m.start(), m.end(), m[1], m[2], m[3], re.findall(r'\\leanx?\{([^}]*)\}', m[4])))
        items = [(a, f'{kind.capitalize()} {number.get(lab, "?")}' + (f' ({t})' if t else ''), tags) for a, _, kind, t, lab, tags in envs]
        for m in re.finditer(r'\\leanx?\{([^}]*)\}', text):
            if not any(a <= m.start() < b for a, b, *_ in envs):
                before = [(x, i) for x, i, _ in items if x < m.start() and not i.startswith('text')]
                where = 'text after ' + re.sub(r' \(.*', '', max(before)[1]) if before else 'text at the beginning'
                items.append((m.start(), where, [m[1]]))
        for _, what, tags in sorted(items):
            if not tags:
                errors.append(f'{f}: {what} has no Lean name')
            ns = [n for t in tags for n in t.split(',')]
            fs = []
            for n in ns:
                if n not in names:
                    errors.append(f'{f}: {n} is not a declaration')
                    continue
                used.add(n)
                p = names[n]
                if p not in fs:
                    fs.append(p)
                d = p.split('/')[0] if '/' in p else ''
                if k and d and DIRS.index(d) > k:
                    errors.append(f'{f}: {n} is in {p}, which belongs to a later section')
            rows.append(f'| {what} | {", ".join("`%s`" % n for n in ns)} | {", ".join("`%s`" % p for p in fs)} |'.replace('\\efxz{}', 'EFX₀').replace('$g$', 'g').replace('$J$', 'J'))
    text = """# Blueprint

One proof, in the paper and in Lean. This list names the Lean declarations of every definition, lemma and theorem of the paper, in the
order of the paper. The paper prints only the main name of each statement. The proofs are the same. Appendix B of the paper lists the
small differences in form between the statements.

The names are in the namespace `EFX.K4` or `EFX.K4.Core` unless they start with `EFX`. The file is written by `blueprint.py`, which checks that
all names exist and that no section uses a directory of a later one. It does not check that a statement of the paper means the same as its Lean
version. That has to be read. Small helper lemmas in Lean that the paper does not mention are not listed.
""" + '\n'.join(rows) + '\n'
    path = os.path.join(ROOT, 'BLUEPRINT.md')
    strip = (lambda t: t) if number else (lambda t: re.sub(r'(%s) (\?|[\d.]+)' % KINDS, r'\1', t, flags=re.I))
    if number and ' ? ' in ''.join(r.split('|')[1] for r in rows if r.startswith('| ')):
        errors.append('a number is missing, run pdflatex again')
    if '--check' in sys.argv:
        if not os.path.exists(path) or strip(open(path, encoding='utf-8').read()) != strip(text):
            errors.append('BLUEPRINT.md is not up to date')
    elif not number:
        errors.append('build the paper first, the numbers are read from paper/main.aux')
    else:
        open(path, 'w', encoding='utf-8').write(text)
    for e in errors:
        print('FAILED:', e)
    print(f'{len(used)} Lean declarations are cited, {len(errors)} errors')
    return 1 if errors else 0


if __name__ == '__main__':
    sys.exit(main())
