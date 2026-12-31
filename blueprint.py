#!/usr/bin/env python3
r"""Write BLUEPRINT.md from the paper and the Lean files, and check it.

    python3 blueprint.py            write BLUEPRINT.md
    python3 blueprint.py --check    fail if BLUEPRINT.md is not up to date

The paper is paper/main.tex.

The table NAMES below gives the Lean names of every statement of the paper, by its label or, without a label, by its number. The exit status is 0 only if
  * every definition, lemma, proposition, theorem and corollary of the paper has a Lean name or is in PAPER_ONLY, and not both,
  * every entry of NAMES belongs to a statement or a section of the paper, and every name is a declaration in lean/Lean4k,
  * no section uses a Lean directory that belongs to a later section, and
  * the numbers of the statements, which are counted here as the class of the paper does it, agree with main.aux if this file exists.
It compares names only. Whether a statement of the paper says the same as its Lean version has to be read.
"""
import os
import re
import sys

ROOT = os.path.dirname(os.path.abspath(__file__))
PAPER = os.path.join(ROOT, 'paper')
# the section to which a directory of lean/Lean4k belongs. States/Basic.lean and Key/Defs.lean (frozen) have the definitions of Sections 2.3, 5 and 6.
DIRS = {'Reduction': 3, 'Holdings': 3, 'States': 4, 'Trades': 5, 'Loading': 6, 'Remaining': 7, 'Key': 8, 'Run': 8, '': 8}
EARLY = {'States/Basic.lean': 2, 'Reduction/Core.lean': 2, 'Key/Defs.lean': 5, 'States/Exist.lean:Start': 2}
KINDS = 'theorem|lemma|corollary|proposition|definition'
TOKEN = re.compile(r'\\section\{([^}]*)\}|\\begin\{(%s)\}(?:\[([^\]]*)\])?\s*(?:\\label\{([^}]*)\})?' % KINDS)

# (section or label of a statement, what, names)
NAMES = [
    ('thm:main', '', 'EFX.target4 EFX.target4_real EFX.target4_ordered theorem1 main'),
    ('sec 2', 'reduced instances', 'Core'),
    ('sec 2', 'relevant goods, safe sets, mild agents, K', 'R val Safe Mild K'),
    ('def:hold', '', 'MidPair Hold score Claim'),
    ('sec 2', 'states, leftover goods, wanted goods, frozen and low agents, clean bundles', 'IsState J Wanted Frozen Low Clean'),
    ('def:valid', '', 'Valid'),
    ('sec 2', 'the start state', 'Start start_exists'),
    ('sec 2', 'kinds of agents, key goods', 'Small Soft Lazy Middle E Leader key'),
    ('sec 2', 'a state can finish', 'IsFinish CanFinish'),
    ('sec 2', 'Table 1 and improvements', 'Change MeasLt Improves'),
    ('lem:reduce', '', 'Balanced reduce_step exists_step core_of_balanced reduce EFX.target4_reduction'),
    ('sec 3', 'four relevant goods, safe sets of two goods', 'ext4 val4 safe_two'),
    ('lem:claims', '(a)', 'claim_low claim_b claim_a claim_K claim_safe'),
    ('lem:claims', '(b)', 'mid_claim mid_key mid_other'),
    ('lem:claims', '(c)', 'claim_hold'),
    ('lem:claims', '(d)', 'claim_pass'),
    ('sec 3', 'values from an ordered type', 'exists_nat_values exists_nat_instance'),
    ('lem:exist', '(a)', 'start_valid'),
    ('lem:exist', '(b)', 'finish_efx'),
    ('lem:kinds', '(a)', 'Valid.not_wanted Valid.two Valid.pair_clean'),
    ('lem:kinds', '(b)', 'Valid.low_leader Valid.leader_frozen'),
    ('lem:kinds', '(c)', 'Valid.kinds Valid.two_goods'),
    ('lem:kinds', '(d)', 'Valid.no_want Leader.claim'),
    ('lem:change', '(E1), (E2)', 'Changes'),
    ('lem:change', '(a)', 'Changes.wanted Changes.low_top'),
    ('lem:change', '(b)', 'Changes.clean'),
    ('lem:change', '(c)', 'Changes.valid'),
    ('sec 5', 'the choice of the state', 'NoOwn NoGain noGain_of_max'),
    ('lem:own', '(a)', 'NoOwn.three'),
    ('lem:own', '(b)', 'NoOwn.key NoOwn.E_disj'),
    ('def:trade', '', 'Receives Trade'),
    ('sec 5', 'a trade from a list of agents', 'ring_exists trade_exists'),
    ('lem:tradevalid', '', 'Trade.changes Trade.valid'),
    ('lem:trade', '', 'Trade.score Trade.kinds'),
    ('sec 5', 'the two consequences', 'Trade.not_middle Trade.full_two'),
    ('def:full', '', 'FullSys'),
    ('sec 6', 'the choice of the state and the full system', 'Final final_exists Final.calm'),
    ('sec 6', 'the set W', 'InW'),
    ('def:load', '', 'Load L5 Lands'),
    ('sec 6', '(H1), (H2), the pile', 'Store pile'),
    ('sec 6', 'walks and gifts', 'Points nx Reach Acyc gift'),
    ('lem:walk', '(a)', 'Load.ring_trade'),
    ('lem:walk', '(b)', 'Load.walk_trade'),
    ('lem:land', '(a)', 'Load.lands_unique Load.lands_out Load.lands_J'),
    ('lem:land', '(b)', 'Load.land_chain'),
    ('lem:land', '(c)', 'Load.land_soft'),
    ('lem:pile', '', 'Loaded.pile_claim'),
    ('lem:first', '', 'full_load Loaded.small_offer Loaded.small_add small_load'),
    ('lem:keep', '', 'Trade.keep'),
    ('lem:spare', '', 'Ready.last_leader Ready.spare'),
    ('lem:key', '', 'Ready.key_good'),
    ('prop:step', '', 'Ready.step'),
    ('prop:step', 'Step 1', 'Offer Ready.offer'),
    ('prop:step', 'Step 2', 'Ready.not_reach'),
    ('prop:step', 'Step 3', 'Before Ready.add_acyc Ready.add_end Ready.before Ready.before_facts Ready.release_L4 Ready.release_L5 Ready.release_load'),
    ('prop:step', 'Step 4', 'Ready.release_store'),
    ('sec 7', 'the proof of Theorem 1.1', 'Ready.all_loaded Final.finish theorem1'),
    ('sec 8', 'the number of improvements', 'Good IsRun improvement_exists nL_lt tot_le keyN_lt rounds_lt runs_exist EFX.target4_rounds'),
    ('sec 8', 'the cost model', 'Timed op Tab tab allT anyT findT sumT loopT tryT orT'),
    ('cor:lean', 'the program', 'solve solveTab solveCore start improve phases tryRings'),
    ('cor:lean', 'correctness', 'pad_ok skip_ok start_ok tryRings_none loadSmall_ok loadBig_ok improve_ok rounds_ok solve_ok'),
    ('cor:lean', 'the number of steps', 'check_steps tryRings_steps improve_steps solve_steps'),
    ('cor:lean', 'the statement', 'EFX.target4_runtime'),
]
# the statements that are proved in the paper and not in Lean
PAPER_ONLY = ['thm:time']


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
    text = re.sub(r'(?<!\\)%.*', '', open(os.path.join(PAPER, 'main.tex'), encoding='utf-8').read()).split('\\appendix')[0]
    where, order, titles, sec, num = {}, [], [], 0, 0      # label -> (what, section)
    for m in TOKEN.finditer(text):
        if m[1]:
            sec, num = sec + 1, 0
            titles.append(m[1])
            where[f'sec {sec}'] = ('Section text', sec)
        else:
            num += 1
            label = m[4] or f'{sec}.{num}'
            if label in number and number[label] != f'{sec}.{num}':
                errors.append(f'{label} has the number {number[label]} in main.aux')
            where[label] = (f'{m[2].capitalize()} {sec}.{num}' + (f' ({m[3]})' if m[3] else ''), sec)
            order.append(label)
    for label in order:
        named = any(n[0] == label for n in NAMES)
        if not named and label not in PAPER_ONLY:
            errors.append(f'{where[label][0]} ({label}) has no Lean name')
        if named and label in PAPER_ONLY:
            errors.append(f'{where[label][0]} ({label}) has a Lean name and is in PAPER_ONLY')
    errors += [f'{label} in PAPER_ONLY is not in the paper' for label in PAPER_ONLY if label not in order]
    for s, title in enumerate(titles, 1):
        entries = []
        for label, what, ns in NAMES:
            if label not in where:
                errors.append(f'{label} is not in the paper')
            elif where[label][1] == s:
                entries.append((where[label][0] + (', ' if what and (what[0] != '(' or label.startswith('sec ')) else ' ' if what else '') + what, ns.split()))
        rows.append(f'\n## {s}. {title}\n\n| Paper | Lean declarations | File in `lean/Lean4k` |\n|---|---|---|')
        rows += [f'| {where[label][0]} | in the paper only | |' for label in PAPER_ONLY if label in where and where[label][1] == s]
        for what, ns in entries:
            fs = []
            for n in ns:
                if n not in names:
                    errors.append(f'{what}: {n} is not a declaration')
                    continue
                used.add(n)
                p = names[n]
                if p not in fs:
                    fs.append(p)
                d = EARLY.get(f'{p}:{n}', EARLY.get(p, DIRS[p.split('/')[0] if '/' in p else '']))
                if 'theorem1' not in ns and not n.startswith('EFX.') and s > 2 and d > s:
                    errors.append(f'{what}: {n} is in {p}, which belongs to a later section')
            rows.append(f'| {what} | {", ".join("`%s`" % n for n in ns)} | {", ".join("`%s`" % p for p in fs)} |')
    text = """# Blueprint

The proof in the paper ([`paper/main.tex`](paper/main.tex)) and in Lean. This list names the Lean declarations of every definition, lemma, proposition,
theorem and corollary of the paper, in the order of the paper. The proofs are the same, step by step. Theorem 8.1, the bound of `O(n⁵ + n³ m)` steps
for Algorithm 1, is proved in the paper only. Corollary 8.2 is proved in Lean. It bounds the steps of a procedure that goes through the phases of
Algorithm 1, tries candidates for the next state and tests each of them from the definitions.
[`lean/DEVIATIONS.md`](lean/DEVIATIONS.md) lists the differences in form and the small facts that were added.

The names are in the namespace `EFX.K4`, `EFX.K4.Core` or `EFX.K4.Run` unless they start with `EFX`. The file is written by `blueprint.py`, which checks that
all other statements of the paper have a name, that all names exist and that no section uses a directory of a later one. It does not check that a statement of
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
