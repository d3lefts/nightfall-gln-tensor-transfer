import json,re
from pathlib import Path
root=Path(__file__).resolve().parent.parent
c=json.loads((root/'comparator.json').read_text())
files=list(root.glob('*.lean'))
assert len(files)==13
for p in files:
    s=p.read_text()
    assert s.startswith('module\n'),p
    assert len(s.splitlines())<=10000,p
    if p.name!='Challenge.lean':
        assert not re.search(r'\b(sorry|admit|axiom)\b',s),p
ch=(root/'Challenge.lean').read_text()
assert len(ch.splitlines())<=1000 and len(ch.encode())<=102400
assert ch.count(':= by sorry')==len(c['theorem_names'])==11
assert len(c['definition_names'])==11
assert all(x.startswith('Mathlib.') for x in re.findall(r'^public import (.*)$',ch,re.M))
assert 'import Challenge' not in (root/'Solution.lean').read_text()
print('PASS: 13 module headers, 11 challenge holes, 11 named definitions, no solution holes; Challenge size',len(ch.splitlines()),len(ch.encode()))
