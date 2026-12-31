#!/usr/bin/env python3
from pathlib import Path
import sys
base,patched=map(Path,sys.argv[1:3])
assert (base/'native-endpoints.log').read_bytes()==(patched/'native-endpoints.log').read_bytes()
for p,n in [(base/'native-endpoints.log',6),(patched/'native-endpoints.log',6),(patched/'new-endpoints.log',2)]:
 lines=[s for s in p.read_text().splitlines() if 'depends on axioms:' in s]
 assert len(lines)==n,(p,len(lines))
 for line in lines:
  assert set(a.strip().split('.{')[0] for a in line.split('depends on axioms:',1)[1].strip(' []').split(',') if a.strip()) <= {'propext','Classical.choice','Quot.sound'},line
print('Six original endpoint printouts byte-identical; eight distinct endpoint axiom sets standard only.')
