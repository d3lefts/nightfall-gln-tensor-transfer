#!/usr/bin/env python3
"""Materialize the exact public upstream import cone from a local GLN checkout."""
import argparse, hashlib, json, pathlib, subprocess, tempfile, shutil
p=argparse.ArgumentParser()
p.add_argument('checkout', type=pathlib.Path, help='A local GLN Git repository containing the pinned commit')
a=p.parse_args()
root=pathlib.Path(__file__).resolve().parent
m=json.loads((root/'SOURCE_PINS.json').read_text())
dest=root/'source'
assert not dest.exists(), 'source/ already exists'
with tempfile.TemporaryDirectory(dir=root) as tmp:
 t=pathlib.Path(tmp)
 for f in m['files']:
  b=subprocess.check_output(['git','-C',str(a.checkout.resolve()),'show',m['gln_commit']+':'+f['path']])
  assert hashlib.sha256(b).hexdigest()==f['sha256'],f['path']
  assert hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==f['git_blob'],f['path']
  n=t/f['path'];n.parent.mkdir(parents=True,exist_ok=True);n.write_bytes(b)
 shutil.copytree(t,dest)
print(f"Verified and materialized {len(m['files'])} original public source files at {m['gln_commit']}")
