import argparse, pathlib, hashlib, json, shutil
p=argparse.ArgumentParser()
p.add_argument('mode',choices=('baseline','patched'))
p.add_argument('dest')
a=p.parse_args()
root=pathlib.Path(__file__).resolve().parent
dest=pathlib.Path(a.dest)
assert not dest.exists(), 'Use a new directory'
M=json.loads((root/'SOURCE_PINS.json').read_text())
for f in M['files']:
 b=(root/'source'/f['path']).read_bytes()
 assert hashlib.sha256(b).hexdigest()==f['sha256']
 assert hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==f['git_blob']
shutil.copytree(root/'source',dest)
if a.mode=='patched':shutil.copytree(root/'patch',dest,dirs_exist_ok=True)
for f in ('lean-toolchain','lake-manifest.json','NativeAudit.lean'):
 shutil.copy2(root/f,dest/f)
shutil.copy2(root/f'lakefile.{a.mode}.toml',dest/'lakefile.toml')
if a.mode=='patched':shutil.copy2(root/'NativeNewAudit.lean',dest/'NativeNewAudit.lean')
print(a.mode,'materialized',dest)
