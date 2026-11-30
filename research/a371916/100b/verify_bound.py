"""Verify the exact sampled ledger and its final landmark using an independent replay."""
from pathlib import Path
import argparse, hashlib, json, struct, subprocess
here=Path(__file__).resolve().parent
p=argparse.ArgumentParser()
p.add_argument('ledger',type=Path)
p.add_argument('replay',type=Path)
args=p.parse_args()
r=json.loads((here/'record.json').read_text())
fmt=struct.Struct('<9Q')
with args.ledger.open('rb') as f:data=f.read(fmt.size*r['records'])
assert hashlib.sha256(data).hexdigest()==r['sample_ledger_sha256']
seen=set(); index=-1
for raw in fmt.iter_unpack(data):
    assert index<raw[0]<=r['checkpoint'];index=raw[0]
    state=tuple(raw[i]+(raw[i+1]<<64) for i in (1,3,5,7))
    a=state[0]&((1<<64)-1)
    assert ((((a<<9)|(a>>55))^state[3])&((1<<21)-1))==0x10bd7
    assert state not in seen
    seen.add(state)
assert len(seen)==r['records'] and index==r['index'] and list(state)==r['state']
steps=r['index']-r['previous_checkpoint']
command=[str(args.replay.resolve()),str(steps),*map(str,r['previous_state'])]
fresh=list(map(int,subprocess.check_output(command,text=True).split()))
assert fresh==r['state']
final=list(map(int,subprocess.check_output([str(args.replay.resolve()),str(r['checkpoint']-r['index']),*map(str,fresh)],text=True).split()))
assert final==r['checkpoint_state']
print(f"Checked {len(seen):,} distinct full sampled states through index {index:,}.")
print(f"Independent decimal replay agrees on both endpoints, starting at {r['previous_checkpoint']:,}.")
