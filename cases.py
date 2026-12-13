"""Export raw outputs of the original constructor. No expected values."""
from prescribed import build
import json
for u in range(2,9):
    for w in range(1,9):
        for mask in range(1,2**w):
            Y={i for i in range(w) if mask>>i&1}
            rows,e,H,M,R=build(u,w,Y,(u+w)%3)
            print(json.dumps([u,w,mask,[[str(a),str(m)] for a,m in rows],str(e),list(map(str,H))],separators=(',',':')))
