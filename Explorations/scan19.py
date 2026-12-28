from allj import hits
for p in [19]:
 for side in [range(9),range(9,p)]:
  a=[hits(p,3,m,3,side) for m in range(1,p*p+1)]
  print(p,side,max(a),sum(a),flush=True)
