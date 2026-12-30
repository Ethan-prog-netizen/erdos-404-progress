import numpy as np,sys
x=np.loadtxt(sys.argv[1],dtype=int)
for p in [0,1,4,7]:
 a=x[x[:,1]==p,2]
 if len(a):print(p,len(a),np.percentile(a,[0,5,10,25,50,75,90,95,100]),np.mean(np.log(np.maximum(6,a))))
