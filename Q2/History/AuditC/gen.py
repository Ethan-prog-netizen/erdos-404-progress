import secrets,sys
for i in range(int(sys.argv[1])):
 p=[1,4,7,0][i%4]
 z=secrets.randbelow(3**36)
 if p==7:
  while z%3==2:z=secrets.randbelow(3**36)
 if p==0:z=3*secrets.randbelow(3**35)
 print(z,p,*[secrets.randbelow(2**27) for j in range(3)])
