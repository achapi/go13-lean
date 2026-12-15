from pathlib import Path
import sys
for k in map(int,sys.argv[1:]):
 with open('cnf/%d.cnf'%k) as cnf: count=int(next(cnf).split()[-1])
 ids={i:i for i in range(1,count+1)}
 with open('%d.lrat'%k) as src,open('proof%d.txt'%k,'w') as out:
  for line in src:
   a=line.split()
   if a[1]=='d':
    print(count,'d',' '.join(str(ids[int(x)]) for x in a[2:-1]),0,file=out)
   else:
    count+=1
    ids[int(a[0])]=count
    i=a.index('0')
    print(count,' '.join(a[1:i+1]),' '.join(str(ids[int(x)]) for x in a[i+1:-1]),0,file=out)