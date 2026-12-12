from array import array
import sys,struct
db={}
for l in open('blocks.txt'):
 i,r,*a=map(int,l.split());db[i,r]=a
def parse(w):return w[5:74]+sum([db[i,w[5-i]] for i in range(1,5)],[])
def save(a):
 b=array('H',a)
 if sys.byteorder!='little':b.byteswap()
 out.write(b.tobytes())
with open('cert.bin','wb') as out:
 for n,line in enumerate(open('seeds.txt'),8):
  v=list(map(int,line.split()));assert len(v)==n;save(v)
 tail=[]
 for line in open('steps.txt'):
  w=list(map(int,line.split()));n=w[0]
  if n>=6000:break
  if n==600:tail=w[74:]
  else:
   for p in w[74:]:tail[p:]=tail[p:][::-1]
   tail.append(n)
  a=parse(w)+tail;assert len(a)==n;save(a)
 for m,line in enumerate(open('finish.txt'),6000):
  w=list(map(int,line.split()));assert m==w[0]
  v=parse(w)+w[74:];assert len(v)==m-1470;save(v)
if m != 12719: raise ValueError(m)
