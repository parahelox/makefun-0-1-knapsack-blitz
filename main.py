import posix

_TM = """
from _bisect import bisect_right as br
from itertools import accumulate
def M(W,uw,uv,ans):
 ps=sorted(((w<<35)+v for w,v in zip(uw,uv)),reverse=True)
 m=len(ps)>>1;lim=((W+1)<<35)-1;vm=(1<<35)-1
 sL=[0];c=0
 for p in ps[:m]:
  c+=p
  if c<=lim:sL+=[x+p for x in sL]
  else:
   k=br(sL,lim-p)
   if k:sL+=[x+p for x in sL[:k]]
  if len(sL)>2:sL.sort()
 sR=[0];c=0
 for p in ps[m:]:
  c+=p
  if c<=lim:sR+=[x+p for x in sR]
  else:
   k=br(sR,lim-p)
   if k:sR+=[x+p for x in sR[:k]]
  if len(sR)>2:sR.sort()
 rv=list(accumulate([x&vm for x in sR],max))
 bv=-1;j=len(sR)-1;rj=rv[j]
 for x in sL:
  lv=x&vm
  if lv>bv:
   bv=lv
   if lv+rj>ans:
    r=lim+lv-x
    if sR[j]>r:
     while sR[j]>r:j-=1
     rj=rv[j]
     if lv+rj<=ans:continue
    ans=lv+rj
 return ans
"""

_T2 = """
_m=None;_o40=0;_e1=None
def _sc(W,uw,uv,sv):
 b=(sv.bit_length()+8)>>3;B=b<<3;m=B-1
 o=int.from_bytes((1).to_bytes(b,'little')*(W+1),'little');g=o<<m;x=0
 for w,v in zip(uw,uv):
  y=(x+v*o)>>(w*B);d=(x|g)-y;h=d&g;x=y+(d&(h-(h>>m)))
 return x&((1<<m)-1)
def _sv(W,uw,uv,sv):
 f=W+1;b=(((W<<1)+2).bit_length()+8)>>3;B=b<<3;m=B-1;t=sv+1
 o=int.from_bytes((1).to_bytes(b,'little')*t,'little');g=o<<m;a=(1<<(t*B))-1;ia=f*o;x=ia-f
 for w,v in zip(uw,uv):
  y=(((x+w*o)<<(v*B))&a)|(ia>>((t-v)*B));d=(x|g)-y;h=d&g;x=x-(d&(h-(h>>m)))
 return (((((ia-o)|g)-x)&g).bit_length()-1)//B
def C(W,swa,sva,b,best,r0,wb0,vb0,tm):
 global _m
 n=len(swa);pvb=sum(sva[:b])
 ms=pvb*wb0+r0*vb0-(best+1)*wb0
 if ms<0:return best
 fv=0;rw=W;cwl=[];cvl=[];aw=cwl.append;av=cvl.append
 for i in range(b):
  wi=swa[i];vi=sva[i]
  if vi*wb0-wi*vb0>ms:rw-=wi;fv+=vi
  else:aw(wi);av(vi)
 for i in range(b,n):
  wi=swa[i]
  if wi<=rw:
   vi=sva[i]
   if wi*vb0-vi*wb0<=ms:aw(wi);av(vi)
 nc=len(cwl)
 if not(nc and rw):return fv if fv>best else best
 csw=sum(cwl);csv=sum(cvl)
 if csw<=rw:
  tot=fv+csv
  return tot if tot>best else best
 cb=best-fv
 if cb<0:cb=0
 if nc<=30 and nc*rw>120000 and nc*csv>120000:
  if _m is None:ns={};exec(tm,ns);_m=ns['M']
  r=fv+_m(rw,cwl,cvl,cb)
  return r if r>best else best
 if nc*rw<=2000000 and (nc*csv>2000000 or rw<=csv):
  r=fv+_sc(rw,cwl,cvl,csv)
  return r if r>best else best
 if nc*csv<=2000000:
  r=fv+_sv(rw,cwl,cvl,csv)
  return r if r>best else best
 if _m is None:ns={};exec(tm,ns);_m=ns['M']
 r=fv+_m(rw,cwl,cvl,cb)
 return r if r>best else best
def H(nums,p,end,N,W,ws,eb,tm,t1=None):
 global _o40,_e1
 if W<=1024 and N>(W<<3):
  hw=W>>1;bs=[[] for _ in range(hw+1)];bl=[0]*(W+1)
  for w,v in zip(ws,nums[p+1:end:2]):
   if w<=hw:
    if v:bs[w].append(v)
   elif w<=W and v>bl[w]:bl[w]=v
  uw=[];uv=[]
  for w in range(1,hw+1):
   bw=bs[w]
   if bw:
    c=W//w
    if len(bw)>c:bw.sort(reverse=True);bw=bw[:c]
    uw.extend([w]*len(bw));uv.extend(bw)
  for w in range(hw+1,W+1):
   if bl[w]:uw.append(w);uv.append(bl[w])
  if not uw:return 0
  if sum(uw)<=W:return sum(uv)
  if W<=64 and len(uw)<=500:
   if not _o40:_o40=int.from_bytes(b'\\x01\\x00\\x00\\x00\\x00'*65,'little')
   o=_o40>>((64-W)*40);g=o<<39;x=0
   for w,v in zip(uw,uv):
    y=(x+v*o)>>(w*40);d=(x|g)-y;h=d&g;x=y+(d&(h-(h>>39)))
   return x&0x7FFFFFFFFF
  if eb is None:
   if _e1 is None:ns={};exec(t1,ns);_e1=ns['E']
   eb=_e1
  return eb([(v/w,w,v) for w,v in zip(uw,uv)],W,C,tm)
 if W<2097152:
  it=[(v/w,w,v) for w,v in zip(ws,nums[p+1:end:2]) if w<=W and v]
  if not it:return 0
  if eb is None:
   if _e1 is None:ns={};exec(t1,ns);_e1=ns['E']
   eb=_e1
  return eb(it,W,C,tm)
 uw=[];uv=[];aw=uw.append;av=uv.append;sw=sv=0
 for w,v in zip(ws,nums[p+1:end:2]):
  if w<=W and v:aw(w);av(v);sw+=w;sv+=v
 if not uw:return 0
 if sw<=W:return sv
 if len(uw)>80:
  vm=max(uv)
  if vm<=32:
   vb=[[] for _ in range(vm+1)]
   for w,v in zip(uw,uv):vb[v].append(w)
   uw=[];uv=[];sw=sv=0
   for v in range(1,vm+1):
    bv=vb[v]
    if bv:
     bv.sort();ac=0
     for w in bv:
      ac+=w
      if ac<=W:uw.append(w);uv.append(v);sw+=w;sv+=v
      else:break
   if sw<=W:return sv
 if eb is None:
  if _e1 is None:ns={};exec(t1,ns);_e1=ns['E']
  eb=_e1
 return eb([(((v<<120)//w),w,v) for w,v in zip(uw,uv)],W,C,tm)
"""

_T1 = """
_c2=None
def E(it,W,cf,tm,t2=None):
 global _c2
 n=len(it)
 if n<=9:
  s=[(0,0)]
  for _,w,v in it:s+=[(xw+w,xv+v) for xw,xv in s if xw+w<=W]
  return max(v for _,v in s)
 it.sort(reverse=True)
 swa=[0]*n;sva=[0]*n;pw=[0]*(n+1);pv=[0]*(n+1);cw=cv=0
 for i,(_,w,v) in enumerate(it):
  swa[i]=w;sva[i]=v;cw+=w;cv+=v;pw[i+1]=cw;pv[i+1]=cv
 if cw<=W:return cv
 n1=n+1;lo=0;hi=n1
 while lo<hi:
  md=(lo+hi)>>1
  if W<pw[md]:hi=md
  else:lo=md+1
 b=lo-1;best=pv[b];r0=W-pw[b]
 for i in range(b+1,n):
  if swa[i]<=r0:best+=sva[i];break
 if b and r0+swa[b-1]>=swa[b]:
  c=pv[b]-sva[b-1]+sva[b]
  if c>best:best=c
 wb0=swa[b];vb0=sva[b];wp=swa[b-1];vp=sva[b-1]
 if not(b+1<n and r0*sva[b+1]>=(best-pv[b]+1)*swa[b+1]) and (wb0-r0)*vp>(pv[b]+vb0-best-1)*wp:return best
 lim=220 if n<=30 else 140;nd=0;ab=False
 def dfs(i,rem,cv):
  nonlocal best,nd,ab
  pwi=pw[i];tg=pwi+rem;lo=i+1;hi=n1
  while lo<hi:
   md=(lo+hi)>>1
   if tg<pw[md]:hi=md
   else:lo=md+1
  k=lo-1
  if k==n:
   nv=cv+pv[n]-pv[i]
   if nv>best:best=nv
   return
  pvi=pv[i];sh=cv+pv[k]-pvi;r=rem-(pw[k]-pwi)
  if sh>best:best=sh
  if k+1<n and swa[k+1]<=r and sh+sva[k+1]>best:best=sh+sva[k+1]
  ue=k+1<n and r*sva[k+1]>=(best-sh+1)*swa[k+1]
  if not ue and not(k>i and (swa[k]-r)*sva[k-1]<=(sh+sva[k]-best-1)*swa[k-1]):return
  nd+=1
  if nd>lim:ab=True;return
  if ue:
   dfs(k+1,r,sh)
   if ab:return
  for j in range(k-1,i-1,-1):
   nr=rem-(pw[j]-pwi);ncv=cv+(pv[j]-pvi)
   if nr*sva[j+1]>=(best-ncv+1)*swa[j+1]:
    dfs(j+1,nr,ncv)
    if ab:return
 dfs(0,W,0)
 if not ab:return best
 if cf is None:
  if _c2 is None:ns={};exec(t2,ns);_c2=ns['C']
  cf=_c2
 return cf(W,swa,sva,b,best,r0,wb0,vb0,tm)
"""


def run():
    for fn in posix.listdir('/input'):
        if fn[-3:] == '.in':
            break
    fd = posix.open('/input/' + fn, 0)
    b = posix.read(fd, 65536)
    c = posix.read(fd, 65536)
    if c:
        ch = [b, c]
        while c := posix.read(fd, 65536):
            ch.append(c)
        b = b''.join(ch)
    posix.close(fd)

    nums = list(map(int, b.split()))
    T = nums[0]
    i = 1
    ans = ['0'] * T
    o16 = 0
    c16 = None
    se = None
    sh = None

    for t in range(T):
        N = nums[i]
        W = nums[i + 1]
        p = i + 2
        i = p + (N << 1)
        if not (N and W):
            continue
        if N <= 16 and W <= 64:
            if not o16:
                o16 = int.from_bytes(b'\x01\x00' * 65, 'little')
                c16 = [None] * 65
            pair = c16[W]
            if pair is None:
                ones = o16 >> ((64 - W) << 4)
                gd = ones << 15
                c16[W] = (ones, gd)
            else:
                ones, gd = pair
            x = 0
            k = p
            while k < i:
                w = nums[k]
                if w <= W:
                    v = nums[k + 1]
                    if v:
                        if v >= 2048:
                            x = -1
                            break
                        y = (x + v * ones) >> (w << 4)
                        d = (x | gd) - y
                        g = d & gd
                        x = y + (d & (g - (g >> 15)))
                k += 2
            if x >= 0:
                ans[t] = str(x & 0x7FFF)
                continue

        if N <= 9:
            s = [(0, 0)]
            k = p
            while k < i:
                w = nums[k]
                if w <= W:
                    v = nums[k + 1]
                    if v:
                        s += [(xw + w, xv + v) for xw, xv in s if xw + w <= W]
                k += 2
            ans[t] = str(max(v for _, v in s))
            continue

        ws = nums[p:i:2]
        if sum(ws) <= W:
            ans[t] = str(sum(nums[p + 1:i:2]))
            continue

        if N >= 4096 and W > 1024:
            sw = sv = 0
            over = False
            for off in range(p, i, 2):
                w = nums[off]
                if w <= W:
                    sw += w
                    if sw > W:
                        over = True
                        break
                    sv += nums[off + 1]
            if not over:
                ans[t] = str(sv)
                continue

        if N <= 256 and W < 2097152 and N <= (W << 3):
            it = [(v / w, w, v) for w, v in zip(ws, nums[p + 1:i:2]) if w <= W and v]
            if not it:
                continue
            if se is None:
                ns = {}
                exec(_T1, ns)
                se = ns['E']
            ans[t] = str(se(it, W, None, _TM, _T2))
            continue

        if sh is None:
            ns = {}
            exec(_T2, ns)
            sh = ns['H']
        ans[t] = str(sh(nums, p, i, N, W, ws, se, _TM, _T1))

    ob = ('\n'.join(ans) + '\n').encode()
    posix.umask(0)
    ofd = posix.open('/output/' + fn[:-3] + '.out', 577, 420)
    mv = memoryview(ob)
    tot = len(ob)
    off = 0
    wr = posix.write
    while off < tot:
        off += wr(ofd, mv[off:])
    posix.close(ofd)
    posix._exit(0)


run()
