import posix

_R = """
_o = 0
def _sc(W, uw, uv, sv):
 b = (sv.bit_length() + 8) >> 3
 B = b << 3
 m = B - 1
 o = int.from_bytes((1).to_bytes(b, 'little') * (W + 1), 'little')
 g = o << m
 x = 0
 for w, v in zip(uw, uv):
  y = (x + v * o) >> (w * B)
  d = (x | g) - y
  h = d & g
  x = y + (d & (h - (h >> m)))
 return x & ((1 << m) - 1)

def _sv(W, uw, uv, sv):
 f = W + 1
 b = (((W << 1) + 2).bit_length() + 8) >> 3
 B = b << 3
 m = B - 1
 t = sv + 1
 o = int.from_bytes((1).to_bytes(b, 'little') * t, 'little')
 g = o << m
 a = (1 << (t * B)) - 1
 ia = f * o
 x = ia - f
 for w, v in zip(uw, uv):
  y = (((x + w * o) << (v * B)) & a) | (ia >> ((t - v) * B))
  d = (x | g) - y
  h = d & g
  x = x - (d & (h - (h >> m)))
 return (((((ia - o) | g) - x) & g).bit_length() - 1) // B

def _mt(W, uw, uv, ans):
 from _bisect import bisect_right as br
 from itertools import accumulate
 ps = sorted(((w << 35) + v for w, v in zip(uw, uv)), reverse=True)
 m = len(ps) >> 1
 lim = ((W + 1) << 35) - 1
 vm = (1 << 35) - 1
 sL = [0]
 c = 0
 for p in ps[:m]:
  c += p
  if c <= lim:
   sL += [x + p for x in sL]
  else:
   k = br(sL, lim - p)
   if k:
    sL += [x + p for x in sL[:k]]
  if len(sL) > 2:
   sL.sort()
 sR = [0]
 c = 0
 for p in ps[m:]:
  c += p
  if c <= lim:
   sR += [x + p for x in sR]
  else:
   k = br(sR, lim - p)
   if k:
    sR += [x + p for x in sR[:k]]
  if len(sR) > 2:
   sR.sort()
 rv = list(accumulate([x & vm for x in sR], max))
 bv = -1
 j = len(sR) - 1
 rj = rv[j]
 for x in sL:
  lv = x & vm
  if lv > bv:
   bv = lv
   if lv + rj > ans:
    r = lim + lv - x
    if sR[j] > r:
     while sR[j] > r:
      j -= 1
     rj = rv[j]
     if lv + rj <= ans:
      continue
    ans = lv + rj
 return ans

def S(rw, cwl, cvl, csv, fv, cb, best):
 nc = len(cwl)
 if nc <= 30 and nc * rw > 120000 and nc * csv > 120000:
  r = fv + _mt(rw, cwl, cvl, cb)
 elif nc * rw <= 2000000 and (nc * csv > 2000000 or rw <= csv):
  r = fv + _sc(rw, cwl, cvl, csv)
 elif nc * csv <= 2000000:
  r = fv + _sv(rw, cwl, cvl, csv)
 else:
  r = fv + _mt(rw, cwl, cvl, cb)
 return r if r > best else best

def H(nums, p, end, N, W, ws, E):
 global _o
 if W <= 1024 and N > (W << 3):
  hw = W >> 1
  bs = [[] for _ in range(hw + 1)]
  bl = [0] * (W + 1)
  for w, v in zip(ws, nums[p + 1:end:2]):
   if w <= hw:
    if v:
     bs[w].append(v)
   elif w <= W and v > bl[w]:
    bl[w] = v
  uw = []
  uv = []
  for w in range(1, hw + 1):
   bw = bs[w]
   if bw:
    c = W // w
    if len(bw) > c:
     bw.sort(reverse=True)
     bw = bw[:c]
    uw.extend([w] * len(bw))
    uv.extend(bw)
  for w in range(hw + 1, W + 1):
   if bl[w]:
    uw.append(w)
    uv.append(bl[w])
  if not uw:
   return 0
  if sum(uw) <= W:
   return sum(uv)
  if W <= 64 and len(uw) <= 500:
   if not _o:
    _o = int.from_bytes(b'\\x01\\x00\\x00\\x00\\x00' * 65, 'little')
   o = _o >> ((64 - W) * 40)
   g = o << 39
   x = 0
   for w, v in zip(uw, uv):
    y = (x + v * o) >> (w * 40)
    d = (x | g) - y
    h = d & g
    x = y + (d & (h - (h >> 39)))
   return x & 0x7FFFFFFFFF
  return E([(v / w, w, v) for w, v in zip(uw, uv)], W)
 uw = []
 uv = []
 aw = uw.append
 av = uv.append
 sw = sv = 0
 for w, v in zip(ws, nums[p + 1:end:2]):
  if w <= W and v:
   aw(w)
   av(v)
   sw += w
   sv += v
 if not uw:
  return 0
 if sw <= W:
  return sv
 if len(uw) > 80:
  vm = max(uv)
  if vm <= 32:
   vb = [[] for _ in range(vm + 1)]
   for w, v in zip(uw, uv):
    vb[v].append(w)
   uw = []
   uv = []
   sw = sv = 0
   for v in range(1, vm + 1):
    bv = vb[v]
    if bv:
     bv.sort()
     ac = 0
     for w in bv:
      ac += w
      if ac <= W:
       uw.append(w)
       uv.append(v)
       sw += w
       sv += v
      else:
       break
   if sw <= W:
    return sv
 return E([(((v << 120) // w), w, v) for w, v in zip(uw, uv)], W)
"""

_P = """
_s = _h = None
def E(it, W):
 global _s
 n = len(it)
 if n <= 9:
  s = [(0, 0)]
  for _, w, v in it:
   s += [(xw + w, xv + v) for xw, xv in s if xw + w <= W]
  return max(v for _, v in s)
 it.sort(reverse=True)
 swa = [0] * n
 sva = [0] * n
 cw = cv = 0
 b = -1
 for i, (_, w, v) in enumerate(it):
  swa[i] = w
  sva[i] = v
  if b < 0 and cw + w > W:
   b = i
   pvb = cv
   r0 = W - cw
  cw += w
  cv += v
 if b < 0:
  return cv
 best = pvb
 for i in range(b + 1, n):
  if swa[i] <= r0:
   best += sva[i]
   break
 if b and r0 + swa[b - 1] >= swa[b]:
  c = pvb - sva[b - 1] + sva[b]
  if c > best:
   best = c
 wb0 = swa[b]
 vb0 = sva[b]
 wp = swa[b - 1]
 vp = sva[b - 1]
 if not (b + 1 < n and r0 * sva[b + 1] >= (best - pvb + 1) * swa[b + 1]) and (wb0 - r0) * vp > (pvb + vb0 - best - 1) * wp:
  return best
 ms = pvb * wb0 + r0 * vb0 - (best + 1) * wb0
 if ms < 0:
  return best
 fv = 0
 rw = W
 cwl = []
 cvl = []
 aw = cwl.append
 av = cvl.append
 for i in range(b):
  wi = swa[i]
  vi = sva[i]
  if vi * wb0 - wi * vb0 > ms:
   rw -= wi
   fv += vi
  else:
   aw(wi)
   av(vi)
 for i in range(b, n):
  wi = swa[i]
  if wi <= rw:
   vi = sva[i]
   if wi * vb0 - vi * wb0 <= ms:
    aw(wi)
    av(vi)
 nc = len(cwl)
 if not (nc and rw):
  return fv if fv > best else best
 csw = sum(cwl)
 csv = sum(cvl)
 if csw <= rw:
  tot = fv + csv
  return tot if tot > best else best
 cb = best - fv
 if cb < 0:
  cb = 0
 if nc <= 9:
  s = [(0, 0)]
  for w, v in zip(cwl, cvl):
   s += [(xw + w, xv + v) for xw, xv in s if xw + w <= rw]
  r = fv + max(v for _, v in s)
  return r if r > best else best
 pw = [0] * (nc + 1)
 pv = [0] * (nc + 1)
 xw = xv = 0
 for i in range(nc):
  xw += cwl[i]
  xv += cvl[i]
  pw[i + 1] = xw
  pv[i + 1] = xv
 nc1 = nc + 1
 lim = 240 if nc <= 34 else 160
 nd = 0
 ab = False
 def dfs(i, rem, cv2):
  nonlocal cb, nd, ab
  pwi = pw[i]
  tg = pwi + rem
  lo = i + 1
  hi = nc1
  while lo < hi:
   md = (lo + hi) >> 1
   if tg < pw[md]:
    hi = md
   else:
    lo = md + 1
  k = lo - 1
  if k == nc:
   nv = cv2 + pv[nc] - pv[i]
   if nv > cb:
    cb = nv
   return
  pvi = pv[i]
  sh = cv2 + pv[k] - pvi
  r = rem - (pw[k] - pwi)
  if sh > cb:
   cb = sh
  if k + 1 < nc and cwl[k + 1] <= r and sh + cvl[k + 1] > cb:
   cb = sh + cvl[k + 1]
  ue = k + 1 < nc and r * cvl[k + 1] >= (cb - sh + 1) * cwl[k + 1]
  if not ue and not (k > i and (cwl[k] - r) * cvl[k - 1] <= (sh + cvl[k] - cb - 1) * cwl[k - 1]):
   return
  nd += 1
  if nd > lim:
   ab = True
   return
  if ue:
   dfs(k + 1, r, sh)
   if ab:
    return
  for j in range(k - 1, i - 1, -1):
   nr = rem - (pw[j] - pwi)
   ncv = cv2 + (pv[j] - pvi)
   if nr * cvl[j + 1] >= (cb - ncv + 1) * cwl[j + 1]:
    dfs(j + 1, nr, ncv)
    if ab:
     return
 dfs(0, rw, 0)
 if not ab:
  r = fv + cb
  return r if r > best else best
 if _s is None:
  ns = {}
  exec(_R, ns)
  _s = ns['S']
 return _s(rw, cwl, cvl, csv, fv, cb, best)

def G(nums, T, t0=0, i=1, ans=None):
 global _h
 if ans is None:
  ans = ['0'] * T
 o16 = 0
 c16 = None
 for t in range(t0, T):
  N = nums[i]
  W = nums[i + 1]
  p = i + 2
  i = p + (N << 1)
  if not (N and W):
   continue
  if N <= 16 and W <= 64:
   if not o16:
    o16 = int.from_bytes(b'\\x01\\x00' * 65, 'little')
    c16 = [None] * 65
   pr = c16[W]
   if pr is None:
    ones = o16 >> ((64 - W) << 4)
    gd = ones << 15
    c16[W] = (ones, gd)
   else:
    ones, gd = pr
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
   for w, v in zip(nums[p:i:2], nums[p + 1:i:2]):
    if w <= W and v:
     s += [(xw + w, xv + v) for xw, xv in s if xw + w <= W]
   ans[t] = str(max(v for _, v in s))
   continue
  ws = nums[p:i:2]
  if sum(ws) <= W:
   ans[t] = str(sum(nums[p + 1:i:2]))
   continue
  if N >= 4096 and W > 1024:
   sw = sv = 0
   ov = False
   for o in range(p, i, 2):
    w = nums[o]
    if w <= W:
     sw += w
     if sw > W:
      ov = True
      break
     sv += nums[o + 1]
   if not ov:
    ans[t] = str(sv)
    continue
  if W < 2097152 and (W > 1024 or N <= (W << 3)):
   it = [(v / w, w, v) for w, v in zip(ws, nums[p + 1:i:2]) if w <= W and v]
   if it:
    ans[t] = str(E(it, W))
   continue
  if _h is None:
   ns = {}
   exec(_R, ns)
   _h = ns['H']
  ans[t] = str(_h(nums, p, i, N, W, ws, E))
 return ans
"""

for fn in posix.listdir('/input'):
 if fn[-3:] == '.in':
  break
fd = posix.open('/input/' + fn, 0)
sz = posix.fstat(fd).st_size
if sz:
 b = posix.read(fd, sz if sz < 65536 else 65536)
 if len(b) < sz:
  ch = [b]
  rm = sz - len(b)
  while rm > 0 and (c := posix.read(fd, rm if rm < 65536 else 65536)):
   ch.append(c)
   rm -= len(c)
  b = b''.join(ch)
else:
 ch = []
 while c := posix.read(fd, 65536):
  ch.append(c)
 b = b''.join(ch)
posix.close(fd)

nums = list(map(int, b.split()))
T = nums[0]
if len(b) <= 512 and T <= 16:
 i = 1
 ans = ['0'] * T
 for t in range(T):
  N = nums[i]
  W = nums[i + 1]
  p = i + 2
  if N > 9:
   ns = {'_R': _R}
   exec(_P, ns)
   ans = ns['G'](nums, T, t, i, ans)
   break
  i = p + (N << 1)
  if N and W:
   s = [(0, 0)]
   for o in range(p, i, 2):
    w = nums[o]
    if w <= W:
     v = nums[o + 1]
     if v:
      s += [(xw + w, xv + v) for xw, xv in s if xw + w <= W]
   ans[t] = str(max(v for _, v in s))
else:
 ns = {'_R': _R}
 exec(_P, ns)
 ans = ns['G'](nums, T)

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
