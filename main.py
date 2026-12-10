import posix

_R = """
def _sc(W, uw, uv, sv, ub):
 mv = ub + max(uv)
 if sv < mv:
  mv = sv
 b = (mv.bit_length() + 8) >> 3
 B = b << 3
 m = B - 1
 o = int.from_bytes((1).to_bytes(b, 'little') * (W + 1), 'little')
 g, x = o << m, 0
 for w, v in zip(uw, uv):
  y = (x + v * o) >> (w * B)
  d = (x | g) - y
  h = d & g
  x = y + (d & (h - (h >> m)))
 return x & ((1 << m) - 1)

def _sv(W, uw, uv, ub):
 f, t = W + 1, ub + 1
 b = (((W << 1) + 2).bit_length() + 8) >> 3
 B = b << 3
 m = B - 1
 o = int.from_bytes((1).to_bytes(b, 'little') * t, 'little')
 g, a, ia = o << m, (1 << (t * B)) - 1, f * o
 x = ia - f
 for w, v in zip(uw, uv):
  if v < t:
   y = (((x + w * o) << (v * B)) & a) | (ia >> ((t - v) * B))
   d = (x | g) - y
   h = d & g
   x = x - (d & (h - (h >> m)))
 return (((((ia - o) | g) - x) & g).bit_length() - 1) // B

def _mt(W, uw, uv, ans):
 from _bisect import bisect_right as br
 from itertools import accumulate
 ps = sorted(((w << 35) + v for w, v in zip(uw, uv)), reverse=True)
 m, w1, vm = len(ps) >> 1, (W + 1) << 35, (1 << 35) - 1
 lim, hs = w1 - 1, []
 for arr in (ps[:m], ps[m:]):
  s, c = [0], 0
  for p in arr:
   c += p
   if c <= lim:
    s += [x + p for x in s]
   else:
    k = br(s, lim - p)
    if k:
     s += [x + p for x in s[:k]]
   if len(s) > 2:
    s.sort()
  hs.append(s)
 sL, sR = hs
 if len(sL) > len(sR):
  sL, sR = sR, sL
 rv = list(accumulate([x & vm for x in sR], max))
 bv, j = -1, len(sR) - 1
 sj, rj = sR[j], rv[j]
 for x in sL:
  lv = x & vm
  if lv > bv:
   bv = lv
   if lv + rj > ans:
    r = w1 - x
    if sj >= r:
     j -= 1
     while sR[j] >= r:
      j -= 1
     sj, rj = sR[j], rv[j]
     if lv + rj <= ans:
      continue
    ans = lv + rj
 return ans

def S(rw, cwl, cvl, csv, fv, cb, best, ub):
 nc = len(cwl)
 if (nc <= 30 and nc * rw > 120000 and nc * csv > 120000) or (nc * rw > 2000000 and nc * csv > 2000000):
  r = fv + _mt(rw, cwl, cvl, cb)
 elif nc * rw <= 2000000 and (nc * csv > 2000000 or rw <= csv):
  r = fv + _sc(rw, cwl, cvl, csv, ub)
 else:
  r = fv + _sv(rw, cwl, cvl, ub)
 return r if r > best else best

def H(nums, p, end, W, ws, E):
 uw, uv = [], []
 aw, av = uw.append, uv.append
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
   uw, uv = [], []
   sw = sv = 0
   for v in range(1, vm + 1):
    if vb[v]:
     ac = 0
     for w in sorted(vb[v]):
      ac += w
      if ac > W:
       break
      uw.append(w)
      uv.append(v)
      sw += w
      sv += v
   if sw <= W:
    return sv
 return E([(((v << 120) // w), w, v) for w, v in zip(uw, uv)], W)
"""

_P = """
_E = '''
_s = _h = _d = None

def E(it, W):
 global _s
 n = len(it)
 if n <= 9:
  s = [(0, 0)]
  for _, w, v in it:
   s += [(xw + w, xv + v) for xw, xv in s if xw + w <= W]
  return max(v for _, v in s)
 it.sort(reverse=True)
 cw = cv = 0
 b = -1
 for k, (_, w, v) in enumerate(it):
  if cw + w > W:
   b, wb0, vb0 = k, w, v
   break
  cw += w
  cv += v
 if b < 0:
  return cv
 pvb, r0 = cv, W - cw
 best = pvb
 for k in range(b + 1, n):
  _, wk, vk = it[k]
  if wk <= r0:
   best += vk
   break
 _, wp, vp = it[b - 1]
 if r0 + wp >= wb0:
  c = pvb - vp + vb0
  if c > best:
   best = c
 ub1 = b + 1 < n and r0 * it[b + 1][2] >= (best - pvb + 1) * it[b + 1][1]
 if not ub1 and (wb0 - r0) * vp > (pvb + vb0 - best - 1) * wp:
  return best
 lp_num = pvb * wb0 + r0 * vb0
 ms = lp_num - (best + 1) * wb0
 if ms < 0:
  return best
 fv, rw = 0, W
 cwl, cvl = [], []
 aw, av = cwl.append, cvl.append
 for k in range(b):
  _, wi, vi = it[k]
  if vi * wb0 - wi * vb0 > ms:
   rw -= wi
   fv += vi
  else:
   aw(wi)
   av(vi)
 for k in range(b, n):
  _, wi, vi = it[k]
  if wi <= rw and wi * vb0 - vi * wb0 <= ms:
   aw(wi)
   av(vi)
 nc = len(cwl)
 if not (nc and rw):
  return fv if fv > best else best
 csv = sum(cvl)
 if sum(cwl) <= rw:
  tot = fv + csv
  return tot if tot > best else best
 if nc <= 9:
  r = fv + E([(0, w, v) for w, v in zip(cwl, cvl)], rw)
  return r if r > best else best
 cb = best - fv
 if cb < 0:
  cb = 0
 pw = [0] * (nc + 1)
 pv = [0] * (nc + 1)
 xw = xv = 0
 for j in range(nc):
  xw += cwl[j]
  xv += cvl[j]
  pw[j + 1] = xw
  pv[j + 1] = xv
 nc1 = nc + 1
 lim = 240 if nc <= 40 else (96 if nc <= 60 else 24)
 nd, ab = 0, False
 def dfs(idx, rem, cv2):
  nonlocal cb, nd, ab
  pwi = pw[idx]
  tg = pwi + rem
  lo, hi = idx + 1, nc1
  while lo < hi:
   md = (lo + hi) >> 1
   if tg < pw[md]:
    hi = md
   else:
    lo = md + 1
  k = lo - 1
  if k == nc:
   nv = cv2 + pv[nc] - pv[idx]
   if nv > cb:
    cb = nv
   return
  pvi = pv[idx]
  sh = cv2 + pv[k] - pvi
  r = rem - (pw[k] - pwi)
  if sh > cb:
   cb = sh
  if k + 1 < nc and cwl[k + 1] <= r and sh + cvl[k + 1] > cb:
   cb = sh + cvl[k + 1]
  ue = k + 1 < nc and r * cvl[k + 1] >= (cb - sh + 1) * cwl[k + 1]
  if not ue and not (k > idx and (cwl[k] - r) * cvl[k - 1] <= (sh + cvl[k] - cb - 1) * cwl[k - 1]):
   return
  nd += 1
  if nd > lim:
   ab = True
   return
  if ue:
   dfs(k + 1, r, sh)
   if ab:
    return
  for j in range(k - 1, idx - 1, -1):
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
 ub = lp_num // wb0 - fv
 return _s(rw, cwl, cvl, csv, fv, cb, best, ub if ub < csv else csv)

def P(nums, T, t0=0, i=1, ans=None):
 global _h, _d
 if ans is None:
  ans = ['0'] * T
 for t in range(t0, T):
  N, W = nums[i], nums[i + 1]
  if not (N and W):
   i += 2 + (N << 1)
   continue
  if N >= 4096 or (W <= 1024 and N > (W << 3)):
   if _d is None:
    ns = {'_R': _R, '_E': ''}
    exec(_D, ns)
    _d = ns['D']
   return _d(nums, T, t, i, ans, E)
  p = i + 2
  i = p + (N << 1)
  ws = nums[p:i:2]
  if N <= W and sum(ws) <= W:
   ans[t] = str(sum(nums[p + 1:i:2]))
   continue
  if W < 2097152:
   it = [(v / w, w, v) for w, v in zip(ws, nums[p + 1:i:2]) if w <= W and v]
   if it:
    ans[t] = str(E(it, W))
  elif N <= 30:
   it = [(((v << 120) // w), w, v) for w, v in zip(ws, nums[p + 1:i:2]) if w <= W and v]
   if it:
    ans[t] = str(E(it, W))
  else:
   if _h is None:
    ns = {}
    exec(_R, ns)
    _h = ns['H']
   ans[t] = str(_h(nums, p, i, W, ws, E))
 return ans
'''

_D = '''
_h = _ef = _cp = None
_o40 = 0

def D(nums, T, t0=0, i=1, ans=None, ef=None):
 global _h, _ef, _o40, _cp
 if ef is not None:
  _ef = ef
 if ans is None:
  ans = ['0'] * T
 o16, c16 = 0, None
 for t in range(t0, T):
  N, W = nums[i], nums[i + 1]
  p = i + 2
  i = p + (N << 1)
  if not (N and W):
   continue
  if N <= 16 and W <= 64:
   if not o16:
    o16 = int.from_bytes((1).to_bytes(2, 'little') * 65, 'little')
    c16 = [None] * 65
   pr = c16[W]
   if pr is None:
    ones = o16 >> ((64 - W) << 4)
    gd = ones << 15
    c16[W] = (ones, gd)
   else:
    ones, gd = pr
   x, k = 0, p
   while k < i:
    w = nums[k]
    if w <= W and (v := nums[k + 1]):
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
  ws = nums[p:i:2]
  if N >= 4096 and W > 1024:
   if W >= N * 1000000000000 and max(ws) <= W:
    ans[t] = str(sum(nums[p + 1:i:2]))
    continue
   if N <= W and sum(ws[:16]) <= W and sum(ws) <= W:
    ans[t] = str(sum(nums[p + 1:i:2]))
    continue
   if _cp is None:
    from itertools import compress as _cp
   uf = list(map(W.__ge__, ws))
   if sum(_cp(ws, uf)) <= W:
    ans[t] = str(sum(_cp(nums[p + 1:i:2], uf)))
    continue
  elif N <= W and sum(ws) <= W:
   ans[t] = str(sum(nums[p + 1:i:2]))
   continue
  if W <= 1024 and N > (W << 3):
   hw = W >> 1
   bs = [[] for _ in range(hw + 1)]
   th = [0] * (hw + 1)
   cp = [0] + [(W // w) << 1 for w in range(1, hw + 1)]
   bl = [0] * (W + 1)
   for w, v in zip(ws, nums[p + 1:i:2]):
    if w <= hw:
     if v > th[w]:
      bw = bs[w]
      bw.append(v)
      if len(bw) >= cp[w]:
       bw.sort(reverse=True)
       del bw[cp[w] >> 1:]
       th[w] = bw[-1]
    elif w <= W and v > bl[w]:
     bl[w] = v
   uw, uv = [], []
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
   if uw:
    if sum(uw) <= W:
     ans[t] = str(sum(uv))
    elif W <= 64:
     if not _o40:
      _o40 = int.from_bytes((1).to_bytes(5, 'little') * 65, 'little')
     o = _o40 >> ((64 - W) * 40)
     g, x = o << 39, 0
     for w, v in zip(uw, uv):
      y = (x + v * o) >> (w * 40)
      d = (x | g) - y
      h = d & g
      x = y + (d & (h - (h >> 39)))
     ans[t] = str(x & 0x7FFFFFFFFF)
    else:
     if _ef is None:
      ns = {'_R': _R, '_D': ''}
      exec(_E, ns)
      _ef = ns['E']
     ans[t] = str(_ef([(v / w, w, v) for w, v in zip(uw, uv)], W))
   continue
  if _ef is None:
   ns = {'_R': _R, '_D': ''}
   exec(_E, ns)
   _ef = ns['E']
  if W < 2097152:
   it = [(v / w, w, v) for w, v in zip(ws, nums[p + 1:i:2]) if w <= W and v]
   if it:
    ans[t] = str(_ef(it, W))
  else:
   if _h is None:
    ns = {}
    exec(_R, ns)
    _h = ns['H']
   ans[t] = str(_h(nums, p, i, W, ws, _ef))
 return ans
'''

_L = '''
def L(ch, lb, _R, _E, _D):
 import gc
 gc.disable()
 hb = ch[0] if len(ch[0]) >= 96 or len(ch) == 1 else b''.join(ch)[:256]
 hd = hb[:96].split()
 if len(hd) >= 3 and hd[0] == b'1':
  n0, w0 = int(hd[1]), int(hd[2])
  if 1024 < w0 < 1000000 and n0 > w0 and lb > n0 * 18:
   b = ch[0] if len(ch) == 1 else b''.join(ch)
   ch.clear()
   tks = b.split()
   del b
   if len(tks) == 3 + (n0 << 1):
    dl, it = len(str(w0)), []
    ap = it.append
    for k in range(3, 3 + (n0 << 1), 2):
     tw = tks[k]
     if len(tw) <= dl or tw[0] <= 48:
      w = int(tw)
      if w <= w0:
       v = int(tks[k + 1])
       if v:
        ap((v / w, w, v))
    del tks
    if not it:
     return ['0']
    ns = {'_R': _R, '_D': ''}
    exec(_E, ns)
    return [str(ns['E'](it, w0))]
   nums = list(map(int, tks))
   del tks
   ns = {'_R': _R, '_E': _E}
   exec(_D, ns)
   return ns['D'](nums, nums[0])
 import _json
 class _C:
  parse_float = float
  parse_int = int
  parse_constant = None
  strict = True
  object_hook = None
  object_pairs_hook = None
  memo = {}
 sc = _json.make_scanner(_C())
 tr = bytes.maketrans(bytes((32, 10, 13, 9)), b',,,,')
 try:
  nc = len(ch)
  for k in range(nc):
   ch[k] = ch[k].translate(tr)
  j0, j1 = 0, nc - 1
  while j0 <= j1:
   ch[j0] = ch[j0].lstrip(b',')
   if ch[j0]:
    break
   j0 += 1
  while j1 >= j0:
   ch[j1] = ch[j1].rstrip(b',')
   if ch[j1]:
    break
   j1 -= 1
  ch[j0] = b'[' + ch[j0]
  ch[j1] = ch[j1] + b']'
  jb = b''.join(ch[j0:j1 + 1])
  ch.clear()
  s = jb.decode('latin1')
  del jb
  nums = sc(s, 0)[0]
  del s
 except (ValueError, StopIteration, IndexError):
  src = jb if 'jb' in locals() else (s.encode('latin1') if 's' in locals() else b''.join(ch))
  nums = [int(x) for x in src.strip(b'[]').split(b',') if x]
 ns = {'_R': _R, '_E': _E}
 exec(_D, ns)
 return ns['D'](nums, nums[0])
'''

_F = '''
def F(nums, T, _R, _E, _D):
 ans, i = ['0'] * T, 1
 for t in range(T):
  N, W = nums[i], nums[i + 1]
  p = i + 2
  if N > 14:
   ns = {'_R': _R, '_D': _D}
   exec(_E, ns)
   return ns['P'](nums, T)
  i = p + (N << 1)
  if N and W:
   s = [(0, 0)]
   for o in range(p, i, 2):
    w = nums[o]
    if w <= W and (v := nums[o + 1]):
     s += [(xw + w, xv + v) for xw, xv in s if xw + w <= W]
     if len(s) > 256:
      s.sort()
      bv = -1
      s = [x for x in s if x[1] > bv and (bv := x[1]) >= 0]
   ans[t] = str(max(v for _, v in s))
 return ans
'''

def G(posix, fd, b):
 sz = posix.fstat(fd).st_size
 lb = len(b)
 ch = None
 if lb < sz <= 131072:
  posix.lseek(fd, 0, 0)
  b = posix.read(fd, sz)
  if len(b) < sz:
   q = [b]
   rm = sz - len(b)
   while rm > 0 and (c := posix.read(fd, rm)):
    q.append(c)
    rm -= len(c)
   b = b''.join(q)
  lb = len(b)
 elif sz > 131072 or not sz:
  ch = [b]
  while c := posix.read(fd, 65536):
   ch.append(c)
   lb += len(c)
  if lb <= 131072:
   b = ch[0] if len(ch) == 1 else b''.join(ch)
   ch = None
 posix.close(fd)
 if ch is not None:
  ns = {}
  exec(_L, ns)
  return ns['L'](ch, lb, _R, _E, _D)
 nums = list(map(int, b.split()))
 del b
 T = nums[0]
 if lb <= 1024 and T <= 16:
  ns = {}
  exec(_F, ns)
  return ns['F'](nums, T, _R, _E, _D)
 if T > 32 and nums[1] <= 16 and nums[2] <= 64:
  ns = {'_R': _R, '_E': _E}
  exec(_D, ns)
  return ns['D'](nums, T)
 ns = {'_R': _R, '_D': _D}
 exec(_E, ns)
 return ns['P'](nums, T)
"""

for fn in posix.listdir('/input'):
 if fn[-3:] == '.in':
  break
fd = posix.open('/input/' + fn, 0)
b = posix.read(fd, 513)
while 0 < len(b) < 513 and (c := posix.read(fd, 513 - len(b))):
 b += c
ans = None
if len(b) < 513:
 nums = list(map(int, b.split()))
 T = nums[0]
 if T <= 16:
  i, ans = 1, ['0'] * T
  for t in range(T):
   N, W = nums[i], nums[i + 1]
   p = i + 2
   if N > 9:
    ans = None
    break
   i = p + (N << 1)
   if N and W:
    s = [(0, 0)]
    for o in range(p, i, 2):
     w = nums[o]
     if w <= W and (v := nums[o + 1]):
      s += [(xw + w, xv + v) for xw, xv in s if xw + w <= W]
    ans[t] = str(max(v for _, v in s))
if ans is None:
 ns = {'_R': _R}
 exec(_P, ns)
 ans = ns['G'](posix, fd, b)
else:
 posix.close(fd)

ob = ('\n'.join(ans) + '\n').encode()
posix.umask(0)
ofd = posix.open('/output/' + fn[:-3] + '.out', 577, 420)
mv = memoryview(ob)
while mv:
 mv = mv[posix.write(ofd, mv):]
posix.close(ofd)
posix._exit(0)
