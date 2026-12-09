import posix

_TM = """
from itertools import accumulate

def M(W, uw, uv, ans, br):
    pairs = sorted(((w << 35) + v for w, v in zip(uw, uv)), reverse=True)
    mid = len(pairs) >> 1
    lim = ((W + 1) << 35) - 1
    vm = (1 << 35) - 1
    sL = [0]
    cur = 0
    for p in pairs[:mid]:
        cur += p
        if cur <= lim:
            sL += [x + p for x in sL]
        else:
            c = br(sL, lim - p)
            if c:
                sL += [x + p for x in sL[:c]]
        if len(sL) > 2:
            sL.sort()
    sR = [0]
    cur = 0
    for p in pairs[mid:]:
        cur += p
        if cur <= lim:
            sR += [x + p for x in sR]
        else:
            c = br(sR, lim - p)
            if c:
                sR += [x + p for x in sR[:c]]
        if len(sR) > 2:
            sR.sort()
    rv = list(accumulate([x & vm for x in sR], max))
    bv = -1
    j = len(sR) - 1
    rvj = rv[j]
    for x in sL:
        lv = x & vm
        if lv > bv:
            bv = lv
            if lv + rvj > ans:
                rem = lim + lv - x
                if sR[j] > rem:
                    while sR[j] > rem:
                        j -= 1
                    rvj = rv[j]
                    if lv + rvj <= ans:
                        continue
                ans = lv + rvj
    return ans
"""

_TB = """
from _bisect import bisect_right

_mitm = None
_o40 = 0

def _scap(W, uw, uv, sv):
    bb = (sv.bit_length() + 8) >> 3
    B = bb << 3
    bm = B - 1
    ones = int.from_bytes((1).to_bytes(bb, 'little') * (W + 1), 'little')
    gd = ones << bm
    x = 0
    for w, v in zip(uw, uv):
        y = (x + v * ones) >> (w * B)
        d = (x | gd) - y
        g = d & gd
        x = y + (d & (g - (g >> bm)))
    return x & ((1 << bm) - 1)

def _sval(W, uw, uv, sv):
    inf = W + 1
    bb = (((W << 1) + 2).bit_length() + 8) >> 3
    B = bb << 3
    bm = B - 1
    tl = sv + 1
    ones = int.from_bytes((1).to_bytes(bb, 'little') * tl, 'little')
    gd = ones << bm
    am = (1 << (tl * B)) - 1
    ia = inf * ones
    x = ia - inf
    for w, v in zip(uw, uv):
        y = (((x + w * ones) << (v * B)) & am) | (ia >> ((tl - v) * B))
        d = (x | gd) - y
        g = d & gd
        x = x - (d & (g - (g >> bm)))
    f = (((ia - ones) | gd) - x) & gd
    return (f.bit_length() - 1) // B

def B(nums, p, end, N, W, ws, tm_src):
    global _mitm, _o40
    if W <= 1024 and N > (W << 3):
        vs = nums[p + 1:end:2]
        hw = W >> 1
        bs = [[] for _ in range(hw + 1)]
        bl = [0] * (W + 1)
        for w, v in zip(ws, vs):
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
                cap = W // w
                if len(bw) > cap:
                    bw.sort(reverse=True)
                    bw = bw[:cap]
                uw.extend([w] * len(bw))
                uv.extend(bw)
        for w in range(hw + 1, W + 1):
            if bl[w]:
                uw.append(w)
                uv.append(bl[w])
        if not uw:
            return 0
        sw = sum(uw)
        sv = sum(uv)
        if sw <= W:
            return sv
    else:
        uw = []
        uv = []
        aw = uw.append
        av = uv.append
        sw = sv = 0
        if N > 256 and max(ws) > W:
            for off in range(p, end, 2):
                w = nums[off]
                if w <= W:
                    v = nums[off + 1]
                    if v:
                        aw(w)
                        av(v)
                        sw += w
                        sv += v
        else:
            vs = nums[p + 1:end:2]
            if max(ws) <= W and min(vs) > 0:
                uw = ws
                uv = vs
                sw = sum(ws)
                sv = sum(vs)
            else:
                for w, v in zip(ws, vs):
                    if w <= W and v:
                        aw(w)
                        av(v)
                        sw += w
                        sv += v
        if not uw:
            return 0
        if sw <= W:
            return sv

    n = len(uw)
    if W <= 64 and n <= 500:
        if not _o40:
            _o40 = int.from_bytes(b'\\x01\\x00\\x00\\x00\\x00' * 65, 'little')
        ones = _o40 >> ((64 - W) * 40)
        gd = ones << 39
        x = 0
        for w, v in zip(uw, uv):
            y = (x + v * ones) >> (w * 40)
            d = (x | gd) - y
            g = d & gd
            x = y + (d & (g - (g >> 39)))
        return x & 0x7FFFFFFFFF

    if n > 80 and n * W > 2000000:
        vmax = max(uv)
        if vmax <= 32:
            vb = [[] for _ in range(vmax + 1)]
            for w, v in zip(uw, uv):
                vb[v].append(w)
            uw = []
            uv = []
            sw = sv = 0
            for v in range(1, vmax + 1):
                bv = vb[v]
                if bv:
                    bv.sort()
                    acc = 0
                    for w in bv:
                        acc += w
                        if acc <= W:
                            uw.append(w)
                            uv.append(v)
                            sw += w
                            sv += v
                        else:
                            break
            n = len(uw)
            if sw <= W:
                return sv

    if W < 2097152:
        pk = [((((v << 43) // w) << 53) | (w << 32) | v) for w, v in zip(uw, uv)]
        wm = 0x1FFFFF
    else:
        pk = [((((v << 120) // w) << 92) | (w << 32) | v) for w, v in zip(uw, uv)]
        wm = 0xFFFFFFFFFFFFFFF
    pk.sort(reverse=True)

    swa = [0] * n
    sva = [0] * n
    pw = [0] * (n + 1)
    pv = [0] * (n + 1)
    cw = cv = 0
    for idx, x in enumerate(pk):
        v = x & 0xFFFFFFFF
        w = (x >> 32) & wm
        swa[idx] = w
        sva[idx] = v
        cw += w
        cv += v
        pw[idx + 1] = cw
        pv[idx + 1] = cv
    if cw <= W:
        return cv

    b = bisect_right(pw, W) - 1
    best = pv[b]
    r0 = W - pw[b]
    for idx in range(b + 1, n):
        if swa[idx] <= r0:
            cand = pv[b] + sva[idx]
            if cand > best:
                best = cand
            break
    if b > 0 and r0 + swa[b - 1] >= swa[b]:
        cand = pv[b] - sva[b - 1] + sva[b]
        if cand > best:
            best = cand

    wb0 = swa[b]
    vb0 = sva[b]
    u_ex0 = pv[b] if b + 1 == n else pv[b] + (r0 * sva[b + 1]) // swa[b + 1]
    wbp = swa[b - 1]
    vbp = sva[b - 1]
    u_in0 = pv[b] + vb0 - ((wb0 - r0) * vbp + wbp - 1) // wbp
    if best >= (u_ex0 if u_ex0 >= u_in0 else u_in0):
        return best

    lim_nd = 220 if n <= 30 else 140
    nodes = 0
    aborted = False

    def dfs(i, rem, cur_v):
        nonlocal best, nodes, aborted
        k = bisect_right(pw, pw[i] + rem, i) - 1
        if k == n:
            nv = cur_v + pv[n] - pv[i]
            if nv > best:
                best = nv
            return
        pwi = pw[i]
        pvi = pv[i]
        svh = cur_v + pv[k] - pvi
        r = rem - (pw[k] - pwi)
        if svh > best:
            best = svh
        if k + 1 < n and swa[k + 1] <= r:
            nv2 = svh + sva[k + 1]
            if nv2 > best:
                best = nv2
        u_ex = svh if k + 1 == n else svh + (r * sva[k + 1]) // swa[k + 1]
        if k > i:
            wb = swa[k - 1]
            vb = sva[k - 1]
            u_in = svh + sva[k] - ((swa[k] - r) * vb + wb - 1) // wb
            ub = u_ex if u_ex >= u_in else u_in
        else:
            ub = u_ex
        if ub <= best:
            return
        nodes += 1
        if nodes > lim_nd:
            aborted = True
            return
        if k + 1 < n and u_ex > best:
            dfs(k + 1, r, svh)
            if aborted:
                return
        for j in range(k - 1, i - 1, -1):
            nr = rem - (pw[j] - pwi)
            ncv = cur_v + (pv[j] - pvi)
            if ncv + (nr * sva[j + 1]) // swa[j + 1] > best:
                dfs(j + 1, nr, ncv)
                if aborted:
                    return

    dfs(0, W, 0)
    if not aborted:
        return best

    ms = pv[b] * wb0 + r0 * vb0 - (best + 1) * wb0
    if ms < 0:
        return best

    fv = 0
    rw = W
    cwl = []
    cvl = []
    acw = cwl.append
    acv = cvl.append
    for i in range(b):
        wi = swa[i]
        vi = sva[i]
        if vi * wb0 - wi * vb0 > ms:
            rw -= wi
            fv += vi
        else:
            acw(wi)
            acv(vi)
    for i in range(b, n):
        wi = swa[i]
        if wi <= rw:
            vi = sva[i]
            if wi * vb0 - vi * wb0 <= ms:
                acw(wi)
                acv(vi)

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
    if nc <= 30 and nc * rw > 120000 and nc * csv > 120000:
        if _mitm is None:
            ns = {}
            exec(tm_src, ns)
            _mitm = ns['M']
        return fv + _mitm(rw, cwl, cvl, cb, bisect_right)
    if nc * rw <= 2000000 and (nc * csv > 2000000 or rw <= csv):
        res = _scap(rw, cwl, cvl, csv)
        return fv + (res if res > cb else cb)
    if nc * csv <= 2000000:
        res = _sval(rw, cwl, cvl, csv)
        return fv + (res if res > cb else cb)
    if _mitm is None:
        ns = {}
        exec(tm_src, ns)
        _mitm = ns['M']
    return fv + _mitm(rw, cwl, cvl, cb, bisect_right)
"""


def run():
    fn = ''
    for f in posix.listdir('/input'):
        if f[-3:] == '.in':
            fn = f
            break
    fd = posix.open('/input/' + fn, 0)
    b = posix.read(fd, 1 << 22)
    c = posix.read(fd, 1 << 22)
    if c:
        ch = [b, c]
        while c := posix.read(fd, 1 << 22):
            ch.append(c)
        b = b''.join(ch)
    posix.close(fd)

    nums = list(map(int, b.split()))
    T = nums[0]
    i = 1
    ans = ['0'] * T
    o16 = 0
    c16 = None
    sb = None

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

        ws = nums[p:i:2]
        if sum(ws) <= W:
            ans[t] = str(sum(nums[p + 1:i:2]))
            continue

        if N >= 4096 and W > 1024:
            uw = []
            uv = []
            aw = uw.append
            av = uv.append
            sw = sv = 0
            for off in range(p, i, 2):
                w = nums[off]
                if w <= W:
                    v = nums[off + 1]
                    if v:
                        aw(w)
                        av(v)
                        sw += w
                        sv += v
            if not uw:
                continue
            if sw <= W:
                ans[t] = str(sv)
                continue

        if sb is None:
            ns = {}
            exec(_TB, ns)
            sb = ns['B']
        ans[t] = str(sb(nums, p, i, N, W, ws, _TM))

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
