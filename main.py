import posix
from _bisect import bisect_right


def _swar_cap(W: int, uw: list[int], uv: list[int], sv: int) -> int:
    b_bytes = (sv.bit_length() + 8) >> 3
    B = b_bytes << 3
    BM1 = B - 1
    ones = int.from_bytes((1).to_bytes(b_bytes, 'little') * (W + 1), 'little')
    guard = ones << BM1
    x = 0
    for w, v in zip(uw, uv):
        y = (x + v * ones) >> (w * B)
        d = (x | guard) - y
        g = d & guard
        x = y + (d & (g - (g >> BM1)))
    return x & ((1 << BM1) - 1)


def _swar_val(W: int, uw: list[int], uv: list[int], sv: int) -> int:
    inf = W + 1
    b_bytes = (((W << 1) + 2).bit_length() + 8) >> 3
    B = b_bytes << 3
    BM1 = B - 1
    tot_lanes = sv + 1
    ones = int.from_bytes((1).to_bytes(b_bytes, 'little') * tot_lanes, 'little')
    guard = ones << BM1
    all_mask = (1 << (tot_lanes * B)) - 1
    inf_all = inf * ones
    x = inf_all - inf
    for w, v in zip(uw, uv):
        y = (((x + w * ones) << (v * B)) & all_mask) | (inf_all >> ((tot_lanes - v) * B))
        d = (x | guard) - y
        g = d & guard
        x = x - (d & (g - (g >> BM1)))
    w_all = inf_all - ones
    f = ((w_all | guard) - x) & guard
    return (f.bit_length() - 1) // B


def _mitm(W: int, sw_arr: list[int], sv_arr: list[int], init_best: int) -> int:
    # Sort descending by weight so heavy half prunes > W early
    pairs = sorted(((w << 35) + v for w, v in zip(sw_arr, sv_arr)), reverse=True)
    n = len(pairs)
    mid = n >> 1
    lim = ((W + 1) << 35) - 1
    vmask = (1 << 35) - 1

    sL = [0]
    for p in pairs[:mid]:
        sL += [x + p for x in sL if x + p <= lim]
    sL.sort()

    sR = [0]
    for p in pairs[mid:]:
        sR += [x + p for x in sR if x + p <= lim]
    sR.sort()

    rw = []
    rv = []
    arw = rw.append
    arv = rv.append
    bv_r = -1
    for x in sR:
        v = x & vmask
        if v > bv_r:
            bv_r = v
            arw(x >> 35)
            arv(v)

    ans = init_best
    bv_l = -1
    j = len(rw) - 1
    for x in sL:
        lv = x & vmask
        if lv > bv_l:
            bv_l = lv
            rem = W - (x >> 35)
            while rw[j] > rem:
                j -= 1
            cand = lv + rv[j]
            if cand > ans:
                ans = cand
    return ans


def _solve_case(W: int, uw: list[int], uv: list[int], sw: int, sv: int) -> int:
    n = len(uw)
    if W <= 1024 and n > (W << 2):
        half_w = W >> 1
        b_sm = [[] for _ in range(half_w + 1)]
        b_lg = [0] * (W + 1)
        for w, v in zip(uw, uv):
            if w <= half_w:
                b_sm[w].append(v)
            elif v > b_lg[w]:
                b_lg[w] = v
        uw = []
        uv = []
        for w in range(1, half_w + 1):
            bw = b_sm[w]
            if bw:
                cap = W // w
                if len(bw) > cap:
                    bw.sort(reverse=True)
                    bw = bw[:cap]
                uw.extend([w] * len(bw))
                uv.extend(bw)
        for w in range(half_w + 1, W + 1):
            if b_lg[w]:
                uw.append(w)
                uv.append(b_lg[w])
        n = len(uw)
        sw = sum(uw)
        sv = sum(uv)
        if sw <= W:
            return sv

    if n > 80 and n * W > 2_000_000:
        vmax = max(uv)
        if vmax <= 32:
            vb = [[] for _ in range(vmax + 1)]
            for w, v in zip(uw, uv):
                vb[v].append(w)
            uw = []
            uv = []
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
                        else:
                            break
            n = len(uw)
            sw = sum(uw)
            sv = sum(uv)
            if sw <= W:
                return sv

    # Exact rational ratio sort (supports w up to 10^18 < 2^60, v up to 4e9 < 2^32)
    packed = [((((v << 120) // w) << 92) | (w << 32) | v) for w, v in zip(uw, uv)]
    packed.sort(reverse=True)

    sw_arr = [0] * n
    sv_arr = [0] * n
    pw = [0] * (n + 1)
    pv = [0] * (n + 1)
    cw = cv = 0
    for idx, x in enumerate(packed):
        v = x & 0xFFFFFFFF
        w = (x >> 32) & 0xFFFFFFFFFFFFFFF
        sw_arr[idx] = w
        sv_arr[idx] = v
        cw += w
        cv += v
        pw[idx + 1] = cw
        pv[idx + 1] = cv
    if cw <= W:
        return cv

    # Root break item check
    b = bisect_right(pw, W) - 1
    best = pv[b]
    r0 = W - pw[b]
    for idx in range(b + 1, n):
        if sw_arr[idx] <= r0:
            cand = best + sv_arr[idx]
            if cand > best:
                best = cand
            break
    if b > 0 and r0 + sw_arr[b - 1] >= sw_arr[b]:
        cand = pv[b] - sv_arr[b - 1] + sv_arr[b]
        if cand > best:
            best = cand

    u_ex0 = pv[b] if b + 1 == n else pv[b] + (r0 * sv_arr[b + 1]) // sw_arr[b + 1]
    wb1 = sw_arr[b - 1]
    vb1 = sv_arr[b - 1]
    u_in0 = pv[b] + sv_arr[b] - ((sw_arr[b] - r0) * vb1 + wb1 - 1) // wb1
    ub0 = u_ex0 if u_ex0 >= u_in0 else u_in0
    if best >= ub0:
        return best

    # Bounded Spine-Jump U2 Branch-and-Bound
    limit = 400 if n <= 30 else 800
    nodes = 0
    aborted = False
    stack = [(0, W, 0)]
    pop = stack.pop
    push = stack.append

    while stack:
        i, rem, cur_v = pop()
        k = bisect_right(pw, pw[i] + rem, i) - 1
        if k == n:
            nv = cur_v + pv[n] - pv[i]
            if nv > best:
                best = nv
            continue
        sv_here = cur_v + pv[k] - pv[i]
        r = rem - (pw[k] - pw[i])
        if sv_here > best:
            best = sv_here
        if k + 1 < n and sw_arr[k + 1] <= r:
            nv2 = sv_here + sv_arr[k + 1]
            if nv2 > best:
                best = nv2

        u_ex = sv_here if k + 1 == n else sv_here + (r * sv_arr[k + 1]) // sw_arr[k + 1]
        if k > i:
            wb = sw_arr[k - 1]
            vb = sv_arr[k - 1]
            u_in = sv_here + sv_arr[k] - ((sw_arr[k] - r) * vb + wb - 1) // wb
            ub = u_ex if u_ex >= u_in else u_in
        else:
            ub = u_ex
        if ub <= best:
            continue

        nodes += 1
        if nodes > limit:
            aborted = True
            break

        pwi = pw[i]
        pvi = pv[i]
        for j in range(i, k):
            nrem = rem - (pw[j] - pwi)
            ncv = cur_v + (pv[j] - pvi)
            if ncv + (nrem * sv_arr[j + 1]) // sw_arr[j + 1] > best:
                push((j + 1, nrem, ncv))
        if k + 1 < n and u_ex > best:
            push((k + 1, r, sv_here))

    if not aborted:
        return best

    # Exact deterministic worst-case fallback across the 3 non-trivial regimes
    if n <= 30 and n * W > 150_000 and n * sv > 150_000:
        return _mitm(W, sw_arr, sv_arr, best)
    if n * W <= 2_000_000 and (n * sv > 2_000_000 or W <= sv):
        return _swar_cap(W, sw_arr, sv_arr, sv)
    if n * sv <= 2_000_000:
        return _swar_val(W, sw_arr, sv_arr, sv)
    return _mitm(W, sw_arr, sv_arr, best)


def main() -> None:
    fn = ''
    for f in posix.listdir('/input'):
        if f[-3:] == '.in':
            fn = f
            break
    fd = posix.open('/input/' + fn, 0)
    chunks = []
    rd = posix.read
    while b := rd(fd, 1 << 21):
        chunks.append(b)
    posix.close(fd)
    buf = chunks[0] if len(chunks) == 1 else b''.join(chunks)

    nums = list(map(int, buf.split()))
    T = nums[0]
    idx = 1
    ans = ['0'] * T

    for t in range(T):
        N = nums[idx]
        W = nums[idx + 1]
        p = idx + 2
        idx = p + (N << 1)
        if N == 0 or W == 0:
            continue
        ws = nums[p:idx:2]
        vs = nums[p + 1:idx:2]
        sw = sum(ws)
        if sw <= W:
            ans[t] = str(sum(vs))
            continue
        if max(ws) <= W and min(vs) > 0:
            ans[t] = str(_solve_case(W, ws, vs, sw, sum(vs)))
            continue
        uw = []
        uv = []
        aw = uw.append
        av = uv.append
        for w, v in zip(ws, vs):
            if w <= W and v:
                aw(w)
                av(v)
        if not uw:
            continue
        sw = sum(uw)
        sv = sum(uv)
        if sw <= W:
            ans[t] = str(sv)
            continue
        ans[t] = str(_solve_case(W, uw, uv, sw, sv))

    out_bytes = ('\n'.join(ans) + '\n').encode()
    out_path = '/output/' + fn[:-3] + '.out'
    ofd = posix.open(out_path, 577, 420)
    posix.chmod(out_path, 420)
    mv = memoryview(out_bytes)
    tot = len(out_bytes)
    off = 0
    wr = posix.write
    while off < tot:
        off += wr(ofd, mv[off:])
    posix.close(ofd)
    posix._exit(0)


main()
