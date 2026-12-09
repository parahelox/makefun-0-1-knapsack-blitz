import posix
from _bisect import bisect_right

_O16 = int.from_bytes(b'\x01\x00' * 65, 'little')


def _swar_cap(W: int, uw: list[int], uv: list[int], sv: int) -> int:
    if W <= 64 and sv < 32768:
        ones = _O16 >> ((64 - W) << 4)
        guard = ones << 15
        x = 0
        for w, v in zip(uw, uv):
            y = (x + v * ones) >> (w << 4)
            d = (x | guard) - y
            g = d & guard
            x = y + (d & (g - (g >> 15)))
        return x & 0x7FFF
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


def _gen_half(half: list[tuple[int, bool, int]], lim: int, max_slack: int) -> list[int]:
    tot_pen = sum(pen for _, _, pen in half)
    if tot_pen <= max_slack:
        s = [0]
        for p, _, _ in half:
            s += [x + p for x in s if x + p <= lim]
        s.sort()
        return s

    # Sort descending by LP penalty so infeasible flips prune immediately at shallow depth
    half_sorted = sorted(half, key=lambda t: (t[2], t[0]), reverse=True)
    rem_pen = tot_pen
    states = [(0, 0)]
    for idx, (p, pre_b, pen) in enumerate(half_sorted):
        rem_pen -= pen
        nxt = []
        app = nxt.append
        if pre_b:
            for x, cp in states:
                nx = x + p
                if nx <= lim:
                    app((nx, cp))
                ncp = cp + pen
                if ncp <= max_slack:
                    app((x, ncp))
        else:
            for x, cp in states:
                app((x, cp))
                nx = x + p
                if nx <= lim:
                    ncp = cp + pen
                    if ncp <= max_slack:
                        app((nx, ncp))
        states = nxt
        if not states:
            return []
        # Switch to pure packed-int listcomp as soon as remaining penalties cannot exceed max_slack
        max_cp = max(cp for _, cp in states)
        if max_cp + rem_pen <= max_slack:
            s = [x for x, _ in states]
            for p2, _, _ in half_sorted[idx + 1:]:
                s += [x + p2 for x in s if x + p2 <= lim]
            s.sort()
            return s

    s = [x for x, _ in states]
    s.sort()
    return s


def _mitm_slack(W: int, core_items: list[tuple[int, bool, int]], init_best: int, max_slack: int) -> int:
    # Sort descending by weight before splitting into balanced halves
    items = sorted(core_items, reverse=True)
    mid = len(items) >> 1
    lim = ((W + 1) << 35) - 1
    vmask = (1 << 35) - 1

    sL = _gen_half(items[:mid], lim, max_slack)
    if not sL:
        return init_best
    sR = _gen_half(items[mid:], lim, max_slack)
    if not sR:
        return init_best

    # Zero-shift Pareto frontier on right half: store shifted weight (x - v) and value v
    rw_sh = []
    rv = []
    arw = rw_sh.append
    arv = rv.append
    bv_r = -1
    for x in sR:
        v = x & vmask
        if v > bv_r:
            bv_r = v
            arw(x - v)
            arv(v)

    ans = init_best
    bv_l = -1
    j = len(rw_sh) - 1
    min_rw = rw_sh[0]
    w_sh = W << 35
    for x in sL:
        lv = x & vmask
        if lv > bv_l:
            rem_sh = w_sh + lv - x
            if rem_sh < min_rw:
                break
            bv_l = lv
            while rw_sh[j] > rem_sh:
                j -= 1
            cand = lv + rv[j]
            if cand > ans:
                ans = cand
    return ans


def _solve_case(W: int, uw: list[int], uv: list[int], sw: int, sv: int) -> int:
    if W <= 64 and sv < 32768:
        ones = _O16 >> ((64 - W) << 4)
        guard = ones << 15
        x = 0
        for w, v in zip(uw, uv):
            y = (x + v * ones) >> (w << 4)
            d = (x | guard) - y
            g = d & guard
            x = y + (d & (g - (g >> 15)))
        return x & 0x7FFF

    n = len(uw)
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

    # Exact rational ratio sort: narrow 127-bit key when W < 2^21, full 212-bit key when W >= 2^21
    if W < (1 << 21):
        packed = [((((v << 43) // w) << 53) | (w << 32) | v) for w, v in zip(uw, uv)]
        w_mask = 0x1FFFFF
    else:
        packed = [((((v << 120) // w) << 92) | (w << 32) | v) for w, v in zip(uw, uv)]
        w_mask = 0xFFFFFFFFFFFFFFF
    packed.sort(reverse=True)

    sw_arr = [0] * n
    sv_arr = [0] * n
    pw = [0] * (n + 1)
    pv = [0] * (n + 1)
    cw = cv = 0
    for idx, x in enumerate(packed):
        v = x & 0xFFFFFFFF
        w = (x >> 32) & w_mask
        sw_arr[idx] = w
        sv_arr[idx] = v
        cw += w
        cv += v
        pw[idx + 1] = cw
        pv[idx + 1] = cv
    if cw <= W:
        return cv

    # Root break item + Martello-Toth U2 bound
    b = bisect_right(pw, W) - 1
    best = pv[b]
    r0 = W - pw[b]
    for idx in range(b + 1, n):
        if sw_arr[idx] <= r0:
            cand = pv[b] + sv_arr[idx]
            if cand > best:
                best = cand
            break
    if b > 0 and r0 + sw_arr[b - 1] >= sw_arr[b]:
        cand = pv[b] - sv_arr[b - 1] + sv_arr[b]
        if cand > best:
            best = cand

    wb0 = sw_arr[b]
    vb0 = sv_arr[b]
    u_ex0 = pv[b] if b + 1 == n else pv[b] + (r0 * sv_arr[b + 1]) // sw_arr[b + 1]
    wb_prev = sw_arr[b - 1]
    vb_prev = sv_arr[b - 1]
    u_in0 = pv[b] + vb0 - ((wb0 - r0) * vb_prev + wb_prev - 1) // wb_prev
    ub0 = u_ex0 if u_ex0 >= u_in0 else u_in0
    if best >= ub0:
        return best

    # True recursive Horowitz-Sahni Spine-Jump U2 DFS (explores exclude-k FIRST to raise best!)
    limit = 128
    nodes = 0
    aborted = False

    def dfs(i: int, rem: int, cur_v: int) -> None:
        nonlocal best, nodes, aborted
        k = bisect_right(pw, pw[i] + rem, i) - 1
        if k == n:
            nv = cur_v + pv[n] - pv[i]
            if nv > best:
                best = nv
            return
        pwi = pw[i]
        pvi = pv[i]
        sv_here = cur_v + pv[k] - pvi
        r = rem - (pw[k] - pwi)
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
            return

        nodes += 1
        if nodes > limit:
            aborted = True
            return

        if k + 1 < n and u_ex > best:
            dfs(k + 1, r, sv_here)
            if aborted:
                return

        for j in range(k - 1, i - 1, -1):
            nrem = rem - (pw[j] - pwi)
            ncv = cur_v + (pv[j] - pvi)
            if ncv + (nrem * sv_arr[j + 1]) // sw_arr[j + 1] > best:
                dfs(j + 1, nrem, ncv)
                if aborted:
                    return

    if n <= 350:
        dfs(0, W, 0)
        if not aborted:
            return best

    # Integer Lagrangian Core Reduction using exact break slope vb0 / wb0
    max_slack = pv[b] * wb0 + r0 * vb0 - (best + 1) * wb0
    if max_slack < 0:
        return best

    fix_v = 0
    rem_w = W
    cw_list: list[int] = []
    cv_list: list[int] = []
    core_mitm: list[tuple[int, bool, int]] = []
    acw = cw_list.append
    acv = cv_list.append
    acm = core_mitm.append

    for i in range(b):
        wi = sw_arr[i]
        vi = sv_arr[i]
        pen = vi * wb0 - wi * vb0
        if pen > max_slack:
            rem_w -= wi
            fix_v += vi
        else:
            acw(wi)
            acv(vi)
            acm(((wi << 35) + vi, True, pen))

    for i in range(b, n):
        wi = sw_arr[i]
        if wi <= rem_w:
            vi = sv_arr[i]
            pen = wi * vb0 - vi * wb0
            if pen <= max_slack:
                acw(wi)
                acv(vi)
                acm(((wi << 35) + vi, False, pen))

    nc = len(cw_list)
    if nc == 0 or rem_w == 0:
        return fix_v
    c_sw = sum(cw_list)
    c_sv = sum(cv_list)
    if c_sw <= rem_w:
        return fix_v + c_sv

    core_best = best - fix_v
    if core_best < 0:
        core_best = 0

    if nc <= 30 and (nc * rem_w > 120_000 and nc * c_sv > 120_000):
        return fix_v + _mitm_slack(rem_w, core_mitm, core_best, max_slack)
    if nc * rem_w <= 2_000_000 and (nc * c_sv > 2_000_000 or rem_w <= c_sv):
        res = _swar_cap(rem_w, cw_list, cv_list, c_sv)
        return fix_v + (res if res > core_best else core_best)
    if nc * c_sv <= 2_000_000:
        res = _swar_val(rem_w, cw_list, cv_list, c_sv)
        return fix_v + (res if res > core_best else core_best)
    return fix_v + _mitm_slack(rem_w, core_mitm, core_best, max_slack)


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
        sw = sum(ws)
        if sw <= W:
            ans[t] = str(sum(nums[p + 1:idx:2]))
            continue

        # Direct single-pass weight bucketing when N >> W (e.g. N=20,000, W=60)
        if W <= 1024 and N > (W << 3):
            vs = nums[p + 1:idx:2]
            half_w = W >> 1
            b_sm = [[] for _ in range(half_w + 1)]
            b_lg = [0] * (W + 1)
            for w, v in zip(ws, vs):
                if w <= half_w:
                    if v:
                        b_sm[w].append(v)
                elif w <= W and v > b_lg[w]:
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
            if not uw:
                continue
            sw = sum(uw)
            sv = sum(uv)
            if sw <= W:
                ans[t] = str(sv)
                continue
            ans[t] = str(_solve_case(W, uw, uv, sw, sv))
            continue

        # Fast filter: avoid touching vs on heavy w > W items
        uw = []
        uv = []
        aw = uw.append
        av = uv.append
        if N > 256 and max(ws) > W:
            for off in range(p, idx, 2):
                w = nums[off]
                if w <= W:
                    v = nums[off + 1]
                    if v:
                        aw(w)
                        av(v)
        else:
            vs = nums[p + 1:idx:2]
            if max(ws) <= W and min(vs) > 0:
                uw = ws
                uv = vs
            else:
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
