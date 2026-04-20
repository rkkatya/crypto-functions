#!/usr/bin/env python3

W_LINE = "─" * 56
W_DLINE = "═" * 56

def parse_anf(expr, n=None):
    expr = expr.replace(" ", "").replace("⊕", "+").replace("^", "+").replace("*", "")
    if not expr or expr == "0":
        return [0] * (2 ** (n or 1)), n or 1

    max_var = [0]
    pos = [0]

    def peek():
        return expr[pos[0]] if pos[0] < len(expr) else None

    def advance():
        ch = expr[pos[0]]; pos[0] += 1; return ch

    def parse_var():
        if peek() in "xX":
            advance()
            num = ""
            while peek() and peek().isdigit():
                num += advance()
            v = int(num)
            max_var[0] = max(max_var[0], v)
            return {1 << (v - 1)}
        elif peek() == "1":
            advance()
            return {0}
        elif peek() == "0":
            advance()
            return set()
        return None

    def poly_mul(a, b):
        result = {}
        for m1 in a:
            for m2 in b:
                m = m1 | m2
                result[m] = result.get(m, 0) ^ 1
        return {m for m, c in result.items() if c}

    def parse_factor():
        if peek() == "(":
            advance()
            result = parse_expr()
            if peek() == ")": advance()
            return result
        return parse_var()

    def parse_term():
        result = parse_factor()
        if result is None: return set()
        while peek() and peek() not in "+)":
            f = parse_factor()
            if f is None: break
            result = poly_mul(result, f)
        return result

    def parse_expr():
        result = parse_term()
        while peek() == "+":
            advance()
            t = parse_term()
            result = result.symmetric_difference(t)
        return result

    monomials = parse_expr()

    if n is None: n = max_var[0] or 1
    N = 2 ** n
    anf = [0] * N
    for m in monomials:
        if m < N:
            anf[m] ^= 1
    return mobius(anf, n), n

def mobius(a, n):
    a = list(a)
    for i in range(n):
        step = 1 << i
        for j in range(2**n):
            if j & step: a[j] ^= a[j ^ step]
    return a

def tt_to_anf(f, n): return mobius(f, n)

def anf_str(anf, n):
    terms = []
    for idx in range(len(anf)):
        if not anf[idx]: continue
        if idx == 0: terms.append("1")
        else:
            parts = []
            for b in range(n):
                if idx & (1 << b): parts.append(f"x{b+1}")
            terms.append("".join(parts))
    return " + ".join(terms) if terms else "0"

def wt(x): return bin(x).count('1')
def sp(x, y): return wt(x & y) % 2

def std2int(row, n):
    idx = 0
    for i in range(n):
        if row & (1 << (n - 1 - i)): idx |= (1 << i)
    return idx

def int2std(idx, n):
    row = 0
    for i in range(n):
        if idx & (1 << i): row |= (1 << (n - 1 - i))
    return row

def bits_std(x, n):
    return "".join(str((x >> (n-1-i)) & 1) for i in range(n))

def bits_std_int(idx, n):
    return bits_std(int2std(idx, n), n)

def vec_std_to_internal(vec, n):
    f = [0] * (2**n)
    for row in range(2**n): f[std2int(row, n)] = vec[row]
    return f

def vec_internal_to_std(f, n):
    vec = [0] * (2**n)
    for row in range(2**n): vec[row] = f[std2int(row, n)]
    return vec

def compute_wht(f, n):
    N = 2 ** n
    return [sum((-1)**((f[x]+sp(x,y))%2) for x in range(N)) for y in range(N)]

def inverse_wht(W, n):
    N = 2**n
    f = []
    for z in range(N):
        val = sum(W[y]*((-1)**sp(z,y)) for y in range(N)) // N
        f.append(0 if val == 1 else 1)
    return f

def corr_imm(W, n):
    for k in range(1, n+1):
        for y in range(1, 2**n):
            if wt(y) == k and W[y] != 0: return k-1
    return n

def autocorr(f, n):
    N = 2**n
    return [sum((-1)**(f[x]^f[x^a]) for x in range(N)) for a in range(N)]

def crosscorr(f, g, n):
    N = 2**n
    return [sum((-1)**(f[x]^g[x^a]) for x in range(N)) for a in range(N)]

def solve_gf2(matrix, ncols):
    if not matrix: return [[0]*ncols]
    rows = len(matrix)
    M = [row[:] for row in matrix]
    pivots = []; r = 0
    for c in range(ncols):
        found = next((i for i in range(r, rows) if M[i][c]), -1)
        if found == -1: continue
        M[r], M[found] = M[found], M[r]
        for i in range(rows):
            if i != r and M[i][c]:
                for j in range(ncols): M[i][j] ^= M[r][j]
        pivots.append(c); r += 1
    free = [c for c in range(ncols) if c not in pivots]
    if not free: return []
    result = []
    for fc in free:
        sol = [0]*ncols; sol[fc] = 1
        for i, pc in enumerate(pivots):
            if M[i][fc]: sol[pc] = 1
        result.append(sol)
    return result

def find_ai(f, n):
    N = 2**n; fbar = [1^v for v in f]
    results = []
    for name, target in [("f", f), ("f+1", fbar)]:
        support = [x for x in range(N) if target[x] == 1]
        for d in range(n+1):
            monos = [idx for idx in range(N) if wt(idx) <= d]
            nm = len(monos)
            mat = [[1 if (x&m)==m else 0 for m in monos] for x in support]
            sols = solve_gf2(mat, nm)
            found = False
            for sol in sols:
                g_anf = [0]*N
                for i, m in enumerate(monos):
                    if sol[i]: g_anf[m] = 1
                gs = anf_str(g_anf, n)
                if gs != "0":
                    results.append((d, name, gs)); found = True; break
            if found: break
    if not results: return n+1, "", ""
    results.sort()
    return results[0]

def hadamard(m):
    if m == 0: return [[1]]
    H = hadamard(m-1); sz = len(H)
    return [H[i]+H[i] for i in range(sz)] + [H[i]+[-x for x in H[i]] for i in range(sz)]

def section(title):
    print(f"\n  ┌{'─'*(len(title)+2)}┐")
    print(f"  │ {title} │")
    print(f"  └{'─'*(len(title)+2)}┘")

def mono_label(idx, n):
    if idx == 0: return "1"
    parts = []
    for b in range(n):
        if idx & (1 << b): parts.append(f"x{b+1}")
    return "".join(parts)

def coeff_label(idx, n):
    if idx == 0: return "a₀"
    subs = str.maketrans("0123456789", "₀₁₂₃₄₅₆₇₈₉")
    parts = []
    for b in range(n):
        if idx & (1 << b): parts.append(str(b+1))
    return "a" + "".join(parts).translate(subs)

def ask_f():
    print("\n  Введите функцию:")
    print("  АНФ        : x1x2 + x3 + 1")
    print("  вектор     : vec 01010110")
    print("  спектр WHT : wht -2 2 2 2")
    s = input("  : ").strip()
    if s.lower().startswith("vec "):
        v = s[4:].replace(" ","").replace(",","")
        raw = [int(c) for c in v]; n = 0
        while 2**n < len(raw): n += 1
        return vec_std_to_internal(raw, n), n
    elif s.lower().startswith("wht "):
        vals = list(map(int, s[4:].replace(",", " ").split())); n = 0
        while 2**n < len(vals): n += 1
        W_int = [0]*(2**n)
        for row in range(2**n): W_int[std2int(row, n)] = vals[row]
        f = inverse_wht(W_int, n)
        print(f"  -> вектор: {''.join(map(str, vec_internal_to_std(f, n)))}")
        return f, n
    else:
        ns = input("  Число переменных (Enter = авто): ").strip()
        n = int(ns) if ns else None
        return parse_anf(s, n)

def show(f, n):
    anf = tt_to_anf(f, n)
    deg = max((wt(i) for i in range(2**n) if anf[i]), default=0)
    bal = "да" if sum(f) == 2**n//2 else "нет"
    print(f"\n  f = {anf_str(anf, n)}")
    print(f"  n={n}  deg={deg}  ||f||={sum(f)}  сбал={bal}")

def print_table_compact(f, n, label="f"):
    N = 2**n
    hdr = "  " + " ".join(f"x{i+1}" for i in range(n)) + f" │ {label}"
    print(f"\n{hdr}")
    print("  " + "──" * n + "─┼──")
    for row in range(N):
        idx = std2int(row, n)
        print(f"  {' '.join(bits_std(row, n))}  │ {f[idx]}")

def print_wht_compact(W, n, label="W_f"):
    print(f"\n  {'y':>{n}}  │ wt │ {label}(y)")
    print(f"  {'─'*n}──┼────┼──────")
    for row in range(2**n):
        idx = std2int(row, n)
        print(f"  {bits_std(row,n)}  │  {wt(idx)} │ {W[idx]:>5}")

def show_wht_example(f, W, n, y_row):
    N = 2**n
    y_idx = std2int(y_row, n)
    y_label = bits_std(y_row, n)
    parts = []
    for x_row in range(N):
        x_idx = std2int(x_row, n)
        fx = f[x_idx]; xy = sp(x_idx, y_idx)
        exp = (fx + xy) % 2
        parts.append(f"(-1)^({fx}⊕{xy})")
    print(f"\n  W_f({y_label}) = {' + '.join(parts)}")
    vals = [(-1)**((f[std2int(xr,n)]+sp(std2int(xr,n),y_idx))%2) for xr in range(N)]
    pos = sum(1 for v in vals if v == 1)
    neg = sum(1 for v in vals if v == -1)
    signs = " + ".join(f"{'+1' if v==1 else '-1':>2}" for v in vals)
    print(f"         = {signs}")
    print(f"         = {pos}·(+1) + {neg}·(-1) = {pos} - {neg} = {W[y_idx]}")

def do_table(f, n):
    N = 2**n
    section("ТАБЛИЦА ИСТИННОСТИ")
    anf = tt_to_anf(f, n); anf_s = anf_str(anf, n)
    show(f, n)
    print_table_compact(f, n)

    print(f"\n  Решение: подставляем в f = {anf_s}")
    for row in range(N):
        idx = std2int(row, n)
        label = bits_std(row, n)
        xs = {}
        for i in range(n): xs[i+1] = (idx >> i) & 1
        parts = []
        for tidx in range(len(anf)):
            if not anf[tidx]: continue
            if tidx == 0:
                parts.append("1")
            else:
                bits_set = [b+1 for b in range(n) if tidx & (1<<b)]
                vals = [xs[b] for b in bits_set]
                prod = 1
                for v in vals: prod *= v
                parts.append(f"{'·'.join(str(v) for v in vals)}={prod}")
        result = " ⊕ ".join(parts)
        print(f"    f({','.join(label)}) = {result} = {f[idx]}")
    print(f"\n  Ответ: ||f|| = {sum(f)}, сбалансированная: {'да' if sum(f)==N//2 else 'нет'}")

def do_spectrum(f, n):
    W = compute_wht(f, n); N = 2**n
    section("СПЕКТР УОЛША-АДАМАРА")
    show(f, n)
    print_wht_compact(W, n)
    s = sum(W[y]**2 for y in range(N))
    print(f"\n  Парсеваль: Σ W² = {s} = 2^{2*n} {'✓' if s == 4**n else '✗'}")

    print(f"\n  Решение: W_f(y) = Σ_x (-1)^(f(x) ⊕ <x,y>)")
    nz = [(row, std2int(row, n)) for row in range(N) if W[std2int(row, n)] != 0]
    for y_row, y_idx in nz[:2]:
        show_wht_example(f, W, n, y_row)

def do_nonlin(f, n):
    W = compute_wht(f, n); N = 2**n
    section("НЕЛИНЕЙНОСТЬ")
    show(f, n)

    print(f"\n  Решение:")
    print(f"  1) Считаем спектр WHT:")
    print_wht_compact(W, n)

    mx = max(abs(w) for w in W)
    best = [(bits_std_int(y, n), W[y]) for y in range(N) if abs(W[y]) == mx]
    Nf = 2**(n-1) - mx//2

    print(f"\n  2) Находим максимум: max|W_f(y)| = {mx}")
    print(f"     достигается на y = {', '.join(b[0] for b in best)}")
    print(f"\n  3) Формула: N_f = 2^(n-1) - max|W_f|/2")
    print(f"     N_f = {2**(n-1)} - {mx}/2 = {Nf}")
    print(f"\n  Ответ: N_f = {Nf}")

def do_corr(f, n):
    W = compute_wht(f, n); K = corr_imm(W, n); N = 2**n
    section("КОРРЕЛЯЦИОННАЯ ИММУННОСТЬ")
    show(f, n)

    print(f"\n  Решение:")
    print(f"  1) Считаем спектр WHT:")
    print_wht_compact(W, n)

    print(f"\n  2) Проверяем W_f(y) = 0 по весам:")
    for w_val in range(1, n+1):
        ys = [(y, W[y]) for y in range(N) if wt(y) == w_val]
        labels = [f"W({bits_std_int(y,n)})={w}" for y, w in ys]
        ok = all(w == 0 for _, w in ys)
        mark = "✓ все 0" if ok else "✗"
        print(f"     wt={w_val}: {', '.join(labels)}  {mark}")
        if not ok and K < w_val:
            break

    print(f"\n  3) Вывод:")
    pr = sum(f) / N
    if K == 0:
        bad = [(bits_std_int(y,n), W[y]) for y in range(N) if wt(y)==1 and W[y]!=0]
        print(f"     W_f({bad[0][0]}) = {bad[0][1]} ≠ 0 при wt=1")
        print(f"     → фиксация одной переменной меняет долю единиц")
    elif K >= 1:
        print(f"     W_f(y)=0 для всех y с wt от 1 до {K}")
        bad = [(bits_std_int(y,n), W[y]) for y in range(N) if wt(y)==K+1 and W[y]!=0]
        if bad:
            print(f"     Но W_f({bad[0][0]}) = {bad[0][1]} ≠ 0 при wt={K+1}")
        print(f"     → можно зафиксировать любые {K} перем., доля ({pr}) не изменится")
    print(f"\n  Ответ: K = {K}")

def do_auto(f, n):
    r = autocorr(f, n); N = 2**n
    section("АВТОКОРРЕЛЯЦИЯ")
    show(f, n)

    print(f"\n  Решение:")
    print(f"  Формула: r_f(a) = Σ_x (-1)^(f(x) ⊕ f(x⊕a))")

    print(f"\n  1) Таблица истинности:")
    print_table_compact(f, n)

    print(f"\n  2) Вычисляем r_f(a) для каждого a:")
    for a_row in range(N):
        a_idx = std2int(a_row, n)
        a_label = bits_std(a_row, n)
        if a_idx == 0:
            print(f"\n  a={a_label}: f(x)⊕f(x⊕0)=0 всегда → r_f = {N} (= 2^n)")
            continue
        cnt_p = 0; cnt_m = 0
        lines = []
        for x_row in range(N):
            x_idx = std2int(x_row, n)
            xa = x_idx ^ a_idx
            exp = f[x_idx] ^ f[xa]
            val = (-1)**exp
            if val == 1: cnt_p += 1
            else: cnt_m += 1
            x_lbl = bits_std(x_row, n)
            xa_lbl = bits_std_int(xa, n)
            lines.append(f"f({x_lbl})⊕f({xa_lbl})={f[x_idx]}⊕{f[xa]}={exp}")
        if N <= 8:
            print(f"\n  a={a_label}: {',  '.join(lines)}")
        else:
            print(f"\n  a={a_label}: {',  '.join(lines[:4])}, ...")
        print(f"     {cnt_p}·(+1) + {cnt_m}·(-1) = {r[a_idx]}")

    print(f"\n  Ответ:")
    print(f"  {'a':>{n}}  │ r_f(a)")
    print(f"  {'─'*n}──┼──────")
    for row in range(N):
        idx = std2int(row, n)
        print(f"  {bits_std(row,n)}  │ {r[idx]:>5}")

def do_cross():
    section("ВЗАИМНАЯ КОРРЕЛЯЦИЯ")
    print("\n  --- f ---")
    f, n1 = ask_f()
    print("  --- g ---")
    g, n2 = ask_f()
    n = max(n1, n2)
    if n1 < n: f, _ = parse_anf(anf_str(tt_to_anf(f,n1),n1), n)
    if n2 < n: g, _ = parse_anf(anf_str(tt_to_anf(g,n2),n2), n)
    C = crosscorr(f, g, n); N = 2**n
    Wf = compute_wht(f, n); Wg = compute_wht(g, n)
    anf_f = anf_str(tt_to_anf(f,n),n)
    anf_g = anf_str(tt_to_anf(g,n),n)

    print(f"\n  f = {anf_f}")
    print(f"  g = {anf_g}")

    print(f"\n  Решение:")
    print(f"  Формула: C_{{f,g}}(a) = Σ_x (-1)^(f(x) ⊕ g(x⊕a))")

    print(f"\n  1) Таблицы истинности:")
    print_table_compact(f, n, "f")
    print_table_compact(g, n, "g")

    print(f"\n  2) Спектры WHT:")
    print_wht_compact(Wf, n, "W_f")
    print_wht_compact(Wg, n, "W_g")
    print(f"\n  (Связь: C_{{f,g}}(a) = (1/2^n) Σ_y W_f(y)·W_g(y)·(-1)^<a,y>)")

    print(f"\n  3) Вычисляем C(a) для каждого a:")
    for a_row in range(N):
        a_idx = std2int(a_row, n)
        a_label = bits_std(a_row, n)
        cnt_p = 0; cnt_m = 0
        lines = []
        for x_row in range(N):
            x_idx = std2int(x_row, n)
            xa = x_idx ^ a_idx
            exp = f[x_idx] ^ g[xa]
            val = (-1)**exp
            if val == 1: cnt_p += 1
            else: cnt_m += 1
            x_lbl = bits_std(x_row, n)
            xa_lbl = bits_std_int(xa, n)
            lines.append(f"f({x_lbl})⊕g({xa_lbl})={f[x_idx]}⊕{g[xa]}={exp}")
        if N <= 8:
            print(f"\n  a={a_label}: {',  '.join(lines)}")
        else:
            print(f"\n  a={a_label}: {',  '.join(lines[:4])}, ...")
        print(f"     {cnt_p}·(+1) + {cnt_m}·(-1) = {C[a_idx]}")

    print(f"\n  Ответ:")
    print(f"  {'a':>{n}}  │ C(a)")
    print(f"  {'─'*n}──┼─────")
    for row in range(N):
        idx = std2int(row, n)
        print(f"  {bits_std(row,n)}  │ {C[idx]:>5}")

def do_ai(f, n):
    N = 2**n; fbar = [1^v for v in f]
    section("АННИГИЛЯТОРЫ И AI")
    show(f, n)

    supp_f = [x for x in range(N) if f[x] == 1]
    supp_fbar = [x for x in range(N) if f[x] == 0]
    supp_f_labels = [bits_std_int(x, n) for x in supp_f]
    supp_fbar_labels = [bits_std_int(x, n) for x in supp_fbar]
    print(f"\n  f=1 на: {{{', '.join(supp_f_labels)}}}   ||f||={len(supp_f)}")
    print(f"  f=0 на: {{{', '.join(supp_fbar_labels)}}}   ||f⊕1||={len(supp_fbar)}")
    print(f"\n  Метод: ищем g ≠ 0 мин. степени, чтобы f·g=0 или (f⊕1)·g=0")
    print(f"  g должна = 0 везде, где целевая функция = 1")

    overall_ai = n + 1; overall_g = ""

    for name, target, label in [("f", f, "f"), ("f+1", fbar, "f⊕1")]:
        print(f"\n  {W_LINE}")
        print(f"  Ищем Ann({label}): g·{label} = 0")
        support = [x for x in range(N) if target[x] == 1]
        support_labels = [bits_std_int(x, n) for x in support]
        found_this = False

        for d in range(n + 1):
            monos = [idx for idx in range(N) if wt(idx) <= d]
            nm = len(monos)
            g_general = " + ".join(
                f"{coeff_label(m, n)}·{mono_label(m, n)}" if m != 0
                else coeff_label(m, n) for m in monos)
            print(f"\n  Степень {d}: g = {g_general}")
            print(f"  Подставляем точки, где {label}=1:")

            mat = []
            for x in support:
                row = []
                eq_parts = []
                for m in monos:
                    val = 1 if (x & m) == m else 0
                    row.append(val)
                    if val == 1:
                        eq_parts.append(coeff_label(m, n))
                mat.append(row)
                x_label = bits_std_int(x, n)
                print(f"    g({x_label}) = {' + '.join(eq_parts)} = 0")

            print(f"\n  Система ({len(support)} ур., {nm} неизв.) в GF₂:")

            M = [row[:] for row in mat]
            rows_count = len(M); pivots = []; r = 0
            steps = []
            for c in range(nm):
                fp = next((i for i in range(r, rows_count) if M[i][c]), -1)
                if fp == -1: continue
                if fp != r:
                    M[r], M[fp] = M[fp], M[r]
                for i in range(rows_count):
                    if i != r and M[i][c]:
                        for j in range(nm): M[i][j] ^= M[r][j]
                        steps.append(f"ур.{i+1} += ур.{r+1}")
                pivots.append(c); r += 1

            free = [c for c in range(nm) if c not in pivots]
            if steps and len(steps) <= 10:
                for s in steps: print(f"    {s}")
            elif steps:
                print(f"    ({len(steps)} шагов Гаусса)")
            print(f"  Ведущие: {', '.join(coeff_label(monos[p], n) for p in pivots)}")
            if not free:
                print(f"  Свободных нет → только g = 0")
                print(f"  ⇒ Нет аннигилятора степени {d}")
                continue
            print(f"  Свободные: {', '.join(coeff_label(monos[fc], n) for fc in free)}")

            sols = []
            for fc in free:
                sol = [0]*nm; sol[fc] = 1
                for i, pc in enumerate(pivots):
                    if M[i][fc]: sol[pc] = 1
                sols.append(sol)

            found_nontrivial = None
            for sol in sols:
                g_anf = [0]*N
                for i, m in enumerate(monos):
                    if sol[i]: g_anf[m] = 1
                gs = anf_str(g_anf, n)
                if gs != "0":
                    found_nontrivial = (sol, g_anf, gs); break

            if found_nontrivial is None:
                print(f"  ⇒ Нет ненулевого аннигилятора степени {d}")
                continue

            sol, g_anf, gs = found_nontrivial
            assigns = [f"{coeff_label(monos[i], n)}={sol[i]}" for i in range(nm)]
            print(f"\n  Решение: {', '.join(assigns)}")
            print(f"  g = {gs}")

            g_tt = mobius(list(g_anf), n)
            prod = [target[x] * g_tt[x] for x in range(N)]
            ok = all(v == 0 for v in prod)
            print(f"\n  Проверка:")
            for sl in support_labels[:4]:
                si = std2int(int(sl, 2), n)
                print(f"    g({sl}) = {g_tt[si]} {'✓' if g_tt[si]==0 else '✗'}")
            if len(support_labels) > 4: print(f"    ... (все 0)")
            print(f"  {label} · g = 0: {'✓' if ok else '✗'}")

            if d < overall_ai:
                overall_ai = d; overall_g = gs
            found_this = True; break

        if not found_this:
            print(f"\n  ⇒ Ann({label}): не найден до степени {n}")

    print(f"\n  {W_DLINE}")
    print(f"  Ответ: AI(f) = {overall_ai}")
    print(f"  {W_DLINE}")

def do_hadamard():
    section("МАТРИЦА АДАМАРА")
    m = int(input("  m (размер = 2^m): "))
    H = hadamard(m); sz = 2**m
    print(f"\n  H_{sz}:")
    for row in H:
        print("  │ " + "  ".join(f"{x:>2}" for x in row) + " │")
    print(f"\n  Решение: рекурсия H_{{2n}} = [H_n  H_n ; H_n  -H_n]")
    print(f"  H_1 = (1)")
    for k in range(1, m+1):
        print(f"  H_{2**k} = [H_{2**(k-1)}  H_{2**(k-1)} ; H_{2**(k-1)}  -H_{2**(k-1)}]")
    ok = all(
        sum(H[i][k] * H[j][k] for k in range(sz)) == (sz if i == j else 0)
        for i in range(sz) for j in range(sz))
    print(f"\n  Проверка H·Hᵀ = {sz}·I: {'✓' if ok else '✗'}")

def do_all():
    section("ВСЕ ФУНКЦИИ")
    n = int(input("  n (1-4): "))
    N = 2**n; total = 2**N
    if total > 65536: print("  макс n=4"); return
    from collections import Counter; kc = Counter()
    w_col = max(6, N)
    print(f"\n  {'вектор':<{w_col}}  K  N_f  ||f||  АНФ")
    print(f"  {'─'*w_col}──────────────────────────")
    for fid in range(total):
        fv = [(fid>>i)&1 for i in range(N)]
        W = compute_wht(fv, n); K = corr_imm(W, n); kc[K] += 1
        mx = max(abs(w) for w in W); Nf = 2**(n-1)-mx//2
        a = anf_str(tt_to_anf(fv,n), n)
        std = vec_internal_to_std(fv, n)
        print(f"  {''.join(map(str,std)):<{w_col}}  {K}   {Nf:>2}   {sum(fv):>3}   {a}")
    print()
    for k in sorted(kc): print(f"  K={k}: {kc[k]}")

def do_full(f, n):
    print(f"\n  {W_DLINE}")
    anf = tt_to_anf(f, n); anf_s = anf_str(anf, n)
    deg = max((wt(i) for i in range(2**n) if anf[i]), default=0)
    bal = "да" if sum(f) == 2**n//2 else "нет"
    print(f"  f = {anf_s}")
    print(f"  n = {n}   deg = {deg}   ||f|| = {sum(f)}   сбалансированная: {bal}")
    print(f"  {W_DLINE}")
    do_table(f, n)
    do_spectrum(f, n)
    do_nonlin(f, n)
    do_corr(f, n)
    do_auto(f, n)
    if n <= 5: do_ai(f, n)
    print(f"\n  {W_DLINE}")
    print(f"  АНАЛИЗ ЗАВЕРШЁН")
    print(f"  {W_DLINE}")

def main():
    print(f"\n  {W_DLINE}")
    print(f"  КРИПТО-КАЛЬКУЛЯТОР  булевых функций")
    print(f"  {W_DLINE}")
    while True:
        print(f"\n  {'─'*30}")
        print("  1  Полный анализ")
        print("  2  Таблица истинности")
        print("  3  Спектр WHT")
        print("  4  Нелинейность")
        print("  5  Корр. иммунность")
        print("  6  Автокорреляция")
        print("  7  Взаимная корреляция")
        print("  8  AI и аннигиляторы")
        print("  9  Матрица Адамара")
        print("  10 Все функции от n перем.")
        print("  0  Выход")
        print(f"  {'─'*30}")
        c = input("\n  > ").strip()
        if c == "0": break
        elif c == "9": do_hadamard()
        elif c == "10": do_all()
        elif c == "7": do_cross()
        elif c in ("1","2","3","4","5","6","8"):
            f, n = ask_f()
            if f is None: continue
            {"1":do_full,"2":do_table,"3":do_spectrum,
             "4":do_nonlin,"5":do_corr,"6":do_auto,"8":do_ai}[c](f, n)

if __name__ == "__main__": main()
