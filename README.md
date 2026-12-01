# Non-Abelian Gauge-Covariant Brouwer Theory & Clifford–Radon–Hurwitz Bott Periodicity

Formal Lean 4.36.0 proofs, AST-audited zero-float exact Python verification suite, and manuscript source for:

> **Lluis Eriksson**, *Non-Abelian Gauge-Covariant Brouwer Theory: Universal $d$-Independent $k^{4/3}$ Bounds, Clifford–Radon–Hurwitz Bott Periodicity, and Strict Gauge-Rank Non-Monotonicity* (2026).

## Highlights

1. **Universal $d$-Independent Gauge-Covariant Brouwer Inequalities:** For every finite simple graph $G = (V, E)$, every gauge rank $d \ge 1$, and every unitary connection $U : \vec{E}(G) \to U(d)$:
   - Exact $k = 1$ zero-excess: $\frac{1}{d} S_d(L_U(G)) \le \lambda_1(Q(G)) \le m + 1$ (and zero excess for $n \le 3$, all $k, d$).
   - Four-line edge-count law: $\frac{1}{d} S_{kd}(L_U(G)) \le m + \binom{k+1}{2} + \frac{3}{4} k^{2/3} m^{1/3} - \frac{k}{2} - \frac{k^2}{2n}$.
   - Explicit $(n,m,d)$-independent rank-$k$ ceiling: $\frac{1}{d} S_{kd}(L_U(G)) \le m + \binom{k+1}{2} + \frac{3}{2^{7/3}(1-\varepsilon)^{2/3}} k^{4/3} + \frac{k}{\varepsilon} - \frac{k}{2}$ for all $\varepsilon \in (0, 1)$, establishing gauge-rank invariance of the universal constant $3/2^{7/3}$.
2. **Exact Clifford–Radon–Hurwitz Bott-Periodicity Classification ($r = 2$, $k = n - 2$):**
   - Complex $U(d)$ (realizable in $SU(d)$ for $d \ge 2$): attains the Welch–Brouwer ceiling on $K_n$ **if and only if** $n \le 2\nu_2(d) + 4$ (Complex Bott period 2).
   - Real $O(d)$: attains the Welch–Brouwer ceiling on $K_n$ **if and only if** $n \le \rho(d) + 2$ (Real Radon–Hurwitz Bott period 8).
   - Exact Period-8 Real–Complex Bott Resonance: $n_{\max}^{U(d)} - n_{\max}^{O(d)} \in \{1, 2, 2, 0\}$ according to $\nu_2(d) \bmod 4$, vanishing at $d = 8, 24, 40, \dots, 128, \dots$.
3. **Strict Gauge-Rank Non-Monotonicity:** $SU(2)$ strictly beats every odd-rank group $U(2m+1)$ (including $SU(3)$) on $K_5$ ($k=3$) and $K_6$ ($k=4$).
4. **Exact Zero-Float Certificates:**
   - $K_4$ ($U(1)$ vs $\mathbb{Z}_2$) over $\mathbb{Z}[i]$ ($A_U^2 = 3 I_4$, $6 + 2\sqrt{3} > 7 + \sqrt{5}$).
   - $K_5$ ($SU(2)$) over $\mathbb{Q}(\sqrt{6}, i)$ and $K_6$ ($SU(2)$) over $\mathbb{Q}(\sqrt{2}, \sqrt{5}, i)$.
   - $K_{10}$ ($SO(8, \mathbb{Z}[\frac{1}{2}])$) purely dyadic rational octonionic connection (denominators $\le 16$, $(2 L_U - 21 I_{80})(L_U - 3 I_{80}) = 0$, exact excess $+3$).
   - Real $\mathbb{Z}_2$ Kerdock MUB family on $K_{2 \cdot 2^{3s}}$ ($s \ge 2$) achieving exact excess $\frac{3}{2} 2^{2s}(2^s - 1)^2$ (certified at $K_{128}$ with exact excess $216$).

## Reproduction

```bash
# 1. Verify standalone Lean 4.36.0 core (0 sorry, 0 warnings, 0 Classical.choice)
lean -DwarningAsError=true lean/CliffordBrouwerCore.lean

# 2. Run AST-pure zero-float exact Python verifier and pytest suite
python python/verify_clifford_brouwer.py
pytest -v python/test_clifford_brouwer.py
```

## License

- Code and Lean 4 formalization: **MIT**
- Manuscript (`paper/main.tex`): **CC-BY-4.0**
