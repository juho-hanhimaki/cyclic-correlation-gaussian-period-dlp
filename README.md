# Multiplicative-Shift Cyclic Correlation and Bipartite Fourier Grids for Pairing Target-Group Discrete Logarithms

**Author:** Juho Hanhimäki (Independent Researcher, Tampere, Finland)  
**Email:** `hi@hellkama.eu`  
**ORCID:** [0009-0009-7570-8242](https://orcid.org/0009-0009-7570-8242)  
**Paper PDF:** [cyclic_correlation_gaussian_period_dlp.pdf](https://github.com/juho-hanhimaki/cyclic-correlation-gaussian-period-dlp/blob/main/cyclic_correlation_gaussian_period_dlp.pdf) *(streamlined 24-page IACR ePrint edition)*  
**Live Full-Scale Validations (`ecdlp.live`):**
- **`BLS12-184`** (124-bit $r$, 2,203-bit exact $\mathbb{F}_{p^{12}}$, single cloud CPU VM, 6.46 h / \$34.63): [juho-hanhimaki/bls12-184-campaign](https://github.com/juho-hanhimaki/bls12-184-campaign) · [Writeup (`hellkama.eu/bls12-184`)](https://hellkama.eu/bls12-184)
- **`BN-128`** (128-bit $r$, $\approx 2^{63.8}$ Pollard's $\rho$, 1,525-bit exact / 1,536-bit nominal $\mathbb{F}_{p^{12}}$, 15 cloud CPU VMs with live Freeze-and-Stream, 10.05 h / \$114.50): [Writeup & Verifier (`hellkama.eu/bn-128`)](https://hellkama.eu/bn-128)

This repository contains the LaTeX source, bibliography, compiled PDF, and zero-dependency arbitrary-precision (`BigInt`) Node.js verification scripts for:

> **Multiplicative-Shift Cyclic Correlation and Bipartite Fourier Grids for Pairing Target-Group Discrete Logarithms**

## Quick Verification

Requires only **Node.js $\ge 18$** (zero npm dependencies, zero mocked arithmetic; runs in ~2–5 s):

```bash
node scripts/run_all.js
# or: npm test
```

Individual suites can also be run standalone:

```bash
node scripts/verify_algebra_and_recovery.js   # or: npm run verify:algebra
node scripts/verify_curves_and_primes.js      # or: npm run verify:curves
node scripts/reproduce_tables.js              # or: npm run verify:tables
```

### What `scripts/run_all.js` Verifies

Shared arithmetic/NTT/field primitives live in `scripts/lib/math.js` and static curve / explicit CRT prime datasets live in `scripts/lib/curves_data.js`. The facade `scripts/verify_algebra_and_recovery.js` orchestrates the five `scripts/lib/verify_*.js` modules below, followed by `scripts/verify_curves_and_primes.js` and `scripts/reproduce_tables.js`. *(Note: The verification suite preserves full coverage of both the streamlined ePrint manuscript—Sections 2–6 and Tables 1–3—and extended archival datasets from the initial 45-page technical report, including GPU HBM deployment blueprints, explicit 62-bit/50-bit CRT prime sets, and supplementary obstruction checks.)*

| Script / Module | Verified Claims (24-Page ePrint Edition + Archived Tech Report Checks) |
| :--- | :--- |
| `scripts/lib/verify_prelim.js` | **Lemma 2.1:** Hermitian orthogonality and $\max_{\gamma\neq 1}\rho(\gamma) \le \rho_0$. **Prop. 2.2:** Monogenic index $\lvert\mathrm{disc}(f_H)\rvert = 77^2 \cdot 19^5$ and $v_7([\mathcal{O}_{K_H} : \mathbb{Z}[\eta_1]]) = 1 \ge 1$ colliding pair on $(r=19, p=7, d=3)$, plus empirical BN-like vs. BLS-like scaling audit. *(Archived tech report: matrix orthogonality $M^2 = rP_{-1}-dJ$, Variance–Parseval equality, and Gauss-sum eigenvalues $\tau(\chi)$.)* |
| `scripts/lib/verify_engine.js` | **Thms. 3.1 & 3.2 + Prop. 3.5:** Frobenius-folded hybrid-split 3-prime Explicit-CRT RNS asserting exact agreement between IEEE-754 `float64`, packed 2-byte `Q4.12` rounding, and zero-cost Montgomery $R_{\mathrm{M}}^{-2}$ cancellation on $k=3, p=701 \equiv 5 \pmod 6$, odd $d=27$ ($\gcd(n,k)=3$, 0/27 errors), nontrivial $\kappa \equiv 2 \pmod 3$, and adversarial `Q4.12`/`Q5.11`/62-bit RNS stress tests. **Thm. 3.6(1) & Prop. 3.7:** Exhaustive 216/216 even-$d$ mirror involutions ($C_4, P_3, K_{1,1}$) and planted single-tile $K_{1,1}$ recovery of $a = 314{,}159$. **Lemmas 3.9–3.10:** Unsigned, centered signed-digit free-inversion, and BLS12 base-$u$ combs + exhaustive 27/27 $h \in H$ Comb-Frobenius Direct Torsor-BSGS ($m'=3$, zero variable-base exponentiations). **Thm. 4.2 + Rem. 4.3 + Cor. 4.5:** Multi-shift 3-prime RNS, Algorithm 2 escalation (flood / clean-miss / $L_{\mathrm{BSGS}}$-clamping for $b_{\mathrm{esc}} \in \{2, 4\}$), zero-sentinel recovery, and 1-tile adaptive precomputation. |
| `scripts/lib/verify_kummer.js` | **Prop. 3.5 & Lemma 3.10:** $\le 14$-mul Kummer $\sigma^2$-eigenbasis tower-to-normal and tower-to-dual conversion across all 12 Frobenius shifts in $\mathbb{F}_{43^{12}}$ (sparse $\xi \le 14$, dense $\xi \le 24$, plus $p \equiv 1 \pmod{12}$ $\mathbb{F}_{37^{12}}$); $k=24$ ($p\equiv 1\pmod{24}$) $\le 36$-mul tower and $\le 24$-mul pure Kummer $\mathbb{F}_{73}[y]/(y^{24}-5)$ conversion; instrumented $y^1$-pivot $\mathrm{Canon}_{\mathrm{Gal}}$ ($k \in \{3, 12, 24\}$, $\le 6, 23, 53$ $\mathbb{F}_p$-muls + $c_1{=}0$ fallback) and 0-mul trace $c_{0,0}$. |
| `scripts/lib/verify_combinatorics.js` | **Thm. 3.2 & Rem. 3.4:** Genuine 3-level split $n = 2 \times 5 \times 3 = 30$ (prime cyclic Rader-4 NTT on $n_{1b}=5$ + padded $P=8$ inner NTT on $n_2=3$ in $\mathbb{F}_{1801}[Y]/(Y^{30}-\zeta_3)$), padded 3-smooth Rader-12 / Rader-24 DFTs, pure non-smooth prime-$n$ power-of-2 linear NTT folding ($n_1=1, n=13, P=32$, 0/39 errors), nontrivial $\kappa \equiv 2 \not\equiv \bar{\kappa} \equiv 5 \pmod 9$, and partial-Frobenius $k_0 = \gcd(k,d) < k$ invariance. **Thm. 3.6(1), Prop. 3.7 & Thm. 4.2:** Exact $K_{1,1}$ coset multiplicity spectra on $r = 100{,}000{,}081$, character-moment hierarchy $\mathfrak{m}_2 = T_3(H,1)-d$ and $\mathfrak{m}_4 = N_4(H) \ge (T_3(H,1)-d)^2$ across 4 groups, zero-sentinel norm $\sum\lvert\eta_c - d\rvert^2 = r(d+1)$, and $4\times 32\times 4$ 128-bit lazy spectral GEMM ($q < 2^{62}$). *(Archived tech report: DFT frequency-block minors, Berlekamp–Massey recurrence degrees, $\mathbb{F}_7$-cyclic code generator $g_{c_1}(X)$, and nonsplit Cartan norm shells.)* |
| `scripts/lib/verify_benchmarks.js` | **Section 6.1 Small-Scale Blind Pairing DLP Recoveries:** (i) **42.23-bit $k{=}3$** ($r = 5{,}167{,}799{,}685{,}121$, $d=12{,}288$, $n=4{,}096$): blindly recovers unplanted $a = 3{,}141{,}592{,}653{,}589$ via 1-slot rolling Zig-Zag $\mathcal{Z}_\infty$ (4 tiles, ~0.4 s), Freeze-and-Stream (2 frozen + 1 streaming tile, ~0.25 s), and batched $K_{2,2}$ streaming; (ii) **Full-Stack 36.51-bit $k{=}12$ BLS12** ($u=559$, $r=\Phi_{12}(u)=97{,}644{,}062{,}881$, $p=53.17$b $\equiv 7 \pmod{12}$, $d=3{,}120=12{\times}4{\times}5{\times}13$): wires 14-mul Kummer, signed free-inv comb, 3-level Rader-4/$P{=}32$, 3-prime `Q4.12`, 1-slot Zig-Zag, and $m'{=}17$ 0-mul-trace BSGS to blindly recover $a = 31{,}415{,}926{,}535$ in 3 tiles (1 BSGS check, ~1 s). |
| `scripts/verify_curves_and_primes.js` | **Table 1 & Section 5 Memory Collapse:** Verbatim `ecdlp.live` primes $(p, r)$ (deterministic Pocklington–Lehmer primality certificates for all 7 orders $r$, Baillie–PSW strong-Lucas PRP for large $p$), $p \bmod 12$, $k = \mathrm{ord}_r(p)$, smooth-$(r-1)$ factorizations, ideal $r^{1/3}$, and representative $<10\text{ GB}$ HBM divisors $d$. **Explicit CRT Prime Sets (archived in `scripts/lib/curves_data.js`):** Deterministic Miller–Rabin primality and $\mathrm{lcm}(k n_1, P, r_{\mathrm{Rader}}) \mid (q_s - 1)$ divisibility for all **30 explicit 62-bit GPU-HBM CRT primes** (`6.21 GB`, `8.61 GB`, `9.21 GB` HBM) and all **8 explicit 50-bit CPU-L3 CRT primes** (`BLS12-184` `CAND_730B_P20`, $\log_2 \Pi_{\mathrm{CRT}} = 399.53$, $\Pi_{\mathrm{CRT}}/(2\,\mathrm{RMS}) = 2^{15.40}$). *(Archived tech report: rigid pairing-family CM constructions for BW-$\Phi_9/\Phi_{18}/\Phi_{36}$, KSS18, and KSS16 irreducibility.)* |
| `scripts/reproduce_tables.js` | **Table 2 & Section 5:** Uniform 64-bit hardware multiplication comparison (charging basis conversion, size-$k$ DFT, twists, modular folding, and Botrel streaming CRT) + shared-denominator ($3.60\times$--$6.06\times$) and combined shared-denominator + half-size cyclic streaming ($2.97\times$--$5.01\times$) sensitivity checks; `Ours L=1` online $K_{R,R}$ Las Vegas stopping work ($4.07\times$--$6.91\times$); `Ours Uncond.` ($1.61\times$--$2.23\times$, $254\times$--$12{,}026\times$ `algDRAM`) and exact-`BigInt` discrete-divisor audit ($\le 0.04$-bit gap); Lemma 3.10 BSGS speedups ($15.8\times$--$115.2\times$ vs. Karabina; $10.5\times$--$64.2\times$ vs. Galbraith–Scott); and **Section 6.2 / Table 3** `BLS12-184` analytical constants. *(Archived tech report: `<10 GB` GPU HBM dual-schedule blueprints, single-4 TB SSD `CP3-240` Freeze-and-Stream ledger, and `CP3-240` precomputation metrics.)* |

## Full-Scale Cryptanalytic Validations (`BLS12-184` & `BN-128`, Section 6)

Beyond the zero-dependency Node.js verification suite above, two full-scale live breaks on `ecdlp.live` validate the framework at real cryptanalytic scale:

1. **`BLS12-184` (Section 6.2 — Single Cloud CPU VM, 124-bit $r$, 2,203-bit exact $\mathbb{F}_{p^{12}}$):** Permanently frozen C++23 artifact ([`bls12-184-campaign`](https://github.com/juho-hanhimaki/bls12-184-campaign), `binary_sha256: d43935fcf8c28ddd...`) on 1× Azure Spot `Standard_L160iaos_v5` (80 Zen 5 cores, 1,024 GiB RAM, 138.24 TB NVMe RAID-0): UTC `2026-12-19`, `drand` round `34945012`, Rank 1 (`#3637`), solved in **6h 27m 20.4s (`6.46` h)** for **`$34.63` Spot** across **3 tiles** (`CAND_730B_P20`, $d = 2^{39.411}$, `P = 2^20` 16 MiB L3 pair, `8 × 50`-bit CRT, `b = 28` 384 GiB comb, `463.65 GiB` peak RAM, `95.68 TB` peak NVMe, `718.37 TB` block-layer I/O, `32` BSGS checks in `17.82 s`).
2. **`BN-128` (Section 6.3 — 15-VM Distributed CPU Cluster, 128-bit $r$, $\sqrt{\pi r/2} \approx 2^{63.8}$ Pollard's $\rho$, 1,525-bit exact / 1,536-bit nominal $\mathbb{F}_{p^{12}}$):** Distributed 15× Azure Spot `Standard_L32aos_v4` cluster (240 Zen 4 cores, 3.69 TiB usable RAM, 345.45 TB aggregate NVMe, `$0.00` intra-AZ LAN; writeup and standalone 36-line Python verifier at [`hellkama.eu/bn-128`](https://hellkama.eu/bn-128)): UTC `2026-12-22`, `drand` round `35031412`, First Blood & All-Time Record (`#3829`), solved in **10h 02m 43.4s (`10.05` h)** for **`$114.50` Spot** across **6 tiles** ($\mathbb{E}[M] = 5.23$, `CAND_2619B_P20x25`, $d = 2^{41.252}$, `6 × 48`-bit CRT, `b = 28` signed + BSGS combs [`99.8 GiB`/VM], exercising live **Freeze-and-Stream** on Tiles 4–5 with `M_0 = 4`, `311 TB` aggregate peak NVMe, `3.71 PB` NVMe I/O, `1.38 PB` LAN payload, `324` parallel BSGS checks in `20.37 s`).
- **Scope:** Both runs are subgroup-based $O(r^{1/3}\log r)$ target-group plain-DLP demonstrations exploiting $12 \mid d \mid (r-1)$ — distinct from generic prime-field ECDLP records (112–114 bits) and from `dldb.loria.fr`-style general finite-field NFS/TNFS records independent of $r - 1$ smoothness.

## Rebuilding the Paper PDF

Requires a standard TeX distribution (`pdflatex` + `bibtex` with `urlbst` for `\bibliographystyle{alphaurl}`, included in full MiKTeX / TeX Live):

```bash
pdflatex cyclic_correlation_gaussian_period_dlp.tex
bibtex cyclic_correlation_gaussian_period_dlp
pdflatex cyclic_correlation_gaussian_period_dlp.tex
pdflatex cyclic_correlation_gaussian_period_dlp.tex
```

## License

Code and verification scripts (`scripts/`) are released under the [MIT License](LICENSE). All rights in the manuscript text (`*.tex`, `*.bib`) and compiled PDF (`*.pdf`) remain with the author unless explicitly stated otherwise.
