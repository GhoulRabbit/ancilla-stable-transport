# Ancilla-stable positivity of centred quantum transport costs

Zirun Nie · Qiuzhen College, Tsinghua University · 20 December 2026

[Paper page](https://ghoulrabbit.github.io/ancilla-stable-transport/) · [PDF](paper.pdf) · [Source](paper.tex) · [v2.0](https://github.com/GhoulRabbit/ancilla-stable-transport/tree/v2.0) · [v1.0, 6 December 2026](https://github.com/GhoulRabbit/ancilla-stable-transport/tree/v1.0)

## Ancilla dimension and negative transport costs

How negative can a centred quantum transport cost become when the ancilla grows?

For a sum of observable costs of norm at most one that passes all pure tests with an s-dimensional ancilla, the largest possible negative centred value in magnitude at level t > s is the maximum of b(r)+b(u) over positive ranks r,u ≤ t with r+u ≤ d, where b(r)=max(r−s,0)/(2sr²). A sharp rank reduction bound for ensembles gives the dimension-free loss 1/(4s²). We determine equality blocks, quantitative stability, the least exponent attaining the formula uniformly, and a pointwise formula under a spectral bound on the induced form.

In particular, switching from no ancilla to a single idle qubit allows a loss of 1/8 on three levels or 1/4 on four. Theorem 7.1 gives the least common exponent p for attaining the sharp loss for all dimensions with s fixed. Orders p at least log₂ 6 work simultaneously for all choices of s, d and t.

量子输运代价的算子范数至多为一，带 s 维辅助系统的所有纯态对都给出非负值。放大辅助系统后，最坏能降到 −1/(4s²)。当系统维数至少为 4s、辅助维数至少为 2s 时恰能达到这个值。三能级系统从无辅助到辅助一个量子比特，最多降到 −1/8，四能级系统则可降到 −1/4。文中还给出每组维数下的精确公式、等号结构和稳定性估计。

## Sums of noncommuting costs and stable positivity

Can several noncommuting quantum transport costs with exponent above two cancel each other’s negative centred costs? How large an ancilla detects all failures of stable positivity?

Yes. A finite average of conjugates can restore nonnegativity on all mixed states, even when each term has a negative pure-state witness. Ancilla-stable nonnegativity is equivalent to a positive quadratic representation. A (d−1)-dimensional ancilla suffices for pure-state tests on a d-level system and this bound is sharp. This resolves the cancellation question in open question 2 of Quantum transport cost cones and characterizes its ancilla-stable sign problem.

[Quantum transport cost cones, open question 2 and Theorem 5.2](https://www.evidencepress.org/releases/quantum-transport-cost-cones/) · [De Palma and Trevisan on quantum transport with channels](https://doi.org/10.1007/s00023-021-01042-3) · [Bunth on Hilbert–Schmidt frame operators](https://arxiv.org/abs/2607.08298) · [Bunth et al. on order-p costs](https://arxiv.org/abs/2501.08066)

## 非交换量子输运代价的稳定正性与辅助维数

指数大于二时，分别取过负值的非交换量子输运代价能否通过求和变成处处非负？需要几维辅助系统才能检出所有不稳定情形？

可以，有限个酉共轭项的和可对所有混合态保持非负。对任意辅助系统都非负，等价于原代价能写成二次代价的正和。对 d 能级系统，检验带 d−1 维辅助系统的纯态就够了，每一层维数界都是严格的。文中区分原系统的符号问题和辅助系统下的稳定符号问题。

## Verification

[Lean sources and scope](lean/README.md) · [Axiom report](lean/verification.txt)

The 50 Lean statements include the rank reduction estimate under explicit hypotheses on the translated convex function and the spectral data of the contact ensemble. See the paper for the existence and matrix arguments, stability and sharpness.

Run `python checks/examples.py` with Python 3.10 or later to reproduce [the example output](checks/examples.json) with the standard library. Gaussian integer arithmetic reconstructs the three Pauli costs, checks all 81 and 256 entries in the three- and four-level examples and evaluates both losses. Separate finite tests cover rank optimization, spectral rounding and the small odd-rank comparisons.

Astra, an AI assistant from OpenAI, developed the constructions and proofs, searched the literature, wrote the manuscript and prepared and ran the partial formal checks.

## Citation

Zirun Nie. Ancilla-stable positivity of centred quantum transport costs. Preprint, version 2.0, 20 December 2026. https://github.com/GhoulRabbit/ancilla-stable-transport/tree/v2.0

[Citation file](CITATION.cff) · [Related work on mixed marginals](https://ghoulrabbit.github.io/mixed-quantum-transport-tests/)

PDF SHA-256 `5a0c3f1ec9e36938f688d28e42b7260446e02ef60f6b86f8dda4bca6743e41dc`
