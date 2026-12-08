# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Atashpendar–Mestel–Roscoe–Ryan on asymptotic entropy maximization by alternating deletion outputs

## Original statement

    For a uniformly random binary input $y$ of length $n$, transmit it through an independent deletion channel and observe a binary output $x$ of length $m$. Let $\omega_x(y)$ count the increasing $m$-position masks in $y$ that yield $x$. The posterior input law and its Shannon entropy in bits are
    $$
    p_{n,x}(y)=\frac{\omega_x(y)}{\binom{n}{m}2^{n-m}},\qquad
    H_n(x)=-\sum_{y\in\{0,1\}^n}p_{n,x}(y)\log_2 p_{n,x}(y).
    $$
    Use $0\log_2 0=0$. Let $a^{(m)}$ be the length-$m$ prefix of $1010\ldots$. Does the alternating output maximize this entropy for every fixed positive output length and all sufficiently large input lengths? In symbols, does
    $$
    \forall m\ge1\;\exists N\ge m\;\forall n>N\;\forall x\in\{0,1\}^m,
    \quad H_n(x)\le H_n(a^{(m)})
    $$
    hold? The two alternating outputs have equal entropy by simultaneous bit complementation of inputs and outputs.

## Source or original work

    Arash Atashpendar, David Mestel, A. W. Roscoe and Peter Y. A. Ryan. A Proof of Entropy Minimization for Outputs in Deletion Channels via Hidden Word Statistics. arXiv:1807.11609v1 (30 July 2018). DOI 10.48550/arXiv.1807.11609. Section V, printed and PDF p. 10, second sentence. Equations (1)–(3), p. 4, define the entropy. Theorem IV.6, p. 9, gives the eventual-in-n quantifier pattern.

## Definitions and assumptions

    The input is uniform on $\{0,1\}^n$. Conditional on retaining $m$ positions, the deletion mask is uniform among the $\binom{n}{m}$ possible masks. The positive integer $m$ is fixed before the threshold $N$ is chosen.
