# Erdős 125 · Positive upper density

**Ali Al-Keldi**

Let $A$ be the set of nonnegative integers whose base-three digits are all
0 or 1. Define $B$ the same way in base four. The sumset $S=A+B$ has
**positive upper natural density**.

$$
\limsup_{N\to\infty} \frac{|S\cap[0,N)|}{N} > 0.
$$

For some fixed $c>0$ and arbitrarily large $N$, at least $cN$ distinct
integers below $N$ can be written as $a+b$ with $a\in A$ and $b\in B$.

## Proof idea

The sums $4+0$, $3+1$, and $0+4$ all give the same element of $S$.
How often do two independently chosen pairs give the same sum?

Fix $N=3^m$. Choose $m$ base-three digits for $a$ and
$\lfloor\log_4 N\rfloor$ base-four digits for $b$. Choose each digit
independently, with 0 and 1 equally likely. Both summands are less than
$N/2$, so every sum lies below $N$.

Let $p_m$ be the probability that two independent draws give the same
sum. By Cauchy–Schwarz, at least $1/p_m$ distinct sums occur. It suffices
to bound $N p_m$ by a fixed constant for arbitrarily large $m$.

Fourier analysis expresses $N p_m$ as a sum over frequencies. Subdividing
this sum bounds $\log(N p_m)$ by contributions from digit positions.
Averaging over $m$ controls the final positions for arbitrarily large $m$.

We group the remaining positions by the minimum number $r$ of rounding
corrections needed across both bases. A counting argument gives
$O(e^{r/3200})$ positions in each group. An entropy estimate bounds each
contribution by $O(e^{-r/1600})$. Multiplying the bounds leaves a
convergent geometric series.

## Verification

[Challenge.lean](Challenge.lean) states the theorem.
[Solution.lean](Solution.lean) proves `Erdos125.positive_upper_density`.

On Linux with Elan and Bubblewrap installed, run these commands from the
repository root.

```sh
lake exe cache get
lake build Challenge Solution
lake env leanchecker -v Solution
lake comparator --paranoid
```

The challenge uses one intentional `sorry`. Comparator checks that the
proof matches the statement and uses only `propext`, `Classical.choice`,
and `Quot.sound`.

---

© 2026 Ali Al-Keldi · [Apache 2.0](LICENSE) · [Citation](CITATION.cff)
