# Statement guide

This guide links the [research note](Prescribed.md) to its Lean statements. The 21 source files are the transitive import closure of `FibreVector`, `GridExcess` and `LiftCount`.

## §§1–2. Construction and irreducibility

In [Prescribed.lean](Prescribed.lean), `Deletion.GridCover.prescribed` proves that for every $u≥2$ and $w≥1$ there is a threshold such that for every $k$ at least that threshold and $1≤z≤w$, one input set $D$, one modulus $e$ and one split family $m$ work for **every** $z$-element subset $Y$ of $\{0,\ldots,w-1\}$. The residues of the input may vary with $Y$.

* [Foundations.lean](Foundations.lean) defines `Deletion.IRR`. All moduli exceed one. The assignment covers all integers. No proper subset covers even after arbitrary reassignment. The set has size $k$, period $N=ew$ and $F(N)+w=k+F(w)$.
* [GridExcess.lean](GridExcess.lean) proves `firstParameters` for the first two primes $\ell<R$ above $\max(u,w,2)$. With $L=\operatorname{lcm}(1,\ldots,R-1)$, `prescribedAt` uses [the explicit threshold](Prefix.lean) $(w+u)F(L)+(R-1)+w$. It works for any admissible prime pair.
* [Prefix.lean](Prefix.lean), [Grid.lean](Grid.lean) and [GridCover.lean](GridCover.lean) prove the obstruction to deleting rows. [GridFamily.lean](GridFamily.lean) proves `fixedFamily` including $w=1$. The row $0\bmod e$ alone covers $et$ exactly when $t\bmod w$ belongs to $Y$.
* [FreshSplit.lean](FreshSplit.lean) proves legality, including distinctness and freshness of the split moduli. Rows use their residue labels as indices. Identity order suffices for existence.
* [GridExcess.lean](GridExcess.lean) proves `compositeExcess`. For composite $w$, every single deletion has more rows than the digit weight of the surviving period. Apply `IRR.minimal` for the constructed inputs.

**Coprimality clarification.** The chosen $u$ divides $L$ since $u<R$, so it also divides $e=RL^{w+u}2^{k-k_0}$ and $N$. The result applies under a definition that permits arbitrary gcd. It does not construct an input satisfying the extra requirement $\gcd(u,N)=1$. The statement in §1 makes this explicit in v0.2.0.

## §3. Counts for a displayed assignment

Write $g=\gcd(u,w)$. The following counts concern removal of one new row while all other residues stay fixed. They do not imply irreducibility of the split output.

| Entry point | Conclusion |
|---|---|
| [Residues.Split.count](Essential.lean) | The number of indispensable new rows is $(u/g)\lvert Y\bmod g\rvert$. The split hypotheses model the selected residue after translation to zero. |
| [Residues.Split.liftCount](LiftCount.lean) | Among representatives $0≤x<euw$, a label $b<u$ has $g$ times the size of its corresponding fibre in private points. |
| [Prescribed.exact_range](Prescribed.lean) | Exactly the counts $(u/g)t$ occur for $t≤g$, $t≤z$, $z≤(w/g)t$. The last inequality expresses the ceiling bound without rounding. |
| [Prescribed.fibreSizes](FibreVector.lean) | All nonnegative integer fibre sizes summing to $z$ and bounded by $w/g$ occur on the same modulus sets. |

## §4. Example

[Residues.Example120.fullExample](GridCover.lean) proves irreducibility, cardinality eleven and period 120. [Example120.lean](Example120.lean) gives the two assignments with private sets $\{0,1\}$ and $\{0,2\}$. Splitting 30 into 4 and 60 gives two and one indispensable new rows respectively, in either orientation.

The historical Python and JavaScript tests and their reported case counts are outside this formalization. The additional condition $k=F(N)+1$ for composite $w$ remains outside this construction.
