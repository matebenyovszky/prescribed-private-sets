# Prescribing all private points of one congruence in an irreducible covering set

Máté Benyovszky · Research note · v0.2.0 · 15 December 2026  
[ORCID](https://orcid.org/0009-0001-5301-6140) · [Research process and scope](README.md#research-process)

## 1. Statement

A set of distinct integers greater than one is **irreducible** if a choice of one residue per modulus covers the integers and no proper subset can cover, even after arbitrary reassignment. Fix such a cover of period $N$ (the lcm of all moduli) and a row $a\bmod e$. Its private set is
$$
Y=\{y\in\mathbb Z/w\mathbb Z:\ a+ey\text{ is covered by this row alone}\},
\qquad w=N/e.
$$
Fix an integer representative for $a$. We use $a=0$ throughout the construction.

**Theorem.** Fix $u\ge2$ and $w\ge1$. For every sufficiently large $k$ and every nonempty $Y\subseteq\mathbb Z/w\mathbb Z$ there exists an irreducible set of $k$ moduli and a covering assignment for which the row $0\bmod e$ has precisely this private set and $N=ew$. The row admits a split of the type in [E. Öztürk, Problem 10.2, p. 13](https://doi.org/10.13140/RG.2.2.16138.63684), with $u$ distinct fresh moduli. For fixed $u,w,k$ and $|Y|$, even the **input moduli** and the **split moduli** can be held fixed while $Y$ varies. Only residues need change. Here $u\mid L\mid e\mid N$ with $L$ defined below. The construction therefore applies when common factors are permitted, including definitions that also allow coprime inputs. It does not impose $\gcd(u,N)=1$.

Write $F(n)=\sum_{p\mid n}v_p(n)(p-1)$. Choose the first two primes $\ell<R$ strictly above $\max(u,w,2)$, and put $L=\operatorname{lcm}(1,\ldots,R-1)$. One explicit threshold is
$$
k_0=(w+u)F(L)+R-1+w .
$$
We obtain $k=F(N)+w-F(w)$. The excess over the digit lower bound is $w-1-F(w)$. For composite $w$ this construction does not settle the same prescription problem under the additional constraint $k=F(N)+1$.

**Relation to earlier work.** The prefix below is a particular choice of the digit tags in [Paratelligent Research Agent and Jeff Pickhardt, *Irreducible Covering Sets*, §5, pp. 8–9](https://paratelligent.com/research/papers/irreducible-covering-sets-a-solution-of-erds-problem-1189-N4zQ0x6W/pdf). Their Lemma 3.1 certifies irreducibility when every proper subset $T$ has $|T|\le F(\operatorname{lcm} T)$. For composite $w$ the sets constructed here cannot satisfy that sufficient condition. Indeed $w-1>F(w)$ by expanding the product of the prime factors with multiplicity as a product of $1+(p-1)$. Thus deleting any one row leaves $k-1>F(N)$ moduli, and the remaining lcm divides $N$. The grid argument below supplies the necessary irreducibility proof in this regime.

## 2. Proof

**A prefix with one hole.** Put $s=k-k_0$, $M=L^{w+u}2^s$ and $e=MR$. First construct $F(M)$ rows with moduli dividing $M$ which miss only zero modulo $M$. Build the period from 1 to $M$, one prime factor at a time in increasing order. When the current period is $P$ and the next prime is $p$, let $v=p^{v_p(P)}$. For each $1\le t<p$ use modulus $pvt$ and impose
$$
x\equiv tv\pmod{pv},\qquad x\equiv0\pmod t.
$$
These are compatible because $t$ is prime to $p$, and $t\mid P/v$ since all smaller primes have already been processed with their prescribed powers. The moduli are distinct within a step. Each has a higher $p$-valuation than any earlier modulus. Among the $p$ lifts of zero modulo $P$, precisely the nonzero lifts are now covered. Replace $P$ by $pP$.

For arbitrary reassignment, even after deleting some prefix rows, each missed point has at least one missed lift. Indeed each row of this step meets at most one lift, by its $p$-valuation. Omitting a row leaves at least two lifts of each previously missed point. Starting with the one residue modulo 1, the prefix must always miss at least one point modulo $M$, and must miss at least two if any prefix row is absent.

**A grid over the hole.** Over $0\bmod M$ write $x=Mc$. Modulo $MRw$ the pair
$$
(i,j)=(c\bmod R,c\bmod w)
$$
runs through the full $R$ by $w$ grid because $R$ is prime to $w$. Use the following $R-1$ lines.

* The distinguished row $0\bmod MR$ covers $i=0$.
* For $2\le i<R$, the row $Mi\bmod Ri$ covers exactly the line of first coordinate $i$ on the grid. Indeed $i$ divides $L$ and therefore $M$, while $R$ is prime to $M$.

The missing line has first coordinate 1. Choose any bijection $\lambda:\mathbb Z/w\mathbb Z\to\{1,\ldots,w\}$. For each $y$ put
$$
d_y=\frac{Mw}{\ell^{\lambda(y)}}\begin{cases}
 R & y\in Y,\\
 1 & y\notin Y .
\end{cases}
$$
Use the row $Mc_y\bmod d_y$, where $c_y\equiv Ry\pmod w$ and $c_y\equiv1\pmod R$ if $y\in Y$. On the grid this row fixes $j=Ry\bmod w$ and, precisely when $y\in Y$, additionally fixes $i=1$. This follows by cancellation since $\ell$ is prime to $Rw$. Every point on the missing line is covered. On $0\bmod e$ the point $ey$ has coordinates $(0,Ry)$, so it remains private exactly when $y\in Y$.

For fixed $z=|Y|$ take $\lambda(Y)=\{1,\ldots,z\}$. The resulting set of moduli then depends only on $z$, with the same $M$ and $e$.

**Irreducibility for arbitrary residues.** Consider any subfamily with any covering choice of residues. Above a residue $b\bmod M$ missed by the prefix write $x=b+Mc$. A line row, if compatible with $b$, fixes one value of $i$. A column row, if compatible, fixes one value of $j$, and a restricted column also fixes one value of $i$. These facts follow by dividing each modulus $d$ by $\gcd(d,M)$, yielding $R$, $w$ or $Rw$, respectively. The argument includes $w=1$.

At least one first coordinate is missed by the at most $R-1$ lines. Covering its $w$ points requires all $w$ columns to be active and their second coordinates to be distinct. One column is restricted since $Y$ is nonempty. At its second coordinate all the other columns miss and this column can hit just one first coordinate. Thus all $R-1$ lines must be active. This finite argument is formalized in [Grid.lean](Grid.lean).

In particular the distinguished row modulo $MR$ must meet the fibre over **every** $b$ missed by the prefix. A single such row projects to just one residue modulo $M$. The prefix therefore misses exactly one point, and the prefix argument forces every prefix row to be present. All indices are necessary.

**Distinctness and split.** Prefix moduli divide $M$. Line moduli contain $R$, and their labels $M,2,\ldots,R-1$ are distinct. Write $A=v_\ell(M)\ge w+u$. Column moduli have distinct $\ell$-valuations from $A-w$ through $A-1$. When $w>1$ a column exceeds the valuation of $M$ at each prime of $w$, unlike any prefix or line modulus. When $w=1$ the sole column contains $R$ and has $\ell$-valuation $A-1$, whereas the lines have valuation at most $v_\ell(L)<A-1$ or exactly $A$. Every modulus divides $MRw$, and the distinguished row and any column together have lcm $MRw$.

Let $D$ be the part of $e$ supported on primes dividing $u$, $E=e/D$. Use the $u$ divisors
$$
H=(1,\ell,\ldots,\ell^{u-2},E)
$$
with just $1,E$ for $u=2$. Split into rows $eb_i\bmod uDH_i$ for a permutation of the residues $b_i$ modulo $u$. They cover the distinguished row because $E/H_i$ is prime to $u$. Each new modulus has increased valuation at the primes of $u$ relative to $e$, so none is a prefix or line modulus. Their $\ell$-valuations are $0,\ldots,u-2,A$, disjoint from the column valuations. Finally $F(M)+R-1+w=k$ and $F(N)=F(M)+R-1+F(w)$, as claimed. $\square$

## 3. Complete joint range at prescribed private size

Put $g=\gcd(u,w)$ and $h=w/g$. Let $J$ count those **new** rows whose individual removal destroys the displayed split cover. Counting private points gives
$$
J=(u/g)|Y\bmod g|.
$$
Indeed, above $ey$ the $u$ lifts in the common multiple $uN$ use precisely the labels $y+jw\bmod u$, each represented label occurring $g$ times. Points outside the original private set are already covered by old rows. The number of lifts private to a given new row in that common multiple equals $g$ times the size of its corresponding fibre of $Y$.

For the displayed split, every point of the old class $ey$ belongs to exactly one new row. More precisely $ue_u H_i\mid e(y-b_i)$ is equivalent to $u\mid y-b_i$, where $e_u=D$. The count above applies to any irreducible input after translation of the selected residue to zero. It concerns deletion with residues fixed.

**Corollary.** For every $k\ge k_0$ and $1\le z\le w$ the exact possible values at $|Y|=z$ are
$$
\left\{(u/g)t:\ \left\lceil z/h\right\rceil\le t\le\min(g,z),\quad t\in\mathbb Z\right\}.
$$
Necessity follows because the $g$ fibres have capacity $h$. For sufficiency choose $t$ fibres, put one point in each and distribute the remaining $z-t$ among the $t(h-1)$ free places. Apply the theorem. Even the vector of fibre sizes can be prescribed subject to these capacities and sum. There is no coprimality condition on $g,h$. With fixed $z$, the whole range is attained by reassigning residues on the same modulus set.

## 4. Small independent example

For $u=2,w=4$ we have $g=h=2$. Use $M=6$, $R=5$ with adapted line and column labels. Take the following pairs in residue, modulus order.

~~~
prefix     (1,2) (1,3) (2,6)
lines      (0,30) (2,5) (8,10) (9,15)
columns    (16,40) (6,120) (4,8) (18,24)
~~~

The prefix misses precisely zero modulo 6. Over that class use $x=6c$. The first two columns require $c=1\bmod5$ and have $c=0,1\bmod4$, respectively. The others cover $c=2,3\bmod4$. Thus $Y=\{0,1\}$, and both new rows after splitting 30 into 4 and 60 are necessary. The same grid proof applies. This example has $F(120)=9$ and $k=11$.

The same moduli illustrate both endpoints. Replace $(6,120)$ by $(36,120)$ and $(4,8)$ by $(6,8)$. The restricted columns now serve second coordinates $0,2$ and the unrestricted ones serve $1,3$. Thus $Y=\{0,2\}$ has the same size, but both private points are even, giving $J=1$. The argument excluding deletions of the input depends only on the moduli. With either assignment the split at $30$ uses the same moduli $4,60$.

Run **python -B -W error prescribed.py** from this directory. The script exhausts the small example's single deletions, checks both split orientations and tests the general construction for $2\le u\le8$, $1\le w\le8$ and every nonempty $Y$. It scans the grids and the lifts of the distinguished row, without scanning large full periods. The [statement guide](SCOPE.md) links the all-parameter proof to its Lean formalization.
