# Are there only finitely many exceptions to Karttunen’s three-prime representation

## Original statement

Call a positive integer $k$ an exception if $k\equiv 3\pmod 4$ and there are no odd primes $p\le q\le r$ such that
$$k=pq+pr+qr.$$
The three primes need not be distinct.

Are there only finitely many exceptions? Equivalently, does there exist an integer $B\ge0$ such that every $k>B$ with $k\equiv3\pmod4$ admits such a representation?

## Source or original work

Antti Karttunen asks about the full sequence. In his related entries he distinguishes three residue classes and suggests that one of them contains infinitely many exceptions.

## Definitions and assumptions

The range includes $k\equiv 3,7,11\pmod{12}$. No fixed cutoff is imposed.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Antti Karttunen on numbers missed by sums of pairwise products of three odd primes

https://raw.githubusercontent.com/oeis/oeisdata/faa633fea89877e0ae9f325dad0f9609bc33431e/seq/A369/A369056.seq

Paper 6b2f4573d1b735231f1fb9fb / 8 / root

SHA-256: b4a31f896727b97949f4e7436181c263deb03673e9a8c815a86f7f078e0b6cef

Antti Karttunen, OEIS A369056, revision twenty five, lines five through eight, definition of the exceptions and question on whether the whole sequence is finite.

%N A369056 Numbers k of the form 4m+3 for which there is no representation as a sum (p*q + p*r + q*r) with three odd primes p <= q <= r.
%C A369056 Numbers k in A004767 for which A369054(k) = 0.
%C A369056 Numbers k of the form 4m-1 such that they are not arithmetic derivative (A003415) of any term of A046316.
%C A369056 Question: Is it possible that this sequence might be finite (although very long)? See comments in A369055.
