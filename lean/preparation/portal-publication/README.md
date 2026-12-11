# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Bounded payoff differences in cumulative subtraction games

## Original statement

    Fix a nonempty subtraction set $S\subseteq\mathbb{Z}_{>0}$. For each $X\in\tau=\{\mathrm{FvF},\mathrm{FvA},\mathrm{AvF},\mathrm{AvA}\}$, let $o_X^i(h)$ be the pure subgame-perfect equilibrium payoff of player $i$ at initial heap size $h$, as defined below. Player one moves first.
    
    Conjecture Seventeen asserts that for every such $S$ and every pair $X,Y\in\tau$, there exists a nonnegative integer $B$, which may depend on $S,X,Y$, such that for all $h\in\mathbb{Z}_{\ge 0}$ and both $i\in\{1,2\}$,
    $$
    \left|o_Y^i(h)-o_X^i(h)\right|\le B.
    $$

## Source or original work

    Anjali Bhagat, Tanmay Kulkarni, Urban Larsson, and Divya Murali. Tie-breaking in self interest cumulative subtraction games. arXiv preprint, version two, 2026. Conjecture Seventeen in Section Six on page twelve. Definition Two on pages four and five.

## Definitions and assumptions

    Two players alternate removing pebbles from one heap. At a heap of size $h$, a move removes $s\in S\cap\{1,\dots,h\}$ pebbles, and the mover keeps those pebbles. The game stops when no move is legal. Each player maximizes the total they collect.
    
    A profile lists the current mover's fixed tie-breaking rule first and the other player's rule second. Here $\mathrm{F}$ denotes friendly and $\mathrm{A}$ denotes antagonistic. Write $d(X)$ for the profile obtained by exchanging the two rules. At a terminal heap the two continuation payoffs are $(0,0)$. Otherwise, each legal $s$ gives the candidate pair
    $$
    \bigl(s+o_{d(X)}^2(h-s),\,o_{d(X)}^1(h-s)\bigr).
    $$
    Choose a candidate maximizing the first coordinate. Among these candidates, maximize the second coordinate if the mover is friendly and minimize it if the mover is antagonistic. The resulting pair is $\bigl(o_X^1(h),o_X^2(h)\bigr)$. At the initial heap these coordinates belong to the first and second players, respectively.
