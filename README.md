# assign1-10-4: a certificate that the optimal value is 422

Status: Reported to the MIPLIB maintainers on 27 November 2026. No one outside the producing group has reviewed this yet.

## Claim

The MIPLIB 2017 instance assign1-10-4 has optimal value 422. The value 422 is the best known
solution already on record (solution 1, 2018). What is new here is a lower bound of 422, given as a
short certificate that a 111-line standard-library Python program checks in about 18 seconds.

## The instance, as the verifier reads it from the MPS file

The decompressed MIPLIB instance used here has the following structure. The verifier derives the
item and slot counts from the file and checks the grouping equations, objective weights, repeated
rows, integer coefficients and nonnegative pair terms. Use the pinned MPS below for the instance's
exact dimensions and variable bounds.

- 52 items and 10 slots. Binary x[i,k] = 1 when item i is in slot k.
- Each item is in exactly one slot. Slot sizes are fixed: eight slots of 5 and two of 6.
- 52 continuous variables y_r, each with objective coefficient 1. The objective is their sum.
- For every item r and slot k there is one row
      y_r + sum_j a[r][j] * x[j,k] >= b_r
  and the coefficients a[r][.] and b_r are the same for every slot k.
- All a[r][j] and b_r are integers, and -a[r][j] - a[j][r] >= 0 for every pair r != j.

## Step 1: the objective is at least a sum over groups

Take any feasible point. Call the set of items in one slot a group. Item r is in exactly one
group g, and the row for r and that slot gives

    y_r >= b_r - sum_{j in g} a[r][j].

Summing over all 52 items:

    objective >= sum over the ten groups g of cost(g),
    cost(g) = sum_{r in g} ( b_r - sum_{j in g} a[r][j] ).

cost(g) depends only on which items are in g.

## Step 2: price the items

Choose any integers p_1..p_52 and a scale D > 0. Every item is in exactly one group, so

    D * sum_g cost(g) = sum_i p_i + sum_g ( D*cost(g) - sum_{i in g} p_i ).

Let q5 be the minimum of `D*cost(S) - p(S)` over every 5-item set S, and q6 the same over every
6-item set. A feasible point has eight groups of 5 and two of 6, so

    D * objective >= sum_i p_i + 8*q5 + 2*q6.

This holds for every choice of prices. The certificate is one good choice.

## Step 3: the numbers

    D            = 1048576
    sum of p_i   = -24
    8*q5 + 2*q6  = 442487078
    bound        = 442487054 / 1048576 = 421.988539...

## Step 4: integrality

All data are integers, so for any assignment x the smallest feasible y_r is an integer, and the
optimal value is an integer. It is at least 421.988..., so it is at least 422. A solution of value
422 is known. Hence the optimal value is 422.

## What has to be trusted, and how it is checked

Only q5 and q6: that no 5-item set and no 6-item set is cheaper than claimed at these prices.
There are 2,598,960 five-sets and 20,358,520 six-sets.

- verify_pair.py checks both by exhaustive branch and bound. Its pruning is sound because every pair
  term `D*(-a[r][j] - a[j][r])` is non-negative, which it asserts. It visits 2,462,958 nodes.
- It refuses altered certificates: q5 raised by one, q6 raised by one, and one price raised by one
  were each rejected.

## How to reproduce

    python3 -I verify_pair.py assign1-10-4.mps certificate
    # checked 2462958 nodes; bound 442487054/1048576 = 421.988539, so objective >= 422

Files here: certificate (54 lines: D, then 52 prices, then one line holding q5, q6 and the bound's
numerator, which is redundant because the verifier recomputes it) and verify_pair.py. The instance file
assign1-10-4.mps is MIPLIB's and is not copied here: https://miplib.zib.de/instance_details_assign1-10-4.html
The decompressed assign1-10-4.mps used has SHA-256
6461cf0b3b6b5b7b47f093c8436ef64041bb5dd9d98e5382e6736ae8d3b78f37.
The prices were found by a subgradient search over the Lagrangian dual; how they were found does not
matter to the check.

## A Lean 4 check of the algebra

`Bound422.lean` is a Lean 4 file (Lean 4.35.0 with Mathlib) that states and proves, with no `sorry`
and no added axiom, the argument of steps 1, 2 and 4 for an abstract instance of this shape:
52 items, ten slots of sizes 5,5,5,5,5,5,5,5,6,6, integer data, real y. Its theorem `bound_422`
says: if the prices sum to -24, no 5-item set S has `1048576*cost(S) - p(S)` below 40207670, and no
6-item set has it below 60412859, then every feasible point has objective at least 422. Lean reports that it
depends only on the standard axioms `propext`, `Classical.choice` and `Quot.sound`.

What it does not do: it does not contain the 52 by 52 data of the MIPLIB instance or the
certificate's prices, and it does not prove the two minima. Those are hypotheses of the theorem.
They still rest on verify_pair.py and the solver runs listed below. So the algebra is
machine-checked; the link to this particular instance is not yet.

Checked with Lean v4.35.0 and Mathlib at commit 56a005855ea17e0b0958f73ec801ae140b0a1679: in a
Lake project pinned to that revision, run `lake env lean Bound422.lean`.

## Checks done and not done

- Done: the verifier above; a second checker written separately; a third, unpruned C enumeration.
  All three were written the same evening by the same group.
- Done: on five different known solutions of value 422, sum_g cost(g) equals 422 exactly.
- Done, with a different tool: the two minima were modelled separately as small integer programs,
  built from the MPS file by a program that did not share code with the verifier, and solved.
  HiGHS 1.16.0 returned equal primal and dual bounds for both runs. The size-five run
  reached a zero final gap using the default tolerance; the size-six run used zero relative and
  absolute gap tolerances. The values: 40207670 for the 5-set, witness items (1,12,26,28,47), and
  60412859 for the 6-set, witness items (18,24,26,43,47,48). These are the certificate's q5 and q6.
  (With HiGHS's default relative gap of 1e-4 the 6-set run stops at a dual bound of 60412846; even
  that gives `-24 + 8*40207670 + 2*60412846 = 442487028 > 421*1048576 = 441450496`, so 421 is
  excluded either way.)
- Done: 10,000 random feasible partitions; sum_g cost(g) never exceeded the objective.
- For scale: HiGHS on the whole instance, 4 threads, found a feasible value of 422 and reported a
  dual bound of 370 at the 30-minute limit.
- Done: on those five solutions, every group of 5 has reduced value above q5 and every group of 6
  above q6 (smallest seen: 40208172 against q5 = 40207670; 60413379 against q6 = 60412859).
- Not done: review by anyone outside the group.

## How it was found

By a team of AI agents working for Daniel Clegg on 26 November 2026, over about three hours. The
pair-cost idea and the certificate came from two different agents; the checking from others.
