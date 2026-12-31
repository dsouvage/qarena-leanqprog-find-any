# A stopping-time lower bound for QArena Find-Any

Independent verification by @dsouvage for the 121 ranked Find-Any instances of [leanqprog](https://qarena.ai/b/leanqprog). The arcsin challenge and Find-All are outside this claim.

## Statement and priority

For each fixed pair of positive integers m and k the Find-Any cost theorem forces

    R ≥ 1/2 + 1/π.

In particular, the smallest possible score rounded upward to a millionth is **0.818310**. A finite cutoff already proves the strict inequality needed for this score. There is no claim that the infimum itself is a rational admissible declaration.

[Robert Kadlec, Hexagon 2611.01127v2](https://hexagonmath.org/pdf/2611.01127v2) previously established the general lower bound. The argument below and accompanying implementation are independent checks for QArena. The theorem has priority over this certificate. [Fang and Heunen](https://arxiv.org/abs/2609.39621) studied weakly measured search. [Shirobokov et al.](https://arxiv.org/abs/2611.09822v3) and the [Google DeepMind construction](https://github.com/google-deepmind/formal-quantum-computation/blob/a88de8ff65d78af564b2373088ca369dc95f6547/QuantumComputationDiscoveries/Algorithms/GroverFindAny.lean) supply the published upper bound accepted by QArena.

## The model and finite prefixes

Use the [frozen problem](https://github.com/google-deepmind/formal-quantum-computation/blob/a88de8ff65d78af564b2373088ca369dc95f6547/QuantumComputationSpecs/Algorithms/Grover.lean) at commit a88de8ff65d78af564b2373088ca369dc95f6547. Fix n ≥ 1 with N = 2ⁿ ≥ k. Average uniformly over the k-element subsets S of the N indices. Write u = √(mk/N). The circuit and its finite workspace at this n can be arbitrary, subject to the given type. They are chosen independently of S. The oracle is supplied only in compilation.

Choose a common unit-trace pure input and a fixed initial classical store, for example all zeros. This is allowed by both the top precondition and the universal cost bound. The initial reset leaves the all-zero pure state. Write Q for the average of the q(S) from AvgOracleCostBound. We use the following consequences of the frozen semantics.

* Total correctness gives probability one of a **terminating** result whose integer is x.val for some x in S, for each legal S. The loop interpretation in wp is the limit from below of finite unrollings. In particular, a nonterminating branch does not earn success.
* Every occurrence of the oracle constructor compiles to an embedded oracle and costs one times its incoming trace. Other fixed operations can incur an additional charge if their matrices coincide with some embedding. Discarding those nonnegative charges can only weaken our lower bound.
* For every ε > 0 we can choose a common finite truncation such that the unfinished weight of each marked run is at most ε². The average weight of the oracle visits of these truncated runs, counting every visit, is at most Q.

For clarity, expand a classical control path into a tree. Preserve every measurement outcome in its history, including outcomes later overwritten in the store. At a node with unnormalised amplitude ψ a unitary sends it to Uψ. A register measurement sends it to the orthogonal list (Pⱼψ)ⱼ over every possible outcome with the corresponding store updates. The projectors satisfy ∑ Pⱼ*Pⱼ = I. This expansion recovers exactly the density-state rule by summing the outer products at equal stores. In particular the trace of a set of histories is the sum of their squared norms. Branch tests are deterministic on a history. The same branches exist with zero amplitude when necessary.

Here is a more explicit justification for unbounded nested loops. For nonnegative quantities such as success probability and cost, use sums over finite histories (the supremum of finite subsums). Each terminal weight is its squared norm. For cost, sum incoming squared norms times the corresponding unitary costs at all finite visit histories. The interpretation agrees by induction on the program. A sequence attaches the second tree to each terminating path of the first, and the two branch restrictions in a conditional split the incoming state. Unitaries and measurements preserve sums of positive states and trace. For a loop, separate by the number of completed true-guard iterations. The partial exit sums are the finite unrollings with the remaining live part discarded. Their limit is the least-fixed-point semantics. The partial visit sums up to the first j visits to the body, counting all costs inside those body executions, are exactly whileRecCost j. Its recurrence passes the guarded input through the body and continues on the returned state. Taking the supremum is expectedCost. All rearrangements are of nonnegative trace contributions. This argument also gives additivity for mixtures at the same store. It applies recursively to nested loops, even if the empty-oracle run diverges.

Truncate the tree at depth L, advancing a control step even on a loop with an empty body. The tree is finitely branching. Keep every live history at the cutoff as a separate unfinished leaf. The success weights of the finite trees increase to one because every finite successful history is eventually present. No finite incorrect leaf can have positive weight. At fixed n the set of legal S is finite, so a single L works for all S. A truncated tree contains only a subset of charged visits of the complete run, including visits on paths still unfinished at L. These observations prove the prefix statements without any uniform bound on the program's stopping time.

## Synchronising queries

Use the same finite tree for an empty-oracle reference run. This reference requires neither correctness nor termination. Arrange the tree into frontiers by the number of oracle visits, skipping fixed computation up to the next oracle. Frontier t has each still-active branch immediately before its (t+1)-st oracle visit. It also contains the finished and unfinished leaves reached so far, frozen forever. Let T be the maximum number of visits on any branch. There is no active part at T.

Place the states in the orthogonal direct sum over S and over histories, scaled by the reciprocal square root of the number of legal S. Regard complex spaces as real spaces with the real part of their usual inner product. At a frontier let w be the reference vector, h the marked vector, v the active part of h, p = ‖v‖² and A = ⟨w,h⟩. Histories of both runs have the same store and the same control decisions for the same outcome string. Between queries all expansions are the same isometries on the direct sum, since each measurement records its outcomes. Different frontiers can be padded with zeros in a common space. Thus

    ‖w‖ = ‖h‖ = 1,     0 ≤ p ≤ 1,     A₀ = 1,     ∑_{t<T} pₜ ≤ Q.

The last inequality counts precisely the average truncated number of oracle visits. For a finished history the reference amplitude is independent of S before the common scaling. Its reported integer is a fixed value. The proportion of sets S making this output correct is k/N if it is in range, and zero otherwise. The squared reference norm projected onto all finished successful pairs is consequently at most k/N. The marked finished vector has no other support. The marked unfinished leaves have norm at most ε. Cauchy–Schwarz on the two parts gives, at every frontier,

    A − ⟨w,v⟩ ≤ δ = √(k/N) + ε,     A_T ≤ δ.

At an active node the embedded parallel oracle flips each marker bit whose address is in S. Let U act by these oracles on active pairs (S, history), and by the identity on frozen leaves. Put z = U* w. Then

    ‖z‖ = 1,     ‖w − z‖ ≤ 2u,     Aₜ − Aₜ₊₁ = ⟨w,v⟩ − ⟨z,v⟩.

For the middle inequality project the reference onto basis states with at least one hit. The address list for each computational basis state and history is fixed independently of S. Even if addresses repeat, the uniform hit fraction is at most mk/N by the union bound. The reference projection therefore has squared norm at most mk/N by summing squared basis amplitudes. The complement is fixed pointwise by U and U*, so the triangle inequality proves the bound. This works with arbitrary entanglement and any legal embedding. The last identity follows from preservation of inner products by all intervening fixed expansions and from the identity on frozen leaves.

## Amortising the change in overlap

Fix 0 < r < 1 and δ ≤ 1 − r. Use the clipped overlap

    xₜ = min(r, max(0, Aₜ − δ)),     x₀ = r,     x_T = 0.

At a step put x = xₜ, y = xₜ₊₁. We claim that

    x² ≤ p,     x − y ≤ 2u √(p − x²) + 2u² √p.

If x > 0 then x ≤ a = ⟨w,v⟩ ≤ √p. We have ⟨w−z,w⟩ = ‖w−z‖²/2 ≤ 2u², and v − aw has squared norm p − a². Hence

    Aₜ − Aₜ₊₁ = ⟨w−z,v−aw⟩ + a⟨w−z,w⟩
                ≤ 2u √(p−x²) + 2u² √p.

Clipping cannot enlarge a positive drop, and a nonpositive drop is harmless. When x = 0 the two claims hold directly.

Let b = 1/√2. Use the continuously differentiable convex function F on [0,1) with derivative g given by

    F(x) = x²/2                            g(x) = x                    for x ≤ b
    F(x) = 1/4 + (arcsin x − π/4)/2        g(x) = 1/(2 √(1 − x²))      for x ≥ b.

The formulas agree in value and derivative at b. The nondecreasing derivative gives F(x) − F(y) ≤ g(x)(x − y) in either order. For x² ≤ p ≤ 1 we have

    2 g(x) √(p − x²) ≤ p,     g(x) √(1 − r²) ≤ x ≤ √p.

In the first region the first bound is the inequality 2ab ≤ a² + b². In the second region its square reduces to (1−p)(x²(1+p)−p) ≥ 0, using x² ≥ 1/2. The second bound follows from the formulas and x ≤ r, since in the upper region the left side is at most 1/2. Consequently

    F(x) − F(y) ≤ u (1 + 2u/√(1−r²)) p.

In particular the error is proportional to the active mass. There is no error proportional to the truncation depth. Summing gives

    F(r) ≤ u (1 + 2u/√(1−r²)) Q.

## From a finite bound to the ranked score

Fix any 0 < r < 1 and take ε ≤ (1−r)/2. At all sufficiently large n, δ ≤ 1−r, k ≤ 2ⁿ and the cost theorem applies. The cost theorem bounds Q by Rπ/(4u). Taking n to infinity at fixed r and then r up to one gives

    1/4 + π/8 ≤ Rπ/4,     R ≥ 1/2 + 1/π.

Only the second displayed limit uses continuity at the endpoint, and it involves F, whose limit is finite. Each finite tree is chosen afresh after fixing n. No limit in circuit size is interchanged with a sum over its histories.

There is also a direct finite check. Put η = 1/10⁷ and r = sin(π/2 − η). Then F(r) = 1/4 + π/8 − η/2. Take n large enough that 2u/√(1−r²) ≤ η as well. Now

    R (1+η) π/4 ≥ F(r) > (818309/10⁶) (1+η) π/4,

where the strict inequality follows by rational arithmetic with π < 3.141593. Thus ceil(10⁶ R) ≥ 818310. QArena's published bound 514159265358979323847 / 628318530717958647692 has ceiling 818310 after multiplication by 10⁶. Both inequalities concern precisely the ordered score. Equal-score submission numbers are tie-breakers. The published construction retains its credit.

## Attribution

The independent argument and proof files by @dsouvage are released under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Existing results, constructions and software retain their authorship and licenses. OpenAI Codex assisted with derivation, implementation and review. Kiro Crew and Gemini were used to question assumptions and check the public problem model.
