# Uniform pullback stabilization and the Dynamical Lang implication

## What does a finite prefix tell us?

Fix a tuple F of N+1 polynomials in N+1 variables over a field K. Each has total degree at most d. Let R have total degree at most B, and let Pᵢ be R evaluated on the i-th iterate of F, starting with P₀ = R.

The single theorem [UniformLang.uniform_stabilization_and_lang](RegistryChallenge.lean) gives a time L chosen **before the field, map and polynomial**. The first L+1 pullbacks generate an ideal containing every Pᵢ. Consequently, if an orbit ever leaves R = 0 then it leaves by time L. The ideal assertion itself permits inhomogeneous polynomials, singular maps and arbitrary characteristic.

For homogeneous maps of degree d with no common nonzero K-zero, the result descends to projective K-points. An orbit is dense to degree B if no nonzero homogeneous form over K of degree 1 through B vanishes on the entire orbit. This condition can be tested using the prefix through L. At fixed B it is weaker than Zariski density. For example, squaring on the rational projective line sends [−1 : 1] to [1 : 1], then fixes it. No linear form other than zero vanishes on both points, though X² − Y² does.

## How to find L

The [proof](RegistrySolution.lean) uses a different argument from the universal parameter spaces in §7.1.

1. At index i allow all exponent vectors in N+1 variables of total size at most B dⁱ. The predicate `passes` asks whether every list indexed from 0 through L+1 contains i < j with the i-th vector coordinatewise at most the j-th. Each test is finite. Dickson's lemma supplies a comparable pair in every infinite sequence. The corresponding open cylinders cover the compact product of finite choices, so finitely many pairs suffice. This proves termination. The function `horizon` searches for the first passing L. That L need not be the best escape bound. The search may be very large.
2. Suppose Pᵢ lies outside the ideal of its predecessors. In its coset choose a representative with least graded lexicographic leading monomial. Its degree is at most B dⁱ. If an earlier representative's leading monomial divided this one, subtracting a monomial multiple would lower the leading monomial within the same coset. Mathlib's `MonomialOrder.degree_reduce_lt` justifies the decrease. A nonzero constant among the earlier representatives would already generate the unit ideal.
3. The test forces a redundant pullback by index L+1. Substitution by F preserves the preceding ideal at that step, so all later pullbacks belong to it. This proves equality of ideals directly. Evaluation kills the entire ideal wherever it kills the prefix. Homogeneity makes both the projective action and vanishing independent of the chosen representative.

## Where the height bound starts

Take K infinite with Mathlib admissible absolute values and d at least two. The height h is the projective logarithmic Weil height divided by the total weight. The model height M is one plus the infimum of normalized coefficient heights over all invertible K-linear conjugations. It is at least one. The use of an infimum avoids needing an attainment theorem.

Mathlib's `Height.logHeight_eval_le'` gives h(f(P)) ≤ d h(P) + A with A chosen nonnegative. Thus (h(fⁱ(P)) + A)/dⁱ decreases and is bounded below by zero. Removing A/dⁱ gives convergence of the normalized iterates. Shifting the sequence proves exact scaling by d for the canonical height.

**Input from Theorem 1.1.** Supply c > 0 and one nonzero homogeneous form R of degree between 1 and B vanishing at every K-point of canonical height at most c M. The theorem takes this input for the given field and map. If c and B are uniform across a family, so is c′ = c/dᴸ.

The intersection W cut out through time L equals the all-time intersection. It is proper on K-points since K is infinite and R is nonzero, and it is forward invariant. Exact scaling puts every point of canonical height at most c′ M in W. Thus every orbit dense to degree B, or more generally any orbit ever leaving R = 0, has initial canonical height **strictly greater than c′ M**. Given the scalar comparison H ≤ C M with C ≥ 1 from Lemma 2.1, the threshold is at least (c′/C) max(1,H).

**Example over the rationals.** Take coordinatewise squaring on the projective line. In primitive integer coordinates [a : b] the canonical height is log max(|a|,|b|), since powering preserves coprimality. The model height is one by the displayed model with coefficients zero and one and the general lower bound. With c = 1/2 the small points are 0, 1, −1 and infinity. They lie on X Y (X² − Y²) = 0. The orbit of [2 : 1] has infinitely many distinct points and escapes at once. This illustrates the hypotheses by hand.

## What remains outside the comparison

The proof treats rational points in one field at a time. It does not construct reduced subschemes, bound the degree sum of their geometric components, or derive the uniform constants in Theorem 1.1. The application to a point over its own field of definition and the interpretation of H as a moduli height use the paper's field and height comparisons.

The [claim map](CLAIM_MAP.tsv) separates this supplement from 26 [supporting results](MortonSilvermanPlane/Paper/Statements.lean). Their [definitions](MortonSilvermanPlane/Defs/Basic.lean) specify the following inputs.

- The per-stratum non-density result takes the stratum height inequality, Northcott count and single-block extraction. The analytic and birational steps and effective uniformization remain in the paper.
- The preperiodic counting result assumes component data including fiber and periodic-curve counts. The plane specialization therefore still needs geometric input. The Lattès torsion reduction uses a bound for the associated map of the projective line.
- The sharpness example proves the orbit and height identities and avoidance of periodic curves. Producing arbitrarily many small points uses unboundedness of the minimum model heights.

## Checking the distinction

The independent statement imports only Mathlib. Its one open proof is deliberate. The solution uses the supporting library's homogeneous scaling lemma and the two orbit and height implications from §7.1. Neither the solution nor that library contains an open proof. The [audit](PrintAxioms.lean) covers the comparison and the 26 supporting declarations. The allowed axioms are propositional extensionality, classical choice and quotient soundness.

Use [the verification instructions](README.md) first. Comparator checks the statement against the proof. Its extended mode is `lake comparator --paranoid`. For separate replay of the solution library, `bash scripts/kernel_replay.sh` uses the Lean checker in default and paranoid modes, Lean4Lean, NanoDa, con-leche and con-ron. It also needs ripgrep, GNU time and the checker binaries. The statement file stays outside that replay.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
