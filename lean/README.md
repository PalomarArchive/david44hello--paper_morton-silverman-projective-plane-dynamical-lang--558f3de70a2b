# Uniform stabilization and the Dynamical Lang implication

The [paper](https://doi.org/10.5281/zenodo.25156015) gives the context for this supplement to Theorem 1.2.

The single [compared statement](RegistryChallenge.lean) gives a field-independent bound for the stabilization of polynomial pullback ideals and a finite test for orbit density up to a given degree. On projective space, given Theorem 1.1's small-point containment, it constructs a proper invariant set of rational points and gives the strict height bound for every escaping orbit. The moduli comparison uses a separate scalar premise.

See [the guide](WHAT_TO_READ.md) for the proof, a rational example, and the assumptions of the 26 supporting results.

## How to verify

Install Lean through elan, Git, Bash, Python 3 and GNU coreutils. From this directory run

```bash
./scripts/check.sh
```

The first run downloads the pinned dependencies. The statement module has one intentional placeholder for comparison. The solution and supporting library have none. The check reports dependencies for 27 declarations and ends with

```text
PASS Build, source scan and mapped declaration audit.
```

Run `lake comparator` here to compare the solution with the independent statement.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
