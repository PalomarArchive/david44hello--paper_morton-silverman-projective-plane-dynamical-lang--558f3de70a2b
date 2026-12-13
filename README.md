# Uniform pullback ideals and a finite orbit test for Dynamical Lang

For a polynomial map and a hypersurface over any field, one finite initial segment of the orbit suffices to decide whether the entire orbit stays on that hypersurface. Its length depends only on dimension and degree bounds. The proof gives equality of the pullback ideals before taking radicals.

For projective maps, **given the small-point hypersurface containment of Theorem 1.1**, the same time bound yields a proper forward-invariant locus on rational points and a strict canonical height bound for every escaping orbit. This includes every Zariski-dense orbit.

[Paper](https://doi.org/10.5281/zenodo.25156015) · [Lean project and verification](lean/README.md) · [Statement](lean/RegistryChallenge.lean) · [Proof](lean/RegistrySolution.lean) · [Guide](lean/WHAT_TO_READ.md)

This code release compares one theorem supplementing Theorem 1.2. The remaining library supports other parts of the paper. The proof leaves the uniform containment input and the geometric component counts open. The additional comparison with moduli height uses an explicit scalar inequality.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
