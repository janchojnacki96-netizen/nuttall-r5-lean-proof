# Cauchy–Binet Lean implementation from CatalanSun

`Nuttall/Vendored/CauchyBinet.lean` is adapted from [CatalanSun/CauchyBinet.lean](https://github.com/chokmah-me/catalan-sun-lean/blob/main/CatalanSun/CauchyBinet.lean) (upstream source blob `c4405f0bb7de0d4f9b864c7e4f45ff79ef14d338`), copyright 2026 Chokmah LLC, under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The [license text](LICENSE-CC-BY-4.0.txt) is copied from upstream (license blob `78069b0fe4e2d3e74cd7ec3505ba5777f6515c71`).

Changes in this adaptation: the module was relocated and the deprecated range-subtype set congruence was replaced with `Equiv.subtypeEquivRight` using the same range equality, for Lean and Mathlib v4.35.0. The namespace and mathematical statement are unchanged.
