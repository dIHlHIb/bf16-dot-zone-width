# Release notes

* [Python](check.py) now preserves a unanimous sign when all three terms are zero. The Python and [RTL](test_rtl.py) checks cover both zero products with nonzero factors and inputs consisting entirely of zeros, for all 32 sign patterns and all five modes.
* The [width comparison](GUIDE.md#what-is-being-counted) separates low padding from useful columns. [Sources](SOURCES.md) identifies both public raw ExSdotp layouts and explains the interpretation of the published zone equations.
* The [proof](PROOF.md#what-must-be-preserved) explains the tininess test, the decoded input domain and exact division when restoring the exponent.
* [One command](README.md#check-the-result) verifies the manifest, checks witnesses for every rejected pair through B = 506, runs the RTL tests and rebuilds the 14 Lean modules.
