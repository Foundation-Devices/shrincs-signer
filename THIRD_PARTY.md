# Source and third-party notices

The initial Rust SHRINCS implementation and app scaffold were adapted from
Foundation Devices' MIT-licensed [SHRINCS Signer prototype](https://github.com/Foundation-Devices/pq-keyos-apps/tree/774ab61544d582343b4768ee857733893d089135).
The included LICENSE and source headers preserve its attribution.

The cryptographic implementation follows the specification and Python reference
by conduition, Ethan Heilman, Mikhail Kudinov, Oleksandr Kurbatov, Jonas Nick and
remix7531, at [SHRINCS/shrincs-bip](https://github.com/SHRINCS/shrincs-bip/tree/4a01ad55578d83931ffa4b29f6a8931691725a12).
That project offers the specification/reference under CC0-1.0 or MIT. The
independent tests read a separately supplied checkout. This app does not bundle
the Python reference implementation.

The NEON compressor and its short ARMv7 inline-assembly sequence were written
for this app. OpenSSL's ARM implementation, Arm's instruction reference and
Bitcoin mining research informed performance analysis, but OpenSSL assembly is
not copied into this project. Sources are linked in PERFORMANCE.md.

The separately installed Foundation SDK supplies the UI, system services,
filesystem APIs, target compiler and simulator. It and the Cargo dependencies
retain their own licenses. See the corresponding SDK distribution and package
sources for those licenses.

## Verification tools

The separate [Lean project](proofs/README.md) fetches
[lean-SHRINCS](https://github.com/bitccoli/lean-SHRINCS/tree/82ad6d159ac51a0f2dd05a606b1d7d77a350ded6)
under MIT and
[fips-180-4-lean](https://github.com/remix7531/fips-180-4-lean/tree/f30e5e23f296e4fe41fa63a0d75cf0c447ec1b36)
under LGPL-3.0-or-later. Each dependency retains its license and third-party
notices. The ARM checks use Capstone, pyelftools and Unicorn. These tools
and proof dependencies are separate from the device build.
