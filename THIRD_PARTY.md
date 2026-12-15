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
