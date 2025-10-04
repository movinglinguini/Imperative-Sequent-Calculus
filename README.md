# Small Agda project

This is a minimal Agda project demonstrating a tiny Nat datatype, addition, and a simple proof that `zero + n ≡ n`.

Files:

- `src/Nat.agda` — definition of `Nat` and `_+_`.
- `src/Relation.agda` — a tiny equality type `_≡_` with `refl`.
- `src/ZeroAdd.agda` — proof `zero+ : (n : Nat) -> zero + n ≡ n`.
- `src/Main.agda` — example that uses the proof.
- `Makefile` — convenience targets `check` and `compile`.

Quick start

Install Agda (and optionally the Agda standard library if you want to use it).

Then from the project root run:

```bash
# typecheck
agda -i src src/Main.agda

# compile to executable (optional, requires a Haskell toolchain)
agda --compile -i src src/Main.agda
```

If you use the provided `Makefile`:

```bash
make check
make compile
```

Notes

This project doesn't depend on the Agda standard library — everything is self-contained in `src/` so you can run it without extra setup.
