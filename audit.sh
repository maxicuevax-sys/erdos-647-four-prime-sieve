#!/bin/sh
# Run from the root of this checkout. Supply two clean, pinned tool checkouts.
set -eu
gate=$(cd "$1" && pwd)
export CHECKER422=$(cd "$2" && pwd)
test "$(git -C "$gate" rev-parse HEAD)" = f5590b8432727faac2acb987435c513479e80b78
test "$(git -C "$CHECKER422" rev-parse HEAD)" = 0531c5e62c6bbc21af6c8b4adc2a16d201bf8b65
test -z "$(git -C "$gate" status --porcelain)"
test -z "$(git -C "$CHECKER422" status --porcelain)"
(cd "$CHECKER422" && lake build lean4checker)
mkdir -p .lake/build/bin
# Lean 4.22 predates the bundled leanchecker. Invoke the matching Lean4Checker
# through Lean's interpreter with a larger worker stack. Forward all module names.
cat > .lake/build/bin/leanchecker <<'EOF'
#!/bin/sh
set -eu
export LEAN_PATH="$CHECKER422/.lake/build/lib/lean:$LEAN_PATH"
exec "$LEAN_SYSROOT/bin/lean" -s 65536 --run "$CHECKER422/Main.lean" -v "$@"
EOF
chmod +x .lake/build/bin/leanchecker
export PATH="$PWD/.lake/build/bin:$PATH"
python3 -B "$gate/tools/lean_gate.py" --root . --module Count647 --timeout 2400 \
  --theorem FourPrime647.divisor_pair \
  --theorem FourPrime647.dvd2520_of_solution \
  --theorem FourPrime647.dvd360360_of_solution \
  --theorem FourPrime647.sieve_row \
  --theorem FourPrime647.sep_ok \
  --theorem FourPrime647.tau_prod \
  --theorem FourPrime647.factor_mem \
  --theorem FourPrime647.products_mem \
  --theorem FourPrime647.checked \
  --theorem FourPrime647.valid_row \
  --theorem FourPrime647.full_modulus \
  --theorem FourPrime647.coverage \
  --theorem FourPrime647.origin \
  --theorem FourPrime647.sizes \
  --theorem FourPrime647.csv \
  --theorem FourPrime647.period_step \
  --theorem FourPrime647.period_bit \
  --theorem FourPrime647.stripe_bit \
  --theorem FourPrime647.pack_bit \
  --theorem FourPrime647.cross_bit \
  --theorem FourPrime647.inB \
  --theorem FourPrime647.live_iff \
  --theorem FourPrime647.prior_info \
  --theorem FourPrime647.live_lt \
  --theorem FourPrime647.candidate \
  --theorem FourPrime647.catalogue_mem \
  --theorem FourPrime647.audited \
  --theorem FourPrime647.exact_filter \
  --theorem FourPrime647.sameIdx \
  --theorem FourPrime647.prior_iff \
  --theorem FourPrime647.increasing \
  --theorem FourPrime647.disjoint_live \
  --theorem FourPrime647.included \
  --theorem FourPrime647.removed_iff \
  --theorem FourPrime647.excluded \
  --theorem FourPrime647.distinct_classes \
  --theorem FourPrime647.totals \
  --theorem FourPrime647.breakdown \
  --theorem FourPrime647.files \
  --theorem FourPrime647.rule_file \
  --theorem FourPrime647.base_table
