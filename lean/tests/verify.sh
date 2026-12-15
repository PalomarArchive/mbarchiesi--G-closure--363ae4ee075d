#!/bin/zsh
# Run from anywhere with lean/tests/verify.sh. No tracked proof files are changed.
set -eu
cd -- "${0:A:h:h}"
work=$(mktemp -d VerifierTestXXXXXXXX)
trap 'rm -rf -- "$work"' EXIT

export NS=VerifierProbe STUBS="$PWD/$work/reference"
file="$work/Probe.lean"
stub="$STUBS/$file"
mkdir -p "$STUBS/$work"

# Both inputs use the same public interface. Only the returned file adds a helper.
write_probe() {
  local dest="$1" declaration="$2" value="${3:-7}" extra="${4:-}"
  cat > "$dest" <<EOF
module
$imports
@[expose] public section
namespace VerifierProbe
/- Nested /- sorry -/ comments mentioning unsafe and set_option are inert. -/
def note : String := "axiom -- admit /- sorry -/"
noncomputable def target : Nat := $value
$extra
$declaration
end VerifierProbe
EOF
}

check_result() {
  local expected="$1" label="$2" diagnostic="${3:-verified }" actual
  if ./verify.sh "$file" > "$work/log" 2>&1; then
    actual=accept
  else
    actual=reject
  fi
  if [[ "$expected" != "$actual" ]] || ! grep -Fq -- "$diagnostic" "$work/log"; then
    print -u2 -r -- "FAIL $label (expected $expected, got $actual)"
    print -u2 -r -- "expected output containing '$diagnostic'"
    cat "$work/log" >&2
    exit 1
  fi
  print -r -- "ok $label"
}

imports=''
claim="theorem α₁' : True :="
valid="$claim True.intro"
write_probe "$stub" "$claim by sorry"
write_probe "$file" "$claim helper" 7 'private theorem helper : True := by
  have _ := target.eq_1
  exact True.intro'
check_result accept 'Unicode, comments, strings, a private helper and a generated equation'

write_probe "$file" "$claim False.elim"
check_result reject 'candidate rejected by Lean' 'compilation failed'
write_probe "$file" "$claim by sorry"
check_result reject 'unfilled proof' "forbidden construct 'sorry'"
write_probe "$file" "$valid" 8
check_result reject 'changed noncomputable definition body' "changed definition 'VerifierProbe.target'"
write_probe "$file" "theorem α₁' : 1 = 1 := rfl"
check_result reject 'different theorem type with valid proof' 'changed signature'
write_probe "$file" ''
check_result reject 'missing declaration' 'missing declaration'
write_probe "$file" "$valid" 7 'theorem excess : True := True.intro'
check_result reject 'extra public declaration' 'unexpected public declaration'
write_probe "$file" "$valid" 7 'set_option maxHeartbeats 500000 in'
check_result reject 'forbidden option' "forbidden construct 'set_option'"
write_probe "$file" "$valid"
NS=WrongNamespace check_result reject 'empty namespace' 'no stub declarations'
write_probe "$stub" "$claim False.elim"
check_result reject 'stub rejected by Lean' 'compilation failed'

# The earlier verifier reported the error in this example but exited successfully.
cat > "$stub" <<'EOF'
namespace AuditNegativeControl
noncomputable def target : Nat := 7
theorem check : True := True.intro
end AuditNegativeControl
EOF
cat > "$file" <<'EOF'
namespace AuditNegativeControl
noncomputable def target : Bool := true
theorem check : False := True.intro
end AuditNegativeControl
EOF
NS=AuditNegativeControl check_result reject 'historical negative control' 'Type mismatch'

write_probe "$stub" "theorem α₁' {x : Nat} : x = x := by sorry"
write_probe "$file" "theorem α₁' (x : Nat) : x = x := rfl"
check_result reject 'changed implicit binder' 'changed signature'

# The only difference between the last two submissions is which proof they use.
# Neither contains a forbidden token in executable code.
cat > "$work/Dependency.lean" <<'EOF'
module
public axiom testPostulate : True
public theorem importedWitness : True := testPostulate
EOF
lake env lean -o "$work/Dependency.olean" "$work/Dependency.lean"
export LEAN_PATH="$PWD${LEAN_PATH:+:$LEAN_PATH}"
imports="public import $work.Dependency"
write_probe "$stub" "$claim by sorry"
write_probe "$file" "$valid"
check_result accept 'unused axiom from a dependency'
write_probe "$file" "$claim importedWitness"
check_result reject 'transitive dependency on a nonstandard axiom' "disallowed axiom 'testPostulate'"
write_probe "$file" "$valid" 7 'private theorem unused : True := importedWitness'
check_result reject 'unused private helper using an axiom' "disallowed axiom 'testPostulate'"

# Identical constant names can have different definitions in another module.
for choice in First Second; do
  n=7
  if [[ "$choice" == Second ]]; then n=8; fi
  printf 'module\n@[expose] public def FixtureValue : Nat := %s\n' "$n" > "$work/$choice.lean"
  lake env lean -o "$work/$choice.olean" "$work/$choice.lean"
done
imports="public import $work.First"
write_probe "$stub" 'theorem check : FixtureValue = 8 := by sorry'
imports="public import $work.Second"
write_probe "$file" 'theorem check : FixtureValue = 8 := by rfl'
lake env lean "$file"  # The proof is valid only with the replacement import.
check_result reject 'changed imported definition' 'changed module header or imports'
