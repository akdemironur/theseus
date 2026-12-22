#!/usr/bin/env bash
# Read the list and command text only. No importer, Lake or Lean invocation.
set -euo pipefail
here=${BASH_SOURCE[0]%/*}
target=/tmp/theseus-combined-sdk-dry-$$
recipe=$here/combined-sdk.sh
bad(){ printf 'unexpected %s\n' "$1" >&2; exit 1; }
# INSTALL_AB plus the four private support files, independent of import traversal.
expected=(OwnerPublic OwnerClient OwnerLifetime AccumulatorPublic AccumulatorClient
  CombinedClient AB BA ClientAB ClientBA CombinedBindings DerivedShape PairedPublic
  OuterBinding OuterLife OuterMap OuterRetire PairedBinding PairedFacts PairedIssue
  PairedProvider PairedStart A Accumulator AccumulatorLifetime AccumulatorMethods
  AdvanceRegion Alternative B ClientRecoverB ClientRefuseA ClientRefuseAlternative
  ClientStepA ClientStepAlternative ClientTransferB CombinedMethods DestroyRegion
  LinkedShift OwnerBindings OwnerDestroy OwnerInstall OwnerProvider OwnerSingle
  OwnerTransfer PairBindings Replace Reset Shift TransportSource TransportWitness Transported)
helpers=(tests.framework.invoke.{Region,PairScope,Cursor,Compose})
declare -A tier=() file=()
list=$(source "$recipe" --list)
plan=$(source "$recipe" --plan "$target")
[[ ! -e $target ]] || bad 'write in --plan'
while read -r role mod path; do
  [[ ! -v tier[$mod] ]] || bad "duplicate $mod"
  tier[$mod]=$role; file[$mod]=$path
  [[ $role != native ]] || continue
  while read -r tag dep rest; do
    [[ $tag != import || $dep == Theseus.* || -v tier[$dep] ]] || bad "order $mod before $dep"
  done < "$path"
done <<< "$list"
(( ${#tier[@]} == 55 && ${#expected[@]} == 51 )) || bad 'inventory'
for m in "${expected[@]}"; do [[ ${tier[$m]} != private ]] || bad "flat $m"; done
for m in "${helpers[@]}"; do [[ ${tier[$m]} == private ]] || bad "helper $m"; done
validate(){
  local n cmd m path replay='' writes=0 reads=0 compiled=0
  local -A build=() imports=()
  while IFS=$'\t' read -r n cmd; do
    case $n in
      *-write)
        m=${n%-write}
        [[ ${tier[$m]} == native && ! -v imports[$m] && $cmd == *" $target/pair/$m.lean --name Pair."* &&
           $cmd == *' --declarations --include '* && $cmd == *' --write ' ]] || return 1
        imports[$m]=${cmd%--write }; ((++writes)) ;;
      *-read)
        m=${n%-read}
        [[ ${imports[$m]:-} == "$cmd" && $cmd != *--write* ]] || return 1
        imports[$m]=checked; ((++reads)) ;;
      LEAN_PATH=*) [[ $n == "LEAN_PATH=$target/private:$target/objects:"* ]] || return 1 ;;
      replay) [[ $cmd == *"/leanchecker -v$replay " ]] || return 1 ;;
      *)
        [[ -v tier[$n] && ! -v build[$n] ]] || return 1
        path=$target/objects/$n.olean
        if [[ ${tier[$n]} == private ]]; then path=$target/private/${n//.//}.olean; fi
        [[ $cmd == *"/lean -j1 -R "* && $cmd == *" -o $path "* ]] || return 1
        if [[ ${tier[$n]} == native ]]; then [[ ${imports[$n]} == checked ]] || return 1; fi
        build[$n]=1; replay+=" $n"; ((++compiled)) ;;
    esac
  done <<< "$1"
  (( writes == 13 && reads == 13 && compiled == 55 )) && [[ $n == replay || $1 == *" -v$replay " ]]
}
validate "$plan" || bad 'dry plan'
for wrong in "${plan/--write/--read}" "${plan/PairedPublic.olean/CombinedDeclare.olean}" \
             "${plan/private\/tests/objects\/tests}" "${plan/leanchecker -v/leanchecker --fresh -v}"; do
  if validate "$wrong"; then bad 'accepted changed command'; fi
done
printf '51 flat modules, 4 private helpers, 26 native commands, 55 Lean compilations, one replay planned. Four mutations rejected.\n'
