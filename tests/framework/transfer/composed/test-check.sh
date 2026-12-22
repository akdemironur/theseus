#!/usr/bin/env bash
# Offline plan controls, from the project root. No compiler or importer is used.
set -euo pipefail
driver=${1:-tests/framework/transfer/composed/check.sh}
out=/tmp/theseus-composed-plan-does-not-exist-$$
[[ ! -e $out ]]
text=$(PATH=/no-tools "$BASH" "$driver" --plan "$out")
[[ ! -e $out ]]

review() {
  local k id val deps tag name src header=tests/framework/transfer/composed/Both.hpp
  local -A rows=() imports=() steps=() index=()
  local n=0
  while IFS=$'\t' read -r k id val deps; do
    if [[ $k == step ]]; then
      [[ ! -v steps[$id] && $val == "env -i "* && $val != *--fresh* ]] || return 1
      steps[$id]=$val
      ((++n))
      index[$id]=$n
    elif [[ $k == source ]]; then
      [[ ! -v rows[$id] && $val != *SeriesBound* ]] || return 1
      rows[$id]=$val
      imports[$id]=$deps
    else return 1; fi
  done <<< "$1"
  [[ $n == 42 && ${#rows[@]} == 30 ]] || return 1
  for id in "${!rows[@]}"; do
    name=${id#*/}
    val=${steps[${id//\//.}]-}
    [[ $val == *" LEAN_PATH=$out/work/$id:"*"bin/lean -j1 -DElab.async=false -R "*" -o $out/work/$id/${name//.//}.olean ${rows[$id]} " ]] || return 1
    for deps in ${imports[$id]}; do
      [[ -v rows[$deps] && (${deps%/*} == shared || ${deps%/*} == "${id%/*}") ]] || return 1
    done
  done
  [[ ${imports[shared/ScalarProvider]} == shared/PublicCalls &&
     ${imports[shared/Charge]} == 'shared/JoinedHeader shared/PublicCalls shared/ScalarProvider' ]] || return 1
  for tag in Both Credit Empty; do
    if [[ $tag == Both ]]; then src=$header; name=JoinedHeader; val='--library'
    else src=${header%/*}/$tag.cpp; name=RecurrenceSource; val="--link $header"; fi
    [[ ${steps[$tag.read]} == *"/theseus import $src $out/generated/$tag/$name.lean --name Theseus.Tests.$name.program --include tests/framework/synthesis --include examples/library --declarations $val " &&
       ${steps[$tag.write]} == "${steps[$tag.read]}--write " ]] || return 1
  done
  for tag in Credit Empty; do
    [[ ${imports[$tag/${tag}Query]} == "$tag/RecurrenceSource shared/PublicCalls shared/PublicEntry shared/PublicTrace shared/BindCalls" &&
       ${imports[$tag/${tag}Run]} == "$tag/RecurrenceSource shared/NormalWalk" &&
       ${imports[$tag/Install]} != *Query* && ${imports[$tag/${tag}Link]} != *Run* &&
       ${index[$tag.${tag}Query]} -lt ${index[shared.ScalarProvider]} ]] || return 1
    val="PublicCalls PublicEntry PublicTrace BindCalls RecurrenceSource ${tag}Query JoinedHeader ScalarProvider Charge RecurrenceCases RecurrenceSeries RecurrenceActivation RecurrenceSeriesCall Install ${tag}Link NormalWalk ${tag}Run tests.framework.KernelDeps tests.framework.AuditModules ${tag}Audit"
    local prefix=${steps[$tag.replay]%/leanchecker*}
    [[ $prefix == *" LEAN_PATH=$out/replay/$tag:"* && $prefix != *"$out/work/"* &&
       ${steps[$tag.replay]} == "$prefix/leanchecker -v $val " &&
       ${steps[$tag.imports]} == "$prefix/lean -j1 --run scripts/ReplayInventory.lean $val " &&
       ${steps[$tag.closure]} == "$prefix/lean -j1 --run scripts/ReplayInventory.lean --closure ${tag}Audit " ]] || return 1
  done
}
review "$text" || { echo 'plan rejected' >&2; exit 1; }
for bad in "${text/Credit\/RecurrenceSource shared\/NormalWalk/Credit\/RecurrenceSource shared\/Charge}" \
           "${text/--closure EmptyAudit/--closure CreditAudit}" \
           "${text/-v PublicCalls/-v}" \
           "${text/Inventory.lean PublicCalls/Inventory.lean Charge}" \
           "${text/replay\/Empty/replay\/Credit}" \
           "${text/--link/--library}"; do
  if review "$bad"; then echo 'mutation accepted' >&2; exit 1; fi
done
echo 'Static plan checked for 30 objects, six translation commands, two replays, four inventory reads and six mutations.'
