#!/bin/sh
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
for p in 1000003 1000033; do
  if [ "$p" = 1000003 ]; then flags="-DSEED=20270101"; else flags="-DSEED=887 -DDEGREE_ORDER"; fi
  for job in core72 core55 exception49 conflictbranch; do
    case "$job" in
      core72) size=72;;
      core55) size=55;;
      exception49) size=49;;
      conflictbranch) size=71;;
    esac
    c++ -O3 -std=c++20 -DPRIME="$p" -DSIZE="$size" $flags "$job.cpp" -o "$tmp/$job-$p"
    "$tmp/$job-$p" > "$tmp/$job-$p.log" &
    pid=$!
    # separate log per case, preserve unsuccessful exit
    eval "pid_${job}_${p}=$pid"
  done
done
c++ -O3 -std=c++20 conflict-direct.cpp -o "$tmp/direct"
"$tmp/direct" > "$tmp/direct.log" &
pid_direct=$!
for p in 1000003 1000033; do
 for job in core72 core55 exception49 conflictbranch; do
   eval "pid=\$pid_${job}_${p}"
   wait "$pid"
   printf '%s %s\n' "$job" "$p"
   head -n 1 "$tmp/$job-$p.log"
   tail -n 1 "$tmp/$job-$p.log"
 done
done
wait "$pid_direct"
printf '%s\n' "independent direct census"
cat "$tmp/direct.log"
python3 verify.py
