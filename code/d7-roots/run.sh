#!/bin/sh
# usage: run.sh d m1 m2 ...
d=$1; shift
for m in "$@"; do ./etf-roots-search.exe $d $m > out/d${d}_m${m}.txt 2> out/d${d}_m${m}.err; done
