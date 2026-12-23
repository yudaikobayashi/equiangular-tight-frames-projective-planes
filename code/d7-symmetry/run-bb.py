"""Resumable driver: runs interval-bb on 2^L jobs, 4 at a time, idle priority; one line per finished job."""
import sys, os, subprocess, concurrent.futures as cf
eq, L = sys.argv[1], int(sys.argv[2]); out = eq.replace(".eq", "") + f"-L{L}.out"
done = set()
if os.path.exists(out):
    for line in open(out):
        if line.startswith("job "): done.add(int(line.split()[1]))
def run(j):
    r = subprocess.run(["./interval-bb.exe", "exp-table.bin", eq, str(L), str(j)], capture_output=True, text=True,
                       creationflags=0x40)
    if r.returncode != 0: return f"ERROR job {j} rc {r.returncode} {r.stderr}"
    return r.stdout.strip()
todo = [j for j in range(1 << L) if j not in done]
with cf.ThreadPoolExecutor(4) as ex, open(out, "a") as f:
    for res in ex.map(run, todo):
        f.write(res + "\n"); f.flush()
tot = left = 0; jobs = set()
for line in open(out):
    p = line.split()
    if p and p[0] == "job": jobs.add(int(p[1])); tot += int(p[5]); left += int(p[7])
print(out, "jobs", len(jobs), "of", 1 << L, "boxes", tot, "left", left)
