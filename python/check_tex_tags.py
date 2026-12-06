"""
check that every \\lean{...} tag in the papers names a real lean declaration.

    python3 check_tex_tags.py            (needs lean_mathlib built: lake build)

latex can't check math, but it can at least point at the proof. this makes
sure the pointers aren't stale: every name in a \\lean{} tag has to exist in
the core package or the mathlib add-on (a short name like `hyper_ball` matches
any declaration or namespace ending in it; `.lean` tags must be files that exist).
"""
import os
import re
import subprocess
import sys

here = os.path.dirname(os.path.abspath(__file__))
root = os.path.dirname(here)
papers = [os.path.join(root, "paper", f) for f in ("pleccative.tex", "walkthrough.tex")]

tags = {}
for p in papers:
    if not os.path.exists(p):
        continue
    for body in re.findall(r"\\lean\{([^}]*)\}", open(p).read()):
        for name in body.replace("\\_", "_").split(","):
            name = name.strip()
            if name:
                tags.setdefault(name, set()).add(os.path.basename(p))

files = sorted(n for n in tags if n.endswith(".lean"))
names = sorted(n for n in tags if not n.endswith(".lean"))

missing = []
for f in files:
    hits = [d for d, _, fs in os.walk(os.path.join(root, "tests", "lean")) if f in fs]
    hits += [d for d, _, fs in os.walk(os.path.join(root, "tests", "lean_mathlib", "pleccative_real")) if f in fs]
    if not hits:
        missing.append(f)

probe = os.path.join(root, "tests", "lean_mathlib", "tag_probe.lean")
with open(probe, "w") as out:
    out.write("import pleccative\nimport pleccative_real\nopen Lean Elab Command\n\n")
    out.write("elab \"#tags \" xs:ident* : command => do\n")
    out.write("  let env ← getEnv\n")
    out.write("  let mut ours : Array Name := #[]\n")
    out.write("  for (n, _) in env.constants.toList do\n")
    out.write("    let r := n.getRoot\n")
    out.write("    if r == `pleccative || r == `pleccative_real then ours := ours.push n\n")
    out.write("  for x in xs do\n")
    out.write("    let t := x.getId\n")
    out.write("    let mut found := false\n")
    out.write("    for n in ours do\n")
    out.write("      let mut m := n\n")
    out.write("      while !m.isAnonymous && !found do\n")
    out.write("        if t.isSuffixOf m then found := true\n")
    out.write("        m := m.getPrefix\n")
    out.write("      if found then break\n")
    out.write("    unless found do\n")
    out.write("      logInfo m!\"missing {t}\"\n\n")
    out.write("#tags " + " ".join(names) + "\n")

env = dict(os.environ, PATH=os.path.expanduser("~/.elan/bin") + ":" + os.environ["PATH"])
res = subprocess.run(["lake", "env", "lean", "tag_probe.lean"], cwd=os.path.join(root, "tests", "lean_mathlib"),
                     capture_output=True, text=True, env=env)
os.remove(probe)
if res.returncode != 0 and "missing" not in res.stdout:
    print(res.stdout, res.stderr)
    sys.exit(2)
missing += re.findall(r"missing (\S+)", res.stdout)

print(f"  {len(names)} lean names and {len(files)} file tags across {len([p for p in papers if os.path.exists(p)])} papers")
if missing:
    for m in missing:
        print(f"  FAIL  {m}  (in {', '.join(sorted(tags[m]))})")
    sys.exit(1)
print("  ok    every \\lean{} tag points at something that exists")
