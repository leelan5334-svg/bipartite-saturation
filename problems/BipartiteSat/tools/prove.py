"""Build the research proof with the pinned Lean and Mathlib, separately from the baseline."""
from __future__ import annotations
import argparse, hashlib, json, os, re, shutil, subprocess, sys, tempfile
from pathlib import Path
from verify import ROOT,SRC,REV,require,run

OUT=ROOT/".build/proof"
PIN="611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
GROUPS=["Basics","Bridge","Upper","Counts","Reach","Second","Simple","Anchor","Minimum",
        "Pivot","Labels","Select","Hub","Missing","Full","Answer"]
GENERAL=["Local","Tests","Readout","Rank","Arithmetic","Rectangles","Degree","Partition",
         "Blocks","Sharp","Balanced","Original","Statement","Closed","Check"]
FIVE=["BipartiteSat"]+["BipartiteSat/"+m for m in GROUPS]
SOURCES=FIVE+["BipartiteSat/General/"+m for m in GENERAL]
TARGETS={"BipartiteSat.Five.solved","BipartiteSat.General.solved_family",
         "BipartiteSat.General.solved_first","BipartiteSat.General.all_sizes",
         "BipartiteSat.General.conjecture","BipartiteSat.General.five","UnorderedBiclique.solved"}

def environment(check=True):
    local=SRC if (SRC/".lake/packages/mathlib").is_dir() else SRC
    local=Path(os.getenv("PREP_LEAN_PROJECT",local)).resolve()
    exe="lean.exe" if os.name=="nt" else "lean"
    tool=Path.home()/".elan/toolchains/leanprover--lean4---v4.36.0/bin"/exe
    lean=str(tool) if tool.is_file() else shutil.which("lean")
    require(lean,"Lean 4.36.0 required.")
    libs=[str(OUT)]
    packages=json.loads((SRC/"lake-manifest.json").read_text(encoding="utf-8"))["packages"]
    if check:
        version=run([lean,"--version"],cwd=SRC)
        require("version 4.36.0," in version and PIN in version,version)
        require(next(p["rev"] for p in packages if p["name"]=="mathlib")==REV,"Wrong Mathlib")
    for p in packages:
        repo=local/".lake/packages"/p["name"]
        if check:
            require(run(["git","-C",str(repo),"rev-parse","HEAD"])==p["rev"],"Pin mismatch: "+p["name"])
        where=repo/".lake/build/lib/lean"
        if where.is_dir():
            libs.append(str(where))
    (OUT/"BipartiteSat").mkdir(parents=True,exist_ok=True)
    return [lean,"-j2","-DwarningAsError=true"],dict(os.environ,LEAN_PATH=os.pathsep.join(libs))

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--dev",nargs="+")
    p.add_argument("--record",action="store_true")
    p.add_argument("--five-only",action="store_true",help="recheck the independent initial proof and source PDFs")
    args=p.parse_args()
    if args.dev and (args.record or args.five_only):
        p.error("No audit log from incomplete builds")
    plan=[m if m=="BipartiteSat" else "BipartiteSat/"+m for m in args.dev] if args.dev else (FIVE if args.five_only else SOURCES)
    cmd,env=environment(not args.dev)
    build=OUT
    if not args.dev:
        scratch=tempfile.TemporaryDirectory(prefix="clean-",dir=OUT.parent)
        build=Path(scratch.name)
        env["LEAN_PATH"]=os.pathsep.join([str(build),*env["LEAN_PATH"].split(os.pathsep)[1:]])
    notes=[f"Lean 4.36.0 {PIN}.",f"Mathlib {REV}. All dependency pins matched."]
    if not args.dev:
        files={f.relative_to(SRC).with_suffix("").as_posix() for f in (SRC/"BipartiteSat").rglob("*.lean")}
        require(files==set(SOURCES[1:]),"Module list mismatch")
        if args.five_only:
            notes.append(run([sys.executable,"-B","-X","utf8","tools/verify.py","--checks-only"]))
        else:
            notes.append(run([sys.executable,"-B","-X","utf8","tools/check.py"]))
            notes.append("Empty initial build directory. All local Lean modules compiled in order.")
    roots=[]
    for name in plan:
        src=SRC/(name+".lean")
        out=build/(name+".olean")
        out.parent.mkdir(parents=True,exist_ok=True)
        data=src.read_text(encoding="utf-8")
        require(not re.search(r"\b(sorry|admit|unsafe|native_decide|axiom|implemented_by)\b",data),f"Trust extension in {name}")
        notes.append(f"{name}.lean  sha256 {hashlib.sha256(src.read_bytes()).hexdigest()}")
        for root in re.findall(r"(?m)^#print axioms (\S+)$",data):
            roots.append(root if root.startswith(("BipartiteSat.","UnorderedBiclique.")) else "BipartiteSat."+root)
        print("Compiling",name,flush=True)
        proc=subprocess.run([*cmd,"-o",str(out),name+".lean"],cwd=SRC,env=env,
                  text=True,encoding="utf-8",stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        if proc.stdout.strip():
            print(proc.stdout.strip(),flush=True)
            notes+=proc.stdout.strip().splitlines()
        if proc.returncode:
            raise SystemExit(proc.returncode)
    if args.dev: return
    require("BipartiteSat.Five.solved" in roots,"Missing proof of the original target")
    if not args.five_only:
        require(TARGETS <= set(roots),"Missing main theorem")
    report=re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)","\n".join(notes))
    require(len(set(roots))==len(roots) and sorted(roots)==sorted(n for n,_ in report),"Audit list mismatch")
    for name,axioms in report:
        require(set(axioms.replace(","," ").split())<={"propext","Classical.choice","Quot.sound"},"Unverified proof "+name)
    notes.append(f"PASS. Rebuilt {len(plan)} modules and audited {len(roots)} declarations.")
    log=ROOT/"verification"/("proof.txt" if args.five_only else "all.txt")
    result="\n".join(notes)+"\n"
    if args.record: log.write_text(result,encoding="utf-8")
    elif log.is_file(): require(log.read_text(encoding="utf-8")==result,"Log mismatch")
    for name in plan:
        dest=OUT/(name+".olean")
        dest.parent.mkdir(parents=True,exist_ok=True)
        shutil.copyfile(build/(name+".olean"),dest)
    scratch.cleanup()
    print(notes[-1],flush=True)

if __name__=="__main__":
    main()
