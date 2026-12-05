#!/usr/bin/env python3
"""Run the full orbit/anchor/packet/ancestry-window construction on two sets.

Run from any directory with Python 3.10+: python run_three_sample_full_construction.py
Outputs per-sample construction ledgers, a statistics-only LaTeX report, and ZIP.
"""
from __future__ import annotations
import argparse, csv, gzip, hashlib, json, shutil, subprocess, sys, zipfile
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parent
ENGINE = ROOT / "full_construction_engine.py"
OUT = ROOT / "two_sample_full_construction"
REPORT = OUT / "two_sample_full_construction_report.tex"
ZIP_PATH = ROOT / "two_sample_full_construction_bundle.zip"
SAMPLES = [
    ("interval_1_1000", ["--preset", "interval", "--n", "1000"]),
    ("23_powers_0_to_63", ["--preset", "prime-powers", "--prime", "23", "--k", "64"]),
]

FIELDS = [
    "sample", "N", "A_min", "A_max", "phi", "bar_phi", "sumset_size", "productset_size",
    "phi_image_size", "bar_phi_image_size", "raw_ordered_occurrences", "adjusted_family_count_M",
    "basecase_count", "anchor_pool_size", "eligible_anchor_count", "anchor_count_selected",
    "packet_count", "packet_capacity_min", "packet_capacity_max", "anchor_packet_swaps",
    "packet_value_class_count", "orbit_count", "min_family_leaf_depth", "max_family_leaf_depth",
    "min_window_count_J", "max_window_count_J", "total_ancestry_windows",
    "max_H_O", "max_K_O", "max_window_fibre", "all_ancestry_windows_constructed",
    "all_terminal_supports_equal_V_O", "all_K_le_H", "all_H_le_J",
    "balanced_packet_capacity_verified", "one_anchor_per_packet_verified",
    "all_packet_value_classes_assigned_to_windows", "ancestry_window_count_matches_orbit_schedule",
    "simultaneous_projection_sides_verified",
    "occurrence_tau_overrun_count", "nested_tau_overrun_count", "packet_value_tau_overrun_count",
    "basecase_output_distinct_failures", "two_basecase_comparison_count",
    "max_two_basecase_comparison_fibre_upper_bound", "sum_raw_occurrences_by_orbit", "sum_beta_O",
    "P_N_dyn", "P_N_mult", "P_N_stat", "anchor_pool_equals_bar_phi_image",
]

LEDGER = [
    ("Proposition 41", "Anchor-pool identity", "anchor-pool cardinality and equality with the complementary image"),
    ("Proposition 42", "Anchor allocation", "eligible anchors, selected anchors, and retained-family count"),
    ("Lemma 42", "Owner partition", "owned-value count and orbitwise owner totals"),
    ("Proposition 43", "Simultaneous open-set projection", "ancestry-window projection count and two recorded projection sides"),
    ("Proposition 44", "Sheaf/evaluation provenance", "materialized provenance and global value-fibre counts"),
    ("Proposition 45", "Reuse cost/share", "orbitwise mass and packet-value quotient statistics"),
    ("Lemma 43", "Base-case output distinctness", "base-case count and observed distinctness failures"),
    ("Lemma 44", "Two-base-case incidence-fibre bound", "comparison count and maximum local fibre"),
    ("Lemma 45", "Orbitwise geometric contraction", "maximum endpoint contraction exponent and joining depth"),
    ("Lemma 46", "Uniform depth estimate", "minimum and maximum adjusted-family ancestry depths"),
    ("Lemma 47", "Exact geometric exponent", "window count and accumulated geometric cost"),
    ("Lemma 48", "Aggregate normalization and partition", "raw occurrence conservation and owned-value mass"),
    ("Lemmas 49–52", "Depth normalization and orbitwise comparisons", "normalized masses and terminal support counts"),
]

def esc(x):
    return (str(x).replace("\\", r"\textbackslash{}").replace("_", r"\_")
            .replace("%", r"\%").replace("&", r"\&").replace("#", r"\#")
            .replace("{", r"\{").replace("}", r"\}"))

def hash_file(p: Path):
    h=hashlib.sha256()
    with p.open("rb") as f:
        for chunk in iter(lambda:f.read(1024*1024),b""): h.update(chunk)
    return h.hexdigest()

def make_report(rows):
    lines = [
        r"\documentclass[11pt]{article}", r"\usepackage[margin=0.85in]{geometry}",
        r"\usepackage{booktabs,longtable,array}", r"\usepackage[T1]{fontenc}",
        r"\title{Two-Sample Full Construction: Algorithmic Statistics Report}",
        r"\date{3 December 2026}", r"\begin{document}", r"\maketitle",
        r"\section*{Computational scope}",
        "Each sample was processed through the same finite construction pipeline: exact operation images; defining families and adjusted-family ancestry; base-case generators and certificates; anchor-pool construction and injective anchor selection; first-construction ownership of complementary values; full ordered-orbit occurrence construction; balanced fluid packetization with anchor reservation; packet--value quotient classes; ancestry-window assignment; and simultaneous geometric-contraction accounting. Tables below contain measured construction statistics and finite execution checks only.",
        r"\section*{Input families}", r"\begin{itemize}",
        r"\item Interval: $A=\{1,\ldots,1000\}$.",
        r"\item Prime powers: $A=\{23^0,23^1,\ldots,23^{63}\}$.",
        r"\end{itemize}", r"\section*{Image and orbit statistics}", r"\small",
        r"\begin{longtable}{lrr}", r"\toprule",
        r"Quantity & Interval & Prime powers \\ ", r"\midrule", r"\endhead",
    ]
    image_rows=[("Input cardinality N","N"),("Sum-image size","sumset_size"),("Product-image size","productset_size"),
                ("Selected operation image size","phi_image_size"),("Complementary image size","bar_phi_image_size"),
                ("Adjusted families / orbits","adjusted_family_count_M"),("Ordered occurrences","raw_ordered_occurrences"),
                ("Base cases","basecase_count"),("Minimum family ancestry depth","min_family_leaf_depth"),
                ("Maximum family ancestry depth","max_family_leaf_depth"),("Minimum window count J_N(O)","min_window_count_J"),
                ("Maximum window count J_N(O)","max_window_count_J"),("Total ancestry windows","total_ancestry_windows")]
    for label,key in image_rows:
        lines.append(esc(label)+" & "+" & ".join(esc(r.get(key,"")) for r in rows)+r" \\")
    lines += [r"\bottomrule",r"\end{longtable}",r"\normalsize",r"\section*{Anchor and packet statistics}",r"\small",
              r"\begin{longtable}{lrr}",r"\toprule",r"Quantity & Interval & Prime powers \\ ",r"\midrule",r"\endhead"]
    packet_rows=[("Anchor-pool size","anchor_pool_size"),("Eligible anchor count","eligible_anchor_count"),
                 ("Selected anchor count","anchor_count_selected"),("Balanced packet count","packet_count"),
                 ("Minimum packet capacity","packet_capacity_min"),("Maximum packet capacity","packet_capacity_max"),
                 ("Anchor-reservation swaps","anchor_packet_swaps"),("Packet--value quotient classes","packet_value_class_count")]
    for label,key in packet_rows:
        lines.append(esc(label)+" & "+" & ".join(esc(r.get(key,"")) for r in rows)+r" \\")
    lines += [r"\bottomrule",r"\end{longtable}",r"\normalsize",r"\section*{Ancestry windows and contraction statistics}",r"\small",
              r"\begin{longtable}{lrr}",r"\toprule",r"Quantity & Interval & Prime powers \\ ",r"\midrule",r"\endhead"]
    geo_rows=[("Maximum geometric joining depth H_N(O)","max_H_O"),("Maximum endpoint contraction K_N(O)","max_K_O"),
              ("Maximum window fibre size","max_window_fibre"),("Dynamic mass P_N dyn","P_N_dyn"),
              ("Multiplicative mass P_N mult","P_N_mult"),("Static mass P_N stat","P_N_stat"),
              ("Raw occurrence activation overruns","occurrence_tau_overrun_count"),
              ("Nested-record activation overruns","nested_tau_overrun_count"),
              ("Packet-value activation overruns","packet_value_tau_overrun_count")]
    for label,key in geo_rows:
        lines.append(esc(label)+" & "+" & ".join(esc(r.get(key,"")) for r in rows)+r" \\")
    lines += [r"\bottomrule",r"\end{longtable}",r"\normalsize",r"\section*{Current manuscript ledger cross-reference}",
              "The entries below identify the construction statistics associated with the current manuscript numbering.",
              r"\begin{longtable}{p{0.16\linewidth}p{0.31\linewidth}p{0.43\linewidth}}",r"\toprule",
              r"Label & Construction stage & Recorded quantities \\ ",r"\midrule",r"\endhead"]
    for label,stage,quantity in LEDGER:
        lines.append(esc(label)+" & "+esc(stage)+" & "+esc(quantity)+r" \\")
    lines += [r"\bottomrule",r"\end{longtable}",r"\section*{Finite execution checks}",r"\small",
              r"\begin{longtable}{p{0.55\linewidth}cc}",r"\toprule",r"Check & Interval & Prime powers \\ ",r"\midrule",r"\endhead"]
    checks=[("Anchor pool equals complementary image","anchor_pool_equals_bar_phi_image"),
            ("Anchor injection available","anchor_injection_available"),
            ("All ancestry windows constructed","all_ancestry_windows_constructed"),
            ("Terminal supports equal owned-value sets","all_terminal_supports_equal_V_O"),
            ("Raw occurrence total conserved","sum_raw_occurrences_by_orbit"),
            ("Balanced packet capacities verified","balanced_packet_capacity_verified"),
            ("Exactly one anchor witness per packet","one_anchor_per_packet_verified"),
            ("Every packet-value class assigned to a window","all_packet_value_classes_assigned_to_windows"),
            ("Ancestry window count matches orbit schedule","ancestry_window_count_matches_orbit_schedule"),
            ("Two sides recorded at every simultaneous projection","simultaneous_projection_sides_verified"),
            ("Orbitwise endpoint contraction K_N(O) <= H_N(O)","all_K_le_H"),
            ("Geometric depth H_N(O) <= J_N(O)","all_H_le_J"),
            ("Zero occurrence-window overruns","occurrence_tau_overrun_count"),
            ("Zero nested-record window overruns","nested_tau_overrun_count"),
            ("Zero packet-value window overruns","packet_value_tau_overrun_count"),
            ("Base-case output distinctness failures","basecase_output_distinct_failures")]
    for label,key in checks:
        vals=[]
        for r in rows:
            v=r.get(key,"")
            if key=="sum_raw_occurrences_by_orbit": v=(int(v)==int(r["raw_ordered_occurrences"]))
            elif key in ("occurrence_tau_overrun_count","nested_tau_overrun_count","packet_value_tau_overrun_count","basecase_output_distinct_failures"): v=(int(v)==0)
            vals.append("PASS" if v is True else ("FAIL" if v is False else esc(v)))
        lines.append(esc(label)+" & "+" & ".join(vals)+r" \\")
    lines += [r"\bottomrule",r"\end{longtable}",r"\normalsize",r"\section*{Reproducibility}",
              "The accompanying archive contains the executable driver and engine, complete per-sample construction records, occurrence and ownership ledgers, anchor assignments, balanced packet assignments, packet--value quotient records, ancestry-window projection records, machine-readable statistics, and SHA-256 artifact manifests.",
              r"\end{document}"]
    REPORT.write_text("\n".join(lines)+"\n",encoding="utf-8")

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--resume",action="store_true",help="reuse completed sample directories with run_summary.json")
    opts=ap.parse_args()
    if not ENGINE.exists(): raise SystemExit(f"Missing engine: {ENGINE}")
    if OUT.exists() and not opts.resume: shutil.rmtree(OUT)
    OUT.mkdir(parents=True,exist_ok=True)
    rows=[]
    for sample,args in SAMPLES:
        dest=OUT/sample
        if not (opts.resume and (dest/"run_summary.json").exists()):
            cmd=[sys.executable,str(ENGINE),*args,"--out",str(dest)]
            print("RUN:"," ".join(cmd),flush=True)
            subprocess.run(cmd,check=True)
        summary=json.loads((dest/"run_summary.json").read_text(encoding="utf-8"))
        stats=json.loads((dest/"construction_statistics.json").read_text(encoding="utf-8"))
        # Independently audit the ordered occurrence ledger's packet capacities
        # and anchor witnesses, then reconcile packet/window and ancestry counts.
        packet_counts=Counter(); anchor_counts=Counter(); occurrence_rows=0
        with gzip.open(dest/"ordered_occurrence_ledger.csv.gz","rt",newline="",encoding="utf-8") as f:
            for rec in csv.DictReader(f):
                pid=int(rec["packet_id"]); packet_counts[pid]+=1; occurrence_rows+=1
                if int(rec["is_anchor_witness"]): anchor_counts[pid]+=1
        M=int(summary["packet_count"]); N=int(summary["N"]); q,r=divmod(N*N,M)
        summary["balanced_packet_capacity_verified"]=(occurrence_rows==N*N and len(packet_counts)==M and sorted(packet_counts.values())==sorted([q+1]*r+[q]*(M-r)))
        summary["one_anchor_per_packet_verified"]=(len(anchor_counts)==M and all(anchor_counts.get(pid,0)==1 for pid in range(M)))
        mapped_classes=0
        with (dest/"packet_activation_window_map.csv").open(encoding="utf-8") as f:
            for x in csv.DictReader(f): mapped_classes+=int(x["packet_value_class_count"])
        summary["all_packet_value_classes_assigned_to_windows"]=(mapped_classes==int(summary["packet_value_class_count"]))
        mass_rows=list(csv.DictReader((dest/"orbitwise_mass_and_entropy_metrics.csv").open(encoding="utf-8")))
        expected_windows=sum(int(float(x["J_N_O"])) for x in mass_rows)
        projection_rows=list(csv.DictReader((dest/"ancestry_window_projection_summary.csv").open(encoding="utf-8")))
        summary["ancestry_window_count_matches_orbit_schedule"]=(len(projection_rows)==expected_windows)
        summary["simultaneous_projection_sides_verified"]=(bool(projection_rows) and all(int(x["trajectory_sides"])==2 for x in projection_rows))
        # Keep numerical fields only; no proof-status or theorem-status ledger.
        summary.pop("status_counts",None)
        summary["sample"]=sample
        stats["sample"]=sample
        (dest/"run_summary.json").write_text(json.dumps(summary,indent=2,sort_keys=True)+"\n",encoding="utf-8")
        (dest/"construction_statistics.json").write_text(json.dumps(stats,indent=2,sort_keys=True)+"\n",encoding="utf-8")
        meta=json.loads((dest/"run_metadata.json").read_text(encoding="utf-8"))
        meta["manuscript_source"]="Alg_Complexity_Bounds_Final(8).pdf"
        meta["manuscript_source_sha256"]=hash_file(ROOT/"reference"/"Alg_Complexity_Bounds_Final(8).pdf") if (ROOT/"reference"/"Alg_Complexity_Bounds_Final(8).pdf").exists() else "067be01357fc143be5e91d84fea20a2bed09d48a69ac13b3831ea1e38619b7ad"
        meta["packet_rule"]="reserve one distinct anchor witness occurrence for each orbit; distribute all remaining ordered occurrences in stream order into the remaining exact packet capacities, giving each packet exactly q or q+1 occurrences"
        meta["geometric_rule"]="adjusted-family ancestry supplies L_N(O); group consecutive blocks of b_N=floor(log(log N)) ancestry levels into J_N(O)=ceil(L_N(O)/b_N) simultaneous trajectory-versus-aggregate-complement projections; balanced packets are assigned to these windows within each owner orbit"
        (dest/"run_metadata.json").write_text(json.dumps(meta,indent=2,sort_keys=True)+"\n",encoding="utf-8")
        # Retain only construction statistics; remove proof-status ledger artifacts if present.
        for unwanted in ("section_9_3_10_lemma_theorem_ledger.csv","supporting_structure_ledger.csv","main_theorem_finite_diagnostic.json"):
            (dest/unwanted).unlink(missing_ok=True)
        # Refresh exact artifact hashes after the report-oriented cleanup.
        manifest=[]
        for f in sorted(x for x in dest.iterdir() if x.is_file() and x.name!="artifact_manifest.json" and not x.name.startswith(".")):
            manifest.append({"file":f.name,"bytes":f.stat().st_size,"sha256":hash_file(f)})
        (dest/"artifact_manifest.json").write_text(json.dumps(manifest,indent=2)+"\n",encoding="utf-8")
        rows.append(summary)
    with (OUT/"two_sample_comparison.csv").open("w",newline="",encoding="utf-8") as f:
        w=csv.DictWriter(f,fieldnames=FIELDS,extrasaction="ignore"); w.writeheader(); w.writerows(rows)
    (OUT/"two_sample_comparison.json").write_text(json.dumps(rows,indent=2,sort_keys=True)+"\n",encoding="utf-8")
    make_report(rows)
    with zipfile.ZipFile(ZIP_PATH,"w",zipfile.ZIP_DEFLATED,compresslevel=6) as z:
        z.write(Path(__file__),Path(__file__).name); z.write(ENGINE,ENGINE.name)
        for f in sorted(OUT.rglob("*")):
            if f.is_file(): z.write(f,f.relative_to(ROOT))
    print(json.dumps({"samples":rows,"report":str(REPORT),"zip":str(ZIP_PATH)},indent=2,default=str))

if __name__=="__main__": main()
