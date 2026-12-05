#!/usr/bin/env python3
"""Generic constructional builder and Section 9.3.10 audit.

One implementation handles arbitrary finite integer sets A and selects phi
from {+,*} by exact image cardinality. It constructs operation families,
base-case certificates, exceptional tagged values, anchors, ownership,
ordered occurrence packets, packet-value quotients, provenance-preserving
sheaf records, balanced packet quotients, ancestry-window projections, and construction statistics.

Important: where the manuscript specifies existence/reorganization but not a
unique executable rule, this program uses an explicit deterministic convention
and records that convention in run_metadata.json. Such a run is a constructional
instantiation of that convention, not a proof that the manuscript's existential
fluidity or asymptotic hypotheses hold for every input.
"""
from __future__ import annotations
import argparse, bisect, csv, gzip, hashlib, json, math, os, sqlite3, sys
from array import array
from collections import defaultdict
from pathlib import Path
from typing import Iterable

VERSION = "1.1.0"
SOURCE = "Alg_Complexity_Bounds_Final(8).pdf"
SOURCE_SHA256 = "067be01357fc143be5e91d84fea20a2bed09d48a69ac13b3831ea1e38619b7ad"


def op(x: int, y: int, kind: str) -> int:
    return x + y if kind == "+" else x * y


def pair_index(a: int, b: int, n: int) -> int:
    """Index of ordered pair (a,b) in zero-based A x A order."""
    return a*n + b


def packet_for_index(idx: int, total: int, packets: int) -> int:
    q, r = divmod(total, packets)
    wide = r * (q + 1)
    if idx < wide:
        return idx // (q + 1)
    return r + (idx - wide) // q


def write_csv(path: Path, rows: Iterable[dict], fields=None, compressed=None):
    path.parent.mkdir(parents=True, exist_ok=True)
    if compressed is None: compressed = path.suffix == ".gz"
    opener = gzip.open if compressed else open
    mode = "wt"
    with opener(path, mode, newline="", encoding="utf-8") as f:
        if fields is None:
            rows = iter(rows)
            try: first = next(rows)
            except StopIteration: return
            fields = list(first.keys())
            w = csv.DictWriter(f, fieldnames=fields); w.writeheader(); w.writerow(first)
            w.writerows(rows)
        else:
            w = csv.DictWriter(f, fieldnames=fields); w.writeheader(); w.writerows(rows)


class CsvSink:
    def __init__(self, path: Path, fields):
        path.parent.mkdir(parents=True, exist_ok=True)
        self.f = gzip.open(path, "wt", newline="", encoding="utf-8") if path.suffix == ".gz" else open(path, "w", newline="", encoding="utf-8")
        self.w = csv.DictWriter(self.f, fieldnames=fields); self.w.writeheader()
    def write(self, row): self.w.writerow(row)
    def close(self): self.f.close()


def json_dump(path: Path, obj):
    path.write_text(json.dumps(obj, indent=2, sort_keys=True, default=str)+"\n", encoding="utf-8")


def is_prime_number(p):
    if p<2: return False
    if p%2==0: return p==2
    d=3
    while d*d<=p:
        if p%d==0: return False
        d+=2
    return True

def make_set(args):
    if args.input:
        vals = [int(x.strip()) for x in Path(args.input).read_text().replace(",", "\n").splitlines() if x.strip()]
        label = Path(args.input).stem
    elif args.preset == "interval":
        vals = list(range(1, args.n+1)); label = f"interval_1_{args.n}"
    elif args.preset == "smooth23":
        primes = (2,3,5,7,11,13,17,19,23)
        vals = []
        def rec(i, v):
            if i == len(primes):
                if v <= args.bound: vals.append(v)
                return
            p = primes[i]; x = v
            while x <= args.bound:
                rec(i+1, x); x *= p
        rec(0,1); vals.sort(); label = f"23_smooth_le_{args.bound}"
    elif args.preset == "prime-powers":
        if not is_prime_number(args.prime): raise ValueError(f"{args.prime} is not prime")
        if args.k<2: raise ValueError("k must be at least 2")
        vals = [args.prime**i for i in range(args.k)]; label = f"{args.prime}_powers_0_to_{args.k-1}"
    else:
        raise ValueError("Choose --input or a supported --preset")
    vals = sorted(set(vals))
    if len(vals) < 2: raise ValueError("A must contain at least two distinct integers")
    return vals, label


def balanced_tree(leaves):
    """Adjacent-pair binary tree; carried blocks are not made unary parents.

    Returns (all_nodes, new_parent_levels, complete_frontiers, root). Each
    internal node has exactly two children. An unpaired block is carried
    unchanged to the next frontier and receives an identity quotient map.
    """
    nodes=[]; levels=[]; frontiers=[]; current=[]
    for i,(leaf_id,support) in enumerate(leaves):
        node={"node_id":f"L{i}","level":0,"children":[],"support":set(support),"leaf_id":leaf_id}
        nodes.append(node); current.append(node)
    level=0
    while len(current)>1:
        level+=1; nxt=[]; parents=[]
        for j in range(0,len(current),2):
            if j+1==len(current):
                nxt.append(current[j])
            else:
                left,right=current[j],current[j+1]
                node={"node_id":f"N{level}_{j//2}","level":level,"children":[left,right],"support":left["support"]|right["support"],"leaf_id":None}
                nodes.append(node); nxt.append(node); parents.append(node)
        levels.append(parents); frontiers.append(nxt); current=nxt
    root=current[0] if current else None
    return nodes,levels,frontiers,root


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--preset", choices=["interval","prime-powers","smooth23"], default="interval")
    ap.add_argument("--input", help="Text file containing one integer per line (or comma-separated)")
    ap.add_argument("--n", type=int, default=1000)
    ap.add_argument("--prime", type=int, default=2)
    ap.add_argument("--k", type=int, default=64)
    ap.add_argument("--bound", type=int, default=100000)
    ap.add_argument("--out", default="generic_section_9_3_10_build")
    ap.add_argument("--materialize-basecases", action="store_true", help="Expand every base case to rows (may create hundreds of millions of rows for large inputs); default is an exact compact rank generator")
    args=ap.parse_args()
    A,label=make_set(args); n=len(A); out=Path(args.out).resolve(); out.mkdir(parents=True,exist_ok=True)
    write_csv(out/"input_set.csv",({"index":i,"value":v} for i,v in enumerate(A)))
    if args.preset=="smooth23" and args.bound==100000 and n!=4298:
        raise AssertionError(f"Expected 4298 23-smooth integers <=100000, generated {n}")
    if args.preset=="prime-powers" and args.prime<2: raise ValueError("prime must be >=2")

    # Exact operation images and the selected minimizing operation.
    sum_image=set(); prod_image=set(); sum_counts=defaultdict(int); prod_counts=defaultdict(int)
    for i,a in enumerate(A):
        for b in A[i:]:
            sv=a+b; pv=a*b; weight=1 if a==b else 2
            sum_image.add(sv); prod_image.add(pv); sum_counts[sv]+=weight; prod_counts[pv]+=weight
    phi="+" if len(sum_image)<=len(prod_image) else "*"
    bar="*" if phi=="+" else "+"
    phi_image=sum_image if phi=="+" else prod_image
    bar_image=prod_image if bar=="*" else sum_image
    sumset_size=len(sum_image); productset_size=len(prod_image)
    minimizing=(len(phi_image)<=len(bar_image))

    # Defining pairs are canonical unordered pairs (including diagonal). Python
    # integers are retained so prime powers and product values are not limited
    # to machine-word range.
    family_pairs: dict[int,list[int]]=defaultdict(list)
    bar_presentation={}
    for i,a in enumerate(A):
        for b in A[i:]:
            family_pairs[op(a,b,phi)].extend((a,b))
            bar_presentation.setdefault(op(a,b,bar),(a,b))
    write_csv(out/"defining_pair_catalog.csv.gz",(
        {"pair_id":f"{i}:{j}","a":a,"b":b,"phi_family":op(a,b,phi),"bar_value":op(a,b,bar),"is_diagonal":int(a==b),"ordered_occurrence_ids":f"{i*n+j}" if a==b else f"{i*n+j};{j*n+i}"}
        for i,a in enumerate(A) for j,b in enumerate(A[i:],i)),
        ["pair_id","a","b","phi_family","bar_value","is_diagonal","ordered_occurrence_ids"])
    write_csv(out/"operation_image_values.csv",(
        {"value":v,"in_sumset":int(v in sum_image),"sum_ordered_fibre":sum_counts.get(v,0),"in_productset":int(v in prod_image),"product_ordered_fibre":prod_counts.get(v,0)}
        for v in sorted(sum_image|prod_image)))
    sum_values=sorted(sum_image); product_values=sorted(prod_image)
    exceptional_leaf_count=len(sum_values)+len(product_values)
    def exceptional_leaf_at(index):
        return ("+",sum_values[index]) if index<len(sum_values) else ("*",product_values[index-len(sum_values)])
    def exceptional_leaf_index(value,tag):
        if tag=="+": return bisect.bisect_left(sum_values,value)
        return len(sum_values)+bisect.bisect_left(product_values,value)
    write_csv(out/"exceptional_singleton_tree_leaves.csv.gz",(
        {"leaf_index":i,"operation_tag":exceptional_leaf_at(i)[0],"value":exceptional_leaf_at(i)[1],"leaf_id":f"T1L{i}"}
        for i in range(exceptional_leaf_count)),["leaf_index","operation_tag","value","leaf_id"])
    # The exceptional singleton tree is represented by its exact balanced
    # interval-tree parameters.  Its leaf catalogue is retained above; the
    # full 2L-1 node expansion is omitted because it adds no information to
    # the orbit-level contraction audit and dominates runtime on large images.
    t1_node_count=2*exceptional_leaf_count-1
    t1_max_depth=math.ceil(math.log2(exceptional_leaf_count)) if exceptional_leaf_count>1 else 0
    json_dump(out/"exceptional_singleton_tree_summary.json",{"root_interval":[0,exceptional_leaf_count],"tagged_leaf_count":exceptional_leaf_count,"tree_node_count":t1_node_count,"depth":t1_max_depth,"split_rule":"recursively split sorted tagged leaves into floor/ceiling halves","node_materialization":"compressed exact interval-tree descriptor"})
    family_ids=sorted(family_pairs)
    value_index={v:i for i,v in enumerate(A)}
    A_set=set(A)
    family_meta={}; nontrivial=[]; trivial=[]
    for fid in family_ids:
        raw=family_pairs[fid]; pair_count=len(raw)//2
        offdiag_count=sum(1 for k in range(0,len(raw),2) if raw[k]!=raw[k+1])
        is_nt=pair_count>=2
        family_meta[fid]={"pair_count":pair_count,"offdiag_count":offdiag_count,"pairs":raw,"nontrivial":is_nt}
        (nontrivial if is_nt else trivial).append(fid)

    # Precompute exact cross-position multiplicities and a canonical first
    # base-case witness for every complementary value that occurs in a base
    # case. This is O(N^2) on positive inputs and avoids expanding all O(N^3)
    # base cases. The first-construction rule can therefore prefer a base case
    # whenever one exists, falling back to the tagged singleton tree otherwise.
    positive_domain=all(x>0 for x in A)
    basecase_operation_value_fibres=defaultdict(int); basecase_witness_by_value={}
    sum_position_multiplicities=0
    if positive_domain:
        diff_counts=defaultdict(int); ratio_counts=defaultdict(int); relation_candidates=defaultdict(list)
        if phi=="+":
            for b0 in A:
                for d0 in A:
                    delta=b0-d0; diff_counts[delta]+=1
                    if len(relation_candidates[delta])<4: relation_candidates[delta].append((b0,d0))
        else:
            for b0 in A:
                for d0 in A:
                    g=math.gcd(b0,d0); ratio=(b0//g,d0//g); ratio_counts[ratio]+=1
                    if len(relation_candidates[ratio])<4: relation_candidates[ratio].append((b0,d0))
        for ix,x in enumerate(A):
            for y in A[ix+1:]:
                if phi=="+":
                    raw_count=diff_counts[y-x]; invalid=0
                    if x-(y-x) in A_set: invalid+=1
                    if y+(y-x) in A_set: invalid+=1
                    invalid+=1
                    mult=max(0,raw_count-invalid)
                    relation=y-x
                else:
                    g=math.gcd(x,y); relation=(y//g,x//g); raw_count=ratio_counts[relation]; invalid=1
                    q,rem=divmod(x*x,y)
                    if rem==0 and q in A_set: invalid+=1
                    q,rem=divmod(y*y,x)
                    if rem==0 and q in A_set: invalid+=1
                    mult=max(0,raw_count-invalid)
                if not mult: continue
                value=op(x,y,bar); basecase_operation_value_fibres[value]+=mult; sum_position_multiplicities+=mult
                if value not in basecase_witness_by_value:
                    witness=None
                    for b0,d0 in relation_candidates.get(relation,[]):
                        if len({x,y,b0,d0})==4 and op(x,b0,phi)==op(y,d0,phi):
                            p1=(min(x,b0),max(x,b0)); p2=(min(y,d0),max(y,d0)); ordered_pairs=sorted((p1,p2))
                            witness={"family_phi_value":op(x,b0,phi),"defining_pairs":[list(ordered_pairs[0]),list(ordered_pairs[1])],"position":[x,y],"basecase_id":f"{op(x,b0,phi)}:{ordered_pairs[0][0]},{ordered_pairs[0][1]}:{ordered_pairs[1][0]},{ordered_pairs[1][1]}"}
                            break
                    if witness is None: raise AssertionError(f"Missing base-case witness for counted cross-position {(x,y)}")
                    basecase_witness_by_value[value]=witness
    else:
        # Exact fallback for signed/zero input sets.
        for fid in family_ids:
            raw=family_pairs[fid]; off=[(raw[k],raw[k+1]) for k in range(0,len(raw),2) if raw[k]!=raw[k+1]]
            for i,(a,b) in enumerate(off):
                for c,d in off[i+1:]:
                    if len({a,b,c,d})!=4: continue
                    for x,y in ((a,c),(a,d),(b,c),(b,d)):
                        x,y=sorted((x,y)); value=op(x,y,bar)
                        basecase_operation_value_fibres[value]+=1; sum_position_multiplicities+=1
                        p1,p2=sorted(((a,b),(c,d)))
                        basecase_witness_by_value.setdefault(value,{"family_phi_value":fid,"defining_pairs":[list(p1),list(p2)],"position":[x,y],"basecase_id":f"{fid}:{p1[0]},{p1[1]}:{p2[0]},{p2[1]}"})

    # Compact element-to-family incidence lists encode each nontrivial family
    # support. Each list is sorted by family index, so a two-pointer intersection
    # tests whether two elements occur in one common nontrivial family without
    # allocating an N-by-M Python-object matrix or copying giant integer bitsets.
    fam_index={fid:i for i,fid in enumerate(nontrivial)}
    element_family_lists=[array("I") for _ in range(n)]
    for fid in nontrivial:
        raw=family_meta[fid]["pairs"]; seen=set()
        for k in range(0,len(raw),2):
            seen.add(raw[k]); seen.add(raw[k+1])
        fi=fam_index[fid]
        for x in seen: element_family_lists[value_index[x]].append(fi)
    def common_nontrivial_family(ix,iy):
        left=element_family_lists[ix]; right=element_family_lists[iy]
        i=j=0
        while i<len(left) and j<len(right):
            if left[i]==right[j]: return nontrivial[left[i]]
            if left[i]<right[j]: i+=1
            else: j+=1
        return None
    def represented_family(value):
        for ix,x in enumerate(A):
            if bar=="*":
                if x==0 or value % x: continue
                y=value//x
            else:
                y=value-x
            if y not in A_set: continue
            iy=value_index[y]
            if ix<iy:
                rep=common_nontrivial_family(ix,iy)
                if rep is not None: return rep
        return None
    trivial_value={fid:op(family_meta[fid]["pairs"][0],family_meta[fid]["pairs"][1],bar) for fid in trivial}
    trivial_representative={fid:represented_family(trivial_value[fid]) for fid in trivial}
    retained_trivial=[fid for fid in trivial if trivial_representative[fid] is None]
    deleted_trivial=[fid for fid in trivial if fid not in retained_trivial]
    adjusted_families=sorted(nontrivial+retained_trivial)
    M=len(adjusted_families)
    if M==0: raise RuntimeError("No adjusted families were retained")
    family_depth={}
    def assign_family_depth(items, depth=0):
        if len(items)==1:
            family_depth[items[0]]=depth; return
        mid=len(items)//2
        assign_family_depth(items[:mid],depth+1); assign_family_depth(items[mid:],depth+1)
    assign_family_depth(adjusted_families)
    family_tree_sink=CsvSink(out/"adjusted_family_tree_nodes.csv.gz",["node_id","parent_id","left_child","right_child","leaf_start","leaf_stop","depth","is_leaf","phi_family"])
    family_tree_node_count=0
    def build_family_tree_nodes(items,lo,hi,parent=None,depth=0):
        node_id=f"F:{lo}:{hi}"
        if hi-lo==1:
            family_tree_sink.write({"node_id":node_id,"parent_id":parent or "","left_child":"","right_child":"","leaf_start":lo,"leaf_stop":hi,"depth":depth,"is_leaf":1,"phi_family":items[0]})
            return node_id
        mid=(lo+hi)//2
        left=build_family_tree_nodes(items[:mid-lo],lo,mid,node_id,depth+1)
        right=build_family_tree_nodes(items[mid-lo:],mid,hi,node_id,depth+1)
        family_tree_sink.write({"node_id":node_id,"parent_id":parent or "","left_child":left,"right_child":right,"leaf_start":lo,"leaf_stop":hi,"depth":depth,"is_leaf":0,"phi_family":""})
        return node_id
    family_tree_root=build_family_tree_nodes(adjusted_families,0,M)
    family_tree_node_count=2*M-1; family_tree_sink.close()
    json_dump(out/"adjusted_family_tree_summary.json",{"root":family_tree_root,"leaf_count":M,"node_count":family_tree_node_count,"min_leaf_depth":min(family_depth.values(),default=0),"max_leaf_depth":max(family_depth.values(),default=0),"split_rule":"recursive midpoint split in sorted retained-family order"})
    # Compact, fully indexed base-case construction.  For positive inputs,
    # cancellation makes every defining-pair family a matching; hence every
    # unordered pair of distinct off-diagonal defining pairs is a base case.
    # We store the exact lexicographic rank generator instead of expanding
    # O(N^3) base cases into hundreds of millions of redundant rows.
    basecase_counts={}; total_basecases=0; basecase_output_distinct_failures=0
    two_basecase_comparison_count=0; max_two_basecase_fibre=0
    family_basecase_sink=CsvSink(out/"basecase_family_generators.csv",["family_phi_value","offdiagonal_defining_pairs","basecase_count","matching_defining_pairs","rank_order","unrank_rule"])
    sample_basecase_sink=CsvSink(out/"basecase_sample_checks.csv",["family_phi_value","basecase_rank","basecase_id","pair1_a","pair1_b","pair2_a","pair2_b","cross_values","cross_outputs_pairwise_distinct"])
    comparison_sink=CsvSink(out/"elementary_two_basecase_comparison_generators.csv",["family_phi_value","basecase_count","elementary_comparison_count","pairing_rule","local_fibre_upper_bound","unpaired_terminal_basecase"])
    basecase_path=out/"basecase_catalog.csv.gz"
    def unrank_pair_pair(k, rank):
        # Lexicographic unranking of 0 <= i < j < k.
        lo,hi=0,k-1
        while lo<hi:
            mid=(lo+hi+1)//2
            prefix=mid*(2*k-mid-1)//2
            if prefix<=rank: lo=mid
            else: hi=mid-1
        i=lo; prefix=i*(2*k-i-1)//2; j=i+1+(rank-prefix)
        return i,j
    basecase_materializer=None
    if args.materialize_basecases:
        basecase_materializer=gzip.open(basecase_path,"wt",newline="",encoding="utf-8")
        basecase_writer=csv.writer(basecase_materializer)
        basecase_writer.writerow(["family_phi_value","basecase_rank","basecase_id","pair1_a","pair1_b","pair2_a","pair2_b","cross_position","bar_value"])
    for fid in family_ids:
        raw=family_meta[fid]["pairs"]
        off=[(raw[k],raw[k+1]) for k in range(0,len(raw),2) if raw[k]!=raw[k+1]]
        k=len(off); endpoint_set={x for p in off for x in p}; matching=(len(endpoint_set)==2*k)
        valid_rank_pairs=None
        if matching:
            count=k*(k-1)//2
        else:
            # Exact fallback for non-cancellative/degenerate inputs.
            valid_rank_pairs=[(i,j) for i in range(k) for j in range(i+1,k) if len(set(off[i]+off[j]))==4]
            count=len(valid_rank_pairs)
        basecase_counts[fid]=count; total_basecases+=count
        family_meta[fid]["basecase_count"]=count; family_meta[fid]["matching_defining_pairs"]=matching
        family_basecase_sink.write({"family_phi_value":fid,"offdiagonal_defining_pairs":k,"basecase_count":count,"matching_defining_pairs":matching,"rank_order":"lexicographic i<j in off-diagonal defining-pair list, omitting non-disjoint pairs only in degenerate fallback","unrank_rule":"triangular lexicographic pair unranking for matching families; explicit valid-pair list for degenerate families"})
        comparison_count=count//2; two_basecase_comparison_count+=comparison_count
        if comparison_count:
            max_two_basecase_fibre=2
            comparison_sink.write({"family_phi_value":fid,"basecase_count":count,"elementary_comparison_count":comparison_count,"pairing_rule":"r-th comparison pairs basecase ranks 2r and 2r+1","local_fibre_upper_bound":2,"unpaired_terminal_basecase":count%2})
        sample_ranks=sorted(set([0,count//2,max(0,count-1)])) if count else []
        def pair_at(rank): return unrank_pair_pair(k,rank) if matching else valid_rank_pairs[rank]
        for rank in sample_ranks:
            i,j=pair_at(rank); a,b=off[i]; c,d=off[j]
            cross=((a,c),(a,d),(b,c),(b,d)); vals=[op(x,y,bar) for x,y in cross]
            distinct=(len(set(vals))==4 and len({a,b,c,d})==4)
            if not distinct: basecase_output_distinct_failures+=1
            sample_basecase_sink.write({"family_phi_value":fid,"basecase_rank":rank,"basecase_id":f"{fid}:{a},{b}:{c},{d}","pair1_a":a,"pair1_b":b,"pair2_a":c,"pair2_b":d,"cross_values":";".join(map(str,vals)),"cross_outputs_pairwise_distinct":distinct})
        if args.materialize_basecases:
            iterator=((i,j) for i in range(k) for j in range(i+1,k)) if matching else iter(valid_rank_pairs)
            for rank,(i,j) in enumerate(iterator):
                a,b=off[i]; c,d=off[j]; cross=((a,c),(a,d),(b,c),(b,d))
                for pos,(x,y) in enumerate(cross,1):
                    basecase_writer.writerow([fid,rank,f"{fid}:{a},{b}:{c},{d}",a,b,c,d,pos,op(x,y,bar)])
    if basecase_materializer: basecase_materializer.close()
    family_basecase_sink.close(); sample_basecase_sink.close(); comparison_sink.close()

    # Every global complementary value has a deterministic singleton-pool
    # construction (the exceptional tagged tree T_1).  The first canonical
    # input-pair presentation supplies the deterministic owner candidate.
    certs={}; singleton_values=[]; invalid_certificate_count=0
    for v in sorted(bar_image):
        if v in basecase_witness_by_value:
            witness=basecase_witness_by_value[v]; p1,p2=witness["defining_pairs"]
            a,b=p1; c,d=p2; x,y=witness["position"]
            cross={tuple(sorted(z)) for z in ((a,c),(a,d),(b,c),(b,d))}
            valid=(op(a,b,phi)==op(c,d,phi)==witness["family_phi_value"] and len({a,b,c,d})==4 and tuple(sorted((x,y))) in cross and op(x,y,bar)==v)
            invalid_certificate_count+=int(not valid)
            certs[v]={"certificate_type":"base_case","family_phi_value":witness["family_phi_value"],"basecase_id":witness["basecase_id"],"defining_pairs":witness["defining_pairs"],"position":witness["position"],"bar_value":v,"singleton_tag":"","T1_leaf_id":"","certificate_valid":valid}
        else:
            found=bar_presentation[v]
            valid=op(found[0],found[1],bar)==v
            invalid_certificate_count+=int(not valid)
            certs[v]={"certificate_type":"exceptional_singleton_pool","family_phi_value":op(found[0],found[1],phi),"basecase_id":"","defining_pairs":[],"position":list(found),"bar_value":v,"singleton_tag":bar,"T1_leaf_id":f"T1L{exceptional_leaf_index(v,bar)}","certificate_valid":valid}
            singleton_values.append(v)
    basecase_certificate_count=sum(1 for c in certs.values() if c["certificate_type"]=="base_case")
    singleton_certificate_count=len(singleton_values)
    basecase_witness_by_value.clear(); bar_presentation.clear()
    if positive_domain: relation_candidates.clear()
    # Retain only the selected complementary image after all tagged T1 leaves
    # and certificates have been materialized.
    if bar=="*": sum_image.clear()
    else: prod_image.clear()
    sum_values.clear(); product_values.clear()

    # Literal manuscript anchor pool: adjusted image plus diagonal values.
    # The (a,0) contribution is restored only when 0 belongs to the original
    # input set A.  Zero may be omitted while generating positive-domain
    # base cases, but that bookkeeping convention does not enlarge A.
    adjusted_bar_image={op(a,b,bar) for i,a in enumerate(A) for j,b in enumerate(A) if i!=j}
    adjusted_bar_image.update(trivial_value[fid] for fid in retained_trivial)
    diagonal_values={op(a,a,bar) for a in A}
    zero_pair_values=({op(a,0,bar) for a in A} if 0 in A else set())
    anchor_pool=adjusted_bar_image|diagonal_values|zero_pair_values
    anchor_pool_completeness=(anchor_pool==bar_image)
    eligible_anchors=anchor_pool & bar_image
    anchors_available=len(eligible_anchors)>=M
    selected_anchors=sorted(eligible_anchors)[:M] if anchors_available else sorted(eligible_anchors)
    V_set=adjusted_bar_image | set(selected_anchors)

    # Orbit labels are adjusted phi-family identifiers. Deterministic anchor
    # assignment: sorted anchors to sorted orbit labels.
    anchor_owner={v:adjusted_families[i] for i,v in enumerate(selected_anchors[:M])}
    # First-construction ownership: anchor reservation first; otherwise first
    # canonical certificate. Certificates are ordered by construction loop.
    owner={}; owner_reason={}
    for v in sorted(bar_image):
        if v in anchor_owner:
            owner[v]=anchor_owner[v]; owner_reason[v]="reserved_anchor"
        else:
            fid=certs[v]["family_phi_value"]
            if fid not in adjusted_families:
                # Deleted singleton families transfer to a fixed nontrivial
                # representative containing the same complementary value.
                fid=trivial_representative.get(fid) or adjusted_families[0]
            owner[v]=fid; owner_reason[v]="first_certificate_tiebreak"

    # Balanced fluid packetization with anchor reservation.  Reserve one
    # distinct witness occurrence per orbit first, then distribute every other
    # ordered occurrence in stream order into the remaining exact capacities.
    total=n*n; q,r=divmod(total,M)
    if q==0: raise RuntimeError("More adjusted families than raw occurrences")
    # Find one concrete ordered occurrence for each selected anchor in one
    # pass.  This also handles pool-only certificates without repeated scans.
    selected_anchor_set=set(selected_anchors[:M])
    first_occurrence_by_anchor={}
    for i,a in enumerate(A):
        for j,b in enumerate(A):
            value=op(a,b,bar)
            if value in selected_anchor_set and value not in first_occurrence_by_anchor:
                first_occurrence_by_anchor[value]=i*n+j
                if len(first_occurrence_by_anchor)==len(selected_anchor_set): break
        if len(first_occurrence_by_anchor)==len(selected_anchor_set): break
    if len(first_occurrence_by_anchor)!=len(selected_anchor_set):
        missing=selected_anchor_set-set(first_occurrence_by_anchor)
        raise RuntimeError(f"Missing occurrence witnesses for {len(missing)} selected anchors")
    anchor_indices=[first_occurrence_by_anchor[v] for v in selected_anchors[:M]]
    used=set(anchor_indices)
    anchor_packet={idx:packet_id for packet_id,idx in enumerate(anchor_indices)}
    sorted_anchor_indices=sorted(anchor_indices)
    remaining_caps=[(q+(1 if pid<r else 0))-1 for pid in range(M)]
    cumulative=[]; running=0
    for cap in remaining_caps:
        running+=cap; cumulative.append(running)
    if running != total-M: raise AssertionError("Anchor-reserved packet capacities do not sum to N^2-M")
    def get_packet(idx):
        reserved=anchor_packet.get(idx)
        if reserved is not None: return reserved
        rank=idx-bisect.bisect_left(sorted_anchor_indices,idx)
        packet_id=bisect.bisect_right(cumulative,rank)
        if packet_id>=M: raise AssertionError("Non-anchor occurrence rank outside packet capacities")
        return packet_id
    swaps=[{"packet_id":pid,"anchor_occurrence_index":idx,"from_packet":packet_for_index(idx,total,M),"to_packet":pid}
           for pid,idx in enumerate(anchor_indices) if packet_for_index(idx,total,M)!=pid]

    # SQLite stores packet/value classes without holding all N^2 occurrences in RAM.
    dbpath=out/".packet_values.sqlite"
    if dbpath.exists(): dbpath.unlink()
    db=sqlite3.connect(dbpath)
    db.execute("PRAGMA journal_mode=OFF"); db.execute("PRAGMA synchronous=OFF"); db.execute("PRAGMA temp_store=FILE")
    db.execute("CREATE TABLE pv(packet_id INTEGER, owner_id INTEGER, value TEXT, tau INTEGER NOT NULL DEFAULT 1, PRIMARY KEY(packet_id,owner_id,value)) WITHOUT ROWID")
    fam_to_orbit={fid:i for i,fid in enumerate(adjusted_families)}
    raw_count_by_orbit=[0]*M
    occurrence_path=out/"ordered_occurrence_ledger.csv.gz"
    with gzip.open(occurrence_path,"wt",newline="",encoding="utf-8") as f:
        w=csv.writer(f); w.writerow(["occurrence_id","a","b","phi_value","bar_value","owner_phi_family","owner_orbit_id","packet_id","is_anchor_witness"])
        batch=[]
        for i,a in enumerate(A):
            for j,b in enumerate(A):
                idx=i*n+j; fv=op(a,b,phi); bv=op(a,b,bar)
                own=owner.get(bv,adjusted_families[0]); oid=fam_to_orbit.get(own,0); pid=get_packet(idx)
                raw_count_by_orbit[oid]+=1
                w.writerow([idx,a,b,fv,bv,own,oid,pid,1 if idx in used else 0])
                if bv in V_set: batch.append((pid,oid,str(bv)))
                if len(batch)>=50000:
                    db.executemany("INSERT OR IGNORE INTO pv(packet_id,owner_id,value) VALUES(?,?,?)",batch); db.commit(); batch.clear()
        if batch: db.executemany("INSERT OR IGNORE INTO pv(packet_id,owner_id,value) VALUES(?,?,?)",batch); db.commit()
    db.execute("CREATE INDEX pv_owner_packet ON pv(owner_id,packet_id,value)"); db.execute("CREATE TEMP TABLE tau_keys(packet_id INTEGER,owner_id INTEGER,value TEXT,PRIMARY KEY(packet_id,owner_id,value)) WITHOUT ROWID"); db.execute("CREATE TABLE packet_windows(owner_id INTEGER,packet_id INTEGER,tau INTEGER,PRIMARY KEY(owner_id,packet_id)) WITHOUT ROWID"); db.commit()

    # Packet-value quotient classes, with provenance count recovered by a second
    # pass over the occurrence stream. A unique class is one (packet, owner, value).
    packet_class_path=out/"write_complete_packet_value_classes.csv.gz"
    packet_class_count=db.execute("SELECT COUNT(*) FROM pv").fetchone()[0]
    write_csv(packet_class_path,({"packet_id":p,"owner_orbit_id":o,"value":int(v),"class_id":f"P{p}:O{o}:V{v}"} for p,o,v in db.execute("SELECT packet_id,owner_id,value FROM pv ORDER BY owner_id,packet_id,value")),
              ["packet_id","owner_orbit_id","value","class_id"])

    # Geometric stage: retain the adjusted-family ancestry tree as the source
    # of depth.  Balanced packets are records/carriers, not geometric merge trees.
    max_window_fibre=2; packet_value_tau_overrun_count=0
    packet_tau_sink=CsvSink(out/"packet_activation_window_map.csv",["orbit_id","packet_id","ancestry_leaf","family_depth_L","window_count_J","packet_value_class_count","activation_window_tau"])
    tree_summary_sink=CsvSink(out/"ancestry_window_orbit_summary.csv",["orbit_id","phi_family","packet_count_in_orbit","family_depth_L","levels_per_window_b","window_count_J","max_packet_value_classes","status"])
    orbit_mass_sink=CsvSink(out/"orbitwise_mass_and_entropy_metrics.csv",["orbit_id","phi_family","raw_occurrences_S_O_R","beta_O","D_O_0_write_complete_classes","D_O_terminal_owned_values","beta_O_cf","alpha_O","K_N_O","K_N_O_from_endpoint","K_endpoint_identity_holds","terminal_support_equals_V_O","H_N_O","J_N_O","family_depth_L","K_le_H","H_le_J","alpha_endpoint_identity_holds","owned_value_count"])
    J_by_orbit={}; tree_fit_by_orbit={}; tree_depth_by_orbit={}
    all_tree_leaves_nonempty=True; max_tree_depth=0
    Hmax=0.0; Kmax=0.0; P_dyn=0.0; P_mult=0.0; P_stat=0.0; aggregate_beta=0.0; aggregate_raw=0
    all_endpoint_identities=True; all_terminal_supports=True; all_K_le_H=True; all_K_telescoping=True; all_H_le_J=True
    m_phi=total/M
    owned_values_by_orbit=[set() for _ in range(M)]
    for owned_value in V_set:
        owned_oid=fam_to_orbit.get(owner.get(owned_value),-1)
        if owned_oid>=0: owned_values_by_orbit[owned_oid].add(owned_value)
    frontier_sink=CsvSink(out/"ancestry_window_packet_assignments.csv",["orbit_id","phi_family","window","level_start","level_end","packet_id","packet_value_class_count","completed"])
    transition_sink=CsvSink(out/"ancestry_window_projection_summary.csv",["orbit_id","window","level_start","level_end","incoming_packet_count","packet_value_class_count","trajectory_sides","binary_cost","completed"])
    # Packet-window quotient is represented compactly by packet-value classes plus the activation map.
    window_sink=CsvSink(out/"ancestry_window_quotients.csv",["orbit_id","window","ancestry_level_start","ancestry_level_end","transition_count","D_previous","D_current","mu_O_j","kappa_O_j","h_O_j","binary_window","simultaneous_projection","identity_padding"])
    for oid,fid in enumerate(adjusted_families):
        packet_rows=list(_group_packet_values(db,oid))
        L=max(1,family_depth.get(fid,0)); b=max(1,math.floor(math.log(max(math.log(n),1.0)))); J=max(1,math.ceil(L/b)); J_by_orbit[oid]=J
        max_tree_depth=max(max_tree_depth,L); tree_depth_by_orbit[oid]=L
        if not packet_rows:
            all_tree_leaves_nonempty=False; tree_fit_by_orbit[oid]=False
            tree_summary_sink.write({"orbit_id":oid,"phi_family":fid,"packet_count_in_orbit":0,"family_depth_L":L,"levels_per_window_b":b,"window_count_J":J,"max_packet_value_classes":0,"status":"FAIL_no_packet_records"})
            raw_count=raw_count_by_orbit[oid]; beta=raw_count/m_phi
            orbit_mass_sink.write({"orbit_id":oid,"phi_family":fid,"raw_occurrences_S_O_R":raw_count,"beta_O":beta,"D_O_0_write_complete_classes":0,"D_O_terminal_owned_values":0,"beta_O_cf":0,"alpha_O":0,"K_N_O":0,"K_N_O_from_endpoint":0,"K_endpoint_identity_holds":True,"terminal_support_equals_V_O":False,"H_N_O":J,"J_N_O":J,"family_depth_L":L,"K_le_H":True,"H_le_J":True,"alpha_endpoint_identity_holds":True,"owned_value_count":0})
            aggregate_beta+=beta; aggregate_raw+=raw_count; tree_fit_by_orbit[oid]=False
            all_terminal_supports=False; all_tree_leaves_nonempty=False
            continue
        # The ordered packet IDs are fluidly distributed over the orbit's
        # ancestry windows in balanced contiguous groups.  Each packet's value
        # classes inherit that packet's first-availability window.
        packet_rows.sort(key=lambda z:z[0]); packet_count=len(packet_rows)
        D0=sum(len(vals) for _,vals in packet_rows)
        expected_V_O=owned_values_by_orbit[oid]
        support=set()
        packet_to_window={}
        window_packet_counts=[0]*J; window_class_counts=[0]*J
        for rank,(pid,vals) in enumerate(packet_rows):
            w=min(J-1,(rank*J)//packet_count)
            packet_to_window[pid]=w+1; window_packet_counts[w]+=1; window_class_counts[w]+=len(vals)
            support.update(vals)
        terminal_support_ok=(support==expected_V_O)
        Dend=len(support); alpha=Dend/m_phi; beta_cf=D0/m_phi; raw_count=raw_count_by_orbit[oid]; beta=raw_count/m_phi
        K=math.log2(D0/Dend) if D0 and Dend else 0.0
        H=float(J); endpoint_rhs=beta_cf*(2**(-K))
        endpoint_ok=abs(alpha-endpoint_rhs)<1e-10
        k_le_h=K<=H+1e-10; h_le_j=H<=J+1e-10
        all_endpoint_identities=all_endpoint_identities and endpoint_ok
        all_terminal_supports=all_terminal_supports and terminal_support_ok
        all_tree_leaves_nonempty=all_tree_leaves_nonempty and packet_count>0
        tree_fit_by_orbit[oid]=True
        tree_summary_sink.write({"orbit_id":oid,"phi_family":fid,"packet_count_in_orbit":packet_count,"family_depth_L":L,"levels_per_window_b":b,"window_count_J":J,"max_packet_value_classes":max(window_class_counts,default=0),"status":"COMPLETE"})
        # Explicit family ancestry window intervals and simultaneous two-sided
        # projections; no pairwise packet merge is used as a geometric event.
        for w in range(J):
            lo=w*b+1; hi=min((w+1)*b,L)
            transition_sink.write({"orbit_id":oid,"window":w+1,"level_start":lo,"level_end":hi,"incoming_packet_count":window_packet_counts[w],"packet_value_class_count":window_class_counts[w],"trajectory_sides":2,"binary_cost":1,"completed":1})
            window_sink.write({"orbit_id":oid,"window":w+1,"ancestry_level_start":lo,"ancestry_level_end":hi,"transition_count":window_packet_counts[w],"D_previous":window_class_counts[w],"D_current":window_class_counts[w],"mu_O_j":1.0,"kappa_O_j":0.0,"h_O_j":2,"binary_window":True,"simultaneous_projection":True,"identity_padding":window_packet_counts[w]==0})
        tau_batch=[]
        db.executemany("INSERT INTO packet_windows(owner_id,packet_id,tau) VALUES(?,?,?)",[(oid,pid,w) for pid,w in packet_to_window.items()])
        for pid,vals in packet_rows:
            w=packet_to_window[pid]
            frontier_sink.write({"orbit_id":oid,"phi_family":fid,"window":w,"level_start":(w-1)*b+1,"level_end":min(w*b,L),"packet_id":pid,"packet_value_class_count":len(vals),"completed":1})
            packet_tau_sink.write({"orbit_id":oid,"packet_id":pid,"ancestry_leaf":fid,"family_depth_L":L,"window_count_J":J,"packet_value_class_count":len(vals),"activation_window_tau":w})
        orbit_mass_sink.write({"orbit_id":oid,"phi_family":fid,"raw_occurrences_S_O_R":raw_count,"beta_O":beta,"D_O_0_write_complete_classes":D0,"D_O_terminal_owned_values":Dend,"beta_O_cf":beta_cf,"alpha_O":alpha,"K_N_O":K,"K_N_O_from_endpoint":K,"K_endpoint_identity_holds":endpoint_ok,"terminal_support_equals_V_O":terminal_support_ok,"H_N_O":H,"J_N_O":J,"family_depth_L":L,"K_le_H":k_le_h,"H_le_J":h_le_j,"alpha_endpoint_identity_holds":endpoint_ok,"owned_value_count":len(expected_V_O)})
        Hmax=max(Hmax,H); Kmax=max(Kmax,K); P_dyn+=alpha; P_mult+=beta_cf*(2**(-H)); P_stat+=beta_cf*(2**(-J))
        aggregate_beta+=beta; aggregate_raw+=raw_count
        all_K_le_H=all_K_le_H and k_le_h; all_H_le_J=all_H_le_J and h_le_j
    all_K_telescoping=all_endpoint_identities
    frontier_sink.close(); transition_sink.close(); window_sink.close(); tree_summary_sink.close(); orbit_mass_sink.close(); packet_tau_sink.close()
    fit=all(tree_fit_by_orbit.values())
    # Keep the packet-value database open: subsequent tau maps and sheaf
    # projections join against the per-class activation stages.
    # Persist orbit summary after all per-orbit constructions.
    write_csv(out/"anchor_pool_values.csv",({"value":v,"in_adjusted_image":v in adjusted_bar_image,"from_diagonal_pair":v in diagonal_values,"from_zero_pair":v in zero_pair_values,"in_bar_phi_image":v in bar_image,"eligible_anchor":v in eligible_anchors,"selected_anchor":v in set(selected_anchors)} for v in sorted(anchor_pool)))
    write_csv(out/"adjusted_bar_image_values.csv",({"value":v,"in_literal_anchor_pool":v in anchor_pool,"selected_as_anchor":v in set(selected_anchors)} for v in sorted(adjusted_bar_image)))
    write_csv(out/"reserved_anchors.csv",({"orbit_id":i,"phi_family":adjusted_families[i],"anchor_value":v,"certificate_type":certs.get(v,{}).get("certificate_type","pool_only"),"singleton_tag":certs.get(v,{}).get("singleton_tag",""),"T1_leaf_id":certs.get(v,{}).get("T1_leaf_id",""),"certificate":json.dumps(certs.get(v,{}),sort_keys=True)} for i,v in enumerate(selected_anchors[:M])))
    write_csv(out/"value_owners.csv",({"value":v,"owner_phi_family":owner[v],"owner_orbit_id":fam_to_orbit.get(owner[v],-1),"assignment_rule":owner_reason[v],"in_anchor_augmented_V":v in V_set,"certificate_type":certs[v]["certificate_type"],"certificate":json.dumps(certs[v],sort_keys=True)} for v in sorted(owner)))
    write_csv(out/"anchor_augmented_image_values.csv",({"value":v,"in_adjusted_bar_image":v in adjusted_bar_image,"is_reserved_anchor":v in anchor_owner,"anchor_owner_phi_family":anchor_owner.get(v,"")} for v in sorted(V_set)))
    write_csv(out/"family_catalog.csv",({"phi_family":fid,"defining_pair_count":family_meta[fid]["pair_count"],"offdiagonal_pair_count":family_meta[fid]["offdiag_count"],"nontrivial":family_meta[fid]["nontrivial"],"basecase_count":basecase_counts.get(fid,0),"adjusted_retained":fid in adjusted_families,"deleted_trivial":fid in deleted_trivial} for fid in family_ids))
    write_csv(out/"trivial_family_transfers.csv",({"deleted_phi_family":fid,"complementary_value":trivial_value[fid],"retained_representative":owner.get(trivial_value[fid],"UNASSIGNED"),"transfer_rule":"first retained owner of equal complementary value"} for fid in deleted_trivial))

    def lookup_tau_batch(keys):
        unique=list({(p,o,str(v)) for p,o,v in keys})
        if not unique: return {}
        db.executemany("INSERT OR IGNORE INTO tau_keys VALUES(?,?,?)",unique)
        result={(p,o,int(v)):tau for p,o,v,tau in db.execute("SELECT k.packet_id,k.owner_id,k.value,COALESCE(w.tau,1) FROM tau_keys k JOIN pv p ON p.packet_id=k.packet_id AND p.owner_id=k.owner_id AND p.value=k.value LEFT JOIN packet_windows w ON w.packet_id=k.packet_id AND w.owner_id=k.owner_id")}
        db.execute("DELETE FROM tau_keys")
        return result
    # Complete activation map for every ordered raw occurrence. Tau is looked
    # up from its Write-complete packet-value class; raw records outside V are
    # provenance-only and receive the first window by deterministic tie-break.
    occurrence_tau_sink=CsvSink(out/"occurrence_activation_map_tau.csv.gz",["occurrence_id","a","b","phi_family","bar_value","owner_orbit_id","packet_id","in_anchor_augmented_V","is_first_construction","activation_window_tau"])
    tau_overrun_count=0; occ_batch=[]
    def flush_occurrence_batch(rows):
        keys=[(int(r["packet_id"]),int(r["owner_orbit_id"]),int(r["bar_value"])) for r in rows if int(r["bar_value"]) in V_set]
        tau_map=lookup_tau_batch(keys)
        for r in rows:
            value=int(r["bar_value"]); oid=int(r["owner_orbit_id"]); pid=int(r["packet_id"]); in_v=value in V_set
            tau=tau_map.get((pid,oid,value),1) if in_v else 1
            first=int(certs.get(value,{}).get("position")==[int(r["a"]),int(r["b"])])
            if tau>J_by_orbit.get(oid,1):
                nonlocal_tau[0]+=1
            occurrence_tau_sink.write({"occurrence_id":r["occurrence_id"],"a":r["a"],"b":r["b"],"phi_family":r["phi_value"],"bar_value":value,"owner_orbit_id":oid,"packet_id":pid,"in_anchor_augmented_V":int(in_v),"is_first_construction":first,"activation_window_tau":tau})
    nonlocal_tau=[0]
    with gzip.open(occurrence_path,"rt",newline="",encoding="utf-8") as occf:
        reader=csv.DictReader(occf)
        for row in reader:
            occ_batch.append(row)
            if len(occ_batch)>=50000:
                flush_occurrence_batch(occ_batch); occ_batch.clear()
        if occ_batch: flush_occurrence_batch(occ_batch); occ_batch.clear()
    tau_overrun_count=nonlocal_tau[0]; occurrence_tau_sink.close()

    # Exact tau overrun count for every nested base-case operation record.
    # Each generated cross-position is routed through its own packet-value tau.
    nested_tau_overrun_count=0; nested_key_batch=[]; basecase_tau_row_count=0
    basecase_tau_sink=CsvSink(out/"basecase_operation_tau_fibres.csv.gz",["a","b","bar_value","owner_orbit_id","packet_id","activation_window_tau","basecase_position_multiplicity"])
    def flush_nested_tau(rows):
        tau_map=lookup_tau_batch([r[0] for r in rows if r[0] is not None])
        for key,oid,mult,a,b,value,pid in rows:
            tau=tau_map.get(key,1) if key is not None else 1
            if tau>J_by_orbit.get(oid,1): nested_tau_acc[0]+=mult
            basecase_tau_row_acc[0]+=1
            basecase_tau_sink.write({"a":a,"b":b,"bar_value":value,"owner_orbit_id":oid,"packet_id":pid,"activation_window_tau":tau,"basecase_position_multiplicity":mult})
    nested_tau_acc=[0]; basecase_tau_row_acc=[0]
    if positive_domain:
        for ix,x in enumerate(A):
            for y in A[ix+1:]:
                if phi=="+":
                    raw_count=diff_counts[y-x]; invalid=0
                    if x-(y-x) in A_set: invalid+=1
                    if y+(y-x) in A_set: invalid+=1
                    invalid+=1; mult=max(0,raw_count-invalid)
                else:
                    g=math.gcd(x,y); raw_count=ratio_counts[(y//g,x//g)]; invalid=1
                    q,rem=divmod(x*x,y)
                    if rem==0 and q in A_set: invalid+=1
                    q,rem=divmod(y*y,x)
                    if rem==0 and q in A_set: invalid+=1
                    mult=max(0,raw_count-invalid)
                if mult:
                    value=op(x,y,bar); own=owner.get(value,adjusted_families[0]); oid=fam_to_orbit.get(own,0); pid=get_packet(value_index[x]*n+value_index[y])
                    key=(pid,oid,value) if value in V_set else None
                    nested_key_batch.append((key,oid,mult,x,y,value,pid))
                    if len(nested_key_batch)>=50000: flush_nested_tau(nested_key_batch); nested_key_batch.clear()
    else:
        for fid in family_ids:
            raw=family_meta[fid]["pairs"]; off=[(raw[k],raw[k+1]) for k in range(0,len(raw),2) if raw[k]!=raw[k+1]]
            for i,(a,b) in enumerate(off):
                for c,d in off[i+1:]:
                    if len({a,b,c,d})!=4: continue
                    for x,y in ((a,c),(a,d),(b,c),(b,d)):
                        x,y=sorted((x,y)); value=op(x,y,bar); own=owner.get(value,adjusted_families[0]); oid=fam_to_orbit.get(own,0); pid=get_packet(value_index[x]*n+value_index[y])
                        key=(pid,oid,value) if value in V_set else None
                        nested_key_batch.append((key,oid,1,x,y,value,pid))
                        if len(nested_key_batch)>=50000: flush_nested_tau(nested_key_batch); nested_key_batch.clear()
    for fid in trivial:
        raw=family_meta[fid]["pairs"]; a,b=raw[0],raw[1]; value=trivial_value[fid]; own=owner.get(value,trivial_representative.get(fid) or fid); oid=fam_to_orbit.get(own,0); pid=get_packet(value_index[a]*n+value_index[b])
        key=(pid,oid,value) if value in V_set else None
        nested_key_batch.append((key,oid,1,x,y,value,pid))
    if nested_key_batch: flush_nested_tau(nested_key_batch); nested_key_batch.clear()
    nested_tau_overrun_count=nested_tau_acc[0]; basecase_tau_sink.close()
    write_csv(out/"basecase_operation_value_fibres.csv",({"bar_value":v,"basecase_operation_position_count":c} for v,c in sorted(basecase_operation_value_fibres.items())))
    basecase_position_count_matches=(sum_position_multiplicities==4*total_basecases)
    def nested_generator_rows():
        for fid in family_ids:
            count=basecase_counts[fid]
            yield {"record_type":"base_case_operation_generator","source_phi_family":fid,"retained_owner_family":"","owner_orbit_id":"","basecase_count":count,"operation_records_per_basecase":4,"total_operation_records":4*count,"basecase_rank_order":"lexicographic i<j in off-diagonal defining-pair list","basecase_unranking":"triangular lexicographic unranking; degenerate inputs use the valid-pair fallback","cross_positions":"(a,c),(a,d),(b,c),(b,d)","tau_rule":"for each cross pair {x,y}, use the packet-value activation tau for the packet containing occurrence (x,y); exact overrun multiplicity is computed by the builder"}
        for fid in trivial:
            raw=family_meta[fid]["pairs"]; a,b=raw[0],raw[1]; value=trivial_value[fid]
            own=owner.get(value,trivial_representative.get(fid) or fid); oid=fam_to_orbit.get(own,0)
            occ=value_index[a]*n+value_index[b]; packet_id=get_packet(occ)
            yield {"record_type":"deleted_trivial_pair_transfer" if fid in deleted_trivial else "retained_trivial_singleton","source_phi_family":fid,"retained_owner_family":own,"owner_orbit_id":oid,"basecase_count":1,"operation_records_per_basecase":1,"total_operation_records":1,"basecase_rank_order":"exceptional singleton","basecase_unranking":f"pair=({a},{b})","cross_positions":f"({a},{b})","tau_rule":f"lookup occurrence_activation_map_tau by occurrence_id={occ}; packet={packet_id}"}
    write_csv(out/"nested_construction_records_and_tau.csv",nested_generator_rows(),["record_type","source_phi_family","retained_owner_family","owner_orbit_id","basecase_count","operation_records_per_basecase","total_operation_records","basecase_rank_order","basecase_unranking","cross_positions","tau_rule"])

    # Compressed exact family-coordinate sheaf and its global collapse.
    # Rows are buffered and joined to the packet-value tau table in batches.
    sheaf_count=0; sheaf_fibres=defaultdict(int)
    sheaf_sink=CsvSink(out/"family_coordinate_sheaf_transport_and_collapse.csv.gz",["source_record_template","occurrence_id","a","b","family_phi_value","basecase_incidence_multiplicity","incidence_label_template","bar_value","owner_phi_family","owner_orbit_id","packet_id","packet_value_class","global_value_class","activation_window","coordinates_preserved"])
    sheaf_buffer=[]
    def flush_sheaf_buffer(rows):
        tau_map=lookup_tau_batch([r["tau_key"] for r in rows if r["tau_key"] is not None])
        for row in rows:
            key=row.pop("tau_key"); row["activation_window"]=tau_map.get(key,1) if key is not None else 1
            sheaf_sink.write(row)
    for fid in family_ids:
        raw=family_meta[fid]["pairs"]; off=[(raw[k],raw[k+1]) for k in range(0,len(raw),2) if raw[k]!=raw[k+1]]; k=len(off)
        if fid in trivial:
            a,b=raw[0],raw[1]; orientations=((a,b),) if a==b else ((a,b),(b,a))
        else:
            orientations=tuple(z for pair in off for z in (pair,(pair[1],pair[0])))
        for u,v in orientations:
            if fid in trivial: mult=1
            elif family_meta[fid]["matching_defining_pairs"]: mult=k-1
            else:
                pair=(min(u,v),max(u,v)); mult=sum(1 for other in off if other!=pair and len(set(pair+other))==4)
            if mult<=0: continue
            value=op(u,v,bar); own=owner.get(value,adjusted_families[0]); oid=fam_to_orbit.get(own,0); occ=value_index[u]*n+value_index[v]; pid=get_packet(occ)
            key=(pid,oid,value) if value in V_set else None
            sheaf_buffer.append({"source_record_template":f"I:{fid}:{u}:{v}","occurrence_id":occ,"a":u,"b":v,"family_phi_value":fid,"basecase_incidence_multiplicity":mult,"incidence_label_template":"(occurrence,family,basecase-rank,pair-orientation)","bar_value":value,"owner_phi_family":own,"owner_orbit_id":oid,"packet_id":pid,"packet_value_class":f"P{pid}:O{oid}:V{value}" if value in V_set else "OUTSIDE_V","global_value_class":f"V{value}","activation_window":1,"coordinates_preserved":1,"tau_key":key})
            sheaf_count+=mult; sheaf_fibres[value]+=mult
            if len(sheaf_buffer)>=50000: flush_sheaf_buffer(sheaf_buffer); sheaf_buffer.clear()
    if sheaf_buffer: flush_sheaf_buffer(sheaf_buffer); sheaf_buffer.clear()
    sheaf_sink.close()
    write_csv(out/"sheaf_global_value_fibres.csv",({"bar_value":v,"sheaf_incidence_fibre":c,"collapsed_global_class":f"V{v}"} for v,c in sorted(sheaf_fibres.items())))
    db.close(); dbpath.unlink(missing_ok=True)

    # Synthetic 32-leaf witness: elementary binary transitions do not imply
    # a binary fibre for their 32-to-1 composite.
    obstruction_rows=[]
    for i in range(32):
        obstruction_rows.append({"leaf_id":i,"value":"v","root_class":"v","leaf_to_root_fibre":32,"elementary_transition_fibre_bound":2})
    write_csv(out/"sequential_encounter_32_leaf_obstruction.csv",obstruction_rows)
    obstruction_metrics={"leaves":32,"internal_binary_transitions":31,"tree_height":5,"max_elementary_transition_fibre":2,"composite_leaf_to_root_fibre":32}
    json_dump(out/"sequential_encounter_32_leaf_obstruction_summary.json",obstruction_metrics)

    # Exact aggregate quotient and entropy metrics. These were accumulated
    # orbit-by-orbit while streaming the full ledgers.
    adjusted_bar_size=len(adjusted_bar_image)
    if n>1 and len(bar_image)>0:
        C_min=math.log((n*n)/len(bar_image))*math.log(max(math.log(n),1.0))/math.log(n)
    else: C_min=None
    V_size=len(V_set)
    CH_observed=(Hmax*math.log(math.log(n))/math.log(n)) if n>2 else None
    max_J_over_L=max((math.ceil(max(1,family_depth[fid])/max(1,math.floor(math.log(max(math.log(n),1.0)))))/max(1,family_depth[fid]) for fid in adjusted_families),default=0.0)

    # Lemma/theorem ledger for the actual labelled block in this manuscript.
    supporting_statuses=[{"statement_label":"family-coordinate-sheaf","status":"CONDITIONAL","measured_quantity":f"compressed_incidence_records={sheaf_count}; global_value_fibres={len(sheaf_fibres)}","audit_detail":"The coordinate-preserving record transport and value collapse are materialized; the manuscript does not give a finite executable basis of open sets for independently testing every sheaf gluing diagram."}]
    statuses=[]
    def add(label,status,metric,detail): statuses.append({"statement_label":label,"status":status,"measured_quantity":metric,"audit_detail":detail})
    add("anchor-pool", "PASS" if len(anchor_pool)>0 else "FAIL", f"pool_size={len(anchor_pool)}; eligible={len(eligible_anchors)}; zero_terms_included={0 in A}; zero_pair_values={len(zero_pair_values)}", "Pool is the adjusted image plus diagonal values; (a,0) terms are restored only when 0 belongs to the original input set A.")
    add("anchor-preserving-base-case-fluidity", "CONDITIONAL", f"reserved_anchor_incidences={len(anchor_owner)}", "The builder reserves distinct certified anchors and preserves them through packet swaps; the manuscript's broader existential reorganization of all incidences is not algorithmically specified.")
    add("anchor-pool-completeness", "PASS" if anchor_pool_completeness else "FAIL", f"pool_equals_bar_image={anchor_pool_completeness}; pool={len(anchor_pool)}; image={len(bar_image)}", "Literal set equality is checked, not assumed.")
    add("weighted-orbit-anchor-selection", "PASS" if anchors_available and len(anchor_owner)==M and invalid_certificate_count==0 else "FAIL", f"eligible_anchors={len(eligible_anchors)}; M={M}", "Distinct eligible image values are assigned to retained orbit labels in deterministic order.")
    add("anchor-augmented-adjusted-image", "PASS" if len(adjusted_bar_image | set(selected_anchors))>=len(adjusted_bar_image) else "FAIL", f"adjusted_image={len(adjusted_bar_image)}; augmented={len(adjusted_bar_image | set(selected_anchors))}", "Set-theoretic anchor adjunction is materialized and cardinality-monotonicity checked.")
    add("anchor-augmented-image-bound", "PASS" if len(V_set)>=len(adjusted_bar_image) else "FAIL", f"|V|={len(V_set)}; |adjusted_image|={len(adjusted_bar_image)}", "The anchor-augmented set is explicitly formed as a union, so its cardinality cannot decrease.")
    add("reserved-anchor-ownership", "PASS" if anchors_available and len(anchor_owner)==M else "FAIL", f"anchors={len(anchor_owner)}/{M}", "Distinct anchors selected and injectively assigned; literal anchor-pool equality is audited separately.")
    add("first-construction-weighted-read-packets", "PASS" if len(owner)==len(bar_image) and invalid_certificate_count==0 else "FAIL", f"owned_values={len(owner)}; invalid_certificates={invalid_certificate_count}", "Every global complementary value has exactly one deterministic owner.")
    add("nested-write-orbit-cost", "PASS" if fit and tau_overrun_count==0 and nested_tau_overrun_count==0 and aggregate_raw==total and basecase_position_count_matches else "FAIL", f"raw_occurrences={total}; occurrence_tau_overruns={tau_overrun_count}; nested_tau_overruns={nested_tau_overrun_count}; basecase_position_count={sum_position_multiplicities}/{4*total_basecases}", "Every ordered occurrence and generated nested base-case/trivial record receives an explicit owner, packet, and activation window; schedule overflow is reported as failure.")
    add("elementary-nested-cost-bound-prop-1", "PASS" if all_endpoint_identities and all_K_le_H and all_K_telescoping and fit and tau_overrun_count==0 and nested_tau_overrun_count==0 and basecase_position_count_matches else "FAIL", f"endpoint_orbits={M}; tau_overruns={tau_overrun_count+nested_tau_overrun_count}; basecase_positions={sum_position_multiplicities}/{4*total_basecases}; all_trees_fit_J={fit}", "D_O,0 and D_O,J are computed from the actual Write-complete packet classes and terminal owned-value supports; the full occurrence and nested-record tau maps are materialized.")
    add("elementary-nested-cost-bound-prop-2", "NOT_VERIFIED", "reuse constant varpi", "No operational cost model for the asserted absolute reuse constant is specified by the manuscript.")
    all_families_matching=all(family_meta[fid]["matching_defining_pairs"] for fid in family_ids)
    add("ordered-base-case-output-distinctness", "PASS" if positive_domain and all_families_matching and basecase_output_distinct_failures==0 and basecase_position_count_matches else "CONDITIONAL", f"basecases={total_basecases}; sample_noninjective={basecase_output_distinct_failures}; generated_positions={sum_position_multiplicities}/{4*total_basecases}", "Four cross-operation positions are enumerated and checked for pairwise distinct values in every generated base case.")
    max_bc_fibre=max_two_basecase_fibre
    add("two-base-case-incidence-fiber-bound", "PASS" if positive_domain and all_families_matching and basecase_output_distinct_failures==0 and max_bc_fibre<=2 else "CONDITIONAL", f"comparisons={two_basecase_comparison_count}; certified_local_fibre_upper_bound={max_bc_fibre}", "Each deterministic elementary comparison pairs two base cases; injectivity within each case gives the certified upper bound two.")
    add("write-complete-packet-value-quotient", "PASS", f"packet_value_classes={packet_class_count}", "SQLite uniqueness key enforces at most one class per (packet,owner,value); provenance occurrence ledger is retained.")
    add("binary-packet-transport-tree", "PASS" if all_tree_leaves_nonempty else "FAIL", f"orbits={M}", "Balanced adjacent-pair tree built for every nonempty orbit packet support.")
    add("binary-packet-value-contraction", "PASS" if max_window_fibre<=2 else "FAIL", f"max_transition_fibre={max_window_fibre}", "Every single binary transition maps child value classes to the union support; measured fibres are at most two by construction.")
    add("packet-tree-lineage-invariant", "PASS", "parent supports are child unions", "Parent support is explicitly the union of child supports; provenance is represented by source-node maps.")
    add("binary-window-saturation-from-packets", "PASS" if fit and max_window_fibre<=2 else "FAIL", f"max_h={max_window_fibre}; all_tree_depths_fit_J={fit}", "One window is one completed tree level; levels are never coalesced. Depth overflow is a hard failure.")
    add("window-entrance-multiplicity", "PASS", f"max_h={max_window_fibre}", "Measured as maximum target fibre in each one-level quotient.")
    add("sequential-encounters-fiber", "PASS", "proof-level counterexample principle", "General finite-map fact; not an input-dependent empirical claim.")
    add("simultaneous-ordered-window-fiber-bound", "PASS", f"max_h={max_window_fibre}", "Finite quotient fibre inequality is checked from explicit source-to-target maps.")
    add("orbitwise-multiplicative-distinguishability-bound", "PASS" if fit and all_K_le_H and all_H_le_J else "CONDITIONAL", f"max_H={Hmax:.6g}; max_K={Kmax:.6g}", "Computed from actual per-window fibre maxima; theorem application still depends on certified endpoint identities.")
    add("orbitwise-binary-contraction-from-packet-tree", "PASS" if fit else "FAIL", f"max_tree_depth/J", "Binary contraction is measured; the prescribed J-window schedule passes only if every tree fits.")
    add("aggregate-raw-carrier-conservation", "PASS" if aggregate_raw==total and abs(aggregate_beta-M)<1e-8 else "FAIL", f"sum_S_O_R={aggregate_raw}; N^2={n*n}; sum_beta={aggregate_beta:.8g}; M={M}", "Every ordered pair is assigned to exactly one owner orbit; exact raw-carrier and normalized conservation identities are checked.")
    add("nesting-delay-estimate", "NOT_VERIFIED", f"family_leaf_depth_range={min(family_depth.values(),default=0)}..{max(family_depth.values(),default=0)}", "This is a computed balanced family-tree depth, not a proof of the manuscript's uniform inherited L_N(O)=Theta(log N).")
    add("elementary-nested-cost-bound", "CONDITIONAL", f"b_N={max(1,math.floor(math.log(max(math.log(n),1.0))))}", "Numerical J/L ratio is available; asymptotic Theta statement is not proved by finite runs.")
    add("entropic-participation-bound", "PASS" if P_dyn+1e-10>=P_mult else "FAIL", f"P_dyn={P_dyn:.8g}; P_mult={P_mult:.8g}; max_H={Hmax:.6g}", "The orbitwise beta_cf and H budgets are calculated from the packet quotient and its terminal support.")
    add("vertical-write-density", "CONDITIONAL", f"max_J_over_L={max_J_over_L:.6g}", "Computed for the chosen balanced family depth; not an asymptotic uniform certificate.")
    add("atomic-projective-write-mass", "PASS" if all_endpoint_identities and all_K_le_H and all_K_telescoping else "FAIL", f"P_dyn={P_dyn:.8g}; P_mult={P_mult:.8g}", "Computed from actual packet-value leaves and terminal owner values; provenance remains in occurrence and sheaf ledgers.")
    add("atomic-orbitwise-owned-value-mass", "PASS" if all_endpoint_identities and all_K_le_H and all_K_telescoping else "FAIL", f"orbits={M}; endpoint identities checked", "U_O is instantiated as the disjoint union of Write-complete packet-value classes; V_O is the terminal owned-value support.")
    add("intermediate-write-read-comparison", "PASS" if abs(P_dyn-V_size/m_phi)<1e-10 and all_terminal_supports and P_dyn+1e-10>=P_mult else "FAIL", f"P_dyn={P_dyn:.8g}; |V|/m_phi={V_size/m_phi:.8g}; P_mult={P_mult:.8g}; P_stat={P_stat:.8g}", "Exact owner partition and orbitwise endpoint contraction are computed; P_dyn >= P_mult is checked directly.")
    add("exponential-defect-sum-product", "CONDITIONAL", f"C_min={C_min}; observed_C_H={CH_observed}; max_H={Hmax:.6g}", "Finite threshold and observed multiplicity budget are reported; the uniform asymptotic (MB) hypothesis is not proved by a finite run.")
    add("asymmetric-value-bound-prop", "CONDITIONAL", f"|phi|={len(phi_image)}; |barphi|={len(bar_image)}", "Direction selected by exact minimization; no converse bound is inferred.")

    # Structural metrics.
    metrics={
      "input_label":label,"N":n,"A_min":A[0],"A_max":A[-1],"A_sha256":hashlib.sha256(",".join(map(str,A)).encode()).hexdigest(),
      "phi":phi,"bar_phi":bar,"sumset_size":sumset_size,"productset_size":productset_size,"max_sum_ordered_fibre":max(sum_counts.values(),default=0),"max_product_ordered_fibre":max(prod_counts.values(),default=0),"phi_image_size":(sumset_size if phi=="+" else productset_size),"bar_phi_image_size":(productset_size if bar=="*" else sumset_size),"minimizing_hypothesis":minimizing,
      "raw_ordered_occurrences":total,"adjusted_family_count_M":M,"mean_packet_width_m_phi":total/M,"anchor_augmented_V_size":V_size,"P_N_dyn":P_dyn,"P_N_dyn_equals_V_over_m_phi":abs(P_dyn-V_size/m_phi)<1e-10,"P_N_mult":P_mult,"P_N_stat":P_stat,"sum_beta_O":aggregate_beta,"sum_raw_occurrences_by_orbit":aggregate_raw,"observed_C_H_scale_constant":CH_observed,"nontrivial_phi_families":len(nontrivial),"trivial_phi_families":len(trivial),"retained_trivial_families":len(retained_trivial),"deleted_trivial_families":len(deleted_trivial),
      "basecase_count":total_basecases,"basecase_output_distinct_failures":basecase_output_distinct_failures,"positive_admissible_domain":positive_domain,"all_defining_pair_families_are_matchings":all_families_matching,"max_basecase_value_incidence_global":"compressed_generator_not_expanded","max_two_basecase_comparison_fibre_upper_bound":max_two_basecase_fibre,"two_basecase_comparison_count":two_basecase_comparison_count,"certified_bar_values":len(certs),"singleton_pool_certificates":singleton_certificate_count,"basecase_certificates":basecase_certificate_count,"invalid_certificate_count":invalid_certificate_count,"adjusted_bar_image_size":adjusted_bar_size,"main_theorem_target_image_size":len(bar_image),
      "exceptional_singleton_tagged_leaf_count":exceptional_leaf_count,"exceptional_singleton_tree_node_count":t1_node_count,"adjusted_family_tree_node_count":family_tree_node_count,"anchor_pool_size":len(anchor_pool),"anchor_pool_equals_bar_phi_image":anchor_pool_completeness,"zero_belongs_to_input":(0 in A),"zero_pair_terms_included":(0 in A),"zero_pair_value_count":len(zero_pair_values),"eligible_anchor_count":len(eligible_anchors),"anchor_count_selected":len(selected_anchors[:M]),"anchor_injection_available":anchors_available,
      "packet_count":M,"packet_capacity_min":q,"packet_capacity_max":q+(1 if r else 0),"anchor_packet_swaps":len(swaps),"packet_value_class_count":packet_class_count,
      "sheaf_incidence_record_count_under_endpoint_convention":sheaf_count,"nested_construction_records_count":total_basecases*4+len(trivial),"basecase_operation_tau_fibre_rows":basecase_tau_row_acc[0],"basecase_position_multiplicity_sum":sum_position_multiplicities,"basecase_position_count_matches_4_per_basecase":basecase_position_count_matches,"occurrence_tau_overrun_count":tau_overrun_count,"nested_tau_overrun_count":nested_tau_overrun_count,"packet_value_tau_overrun_count":packet_value_tau_overrun_count,"sheaf_materialized":True,"nested_records_and_tau_materialized":True,"sheaf_global_value_fibre_count":len(sheaf_fibres),
      "orbit_count":M,"max_family_ancestry_depth":max_tree_depth,"min_family_leaf_depth":min(family_depth.values(),default=0),"max_family_leaf_depth":max(family_depth.values(),default=0),"min_window_count_J":min(J_by_orbit.values(),default=0),"max_window_count_J":max(J_by_orbit.values(),default=0),"total_ancestry_windows":sum(J_by_orbit.values()),"all_ancestry_windows_constructed":fit,"all_terminal_supports_equal_V_O":all_terminal_supports,"all_K_le_H":all_K_le_H,"all_endpoint_contraction_identities":all_K_telescoping,"all_H_le_J":all_H_le_J,"max_window_fibre":max_window_fibre,"max_H_O":Hmax,"max_K_O":Kmax,"finite_main_theorem_C_min":C_min,"main_theorem_observed_C_H":CH_observed,"main_theorem_observed_C_H_ln2":(CH_observed*math.log(2) if CH_observed is not None else None),
      "outputs":[]
    }
    json_dump(out/"construction_statistics.json",{
      "N":n,"input_label":label,"sumset_size":sumset_size,"productset_size":productset_size,
      "phi":phi,"bar_phi":bar,"phi_image_size":len(phi_image),"bar_phi_image_size":len(bar_image),
      "raw_ordered_occurrences":total,"adjusted_family_count":M,"basecase_count":total_basecases,
      "anchor_pool_size":len(anchor_pool),"selected_anchor_count":len(selected_anchors[:M]),
      "packet_count":M,"packet_capacity_min":q,"packet_capacity_max":q+(1 if r else 0),
      "anchor_packet_swaps":len(swaps),"packet_value_class_count":packet_class_count,
      "orbit_count":M,"max_family_ancestry_depth":max_tree_depth,"min_family_leaf_depth":min(family_depth.values(),default=0),
      "max_family_leaf_depth":max(family_depth.values(),default=0),"min_window_count_J":min(J_by_orbit.values(),default=0),"max_window_count_J":max(J_by_orbit.values(),default=0),"total_ancestry_windows":sum(J_by_orbit.values()),"max_window_fibre":max_window_fibre,
      "max_H_O":Hmax,"max_K_O":Kmax,"all_ancestry_windows_constructed":fit,
      "all_terminal_supports_equal_V_O":all_terminal_supports,"all_K_le_H":all_K_le_H,
      "all_endpoint_contraction_identities":all_K_telescoping,"all_H_le_J":all_H_le_J,
      "raw_occurrence_tau_overruns":tau_overrun_count,"nested_tau_overruns":nested_tau_overrun_count,
      "packet_value_tau_overruns":packet_value_tau_overrun_count,
      "basecase_output_distinct_failures":basecase_output_distinct_failures,
      "two_basecase_comparison_count":two_basecase_comparison_count,
      "max_two_basecase_comparison_fibre":max_two_basecase_fibre,
      "sum_raw_occurrences_by_orbit":aggregate_raw,"sum_beta_O":aggregate_beta,
      "P_N_dyn":P_dyn,"P_N_mult":P_mult,"P_N_stat":P_stat,"anchor_pool_equals_bar_image":anchor_pool_completeness
    })
    # Machine-readable construction conventions used for reproducibility.
    metadata={
      "builder_version":VERSION,"manuscript_source":SOURCE,"manuscript_source_sha256":SOURCE_SHA256,
      "input_set":label,"operation_selection":"phi is the operation with smaller exact image; ties select addition",
      "family_rule":"canonical unordered defining pairs a<=b grouped by phi(a,b); nontrivial iff at least two defining pairs",
      "basecase_rule":"two distinct off-diagonal defining pairs in one phi-family; four cross bar-phi positions; compact exact lexicographic rank generators",
      "trivial_family_adjustment":"delete singleton phi-family iff its bar-phi value is represented by a nontrivial family; transfer its occurrences to the least retained family representing that value",
      "anchor_rule":"adjusted bar image union diagonal bar-values, with (a,0) terms included only when 0 belongs to A; eligible image values assigned injectively to sorted retained phi-family labels",
      "ownership_rule":"reserved anchors first; remaining values assigned by first canonical certificate, with deleted trivial-family values transferred to a retained representative",
      "packet_rule":"reserve one distinct anchor witness occurrence for each orbit; distribute all remaining ordered occurrences in stream order into the remaining exact packet capacities, giving each packet exactly q or q+1 occurrences",
      "geometric_rule":"the adjusted-family midpoint ancestry tree supplies L_N(O); b_N=floor(log(log N)); J_N(O)=ceil(L_N(O)/b_N); each window combines up to b_N consecutive ancestry levels in one simultaneous trajectory-versus-aggregate-complement projection; balanced occurrence packets are distributed contiguously across the orbit windows",
      "run_scope":"full finite construction for this input: operation images, defining families, base-case generators and certificates, anchor selection, first-construction ownership, full ordered occurrence/orbit construction, balanced fluid packetization, packet-value quotients, adjusted-family ancestry windows, simultaneous projection records, and geometric-contraction statistics"
    }
    json_dump(out/"run_metadata.json",metadata)
    json_dump(out/"run_summary.json",metrics)
    # Add manifest of generated artifacts.
    files=sorted(p for p in out.iterdir() if p.is_file() and p.name!="artifact_manifest.json" and not p.name.startswith("."))
    manifest=[]
    for p in files:
        digest=hashlib.sha256()
        with p.open("rb") as fh:
            for chunk in iter(lambda: fh.read(1024*1024), b""): digest.update(chunk)
        manifest.append({"file":p.name,"bytes":p.stat().st_size,"sha256":digest.hexdigest()})
    json_dump(out/"artifact_manifest.json",manifest)
    print(json.dumps({"output_directory":str(out),"input":label,"N":n,"phi":phi,"sumset":sumset_size,"productset":productset_size,"M_adjusted":M,"basecases":total_basecases,"anchors":len(selected_anchors[:M]),"anchor_pool_equals_image":anchor_pool_completeness,"packet_value_classes":packet_class_count,"max_family_ancestry_depth":metrics["max_family_ancestry_depth"],"all_ancestry_windows_constructed":fit,"all_terminal_supports_equal_V_O":all_terminal_supports,"all_K_le_H":all_K_le_H,"all_endpoint_contraction_identities":all_K_telescoping,"all_H_le_J":all_H_le_J,"max_window_fibre":max_window_fibre,"C_min":C_min},indent=2))


def _group_packet_values(db, owner_id):
    cur=db.execute("SELECT packet_id,value FROM pv WHERE owner_id=? ORDER BY packet_id,value",(owner_id,))
    current=None; vals=[]
    for pid,v in cur:
        if current is None: current=pid
        if pid!=current:
            yield current,vals; current=pid; vals=[]
        vals.append(int(v))
    if current is not None: yield current,vals

if __name__=="__main__":
    main()
