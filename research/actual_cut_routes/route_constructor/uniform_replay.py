"""Generate real reset segments with the weighted constructor and check raw letters."""
import argparse
from pathlib import Path
import json
from fine_wilf import table
from paid_route import Table
from replay_examples import block_portal, paired_chain, balanced_split_table, independent
from uniform_builder import UniformConstructor


def run(large, output=None):
    cases = [("block portal",block_portal(3,9)),("long portal",block_portal(3,130)),
             ("balanced split",balanced_split_table()),("two cuts",paired_chain(8,51))]
    if large:
        cases.append(("in-range portal",block_portal(3,61500)))
    for p,c,r,s in ((6,0,3,5),(9,2,4,5),(16,0,3,4),(40,1,5,6),(270,2,5,7)):
        data = table(p,c,r,s)
        raw = Table(data)
        solver = UniformConstructor(raw)
        assert solver.d == 2*p-1-c
        assert max(raw.distance()) == p
        cases.append((f"periods {p},{p+1}",data))
    for name,data in cases:
        obj = UniformConstructor(Table(data))
        report = obj.run()
        independent(data,report)
        r = report["rank"]
        e = report["states"] - r
        absolute = 1+2*r*(4*e+10*r)+2*r*(e+2)
        assert report["word_length"] <= absolute
        if output is not None:
            output.mkdir(parents=True,exist_ok=True)
            path = output / (name.replace(" ","_").replace(",","_")+".json")
            path.write_text(json.dumps(report,indent=2)+"\n")
        print(name,report["states"],r,report["first_middle"],report["slack"],
              report["word_length"],[x["middle_cutoff"] for x in report["layers"]],
              report["backward_growth"],flush=True)


if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--large",action="store_true")
    parser.add_argument("--output",type=Path)
    args=parser.parse_args()
    run(args.large,args.output)
