"""Print the shared-multiplier abstraction of a packaged concrete miter."""
import argparse
from collections import Counter
from pathlib import Path

import z3


def abstract(expr):
    cache, funcs, count = {}, {}, Counter()
    def replace(node):
        nid = node.get_id()
        if nid not in cache:
            kids = [replace(c) for c in node.children()]
            if node.decl().kind() == z3.Z3_OP_BMUL:
                assert len(kids)==2 and kids[0].size()==kids[1].size()==node.size()
                w=node.size()
                if w not in funcs:
                    sort=z3.BitVecSort(w)
                    funcs[w]=z3.Function('shared_mul_'+str(w),sort,sort,sort)
                cache[nid]=funcs[w](*kids)
                count[w]+=1
            else:
                cache[nid]=node.decl()(*kids) if kids else node
        return cache[nid]
    return replace(expr), count


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("case", choices=[
        "controls/known_equal", "controls/fault", "commutativity",
    ])
    case = parser.parse_args().case
    query = Path(__file__).resolve().parent / case / "concrete.smt2"
    terms = z3.parse_smt2_file(str(query))
    if len(terms) == 0:
        parser.error("expected at least one assertion")

    result, counts = abstract(z3.And(*terms))
    if not counts:
        parser.error("expected a concrete multiplication")
    solver = z3.Solver()
    solver.add(result)
    print("(set-logic QF_UFBV)")
    print(solver.to_smt2(), end="")


if __name__ == "__main__":
    main()
