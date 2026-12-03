"""Reset the image-extension obstruction along one chosen route, verifiable in raw binary letters."""
from pathlib import Path
import argparse
import json
from image_extension_check import binary, decoder


def detour(m):
    ternary, target, width = decoder(m)
    rows, _ = binary(ternary, target)
    n = len(rows[0])
    # Selector 0/1/F uses respectively execute, select-execute, select-select-execute.
    fold = [0,0,1]
    word = fold.copy()
    ranks = [m]
    for j in range(1,m):
        # High j moves through the vacated prefix and low m; f sends it to the retained high m.
        for adjacent in range(m+j-2,m-2,-1):
            for bit_index in reversed(range(width)):
                if (adjacent >> bit_index) & 1:
                    word.append(0)
                word.append(1)
        word.extend(fold)
        ranks.append(m-j)
    states = set(range(n))
    segment_ranks = []
    slot = None
    for b in word:
        states = {rows[b][x] for x in states}
        if b == 0:
            slot = min(slot+1,2) if slot is not None else None
        else:
            if slot == 2 or slot is None:
                segment_ranks.append(len(states))
            slot = 0
    assert ranks == segment_ranks and len(states) == 1
    assert len(word) <= width*m*(m-1)+3*m
    return {"N":n,"entry_length":3,"entry_rank":m,"address_width":width,
            "image_extension_lower_bound":width*m*(m+1)//2+1,"word_length":len(word),
            "final_raw_state":states.pop(),"forward_ranks":ranks,
            "binary_word":"".join(map(str,word))}


if __name__ == "__main__":
    flags=argparse.ArgumentParser()
    flags.add_argument("--output",type=Path)
    args=flags.parse_args()
    for m in (5,12,30,64,100):
        rep=detour(m)
        print({k:v for k,v in rep.items() if k not in ("binary_word","forward_ranks")},flush=True)
        if args.output:
            args.output.mkdir(parents=True,exist_ok=True)
            (args.output/f"selector_{m}.json").write_text(json.dumps(rep,indent=2)+"\n")
