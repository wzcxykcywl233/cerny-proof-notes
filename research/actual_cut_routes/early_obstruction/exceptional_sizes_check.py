"""Cross an unexpandable half-cut with its existing suffix, then find the Pin word."""
from collections import deque
from first_double_switch import table, read


def pin_middle(rows, image, pair):
    initial = tuple(sorted(pair))
    parent = {initial: None}
    queue = deque([initial])
    while queue:
        x,y = pair = queue.popleft()
        if image[x] == image[y]:
            result=[]
            while parent[pair] is not None:
                pair,letter=parent[pair]
                result.append(letter)
            return ''.join(reversed(result))
        for letter,row in rows.items():
            nxt=tuple(sorted((row[x],row[y])))
            if nxt not in parent:
                parent[nxt]=(pair,letter)
                queue.append(nxt)
    raise AssertionError('the candidate rank-two image was not synchronizable')


def run(m,length):
    r, rows=table(m,length)
    n=len(rows['v'])
    core=tuple(range(r))
    candidates=['a'*length+'bv'+'p'*j for j in range(m)]
    maps=[read(rows,core,w) for w in candidates]
    target={0}
    cut=set(target)
    suffix=''
    history=[]
    while len(cut)<m:
        for h,act in zip(candidates,maps):
            nxt={j for j in core if act[j] in cut}
            if len(nxt)>len(cut):
                assert len(nxt)==len(cut)+1
                history.append((len(cut),h))
                suffix=h+suffix
                cut=nxt
                break
        else:
            raise AssertionError('unbalanced size was not paid')
    assert all((i in cut)!=(i+m in cut) for i in range(m))
    assert all(sum(act[j] in cut for j in core)==m for act in maps)
    right=read(rows,core,suffix)
    assert {j for j in core if right[j] in target}==cut
    extra=right[next(i for i in core if i not in cut)]
    target.add(extra)
    grown={j for j in core if right[j] in target}
    assert len(grown)>m and grown==set(core)
    prefix='v'+suffix
    image=read(rows,range(n),prefix)
    assert set(image)==target
    middle=pin_middle(rows,image,target)
    assert len(middle)<=n-1
    word=prefix+middle+prefix
    actual=read(rows,range(n),word)
    assert len(set(actual))==1
    print('states',n,'core',r,'first',length+1,'growth',len(history),
          'half',sorted(cut),'added terminal',extra,'new size',len(grown),
          'rank-two word length',len(prefix),'middle',middle,
          'final length',len(word),'reset to',actual[0])
    return word


if __name__=='__main__':
    for pars in [(5,2),(6,3),(9,2),(20,21)]:
        run(*pars)
