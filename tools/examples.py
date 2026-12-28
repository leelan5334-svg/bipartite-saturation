"""复算总览里的例子及其转录。只用标准库，不代替一般定理的证明。"""
from pathlib import Path
from fractions import Fraction as F
from math import ceil, isqrt, log, sqrt
from itertools import combinations, permutations
import re, json, gzip, csv

HERE=Path(__file__).resolve().parents[1]
P=HERE/'problems'
src=(HERE/'RESULTS.md').read_text(encoding='utf8')
if not __debug__:raise SystemExit('Run without -O')

# 以所选边的集合直接构造一个 K_2,5 饱和的 19 边图。
ij=set((i,j) for i in range(5) for j in range(5))
eg={(i,j) for i,j in ij if 0 in (i,j) or i==j==1 or min(i,j)>=2}
def has25(e):
    return any(sum(all((t[k]==a and t in e) or t[k]!=a for t in ij) for a in range(5))>=2
               for k in (0,1))
assert len(eg)==19 and not has25(eg) and all(has25(eg|{u}) for u in ij-eg)
print('二部图   19 条边，无禁图，补回 6 条缺边中的任何一条均产生禁图。')
