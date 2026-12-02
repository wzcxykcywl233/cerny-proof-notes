import Mathlib
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option linter.unusedVariables false
namespace CliqueCert
open Finset Matrix
abbrev V := Fin 6
abbrev E := Fin 15
def left : E → V := ![0,0,0,0,0,1,1,1,1,2,2,2,3,3,4]
def right : E → V := ![1,2,3,4,5,2,3,4,5,3,4,5,4,5,5]
def edgeKey (x y : V) : E := (![![0,0,1,2,3,4],![0,0,5,6,7,8],![1,5,0,9,10,11],![2,6,9,0,12,13],![3,7,10,12,0,14],![4,8,11,13,14,0]]) x y
def groups : Fin 21 → Finset E := ![{0,1,2,5,6,9},{0,1,3,5,7,10},{0,1,4,5,8,11},{0,2,3,6,7,12},{0,2,4,6,8,13},{0,3,4,7,8,14},{1,2,3,9,10,12},{1,2,4,9,11,13},{1,3,4,10,11,14},{2,3,4,12,13,14},{5,6,7,9,10,12},{5,6,8,9,11,13},{5,7,8,10,11,14},{6,7,8,12,13,14},{9,10,11,12,13,14},{0,1,2,3,4},{0,5,6,7,8},{1,5,9,10,11},{2,6,9,12,13},{3,7,10,12,14},{4,8,11,13,14}]
def testFour : Fin 15 → Finset V := ![{0,1,2,3},{0,1,2,4},{0,1,2,5},{0,1,3,4},{0,1,3,5},{0,1,4,5},{0,2,3,4},{0,2,3,5},{0,2,4,5},{0,3,4,5},{1,2,3,4},{1,2,3,5},{1,2,4,5},{1,3,4,5},{2,3,4,5}]
def classes : Fin 90 → V → Fin 3 := ![![2,2,2,2,1,0],![2,2,2,1,2,0],![2,2,2,1,1,0],![2,2,2,1,0,2],![2,2,2,1,0,1],![2,2,2,1,0,0],![2,2,1,2,2,0],![2,2,1,2,1,0],![2,2,1,2,0,2],![2,2,1,2,0,1],![2,2,1,2,0,0],![2,2,1,1,2,0],![2,2,1,1,1,0],![2,2,1,1,0,2],![2,2,1,1,0,1],![2,2,1,1,0,0],![2,2,1,0,2,2],![2,2,1,0,2,1],![2,2,1,0,2,0],![2,2,1,0,1,2],![2,2,1,0,1,1],![2,2,1,0,1,0],![2,2,1,0,0,2],![2,2,1,0,0,1],![2,2,1,0,0,0],![2,1,2,2,2,0],![2,1,2,2,1,0],![2,1,2,2,0,2],![2,1,2,2,0,1],![2,1,2,2,0,0],![2,1,2,1,2,0],![2,1,2,1,1,0],![2,1,2,1,0,2],![2,1,2,1,0,1],![2,1,2,1,0,0],![2,1,2,0,2,2],![2,1,2,0,2,1],![2,1,2,0,2,0],![2,1,2,0,1,2],![2,1,2,0,1,1],![2,1,2,0,1,0],![2,1,2,0,0,2],![2,1,2,0,0,1],![2,1,2,0,0,0],![2,1,1,2,2,0],![2,1,1,2,1,0],![2,1,1,2,0,2],![2,1,1,2,0,1],![2,1,1,2,0,0],![2,1,1,1,2,0],![2,1,1,1,1,0],![2,1,1,1,0,2],![2,1,1,1,0,1],![2,1,1,1,0,0],![2,1,1,0,2,2],![2,1,1,0,2,1],![2,1,1,0,2,0],![2,1,1,0,1,2],![2,1,1,0,1,1],![2,1,1,0,1,0],![2,1,1,0,0,2],![2,1,1,0,0,1],![2,1,1,0,0,0],![2,1,0,2,2,2],![2,1,0,2,2,1],![2,1,0,2,2,0],![2,1,0,2,1,2],![2,1,0,2,1,1],![2,1,0,2,1,0],![2,1,0,2,0,2],![2,1,0,2,0,1],![2,1,0,2,0,0],![2,1,0,1,2,2],![2,1,0,1,2,1],![2,1,0,1,2,0],![2,1,0,1,1,2],![2,1,0,1,1,1],![2,1,0,1,1,0],![2,1,0,1,0,2],![2,1,0,1,0,1],![2,1,0,1,0,0],![2,1,0,0,2,2],![2,1,0,0,2,1],![2,1,0,0,2,0],![2,1,0,0,1,2],![2,1,0,0,1,1],![2,1,0,0,1,0],![2,1,0,0,0,2],![2,1,0,0,0,1],![2,1,0,0,0,0]]
def internal : Fin 90 → Finset E := ![{0,1,2,5,6,9},{0,1,3,5,7,10},{0,1,5,12},{0,1,4,5,8,11},{0,1,5,13},{0,1,5,14},{0,2,3,6,7,12},{0,2,6,10},{0,2,4,6,8,13},{0,2,6,11},{0,2,6,14},{0,3,7,9},{0,9,10,12},{0,4,8,9},{0,9,11,13},{0,9,14},{0,3,4,7,8,14},{0,3,7,11},{0,3,7,13},{0,4,8,10},{0,10,11,14},{0,10,13},{0,4,8,12},{0,11,12},{0,12,13,14},{1,2,3,9,10,12},{1,2,7,9},{1,2,4,9,11,13},{1,2,8,9},{1,2,9,14},{1,3,6,10},{1,6,7,12},{1,4,6,11},{1,6,8,13},{1,6,14},{1,3,4,10,11,14},{1,3,8,10},{1,3,10,13},{1,4,7,11},{1,7,8,14},{1,7,13},{1,4,11,12},{1,8,12},{1,12,13,14},{2,3,5,12},{2,5,7,10},{2,4,5,13},{2,5,8,11},{2,5,14},{3,5,6,9},{5,6,7,9,10,12},{4,5,6,9},{5,6,8,9,11,13},{5,6,9,14},{3,4,5,14},{3,5,8,11},{3,5,13},{4,5,7,10},{5,7,8,10,11,14},{5,7,10,13},{4,5,12},{5,8,11,12},{5,12,13,14},{2,3,4,12,13,14},{2,3,8,12},{2,3,11,12},{2,4,7,13},{2,7,8,14},{2,7,11},{2,4,10,13},{2,8,10},{2,10,11,14},{3,4,6,14},{3,6,8,13},{3,6,11},{4,6,7,12},{6,7,8,12,13,14},{6,7,11,12},{4,6,10},{6,8,10,13},{6,10,11,14},{3,4,9,14},{3,8,9},{3,9,11,13},{4,7,9},{7,8,9,14},{7,9,11,13},{4,9,10,12},{8,9,10,12},{9,10,11,12,13,14}]
theorem endpts : ∀ x y : V,x≠y → (left (edgeKey x y)=x ∧ right (edgeKey x y)=y) ∨ (left (edgeKey x y)=y ∧ right (edgeKey x y)=x) := by decide
theorem fourSize : ∀ j,(testFour j).card=4 := by decide
theorem containsFour : ∀ (j : Fin 15) (x y : V),x≠y → x∈testFour j → y∈testFour j → edgeKey x y∈groups ⟨j.val,by omega⟩ := by decide
theorem containsStar : ∀ (x y : V),x≠y → edgeKey x y∈groups ⟨15+x.val,by omega⟩ := by decide
theorem pairInClass : ∀ j (x y : V),x≠y → classes j x=classes j y → edgeKey x y∈internal j := by decide
theorem properColor : ∀ j,Function.Surjective (classes j) := by decide

private theorem resolve (p : E → Prop)
    (c0 : p 0 ∨ p 1 ∨ p 2 ∨ p 5 ∨ p 6 ∨ p 9)
    (c1 : p 0 ∨ p 1 ∨ p 3 ∨ p 5 ∨ p 7 ∨ p 10)
    (c2 : p 0 ∨ p 1 ∨ p 4 ∨ p 5 ∨ p 8 ∨ p 11)
    (c3 : p 0 ∨ p 2 ∨ p 3 ∨ p 6 ∨ p 7 ∨ p 12)
    (c4 : p 0 ∨ p 2 ∨ p 4 ∨ p 6 ∨ p 8 ∨ p 13)
    (c5 : p 0 ∨ p 3 ∨ p 4 ∨ p 7 ∨ p 8 ∨ p 14)
    (c6 : p 1 ∨ p 2 ∨ p 3 ∨ p 9 ∨ p 10 ∨ p 12)
    (c7 : p 1 ∨ p 2 ∨ p 4 ∨ p 9 ∨ p 11 ∨ p 13)
    (c8 : p 1 ∨ p 3 ∨ p 4 ∨ p 10 ∨ p 11 ∨ p 14)
    (c9 : p 2 ∨ p 3 ∨ p 4 ∨ p 12 ∨ p 13 ∨ p 14)
    (c10 : p 5 ∨ p 6 ∨ p 7 ∨ p 9 ∨ p 10 ∨ p 12)
    (c11 : p 5 ∨ p 6 ∨ p 8 ∨ p 9 ∨ p 11 ∨ p 13)
    (c12 : p 5 ∨ p 7 ∨ p 8 ∨ p 10 ∨ p 11 ∨ p 14)
    (c13 : p 6 ∨ p 7 ∨ p 8 ∨ p 12 ∨ p 13 ∨ p 14)
    (c14 : p 9 ∨ p 10 ∨ p 11 ∨ p 12 ∨ p 13 ∨ p 14)
    (c15 : p 0 ∨ p 1 ∨ p 2 ∨ p 3 ∨ p 4)
    (c16 : p 0 ∨ p 5 ∨ p 6 ∨ p 7 ∨ p 8)
    (c17 : p 1 ∨ p 5 ∨ p 9 ∨ p 10 ∨ p 11)
    (c18 : p 2 ∨ p 6 ∨ p 9 ∨ p 12 ∨ p 13)
    (c19 : p 3 ∨ p 7 ∨ p 10 ∨ p 12 ∨ p 14)
    (c20 : p 4 ∨ p 8 ∨ p 11 ∨ p 13 ∨ p 14)
    (c21 : ¬p 0 ∨ ¬p 1 ∨ ¬p 2 ∨ ¬p 5 ∨ ¬p 6 ∨ ¬p 9)
    (c22 : ¬p 0 ∨ ¬p 1 ∨ ¬p 3 ∨ ¬p 5 ∨ ¬p 7 ∨ ¬p 10)
    (c23 : ¬p 0 ∨ ¬p 1 ∨ ¬p 5 ∨ ¬p 12)
    (c24 : ¬p 0 ∨ ¬p 1 ∨ ¬p 4 ∨ ¬p 5 ∨ ¬p 8 ∨ ¬p 11)
    (c25 : ¬p 0 ∨ ¬p 1 ∨ ¬p 5 ∨ ¬p 13)
    (c26 : ¬p 0 ∨ ¬p 1 ∨ ¬p 5 ∨ ¬p 14)
    (c27 : ¬p 0 ∨ ¬p 2 ∨ ¬p 3 ∨ ¬p 6 ∨ ¬p 7 ∨ ¬p 12)
    (c28 : ¬p 0 ∨ ¬p 2 ∨ ¬p 6 ∨ ¬p 10)
    (c29 : ¬p 0 ∨ ¬p 2 ∨ ¬p 4 ∨ ¬p 6 ∨ ¬p 8 ∨ ¬p 13)
    (c30 : ¬p 0 ∨ ¬p 2 ∨ ¬p 6 ∨ ¬p 11)
    (c31 : ¬p 0 ∨ ¬p 2 ∨ ¬p 6 ∨ ¬p 14)
    (c32 : ¬p 0 ∨ ¬p 3 ∨ ¬p 7 ∨ ¬p 9)
    (c33 : ¬p 0 ∨ ¬p 9 ∨ ¬p 10 ∨ ¬p 12)
    (c34 : ¬p 0 ∨ ¬p 4 ∨ ¬p 8 ∨ ¬p 9)
    (c35 : ¬p 0 ∨ ¬p 9 ∨ ¬p 11 ∨ ¬p 13)
    (c36 : ¬p 0 ∨ ¬p 9 ∨ ¬p 14)
    (c37 : ¬p 0 ∨ ¬p 3 ∨ ¬p 4 ∨ ¬p 7 ∨ ¬p 8 ∨ ¬p 14)
    (c38 : ¬p 0 ∨ ¬p 3 ∨ ¬p 7 ∨ ¬p 11)
    (c39 : ¬p 0 ∨ ¬p 3 ∨ ¬p 7 ∨ ¬p 13)
    (c40 : ¬p 0 ∨ ¬p 4 ∨ ¬p 8 ∨ ¬p 10)
    (c41 : ¬p 0 ∨ ¬p 10 ∨ ¬p 11 ∨ ¬p 14)
    (c42 : ¬p 0 ∨ ¬p 10 ∨ ¬p 13)
    (c43 : ¬p 0 ∨ ¬p 4 ∨ ¬p 8 ∨ ¬p 12)
    (c44 : ¬p 0 ∨ ¬p 11 ∨ ¬p 12)
    (c45 : ¬p 0 ∨ ¬p 12 ∨ ¬p 13 ∨ ¬p 14)
    (c46 : ¬p 1 ∨ ¬p 2 ∨ ¬p 3 ∨ ¬p 9 ∨ ¬p 10 ∨ ¬p 12)
    (c47 : ¬p 1 ∨ ¬p 2 ∨ ¬p 7 ∨ ¬p 9)
    (c48 : ¬p 1 ∨ ¬p 2 ∨ ¬p 4 ∨ ¬p 9 ∨ ¬p 11 ∨ ¬p 13)
    (c49 : ¬p 1 ∨ ¬p 2 ∨ ¬p 8 ∨ ¬p 9)
    (c50 : ¬p 1 ∨ ¬p 2 ∨ ¬p 9 ∨ ¬p 14)
    (c51 : ¬p 1 ∨ ¬p 3 ∨ ¬p 6 ∨ ¬p 10)
    (c52 : ¬p 1 ∨ ¬p 6 ∨ ¬p 7 ∨ ¬p 12)
    (c53 : ¬p 1 ∨ ¬p 4 ∨ ¬p 6 ∨ ¬p 11)
    (c54 : ¬p 1 ∨ ¬p 6 ∨ ¬p 8 ∨ ¬p 13)
    (c55 : ¬p 1 ∨ ¬p 6 ∨ ¬p 14)
    (c56 : ¬p 1 ∨ ¬p 3 ∨ ¬p 4 ∨ ¬p 10 ∨ ¬p 11 ∨ ¬p 14)
    (c57 : ¬p 1 ∨ ¬p 3 ∨ ¬p 8 ∨ ¬p 10)
    (c58 : ¬p 1 ∨ ¬p 3 ∨ ¬p 10 ∨ ¬p 13)
    (c59 : ¬p 1 ∨ ¬p 4 ∨ ¬p 7 ∨ ¬p 11)
    (c60 : ¬p 1 ∨ ¬p 7 ∨ ¬p 8 ∨ ¬p 14)
    (c61 : ¬p 1 ∨ ¬p 7 ∨ ¬p 13)
    (c62 : ¬p 1 ∨ ¬p 4 ∨ ¬p 11 ∨ ¬p 12)
    (c63 : ¬p 1 ∨ ¬p 8 ∨ ¬p 12)
    (c64 : ¬p 1 ∨ ¬p 12 ∨ ¬p 13 ∨ ¬p 14)
    (c65 : ¬p 2 ∨ ¬p 3 ∨ ¬p 5 ∨ ¬p 12)
    (c66 : ¬p 2 ∨ ¬p 5 ∨ ¬p 7 ∨ ¬p 10)
    (c67 : ¬p 2 ∨ ¬p 4 ∨ ¬p 5 ∨ ¬p 13)
    (c68 : ¬p 2 ∨ ¬p 5 ∨ ¬p 8 ∨ ¬p 11)
    (c69 : ¬p 2 ∨ ¬p 5 ∨ ¬p 14)
    (c70 : ¬p 3 ∨ ¬p 5 ∨ ¬p 6 ∨ ¬p 9)
    (c71 : ¬p 5 ∨ ¬p 6 ∨ ¬p 7 ∨ ¬p 9 ∨ ¬p 10 ∨ ¬p 12)
    (c72 : ¬p 4 ∨ ¬p 5 ∨ ¬p 6 ∨ ¬p 9)
    (c73 : ¬p 5 ∨ ¬p 6 ∨ ¬p 8 ∨ ¬p 9 ∨ ¬p 11 ∨ ¬p 13)
    (c74 : ¬p 5 ∨ ¬p 6 ∨ ¬p 9 ∨ ¬p 14)
    (c75 : ¬p 3 ∨ ¬p 4 ∨ ¬p 5 ∨ ¬p 14)
    (c76 : ¬p 3 ∨ ¬p 5 ∨ ¬p 8 ∨ ¬p 11)
    (c77 : ¬p 3 ∨ ¬p 5 ∨ ¬p 13)
    (c78 : ¬p 4 ∨ ¬p 5 ∨ ¬p 7 ∨ ¬p 10)
    (c79 : ¬p 5 ∨ ¬p 7 ∨ ¬p 8 ∨ ¬p 10 ∨ ¬p 11 ∨ ¬p 14)
    (c80 : ¬p 5 ∨ ¬p 7 ∨ ¬p 10 ∨ ¬p 13)
    (c81 : ¬p 4 ∨ ¬p 5 ∨ ¬p 12)
    (c82 : ¬p 5 ∨ ¬p 8 ∨ ¬p 11 ∨ ¬p 12)
    (c83 : ¬p 5 ∨ ¬p 12 ∨ ¬p 13 ∨ ¬p 14)
    (c84 : ¬p 2 ∨ ¬p 3 ∨ ¬p 4 ∨ ¬p 12 ∨ ¬p 13 ∨ ¬p 14)
    (c85 : ¬p 2 ∨ ¬p 3 ∨ ¬p 8 ∨ ¬p 12)
    (c86 : ¬p 2 ∨ ¬p 3 ∨ ¬p 11 ∨ ¬p 12)
    (c87 : ¬p 2 ∨ ¬p 4 ∨ ¬p 7 ∨ ¬p 13)
    (c88 : ¬p 2 ∨ ¬p 7 ∨ ¬p 8 ∨ ¬p 14)
    (c89 : ¬p 2 ∨ ¬p 7 ∨ ¬p 11)
    (c90 : ¬p 2 ∨ ¬p 4 ∨ ¬p 10 ∨ ¬p 13)
    (c91 : ¬p 2 ∨ ¬p 8 ∨ ¬p 10)
    (c92 : ¬p 2 ∨ ¬p 10 ∨ ¬p 11 ∨ ¬p 14)
    (c93 : ¬p 3 ∨ ¬p 4 ∨ ¬p 6 ∨ ¬p 14)
    (c94 : ¬p 3 ∨ ¬p 6 ∨ ¬p 8 ∨ ¬p 13)
    (c95 : ¬p 3 ∨ ¬p 6 ∨ ¬p 11)
    (c96 : ¬p 4 ∨ ¬p 6 ∨ ¬p 7 ∨ ¬p 12)
    (c97 : ¬p 6 ∨ ¬p 7 ∨ ¬p 8 ∨ ¬p 12 ∨ ¬p 13 ∨ ¬p 14)
    (c98 : ¬p 6 ∨ ¬p 7 ∨ ¬p 11 ∨ ¬p 12)
    (c99 : ¬p 4 ∨ ¬p 6 ∨ ¬p 10)
    (c100 : ¬p 6 ∨ ¬p 8 ∨ ¬p 10 ∨ ¬p 13)
    (c101 : ¬p 6 ∨ ¬p 10 ∨ ¬p 11 ∨ ¬p 14)
    (c102 : ¬p 3 ∨ ¬p 4 ∨ ¬p 9 ∨ ¬p 14)
    (c103 : ¬p 3 ∨ ¬p 8 ∨ ¬p 9)
    (c104 : ¬p 3 ∨ ¬p 9 ∨ ¬p 11 ∨ ¬p 13)
    (c105 : ¬p 4 ∨ ¬p 7 ∨ ¬p 9)
    (c106 : ¬p 7 ∨ ¬p 8 ∨ ¬p 9 ∨ ¬p 14)
    (c107 : ¬p 7 ∨ ¬p 9 ∨ ¬p 11 ∨ ¬p 13)
    (c108 : ¬p 4 ∨ ¬p 9 ∨ ¬p 10 ∨ ¬p 12)
    (c109 : ¬p 8 ∨ ¬p 9 ∨ ¬p 10 ∨ ¬p 12)
    (c110 : ¬p 9 ∨ ¬p 10 ∨ ¬p 11 ∨ ¬p 12 ∨ ¬p 13 ∨ ¬p 14)
    : False := by
  classical
  by_cases t0 : p 0
  ·
    by_cases t9 : p 9
    ·
      have f14 : ¬p 14 := Or.elim c36 (fun z => (False.elim (z t0))) (fun tail => Or.elim tail (fun z => (False.elim (z t9))) (fun tail => (fun z => z) tail))
      by_cases t3 : p 3
      ·
        have f7 : ¬p 7 := Or.elim c32 (fun z => (False.elim (z t0))) (fun tail => Or.elim tail (fun z => (False.elim (z t3))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (z t9))) tail)))
        have f8 : ¬p 8 := Or.elim c103 (fun z => (False.elim (z t3))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (z t9))) tail))
        by_cases t11 : p 11
        ·
          have f13 : ¬p 13 := Or.elim c35 (fun z => (False.elim (z t0))) (fun tail => Or.elim tail (fun z => (False.elim (z t9))) (fun tail => Or.elim tail (fun z => (False.elim (z t11))) (fun tail => (fun z => z) tail)))
          have f12 : ¬p 12 := Or.elim c44 (fun z => (False.elim (z t0))) (fun tail => Or.elim tail (fun z => (False.elim (z t11))) (fun tail => (fun z => z) tail))
          have t6 : p 6 := Or.elim c13 (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f7 z))) (fun tail => Or.elim tail (fun z => (False.elim (f8 z))) (fun tail => Or.elim tail (fun z => (False.elim (f12 z))) (fun tail => Or.elim tail (fun z => (False.elim (f13 z))) (fun tail => (fun z => (False.elim (f14 z))) tail)))))
          exact Or.elim c95 (fun z => ((z t3))) (fun tail => Or.elim tail (fun z => ((z t6))) (fun tail => (fun z => ((z t11))) tail))
        · have f11 := t11
          by_cases t5 : p 5
          ·
            have f6 : ¬p 6 := Or.elim c70 (fun z => (False.elim (z t3))) (fun tail => Or.elim tail (fun z => (False.elim (z t5))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (z t9))) tail)))
            have f13 : ¬p 13 := Or.elim c77 (fun z => (False.elim (z t3))) (fun tail => Or.elim tail (fun z => (False.elim (z t5))) (fun tail => (fun z => z) tail))
            have t12 : p 12 := Or.elim c13 (fun z => (False.elim (f6 z))) (fun tail => Or.elim tail (fun z => (False.elim (f7 z))) (fun tail => Or.elim tail (fun z => (False.elim (f8 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f13 z))) (fun tail => (fun z => (False.elim (f14 z))) tail)))))
            have t4 : p 4 := Or.elim c20 (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f8 z))) (fun tail => Or.elim tail (fun z => (False.elim (f11 z))) (fun tail => Or.elim tail (fun z => (False.elim (f13 z))) (fun tail => (fun z => (False.elim (f14 z))) tail))))
            exact Or.elim c81 (fun z => ((z t4))) (fun tail => Or.elim tail (fun z => ((z t5))) (fun tail => (fun z => ((z t12))) tail))
          · have f5 := t5
            have t10 : p 10 := Or.elim c12 (fun z => (False.elim (f5 z))) (fun tail => Or.elim tail (fun z => (False.elim (f7 z))) (fun tail => Or.elim tail (fun z => (False.elim (f8 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f11 z))) (fun tail => (fun z => (False.elim (f14 z))) tail)))))
            have f12 : ¬p 12 := Or.elim c33 (fun z => (False.elim (z t0))) (fun tail => Or.elim tail (fun z => (False.elim (z t9))) (fun tail => Or.elim tail (fun z => (False.elim (z t10))) (fun tail => (fun z => z) tail)))
            have f13 : ¬p 13 := Or.elim c42 (fun z => (False.elim (z t0))) (fun tail => Or.elim tail (fun z => (False.elim (z t10))) (fun tail => (fun z => z) tail))
            have t6 : p 6 := Or.elim c13 (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f7 z))) (fun tail => Or.elim tail (fun z => (False.elim (f8 z))) (fun tail => Or.elim tail (fun z => (False.elim (f12 z))) (fun tail => Or.elim tail (fun z => (False.elim (f13 z))) (fun tail => (fun z => (False.elim (f14 z))) tail)))))
            have t4 : p 4 := Or.elim c20 (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f8 z))) (fun tail => Or.elim tail (fun z => (False.elim (f11 z))) (fun tail => Or.elim tail (fun z => (False.elim (f13 z))) (fun tail => (fun z => (False.elim (f14 z))) tail))))
            exact Or.elim c99 (fun z => ((z t4))) (fun tail => Or.elim tail (fun z => ((z t6))) (fun tail => (fun z => ((z t10))) tail))
      · have f3 := t3
        by_cases t4 : p 4
        ·
          have f8 : ¬p 8 := Or.elim c34 (fun z => (False.elim (z t0))) (fun tail => Or.elim tail (fun z => (False.elim (z t4))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (z t9))) tail)))
          have f7 : ¬p 7 := Or.elim c105 (fun z => (False.elim (z t4))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (z t9))) tail))
          by_cases t10 : p 10
          ·
            have f12 : ¬p 12 := Or.elim c33 (fun z => (False.elim (z t0))) (fun tail => Or.elim tail (fun z => (False.elim (z t9))) (fun tail => Or.elim tail (fun z => (False.elim (z t10))) (fun tail => (fun z => z) tail)))
            have f13 : ¬p 13 := Or.elim c42 (fun z => (False.elim (z t0))) (fun tail => Or.elim tail (fun z => (False.elim (z t10))) (fun tail => (fun z => z) tail))
            have t6 : p 6 := Or.elim c13 (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f7 z))) (fun tail => Or.elim tail (fun z => (False.elim (f8 z))) (fun tail => Or.elim tail (fun z => (False.elim (f12 z))) (fun tail => Or.elim tail (fun z => (False.elim (f13 z))) (fun tail => (fun z => (False.elim (f14 z))) tail)))))
            exact Or.elim c99 (fun z => ((z t4))) (fun tail => Or.elim tail (fun z => ((z t6))) (fun tail => (fun z => ((z t10))) tail))
          · have f10 := t10
            have t12 : p 12 := Or.elim c19 (fun z => (False.elim (f3 z))) (fun tail => Or.elim tail (fun z => (False.elim (f7 z))) (fun tail => Or.elim tail (fun z => (False.elim (f10 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (f14 z))) tail))))
            have f11 : ¬p 11 := Or.elim c44 (fun z => (False.elim (z t0))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (z t12))) tail))
            have t5 : p 5 := Or.elim c12 (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f7 z))) (fun tail => Or.elim tail (fun z => (False.elim (f8 z))) (fun tail => Or.elim tail (fun z => (False.elim (f10 z))) (fun tail => Or.elim tail (fun z => (False.elim (f11 z))) (fun tail => (fun z => (False.elim (f14 z))) tail)))))
            exact Or.elim c81 (fun z => ((z t4))) (fun tail => Or.elim tail (fun z => ((z t5))) (fun tail => (fun z => ((z t12))) tail))
        · have f4 := t4
          by_cases t10 : p 10
          ·
            have f12 : ¬p 12 := Or.elim c33 (fun z => (False.elim (z t0))) (fun tail => Or.elim tail (fun z => (False.elim (z t9))) (fun tail => Or.elim tail (fun z => (False.elim (z t10))) (fun tail => (fun z => z) tail)))
            have f13 : ¬p 13 := Or.elim c42 (fun z => (False.elim (z t0))) (fun tail => Or.elim tail (fun z => (False.elim (z t10))) (fun tail => (fun z => z) tail))
            have t2 : p 2 := Or.elim c9 (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f3 z))) (fun tail => Or.elim tail (fun z => (False.elim (f4 z))) (fun tail => Or.elim tail (fun z => (False.elim (f12 z))) (fun tail => Or.elim tail (fun z => (False.elim (f13 z))) (fun tail => (fun z => (False.elim (f14 z))) tail)))))
            have f6 : ¬p 6 := Or.elim c28 (fun z => (False.elim (z t0))) (fun tail => Or.elim tail (fun z => (False.elim (z t2))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (z t10))) tail)))
            have f8 : ¬p 8 := Or.elim c91 (fun z => (False.elim (z t2))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (z t10))) tail))
            have t7 : p 7 := Or.elim c13 (fun z => (False.elim (f6 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f8 z))) (fun tail => Or.elim tail (fun z => (False.elim (f12 z))) (fun tail => Or.elim tail (fun z => (False.elim (f13 z))) (fun tail => (fun z => (False.elim (f14 z))) tail)))))
            have t11 : p 11 := Or.elim c20 (fun z => (False.elim (f4 z))) (fun tail => Or.elim tail (fun z => (False.elim (f8 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f13 z))) (fun tail => (fun z => (False.elim (f14 z))) tail))))
            exact Or.elim c89 (fun z => ((z t2))) (fun tail => Or.elim tail (fun z => ((z t7))) (fun tail => (fun z => ((z t11))) tail))
          · have f10 := t10
            by_cases t11 : p 11
            ·
              have f13 : ¬p 13 := Or.elim c35 (fun z => (False.elim (z t0))) (fun tail => Or.elim tail (fun z => (False.elim (z t9))) (fun tail => Or.elim tail (fun z => (False.elim (z t11))) (fun tail => (fun z => z) tail)))
              have f12 : ¬p 12 := Or.elim c44 (fun z => (False.elim (z t0))) (fun tail => Or.elim tail (fun z => (False.elim (z t11))) (fun tail => (fun z => z) tail))
              have t2 : p 2 := Or.elim c9 (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f3 z))) (fun tail => Or.elim tail (fun z => (False.elim (f4 z))) (fun tail => Or.elim tail (fun z => (False.elim (f12 z))) (fun tail => Or.elim tail (fun z => (False.elim (f13 z))) (fun tail => (fun z => (False.elim (f14 z))) tail)))))
              have t7 : p 7 := Or.elim c19 (fun z => (False.elim (f3 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f10 z))) (fun tail => Or.elim tail (fun z => (False.elim (f12 z))) (fun tail => (fun z => (False.elim (f14 z))) tail))))
              exact Or.elim c89 (fun z => ((z t2))) (fun tail => Or.elim tail (fun z => ((z t7))) (fun tail => (fun z => ((z t11))) tail))
            · have f11 := t11
              have t1 : p 1 := Or.elim c8 (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f3 z))) (fun tail => Or.elim tail (fun z => (False.elim (f4 z))) (fun tail => Or.elim tail (fun z => (False.elim (f10 z))) (fun tail => Or.elim tail (fun z => (False.elim (f11 z))) (fun tail => (fun z => (False.elim (f14 z))) tail)))))
              by_cases t7 : p 7
              ·
                have f2 : ¬p 2 := Or.elim c47 (fun z => (False.elim (z t1))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (z t7))) (fun tail => (fun z => (False.elim (z t9))) tail)))
                have f13 : ¬p 13 := Or.elim c61 (fun z => (False.elim (z t1))) (fun tail => Or.elim tail (fun z => (False.elim (z t7))) (fun tail => (fun z => z) tail))
                have t12 : p 12 := Or.elim c9 (fun z => (False.elim (f2 z))) (fun tail => Or.elim tail (fun z => (False.elim (f3 z))) (fun tail => Or.elim tail (fun z => (False.elim (f4 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f13 z))) (fun tail => (fun z => (False.elim (f14 z))) tail)))))
                have t8 : p 8 := Or.elim c20 (fun z => (False.elim (f4 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f11 z))) (fun tail => Or.elim tail (fun z => (False.elim (f13 z))) (fun tail => (fun z => (False.elim (f14 z))) tail))))
                exact Or.elim c63 (fun z => ((z t1))) (fun tail => Or.elim tail (fun z => ((z t8))) (fun tail => (fun z => ((z t12))) tail))
              · have f7 := t7
                have t12 : p 12 := Or.elim c19 (fun z => (False.elim (f3 z))) (fun tail => Or.elim tail (fun z => (False.elim (f7 z))) (fun tail => Or.elim tail (fun z => (False.elim (f10 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (f14 z))) tail))))
                have f5 : ¬p 5 := Or.elim c23 (fun z => (False.elim (z t0))) (fun tail => Or.elim tail (fun z => (False.elim (z t1))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (z t12))) tail)))
                have t8 : p 8 := Or.elim c12 (fun z => (False.elim (f5 z))) (fun tail => Or.elim tail (fun z => (False.elim (f7 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f10 z))) (fun tail => Or.elim tail (fun z => (False.elim (f11 z))) (fun tail => (fun z => (False.elim (f14 z))) tail)))))
                exact Or.elim c63 (fun z => ((z t1))) (fun tail => Or.elim tail (fun z => ((z t8))) (fun tail => (fun z => ((z t12))) tail))
    · have f9 := t9
      by_cases t10 : p 10
      ·
        have f13 : ¬p 13 := Or.elim c42 (fun z => (False.elim (z t0))) (fun tail => Or.elim tail (fun z => (False.elim (z t10))) (fun tail => (fun z => z) tail))
        by_cases t11 : p 11
        ·
          have f14 : ¬p 14 := Or.elim c41 (fun z => (False.elim (z t0))) (fun tail => Or.elim tail (fun z => (False.elim (z t10))) (fun tail => Or.elim tail (fun z => (False.elim (z t11))) (fun tail => (fun z => z) tail)))
          have f12 : ¬p 12 := Or.elim c44 (fun z => (False.elim (z t0))) (fun tail => Or.elim tail (fun z => (False.elim (z t11))) (fun tail => (fun z => z) tail))
          by_cases t2 : p 2
          ·
            have f6 : ¬p 6 := Or.elim c28 (fun z => (False.elim (z t0))) (fun tail => Or.elim tail (fun z => (False.elim (z t2))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (z t10))) tail)))
            have f7 : ¬p 7 := Or.elim c89 (fun z => (False.elim (z t2))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (z t11))) tail))
            have t8 : p 8 := Or.elim c13 (fun z => (False.elim (f6 z))) (fun tail => Or.elim tail (fun z => (False.elim (f7 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f12 z))) (fun tail => Or.elim tail (fun z => (False.elim (f13 z))) (fun tail => (fun z => (False.elim (f14 z))) tail)))))
            exact Or.elim c91 (fun z => ((z t2))) (fun tail => Or.elim tail (fun z => ((z t8))) (fun tail => (fun z => ((z t10))) tail))
          · have f2 := t2
            have t6 : p 6 := Or.elim c18 (fun z => (False.elim (f2 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f9 z))) (fun tail => Or.elim tail (fun z => (False.elim (f12 z))) (fun tail => (fun z => (False.elim (f13 z))) tail))))
            have f3 : ¬p 3 := Or.elim c95 (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (z t6))) (fun tail => (fun z => (False.elim (z t11))) tail))
            have t4 : p 4 := Or.elim c9 (fun z => (False.elim (f2 z))) (fun tail => Or.elim tail (fun z => (False.elim (f3 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f12 z))) (fun tail => Or.elim tail (fun z => (False.elim (f13 z))) (fun tail => (fun z => (False.elim (f14 z))) tail)))))
            exact Or.elim c99 (fun z => ((z t4))) (fun tail => Or.elim tail (fun z => ((z t6))) (fun tail => (fun z => ((z t10))) tail))
        · have f11 := t11
          by_cases t2 : p 2
          ·
            have f6 : ¬p 6 := Or.elim c28 (fun z => (False.elim (z t0))) (fun tail => Or.elim tail (fun z => (False.elim (z t2))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (z t10))) tail)))
            have f8 : ¬p 8 := Or.elim c91 (fun z => (False.elim (z t2))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (z t10))) tail))
            have t5 : p 5 := Or.elim c11 (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f6 z))) (fun tail => Or.elim tail (fun z => (False.elim (f8 z))) (fun tail => Or.elim tail (fun z => (False.elim (f9 z))) (fun tail => Or.elim tail (fun z => (False.elim (f11 z))) (fun tail => (fun z => (False.elim (f13 z))) tail)))))
            have f7 : ¬p 7 := Or.elim c66 (fun z => (False.elim (z t2))) (fun tail => Or.elim tail (fun z => (False.elim (z t5))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (z t10))) tail)))
            have f14 : ¬p 14 := Or.elim c69 (fun z => (False.elim (z t2))) (fun tail => Or.elim tail (fun z => (False.elim (z t5))) (fun tail => (fun z => z) tail))
            have t12 : p 12 := Or.elim c13 (fun z => (False.elim (f6 z))) (fun tail => Or.elim tail (fun z => (False.elim (f7 z))) (fun tail => Or.elim tail (fun z => (False.elim (f8 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f13 z))) (fun tail => (fun z => (False.elim (f14 z))) tail)))))
            have t4 : p 4 := Or.elim c20 (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f8 z))) (fun tail => Or.elim tail (fun z => (False.elim (f11 z))) (fun tail => Or.elim tail (fun z => (False.elim (f13 z))) (fun tail => (fun z => (False.elim (f14 z))) tail))))
            exact Or.elim c81 (fun z => ((z t4))) (fun tail => Or.elim tail (fun z => ((z t5))) (fun tail => (fun z => ((z t12))) tail))
          · have f2 := t2
            by_cases t4 : p 4
            ·
              have f8 : ¬p 8 := Or.elim c40 (fun z => (False.elim (z t0))) (fun tail => Or.elim tail (fun z => (False.elim (z t4))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (z t10))) tail)))
              have f6 : ¬p 6 := Or.elim c99 (fun z => (False.elim (z t4))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (z t10))) tail))
              have t5 : p 5 := Or.elim c11 (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f6 z))) (fun tail => Or.elim tail (fun z => (False.elim (f8 z))) (fun tail => Or.elim tail (fun z => (False.elim (f9 z))) (fun tail => Or.elim tail (fun z => (False.elim (f11 z))) (fun tail => (fun z => (False.elim (f13 z))) tail)))))
              have t12 : p 12 := Or.elim c18 (fun z => (False.elim (f2 z))) (fun tail => Or.elim tail (fun z => (False.elim (f6 z))) (fun tail => Or.elim tail (fun z => (False.elim (f9 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (f13 z))) tail))))
              exact Or.elim c81 (fun z => ((z t4))) (fun tail => Or.elim tail (fun z => ((z t5))) (fun tail => (fun z => ((z t12))) tail))
            · have f4 := t4
              have t1 : p 1 := Or.elim c7 (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f2 z))) (fun tail => Or.elim tail (fun z => (False.elim (f4 z))) (fun tail => Or.elim tail (fun z => (False.elim (f9 z))) (fun tail => Or.elim tail (fun z => (False.elim (f11 z))) (fun tail => (fun z => (False.elim (f13 z))) tail)))))
              by_cases t6 : p 6
              ·
                have f3 : ¬p 3 := Or.elim c51 (fun z => (False.elim (z t1))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (z t6))) (fun tail => (fun z => (False.elim (z t10))) tail)))
                have f14 : ¬p 14 := Or.elim c55 (fun z => (False.elim (z t1))) (fun tail => Or.elim tail (fun z => (False.elim (z t6))) (fun tail => (fun z => z) tail))
                have t12 : p 12 := Or.elim c9 (fun z => (False.elim (f2 z))) (fun tail => Or.elim tail (fun z => (False.elim (f3 z))) (fun tail => Or.elim tail (fun z => (False.elim (f4 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f13 z))) (fun tail => (fun z => (False.elim (f14 z))) tail)))))
                have t8 : p 8 := Or.elim c20 (fun z => (False.elim (f4 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f11 z))) (fun tail => Or.elim tail (fun z => (False.elim (f13 z))) (fun tail => (fun z => (False.elim (f14 z))) tail))))
                exact Or.elim c63 (fun z => ((z t1))) (fun tail => Or.elim tail (fun z => ((z t8))) (fun tail => (fun z => ((z t12))) tail))
              · have f6 := t6
                have t12 : p 12 := Or.elim c18 (fun z => (False.elim (f2 z))) (fun tail => Or.elim tail (fun z => (False.elim (f6 z))) (fun tail => Or.elim tail (fun z => (False.elim (f9 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (f13 z))) tail))))
                have f5 : ¬p 5 := Or.elim c23 (fun z => (False.elim (z t0))) (fun tail => Or.elim tail (fun z => (False.elim (z t1))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (z t12))) tail)))
                have t8 : p 8 := Or.elim c11 (fun z => (False.elim (f5 z))) (fun tail => Or.elim tail (fun z => (False.elim (f6 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f9 z))) (fun tail => Or.elim tail (fun z => (False.elim (f11 z))) (fun tail => (fun z => (False.elim (f13 z))) tail)))))
                exact Or.elim c63 (fun z => ((z t1))) (fun tail => Or.elim tail (fun z => ((z t8))) (fun tail => (fun z => ((z t12))) tail))
      · have f10 := t10
        by_cases t12 : p 12
        ·
          have f11 : ¬p 11 := Or.elim c44 (fun z => (False.elim (z t0))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (z t12))) tail))
          by_cases t1 : p 1
          ·
            have f5 : ¬p 5 := Or.elim c23 (fun z => (False.elim (z t0))) (fun tail => Or.elim tail (fun z => (False.elim (z t1))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (z t12))) tail)))
            have f8 : ¬p 8 := Or.elim c63 (fun z => (False.elim (z t1))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (z t12))) tail))
            by_cases t13 : p 13
            ·
              have f14 : ¬p 14 := Or.elim c45 (fun z => (False.elim (z t0))) (fun tail => Or.elim tail (fun z => (False.elim (z t12))) (fun tail => Or.elim tail (fun z => (False.elim (z t13))) (fun tail => (fun z => z) tail)))
              have t7 : p 7 := Or.elim c12 (fun z => (False.elim (f5 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f8 z))) (fun tail => Or.elim tail (fun z => (False.elim (f10 z))) (fun tail => Or.elim tail (fun z => (False.elim (f11 z))) (fun tail => (fun z => (False.elim (f14 z))) tail)))))
              exact Or.elim c61 (fun z => ((z t1))) (fun tail => Or.elim tail (fun z => ((z t7))) (fun tail => (fun z => ((z t13))) tail))
            · have f13 := t13
              have t6 : p 6 := Or.elim c11 (fun z => (False.elim (f5 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f8 z))) (fun tail => Or.elim tail (fun z => (False.elim (f9 z))) (fun tail => Or.elim tail (fun z => (False.elim (f11 z))) (fun tail => (fun z => (False.elim (f13 z))) tail)))))
              have f7 : ¬p 7 := Or.elim c52 (fun z => (False.elim (z t1))) (fun tail => Or.elim tail (fun z => (False.elim (z t6))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (z t12))) tail)))
              have t14 : p 14 := Or.elim c12 (fun z => (False.elim (f5 z))) (fun tail => Or.elim tail (fun z => (False.elim (f7 z))) (fun tail => Or.elim tail (fun z => (False.elim (f8 z))) (fun tail => Or.elim tail (fun z => (False.elim (f10 z))) (fun tail => Or.elim tail (fun z => (False.elim (f11 z))) (fun tail => (fun z => z) tail)))))
              exact Or.elim c55 (fun z => ((z t1))) (fun tail => Or.elim tail (fun z => ((z t6))) (fun tail => (fun z => ((z t14))) tail))
          · have f1 := t1
            have t5 : p 5 := Or.elim c17 (fun z => (False.elim (f1 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f9 z))) (fun tail => Or.elim tail (fun z => (False.elim (f10 z))) (fun tail => (fun z => (False.elim (f11 z))) tail))))
            have f4 : ¬p 4 := Or.elim c81 (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (z t5))) (fun tail => (fun z => (False.elim (z t12))) tail))
            by_cases t13 : p 13
            ·
              have f14 : ¬p 14 := Or.elim c45 (fun z => (False.elim (z t0))) (fun tail => Or.elim tail (fun z => (False.elim (z t12))) (fun tail => Or.elim tail (fun z => (False.elim (z t13))) (fun tail => (fun z => z) tail)))
              have t3 : p 3 := Or.elim c8 (fun z => (False.elim (f1 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f4 z))) (fun tail => Or.elim tail (fun z => (False.elim (f10 z))) (fun tail => Or.elim tail (fun z => (False.elim (f11 z))) (fun tail => (fun z => (False.elim (f14 z))) tail)))))
              exact Or.elim c77 (fun z => ((z t3))) (fun tail => Or.elim tail (fun z => ((z t5))) (fun tail => (fun z => ((z t13))) tail))
            · have f13 := t13
              have t2 : p 2 := Or.elim c7 (fun z => (False.elim (f1 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f4 z))) (fun tail => Or.elim tail (fun z => (False.elim (f9 z))) (fun tail => Or.elim tail (fun z => (False.elim (f11 z))) (fun tail => (fun z => (False.elim (f13 z))) tail)))))
              have f3 : ¬p 3 := Or.elim c65 (fun z => (False.elim (z t2))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (z t5))) (fun tail => (fun z => (False.elim (z t12))) tail)))
              have t14 : p 14 := Or.elim c8 (fun z => (False.elim (f1 z))) (fun tail => Or.elim tail (fun z => (False.elim (f3 z))) (fun tail => Or.elim tail (fun z => (False.elim (f4 z))) (fun tail => Or.elim tail (fun z => (False.elim (f10 z))) (fun tail => Or.elim tail (fun z => (False.elim (f11 z))) (fun tail => (fun z => z) tail)))))
              exact Or.elim c69 (fun z => ((z t2))) (fun tail => Or.elim tail (fun z => ((z t5))) (fun tail => (fun z => ((z t14))) tail))
        · have f12 := t12
          by_cases t11 : p 11
          ·
            by_cases t2 : p 2
            ·
              have f6 : ¬p 6 := Or.elim c30 (fun z => (False.elim (z t0))) (fun tail => Or.elim tail (fun z => (False.elim (z t2))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (z t11))) tail)))
              have f7 : ¬p 7 := Or.elim c89 (fun z => (False.elim (z t2))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (z t11))) tail))
              have t5 : p 5 := Or.elim c10 (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f6 z))) (fun tail => Or.elim tail (fun z => (False.elim (f7 z))) (fun tail => Or.elim tail (fun z => (False.elim (f9 z))) (fun tail => Or.elim tail (fun z => (False.elim (f10 z))) (fun tail => (fun z => (False.elim (f12 z))) tail)))))
              have f8 : ¬p 8 := Or.elim c68 (fun z => (False.elim (z t2))) (fun tail => Or.elim tail (fun z => (False.elim (z t5))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (z t11))) tail)))
              have f14 : ¬p 14 := Or.elim c69 (fun z => (False.elim (z t2))) (fun tail => Or.elim tail (fun z => (False.elim (z t5))) (fun tail => (fun z => z) tail))
              have t13 : p 13 := Or.elim c13 (fun z => (False.elim (f6 z))) (fun tail => Or.elim tail (fun z => (False.elim (f7 z))) (fun tail => Or.elim tail (fun z => (False.elim (f8 z))) (fun tail => Or.elim tail (fun z => (False.elim (f12 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (f14 z))) tail)))))
              have t3 : p 3 := Or.elim c19 (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f7 z))) (fun tail => Or.elim tail (fun z => (False.elim (f10 z))) (fun tail => Or.elim tail (fun z => (False.elim (f12 z))) (fun tail => (fun z => (False.elim (f14 z))) tail))))
              exact Or.elim c77 (fun z => ((z t3))) (fun tail => Or.elim tail (fun z => ((z t5))) (fun tail => (fun z => ((z t13))) tail))
            · have f2 := t2
              by_cases t3 : p 3
              ·
                have f7 : ¬p 7 := Or.elim c38 (fun z => (False.elim (z t0))) (fun tail => Or.elim tail (fun z => (False.elim (z t3))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (z t11))) tail)))
                have f6 : ¬p 6 := Or.elim c95 (fun z => (False.elim (z t3))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (z t11))) tail))
                have t5 : p 5 := Or.elim c10 (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f6 z))) (fun tail => Or.elim tail (fun z => (False.elim (f7 z))) (fun tail => Or.elim tail (fun z => (False.elim (f9 z))) (fun tail => Or.elim tail (fun z => (False.elim (f10 z))) (fun tail => (fun z => (False.elim (f12 z))) tail)))))
                have t13 : p 13 := Or.elim c18 (fun z => (False.elim (f2 z))) (fun tail => Or.elim tail (fun z => (False.elim (f6 z))) (fun tail => Or.elim tail (fun z => (False.elim (f9 z))) (fun tail => Or.elim tail (fun z => (False.elim (f12 z))) (fun tail => (fun z => z) tail))))
                exact Or.elim c77 (fun z => ((z t3))) (fun tail => Or.elim tail (fun z => ((z t5))) (fun tail => (fun z => ((z t13))) tail))
              · have f3 := t3
                have t1 : p 1 := Or.elim c6 (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f2 z))) (fun tail => Or.elim tail (fun z => (False.elim (f3 z))) (fun tail => Or.elim tail (fun z => (False.elim (f9 z))) (fun tail => Or.elim tail (fun z => (False.elim (f10 z))) (fun tail => (fun z => (False.elim (f12 z))) tail)))))
                by_cases t6 : p 6
                ·
                  have f4 : ¬p 4 := Or.elim c53 (fun z => (False.elim (z t1))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (z t6))) (fun tail => (fun z => (False.elim (z t11))) tail)))
                  have f14 : ¬p 14 := Or.elim c55 (fun z => (False.elim (z t1))) (fun tail => Or.elim tail (fun z => (False.elim (z t6))) (fun tail => (fun z => z) tail))
                  have t13 : p 13 := Or.elim c9 (fun z => (False.elim (f2 z))) (fun tail => Or.elim tail (fun z => (False.elim (f3 z))) (fun tail => Or.elim tail (fun z => (False.elim (f4 z))) (fun tail => Or.elim tail (fun z => (False.elim (f12 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (f14 z))) tail)))))
                  have t7 : p 7 := Or.elim c19 (fun z => (False.elim (f3 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f10 z))) (fun tail => Or.elim tail (fun z => (False.elim (f12 z))) (fun tail => (fun z => (False.elim (f14 z))) tail))))
                  exact Or.elim c61 (fun z => ((z t1))) (fun tail => Or.elim tail (fun z => ((z t7))) (fun tail => (fun z => ((z t13))) tail))
                · have f6 := t6
                  have t13 : p 13 := Or.elim c18 (fun z => (False.elim (f2 z))) (fun tail => Or.elim tail (fun z => (False.elim (f6 z))) (fun tail => Or.elim tail (fun z => (False.elim (f9 z))) (fun tail => Or.elim tail (fun z => (False.elim (f12 z))) (fun tail => (fun z => z) tail))))
                  have f5 : ¬p 5 := Or.elim c25 (fun z => (False.elim (z t0))) (fun tail => Or.elim tail (fun z => (False.elim (z t1))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (z t13))) tail)))
                  have t7 : p 7 := Or.elim c10 (fun z => (False.elim (f5 z))) (fun tail => Or.elim tail (fun z => (False.elim (f6 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f9 z))) (fun tail => Or.elim tail (fun z => (False.elim (f10 z))) (fun tail => (fun z => (False.elim (f12 z))) tail)))))
                  exact Or.elim c61 (fun z => ((z t1))) (fun tail => Or.elim tail (fun z => ((z t7))) (fun tail => (fun z => ((z t13))) tail))
          · have f11 := t11
            by_cases t13 : p 13
            ·
              by_cases t1 : p 1
              ·
                have f5 : ¬p 5 := Or.elim c25 (fun z => (False.elim (z t0))) (fun tail => Or.elim tail (fun z => (False.elim (z t1))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (z t13))) tail)))
                have f7 : ¬p 7 := Or.elim c61 (fun z => (False.elim (z t1))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (z t13))) tail))
                have t6 : p 6 := Or.elim c10 (fun z => (False.elim (f5 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f7 z))) (fun tail => Or.elim tail (fun z => (False.elim (f9 z))) (fun tail => Or.elim tail (fun z => (False.elim (f10 z))) (fun tail => (fun z => (False.elim (f12 z))) tail)))))
                have f8 : ¬p 8 := Or.elim c54 (fun z => (False.elim (z t1))) (fun tail => Or.elim tail (fun z => (False.elim (z t6))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (z t13))) tail)))
                have t14 : p 14 := Or.elim c12 (fun z => (False.elim (f5 z))) (fun tail => Or.elim tail (fun z => (False.elim (f7 z))) (fun tail => Or.elim tail (fun z => (False.elim (f8 z))) (fun tail => Or.elim tail (fun z => (False.elim (f10 z))) (fun tail => Or.elim tail (fun z => (False.elim (f11 z))) (fun tail => (fun z => z) tail)))))
                exact Or.elim c55 (fun z => ((z t1))) (fun tail => Or.elim tail (fun z => ((z t6))) (fun tail => (fun z => ((z t14))) tail))
              · have f1 := t1
                have t5 : p 5 := Or.elim c17 (fun z => (False.elim (f1 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f9 z))) (fun tail => Or.elim tail (fun z => (False.elim (f10 z))) (fun tail => (fun z => (False.elim (f11 z))) tail))))
                have f3 : ¬p 3 := Or.elim c77 (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (z t5))) (fun tail => (fun z => (False.elim (z t13))) tail))
                have t2 : p 2 := Or.elim c6 (fun z => (False.elim (f1 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f3 z))) (fun tail => Or.elim tail (fun z => (False.elim (f9 z))) (fun tail => Or.elim tail (fun z => (False.elim (f10 z))) (fun tail => (fun z => (False.elim (f12 z))) tail)))))
                have f4 : ¬p 4 := Or.elim c67 (fun z => (False.elim (z t2))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (z t5))) (fun tail => (fun z => (False.elim (z t13))) tail)))
                have t14 : p 14 := Or.elim c8 (fun z => (False.elim (f1 z))) (fun tail => Or.elim tail (fun z => (False.elim (f3 z))) (fun tail => Or.elim tail (fun z => (False.elim (f4 z))) (fun tail => Or.elim tail (fun z => (False.elim (f10 z))) (fun tail => Or.elim tail (fun z => (False.elim (f11 z))) (fun tail => (fun z => z) tail)))))
                exact Or.elim c69 (fun z => ((z t2))) (fun tail => Or.elim tail (fun z => ((z t5))) (fun tail => (fun z => ((z t14))) tail))
            · have f13 := t13
              have t14 : p 14 := Or.elim c14 (fun z => (False.elim (f9 z))) (fun tail => Or.elim tail (fun z => (False.elim (f10 z))) (fun tail => Or.elim tail (fun z => (False.elim (f11 z))) (fun tail => Or.elim tail (fun z => (False.elim (f12 z))) (fun tail => Or.elim tail (fun z => (False.elim (f13 z))) (fun tail => (fun z => z) tail)))))
              by_cases t1 : p 1
              ·
                have f5 : ¬p 5 := Or.elim c26 (fun z => (False.elim (z t0))) (fun tail => Or.elim tail (fun z => (False.elim (z t1))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (z t14))) tail)))
                have f6 : ¬p 6 := Or.elim c55 (fun z => (False.elim (z t1))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (z t14))) tail))
                have t7 : p 7 := Or.elim c10 (fun z => (False.elim (f5 z))) (fun tail => Or.elim tail (fun z => (False.elim (f6 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f9 z))) (fun tail => Or.elim tail (fun z => (False.elim (f10 z))) (fun tail => (fun z => (False.elim (f12 z))) tail)))))
                have t8 : p 8 := Or.elim c11 (fun z => (False.elim (f5 z))) (fun tail => Or.elim tail (fun z => (False.elim (f6 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f9 z))) (fun tail => Or.elim tail (fun z => (False.elim (f11 z))) (fun tail => (fun z => (False.elim (f13 z))) tail)))))
                exact Or.elim c60 (fun z => ((z t1))) (fun tail => Or.elim tail (fun z => ((z t7))) (fun tail => Or.elim tail (fun z => ((z t8))) (fun tail => (fun z => ((z t14))) tail)))
              · have f1 := t1
                have t5 : p 5 := Or.elim c17 (fun z => (False.elim (f1 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f9 z))) (fun tail => Or.elim tail (fun z => (False.elim (f10 z))) (fun tail => (fun z => (False.elim (f11 z))) tail))))
                have f2 : ¬p 2 := Or.elim c69 (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (z t5))) (fun tail => (fun z => (False.elim (z t14))) tail))
                have t3 : p 3 := Or.elim c6 (fun z => (False.elim (f1 z))) (fun tail => Or.elim tail (fun z => (False.elim (f2 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f9 z))) (fun tail => Or.elim tail (fun z => (False.elim (f10 z))) (fun tail => (fun z => (False.elim (f12 z))) tail)))))
                have t4 : p 4 := Or.elim c7 (fun z => (False.elim (f1 z))) (fun tail => Or.elim tail (fun z => (False.elim (f2 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f9 z))) (fun tail => Or.elim tail (fun z => (False.elim (f11 z))) (fun tail => (fun z => (False.elim (f13 z))) tail)))))
                exact Or.elim c75 (fun z => ((z t3))) (fun tail => Or.elim tail (fun z => ((z t4))) (fun tail => Or.elim tail (fun z => ((z t5))) (fun tail => (fun z => ((z t14))) tail)))
  · have f0 := t0
    by_cases t1 : p 1
    ·
      by_cases t6 : p 6
      ·
        have f14 : ¬p 14 := Or.elim c55 (fun z => (False.elim (z t1))) (fun tail => Or.elim tail (fun z => (False.elim (z t6))) (fun tail => (fun z => z) tail))
        by_cases t3 : p 3
        ·
          have f10 : ¬p 10 := Or.elim c51 (fun z => (False.elim (z t1))) (fun tail => Or.elim tail (fun z => (False.elim (z t3))) (fun tail => Or.elim tail (fun z => (False.elim (z t6))) (fun tail => (fun z => z) tail)))
          have f11 : ¬p 11 := Or.elim c95 (fun z => (False.elim (z t3))) (fun tail => Or.elim tail (fun z => (False.elim (z t6))) (fun tail => (fun z => z) tail))
          by_cases t8 : p 8
          ·
            have f13 : ¬p 13 := Or.elim c54 (fun z => (False.elim (z t1))) (fun tail => Or.elim tail (fun z => (False.elim (z t6))) (fun tail => Or.elim tail (fun z => (False.elim (z t8))) (fun tail => (fun z => z) tail)))
            have f12 : ¬p 12 := Or.elim c63 (fun z => (False.elim (z t1))) (fun tail => Or.elim tail (fun z => (False.elim (z t8))) (fun tail => (fun z => z) tail))
            have t9 : p 9 := Or.elim c14 (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f10 z))) (fun tail => Or.elim tail (fun z => (False.elim (f11 z))) (fun tail => Or.elim tail (fun z => (False.elim (f12 z))) (fun tail => Or.elim tail (fun z => (False.elim (f13 z))) (fun tail => (fun z => (False.elim (f14 z))) tail)))))
            exact Or.elim c103 (fun z => ((z t3))) (fun tail => Or.elim tail (fun z => ((z t8))) (fun tail => (fun z => ((z t9))) tail))
          · have f8 := t8
            by_cases t5 : p 5
            ·
              have f9 : ¬p 9 := Or.elim c70 (fun z => (False.elim (z t3))) (fun tail => Or.elim tail (fun z => (False.elim (z t5))) (fun tail => Or.elim tail (fun z => (False.elim (z t6))) (fun tail => (fun z => z) tail)))
              have f13 : ¬p 13 := Or.elim c77 (fun z => (False.elim (z t3))) (fun tail => Or.elim tail (fun z => (False.elim (z t5))) (fun tail => (fun z => z) tail))
              have t12 : p 12 := Or.elim c14 (fun z => (False.elim (f9 z))) (fun tail => Or.elim tail (fun z => (False.elim (f10 z))) (fun tail => Or.elim tail (fun z => (False.elim (f11 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f13 z))) (fun tail => (fun z => (False.elim (f14 z))) tail)))))
              have t4 : p 4 := Or.elim c20 (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f8 z))) (fun tail => Or.elim tail (fun z => (False.elim (f11 z))) (fun tail => Or.elim tail (fun z => (False.elim (f13 z))) (fun tail => (fun z => (False.elim (f14 z))) tail))))
              exact Or.elim c81 (fun z => ((z t4))) (fun tail => Or.elim tail (fun z => ((z t5))) (fun tail => (fun z => ((z t12))) tail))
            · have f5 := t5
              have t7 : p 7 := Or.elim c12 (fun z => (False.elim (f5 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f8 z))) (fun tail => Or.elim tail (fun z => (False.elim (f10 z))) (fun tail => Or.elim tail (fun z => (False.elim (f11 z))) (fun tail => (fun z => (False.elim (f14 z))) tail)))))
              have f12 : ¬p 12 := Or.elim c52 (fun z => (False.elim (z t1))) (fun tail => Or.elim tail (fun z => (False.elim (z t6))) (fun tail => Or.elim tail (fun z => (False.elim (z t7))) (fun tail => (fun z => z) tail)))
              have f13 : ¬p 13 := Or.elim c61 (fun z => (False.elim (z t1))) (fun tail => Or.elim tail (fun z => (False.elim (z t7))) (fun tail => (fun z => z) tail))
              have t9 : p 9 := Or.elim c14 (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f10 z))) (fun tail => Or.elim tail (fun z => (False.elim (f11 z))) (fun tail => Or.elim tail (fun z => (False.elim (f12 z))) (fun tail => Or.elim tail (fun z => (False.elim (f13 z))) (fun tail => (fun z => (False.elim (f14 z))) tail)))))
              have t4 : p 4 := Or.elim c20 (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f8 z))) (fun tail => Or.elim tail (fun z => (False.elim (f11 z))) (fun tail => Or.elim tail (fun z => (False.elim (f13 z))) (fun tail => (fun z => (False.elim (f14 z))) tail))))
              exact Or.elim c105 (fun z => ((z t4))) (fun tail => Or.elim tail (fun z => ((z t7))) (fun tail => (fun z => ((z t9))) tail))
        · have f3 := t3
          by_cases t7 : p 7
          ·
            have f12 : ¬p 12 := Or.elim c52 (fun z => (False.elim (z t1))) (fun tail => Or.elim tail (fun z => (False.elim (z t6))) (fun tail => Or.elim tail (fun z => (False.elim (z t7))) (fun tail => (fun z => z) tail)))
            have f13 : ¬p 13 := Or.elim c61 (fun z => (False.elim (z t1))) (fun tail => Or.elim tail (fun z => (False.elim (z t7))) (fun tail => (fun z => z) tail))
            by_cases t4 : p 4
            ·
              have f11 : ¬p 11 := Or.elim c53 (fun z => (False.elim (z t1))) (fun tail => Or.elim tail (fun z => (False.elim (z t4))) (fun tail => Or.elim tail (fun z => (False.elim (z t6))) (fun tail => (fun z => z) tail)))
              have f10 : ¬p 10 := Or.elim c99 (fun z => (False.elim (z t4))) (fun tail => Or.elim tail (fun z => (False.elim (z t6))) (fun tail => (fun z => z) tail))
              have t9 : p 9 := Or.elim c14 (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f10 z))) (fun tail => Or.elim tail (fun z => (False.elim (f11 z))) (fun tail => Or.elim tail (fun z => (False.elim (f12 z))) (fun tail => Or.elim tail (fun z => (False.elim (f13 z))) (fun tail => (fun z => (False.elim (f14 z))) tail)))))
              exact Or.elim c105 (fun z => ((z t4))) (fun tail => Or.elim tail (fun z => ((z t7))) (fun tail => (fun z => ((z t9))) tail))
            · have f4 := t4
              have t2 : p 2 := Or.elim c9 (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f3 z))) (fun tail => Or.elim tail (fun z => (False.elim (f4 z))) (fun tail => Or.elim tail (fun z => (False.elim (f12 z))) (fun tail => Or.elim tail (fun z => (False.elim (f13 z))) (fun tail => (fun z => (False.elim (f14 z))) tail)))))
              have f9 : ¬p 9 := Or.elim c47 (fun z => (False.elim (z t1))) (fun tail => Or.elim tail (fun z => (False.elim (z t2))) (fun tail => Or.elim tail (fun z => (False.elim (z t7))) (fun tail => (fun z => z) tail)))
              have f11 : ¬p 11 := Or.elim c89 (fun z => (False.elim (z t2))) (fun tail => Or.elim tail (fun z => (False.elim (z t7))) (fun tail => (fun z => z) tail))
              have t10 : p 10 := Or.elim c14 (fun z => (False.elim (f9 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f11 z))) (fun tail => Or.elim tail (fun z => (False.elim (f12 z))) (fun tail => Or.elim tail (fun z => (False.elim (f13 z))) (fun tail => (fun z => (False.elim (f14 z))) tail)))))
              have t8 : p 8 := Or.elim c20 (fun z => (False.elim (f4 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f11 z))) (fun tail => Or.elim tail (fun z => (False.elim (f13 z))) (fun tail => (fun z => (False.elim (f14 z))) tail))))
              exact Or.elim c91 (fun z => ((z t2))) (fun tail => Or.elim tail (fun z => ((z t8))) (fun tail => (fun z => ((z t10))) tail))
          · have f7 := t7
            by_cases t4 : p 4
            ·
              have f11 : ¬p 11 := Or.elim c53 (fun z => (False.elim (z t1))) (fun tail => Or.elim tail (fun z => (False.elim (z t4))) (fun tail => Or.elim tail (fun z => (False.elim (z t6))) (fun tail => (fun z => z) tail)))
              have f10 : ¬p 10 := Or.elim c99 (fun z => (False.elim (z t4))) (fun tail => Or.elim tail (fun z => (False.elim (z t6))) (fun tail => (fun z => z) tail))
              have t12 : p 12 := Or.elim c19 (fun z => (False.elim (f3 z))) (fun tail => Or.elim tail (fun z => (False.elim (f7 z))) (fun tail => Or.elim tail (fun z => (False.elim (f10 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (f14 z))) tail))))
              have f8 : ¬p 8 := Or.elim c63 (fun z => (False.elim (z t1))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (z t12))) tail))
              have t5 : p 5 := Or.elim c12 (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f7 z))) (fun tail => Or.elim tail (fun z => (False.elim (f8 z))) (fun tail => Or.elim tail (fun z => (False.elim (f10 z))) (fun tail => Or.elim tail (fun z => (False.elim (f11 z))) (fun tail => (fun z => (False.elim (f14 z))) tail)))))
              exact Or.elim c81 (fun z => ((z t4))) (fun tail => Or.elim tail (fun z => ((z t5))) (fun tail => (fun z => ((z t12))) tail))
            · have f4 := t4
              have t8 : p 8 := Or.elim c5 (fun z => (False.elim (f0 z))) (fun tail => Or.elim tail (fun z => (False.elim (f3 z))) (fun tail => Or.elim tail (fun z => (False.elim (f4 z))) (fun tail => Or.elim tail (fun z => (False.elim (f7 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (f14 z))) tail)))))
              have f13 : ¬p 13 := Or.elim c54 (fun z => (False.elim (z t1))) (fun tail => Or.elim tail (fun z => (False.elim (z t6))) (fun tail => Or.elim tail (fun z => (False.elim (z t8))) (fun tail => (fun z => z) tail)))
              have f12 : ¬p 12 := Or.elim c63 (fun z => (False.elim (z t1))) (fun tail => Or.elim tail (fun z => (False.elim (z t8))) (fun tail => (fun z => z) tail))
              have t2 : p 2 := Or.elim c9 (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f3 z))) (fun tail => Or.elim tail (fun z => (False.elim (f4 z))) (fun tail => Or.elim tail (fun z => (False.elim (f12 z))) (fun tail => Or.elim tail (fun z => (False.elim (f13 z))) (fun tail => (fun z => (False.elim (f14 z))) tail)))))
              have t10 : p 10 := Or.elim c19 (fun z => (False.elim (f3 z))) (fun tail => Or.elim tail (fun z => (False.elim (f7 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f12 z))) (fun tail => (fun z => (False.elim (f14 z))) tail))))
              exact Or.elim c91 (fun z => ((z t2))) (fun tail => Or.elim tail (fun z => ((z t8))) (fun tail => (fun z => ((z t10))) tail))
      · have f6 := t6
        by_cases t2 : p 2
        ·
          by_cases t7 : p 7
          ·
            have f9 : ¬p 9 := Or.elim c47 (fun z => (False.elim (z t1))) (fun tail => Or.elim tail (fun z => (False.elim (z t2))) (fun tail => Or.elim tail (fun z => (False.elim (z t7))) (fun tail => (fun z => z) tail)))
            have f13 : ¬p 13 := Or.elim c61 (fun z => (False.elim (z t1))) (fun tail => Or.elim tail (fun z => (False.elim (z t7))) (fun tail => (fun z => z) tail))
            have f11 : ¬p 11 := Or.elim c89 (fun z => (False.elim (z t2))) (fun tail => Or.elim tail (fun z => (False.elim (z t7))) (fun tail => (fun z => z) tail))
            by_cases t8 : p 8
            ·
              have f14 : ¬p 14 := Or.elim c60 (fun z => (False.elim (z t1))) (fun tail => Or.elim tail (fun z => (False.elim (z t7))) (fun tail => Or.elim tail (fun z => (False.elim (z t8))) (fun tail => (fun z => z) tail)))
              have f12 : ¬p 12 := Or.elim c63 (fun z => (False.elim (z t1))) (fun tail => Or.elim tail (fun z => (False.elim (z t8))) (fun tail => (fun z => z) tail))
              have t10 : p 10 := Or.elim c14 (fun z => (False.elim (f9 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f11 z))) (fun tail => Or.elim tail (fun z => (False.elim (f12 z))) (fun tail => Or.elim tail (fun z => (False.elim (f13 z))) (fun tail => (fun z => (False.elim (f14 z))) tail)))))
              exact Or.elim c91 (fun z => ((z t2))) (fun tail => Or.elim tail (fun z => ((z t8))) (fun tail => (fun z => ((z t10))) tail))
            · have f8 := t8
              have t5 : p 5 := Or.elim c11 (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f6 z))) (fun tail => Or.elim tail (fun z => (False.elim (f8 z))) (fun tail => Or.elim tail (fun z => (False.elim (f9 z))) (fun tail => Or.elim tail (fun z => (False.elim (f11 z))) (fun tail => (fun z => (False.elim (f13 z))) tail)))))
              have f10 : ¬p 10 := Or.elim c66 (fun z => (False.elim (z t2))) (fun tail => Or.elim tail (fun z => (False.elim (z t5))) (fun tail => Or.elim tail (fun z => (False.elim (z t7))) (fun tail => (fun z => z) tail)))
              have f14 : ¬p 14 := Or.elim c69 (fun z => (False.elim (z t2))) (fun tail => Or.elim tail (fun z => (False.elim (z t5))) (fun tail => (fun z => z) tail))
              have t12 : p 12 := Or.elim c14 (fun z => (False.elim (f9 z))) (fun tail => Or.elim tail (fun z => (False.elim (f10 z))) (fun tail => Or.elim tail (fun z => (False.elim (f11 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f13 z))) (fun tail => (fun z => (False.elim (f14 z))) tail)))))
              have t4 : p 4 := Or.elim c20 (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f8 z))) (fun tail => Or.elim tail (fun z => (False.elim (f11 z))) (fun tail => Or.elim tail (fun z => (False.elim (f13 z))) (fun tail => (fun z => (False.elim (f14 z))) tail))))
              exact Or.elim c81 (fun z => ((z t4))) (fun tail => Or.elim tail (fun z => ((z t5))) (fun tail => (fun z => ((z t12))) tail))
          · have f7 := t7
            by_cases t8 : p 8
            ·
              have f9 : ¬p 9 := Or.elim c49 (fun z => (False.elim (z t1))) (fun tail => Or.elim tail (fun z => (False.elim (z t2))) (fun tail => Or.elim tail (fun z => (False.elim (z t8))) (fun tail => (fun z => z) tail)))
              have f12 : ¬p 12 := Or.elim c63 (fun z => (False.elim (z t1))) (fun tail => Or.elim tail (fun z => (False.elim (z t8))) (fun tail => (fun z => z) tail))
              have f10 : ¬p 10 := Or.elim c91 (fun z => (False.elim (z t2))) (fun tail => Or.elim tail (fun z => (False.elim (z t8))) (fun tail => (fun z => z) tail))
              have t5 : p 5 := Or.elim c10 (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f6 z))) (fun tail => Or.elim tail (fun z => (False.elim (f7 z))) (fun tail => Or.elim tail (fun z => (False.elim (f9 z))) (fun tail => Or.elim tail (fun z => (False.elim (f10 z))) (fun tail => (fun z => (False.elim (f12 z))) tail)))))
              have f11 : ¬p 11 := Or.elim c68 (fun z => (False.elim (z t2))) (fun tail => Or.elim tail (fun z => (False.elim (z t5))) (fun tail => Or.elim tail (fun z => (False.elim (z t8))) (fun tail => (fun z => z) tail)))
              have f14 : ¬p 14 := Or.elim c69 (fun z => (False.elim (z t2))) (fun tail => Or.elim tail (fun z => (False.elim (z t5))) (fun tail => (fun z => z) tail))
              have t13 : p 13 := Or.elim c14 (fun z => (False.elim (f9 z))) (fun tail => Or.elim tail (fun z => (False.elim (f10 z))) (fun tail => Or.elim tail (fun z => (False.elim (f11 z))) (fun tail => Or.elim tail (fun z => (False.elim (f12 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (f14 z))) tail)))))
              have t3 : p 3 := Or.elim c19 (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f7 z))) (fun tail => Or.elim tail (fun z => (False.elim (f10 z))) (fun tail => Or.elim tail (fun z => (False.elim (f12 z))) (fun tail => (fun z => (False.elim (f14 z))) tail))))
              exact Or.elim c77 (fun z => ((z t3))) (fun tail => Or.elim tail (fun z => ((z t5))) (fun tail => (fun z => ((z t13))) tail))
            · have f8 := t8
              have t5 : p 5 := Or.elim c16 (fun z => (False.elim (f0 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f6 z))) (fun tail => Or.elim tail (fun z => (False.elim (f7 z))) (fun tail => (fun z => (False.elim (f8 z))) tail))))
              have f14 : ¬p 14 := Or.elim c69 (fun z => (False.elim (z t2))) (fun tail => Or.elim tail (fun z => (False.elim (z t5))) (fun tail => (fun z => z) tail))
              by_cases t12 : p 12
              ·
                have f3 : ¬p 3 := Or.elim c65 (fun z => (False.elim (z t2))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (z t5))) (fun tail => (fun z => (False.elim (z t12))) tail)))
                have t4 : p 4 := Or.elim c5 (fun z => (False.elim (f0 z))) (fun tail => Or.elim tail (fun z => (False.elim (f3 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f7 z))) (fun tail => Or.elim tail (fun z => (False.elim (f8 z))) (fun tail => (fun z => (False.elim (f14 z))) tail)))))
                exact Or.elim c81 (fun z => ((z t4))) (fun tail => Or.elim tail (fun z => ((z t5))) (fun tail => (fun z => ((z t12))) tail))
              · have f12 := t12
                have t13 : p 13 := Or.elim c13 (fun z => (False.elim (f6 z))) (fun tail => Or.elim tail (fun z => (False.elim (f7 z))) (fun tail => Or.elim tail (fun z => (False.elim (f8 z))) (fun tail => Or.elim tail (fun z => (False.elim (f12 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (f14 z))) tail)))))
                have f4 : ¬p 4 := Or.elim c67 (fun z => (False.elim (z t2))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (z t5))) (fun tail => (fun z => (False.elim (z t13))) tail)))
                have t3 : p 3 := Or.elim c5 (fun z => (False.elim (f0 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f4 z))) (fun tail => Or.elim tail (fun z => (False.elim (f7 z))) (fun tail => Or.elim tail (fun z => (False.elim (f8 z))) (fun tail => (fun z => (False.elim (f14 z))) tail)))))
                exact Or.elim c77 (fun z => ((z t3))) (fun tail => Or.elim tail (fun z => ((z t5))) (fun tail => (fun z => ((z t13))) tail))
        · have f2 := t2
          by_cases t7 : p 7
          ·
            have f13 : ¬p 13 := Or.elim c61 (fun z => (False.elim (z t1))) (fun tail => Or.elim tail (fun z => (False.elim (z t7))) (fun tail => (fun z => z) tail))
            by_cases t4 : p 4
            ·
              have f11 : ¬p 11 := Or.elim c59 (fun z => (False.elim (z t1))) (fun tail => Or.elim tail (fun z => (False.elim (z t4))) (fun tail => Or.elim tail (fun z => (False.elim (z t7))) (fun tail => (fun z => z) tail)))
              have f9 : ¬p 9 := Or.elim c105 (fun z => (False.elim (z t4))) (fun tail => Or.elim tail (fun z => (False.elim (z t7))) (fun tail => (fun z => z) tail))
              have t12 : p 12 := Or.elim c18 (fun z => (False.elim (f2 z))) (fun tail => Or.elim tail (fun z => (False.elim (f6 z))) (fun tail => Or.elim tail (fun z => (False.elim (f9 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (f13 z))) tail))))
              have f8 : ¬p 8 := Or.elim c63 (fun z => (False.elim (z t1))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (z t12))) tail))
              have t5 : p 5 := Or.elim c11 (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f6 z))) (fun tail => Or.elim tail (fun z => (False.elim (f8 z))) (fun tail => Or.elim tail (fun z => (False.elim (f9 z))) (fun tail => Or.elim tail (fun z => (False.elim (f11 z))) (fun tail => (fun z => (False.elim (f13 z))) tail)))))
              exact Or.elim c81 (fun z => ((z t4))) (fun tail => Or.elim tail (fun z => ((z t5))) (fun tail => (fun z => ((z t12))) tail))
            · have f4 := t4
              have t8 : p 8 := Or.elim c4 (fun z => (False.elim (f0 z))) (fun tail => Or.elim tail (fun z => (False.elim (f2 z))) (fun tail => Or.elim tail (fun z => (False.elim (f4 z))) (fun tail => Or.elim tail (fun z => (False.elim (f6 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (f13 z))) tail)))))
              have f14 : ¬p 14 := Or.elim c60 (fun z => (False.elim (z t1))) (fun tail => Or.elim tail (fun z => (False.elim (z t7))) (fun tail => Or.elim tail (fun z => (False.elim (z t8))) (fun tail => (fun z => z) tail)))
              have f12 : ¬p 12 := Or.elim c63 (fun z => (False.elim (z t1))) (fun tail => Or.elim tail (fun z => (False.elim (z t8))) (fun tail => (fun z => z) tail))
              have t3 : p 3 := Or.elim c9 (fun z => (False.elim (f2 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f4 z))) (fun tail => Or.elim tail (fun z => (False.elim (f12 z))) (fun tail => Or.elim tail (fun z => (False.elim (f13 z))) (fun tail => (fun z => (False.elim (f14 z))) tail)))))
              have t9 : p 9 := Or.elim c18 (fun z => (False.elim (f2 z))) (fun tail => Or.elim tail (fun z => (False.elim (f6 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f12 z))) (fun tail => (fun z => (False.elim (f13 z))) tail))))
              exact Or.elim c103 (fun z => ((z t3))) (fun tail => Or.elim tail (fun z => ((z t8))) (fun tail => (fun z => ((z t9))) tail))
          · have f7 := t7
            by_cases t12 : p 12
            ·
              have f8 : ¬p 8 := Or.elim c63 (fun z => (False.elim (z t1))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (z t12))) tail))
              have t5 : p 5 := Or.elim c16 (fun z => (False.elim (f0 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f6 z))) (fun tail => Or.elim tail (fun z => (False.elim (f7 z))) (fun tail => (fun z => (False.elim (f8 z))) tail))))
              have f4 : ¬p 4 := Or.elim c81 (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (z t5))) (fun tail => (fun z => (False.elim (z t12))) tail))
              have t13 : p 13 := Or.elim c4 (fun z => (False.elim (f0 z))) (fun tail => Or.elim tail (fun z => (False.elim (f2 z))) (fun tail => Or.elim tail (fun z => (False.elim (f4 z))) (fun tail => Or.elim tail (fun z => (False.elim (f6 z))) (fun tail => Or.elim tail (fun z => (False.elim (f8 z))) (fun tail => (fun z => z) tail)))))
              have f14 : ¬p 14 := Or.elim c64 (fun z => (False.elim (z t1))) (fun tail => Or.elim tail (fun z => (False.elim (z t12))) (fun tail => Or.elim tail (fun z => (False.elim (z t13))) (fun tail => (fun z => z) tail)))
              have t3 : p 3 := Or.elim c5 (fun z => (False.elim (f0 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f4 z))) (fun tail => Or.elim tail (fun z => (False.elim (f7 z))) (fun tail => Or.elim tail (fun z => (False.elim (f8 z))) (fun tail => (fun z => (False.elim (f14 z))) tail)))))
              exact Or.elim c77 (fun z => ((z t3))) (fun tail => Or.elim tail (fun z => ((z t5))) (fun tail => (fun z => ((z t13))) tail))
            · have f12 := t12
              have t3 : p 3 := Or.elim c3 (fun z => (False.elim (f0 z))) (fun tail => Or.elim tail (fun z => (False.elim (f2 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f6 z))) (fun tail => Or.elim tail (fun z => (False.elim (f7 z))) (fun tail => (fun z => (False.elim (f12 z))) tail)))))
              by_cases t8 : p 8
              ·
                have f10 : ¬p 10 := Or.elim c57 (fun z => (False.elim (z t1))) (fun tail => Or.elim tail (fun z => (False.elim (z t3))) (fun tail => Or.elim tail (fun z => (False.elim (z t8))) (fun tail => (fun z => z) tail)))
                have f9 : ¬p 9 := Or.elim c103 (fun z => (False.elim (z t3))) (fun tail => Or.elim tail (fun z => (False.elim (z t8))) (fun tail => (fun z => z) tail))
                have t5 : p 5 := Or.elim c10 (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f6 z))) (fun tail => Or.elim tail (fun z => (False.elim (f7 z))) (fun tail => Or.elim tail (fun z => (False.elim (f9 z))) (fun tail => Or.elim tail (fun z => (False.elim (f10 z))) (fun tail => (fun z => (False.elim (f12 z))) tail)))))
                have t13 : p 13 := Or.elim c18 (fun z => (False.elim (f2 z))) (fun tail => Or.elim tail (fun z => (False.elim (f6 z))) (fun tail => Or.elim tail (fun z => (False.elim (f9 z))) (fun tail => Or.elim tail (fun z => (False.elim (f12 z))) (fun tail => (fun z => z) tail))))
                exact Or.elim c77 (fun z => ((z t3))) (fun tail => Or.elim tail (fun z => ((z t5))) (fun tail => (fun z => ((z t13))) tail))
              · have f8 := t8
                have t5 : p 5 := Or.elim c16 (fun z => (False.elim (f0 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f6 z))) (fun tail => Or.elim tail (fun z => (False.elim (f7 z))) (fun tail => (fun z => (False.elim (f8 z))) tail))))
                have f13 : ¬p 13 := Or.elim c77 (fun z => (False.elim (z t3))) (fun tail => Or.elim tail (fun z => (False.elim (z t5))) (fun tail => (fun z => z) tail))
                have t4 : p 4 := Or.elim c4 (fun z => (False.elim (f0 z))) (fun tail => Or.elim tail (fun z => (False.elim (f2 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f6 z))) (fun tail => Or.elim tail (fun z => (False.elim (f8 z))) (fun tail => (fun z => (False.elim (f13 z))) tail)))))
                have t14 : p 14 := Or.elim c13 (fun z => (False.elim (f6 z))) (fun tail => Or.elim tail (fun z => (False.elim (f7 z))) (fun tail => Or.elim tail (fun z => (False.elim (f8 z))) (fun tail => Or.elim tail (fun z => (False.elim (f12 z))) (fun tail => Or.elim tail (fun z => (False.elim (f13 z))) (fun tail => (fun z => z) tail)))))
                exact Or.elim c75 (fun z => ((z t3))) (fun tail => Or.elim tail (fun z => ((z t4))) (fun tail => Or.elim tail (fun z => ((z t5))) (fun tail => (fun z => ((z t14))) tail)))
    · have f1 := t1
      by_cases t5 : p 5
      ·
        by_cases t2 : p 2
        ·
          have f14 : ¬p 14 := Or.elim c69 (fun z => (False.elim (z t2))) (fun tail => Or.elim tail (fun z => (False.elim (z t5))) (fun tail => (fun z => z) tail))
          by_cases t3 : p 3
          ·
            have f12 : ¬p 12 := Or.elim c65 (fun z => (False.elim (z t2))) (fun tail => Or.elim tail (fun z => (False.elim (z t3))) (fun tail => Or.elim tail (fun z => (False.elim (z t5))) (fun tail => (fun z => z) tail)))
            have f13 : ¬p 13 := Or.elim c77 (fun z => (False.elim (z t3))) (fun tail => Or.elim tail (fun z => (False.elim (z t5))) (fun tail => (fun z => z) tail))
            by_cases t8 : p 8
            ·
              have f11 : ¬p 11 := Or.elim c68 (fun z => (False.elim (z t2))) (fun tail => Or.elim tail (fun z => (False.elim (z t5))) (fun tail => Or.elim tail (fun z => (False.elim (z t8))) (fun tail => (fun z => z) tail)))
              have f10 : ¬p 10 := Or.elim c91 (fun z => (False.elim (z t2))) (fun tail => Or.elim tail (fun z => (False.elim (z t8))) (fun tail => (fun z => z) tail))
              have t9 : p 9 := Or.elim c14 (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f10 z))) (fun tail => Or.elim tail (fun z => (False.elim (f11 z))) (fun tail => Or.elim tail (fun z => (False.elim (f12 z))) (fun tail => Or.elim tail (fun z => (False.elim (f13 z))) (fun tail => (fun z => (False.elim (f14 z))) tail)))))
              exact Or.elim c103 (fun z => ((z t3))) (fun tail => Or.elim tail (fun z => ((z t8))) (fun tail => (fun z => ((z t9))) tail))
            · have f8 := t8
              by_cases t6 : p 6
              ·
                have f9 : ¬p 9 := Or.elim c70 (fun z => (False.elim (z t3))) (fun tail => Or.elim tail (fun z => (False.elim (z t5))) (fun tail => Or.elim tail (fun z => (False.elim (z t6))) (fun tail => (fun z => z) tail)))
                have f11 : ¬p 11 := Or.elim c95 (fun z => (False.elim (z t3))) (fun tail => Or.elim tail (fun z => (False.elim (z t6))) (fun tail => (fun z => z) tail))
                have t10 : p 10 := Or.elim c14 (fun z => (False.elim (f9 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f11 z))) (fun tail => Or.elim tail (fun z => (False.elim (f12 z))) (fun tail => Or.elim tail (fun z => (False.elim (f13 z))) (fun tail => (fun z => (False.elim (f14 z))) tail)))))
                have t4 : p 4 := Or.elim c20 (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f8 z))) (fun tail => Or.elim tail (fun z => (False.elim (f11 z))) (fun tail => Or.elim tail (fun z => (False.elim (f13 z))) (fun tail => (fun z => (False.elim (f14 z))) tail))))
                exact Or.elim c99 (fun z => ((z t4))) (fun tail => Or.elim tail (fun z => ((z t6))) (fun tail => (fun z => ((z t10))) tail))
              · have f6 := t6
                have t7 : p 7 := Or.elim c13 (fun z => (False.elim (f6 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f8 z))) (fun tail => Or.elim tail (fun z => (False.elim (f12 z))) (fun tail => Or.elim tail (fun z => (False.elim (f13 z))) (fun tail => (fun z => (False.elim (f14 z))) tail)))))
                have f10 : ¬p 10 := Or.elim c66 (fun z => (False.elim (z t2))) (fun tail => Or.elim tail (fun z => (False.elim (z t5))) (fun tail => Or.elim tail (fun z => (False.elim (z t7))) (fun tail => (fun z => z) tail)))
                have f11 : ¬p 11 := Or.elim c89 (fun z => (False.elim (z t2))) (fun tail => Or.elim tail (fun z => (False.elim (z t7))) (fun tail => (fun z => z) tail))
                have t9 : p 9 := Or.elim c14 (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f10 z))) (fun tail => Or.elim tail (fun z => (False.elim (f11 z))) (fun tail => Or.elim tail (fun z => (False.elim (f12 z))) (fun tail => Or.elim tail (fun z => (False.elim (f13 z))) (fun tail => (fun z => (False.elim (f14 z))) tail)))))
                have t4 : p 4 := Or.elim c20 (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f8 z))) (fun tail => Or.elim tail (fun z => (False.elim (f11 z))) (fun tail => Or.elim tail (fun z => (False.elim (f13 z))) (fun tail => (fun z => (False.elim (f14 z))) tail))))
                exact Or.elim c105 (fun z => ((z t4))) (fun tail => Or.elim tail (fun z => ((z t7))) (fun tail => (fun z => ((z t9))) tail))
          · have f3 := t3
            by_cases t4 : p 4
            ·
              have f13 : ¬p 13 := Or.elim c67 (fun z => (False.elim (z t2))) (fun tail => Or.elim tail (fun z => (False.elim (z t4))) (fun tail => Or.elim tail (fun z => (False.elim (z t5))) (fun tail => (fun z => z) tail)))
              have f12 : ¬p 12 := Or.elim c81 (fun z => (False.elim (z t4))) (fun tail => Or.elim tail (fun z => (False.elim (z t5))) (fun tail => (fun z => z) tail))
              by_cases t7 : p 7
              ·
                have f10 : ¬p 10 := Or.elim c66 (fun z => (False.elim (z t2))) (fun tail => Or.elim tail (fun z => (False.elim (z t5))) (fun tail => Or.elim tail (fun z => (False.elim (z t7))) (fun tail => (fun z => z) tail)))
                have f11 : ¬p 11 := Or.elim c89 (fun z => (False.elim (z t2))) (fun tail => Or.elim tail (fun z => (False.elim (z t7))) (fun tail => (fun z => z) tail))
                have t9 : p 9 := Or.elim c14 (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f10 z))) (fun tail => Or.elim tail (fun z => (False.elim (f11 z))) (fun tail => Or.elim tail (fun z => (False.elim (f12 z))) (fun tail => Or.elim tail (fun z => (False.elim (f13 z))) (fun tail => (fun z => (False.elim (f14 z))) tail)))))
                exact Or.elim c105 (fun z => ((z t4))) (fun tail => Or.elim tail (fun z => ((z t7))) (fun tail => (fun z => ((z t9))) tail))
              · have f7 := t7
                have t10 : p 10 := Or.elim c19 (fun z => (False.elim (f3 z))) (fun tail => Or.elim tail (fun z => (False.elim (f7 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f12 z))) (fun tail => (fun z => (False.elim (f14 z))) tail))))
                have f8 : ¬p 8 := Or.elim c91 (fun z => (False.elim (z t2))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (z t10))) tail))
                have t6 : p 6 := Or.elim c13 (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f7 z))) (fun tail => Or.elim tail (fun z => (False.elim (f8 z))) (fun tail => Or.elim tail (fun z => (False.elim (f12 z))) (fun tail => Or.elim tail (fun z => (False.elim (f13 z))) (fun tail => (fun z => (False.elim (f14 z))) tail)))))
                exact Or.elim c99 (fun z => ((z t4))) (fun tail => Or.elim tail (fun z => ((z t6))) (fun tail => (fun z => ((z t10))) tail))
            · have f4 := t4
              by_cases t7 : p 7
              ·
                have f10 : ¬p 10 := Or.elim c66 (fun z => (False.elim (z t2))) (fun tail => Or.elim tail (fun z => (False.elim (z t5))) (fun tail => Or.elim tail (fun z => (False.elim (z t7))) (fun tail => (fun z => z) tail)))
                have t11 : p 11 := Or.elim c8 (fun z => (False.elim (f1 z))) (fun tail => Or.elim tail (fun z => (False.elim (f3 z))) (fun tail => Or.elim tail (fun z => (False.elim (f4 z))) (fun tail => Or.elim tail (fun z => (False.elim (f10 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (f14 z))) tail)))))
                exact Or.elim c89 (fun z => ((z t2))) (fun tail => Or.elim tail (fun z => ((z t7))) (fun tail => (fun z => ((z t11))) tail))
              · have f7 := t7
                have t8 : p 8 := Or.elim c5 (fun z => (False.elim (f0 z))) (fun tail => Or.elim tail (fun z => (False.elim (f3 z))) (fun tail => Or.elim tail (fun z => (False.elim (f4 z))) (fun tail => Or.elim tail (fun z => (False.elim (f7 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (f14 z))) tail)))))
                have f11 : ¬p 11 := Or.elim c68 (fun z => (False.elim (z t2))) (fun tail => Or.elim tail (fun z => (False.elim (z t5))) (fun tail => Or.elim tail (fun z => (False.elim (z t8))) (fun tail => (fun z => z) tail)))
                have t10 : p 10 := Or.elim c8 (fun z => (False.elim (f1 z))) (fun tail => Or.elim tail (fun z => (False.elim (f3 z))) (fun tail => Or.elim tail (fun z => (False.elim (f4 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f11 z))) (fun tail => (fun z => (False.elim (f14 z))) tail)))))
                exact Or.elim c91 (fun z => ((z t2))) (fun tail => Or.elim tail (fun z => ((z t8))) (fun tail => (fun z => ((z t10))) tail))
        · have f2 := t2
          by_cases t3 : p 3
          ·
            have f13 : ¬p 13 := Or.elim c77 (fun z => (False.elim (z t3))) (fun tail => Or.elim tail (fun z => (False.elim (z t5))) (fun tail => (fun z => z) tail))
            by_cases t4 : p 4
            ·
              have f14 : ¬p 14 := Or.elim c75 (fun z => (False.elim (z t3))) (fun tail => Or.elim tail (fun z => (False.elim (z t4))) (fun tail => Or.elim tail (fun z => (False.elim (z t5))) (fun tail => (fun z => z) tail)))
              have f12 : ¬p 12 := Or.elim c81 (fun z => (False.elim (z t4))) (fun tail => Or.elim tail (fun z => (False.elim (z t5))) (fun tail => (fun z => z) tail))
              by_cases t6 : p 6
              ·
                have f9 : ¬p 9 := Or.elim c70 (fun z => (False.elim (z t3))) (fun tail => Or.elim tail (fun z => (False.elim (z t5))) (fun tail => Or.elim tail (fun z => (False.elim (z t6))) (fun tail => (fun z => z) tail)))
                have f11 : ¬p 11 := Or.elim c95 (fun z => (False.elim (z t3))) (fun tail => Or.elim tail (fun z => (False.elim (z t6))) (fun tail => (fun z => z) tail))
                have t10 : p 10 := Or.elim c14 (fun z => (False.elim (f9 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f11 z))) (fun tail => Or.elim tail (fun z => (False.elim (f12 z))) (fun tail => Or.elim tail (fun z => (False.elim (f13 z))) (fun tail => (fun z => (False.elim (f14 z))) tail)))))
                exact Or.elim c99 (fun z => ((z t4))) (fun tail => Or.elim tail (fun z => ((z t6))) (fun tail => (fun z => ((z t10))) tail))
              · have f6 := t6
                have t9 : p 9 := Or.elim c18 (fun z => (False.elim (f2 z))) (fun tail => Or.elim tail (fun z => (False.elim (f6 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f12 z))) (fun tail => (fun z => (False.elim (f13 z))) tail))))
                have f8 : ¬p 8 := Or.elim c103 (fun z => (False.elim (z t3))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (z t9))) tail))
                have t7 : p 7 := Or.elim c13 (fun z => (False.elim (f6 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f8 z))) (fun tail => Or.elim tail (fun z => (False.elim (f12 z))) (fun tail => Or.elim tail (fun z => (False.elim (f13 z))) (fun tail => (fun z => (False.elim (f14 z))) tail)))))
                exact Or.elim c105 (fun z => ((z t4))) (fun tail => Or.elim tail (fun z => ((z t7))) (fun tail => (fun z => ((z t9))) tail))
            · have f4 := t4
              by_cases t6 : p 6
              ·
                have f9 : ¬p 9 := Or.elim c70 (fun z => (False.elim (z t3))) (fun tail => Or.elim tail (fun z => (False.elim (z t5))) (fun tail => Or.elim tail (fun z => (False.elim (z t6))) (fun tail => (fun z => z) tail)))
                have t11 : p 11 := Or.elim c7 (fun z => (False.elim (f1 z))) (fun tail => Or.elim tail (fun z => (False.elim (f2 z))) (fun tail => Or.elim tail (fun z => (False.elim (f4 z))) (fun tail => Or.elim tail (fun z => (False.elim (f9 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (f13 z))) tail)))))
                exact Or.elim c95 (fun z => ((z t3))) (fun tail => Or.elim tail (fun z => ((z t6))) (fun tail => (fun z => ((z t11))) tail))
              · have f6 := t6
                have t8 : p 8 := Or.elim c4 (fun z => (False.elim (f0 z))) (fun tail => Or.elim tail (fun z => (False.elim (f2 z))) (fun tail => Or.elim tail (fun z => (False.elim (f4 z))) (fun tail => Or.elim tail (fun z => (False.elim (f6 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (f13 z))) tail)))))
                have f11 : ¬p 11 := Or.elim c76 (fun z => (False.elim (z t3))) (fun tail => Or.elim tail (fun z => (False.elim (z t5))) (fun tail => Or.elim tail (fun z => (False.elim (z t8))) (fun tail => (fun z => z) tail)))
                have t9 : p 9 := Or.elim c7 (fun z => (False.elim (f1 z))) (fun tail => Or.elim tail (fun z => (False.elim (f2 z))) (fun tail => Or.elim tail (fun z => (False.elim (f4 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f11 z))) (fun tail => (fun z => (False.elim (f13 z))) tail)))))
                exact Or.elim c103 (fun z => ((z t3))) (fun tail => Or.elim tail (fun z => ((z t8))) (fun tail => (fun z => ((z t9))) tail))
          · have f3 := t3
            have t4 : p 4 := Or.elim c15 (fun z => (False.elim (f0 z))) (fun tail => Or.elim tail (fun z => (False.elim (f1 z))) (fun tail => Or.elim tail (fun z => (False.elim (f2 z))) (fun tail => Or.elim tail (fun z => (False.elim (f3 z))) (fun tail => (fun z => z) tail))))
            have f12 : ¬p 12 := Or.elim c81 (fun z => (False.elim (z t4))) (fun tail => Or.elim tail (fun z => (False.elim (z t5))) (fun tail => (fun z => z) tail))
            by_cases t6 : p 6
            ·
              have f9 : ¬p 9 := Or.elim c72 (fun z => (False.elim (z t4))) (fun tail => Or.elim tail (fun z => (False.elim (z t5))) (fun tail => Or.elim tail (fun z => (False.elim (z t6))) (fun tail => (fun z => z) tail)))
              have t10 : p 10 := Or.elim c6 (fun z => (False.elim (f1 z))) (fun tail => Or.elim tail (fun z => (False.elim (f2 z))) (fun tail => Or.elim tail (fun z => (False.elim (f3 z))) (fun tail => Or.elim tail (fun z => (False.elim (f9 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (f12 z))) tail)))))
              exact Or.elim c99 (fun z => ((z t4))) (fun tail => Or.elim tail (fun z => ((z t6))) (fun tail => (fun z => ((z t10))) tail))
            · have f6 := t6
              have t7 : p 7 := Or.elim c3 (fun z => (False.elim (f0 z))) (fun tail => Or.elim tail (fun z => (False.elim (f2 z))) (fun tail => Or.elim tail (fun z => (False.elim (f3 z))) (fun tail => Or.elim tail (fun z => (False.elim (f6 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (f12 z))) tail)))))
              have f10 : ¬p 10 := Or.elim c78 (fun z => (False.elim (z t4))) (fun tail => Or.elim tail (fun z => (False.elim (z t5))) (fun tail => Or.elim tail (fun z => (False.elim (z t7))) (fun tail => (fun z => z) tail)))
              have t9 : p 9 := Or.elim c6 (fun z => (False.elim (f1 z))) (fun tail => Or.elim tail (fun z => (False.elim (f2 z))) (fun tail => Or.elim tail (fun z => (False.elim (f3 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f10 z))) (fun tail => (fun z => (False.elim (f12 z))) tail)))))
              exact Or.elim c105 (fun z => ((z t4))) (fun tail => Or.elim tail (fun z => ((z t7))) (fun tail => (fun z => ((z t9))) tail))
      · have f5 := t5
        by_cases t2 : p 2
        ·
          by_cases t7 : p 7
          ·
            have f11 : ¬p 11 := Or.elim c89 (fun z => (False.elim (z t2))) (fun tail => Or.elim tail (fun z => (False.elim (z t7))) (fun tail => (fun z => z) tail))
            by_cases t4 : p 4
            ·
              have f13 : ¬p 13 := Or.elim c87 (fun z => (False.elim (z t2))) (fun tail => Or.elim tail (fun z => (False.elim (z t4))) (fun tail => Or.elim tail (fun z => (False.elim (z t7))) (fun tail => (fun z => z) tail)))
              have f9 : ¬p 9 := Or.elim c105 (fun z => (False.elim (z t4))) (fun tail => Or.elim tail (fun z => (False.elim (z t7))) (fun tail => (fun z => z) tail))
              have t10 : p 10 := Or.elim c17 (fun z => (False.elim (f1 z))) (fun tail => Or.elim tail (fun z => (False.elim (f5 z))) (fun tail => Or.elim tail (fun z => (False.elim (f9 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (f11 z))) tail))))
              have f8 : ¬p 8 := Or.elim c91 (fun z => (False.elim (z t2))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (z t10))) tail))
              have t6 : p 6 := Or.elim c11 (fun z => (False.elim (f5 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f8 z))) (fun tail => Or.elim tail (fun z => (False.elim (f9 z))) (fun tail => Or.elim tail (fun z => (False.elim (f11 z))) (fun tail => (fun z => (False.elim (f13 z))) tail)))))
              exact Or.elim c99 (fun z => ((z t4))) (fun tail => Or.elim tail (fun z => ((z t6))) (fun tail => (fun z => ((z t10))) tail))
            · have f4 := t4
              have t8 : p 8 := Or.elim c2 (fun z => (False.elim (f0 z))) (fun tail => Or.elim tail (fun z => (False.elim (f1 z))) (fun tail => Or.elim tail (fun z => (False.elim (f4 z))) (fun tail => Or.elim tail (fun z => (False.elim (f5 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (f11 z))) tail)))))
              have f14 : ¬p 14 := Or.elim c88 (fun z => (False.elim (z t2))) (fun tail => Or.elim tail (fun z => (False.elim (z t7))) (fun tail => Or.elim tail (fun z => (False.elim (z t8))) (fun tail => (fun z => z) tail)))
              have f10 : ¬p 10 := Or.elim c91 (fun z => (False.elim (z t2))) (fun tail => Or.elim tail (fun z => (False.elim (z t8))) (fun tail => (fun z => z) tail))
              have t3 : p 3 := Or.elim c8 (fun z => (False.elim (f1 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f4 z))) (fun tail => Or.elim tail (fun z => (False.elim (f10 z))) (fun tail => Or.elim tail (fun z => (False.elim (f11 z))) (fun tail => (fun z => (False.elim (f14 z))) tail)))))
              have t9 : p 9 := Or.elim c17 (fun z => (False.elim (f1 z))) (fun tail => Or.elim tail (fun z => (False.elim (f5 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f10 z))) (fun tail => (fun z => (False.elim (f11 z))) tail))))
              exact Or.elim c103 (fun z => ((z t3))) (fun tail => Or.elim tail (fun z => ((z t8))) (fun tail => (fun z => ((z t9))) tail))
          · have f7 := t7
            by_cases t10 : p 10
            ·
              have f8 : ¬p 8 := Or.elim c91 (fun z => (False.elim (z t2))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (z t10))) tail))
              have t6 : p 6 := Or.elim c16 (fun z => (False.elim (f0 z))) (fun tail => Or.elim tail (fun z => (False.elim (f5 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f7 z))) (fun tail => (fun z => (False.elim (f8 z))) tail))))
              have f4 : ¬p 4 := Or.elim c99 (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (z t6))) (fun tail => (fun z => (False.elim (z t10))) tail))
              have t11 : p 11 := Or.elim c2 (fun z => (False.elim (f0 z))) (fun tail => Or.elim tail (fun z => (False.elim (f1 z))) (fun tail => Or.elim tail (fun z => (False.elim (f4 z))) (fun tail => Or.elim tail (fun z => (False.elim (f5 z))) (fun tail => Or.elim tail (fun z => (False.elim (f8 z))) (fun tail => (fun z => z) tail)))))
              have f14 : ¬p 14 := Or.elim c92 (fun z => (False.elim (z t2))) (fun tail => Or.elim tail (fun z => (False.elim (z t10))) (fun tail => Or.elim tail (fun z => (False.elim (z t11))) (fun tail => (fun z => z) tail)))
              have t3 : p 3 := Or.elim c5 (fun z => (False.elim (f0 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f4 z))) (fun tail => Or.elim tail (fun z => (False.elim (f7 z))) (fun tail => Or.elim tail (fun z => (False.elim (f8 z))) (fun tail => (fun z => (False.elim (f14 z))) tail)))))
              exact Or.elim c95 (fun z => ((z t3))) (fun tail => Or.elim tail (fun z => ((z t6))) (fun tail => (fun z => ((z t11))) tail))
            · have f10 := t10
              have t3 : p 3 := Or.elim c1 (fun z => (False.elim (f0 z))) (fun tail => Or.elim tail (fun z => (False.elim (f1 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f5 z))) (fun tail => Or.elim tail (fun z => (False.elim (f7 z))) (fun tail => (fun z => (False.elim (f10 z))) tail)))))
              by_cases t8 : p 8
              ·
                have f12 : ¬p 12 := Or.elim c85 (fun z => (False.elim (z t2))) (fun tail => Or.elim tail (fun z => (False.elim (z t3))) (fun tail => Or.elim tail (fun z => (False.elim (z t8))) (fun tail => (fun z => z) tail)))
                have f9 : ¬p 9 := Or.elim c103 (fun z => (False.elim (z t3))) (fun tail => Or.elim tail (fun z => (False.elim (z t8))) (fun tail => (fun z => z) tail))
                have t6 : p 6 := Or.elim c10 (fun z => (False.elim (f5 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f7 z))) (fun tail => Or.elim tail (fun z => (False.elim (f9 z))) (fun tail => Or.elim tail (fun z => (False.elim (f10 z))) (fun tail => (fun z => (False.elim (f12 z))) tail)))))
                have t11 : p 11 := Or.elim c17 (fun z => (False.elim (f1 z))) (fun tail => Or.elim tail (fun z => (False.elim (f5 z))) (fun tail => Or.elim tail (fun z => (False.elim (f9 z))) (fun tail => Or.elim tail (fun z => (False.elim (f10 z))) (fun tail => (fun z => z) tail))))
                exact Or.elim c95 (fun z => ((z t3))) (fun tail => Or.elim tail (fun z => ((z t6))) (fun tail => (fun z => ((z t11))) tail))
              · have f8 := t8
                have t6 : p 6 := Or.elim c16 (fun z => (False.elim (f0 z))) (fun tail => Or.elim tail (fun z => (False.elim (f5 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f7 z))) (fun tail => (fun z => (False.elim (f8 z))) tail))))
                have f11 : ¬p 11 := Or.elim c95 (fun z => (False.elim (z t3))) (fun tail => Or.elim tail (fun z => (False.elim (z t6))) (fun tail => (fun z => z) tail))
                have t4 : p 4 := Or.elim c2 (fun z => (False.elim (f0 z))) (fun tail => Or.elim tail (fun z => (False.elim (f1 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f5 z))) (fun tail => Or.elim tail (fun z => (False.elim (f8 z))) (fun tail => (fun z => (False.elim (f11 z))) tail)))))
                have t14 : p 14 := Or.elim c12 (fun z => (False.elim (f5 z))) (fun tail => Or.elim tail (fun z => (False.elim (f7 z))) (fun tail => Or.elim tail (fun z => (False.elim (f8 z))) (fun tail => Or.elim tail (fun z => (False.elim (f10 z))) (fun tail => Or.elim tail (fun z => (False.elim (f11 z))) (fun tail => (fun z => z) tail)))))
                exact Or.elim c93 (fun z => ((z t3))) (fun tail => Or.elim tail (fun z => ((z t4))) (fun tail => Or.elim tail (fun z => ((z t6))) (fun tail => (fun z => ((z t14))) tail)))
        · have f2 := t2
          by_cases t6 : p 6
          ·
            by_cases t3 : p 3
            ·
              have f11 : ¬p 11 := Or.elim c95 (fun z => (False.elim (z t3))) (fun tail => Or.elim tail (fun z => (False.elim (z t6))) (fun tail => (fun z => z) tail))
              by_cases t4 : p 4
              ·
                have f14 : ¬p 14 := Or.elim c93 (fun z => (False.elim (z t3))) (fun tail => Or.elim tail (fun z => (False.elim (z t4))) (fun tail => Or.elim tail (fun z => (False.elim (z t6))) (fun tail => (fun z => z) tail)))
                have f10 : ¬p 10 := Or.elim c99 (fun z => (False.elim (z t4))) (fun tail => Or.elim tail (fun z => (False.elim (z t6))) (fun tail => (fun z => z) tail))
                have t9 : p 9 := Or.elim c17 (fun z => (False.elim (f1 z))) (fun tail => Or.elim tail (fun z => (False.elim (f5 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f10 z))) (fun tail => (fun z => (False.elim (f11 z))) tail))))
                have f8 : ¬p 8 := Or.elim c103 (fun z => (False.elim (z t3))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (z t9))) tail))
                have t7 : p 7 := Or.elim c12 (fun z => (False.elim (f5 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f8 z))) (fun tail => Or.elim tail (fun z => (False.elim (f10 z))) (fun tail => Or.elim tail (fun z => (False.elim (f11 z))) (fun tail => (fun z => (False.elim (f14 z))) tail)))))
                exact Or.elim c105 (fun z => ((z t4))) (fun tail => Or.elim tail (fun z => ((z t7))) (fun tail => (fun z => ((z t9))) tail))
              · have f4 := t4
                have t8 : p 8 := Or.elim c2 (fun z => (False.elim (f0 z))) (fun tail => Or.elim tail (fun z => (False.elim (f1 z))) (fun tail => Or.elim tail (fun z => (False.elim (f4 z))) (fun tail => Or.elim tail (fun z => (False.elim (f5 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (f11 z))) tail)))))
                have f13 : ¬p 13 := Or.elim c94 (fun z => (False.elim (z t3))) (fun tail => Or.elim tail (fun z => (False.elim (z t6))) (fun tail => Or.elim tail (fun z => (False.elim (z t8))) (fun tail => (fun z => z) tail)))
                have t9 : p 9 := Or.elim c7 (fun z => (False.elim (f1 z))) (fun tail => Or.elim tail (fun z => (False.elim (f2 z))) (fun tail => Or.elim tail (fun z => (False.elim (f4 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f11 z))) (fun tail => (fun z => (False.elim (f13 z))) tail)))))
                exact Or.elim c103 (fun z => ((z t3))) (fun tail => Or.elim tail (fun z => ((z t8))) (fun tail => (fun z => ((z t9))) tail))
            · have f3 := t3
              have t4 : p 4 := Or.elim c15 (fun z => (False.elim (f0 z))) (fun tail => Or.elim tail (fun z => (False.elim (f1 z))) (fun tail => Or.elim tail (fun z => (False.elim (f2 z))) (fun tail => Or.elim tail (fun z => (False.elim (f3 z))) (fun tail => (fun z => z) tail))))
              have f10 : ¬p 10 := Or.elim c99 (fun z => (False.elim (z t4))) (fun tail => Or.elim tail (fun z => (False.elim (z t6))) (fun tail => (fun z => z) tail))
              have t7 : p 7 := Or.elim c1 (fun z => (False.elim (f0 z))) (fun tail => Or.elim tail (fun z => (False.elim (f1 z))) (fun tail => Or.elim tail (fun z => (False.elim (f3 z))) (fun tail => Or.elim tail (fun z => (False.elim (f5 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (f10 z))) tail)))))
              have f12 : ¬p 12 := Or.elim c96 (fun z => (False.elim (z t4))) (fun tail => Or.elim tail (fun z => (False.elim (z t6))) (fun tail => Or.elim tail (fun z => (False.elim (z t7))) (fun tail => (fun z => z) tail)))
              have t9 : p 9 := Or.elim c6 (fun z => (False.elim (f1 z))) (fun tail => Or.elim tail (fun z => (False.elim (f2 z))) (fun tail => Or.elim tail (fun z => (False.elim (f3 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f10 z))) (fun tail => (fun z => (False.elim (f12 z))) tail)))))
              exact Or.elim c105 (fun z => ((z t4))) (fun tail => Or.elim tail (fun z => ((z t7))) (fun tail => (fun z => ((z t9))) tail))
          · have f6 := t6
            have t9 : p 9 := Or.elim c0 (fun z => (False.elim (f0 z))) (fun tail => Or.elim tail (fun z => (False.elim (f1 z))) (fun tail => Or.elim tail (fun z => (False.elim (f2 z))) (fun tail => Or.elim tail (fun z => (False.elim (f5 z))) (fun tail => Or.elim tail (fun z => (False.elim (f6 z))) (fun tail => (fun z => z) tail)))))
            by_cases t3 : p 3
            ·
              have f8 : ¬p 8 := Or.elim c103 (fun z => (False.elim (z t3))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (z t9))) tail))
              have t7 : p 7 := Or.elim c16 (fun z => (False.elim (f0 z))) (fun tail => Or.elim tail (fun z => (False.elim (f5 z))) (fun tail => Or.elim tail (fun z => (False.elim (f6 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (f8 z))) tail))))
              have f4 : ¬p 4 := Or.elim c105 (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (z t7))) (fun tail => (fun z => (False.elim (z t9))) tail))
              have t11 : p 11 := Or.elim c2 (fun z => (False.elim (f0 z))) (fun tail => Or.elim tail (fun z => (False.elim (f1 z))) (fun tail => Or.elim tail (fun z => (False.elim (f4 z))) (fun tail => Or.elim tail (fun z => (False.elim (f5 z))) (fun tail => Or.elim tail (fun z => (False.elim (f8 z))) (fun tail => (fun z => z) tail)))))
              have t13 : p 13 := Or.elim c4 (fun z => (False.elim (f0 z))) (fun tail => Or.elim tail (fun z => (False.elim (f2 z))) (fun tail => Or.elim tail (fun z => (False.elim (f4 z))) (fun tail => Or.elim tail (fun z => (False.elim (f6 z))) (fun tail => Or.elim tail (fun z => (False.elim (f8 z))) (fun tail => (fun z => z) tail)))))
              exact Or.elim c104 (fun z => ((z t3))) (fun tail => Or.elim tail (fun z => ((z t9))) (fun tail => Or.elim tail (fun z => ((z t11))) (fun tail => (fun z => ((z t13))) tail)))
            · have f3 := t3
              have t4 : p 4 := Or.elim c15 (fun z => (False.elim (f0 z))) (fun tail => Or.elim tail (fun z => (False.elim (f1 z))) (fun tail => Or.elim tail (fun z => (False.elim (f2 z))) (fun tail => Or.elim tail (fun z => (False.elim (f3 z))) (fun tail => (fun z => z) tail))))
              have f7 : ¬p 7 := Or.elim c105 (fun z => (False.elim (z t4))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (z t9))) tail))
              have t10 : p 10 := Or.elim c1 (fun z => (False.elim (f0 z))) (fun tail => Or.elim tail (fun z => (False.elim (f1 z))) (fun tail => Or.elim tail (fun z => (False.elim (f3 z))) (fun tail => Or.elim tail (fun z => (False.elim (f5 z))) (fun tail => Or.elim tail (fun z => (False.elim (f7 z))) (fun tail => (fun z => z) tail)))))
              have t12 : p 12 := Or.elim c3 (fun z => (False.elim (f0 z))) (fun tail => Or.elim tail (fun z => (False.elim (f2 z))) (fun tail => Or.elim tail (fun z => (False.elim (f3 z))) (fun tail => Or.elim tail (fun z => (False.elim (f6 z))) (fun tail => Or.elim tail (fun z => (False.elim (f7 z))) (fun tail => (fun z => z) tail)))))
              exact Or.elim c108 (fun z => ((z t4))) (fun tail => Or.elim tail (fun z => ((z t9))) (fun tail => Or.elim tail (fun z => ((z t10))) (fun tail => (fun z => ((z t12))) tail)))

theorem select (p : E → Prop) (good : ∀ j,∃ i∈groups j,p i) : ∃ j,∀ i∈internal j,p i := by
  classical
  by_contra! blocked
  apply resolve p
  · have h := good 0
    change ∃ i∈({0,1,2,5,6,9} : Finset E),p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := good 1
    change ∃ i∈({0,1,3,5,7,10} : Finset E),p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := good 2
    change ∃ i∈({0,1,4,5,8,11} : Finset E),p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := good 3
    change ∃ i∈({0,2,3,6,7,12} : Finset E),p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := good 4
    change ∃ i∈({0,2,4,6,8,13} : Finset E),p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := good 5
    change ∃ i∈({0,3,4,7,8,14} : Finset E),p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := good 6
    change ∃ i∈({1,2,3,9,10,12} : Finset E),p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := good 7
    change ∃ i∈({1,2,4,9,11,13} : Finset E),p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := good 8
    change ∃ i∈({1,3,4,10,11,14} : Finset E),p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := good 9
    change ∃ i∈({2,3,4,12,13,14} : Finset E),p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := good 10
    change ∃ i∈({5,6,7,9,10,12} : Finset E),p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := good 11
    change ∃ i∈({5,6,8,9,11,13} : Finset E),p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := good 12
    change ∃ i∈({5,7,8,10,11,14} : Finset E),p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := good 13
    change ∃ i∈({6,7,8,12,13,14} : Finset E),p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := good 14
    change ∃ i∈({9,10,11,12,13,14} : Finset E),p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := good 15
    change ∃ i∈({0,1,2,3,4} : Finset E),p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := good 16
    change ∃ i∈({0,5,6,7,8} : Finset E),p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := good 17
    change ∃ i∈({1,5,9,10,11} : Finset E),p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := good 18
    change ∃ i∈({2,6,9,12,13} : Finset E),p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := good 19
    change ∃ i∈({3,7,10,12,14} : Finset E),p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := good 20
    change ∃ i∈({4,8,11,13,14} : Finset E),p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 0
    change ∃ i∈({0,1,2,5,6,9} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 1
    change ∃ i∈({0,1,3,5,7,10} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 2
    change ∃ i∈({0,1,5,12} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 3
    change ∃ i∈({0,1,4,5,8,11} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 4
    change ∃ i∈({0,1,5,13} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 5
    change ∃ i∈({0,1,5,14} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 6
    change ∃ i∈({0,2,3,6,7,12} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 7
    change ∃ i∈({0,2,6,10} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 8
    change ∃ i∈({0,2,4,6,8,13} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 9
    change ∃ i∈({0,2,6,11} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 10
    change ∃ i∈({0,2,6,14} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 11
    change ∃ i∈({0,3,7,9} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 12
    change ∃ i∈({0,9,10,12} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 13
    change ∃ i∈({0,4,8,9} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 14
    change ∃ i∈({0,9,11,13} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 15
    change ∃ i∈({0,9,14} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 16
    change ∃ i∈({0,3,4,7,8,14} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 17
    change ∃ i∈({0,3,7,11} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 18
    change ∃ i∈({0,3,7,13} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 19
    change ∃ i∈({0,4,8,10} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 20
    change ∃ i∈({0,10,11,14} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 21
    change ∃ i∈({0,10,13} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 22
    change ∃ i∈({0,4,8,12} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 23
    change ∃ i∈({0,11,12} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 24
    change ∃ i∈({0,12,13,14} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 25
    change ∃ i∈({1,2,3,9,10,12} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 26
    change ∃ i∈({1,2,7,9} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 27
    change ∃ i∈({1,2,4,9,11,13} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 28
    change ∃ i∈({1,2,8,9} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 29
    change ∃ i∈({1,2,9,14} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 30
    change ∃ i∈({1,3,6,10} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 31
    change ∃ i∈({1,6,7,12} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 32
    change ∃ i∈({1,4,6,11} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 33
    change ∃ i∈({1,6,8,13} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 34
    change ∃ i∈({1,6,14} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 35
    change ∃ i∈({1,3,4,10,11,14} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 36
    change ∃ i∈({1,3,8,10} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 37
    change ∃ i∈({1,3,10,13} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 38
    change ∃ i∈({1,4,7,11} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 39
    change ∃ i∈({1,7,8,14} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 40
    change ∃ i∈({1,7,13} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 41
    change ∃ i∈({1,4,11,12} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 42
    change ∃ i∈({1,8,12} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 43
    change ∃ i∈({1,12,13,14} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 44
    change ∃ i∈({2,3,5,12} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 45
    change ∃ i∈({2,5,7,10} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 46
    change ∃ i∈({2,4,5,13} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 47
    change ∃ i∈({2,5,8,11} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 48
    change ∃ i∈({2,5,14} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 49
    change ∃ i∈({3,5,6,9} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 50
    change ∃ i∈({5,6,7,9,10,12} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 51
    change ∃ i∈({4,5,6,9} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 52
    change ∃ i∈({5,6,8,9,11,13} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 53
    change ∃ i∈({5,6,9,14} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 54
    change ∃ i∈({3,4,5,14} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 55
    change ∃ i∈({3,5,8,11} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 56
    change ∃ i∈({3,5,13} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 57
    change ∃ i∈({4,5,7,10} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 58
    change ∃ i∈({5,7,8,10,11,14} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 59
    change ∃ i∈({5,7,10,13} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 60
    change ∃ i∈({4,5,12} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 61
    change ∃ i∈({5,8,11,12} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 62
    change ∃ i∈({5,12,13,14} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 63
    change ∃ i∈({2,3,4,12,13,14} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 64
    change ∃ i∈({2,3,8,12} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 65
    change ∃ i∈({2,3,11,12} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 66
    change ∃ i∈({2,4,7,13} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 67
    change ∃ i∈({2,7,8,14} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 68
    change ∃ i∈({2,7,11} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 69
    change ∃ i∈({2,4,10,13} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 70
    change ∃ i∈({2,8,10} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 71
    change ∃ i∈({2,10,11,14} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 72
    change ∃ i∈({3,4,6,14} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 73
    change ∃ i∈({3,6,8,13} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 74
    change ∃ i∈({3,6,11} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 75
    change ∃ i∈({4,6,7,12} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 76
    change ∃ i∈({6,7,8,12,13,14} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 77
    change ∃ i∈({6,7,11,12} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 78
    change ∃ i∈({4,6,10} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 79
    change ∃ i∈({6,8,10,13} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 80
    change ∃ i∈({6,10,11,14} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 81
    change ∃ i∈({3,4,9,14} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 82
    change ∃ i∈({3,8,9} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 83
    change ∃ i∈({3,9,11,13} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 84
    change ∃ i∈({4,7,9} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 85
    change ∃ i∈({7,8,9,14} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 86
    change ∃ i∈({7,9,11,13} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 87
    change ∃ i∈({4,9,10,12} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 88
    change ∃ i∈({8,9,10,12} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 89
    change ∃ i∈({9,10,11,12,13,14} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h

#print axioms select
end CliqueCert
