import RiseFull
import OrbitCases

/-! Route all accessible sizes on the actual label image. The two
options differ in whether an entire cheap orbit lies in the kernel pair. -/
namespace LongReturns.Window54
open Finset OrbitWindow SaturatedRows SplitWindow
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

def fullPrice (S K L i : ℕ) :=
  if i=0 then S else if i=1 then S+2*L else
    min (K+4*L) (toll K L)+S+(i-2)*K+(i*(i+1)/2-3)*L

def corePrice (S K L i : ℕ) :=
  if i=0 then S else if i=1 then S+K+L else
    toll K L+S+(i*(i+1)/2-3+(i-2))*L

def Nested (M : DFA α Q) (a : α) (r : ℕ) (B : ℕ→ℕ) :=
  ∃ f : ℕ→List α, f 0=[a] ∧
    (∀ i,2*i<r → ∃ z : List α,z.length≤B i ∧ f (i+1)=f i++z) ∧
    ∀ j,j≤(r+1)/2 →
      (univ.image (fun q => M.evalFrom q (f j))).card≤r-j ∧
      (f j).length≤1+∑ i ∈ range j,B i

theorem nested (M : DFA α Q) (a : α) (r : ℕ) (e : Fin r→Q) (c : Q→Fin r)
    (entry : ∀ q,M.step q a=e (c q)) (B : ℕ→ℕ)
    (step : ∀ i,2*i<r → Turn M e (r-i) (B i)) :
    Nested M a r B := by
  classical
  have build (h : ℕ) (hh : h≤(r+1)/2) :
      ∃ f : ℕ→List α,f 0=[a] ∧
        (∀ i,i<h → ∃ z : List α,z.length≤B i ∧ f (i+1)=f i++z) ∧
        ∀ j,j≤h → ∃ X : Finset (Fin r), X.card≤r-j ∧ (∀ q,∃ i∈X,M.evalFrom q (f j)=e i) ∧
          (f j).length≤1+∑ i ∈ range j,B i := by
    induction h with
    | zero =>
      refine ⟨fun _ => [a],rfl,fun _ lt => by omega,?_⟩
      intro j hj
      rw [show j=0 by omega]
      exact ⟨univ,by simp,fun q => ⟨c q,mem_univ _,entry q⟩,by simp⟩
    | succ h ih =>
      obtain ⟨f,f0,pre,good⟩:=ih (by omega)
      obtain ⟨X,xc,lands,len⟩:=good h le_rfl
      have move : ∃ z : List α,∃ Y : Finset (Fin r),z.length≤B h ∧ Y.card≤r-(h+1) ∧
          ∀ q,∃ i∈Y,M.evalFrom q (f h++z)=e i := by
        by_cases eq : X.card=r-h
        · obtain ⟨z,g,zl,act,i,hi,j,hj,ne,hit⟩:=step h (by omega) X eq
          have red : (X.image g).card<X.card := by
            by_contra! bad
            exact ne (injOn_of_card_image_eq (le_antisymm card_image_le bad) hi hj hit)
          refine ⟨z,X.image g,zl,by omega,?_⟩
          intro q
          obtain ⟨t,ht,eff⟩:=lands q
          exact ⟨_,mem_image_of_mem _ ht,by rw [DFA.evalFrom_of_append,eff,act]⟩
        · exact ⟨[],X,by simp,by omega,by simpa using lands⟩
      obtain ⟨z,Y,zl,yc,land⟩:=move
      let g (i : ℕ):=if i≤h then f i else f h++z
      refine ⟨g,by simp [g,f0],?_,?_⟩
      · intro i hi
        by_cases eq : i=h
        · subst i;exact ⟨z,zl,by simp [g]⟩
        simpa only [g,if_pos (show i+1≤h by omega),if_pos (show i≤h by omega)] using pre i (by omega)
      · intro j hj
        by_cases le : j≤h
        · simpa only [g,if_pos le] using good j le
        rw [show j=h+1 by omega,show g (h+1)=f h++z by simp [g]]
        exact ⟨Y,yc,land,by rw [List.length_append,sum_range_succ];omega⟩
  obtain ⟨f,f0,pre,good⟩:=build _ le_rfl
  refine ⟨f,f0,fun i hi => pre i (by omega),?_⟩
  intro j hj
  obtain ⟨X,xc,lands,len⟩:=good j hj
  have sub : univ.image (fun q => M.evalFrom q (f j))⊆X.image e := by
    intro q h
    obtain ⟨t,_,rfl⟩:=mem_image.mp h
    obtain ⟨i,hi,eff⟩:=lands t
    exact mem_image.mpr ⟨i,hi,eff.symm⟩
  exact ⟨(card_le_card sub).trans (card_image_le.trans xc),len⟩

theorem route (M : DFA α Q) (a : α) (r : ℕ) (big : 7≤r) (e : Fin r→Q) (c : Q→Fin r)
    (entry : ∀ q,M.step q a=e (c q))
    (l k : ℕ) (lk : l≤k) (perm : ∀ u : List α,u.length≤k → Function.Injective (ret M e c u))
    (all : Trans M e c k) (chain : Two M e c l k)
    (v : List α) (bad : ¬Function.Injective (ret M e c v)) :
    Nested M a r (fullPrice (v.length+1) (k+1) (l+1)) ∨
    Nested M a r (corePrice (v.length+1) (k+1) (l+1)) := by
  have act (i : Fin r) : M.evalFrom (e i) (v++[a])=e (ret M e c v i) := by
    rw [DFA.evalFrom_of_append];exact entry _
  have init : Turn M e r (v.length+1) := by
    intro X xc
    have eq : X=univ := eq_of_subset_of_card_le (subset_univ _) (by simp [xc])
    have coll : ∃ x y,x≠y ∧ ret M e c v x=ret M e c v y := by
      by_contra! avoid
      exact bad (fun i j h => by by_contra ne; exact avoid i j ne h)
    obtain ⟨x,y,ne,hit⟩:=coll
    exact ⟨_,_,by simp,act,x,by simp [eq],y,by simp [eq],ne,hit⟩
  rcases alternatives M a e c entry (by simp;omega) l k lk perm all chain v bad with good|closed
  · left
    simp only [Fintype.card_fin] at good
    apply nested M a r e c entry
    intro i hi
    by_cases z : i=0
    · simpa [z,fullPrice] using init
    by_cases o : i=1
    · simpa [o,fullPrice,Nat.add_comm] using good.1
    simpa only [fullPrice,if_neg z,if_neg o] using
      repeatFull M a r e c entry l k lk perm all chain _ good.2 i (by omega) hi
  · right
    obtain ⟨x,y,U,xy,hit,pos,sub,st,only⟩:=closed
    obtain ⟨one,two⟩:=turns M a e c entry (by simp;omega) l k lk perm all chain v bad
    simp only [Fintype.card_fin] at one two
    apply nested M a r e c entry
    intro i hi
    by_cases z : i=0
    · simpa [z,corePrice] using init
    by_cases o : i=1
    · simpa [o,corePrice,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using one
    simpa only [corePrice,if_neg z,if_neg o] using
      repeatCore M a r big e c entry l (fun w h => perm w (h.trans lk)) U pos st only _ two
        (v++[a]) (by simp) _ act x y xy hit sub i (by omega) hi

theorem routeFromTable (M : DFA α Q) (hs : M.IsSynchronizing)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (a : α) (r : ℕ) (big : 7≤r) (rank : (univ.image (fun q => M.step q a)).card=r)
    (early : ∀ v : List α,v.length≤(Fintype.card Q-r)/2+3 →
      r≤(univ.image (fun q => M.evalFrom q v)).card) :
    ∃ d K L : ℕ,2*K+L≤Fintype.card Q-r+6 ∧ d+L≤Fintype.card Q-r+3 ∧
      (Nested M a r (fullPrice (d+1) K L) ∨ Nested M a r (corePrice (d+1) K L)) := by
  obtain ⟨e,c,_,_,entry,v,vd,bad,smaller,small⟩:=OrbitWindow.first M hs a r (by omega) rank
  have late : (Fintype.card Q-r)/2+1<v.length := by
    by_contra! h
    have := early (a::(v++[a])) (by simp;omega)
    omega
  obtain ⟨l,k,lk,kd,all,chain,b,w⟩:=jointMenu M reach e c v bad smaller
    (by simpa using vd) (by simpa using late)
  simp only [Fintype.card_fin] at b w
  exact ⟨v.length,k+1,l+1,by omega,by omega,route M a r big e c entry
    l k lk (fun u h => smaller u (h.trans_lt kd)) all chain v bad⟩
#print axioms nested
#print axioms route
#print axioms routeFromTable
end LongReturns.Window54
