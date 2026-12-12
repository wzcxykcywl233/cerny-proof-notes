import FivePointReturns

import RankSixBalance

import MixedStandalone

set_option maxHeartbeats 4000000

set_option maxRecDepth 65536


/- A word certificate on five labelled outputs. A base-eight digit chooses
the singular return, the distinguished cheap permutation, or a listed row. -/
namespace FiveProgram
open WeightedFiveCheck
abbrev J := Fin 5
def readRow (a : List Nat) (i : J) : J := ⟨(a[i.val]!)%5, Nat.mod_lt _ (by decide)⟩
def canonical (i : Nat) : List Nat :=
  (List.range 5).flatMap (fun x => List.replicate ((weights[i]!)[x]!) x)
def cheapRow (i : Nat) : List Nat := (FiveFamilyCover.perms[i]!).map Fin.val
def gate (wi pi : Nat) : List Nat :=
  (cheapRow pi).map (fun x => (canonical wi)[x]!)
def digits : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, code => if code=0 then [] else code%8 :: digits n (code/8)
def price (a : Nat) := if a=1 then 20 else if a=2 then 11 else 14
def pay (ds : List Nat) := (ds.map price).sum
def row (g : List (List Nat)) (s c : List Nat) (a : Nat) :=
  if a=1 then s else if a=2 then c else g[a-3]!
def run (g : List (List Nat)) (s c : List Nat) (x : J) (ds : List Nat) : J :=
  ds.foldl (fun j a => readRow (row g s c a) j) x
def valid (g : List (List Nat)) (s c : List Nat) (code : Nat) : Bool :=
  let ds := digits 20 code
  decide (pay ds ≤ 217) && ds.all (fun a => decide (1≤a ∧ a<g.length+3)) &&
    decide (∀ i : J,run g s c i ds=run g s c 0 ds)

def special (g : List (List Nat)) (wi : Nat) (base : List Nat)
    (exception : List (Nat × List Nat)) : Bool :=
  (List.range 120).all (fun j =>
    let s := gate wi j
    let b := base[j]!
    (decide (2 ∉ digits 20 b) && valid g s [] b) ||
      exception.any (fun v => v.1 == j && (List.range 119).all (fun k =>
          valid g s (cheapRow (k+1)) v.2[k+1]!)))

theorem special_sound (g : List (List Nat)) (wi : Nat) (base : List Nat)
    (exception : List (Nat × List Nat)) (ok : special g wi base exception=true)
    (j c : Nat) (jl : j<120) (cl : c<120) (cp : 0<c) :
    ∃ b,valid g (gate wi j) (cheapRow c) b=true := by
  have hh := List.all_eq_true.mp ok j (List.mem_range.mpr jl)
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hh
  rcases hh with ⟨nc,good⟩|ex
  · refine ⟨base[j]!,?_⟩
    let ds := digits 20 base[j]!
    have eq (a : Nat) (ha : a∈ds) : row g (gate wi j) (cheapRow c) a=row g (gate wi j) [] a := by
      have : a≠2 := fun h => nc (h ▸ ha)
      simp [row,this]
    have runs (v : List Nat) (hv : ∀ a∈v,a∈ds) (i : J) :
        run g (gate wi j) (cheapRow c) i v=run g (gate wi j) [] i v := by
      induction v generalizing i with
      | nil => rfl
      | cons a v ih =>
        simp only [run,List.foldl_cons]
        rw [eq a (hv a (by simp))]
        exact ih (fun b hb => hv b (by simp [hb])) _
    have rr := runs ds (fun _ m => m)
    change (decide (pay ds≤217) && ds.all (fun a => decide (1≤a ∧ a<g.length+3)) &&
      decide (∀ i : J,run g (gate wi j) (cheapRow c) i ds=run g (gate wi j) (cheapRow c) 0 ds))=true
    simp only [rr]
    exact good
  · obtain ⟨v,_,hv⟩ := List.any_eq_true.mp ex
    simp only [Bool.and_eq_true,beq_iff_eq] at hv
    have pos : c-1<119 := by omega
    have v' := List.all_eq_true.mp hv.2 (c-1) (List.mem_range.mpr pos)
    exact ⟨v.2[c]!,by simpa [show c-1+1=c by omega] using v'⟩


def cap (P C F L : Nat) : Prop :=
  ∀ i j k : Nat, 14*i+11*j+20*k≤217 → P*i+C*j+F*k≤L

def rawPrice (P C F a : Nat) := if a=1 then F else if a=2 then C else P

theorem rawRealizes {α Q : Type*} (M : DFA α Q) (e : J → Q)
    (g : List (List Nat)) (s c : List Nat) (P C F L code : Nat) (ok : valid g s c code=true)
    (limits : cap P C F L)
    (available : ∀ a,1≤a → a<g.length+3 → ∃ u : List α,u.length≤rawPrice P C F a ∧
      ∀ i,M.evalFrom (e i) u=e (readRow (row g s c a) i)) :
    ∃ (v : List α) (q : Q),(∀ i,M.evalFrom (e i) v=q) ∧ v.length≤L := by
  let ds := digits 20 code
  change (decide (pay ds≤217) && _ && decide (∀ i : J,run g s c i ds=run g s c 0 ds))=true at ok
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  have emit (v : List Nat) (legal : ∀ a∈v,1≤a ∧ a<g.length+3) :
      ∃ (w : List α) (i j k : Nat), pay v=14*i+11*j+20*k ∧ w.length≤P*i+C*j+F*k ∧
        ∀ x,M.evalFrom (e x) w=e (run g s c x v) := by
    induction v with
    | nil => exact ⟨[],0,0,0,by simp [pay],by simp,by simp [run]⟩
    | cons a more ih =>
      have ha := legal a (by simp)
      obtain ⟨u,ul,act⟩ := available a ha.1 ha.2
      obtain ⟨w,i,j,k,eq,wl,act'⟩ := ih (fun b hb => legal b (by simp [hb]))
      have applyWord (x : J) : M.evalFrom (e x) (u++w) = e (run g s c x (a::more)) := by
        simp [run,DFA.evalFrom_of_append,act,act']
      have bill : pay (a::more)=price a+pay more := by simp [pay]
      by_cases gate : a=1
      · refine ⟨u++w,i,j,k+1,?_,?_,applyWord⟩
        · rw [bill,eq]; simp [price,gate]; omega
        · simp [rawPrice,gate] at ul
          rw [List.length_append,Nat.mul_succ];omega
      by_cases cheap : a=2
      · refine ⟨u++w,i,j+1,k,?_,?_,applyWord⟩
        · rw [bill,eq]; simp [price,cheap]; omega
        · simp [rawPrice,cheap] at ul
          rw [List.length_append,Nat.mul_succ];omega
      refine ⟨u++w,i+1,j,k,?_,?_,applyWord⟩
      · simp [bill,price,gate,cheap,eq];omega
      · simp [rawPrice,gate,cheap] at ul
        rw [List.length_append,Nat.mul_succ];omega
  obtain ⟨w,i,j,k,eq,wl,act⟩ := emit ds (fun a ha => of_decide_eq_true (List.all_eq_true.mp ok.1.2 a ha))
  exact ⟨w,e (run g s c 0 ds),fun x => (act x).trans (congrArg e (ok.2 x)),wl.trans (limits i j k (eq ▸ ok.1.1))⟩

end FiveProgram


/- Combine the existing inverse layers for inexpensive multiplicity vectors
with concrete forward reset words for the remaining rows. -/
namespace FiveProgramTableTools
open WeightedFiveCheck FiveProgram
set_option maxRecDepth 65536
def choices9 := budgets.filter fun p => decide (p.1+p.2≤9)
def three9 (ws : List (List Nat)) (p : Nat × Nat) :=
  winsRank ws[p.1]! 2 &&& winsRank ws[p.2]! 3 &&& winsRank ws[min 5 (9-p.1-p.2)]! 4
def quick (ws : List (List Nat)) := choices9.foldl (fun mask p => mask ||| three9 ws p) 0
def covered (ws : List (List Nat)) (rare : List Nat) :=
  (quick ws ||| pack ((List.range 125).map (fun i => decide (i∈rare))))==fullmask
def Witness (g : List (List Nat)) (wi : Nat) := ∀ pi c : FiveFamilyCover.I,0<c.val →
  ∃ b,valid g (gate wi pi.val) (cheapRow c.val) b=true
def Tables (g : List (List Nat)) := ∃ (levels : List (List Nat)) (rare : List Nat),
  levels.length=5 ∧ (seed::levels).IsChain (fun a b => validStep g a b=true) ∧
  covered (seed::levels) rare=true ∧ ∀ wi∈rare,Witness g wi
theorem one (g : List (List Nat)) (wi : Nat) (base : List Nat) (ex : List (Nat × List Nat))
    (hc : special g wi base ex=true) : Witness g wi := fun pi c cp =>
  special_sound g wi base ex hc pi.val c.val pi.isLt c.isLt cp
theorem choose (ws : List (List Nat)) (rare : List Nat) (w : Fin 125)
    (hc : covered ws rare=true) : w.val∈rare ∨ (quick ws).testBit w.val=true := by
  have eq := beq_iff_eq.mp hc
  have yes := congrArg (fun z : Nat => z.testBit w.val) eq
  have full : fullmask.testBit w.val=true := (Nat.testBit_two_pow_sub_one 125 w.val).trans (decide_eq_true w.isLt)
  rw [full] at yes
  simpa [Nat.testBit_or,packed_bit,w.isLt,or_comm] using yes
theorem counts (ws : List (List Nat)) (wi : Fin 125) (yes : (quick ws).testBit wi.val=true) :
    ∃ i j k : Nat,i+j+k≤9 ∧ i≤5 ∧ j≤5 ∧ k≤5 ∧
      (winsRank ws[i]! 2).testBit wi.val=true ∧ (winsRank ws[j]! 3).testBit wi.val=true ∧
      (winsRank ws[k]! 4).testBit wi.val=true := by
  rcases (bit_union choices9 _ _ _).mp yes with no |⟨⟨i,j⟩,inside,bits⟩
  · simp at no
  · have hm := List.mem_filter.mp inside
    have sizes : i<6 ∧ j<6 := by simpa [budgets] using hm.1
    have sum : i+j≤9 := of_decide_eq_true hm.2
    refine ⟨i,j,min 5 (9-i-j),by omega,by omega,by omega,by omega,?_⟩
    simpa [three9,and_assoc] using bits
end FiveProgramTableTools

/- Reuse all three of the old inverse layers when their sum is at most nine. -/
namespace FiveNormalRows
open WeightedFiveCheck Finset
theorem normal {α Q : Type*} (M : DFA α Q) (e : Fin 5 → Q) (z : List α) (s : Fin 5 → Fin 5)
    (hz : ∀ i,M.evalFrom (e i) z=e (s i)) (hs : ¬Function.Injective s)
    (g : List (List Nat)) (price : Nat)
    (raw : ∀ p∈g, ∃ (π : Equiv.Perm (Fin 5)) (x : List α),
      (∀ i : Fin 5,p[i.val]! = (π i).val) ∧ (∀ i,M.evalFrom (e i) x=e (π i)) ∧ x.length≤price ∧ p.length=5)
    (levels : List (List Nat)) (hlevels : levels.length=5)
    (chain : (seed::levels).IsChain (fun a b => validStep g a b=true))
    (idx : Fin 125) (hdeg : weights[idx.val]! = degreeList s)
    (good9 : (FiveProgramTableTools.quick (seed::levels)).testBit idx.val=true) :
    ∃ (v : List α) (q : Q),(∀ i,M.evalFrom (e i) v=q) ∧ v.length≤9*price+4*z.length := by
  classical
  let wi := idx.val
  have hwi : wi<125 := idx.isLt
  obtain ⟨b₂,b₃,b₄,hb,h₂,h₃,h₄,w₂,w₃,w₄⟩ := FiveProgramTableTools.counts _ idx good9
  let d (k : Nat) := if k=2 then b₂ else if k=3 then b₃ else b₄
  have rt : ∀ (T : Finset (Fin 5)),2≤T.card → T.card<5 →
      ∃ (v : List α) (σ : Fin 5 → Fin 5),v.length≤d T.card*price ∧
        (∀ i,M.evalFrom (e i) v=e (σ i)) ∧
        T.card < (univ.filter (fun i => σ (s i)∈T)).card := by
    intro T hT hl
    obtain ⟨t,hte⟩ := encodable T
    have hsize : subsetSize t.val = T.card := by rw [← size_correct t,hte]
    have cases' : T.card=2 ∨ T.card=3 ∨ T.card=4 := by omega
    have budget : d T.card ≤ levels.length := by
      rcases cases' with h|h|h
      · simpa [d,h,hlevels] using h₂
      · simpa [d,h,hlevels] using h₃
      · simpa [d,h,hlevels] using h₄
    have win : (winsRank (seed :: levels)[d T.card]! T.card).testBit wi = true := by
      rcases cases' with h|h|h
      · simpa [d,h] using w₂
      · simpa [d,h] using w₃
      · simpa [d,h] using w₄
    have bit := rank_sound _ _ _ _ t.isLt hsize win
    have valid (p : List Nat) (hp : p ∈ g) : p.length = 5 := by obtain ⟨_,_,_,_,_,h⟩ := raw p hp; exact h
    obtain ⟨word,hlen,hin,hgood⟩ := chain_sound g valid wi hwi levels chain (d T.card) budget t.val t.isLt bit
    obtain ⟨σ,v,hσ,hv,hcost⟩ := realize_inverse M e g price raw word hin t.val
    refine ⟨v,σ,le_trans hcost (Nat.mul_le_mul_right _ hlen),hv,?_⟩
    let u := word.foldl (fun a p => inv p a) t.val
    have dec (i : Fin 5) : i ∈ decode u ↔ σ i ∈ T := by
      rw [←hte]; simp [decode,u,hσ]
    have ecard : (decode u).card = T.card := by
      have eq : decode u = T.map σ.symm.toEmbedding := by ext i; simp [dec]
      rw [eq,Finset.card_map]
    change good weights[idx.val]! _ = true at hgood
    rw [hdeg] at hgood
    have hu : u < 32 := folded_lt word (fun p hp => valid p (hin p hp)) _ t.isLt
    have ex := (positive_decode s ⟨u,hu⟩).mp hgood
    simpa only [ecard,dec] using ex
  obtain ⟨w,q,hw,wl⟩ := WeightedFive.rank_potential M e z s hz hs (fun k => z.length+d k*price) (by
    intro T lo hi
    obtain ⟨v,σ,vl,move,ex⟩ := rt T lo hi
    refine ⟨z++v,univ.filter (fun i => σ (s i)∈T),by simp;omega,ex,?_⟩
    intro i hi'
    exact ⟨σ (s i),(mem_filter.mp hi').2,by simp [DFA.evalFrom_of_append,hz,move]⟩)
  refine ⟨w,q,hw,?_⟩
  have bound := Nat.mul_le_mul_right price hb
  simp only [Nat.add_mul] at bound
  simp [d] at wl
  omega
end FiveNormalRows


/- Recover an arbitrary singular row of a specified multiplicity vector
by permuting the inputs of the sorted row. -/
namespace FiveProgramLabels
open FiveProgram WeightedFiveCheck
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
theorem canonical_degree (w : Fin 125) : degreeList (readRow (canonical w.val))=weights[w.val]! := by
  revert w
  decide +kernel
theorem cheap_at (c : FiveFamilyCover.I) (i : J) :
    readRow (cheapRow c.val) i=FiveFamilyCover.act c i := by
  revert c i
  decide +kernel
theorem gate_at (wi : Fin 125) (c : FiveFamilyCover.I) (i : J) :
    readRow (gate wi c.val) i=readRow (canonical wi) (FiveFamilyCover.act c i) := by
  have lc : i.val<(cheapRow c.val).length := by
    have five (k : FiveFamilyCover.I) : (cheapRow k.val).length=5 := by revert k;decide
    rw [five];exact i.isLt
  have val' (j : FiveFamilyCover.I) (k : J) : (cheapRow j.val)[k.val]! = (FiveFamilyCover.act j k).val := by
    revert j k;decide
  let f (x : Nat) := (canonical wi)[x]!
  have lm : i.val<((cheapRow c.val).map f).length := by simpa only [List.length_map] using lc
  have vi := val' c i
  rw [getElem!_pos (cheapRow c.val) i.val lc] at vi
  apply Fin.ext
  change (((cheapRow c.val).map f)[i.val]!)%5=(canonical wi)[(FiveFamilyCover.act c i).val]!%5
  rw [getElem!_pos ((cheapRow c.val).map f) i.val lm,List.getElem_map,vi]
theorem describe (s : J→J) (wi : Fin 125) (deg : weights[wi.val]! =degreeList s) :
    ∃ p : FiveFamilyCover.I, ∀ i,s i=readRow (gate wi p.val) i := by
  classical
  let a := readRow (canonical wi.val)
  have dc : degreeList s=degreeList a := deg.symm.trans (canonical_degree wi).symm
  have same (t : J) : degree s t=degree a t := by
    have h := congrArg (fun xs : List Nat => xs[t.val]!) dc
    fin_cases t <;> simpa [degreeList] using h
  have card (t : J) : Fintype.card {i // s i=t}=Fintype.card {i // a i=t} := by
    simpa [degree,Fintype.card_subtype] using same t
  let E (t : J) := Fintype.equivOfCardEq (card t)
  let ρ : Equiv.Perm J := (Equiv.sigmaFiberEquiv s).symm.trans
    ((Equiv.sigmaCongrRight E).trans (Equiv.sigmaFiberEquiv a))
  have eq (i : J) : a (ρ i)=s i := (E (s i) ⟨i,rfl⟩).property
  obtain ⟨p,hp⟩ := FiveFamilyCover.all_perms ρ ρ.injective
  exact ⟨p,fun i => by rw [gate_at,hp];exact (eq i).symm⟩
end FiveProgramLabels


/- Lift the two kinds of five-point certificates to physical input words. -/
namespace FiveProgramRealizeRows
open FiveProgram WeightedFiveCheck

theorem reset {α Q : Type*} (M : DFA α Q) (e : Fin 5 → Q)
    (g : List (List Nat)) (tabs : FiveProgramTableTools.Tables g) (price C F L : Nat)
    (raw : ∀ p∈g, ∃ (π : Equiv.Perm (Fin 5)) (x : List α),
      (∀ i : Fin 5,p[i.val]! = (π i).val) ∧ (∀ i,M.evalFrom (e i) x=e (π i)) ∧ x.length≤price ∧ p.length=5)
    (cheapPerm : Equiv.Perm (Fin 5)) (ne : cheapPerm≠1)
    (cheap : ∃ x : List α,x.length≤C ∧ ∀ i,M.evalFrom (e i) x=e (cheapPerm i))
    (z : List α) (s : Fin 5 → Fin 5) (hz : ∀ i,M.evalFrom (e i) z=e (s i)) (hs : ¬ Function.Injective s)
    (hf : z.length≤F) (limits : FiveProgram.cap price C F L) :
    ∃ (v : List α) (q : Q),(∀ i,M.evalFrom (e i) v=q) ∧ v.length≤L := by
  obtain ⟨wi,wi_lt,hdeg⟩ := degree_index s hs
  let idx : Fin 125 := ⟨wi,wi_lt⟩
  obtain ⟨ls,rare,llen,chain,mask,specials⟩ := tabs
  rcases FiveProgramTableTools.choose _ _ idx mask with rarecase|normalcase
  · obtain ⟨p,hp'⟩ := FiveProgramLabels.describe s idx hdeg
    obtain ⟨c,ce⟩ := FiveFamilyCover.all_perms cheapPerm cheapPerm.injective
    have cp : 0<c.val := by
      by_contra nc
      have zero : c=0 := Fin.ext (by omega)
      subst c
      have id : ∀ i : Fin 5,FiveFamilyCover.act 0 i=i := by decide
      apply ne
      apply Equiv.ext
      intro i
      exact (congrFun ce i).symm.trans (id i)
    obtain ⟨b,vb⟩ := specials _ rarecase p c cp
    apply FiveProgram.rawRealizes M e g (gate wi p.val) (cheapRow c.val) price C F L b vb limits
    intro a lo hi
    by_cases one : a=1
    · subst a
      exact ⟨z,hf,fun i => by simpa [FiveProgram.row] using (hz i).trans (congrArg e (hp' i))⟩
    by_cases two : a=2
    · subst a
      obtain ⟨x,xl,doit⟩ := cheap
      refine ⟨x,by simpa [rawPrice] using xl,fun i => ?_⟩
      simpa [FiveProgram.row,FiveProgramLabels.cheap_at,ce] using doit i
    · have inside : a-3<g.length := by omega
      let v := g[a-3]!
      have vin : v∈g := by dsimp only [v]; rw [getElem!_pos g (a-3) inside]; exact List.getElem_mem _
      obtain ⟨π,x,eq,acts,xl,_⟩ := raw v vin
      refine ⟨x,by simpa [rawPrice,one,two] using xl,fun i => ?_⟩
      have out : readRow v i=π i := by
        apply Fin.ext
        change v[i.val]!%5=(π i).val
        rw [eq i,Nat.mod_eq_of_lt (π i).isLt]
      simpa only [FiveProgram.row,if_neg one,if_neg two] using (acts i).trans (congrArg e out.symm)
  · obtain ⟨v,q,act,vl⟩ := FiveNormalRows.normal M e z s hz hs g price raw ls llen chain idx hdeg normalcase
    refine ⟨v,q,act,?_⟩
    have good := limits 9 0 4 (by decide)
    rw [Nat.mul_zero,add_zero] at good
    omega
end FiveProgramRealizeRows



/- Transfer a checked menu through a relabelling of the physical outputs. -/
namespace FivePriceFamily
open FiveFamilyCover
theorem reset (tables : ∀ g∈WeightedFiveCheck.listed,FiveProgramTableTools.Tables g)
    {α Q : Type*} (M : DFA α Q) (e : Fin 5 → Q)
    (A : Equiv.Perm (Fin 5) → Prop) (cross : FiveFamilyCover.Crosses A) (price C F L : Nat)
    (available : ∀ a,A a → ∃ x : List α,x.length≤price ∧ ∀ i,M.evalFrom (e i) x=e (a i))
    (cheapPerm : Equiv.Perm (Fin 5)) (nonid : cheapPerm≠1)
    (cheap : ∃ x : List α,x.length≤C ∧ ∀ i,M.evalFrom (e i) x=e (cheapPerm i))
    (z : List α) (s : Fin 5 → Fin 5) (hz : ∀ i,M.evalFrom (e i) z=e (s i)) (hs : ¬Function.Injective s)
    (hf : z.length≤F) (limits : FiveProgram.cap price C F L) :
    ∃ (v : List α) (q : Q),(∀ i,M.evalFrom (e i) v=q) ∧ v.length≤L := by
  obtain ⟨k,hk,ρ,hρ⟩ := find_listed A cross
  let s' (i : Fin 5) := ρ.symm (s (ρ i))
  have hs' : ¬Function.Injective s' := by
    intro inj
    apply hs
    intro x y h
    have eq : s' (ρ.symm x)=s' (ρ.symm y) := by simp [s',h]
    exact ρ.symm.injective (inj eq)
  let c' := ρ.trans (cheapPerm.trans ρ.symm)
  have ne : c'≠1 := by
    intro eq
    apply nonid
    apply Equiv.ext
    intro i
    have h := DFunLike.congr_fun eq (ρ.symm i)
    simpa [c'] using congrArg ρ h
  obtain ⟨x,xl,xact⟩ := cheap
  obtain ⟨v,q,act,vl⟩ := FiveProgramRealizeRows.reset M (e ∘ ρ) _ (tables _ (terminal_rows k hk))
    price C F L (by
      intro p mem
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp mem
      obtain ⟨a,ha,acts⟩ := hρ i hi
      obtain ⟨u,ul,op⟩ := available a ha
      let σ := ρ.trans (a.trans ρ.symm)
      have equals (j : Fin 5) : FiveFamilyCover.act i j=σ j := by simp [σ,acts]
      exact ⟨σ,u,fun j => by fin_cases j <;> simp [row,equals],fun j => by simp [σ,op],ul,by simp [row]⟩)
    c' ne ⟨x,xl,fun i => by simp [c',xact]⟩ z s' (fun i => by simp [s',hz]) hs' hf limits
  exact ⟨v,q,fun j => by simpa using act (ρ.symm j),vl⟩
end FivePriceFamily


/- A genuine rank-at-most-five word on a strongly connected table. Either a
short second singular return reaches four, or the transitive five-point
menu directly resets the table. All bounds are in the original alphabet. -/
namespace FiveCheapBridge
open Finset
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R3

/-- Five-point input for the two-orbit alternative. The discounted
permutation is an actual original word. -/
def Rule {α Q : Type*} (M : DFA α Q) : Prop :=
  ∀ (e : Fin 5 → Q) (A : Equiv.Perm (Fin 5) → Prop) (_ : FiveFamilyCover.Crosses A) (P C : ℕ) (_ : C≤P)
    (_ : ∀ g,A g → ∃ u : List α,u.length≤P ∧ ∀ i,M.evalFrom (e i) u=e (g i))
    (g : Equiv.Perm (Fin 5)) (_ : g≠1)
    (_ : ∃ u : List α,u.length≤C ∧ ∀ i,M.evalFrom (e i) u=e (g i))
    (h : List α) (s : Fin 5 → Fin 5) (_ : ∀ i,M.evalFrom (e i) h=e (s i)) (_ : ¬Function.Injective s),
    ∃ w : List α,∃ q : Q,(∀ i,M.evalFrom (e i) w=q) ∧ w.length≤11*P+C+4*h.length

/-- If all shallow rows were the identity, each physical fiber would already
contain a forward ball of size at least 1+j, contradicting the state count. -/
theorem nontrivial {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (reach : ∀ x y,∃ w : List α,M.evalFrom x w=y) (e : Fin 5 → Q) (c : Q → Fin 5) (onto : Function.Surjective c)
    (j : ℕ) (room : Fintype.card Q<5+5*j) : ∃ (w : List α) (i : Fin 5),w.length≤j ∧ c (M.evalFrom (e i) w)≠i := by
  classical
  by_contra! fixed
  let B (i : Fin 5) := univ.filter (fun q : Q => c q=i)
  have grows (i : Fin 5) : 1+j≤(B i).card := by
    have proper : B i≠univ := by
      obtain ⟨t,ne⟩ := exists_ne i
      obtain ⟨q,z⟩ := onto t
      intro full
      have h : q∈B i := full ▸ mem_univ _
      exact ne (z ▸ (mem_filter.mp h).2)
    have g := short_ball M reach {e i} (B i) (singleton_nonempty _) proper j (by
      intro q hq w wl
      rw [mem_singleton.mp hq]
      exact mem_filter.mpr ⟨mem_univ _,fixed w i wl⟩)
    simpa using g
  have total : (∑ i : Fin 5,(B i).card)=Fintype.card Q := by
    simpa [B] using sum_card_fiberwise_eq_card_filter (univ : Finset Q) (univ : Finset (Fin 5)) c
  have h := sum_le_sum (s:=(univ : Finset (Fin 5))) (fun i _ => grows i)
  simp only [Finset.sum_const,card_univ,Fintype.card_fin,smul_eq_mul,total] at h
  omega

end FiveCheapBridge


namespace StrongFive
open Finset
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R3

theorem splitPrefix (tables : ∀ g∈WeightedFiveCheck.listed,FiveProgramTableTools.Tables g) {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q) (hs : M.IsSynchronizing)
    (reach : ∀ x y,∃ w : List α,M.evalFrom x w=y) (v : List α)
    (rank : (univ.image (fun q => M.evalFrom q v)).card≤5) (k : ℕ)
    (room : Fintype.card Q<5+2*k) (j : ℕ) (jk : j≤k) (cheapRoom : Fintype.card Q<5+5*j)
    (L : ℕ) (limits : FiveProgram.cap (k+v.length) (j+v.length) (Fintype.card Q-4+v.length) L) :
    (∃ u : List α,(univ.image (fun q => M.evalFrom q (v++u))).card≤4 ∧ (v++u).length≤2*v.length+k) ∨
    (∃ w : List α,M.IsSynchronizingWord (v++w) ∧ w.length≤L) := by
  classical
  by_cases low : (univ.image (fun q => M.evalFrom q v)).card≤4
  · exact Or.inl ⟨[],by simpa using low,by simp;omega⟩
  let S := univ.image (fun q => M.evalFrom q v)
  let J := Fin 5
  have rc : S.card=5 := by dsimp [S];omega
  let ix : S ≃ J := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe];exact rc)
  let e (i : J) : Q := (ix.symm i).val
  let c (q : Q) : J := ix ⟨M.evalFrom q v,mem_image.mpr ⟨q,mem_univ _,rfl⟩⟩
  have entry (q : Q) : M.evalFrom q v=e (c q) := by simp [e,c]
  have ei : Function.Injective e := fun i j h => ix.symm.injective (Subtype.ext h)
  have onto : Function.Surjective c := by
    intro i;obtain ⟨q,_,eq⟩ := mem_image.mp (ix.symm i).property
    exact ⟨q,ei ((entry q).symm.trans eq)⟩
  let row (w : List α) (i : J) := c (M.evalFrom (e i) w)
  by_cases all : ∀ w : List α,w.length≤k → Function.Injective (row w)
  swap
  · push Not at all
    obtain ⟨w,wl,bad⟩ := all
    have small : (univ.image (row w)).card≤4 := by
      have le := (univ.image (row w)).card_le_univ
      by_contra! big
      have eq : (univ.image (row w)).card=(univ : Finset J).card := by simp [J] at le ⊢;omega
      exact bad (by simpa [Set.injOn_univ] using card_image_iff.mp eq)
    have sub : univ.image (fun q => M.evalFrom q ((v++w)++v))⊆(univ.image (row w)).image e := by
      intro q hq;obtain ⟨z,_,rfl⟩ := mem_image.mp hq
      exact mem_image.mpr ⟨row w (c z),mem_image_of_mem _ (mem_univ _),by
        rw [DFA.evalFrom_of_append,DFA.evalFrom_of_append,entry z,entry (M.evalFrom (e (c z)) w)]⟩
    exact Or.inl ⟨w++v,by simpa only [List.append_assoc] using (card_le_card sub).trans (card_image_le.trans small),by simp;omega⟩
  let A (g : Equiv.Perm J) := ∃ w : List α,w.length≤k ∧ ∀i,row w i=g i
  have raw (g : Equiv.Perm J) (hg : A g) : ∃ u : List α,u.length≤k+v.length ∧
      ∀ i,M.evalFrom (e i) u=e (g i) := by
    obtain ⟨w,wl,act⟩ := hg
    exact ⟨w++v,by simp;omega,fun i => by rw [DFA.evalFrom_of_append,entry];exact congrArg e (act i)⟩
  have cross : FiveFamilyCover.Crosses A := by
    intro f f1 f0
    by_contra! zero
    let X : Finset J := univ.filter (fun i => f i=true)
    have xn : X.Nonempty := by obtain ⟨i,hi⟩ := f1;exact ⟨i,by simp [X,hi]⟩
    have cn : Xᶜ.Nonempty := by obtain ⟨i,hi⟩ := f0;exact ⟨i,by simp [X,hi]⟩
    have keep (w : List α) (wl : w.length≤k) (i : J) : row w i∈X ↔ i∈X := by
      let g := Equiv.ofBijective (row w) (Finite.injective_iff_bijective.mp (all w wl))
      have hg : A g := ⟨w,wl,fun _ => rfl⟩
      have inc : X.image (row w)⊆X := by
        apply image_subset_iff.mpr
        intro j hj
        have h : f j=true := (mem_filter.mp hj).2
        have v := zero g hg j h
        exact mem_filter.mpr ⟨mem_univ _,by simpa [g] using v⟩
      have eq := eq_of_subset_of_card_le inc (by rw [card_image_of_injective _ (all w wl)])
      constructor
      · intro hi;rw [←eq] at hi
        obtain ⟨j,hj,same⟩ := mem_image.mp hi
        exact (all w wl same) ▸ hj
      · exact fun hi => inc (mem_image_of_mem _ hi)
    let P := univ.filter (fun q : Q => c q∈X)
    have pn : P≠univ := by
      obtain ⟨i,hi⟩ := cn;obtain ⟨q,eq⟩ := onto i
      intro pu;have hp : q∈P := pu ▸ mem_univ _
      exact (mem_compl.mp hi) (eq ▸ (mem_filter.mp hp).2)
    have pc : Pᶜ≠univ := by
      obtain ⟨i,hi⟩ := xn;obtain ⟨q,eq⟩ := onto i
      intro pu;have hp : q∈Pᶜ := pu ▸ mem_univ _
      exact (mem_compl.mp hp) (mem_filter.mpr ⟨mem_univ _,eq ▸ hi⟩)
    have g1 := short_ball M reach (X.image e) P (xn.image _) pn k (by
      intro q hq w wl;obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
      exact mem_filter.mpr ⟨mem_univ _,(keep w wl i).mpr hi⟩)
    have g2 := short_ball M reach (Xᶜ.image e) Pᶜ (cn.image _) pc k (by
      intro q hq w wl;obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
      exact mem_compl.mpr (fun hp => (mem_compl.mp hi) ((keep w wl i).mp (mem_filter.mp hp).2)))
    rw [card_image_of_injective _ ei] at g1 g2
    rw [card_compl,card_compl] at g2
    have up := X.card_le_univ
    have op := P.card_le_univ
    simp [J] at up g2;omega
  obtain ⟨z,i,zl,ne⟩ := FiveCheapBridge.nontrivial M reach e c onto j cheapRoom
  let g := Equiv.ofBijective (row z) (Finite.injective_iff_bijective.mp (all z (zl.trans jk)))
  have changed : g≠1 := by
    intro eq
    exact ne (congrArg (fun f : Equiv.Perm J => f i) eq)
  have cheap : ∃ u : List α,u.length≤j+v.length ∧ ∀ i,M.evalFrom (e i) u=e (g i) :=
    ⟨z++v,by simp;omega,fun i => by rw [DFA.evalFrom_of_append,entry];rfl⟩
  obtain ⟨w,wl,bad⟩ := short_fiber_collision M hs c onto e (by decide)
  have act (i : J) : M.evalFrom (e i) (w++v)=e (row w i) := by rw [DFA.evalFrom_of_append,entry]
  have up := Fintype.card_le_of_surjective c onto
  simp [J] at up wl
  have bound : (w++v).length≤Fintype.card Q-4+v.length := by simp;omega
  obtain ⟨z,q,hz,zl⟩ := FivePriceFamily.reset tables M e A cross (k+v.length) (j+v.length) (Fintype.card Q-4+v.length) L raw g changed cheap (w++v) (row w) act bad bound limits
  exact Or.inr ⟨z,⟨q,fun x => by rw [DFA.evalFrom_of_append,entry,hz]⟩,zl⟩

end StrongFive

namespace StrongFive
open Finset FiveProgram
variable {α Q : Type*} [Fintype Q] [DecidableEq Q]

theorem mono {P C F p c f L : Nat} (prices : cap P C F L)
    (hp : p ≤ P) (hc : c ≤ C) (hf : f ≤ F) : cap p c f L := by
  intro i j k h
  exact (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ hp)
    (Nat.mul_le_mul_right _ hc)) (Nat.mul_le_mul_right _ hf)).trans (prices i j k h)

theorem thirteen : cap 9 6 13 140 := by
  intro i j k sum
  by_cases no : i+j=0
  · omega
  omega

theorem fourteen : cap 10 7 15 164 := by
  intro i j k sum
  omega

theorem fifteen : cap 12 9 17 190 := by
  intro i j k sum
  omega

theorem exactRange (tables : ∀ g∈WeightedFiveCheck.listed,FiveProgramTableTools.Tables g)
    (M : DFA α Q) (hs : M.IsSynchronizing)
    (reach : ∀ x y,∃ u : List α,M.evalFrom x u=y)
    (t : List α) (r5 : (univ.image (fun q => M.evalFrom q t)).card ≤ 5)
    (size : (Fintype.card Q=13 ∧ t.length≤4) ∨ (Fintype.card Q=14 ∧ t.length≤5) ∨
      (Fintype.card Q=15 ∧ t.length≤6)) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ (Fintype.card Q-1)^2 := by
  have bridge (k j L : Nat) (jk : j≤k) (room : Fintype.card Q<5+2*k)
      (cheap : Fintype.card Q<5+5*j)
      (prices : cap (k+t.length) (j+t.length) (Fintype.card Q-4+t.length) L)
      (early : 12*t.length + 5*k + 6*Fintype.card Q - 14 ≤ (Fintype.card Q-1)^2)
      (late : t.length + L ≤ (Fintype.card Q-1)^2) :
      ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ (Fintype.card Q-1)^2 := by
    rcases splitPrefix tables M hs reach t r5 k room j jk cheap L prices with ⟨u,ru,ul⟩|⟨w,hw,wl⟩
    · obtain ⟨w,hw,wl⟩ := MixedFiveFour.reset M hs (by omega) t r5 (t++u) ru
      exact ⟨w,hw,by omega⟩
    · exact ⟨t++w,hw,by rw [List.length_append];omega⟩
  rcases size with ⟨n,tl⟩|⟨n,tl⟩|⟨n,tl⟩
  · exact bridge 5 2 140 (by decide) (by omega) (by omega)
      (mono thirteen (by omega) (by omega) (by omega)) (by rw [n];norm_num;omega) (by rw [n];norm_num;omega)
  · exact bridge 5 2 164 (by decide) (by omega) (by omega)
      (mono fourteen (by omega) (by omega) (by omega)) (by rw [n];norm_num;omega) (by rw [n];norm_num;omega)
  · exact bridge 6 3 190 (by decide) (by omega) (by omega)
      (mono fifteen (by omega) (by omega) (by omega)) (by rw [n];norm_num;omega) (by rw [n];norm_num;omega)

#print axioms exactRange
end StrongFive

