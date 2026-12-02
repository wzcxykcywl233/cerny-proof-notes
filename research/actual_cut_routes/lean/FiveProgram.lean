import FivePointReturns

/-! A word certificate on five labelled outputs. A base-eight digit chooses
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

theorem realizes {α Q : Type*} (M : DFA α Q) (e : J → Q)
    (g : List (List Nat)) (s c : List Nat) (den scale code : Nat) (ok : valid g s c code=true)
    (available : ∀ a,1≤a → a<g.length+3 → ∃ u : List α,den*u.length≤price a*scale ∧
      ∀ i,M.evalFrom (e i) u=e (readRow (row g s c a) i)) :
    ∃ (v : List α) (q : Q),(∀ i,M.evalFrom (e i) v=q) ∧ den*v.length≤217*scale := by
  let ds := digits 20 code
  change (decide (pay ds≤217) && _ && decide (∀ i : J,run g s c i ds=run g s c 0 ds))=true at ok
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  have emit (v : List Nat) (legal : ∀ a∈v,1≤a ∧ a<g.length+3) :
      ∃ w : List α, den*w.length≤pay v*scale ∧ ∀ i,M.evalFrom (e i) w=e (run g s c i v) := by
    induction v with
    | nil => exact ⟨[],by simp [pay],by simp [run]⟩
    | cons a more ih =>
      have ha := legal a (by simp)
      obtain ⟨u,ul,act⟩ := available a ha.1 ha.2
      obtain ⟨w,wl,act'⟩ := ih (fun b hb => legal b (by simp [hb]))
      refine ⟨u++w,?_,fun i => by simp [run,DFA.evalFrom_of_append,act,act']⟩
      simpa [pay,Nat.mul_add,Nat.add_mul] using Nat.add_le_add ul wl
  obtain ⟨w,wl,act⟩ := emit ds (fun a ha => of_decide_eq_true (List.all_eq_true.mp ok.1.2 a ha))
  exact ⟨w,e (run g s c 0 ds),fun i => (act i).trans (congrArg e (ok.2 i)),wl.trans (Nat.mul_le_mul_right _ ok.1.1)⟩

#print axioms realizes
end FiveProgram
