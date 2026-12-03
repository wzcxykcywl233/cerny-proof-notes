import MooreRawStrong
/-! A parameterized physical 2m-state DFA. Every adjacent swap
increases the inverse-image potential by at most one, while the fold
does not change it. Any strictly larger reachable image than the low
half is the whole state set. -/
namespace AdjacentImagePotential
open Finset SaturatedRaw
open scoped Classical
abbrev State (m : ℕ) := Fin m ⊕ Fin m
def index {m} : State m → ℕ
  | .inl i => i.val
  | .inr j => m+j.val
def weight {m} : State m → ℕ
  | .inl _ => 0
  | .inr j => j.val+1
inductive Letter (m : ℕ)
  | fold
  | swap (i j : State m) (next : index j=index i+1)

def fold {m} : State m → State m
  | .inl i => .inr i
  | .inr j => .inr j

def table (m : ℕ) (hm : 0 < m) : DFA (Letter m) (State m) where
  start:=.inl ⟨0,hm⟩
  accept:=∅
  step q a:= match a with
    | .fold => fold q
    | .swap i j _ => Equiv.swap i j q

def low (m : ℕ) : Finset (State m) := univ.image Sum.inl
def high (m : ℕ) : Finset (State m) := univ.image Sum.inr
def phi {m} (S : Finset (State m)) := ∑x : State m,if x∈S then weight x else 0
def inv {m} (f : State m → State m) (S : Finset (State m)) := univ.filter fun i => f i∈S

theorem inv_mem {m} (f : State m → State m) (S : Finset (State m)) (x : State m) :
    x∈inv f S ↔ f x∈S:=⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_univ _,h⟩⟩

theorem fold_free {m} (S : Finset (State m)) : phi (inv fold S)=phi S:=by
  unfold phi;rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  congr 1
  · apply sum_congr rfl;intro i _
    split_ifs <;> rfl
  · apply sum_congr rfl;intro i _
    have same : (Sum.inr i : State m)∈inv fold S ↔ (Sum.inr i : State m)∈S:=inv_mem fold S _
    split_ifs <;> tauto

theorem adjacent {m} (i j : State m) (next : index j=index i+1) :
    weight j≤weight i+1 ∧ weight i≤weight j+1:=by
  have phys (x : State m) : weight x=index x+1-m:=by cases x with
    | inl a => simp [weight,index]
    | inr b => simp [weight,index];omega
  rw [phys,phys];omega

theorem swap_cost {m} (i j : State m) (next : index j=index i+1) (S : Finset (State m)) :
    phi (inv (Equiv.swap i j) S)≤phi S+1:=by
  classical
  have ne : j≠i:=by rintro rfl;omega
  let rest:=((univ : Finset (State m)).erase i).erase j
  let F (x : State m):=if x∈S then weight x else 0
  let G (x : State m):=if Equiv.swap i j x∈S then weight x else 0
  have remove (h : State m → ℕ) : (∑x : State m,h x)=(∑x∈rest,h x)+h j+h i:=by
    have a:=sum_erase_add univ h (mem_univ i)
    have b:=sum_erase_add (univ.erase i) h (mem_erase.mpr ⟨ne,mem_univ j⟩)
    rw [←b] at a;exact a.symm
  have equal : (∑x∈rest,G x)=∑x∈rest,F x:=by
    apply sum_congr rfl
    intro x hx
    rw [show G x=F x from by
      obtain ⟨xj,xi⟩:= mem_erase.mp hx
      simp [G,F,Equiv.swap_apply_of_ne_of_ne (mem_erase.mp xi).1 xj]]
  have aw:=adjacent i j next
  change (∑x : State m,if x∈inv (Equiv.swap i j) S then weight x else 0)≤(∑x : State m,F x)+1
  simp only [inv_mem]
  change (∑x : State m,G x)≤(∑x : State m,F x)+1
  rw [remove G,remove F,equal]
  by_cases ih : i∈S <;> by_cases jh : j∈S <;> simp [G,F,ih,jh] <;> omega

def charge {m} : Letter m → ℕ
  | .fold => 0
  | .swap _ _ _ => 1

theorem word (m : ℕ) (hm : 0 < m) (w : List (Letter m)) (S : Finset (State m)) :
    phi (inv (fun q => (table m hm).evalFrom q w) S)≤phi S+(w.map charge).sum:=by
  induction w with
  | nil =>
    have h : inv (fun q => (table m hm).evalFrom q []) S=S:=by ext q;simp [inv_mem]
    rw [h];simp
  | cons a w ih =>
    let B:=inv (fun q => (table m hm).evalFrom q w) S
    have composed : inv (fun q => (table m hm).evalFrom q (a::w)) S=inv (fun q => (table m hm).step q a) B:=by
      ext q;simp only [inv_mem,B,DFA.evalFrom_cons]
    rw [composed];change phi B≤_ at ih
    cases a with
    | fold => rw [show inv (fun q => (table m hm).step q Letter.fold) B=inv fold B by rfl,fold_free]
              simpa [charge] using ih
    | swap i j h =>
      have bound:=swap_cost i j h B
      change phi (inv (Equiv.swap i j) B)≤_
      simp [charge];omega

theorem endpoints (m : ℕ) : phi (low m)=0 ∧ phi (univ : Finset (State m)) = m*(m+1)/2:=by
  constructor
  · simp [phi,low,Fintype.sum_sum_type,weight]
  · simp only [phi,mem_univ,if_true,Fintype.sum_sum_type,weight,sum_const_zero,zero_add]
    rw [←Finset.sum_range (n:=m) (fun i => i+1)]
    have h:=sum_range_id_mul_two (m+1)
    rw [sum_range_succ'] at h
    simp only [Nat.add_sub_cancel,Nat.zero_add,Nat.add_zero] at h
    rw [Nat.mul_comm (m+1) m] at h;omega

theorem imageRanks (m : ℕ) (hm : 0 < m) (w : List (Letter m)) :
    img (table m hm) w=univ ∨ (img (table m hm) w).card≤ m:=by
  induction w using List.reverseRecOn with
  | nil => left;simp [img]
  | append_singleton w a ih =>
    rw [MooreRawStrong.image_append]
    rcases ih with full|small
    · rw [full];cases a with
      | fold =>
        right
        have sub : univ.image (fun q => (table m hm).evalFrom q [Letter.fold])⊆high m:=by
          intro x hx;obtain ⟨q,_,rfl⟩:= mem_image.mp hx;cases q <;> apply mem_image_of_mem _ (mem_univ _)
        exact (card_le_card sub).trans (by simp [high,card_image_of_injective _ Sum.inr_injective])
      | swap i j _ =>
        left;apply eq_univ_of_forall;intro x
        exact mem_image.mpr ⟨Equiv.swap i j x,mem_univ _,Equiv.swap_apply_self ..⟩
    · right;exact card_image_le.trans small

theorem obstruction (m : ℕ) (hm : 0 < m) (u w : List (Letter m))
    (bigger : m<(img (table m hm) u).card)
    (contained : img (table m hm) u⊆inv (fun q => (table m hm).evalFrom q w) (low m)) :
    m*(m+1)/2≤(w.map charge).sum:=by
  obtain full|small:=imageRanks m hm u
  · have all := eq_univ_of_forall (fun q => contained (full ▸ mem_univ q))
    have lim:=word m hm w (low m)
    rw [all,(endpoints m).1,(endpoints m).2,zero_add] at lim;exact lim
  · omega

#print axioms obstruction
end AdjacentImagePotential
