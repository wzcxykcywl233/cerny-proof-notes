import ReturnMinimum

/-! A physical realizer for the minimum-rank and reset-word conclusions. -/
namespace ReturnCore
open Finset ReturnMinimum

def expand {α : Type*} {d : ℕ} (v : List α) (ws : List (Window α d)) :=
  ws.flatMap (fun w => w.val++v)

theorem length {α : Type*} {d : ℕ} (v : List α) (ws : List (Window α d)) :
    (expand v ws).length≤ws.length*(d+v.length) := by
  induction ws with
  | nil => simp [expand]
  | cons w more ih =>
    have wh := w.property
    change ((w.val++v)++expand v more).length≤(more.length+1)*(d+v.length)
    rw [List.length_append,List.length_append,Nat.add_mul,one_mul]
    omega

theorem eval {α Q R : Type*} (M : DFA α Q) (e : R→Q) (f : Q→R) (v : List α)
    (op : ∀ q,M.evalFrom q v=e (f q)) (d : ℕ) (ws : List (Window α d)) (i : R) :
    M.evalFrom (e i) (expand v ws)=e ((table M e f d).evalFrom i ws) := by
  induction ws generalizing i with
  | nil => simp [expand]
  | cons a more ih =>
    simpa [expand,table,DFA.evalFrom_of_append,op] using ih (f (M.evalFrom (e i) a.val))

theorem exactRank {α Q R : Type*} [Fintype Q] [DecidableEq Q] [Fintype R] [DecidableEq R]
    (M : DFA α Q) (e : R→Q) (ein : Function.Injective e) (f : Q→R) (onto : Function.Surjective f)
    (v : List α) (op : ∀ q,M.evalFrom q v=e (f q)) (d : ℕ) (ws : List (Window α d)) :
    (img M (v++expand v ws)).card=(img (table M e f d) ws).card := by
  classical
  have eq : img M (v++expand v ws)=(img (table M e f d) ws).image e := by
    ext q
    simp only [img,mem_image,mem_univ,true_and,DFA.evalFrom_of_append,op,eval M e f v op]
    constructor
    · rintro ⟨x,h⟩
      exact ⟨_,⟨f x,rfl⟩,h⟩
    · rintro ⟨_,⟨i,rfl⟩,h⟩
      obtain ⟨x,rfl⟩ := onto i
      exact ⟨x,h⟩
  rw [eq,card_image_of_injective _ ein]

theorem minimum {α Q R : Type*} [Fintype Q] [DecidableEq Q] [Fintype R] [DecidableEq R]
    (M : DFA α Q) (e : R→Q) (ein : Function.Injective e) (f : Q→R) (onto : Function.Surjective f)
    (v : List α) (op : ∀ q,M.evalFrom q v=e (f q)) :
    ∃ z : List (Window α (Fintype.card Q-Fintype.card R+1)),
      ∀ w : List α,(img M (v++expand v z)).card≤(img M w).card := by
  let d := Fintype.card Q-Fintype.card R+1
  obtain ⟨z,zmin⟩ := minimumWord (table M e f d)
  exact ⟨z,fun w => (exactRank M e ein f onto v op d z).le.trans (lower M e ein f onto z zmin w)⟩

theorem synchronizing {α Q R : Type*} [Fintype Q] [DecidableEq Q] [Fintype R] [DecidableEq R]
    (M : DFA α Q) (hs : M.IsSynchronizing) (e : R→Q) (ein : Function.Injective e)
    (f : Q→R) (onto : Function.Surjective f) :
    (table M e f (Fintype.card Q-Fintype.card R+1)).IsSynchronizing := by
  classical
  let A := table M e f (Fintype.card Q-Fintype.card R+1)
  obtain ⟨z,zmin⟩ := minimumWord A
  obtain ⟨w,q,hq⟩ := hs
  have raw : (img M w).card≤1 := card_le_one.mpr (fun x hx y hy => by
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    obtain ⟨b,_,rfl⟩ := mem_image.mp hy
    rw [hq a,hq b])
  have small := (lower M e ein f onto z zmin w).trans raw
  exact ⟨z,A.evalFrom A.start z,fun i => card_le_one.mp small _ (mem_image_of_mem _ (mem_univ i))
    _ (mem_image_of_mem _ (mem_univ A.start))⟩
#print axioms minimum
#print axioms synchronizing
end ReturnCore
