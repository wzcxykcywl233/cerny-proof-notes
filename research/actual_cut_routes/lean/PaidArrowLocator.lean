import PaidPhaseSeed
import OrbitLocator

/-! In an invariant block system the full marked path is a literal
permutation word. The tail of a one-way root can be sent to every block
without collapsing its two block labels. -/
namespace PaidArrowLocator
open Finset SaturatedRows CoarsePaid PaidBlockWalk PaidPartition PhysicalOrbitPrice BlockOrbitGraph BlockShellBudget MarkedPrices
variable {A I Q C : Type*} [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
variable (M : DFA A Q) (e : I → Q) (c : Q → I) (E : I → C)

theorem simulate {B : ℕ} (invar : ∀u : Window A B,∀i k,E i=E k → E (ret M e c u.val i)=E (ret M e c u.val k))
    (w : List (Letter E A B)) (i : I) :
    E ((menu M e c B).evalFrom i (w.map Prod.fst))=(table M e c E B).evalFrom (E i) w := by
  induction w generalizing i with
  | nil => rfl
  | cons u w ih =>
    change E ((menu M e c B).evalFrom (ret M e c u.1.val i) (w.map Prod.fst))=_
    rw [ih]
    change (table M e c E B).evalFrom _ w=(table M e c E B).evalFrom (E (ret M e c u.1.val (u.2.val (E i)))) w
    exact congrArg (fun b => (table M e c E B).evalFrom b w) (invar u.1 _ _ (u.2.property _).symm)

theorem transport (L : ℕ) (z : List A) (g : I → I) (perm : Function.Injective g)
    (real : ∀i,M.evalFrom (e i) z=e (g i)) (i k : I) (one : roots M e L i k) :
    roots M e (L+z.length) (g i) (g k) := by
  have same : row M e z=e ∘ g:=funext real
  have zero : diff M e z=0 := by
    rw [diff,same,sub_eq_zero]
    change (∑ i,atom (e (g i)))=_
    exact Equiv.sum_comp (Equiv.ofBijective g (Finite.injective_iff_bijective.mp perm)) (fun i => atom (e i))
  have closed : Within M (Set.range e) z := by
    rintro _ ⟨j,rfl⟩;exact ⟨g j,(real j).symm⟩
  have back : Paid M e (Set.range e) L (-(diff M e z)) := by rw [zero,neg_zero];exact .zero
  have moved:=CoarsePaid.transport z closed back one
  simpa only [roots,map_sub,push_atom,real] using moved

theorem spread [Fintype Q] [DecidableEq Q] (onto : Function.Surjective E) (inj : Function.Injective e)
    (J h : ℕ) (v : List A) (decoder : ∀q,e (c q)=M.evalFrom q v) (pos : 0<h)
    (coh : coherent M e c E (J+1) h) (conn : ∀x y,name M e c E (J+1) x=name M e c E (J+1) y)
    (perms : ∀a : Window A (J+1),Function.Injective (ret M e c a.val))
    (invar : ∀u : Window A (J+1),∀i k,E i=E k → E (ret M e c u.val i)=E (ret M e c u.val k))
    (L : ℕ) (i k : I) (apart : E i≠E k) (one : roots M e L i k) :
    let P:=(Fintype.card C-1)*(v.length+1)+(Fintype.card Q-Fintype.card I)/h
    ∀x : C,∃a b,E a=x ∧ E b≠x ∧ roots M e (L+P) a b := by
  intro P x
  obtain ⟨w,hit,bound⟩:=price M e c E onto inj J h v.length pos coh conn perms (E i) x
  let z:=OrbitLocator.expand v (w.map Prod.fst)
  let g (j : I):=(menu M e c (J+1)).evalFrom j (w.map Prod.fst)
  let f (b : C):=(table M e c E (J+1)).evalFrom b w
  have real (j : I):M.evalFrom (e j) z=e (g j):=OrbitLocator.real M e c v decoder _ _
  have perm : Function.Injective g:=OrbitLocator.acts M e c perms _
  have compatible (j : I): E (g j)=f (E j):=simulate M e c E invar w j
  have sur : Function.Surjective f:=by
    intro b
    obtain ⟨j,rfl⟩:=onto b
    obtain ⟨p,rfl⟩:=Finite.injective_iff_surjective.mp perm j
    exact ⟨E p,(compatible p).symm⟩
  have actual : z.length≤P:=by
    rw [OrbitLocator.size]
    simpa [cost,List.map_map,Function.comp_def] using bound
  have located : E (g i)=x:=(compatible i).trans hit
  refine ⟨g i,g k,located,?_,CoarsePaid.mono (transport M e L z g perm real i k one) (Nat.add_le_add_left actual L)⟩
  intro bad
  apply apart
  apply (Finite.injective_iff_surjective.mpr sur)
  exact (compatible i).symm.trans ((located.trans bad.symm).trans (compatible k))

#print axioms spread
end PaidArrowLocator
