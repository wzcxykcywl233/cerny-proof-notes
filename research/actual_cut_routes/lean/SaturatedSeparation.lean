import SaturatedRaw

/-! A finite deterministic action needs at most r-2 steps to separate
two distinguishable vertices against a given target. This yields the
short *undirected* edge cut without a group diameter. -/
namespace SaturatedSeparation
open Finset Module SaturatedRows SaturatedPencil
variable {I A : Type*} [Fintype I] [DecidableEq I]
def walk (g : A → I → I) (i : I) : List A → I
  | [] => i
  | a::w => walk g (g a i) w

theorem append (g : A → I → I) (i : I) (u v : List A) : walk g i (u++v)=walk g (walk g i u) v := by
  induction u generalizing i with
  | nil => rfl
  | cons a u ih => exact ih (g a i)

noncomputable def probe (S : Finset I) : Row I →ₗ[ℚ] ℚ := ∑ i∈S,Finsupp.lapply i

theorem read (S : Finset I) (i j : I) : (probe S) (atom i-atom j)=0 ↔ (i∈S ↔ j∈S) := by
  classical
  have one (y : I) : (probe S) (atom y)=if y∈S then 1 else 0 := by
    simp [probe,LinearMap.sum_apply,Finsupp.lapply_apply,atom,Finsupp.single_apply]
  rw [map_sub,one,one];split <;> split <;> simp_all

theorem short (g : A → I → I) (S : Finset I) (x y : I) (ne : x≠y)
    (same : ∀ w : List A,w.length≤Fintype.card I-2 → (walk g x w∈S ↔ walk g y w∈S)) :
    ∀ w : List A,walk g x w∈S ↔ walk g y w∈S := by
  classical
  let h (w : List A) := atom (walk g x w)-atom (walk g y w)
  let V (n : ℕ) : Submodule ℚ (Row I) := Submodule.span ℚ {z | ∃ w : List A,w.length≤n ∧ z=h w}
  have gen (w : List A) {n} (len : w.length≤n) : h w∈V n := Submodule.subset_span ⟨w,len,rfl⟩
  have mono {i j : ℕ} (ij : i≤j) : V i≤V j := by
    apply Submodule.span_mono;rintro _ ⟨w,wl,rfl⟩;exact ⟨w,wl.trans ij,rfl⟩
  let K:=(push (fun _ : I => ())).ker
  have ambient (n : ℕ) : V n≤K := by
    apply Submodule.span_le.mpr;rintro _ ⟨w,_,rfl⟩;exact pair_mem _ rfl
  have seedPos : 0<finrank ℚ (V 0) := (Submodule.one_le_finrank_iff).mpr (by intro zero;have at0:=gen [] (n:=0) (by simp);rw [zero] at at0;exact different ne at0)
  have kdim : finrank ℚ K=Fintype.card I-1 := by
    have sur : Function.Surjective (fun _ : I => ()) := fun _ => ⟨x,rfl⟩
    simpa [K] using ker_size _ sur
  have r2 : 2≤Fintype.card I := Fintype.one_lt_card_iff_nontrivial.mpr ⟨⟨x,y,ne⟩⟩
  obtain ⟨n,small,stable⟩ : ∃ n≤Fintype.card I-2,V n=V (n+1) := by
    by_contra! grow
    have dims (j : ℕ) (jl : j≤Fintype.card I-2+1) : j+1≤finrank ℚ (V j) := by
      induction j with
      | zero => omega
      | succ j ih =>
        have back:=ih (by omega)
        have up:=Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (mono (Nat.le_succ j)) (grow j (by omega)))
        change finrank ℚ (V j)<finrank ℚ (V (j+1)) at up
        change j+1+1≤finrank ℚ (V (j+1))
        omega
    have excess:=dims (Fintype.card I-2+1) le_rfl
    have cap:=Submodule.finrank_mono (ambient (Fintype.card I-2+1));omega
  have next (a : A) {z} (inV : z∈V n) : push (g a) z∈V n := by
    have inc : V n≤(V n).comap (push (g a)) := by
      apply Submodule.span_le.mpr;rintro _ ⟨w,wl,rfl⟩
      change push (g a) (h w)∈V n
      have calcWord : push (g a) (h w)=h (w++[a]) := by simp only [h,map_sub,push_atom,append,walk]
      rw [calcWord,stable];exact gen _ (by simp;omega)
    exact inc inV
  have every (w : List A) : h w∈V n := by
    induction w using List.reverseRecOn with
    | nil => exact gen [] (by simp)
    | append_singleton w a ih =>
      have t:=next a ih
      change atom (walk g x (w++[a]))-atom (walk g y (w++[a]))∈V n
      simpa only [h,map_sub,push_atom,append,walk] using t
  have below : V n≤(probe S).ker := by
    apply Submodule.span_le.mpr;rintro _ ⟨w,wl,rfl⟩
    exact (read S _ _).mpr (same w (wl.trans small))
  exact fun w => (read S _ _).mp (below (every w))

def equiv (g : A → I → I) (S : Finset I) : Setoid I where
  r x y := ∀ w : List A,walk g x w∈S ↔ walk g y w∈S
  iseqv := ⟨fun _ _ => Iff.rfl,fun h w => (h w).symm,fun h k w => (h w).trans (k w)⟩

theorem reflect (g : A → I → I) (S : Finset I) (a : A) (inj : Function.Injective (g a)) (x y : I) :
    (equiv g S).r (g a x) (g a y) ↔ (equiv g S).r x y := by
  let E : Set (I×I):={p | (equiv g S).r p.1 p.2}
  let p (z : I×I) := (g a z.1,g a z.2)
  have inside : Set.MapsTo p E E := fun z hz w => hz (a::w)
  have pi : Function.Injective p := by intro x y h;exact Prod.ext (inj (congrArg Prod.fst h)) (inj (congrArg Prod.snd h))
  have sur:=(Set.toFinite E).injOn_iff_bijOn_of_mapsTo inside|>.mp pi.injOn
  refine ⟨?_,fun h => inside (show (x,y)∈E from h)⟩
  intro h;obtain ⟨z,hz,eq⟩:=sur.surjOn (show p (x,y)∈E from h)
  change (x,y)∈E;rw [←pi eq];exact hz

#print axioms short
#print axioms reflect
end SaturatedSeparation
