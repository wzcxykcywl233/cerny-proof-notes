import AnchorPackets
/-! Signed mark-to-output kernels allow nonlocal compensation between
the two orientations of a pair. -/
namespace AnchorFlow
open Finset AnchorPackets
variable {I Z : Type*} [Fintype I] [DecidableEq I] [Fintype Z]
def boundary (F : I → I → ℚ) (B : Finset I) := ∑x∈Bᶜ,∑y∈B,F x y
def output (σ : I → ℚ) (f : I → I) (y : I) := ∑j∈univ.filter (fun j => f j=y),σ j
def kernel (σ : I → ℚ) (f : Z → I → I) (p : Z → I) (ν : Z → ℚ) (x y : I) :=
    ∑z∈univ.filter (fun z => p z=x),ν z*output σ (f z) y

theorem reads (σ : I → ℚ) (f : I → I) (B : Finset I) :
    ∑y∈B,output σ f y=value σ (pull f B):=
  sum_fiberwise_eq_sum_filter univ B f σ

theorem markedCut (σ : I → ℚ) (f : Z → I → I) (p : Z → I) (ν : Z → ℚ) (B : Finset I) :
    boundary (kernel σ f p ν) B=∑z∈univ.filter (fun z => p z∉B),ν z*value σ (pull (f z) B):=by
  classical
  unfold boundary kernel
  calc
    _ = ∑x∈Bᶜ,∑z∈univ.filter (fun z => p z=x),ν z*value σ (pull (f z) B) :=by
      apply sum_congr rfl;intro x _
      rw [sum_comm]
      exact sum_congr rfl (fun z _ => by rw [←mul_sum,reads])
    _ = _ :=by
      rw [sum_fiberwise_eq_sum_filter]
      simp only [mem_compl]

theorem balanced (F : I → I → ℚ) (eq : ∀i,∑j : I,F j i=∑j : I,F i j) (B : Finset I) :
    boundary F B=boundary (fun x y => F y x) B:=by
  classical
  have balance:=sum_congr (rfl : B=B) (fun i _ => eq i)
  have partition (g : I → I → ℚ) (y : I) : (∑j : I,g y j)=(∑j∈B,g y j)+(∑j∈Bᶜ,g y j):=
    (sum_add_sum_compl B (g y)).symm
  simp_rw [partition (fun i j => F j i),partition F] at balance
  rw [sum_add_distrib,sum_add_distrib] at balance
  have inner : (∑i∈B,∑j∈B,F j i)=∑j∈B,∑i∈B,F j i:=sum_comm
  rw [inner] at balance
  have h:=add_left_cancel balance
  unfold boundary
  exact (sum_comm.trans h).trans sum_comm

theorem practical (F : I → I → ℚ) (B : Finset I) (balance : ∀i,∑j : I,F j i=∑j : I,F i j)
    (near : ∀x∈Bᶜ,∀y∈B,0≤F x y+F y x)
    (link : ∃x∈Bᶜ,∃y∈B,0<F x y+F y x) :
    0<boundary F B:=by
  obtain ⟨x,hx,y,hy,pos⟩:=link
  have one : 0<∑j∈B,(F x j+F j x):=sum_pos' (near x hx) ⟨y,hy,pos⟩
  have all : 0<∑i∈Bᶜ,∑j∈B,(F i j+F j i):=sum_pos' (fun i hi => sum_nonneg (near i hi)) ⟨x,hx,one⟩
  simp_rw [sum_add_distrib] at all
  change 0<boundary F B+boundary (fun a b => F b a) B at all
  rw [←balanced F balance B] at all;linarith
#print axioms markedCut
#print axioms practical
end AnchorFlow
