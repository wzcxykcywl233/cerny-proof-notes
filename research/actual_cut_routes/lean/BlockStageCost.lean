import Mathlib

namespace BlockStageCost
open Finset

/-- Combining the menu and price bounds before rounding each term
improves the normal-phase r term in the manuscript from 5 to 3. -/
theorem one (h a r e t B P : ℕ) (pos : 0<h) (nonempty : 0<a) (space : h*a≤r)
    (menu : B≤e/h+1) (price : P≤(a-1)*(t+1)+e/h) :
    (2*(B+t)+2*P+(a-1)*(t+1))*h≤4*e+3*r*(t+1) := by
  have mulBound : (e/h)*h≤e := Nat.div_mul_le_self e h
  have block : (a-1)+1=a := by omega
  have aa : ((a-1)*h+h)*(t+1)≤r*(t+1) := by
    rw [←Nat.add_one_mul,block,Nat.mul_comm a h]
    exact Nat.mul_le_mul_right _ space
  calc
    (2*(B+t)+2*P+(a-1)*(t+1))*h ≤
      (2*(e/h+1+t)+2*((a-1)*(t+1)+e/h)+(a-1)*(t+1))*h := by gcongr
    _ = 4*((e/h)*h)+ 2*(h*(t+1)) + 3*((a-1)*h*(t+1)) := by ring
    _ ≤ 4*e + 3*(((a-1)*h+h)*(t+1)) := by nlinarith
    _ ≤ 4*e+3*r*(t+1) := by nlinarith

theorem capped (h a r e t B P : ℕ) (nonempty : 0<a) (space : h*a≤r)
    (menu : B≤e/(2*h)+1) (price : P≤(a-1)*(t+1)+e/h) :
    (2*(B+t)+2*P+(a-1)*(t+1))*h≤3*e+3*r*(t+1) := by
  have mulBound : (e/h)*h≤e := Nat.div_mul_le_self e h
  have half : (e/(2*h))*(2*h)≤e := Nat.div_mul_le_self e (2*h)
  have block : (a-1)+1=a := by omega
  have aa : ((a-1)*h+h)*(t+1)≤r*(t+1) := by
    rw [←Nat.add_one_mul,block,Nat.mul_comm a h]
    exact Nat.mul_le_mul_right _ space
  calc
    (2*(B+t)+2*P+(a-1)*(t+1))*h ≤
      (2*(e/(2*h)+1+t)+2*((a-1)*(t+1)+e/h)+(a-1)*(t+1))*h := by gcongr
    _ = (e/(2*h))*(2*h)+2*((e/h)*h)+2*(h*(t+1))+3*((a-1)*h*(t+1)) := by ring
    _ ≤ 3*e + 3*(((a-1)*h+h)*(t+1)) := by nlinarith
    _ ≤ 3*e+3*r*(t+1) := by nlinarith

#print axioms capped
#print axioms one
end BlockStageCost
