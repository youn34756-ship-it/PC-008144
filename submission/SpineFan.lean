import SpineWindow
namespace Torque.Spine
open Prune
variable {D E F : List Site} {o w x y z : Site} {p q r t : Hop}
variable {a b c f g : Site} {P : Site → Prop}

theorem sideIff (d : Passed D) (h : Half D p x) (e : Full D (dualL q))
    (i : Full D (dualR q)) (n : q≠p) (m : q≠rev p) :
    Meets D p x (dualL q) ↔ Meets D p x (dualR q) := by
  constructor
  · intro v;by_contra u
    exact (exitEdge d h e v u).elim n m
  intro v;by_contra u
  have g := exitEdge (q:=rev q) d h i v (by simpa [dualR,revInvol] using u)
  rcases g with k|k
  · exact m (by rw [← k,revInvol])
  have j := congrArg rev k
  simp only [revInvol] at j;contradiction

theorem fanIff (d : Passed D) (h : Half D p x) (k : WindowAt D o)
    (i : vertexOf a o) (j : vertexOf b o) : Meets D p x a ↔ Meets D p x b := by
  obtain ⟨u,v⟩ := o
  have step (r : Dir) :
      (Meets D p x (dualL ⟨u,v,r⟩) ↔ Meets D p x (dualR ⟨u,v,r⟩)) ∨
      ⟨u,v,r⟩=p ∨ (⟨u,v,r⟩ : Hop)=rev p := by
    by_cases y : (⟨u,v,r⟩ : Hop)=p ∨ (⟨u,v,r⟩ : Hop)=rev p
    · exact .inr y
    exact .inl (sideIff d h (k.insideFace (sidesTouch _).1.1) (k.insideFace (sidesTouch _).1.2)
      (not_or.mp y).1 (not_or.mp y).2)
  let M := Meets D p x
  have cycle : (M (u,v) ↔ M (u-1,v)) ∧ (M (u-1,v) ↔ M (u-1,v-1)) ∧
      (M (u-1,v-1) ↔ M (u,v-1)) := by
    have l := step .east
    have t := step .north
    have r := step .west
    have b := step .south
    simp only [dualL,dualR,rev,opp,dx,dy,← sub_eq_add_neg,add_zero,add_sub_cancel_right] at l t r b
    unfold M
    obtain ⟨i,j,c⟩ := p
    cases c <;> simp [rev,opp,dx,dy,← sub_eq_add_neg] at l t r b <;> grind
  rcases incidentCases i with rfl|rfl|rfl|rfl <;> rcases incidentCases j with rfl|rfl|rfl|rfl <;>
    unfold M at cycle <;> tauto

theorem centralFan (d : Passed D) (k : WindowAt D o) (a1 : Centre D a)
    (i : vertexOf a o) (j : vertexOf b o) : Centre D b :=
  ⟨k.insideFace j,fun _ _ h => (fanIff d h k i j).mp (a1.2 _ _ h)⟩

theorem localFace (g : InWindow o x) : ∃ a, vertexOf a o ∧ vertexOf a x := by
  obtain ⟨i,j⟩ := o
  unfold InWindow at g
  by_cases m : x.1 < i
  · by_cases n : x.2 < j
    · exact ⟨(i-1,j-1),by simp [vertexOf],by simp only [vertexOf,Prod.ext_iff];omega⟩
    exact ⟨(i-1,j),by simp [vertexOf],by simp only [vertexOf,Prod.ext_iff];omega⟩
  by_cases n : x.2 < j
  · exact ⟨(i,j-1),by simp [vertexOf],by simp only [vertexOf,Prod.ext_iff];omega⟩
  exact ⟨(i,j),.inl rfl,by simp only [vertexOf,Prod.ext_iff];omega⟩
#print axioms centralFan
end Torque.Spine
