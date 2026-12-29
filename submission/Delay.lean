import Runs
namespace Torque
variable {B : Board} {s t u : Bits} {b c d : Bool} {L R M N : Levels} {l r : List Hop}

theorem layerCut (a : layer B b (l++r)) : layer B b l ∧ layer B b r := by
  have e := List.pairwise_append.mp a.1
  exact ⟨⟨e.1,fun p v => a.2 _ (List.mem_append_left r v)⟩,
    ⟨e.2.1,fun p v => a.2 _ (List.mem_append_right l v)⟩⟩

theorem routeCut (a : Route B s t (l++r)) : Route B s (go s l) l ∧ Route B (go s l) t r := by
  have e := (readyAppend _ _ _ _).mp a.valid
  exact ⟨⟨e.1,rfl⟩,e.2,by simpa only [go,List.foldl_append] using a.ends⟩

theorem blank2 (B s b) : Run B s b s b [[],[]] := Run.pad B s b 1

theorem delayOne {p} (a : layer B b (l++p::r)) (h : Route B s t (l++p::r)) :
    Fixed B s b t (!b) [l++[p],[],r] [l,[],p::r] := by
  have al := layerCut a
  have ar := layerCut (l:=[p]) (r:=r) al.2
  have f : layer B b ((l++[p])++r) := by simpa
  have k := routeCut h
  obtain ⟨x,y⟩ := cutRoute k.2
  let z := go s l
  let w := step z p
  have i : Run B s b z (!b) [l] := .one al.1 k.1
  have j : Run B s b w (!b) [l++[p]] :=
    .one (layerCut f).1 (k.1.app (.single x))
  have o : Run B z b t (!b) [p::r] := .one al.2 k.2
  have v : Run B w b t (!b) [r] := .one ar.2 y
  have e := singleton (reverseLive x)
  rw [revSrc,colors,(ar.1.2 p (by simp)).2.2] at e
  have g : Route B w z [rev p] := by
    have m := Route.single (reverseLive x)
    rw [undoStep] at m;exact m
  have n : Run B w (!b) z b [[rev p]] := by
    simpa only [Bool.not_not] using Run.one e g
  have m : Run B w (!b) w b [[]] := by
    simpa only [Bool.not_not] using Run.blank B w (!b)
  have r1 : Fixed B s b z b [l++[p],[rev p]] [l,[]] :=
    .basic (j.app n) (i.app (by simpa using Run.blank B z (!b))) (.upright p)
  have r2 : Fixed B w (!b) t (!b) [[rev p],p::r] [[],r] := by
    apply Fixed.basic (n.app o) (m.app v)
    simpa only [List.cons_append,List.nil_append,revInvol] using TileStep.upright (l:=[]) (r:=r) (rev p)
  exact ((Fixed.stay j).app r2.symm).trans (r1.app (.stay o))

theorem reverseInd {P : List Hop → Prop} (zero : P []) (more : ∀ l p, P l → P (l++[p])) (l) :
    P l := by
  suffices ∀ m : List Hop, P m.reverse by simpa using this l.reverse
  intro m;induction m with
  | nil => exact zero
  | cons p l ih => rw [List.reverse_cons];exact more _ _ ih

theorem delayPart (a : layer B b (l++r)) (h : Route B s t (l++r)) :
    Fixed B s b t (!b) [l,[],r] [[],[],l++r] := by
  induction l using reverseInd generalizing r with
  | zero =>
    exact .stay ((blank2 B s b).app (Run.one a h))
  | more l p ih =>
    simp only [List.append_assoc,List.singleton_append] at *
    exact (delayOne a h).trans (ih a h)

theorem delayAll (a : layer B b l) (h : Route B s t l) :
    Fixed B s b t (!b) [l,[],[]] [[],[],l] := by
  simpa using delayPart (l:=l) (r:=[]) (b:=b) (by simpa) (by simpa using h)

theorem cutRun (a : Run B s b t c (l::L)) :
    layer B b l ∧ Route B s (go s l) l ∧ Run B (go s l) (!b) t c L := by
  have v := routeCut (l:=l) (r:=L.flatten) a.route
  exact ⟨a.matching.1,v.1,a.matching.2,a.phase,v.2⟩

theorem Fixed.crossTwo (a : Run B s b t c L) :
    Fixed B s b t c (L++pads 1) (pads 1++L) := by
  induction L generalizing s b with
  | nil =>
    have x : s=t := a.route.ends
    have y : b=c := a.phase
    subst t;subst c;exact .stay (blank2 _ _ _)
  | cons l r ih =>
    obtain ⟨x,y,z⟩ := cutRun a
    exact ((Fixed.stay (Run.one x y)).app (ih z)).trans ((delayAll x y).app (.stay z))

theorem Fixed.crossPad (a : Run B s b t c L) (n : Nat) :
    Fixed B s b t c (L++pads n) (pads n++L) := by
  induction n with
  | zero => simpa [pads] using Fixed.stay a
  | succ n ih =>
    have e := (Fixed.crossTwo a).app (.stay (.pad B t c n))
    have f := (Fixed.stay (blank2 B s b)).app ih
    rw [List.append_assoc,List.append_assoc] at e
    exact e.trans f
#print axioms Fixed.crossPad

theorem runCut (h : Run B s b t c (L++R)) :
    Run B s b (go s L.flatten) (finish b L) L ∧
    Run B (go s L.flatten) (finish b L) t c R := by
  have x := h.route
  rw [List.flatten_append] at x
  have a := routeCut x
  have y := h.phase
  rw [finishAppend] at y
  have z : matchings B b L ∧ matchings B (finish b L) R := by
    have r := h.matching
    clear h x a y
    induction L generalizing b with
    | nil => exact ⟨trivial,r⟩
    | cons l L ih => exact ⟨⟨r.1,(ih r.2).1⟩,(ih r.2).2⟩
  exact ⟨⟨z.1,rfl,a.1⟩,z.2,y,a.2⟩

theorem unpad {n} (a : Run B s b t c (L++pads n)) : Run B s b t c L := by
  obtain ⟨x,y⟩ := runCut a
  have z := Run.pad B (go s L.flatten) (finish b L) n
  have e := y.route.ends.symm.trans z.route.ends
  have f := y.phase.symm.trans z.phase
  rw [e,f];exact x
theorem Padded.valid (a : Padded B s b t c L R) :
    Run B s b t c L ∧ Run B s b t c R := by
  obtain ⟨_,_,x⟩ := a
  exact ⟨unpad x.valid.1,unpad x.valid.2⟩

theorem Padded.app (a : Padded B s b t c L R) (k : Padded B t c u d M N) :
    Padded B s b u d (L++M) (R++N) := by
  obtain ⟨x,y⟩ := a.valid
  obtain ⟨v,w⟩ := k.valid
  obtain ⟨i,j,f⟩ := a
  obtain ⟨m,n,g⟩ := k
  have l := ((Fixed.crossPad v i).app (.stay (Run.pad B u d m)))
  have r := ((Fixed.crossPad w j).app (.stay (Run.pad B u d n)))
  have l' := (Fixed.stay x).app l
  have r' := (Fixed.stay y).app r
  have e := f.app g
  refine ⟨i+m,j+n,?_⟩
  simp only [List.append_assoc,padsAppend] at l' r' e ⊢
  exact l'.trans (e.trans r'.symm)

theorem Padded.idle (B s b) : Padded B s b s b [[],[]] [] :=
  ⟨0,1,.stay (blank2 _ _ _)⟩

#print axioms Padded.app
end Torque
