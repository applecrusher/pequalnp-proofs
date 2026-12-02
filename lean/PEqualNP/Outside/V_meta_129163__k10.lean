import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_129163__k10


lemma lLC {α:Type _} {a : α} {l:List α}:(a::l).length=l.length+1:=List.length_cons
lemma lLA {α:Type _} {l1 l2:List α}:(l1++l2).length=l1.length+l2.length:=List.length_append
lemma fUN {α:Type _} [DecidableEq α] {β : α->Sort _} {f:∀ a,β a} {a b : α} {v : β a} (h:b≠a):Function.update f a v b=f b:=Function.update_of_ne h v f
lemma fUS {α:Type _} [DecidableEq α] {β : α->Sort _} {f:∀ a,β a} {a : α} {v : β a}:Function.update f a v a=v:=Function.update_self a v f
lemma nAA (a b d:Nat):a+b+d=a+(b+d):=Nat.add_assoc a b d
lemma lMMp {α β γ:Type _} {g : β->γ} {f : α->β} {l:List α}:(l.map f).map g=l.map (g ∘ f):=List.map_map
lemma lGD {α:Type _} (l:List α) (d : α) {i:Nat} (h:l.length<=i):l.getD i d=d:=List.getD_eq_default l d h
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev BFn (n : ℕ) := (Fin n → Bool) → Bool
def q3 (gs:List Gate) (w:List Bool):List Bool :=
 gs.foldl (fun w g => w++[g.op.eval (g.inputs.map fun i => w.getD i false)]) w
lemma zd (gs gs':List Gate) (w:List Bool) :
   q3 (gs++gs') w=q3 gs' (q3 gs w):=by
 simp [q3,List.foldl_append]
lemma y1 (gs:List Gate):∀ w:List Bool,
   ∃ t:List Bool,q3 gs w=w++t/\t.length=gs.length:=by
 induction gs with
 | nil => intro w;exact ⟨[],by simp [q3],rfl⟩
 | cons g gs ih =>
   intro w
   obtain ⟨t,ht,hl⟩:=ih (w++[g.op.eval (g.inputs.map fun i => w.getD i false)])
   refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false)::t,?_,by simp [hl]⟩
   have:q3 (g::gs) w
       = q3 gs (w++[g.op.eval (g.inputs.map fun i => w.getD i false)]):=rfl
   rw [this,ht];simp
lemma qu (gs:List Gate) (w:List Bool) :
   (q3 gs w).length=w.length+gs.length:=by
 obtain ⟨t,ht,hl⟩:=y1 gs w
 rw [ht];simp [hl]
def Ok (g:Gate):Prop :=
 g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length<=2
lemma q8 {α:Type} (L:List α) (S d : α) (j : ℕ) (h:j≠L.length) :
   (L++[S]).getD j d=L.getD j d:=by
 by_cases hj:j < L.length
 . exact List.getD_append _ _ _ _ hj
 . rw [lGD _ _ (by simp;omega),lGD _ _ (by omega)]
lemma z0 {α:Type} (L:List α) (S d : α):(L++[S]).getD L.length d=S:=by
 simp
lemma z2 {α:Type} (L:List α) (S d : α) (k : ℕ) (h:L.length=k) :
   (L++[S]).getD k d=S:=by
 subst h;simp
def yb {n : ℕ} (L:List (Finset (Fin n))) (g:Gate):Finset (Fin n) :=
 (g.inputs.map fun a => L.getD a ∅).foldr (· ∪ ·) ∅
lemma q71 {n : ℕ} (l:List ℕ) (F : ℕ->Finset (Fin n)) (i:Fin n) :
   i ∈ (l.map F).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l,i ∈ F a:=by
 induction l with
 | nil => simp
 | cons b l ih => simp [ih]
lemma kf {n : ℕ} (L:List (Finset (Fin n))) (g:Gate) (i:Fin n) :
   i ∈ yb L g ↔ ∃ a ∈ g.inputs,i ∈ L.getD a ∅ :=
 q71 _ _ _
def zb {n : ℕ} (gs:List Gate) (L:List (Finset (Fin n))):List (Finset (Fin n)) :=
 gs.foldl (fun L g => L++[yb L g]) L
def qr (n : ℕ):List (Finset (Fin n)):=List.ofFn fun i:Fin n => {i}
def q207 {n : ℕ} (x y:Fin n->Bool) (L:List (Finset (Fin n))) (w w':List Bool):Prop :=
 L.length=w.length/\w.length=w'.length /\
   ∀ j : ℕ,(∀ i ∈ L.getD j ∅,x i=y i)->w.getD j false=w'.getD j false
lemma k6 {n : ℕ} (x y:Fin n->Bool) (gs:List Gate) :
   ∀ (L:List (Finset (Fin n))) (w w':List Bool),q207 x y L w w' ->
     q207 x y (zb gs L) (q3 gs w) (q3 gs w'):=by
 induction gs with
 | nil => intro L w w' h;exact h
 | cons g gs ih =>
   intro L w w' h
   obtain ⟨h1,h2,h3⟩:=h
   apply ih (L++[yb L g])
     (w++[g.op.eval (g.inputs.map fun i => w.getD i false)])
     (w'++[g.op.eval (g.inputs.map fun i => w'.getD i false)])
   refine ⟨by simp [h1],by simp [h2],?_⟩
   intro j hj
   by_cases hjl:j=L.length
   . subst hjl
     rw [z0] at hj
     rw [h1,z0,h2,z0]
     congr 1
     apply List.map_congr_left
     intro a ha
     exact h3 a (fun i hi => hj i ((kf L g i).2 ⟨a,ha,hi⟩))
   . rw [q8 _ _ _ _ hjl] at hj
     rw [q8 _ _ _ _ (by omega),q8 _ _ _ _ (by omega)]
     exact h3 j hj
lemma j4 {n : ℕ} (x y:Fin n->Bool) :
   q207 x y (qr n) (List.ofFn x) (List.ofFn y):=by
 refine ⟨by simp [qr],by simp,?_⟩
 intro j hj
 by_cases hjn:j < n
 . have hx:x ⟨j,hjn⟩=y ⟨j,hjn⟩:=hj _ (by simp [qr,hjn])
   simp [hjn,hx]
 . rw [lGD _ _ (by simp;omega),lGD _ _ (by simp;omega)]
def vg (g:Gate):Gate :=
 match g.op with
 | GateOp.not => ⟨GateOp.not,g.inputs.take 1⟩
 | _ => g
lemma q107 (g:Gate) (F : ℕ->Bool) :
   (vg g).op.eval ((vg g).inputs.map F)=g.op.eval (g.inputs.map F):=by
 obtain ⟨op,inputs⟩:=g
 cases op <;> simp only [vg]
 cases inputs <;> simp [GateOp.eval]
def NOk (g:Gate):Prop:=Ok g/\(g.op=GateOp.not->g.inputs.length<=1)
lemma q45 (g:Gate) (h:Ok g):NOk (vg g):=by
 obtain ⟨op,inputs⟩:=g
 obtain ⟨hop,hlen⟩:=h
 rcases hop with h | h | h
 . have:op=GateOp.and:=h
   subst this;exact ⟨⟨Or.inl rfl,hlen⟩,by simp [vg]⟩
 . have:op=GateOp.or:=h
   subst this;exact ⟨⟨Or.inr (Or.inl rfl),hlen⟩,by simp [vg]⟩
 . have:op=GateOp.not:=h
   subst this
   refine ⟨⟨Or.inr (Or.inr rfl),?_⟩,fun _ => ?_⟩ <;> simp [vg]
lemma jd (gs:List Gate):∀ w:List Bool,
   q3 (gs.map vg) w=q3 gs w:=by
 induction gs with
 | nil => intro w;rfl
 | cons g gs ih =>
   intro w
   have s1:q3 ((g::gs).map vg) w=q3 (gs.map vg)
       (w++[(vg g).op.eval ((vg g).inputs.map fun i => w.getD i false)]):=rfl
   have s2:q3 (g::gs) w
       = q3 gs (w++[g.op.eval (g.inputs.map fun i => w.getD i false)]):=rfl
   rw [s1,s2,q107,ih]
abbrev Stat:=Sum Bool ℕ
def ze (w:List Bool):Stat->Bool
 | Sum.inl c => c
 | Sum.inr j => w.getD j false
def qn (m : ℕ):Stat->Prop
 | Sum.inl _ => True
 | Sum.inr j => j < m
def wr (m : ℕ):List Stat->Option Gate × Stat
 | [] => (none,Sum.inl true)
 | Sum.inl c::_ => (none,Sum.inl (!c))
 | Sum.inr j::_ => (some ⟨GateOp.not,[j]⟩,Sum.inr m)
def ko (m : ℕ):List Stat->Option Gate × Stat
 | [] => (none,Sum.inl true)
 | [Sum.inl c] => (none,Sum.inl c)
 | [Sum.inr j] => (none,Sum.inr j)
 | [Sum.inl c,Sum.inl d] => (none,Sum.inl (c&&d))
 | [Sum.inl c,Sum.inr j] => (none,bif c then Sum.inr j else Sum.inl false)
 | [Sum.inr j,Sum.inl c] => (none,bif c then Sum.inr j else Sum.inl false)
 | [Sum.inr j,Sum.inr k] => (some ⟨GateOp.and,[j,k]⟩,Sum.inr m)
 | _ => (none,Sum.inl false)
def ji (m : ℕ):List Stat->Option Gate × Stat
 | [] => (none,Sum.inl false)
 | [Sum.inl c] => (none,Sum.inl c)
 | [Sum.inr j] => (none,Sum.inr j)
 | [Sum.inl c,Sum.inl d] => (none,Sum.inl (c||d))
 | [Sum.inl c,Sum.inr j] => (none,bif c then Sum.inl true else Sum.inr j)
 | [Sum.inr j,Sum.inl c] => (none,bif c then Sum.inl true else Sum.inr j)
 | [Sum.inr j,Sum.inr k] => (some ⟨GateOp.or,[j,k]⟩,Sum.inr m)
 | _ => (none,Sum.inl false)
def qg (op:GateOp) (m : ℕ) (ins:List Stat):Option Gate × Stat :=
 match op with
 | GateOp.and => ko m ins
 | GateOp.or => ji m ins
 | GateOp.not => wr m ins
 | _ => (none,Sum.inl false)
lemma q151 (op:GateOp) (m : ℕ) (ins:List Stat) :
   ∀ g ∈ (qg op m ins).1,Ok g:=by
 intro g hg
 cases op <;> simp only [qg] at hg
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨c,l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
     simp_all [ko, Ok]
   subst g
   simp
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨c,l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
     simp_all [ji, Ok]
   subst g
   simp
 . rcases ins with _ | ⟨a,l⟩ <;> (try cases a) <;>
     simp_all [wr, Ok]
   subst g
   simp
 . simp at hg
 . simp at hg
lemma jh (op:GateOp) (m : ℕ) (ins:List Stat)
   (hop:op=GateOp.and\/op=GateOp.or\/op=GateOp.not) (hlen:ins.length<=2)
   (hnot:op=GateOp.not->ins.length<=1) (hc:∃ c,Sum.inl c ∈ ins) :
   (qg op m ins).1=none:=by
 obtain ⟨c,hc⟩:=hc
 rcases hop with rfl | rfl | rfl
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨d,l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
     simp_all [qg,ko]
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨d,l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
     simp_all [qg,ji]
 . have:=hnot rfl
   rcases ins with _ | ⟨a,_ | ⟨b,l⟩⟩ <;> (try cases a) <;> simp_all [qg,wr]
lemma kn (op:GateOp) (hop:op=GateOp.and\/op=GateOp.or\/op=GateOp.not)
   (w:List Bool) (ins:List Stat) (hlen:ins.length<=2)
   (hv:∀ s ∈ ins,qn w.length s) :
   qn (w.length+(qg op w.length ins).1.toList.length) (qg op w.length ins).2 /\
   ze (q3 (qg op w.length ins).1.toList w) (qg op w.length ins).2
     = op.eval (ins.map (ze w)):=by
 rcases hop with rfl | rfl | rfl
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨d,l⟩⟩⟩
   . simp [qg,ko,qn,ze,GateOp.eval]
   . cases a <;> simp_all [qg,ko,qn,ze,GateOp.eval,q3]
   . cases a <;> cases b <;> (rename_i c e; cases c) <;> cases e <;>
       simp_all [qg,ko,qn,ze,GateOp.eval,q3]
   . simp at hlen
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨d,l⟩⟩⟩
   . simp [qg,ji,qn,ze,GateOp.eval]
   . cases a <;> simp_all [qg,ji,qn,ze,GateOp.eval,q3]
   . cases a <;> cases b <;> (rename_i c e; cases c) <;> cases e <;>
       simp_all [qg,ji,qn,ze,GateOp.eval,q3]
   . simp at hlen
 . rcases ins with _ | ⟨a,l⟩
   . simp [qg,wr,qn,ze,GateOp.eval]
   . cases a <;> simp_all [qg,wr,qn,ze,GateOp.eval,q3]
def qa (n : ℕ) (acc:List Stat × List Gate) (g:Gate):List Stat × List Gate :=
 (acc.1++[(qg g.op (n+acc.2.length)
     (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2],
   acc.2++(qg g.op (n+acc.2.length)
     (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList)
def elim (n : ℕ) (gs:List Gate) (acc:List Stat × List Gate):List Stat × List Gate :=
 gs.foldl (qa n) acc
lemma k4 (n : ℕ) (g:Gate) (gs:List Gate) (acc:List Stat × List Gate) :
   elim n (g::gs) acc=elim n gs (qa n acc g):=rfl
lemma jz (n : ℕ) (pre post:List Gate) (acc:List Stat × List Gate) :
   elim n (pre++post) acc=elim n post (elim n pre acc):=by
 simp [elim,List.foldl_append]
lemma q50 (n : ℕ) (gs:List Gate):∀ acc:List Stat × List Gate,
   (elim n gs acc).1.length=acc.1.length+gs.length:=by
 induction gs with
 | nil => intro acc;rfl
 | cons g gs ih =>
   intro acc
   rw [k4,ih]
   simp only [qa,lLA,lLC,List.length_nil]
   omega
lemma wy (n k : ℕ) (d:Stat) (gs:List Gate):∀ acc:List Stat × List Gate,
   k < acc.1.length->(elim n gs acc).1.getD k d=acc.1.getD k d:=by
 induction gs with
 | nil => intro acc _;rfl
 | cons g gs ih =>
   intro acc hk
   rw [k4,ih (qa n acc g) (by simp [qa];omega)]
   exact q8 _ _ _ _ (by omega)
lemma y2 {α:Type} (o:Option α):o.toList.length<=1:=by
 cases o <;> simp
lemma q156 (n : ℕ) (gs:List Gate):∀ acc:List Stat × List Gate,
   (∀ g ∈ acc.2,Ok g)->∀ g ∈ (elim n gs acc).2,Ok g:=by
 induction gs with
 | nil => intro acc h;exact h
 | cons g gs ih =>
   intro acc h
   apply ih (qa n acc g)
   intro g' hg'
   rcases List.mem_append.1 hg' with h1 | h1
   . exact h g' h1
   . exact q151 _ _ _ g' (by simpa using h1)
lemma q29 (n : ℕ) (gs:List Gate):∀ acc:List Stat × List Gate,
   (elim n gs acc).2.length<=acc.2.length+gs.length:=by
 induction gs with
 | nil => intro acc;simp [elim]
 | cons g gs ih =>
   intro acc
   have h1:=ih (qa n acc g)
   have h2:(qa n acc g).2.length<=acc.2.length+1:=by
     simp only [qa,lLA]
     have:=y2 (qg g.op (n+acc.2.length)
       (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
     omega
   rw [k4,lLC];omega
lemma zt (n k : ℕ) (gs:List Gate):∀ acc:List Stat × List Gate,
   (∀ g ∈ gs,NOk g)->k < acc.1.length->(∃ c,acc.1.getD k (Sum.inl false)=Sum.inl c) ->
   (∃ g ∈ gs,k ∈ g.inputs)->(elim n gs acc).2.length+1<=acc.2.length+gs.length:=by
 induction gs with
 | nil => intro acc _ _ _ h;obtain ⟨g,hg,_⟩:=h;simp at hg
 | cons g gs ih =>
   intro acc hok hk hc hex
   rw [k4,lLC]
   by_cases hkg:k ∈ g.inputs
   . obtain ⟨c,hc⟩:=hc
     have hnok:=hok g List.mem_cons_self
     have hnone:(qg g.op (n+acc.2.length)
         (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1=none:=by
       apply jh
       . exact hnok.1.1
       . simpa using hnok.1.2
       . intro h;simpa using hnok.2 h
       . exact ⟨c,List.mem_map.2 ⟨k,hkg,hc⟩⟩
     have h2:(qa n acc g).2.length=acc.2.length:=by
       show (acc.2++(qg g.op (n+acc.2.length)
         (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList).length=_
       rw [hnone];simp
     have:=q29 n gs (qa n acc g)
     omega
   . have hex':∃ g' ∈ gs,k ∈ g'.inputs:=by
       obtain ⟨g',hg',hk'⟩:=hex
       rcases List.mem_cons.1 hg' with rfl | h
       . exact absurd hk' hkg
       . exact ⟨g',h,hk'⟩
     have h1:=ih (qa n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
       (by simp [qa];omega)
       (by
         obtain ⟨c,hc⟩:=hc
         refine ⟨c,?_⟩
         simp only [qa]
         rw [q8 _ _ _ _ (by omega)];exact hc)
       hex'
     have h2:(qa n acc g).2.length<=acc.2.length+1:=by
       simp only [qa,lLA]
       have:=y2 (qg g.op (n+acc.2.length)
         (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
       omega
     omega
lemma km {m m' : ℕ} (h:m<=m'):∀ s:Stat,qn m s->qn m' s
 | Sum.inl _,_ => trivial
 | Sum.inr _,hj => lt_of_lt_of_le hj h
lemma jg (w t:List Bool):∀ s:Stat,qn w.length s ->
   ze (w++t) s=ze w s
 | Sum.inl _,_ => rfl
 | Sum.inr _,hj => List.getD_append _ _ _ _ hj
def Inv (n : ℕ) (y:List Bool) (w:List Bool) (acc:List Stat × List Gate):Prop :=
 acc.1.length=w.length/\∀ i : ℕ,
   qn (n+acc.2.length) (acc.1.getD i (Sum.inl false)) /\
   ze (q3 acc.2 y) (acc.1.getD i (Sum.inl false))=w.getD i false
lemma j7 (n : ℕ) (y:List Bool) (hy:y.length=n) (gs:List Gate) :
   ∀ (w:List Bool) (acc:List Stat × List Gate),(∀ g ∈ gs,Ok g)->Inv n y w acc ->
     Inv n y (q3 gs w) (elim n gs acc):=by
 induction gs with
 | nil => intro w acc _ h;exact h
 | cons g gs ih =>
   intro w acc hok h
   apply ih (w++[g.op.eval (g.inputs.map fun i => w.getD i false)]) (qa n acc g)
     (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
   obtain ⟨hl,hi⟩:=h
   set w':=q3 acc.2 y with hw'
   have lw':w'.length=n+acc.2.length:=by rw [hw',qu,hy]
   set ins:=g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
   have hgok:=hok g List.mem_cons_self
   have hs:=kn g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
     (by
       intro s hs
       obtain ⟨a,_,rfl⟩:=List.mem_map.1 hs
       rw [lw'];exact (hi a).1)
   rw [lw'] at hs
   set r:=qg g.op (n+acc.2.length) ins with hr
   have hvals:ins.map (ze w')=g.inputs.map fun i => w.getD i false:=by
     rw [hins,lMMp]
     apply List.map_congr_left
     intro a _
     exact (hi a).2
   have hnew:q3 (acc.2++r.1.toList) y=q3 r.1.toList w':=by
     rw [zd]
   obtain ⟨t,ht,_⟩:=y1 r.1.toList w'
   refine ⟨by simp [qa,hl],?_⟩
   intro i
   show qn (n+(acc.2++r.1.toList).length) ((acc.1++[r.2]).getD i (Sum.inl false)) /\
     ze (q3 (acc.2++r.1.toList) y) ((acc.1++[r.2]).getD i (Sum.inl false))=_
   rw [hnew,lLA,← nAA]
   by_cases hil:i=acc.1.length
   . subst hil
     rw [z0,hl,z0]
     exact ⟨hs.1,by rw [hs.2,hvals]⟩
   . rw [q8 _ _ _ _ hil,q8 _ _ _ _ (by omega)]
     refine ⟨km (by omega) _ (hi i).1,?_⟩
     rw [ht,jg _ _ _ (by rw [lw'];exact (hi i).1)]
     exact (hi i).2
def qd (n : ℕ) (b:Bool):List Stat :=
 List.ofFn (fun i:Fin n => Sum.inr (i : ℕ))++[Sum.inl b]
lemma kp (n : ℕ) (b:Bool) :
   (qd n b).getD n (Sum.inl false)=Sum.inl b :=
 z2 _ _ _ _ (by simp)
lemma q159 (n : ℕ) (b:Bool) (y:Fin n->Bool) :
   Inv n (List.ofFn y) (List.ofFn y++[b]) (qd n b,[]):=by
 refine ⟨by simp [qd],?_⟩
 intro i
 have l1:(List.ofFn (fun i:Fin n => (Sum.inr (i : ℕ):Stat))).length=n:=by simp
 have l2:(List.ofFn y).length=n:=by simp
 by_cases hin:i=n
 . subst hin
   simp only [qd]
   rw [z2 _ _ _ _ l1,z2 _ _ _ _ l2]
   exact ⟨trivial,rfl⟩
 . simp only [qd]
   rw [q8 _ _ _ _ (by omega),q8 _ _ _ _ (by omega)]
   by_cases hlt:i < n
   . simp [hlt,qn,ze,q3]
   . rw [lGD _ _ (by omega),lGD _ _ (by omega)]
     exact ⟨trivial,rfl⟩
lemma q134 (n : ℕ) (y:Fin n->Bool) (b:Bool) :
   List.ofFn (Fin.snoc y b:Fin (n+1)->Bool)=List.ofFn y++[b]:=by
 rw [List.ofFn_succ']
 simp
lemma jr (n : ℕ) (gs:List Gate):∀ L:List (Finset (Fin (n+1))),
   (∀ g ∈ gs,n ∉ g.inputs)->(∀ j : ℕ,j≠n->Fin.last n ∉ L.getD j ∅) ->
   ∀ j : ℕ,j≠n->Fin.last n ∉ (zb gs L).getD j ∅:=by
 induction gs with
 | nil => intro L _ h;exact h
 | cons g gs ih =>
   intro L hno h
   apply ih (L++[yb L g]) (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg'))
   intro j hj
   by_cases hjl:j=L.length
   . subst hjl
     rw [z0]
     intro hmem
     obtain ⟨a,ha,hia⟩:=(kf L g _).1 hmem
     exact h a (fun e => hno g List.mem_cons_self (e ▸ ha)) hia
   . rw [q8 _ _ _ _ hjl];exact h j hj
lemma q74 (m j : ℕ) (h:j < m) :
   (qr m).getD j ∅={⟨j,h⟩}:=by
 simp [qr,h]
lemma yi (n : ℕ):∀ j : ℕ,j≠n ->
   Fin.last n ∉ (qr (n+1)).getD j ∅:=by
 intro j hj
 by_cases hlt:j < n+1
 . have e:(qr (n+1)).getD j ∅={⟨j,hlt⟩}:=q74 (n+1) j hlt
   rw [e,Finset.mem_singleton]
   intro e'
   exact hj (by have:=congrArg Fin.val e';simpa using this.symm)
 . rw [lGD _ _ (by simp [qr];omega)];simp
lemma q115 (n : ℕ) (f:(Fin (n+1)->Bool)->Bool) (b:Bool) (s : ℕ)
   (hdep:∃ x:Fin (n+1)->Bool,f (Function.update x (Fin.last n) (!x (Fin.last n)))≠f x)
   (hnc:∃ y y':Fin n->Bool,f (Fin.snoc y b)≠f (Fin.snoc y' b))
   (h:HasCircuitSize (n+1) f s) :
   ∃ s',s'+1<=s/\HasCircuitSize n (fun y:Fin n->Bool => f (Fin.snoc y b)) s':=by
 obtain ⟨C,ok,hsz,hev⟩:=h
 have hsz':C.gates.length<=s:=hsz
 set gs:=C.gates.map vg with hgs
 have hnok:∀ g ∈ gs,NOk g:=by
   intro g hg
   obtain ⟨g0,hg0,rfl⟩:=List.mem_map.1 hg
   exact q45 g0 (ok g0 hg0)
 have hevg:∀ x:Fin (n+1)->Bool,(q3 gs (List.ofFn x)).getD C.output false=f x:=by
   intro x
   rw [hgs,jd,← hev x];rfl
 set acc:=elim n gs (qd n b,[]) with hacc
 have hinv:∀ y:Fin n->Bool,
     Inv n (List.ofFn y) (q3 gs (List.ofFn (Fin.snoc y b:Fin (n+1)->Bool))) acc:=by
   intro y
   rw [q134]
   exact j7 n _ (by simp) gs _ _ (fun g hg => (hnok g hg).1) (q159 n b y)
 have hval:∀ y:Fin n->Bool,
     ze (q3 acc.2 (List.ofFn y)) (acc.1.getD C.output (Sum.inl false))
       = f (Fin.snoc y b):=by
   intro y
   rw [((hinv y).2 C.output).2,hevg]
 cases hst:acc.1.getD C.output (Sum.inl false) with
 | inl c =>
   exfalso
   obtain ⟨y,y',hne⟩:=hnc
   apply hne
   rw [← hval y,← hval y',hst];rfl
 | inr j =>
   have hlen:acc.2.length+1<=s:=by
     by_cases hread:∃ g ∈ gs,n ∈ g.inputs
     . have:=zt n n gs (qd n b,[]) hnok (by simp [qd])
         ⟨b,z2 _ _ _ _ (by simp)⟩ hread
       rw [← hacc] at this
       have hl:gs.length=C.gates.length:=by simp [hgs]
       simp only [List.length_nil,zero_add] at this
       omega
     . exfalso
       push Not at hread
       have hout:C.output≠n:=by
         intro e
         rw [e,hacc,wy n n _ gs _ (by simp [qd])] at hst
         have hb:(qd n b).getD n (Sum.inl false)=Sum.inl b :=
           z2 _ _ _ _ (by simp)
         rw [show ((qd n b,([]:List Gate))).1=qd n b from rfl,hb] at hst
         cases hst
       obtain ⟨x,hx⟩:=hdep
       apply hx
       have hns:=jr n gs (qr (n+1)) hread (yi n) C.output hout
       have hag:=(k6 (Function.update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
         (j4 _ _)).2.2 C.output (by
           intro k hk
           have:k≠Fin.last n:=fun e => hns (e ▸ hk)
           simp [fUN this])
       rw [← hevg,← hevg]
       exact hag
   refine ⟨acc.2.length,hlen,⟨acc.2,j⟩,q156 n gs _ (by simp),le_refl _,?_⟩
   intro y
   have:=hval y
   rw [hst] at this
   exact this

def wmap (n m : ℕ) (π:Fin n->Fin m) (w : ℕ) : ℕ :=
 if h:w < n then (π ⟨w,h⟩ : ℕ) else w - n+m
def jt (n m : ℕ) (π:Fin n->Fin m) (g:Gate):Gate :=
 ⟨g.op,g.inputs.map (wmap n m π)⟩
def q174 (n m : ℕ) (π:Fin n->Fin m) (C:Circuit):Circuit :=
 ⟨C.gates.map (jt n m π),wmap n m π C.output⟩
def step (w:List Bool) (g:Gate):List Bool :=
 w++[g.op.eval (g.inputs.map fun i => w.getD i false)]
def Rel (n m : ℕ) (π:Fin n->Fin m) (W W':List Bool):Prop :=
 n<=W.length/\W'.length+n=W.length+m /\
   ∀ w : ℕ,W'.getD (wmap n m π w) false=W.getD w false
lemma q182 (n m : ℕ) (π:Fin n->Fin m) (W W':List Bool) (g:Gate)
   (h:Rel n m π W W'):Rel n m π (step W g) (step W' (jt n m π g)):=by
 obtain ⟨h1,h2,h3⟩:=h
 have hv:(jt n m π g).op.eval
     ((jt n m π g).inputs.map fun i => W'.getD i false)
     = g.op.eval (g.inputs.map fun i => W.getD i false):=by
   simp only [jt,lMMp]
   congr 1
   apply List.map_congr_left
   intro a _
   exact h3 a
 refine ⟨by simp [step];omega,by simp [step];omega,?_⟩
 intro w
 simp only [step,hv]
 rcases Nat.lt_trichotomy w W.length with hw | hw | hw
 . have hlt:wmap n m π w < W'.length:=by
     unfold wmap
     split
     . have:=(π ⟨w,by assumption⟩).2;omega
     . omega
   rw [List.getD_append _ _ _ _ hlt,List.getD_append _ _ _ _ hw]
   exact h3 w
 . have he:wmap n m π w=W'.length:=by
     unfold wmap
     split
     . omega
     . omega
   rw [he,hw,z0,z0]
 . have hge:W'.length+1<=wmap n m π w:=by
     unfold wmap
     split
     . omega
     . omega
   rw [lGD _ _ (by simp;omega),lGD _ _ (by simp;omega)]
lemma q184 (n m : ℕ) (π:Fin n->Fin m) (gs:List Gate) :
   ∀ W W':List Bool,Rel n m π W W' ->
     Rel n m π (gs.foldl step W) ((gs.map (jt n m π)).foldl step W'):=by
 induction gs with
 | nil => intro W W' h;exact h
 | cons g gs ih =>
   intro W W' h
   exact ih _ _ (q182 n m π W W' g h)
lemma q183 (n m : ℕ) (π:Fin n->Fin m) (x:Fin m->Bool) :
   Rel n m π (List.ofFn (x ∘ π)) (List.ofFn x):=by
 refine ⟨by simp,by simp;omega,?_⟩
 intro w
 unfold wmap
 split
 . rename_i hw
   rw [List.getD_eq_getElem _ _ (by simp),List.getD_eq_getElem _ _ (by simpa using hw)]
   simp
 . rename_i hw
   rw [lGD _ _ (by simp),lGD _ _ (by simp;omega)]
lemma yn {n m : ℕ} (π:Fin n->Fin m) (h:(Fin n->Bool)->Bool) (s : ℕ)
   (hc:HasCircuitSize n h s):HasCircuitSize m (fun x => h (x ∘ π)) s:=by
 obtain ⟨C,ok,hsz,hev⟩:=hc
 refine ⟨q174 n m π C,?_,?_,?_⟩
 . intro g hg
   obtain ⟨g0,hg0,rfl⟩:=List.mem_map.1 hg
   exact ⟨(ok g0 hg0).1,by simpa [jt] using (ok g0 hg0).2⟩
 . simpa [q174,Circuit.size] using hsz
 . intro x
   show _=h (x ∘ π)
   rw [← hev (x ∘ π)]
   have:=(q184 n m π C.gates _ _ (q183 n m π x)).2.2 C.output
   exact this
lemma ks (n : ℕ) (p:Fin (n+1)) (x:Fin (n+1)->Bool) (b:Bool) :
   (Fin.snoc (fun j:Fin n => x (Equiv.swap p (Fin.last n) j.castSucc)) b :
       Fin (n+1)->Bool) ∘ (Equiv.swap p (Fin.last n))
     = Function.update x p b:=by
 funext j
 simp only [Function.comp_apply]
 by_cases hj:j=p
 . subst hj
   rw [Equiv.swap_apply_left,Fin.snoc_last,fUS]
 . have hl:Equiv.swap p (Fin.last n) j≠Fin.last n:=by
     intro e
     apply hj
     have:=congrArg (Equiv.swap p (Fin.last n)) e
     rwa [Equiv.swap_apply_self,Equiv.swap_apply_right] at this
   obtain ⟨t,ht⟩:=Fin.exists_castSucc_eq.2 hl
   rw [← ht,Fin.snoc_castSucc,ht,Equiv.swap_apply_self,fUN hj]
lemma q70 (n : ℕ) (f:(Fin (n+1)->Bool)->Bool) (p:Fin (n+1)) (b:Bool) (s : ℕ)
   (hdep:∃ x:Fin (n+1)->Bool,f (Function.update x p (!x p))≠f x)
   (hnc:∃ x y:Fin (n+1)->Bool,
     f (Function.update x p b)≠f (Function.update y p b))
   (h:HasCircuitSize (n+1) f s) :
   ∃ s' : ℕ,s'+1<=s /\
     HasCircuitSize (n+1) (fun x => f (Function.update x p b)) s':=by
 set σ:Equiv.Perm (Fin (n+1)):=Equiv.swap p (Fin.last n) with hσ
 have hg:HasCircuitSize (n+1) (fun x => f (x ∘ σ)) s:=yn (⇑σ) f s h
 have hss:∀ x:Fin (n+1)->Bool,(x ∘ σ) ∘ σ=x:=by
   intro x;funext j;simp [hσ,Equiv.swap_apply_self]
 have hsl : σ.symm (Fin.last n)=p:=by
   rw [hσ,Equiv.symm_swap,Equiv.swap_apply_right]
 have hdep':∃ x:Fin (n+1)->Bool,
     (fun x => f (x ∘ σ)) (Function.update x (Fin.last n) (!x (Fin.last n)))
       ≠ (fun x => f (x ∘ σ)) x:=by
   obtain ⟨x0,hx0⟩:=hdep
   refine ⟨x0 ∘ σ,?_⟩
   simp only
   rw [Function.update_comp_equiv,hsl,hss]
   have:(x0 ∘ ⇑σ) (Fin.last n)=x0 p:=by simp [hσ,Equiv.swap_apply_right]
   rw [this];exact hx0
 have hnc':∃ y y':Fin n->Bool,
     (fun x => f (x ∘ σ)) (Fin.snoc y b)≠(fun x => f (x ∘ σ)) (Fin.snoc y' b):=by
   obtain ⟨x,y,hxy⟩:=hnc
   refine ⟨fun j => x (σ j.castSucc),fun j => y (σ j.castSucc),?_⟩
   simp only
   rw [ks,ks]
   exact hxy
 obtain ⟨s',hs,h'⟩:=q115 n _ b s hdep' hnc' hg
 refine ⟨s',hs,?_⟩
 have h'':=yn (fun j:Fin n => σ j.castSucc) _ s' h'
 have e:(fun x:Fin (n+1)->Bool =>
     (fun y:Fin n->Bool => (fun x => f (x ∘ σ)) (Fin.snoc y b))
       (x ∘ fun j:Fin n => σ j.castSucc))
     = fun x => f (Function.update x p b):=by
   funext x
   simp only
   exact congrArg f (ks n p x b)
 rw [e] at h''
 exact h''


def fix {n : ℕ} (f : BFn n) (p : Fin n) (b : Bool) : BFn n :=
  fun x => f (Function.update x p b)

def depends {n : ℕ} (f : BFn n) (p : Fin n) : Prop :=
  ∃ x : Fin n → Bool, fix f p (!x p) x ≠ f x

def nonconstant {n : ℕ} (f : BFn n) : Prop :=
  ∃ x y : Fin n → Bool, f x ≠ f y

namespace Leaf927
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev BFn (n : ℕ) := (Fin n → Bool) → Bool


def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wiresFrom_append (gs gs' : List Gate) (w : List Bool) :
    wiresFrom (gs ++ gs') w = wiresFrom gs' (wiresFrom gs w) := by
  simp [wiresFrom, List.foldl_append]

theorem wiresFrom_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    have : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [this, ht]; simp

theorem length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_prefix gs w
  rw [ht]; simp [hl]

theorem getD_wiresFrom (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (wiresFrom gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := wiresFrom_prefix gs w
  rw [ht, List.getD_append _ _ _ _ h]

def Ok (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

theorem getD_snoc_len {α : Type} (L : List α) (S d : α) (k : ℕ) (h : L.length = k) :
    (L ++ [S]).getD k d = S := by
  subst h; simp

def gateSupp {n : ℕ} (L : List (Finset (Fin n))) (g : Gate) : Finset (Fin n) :=
  (g.inputs.map fun a => L.getD a ∅).foldr (· ∪ ·) ∅

theorem mem_foldr_union {n : ℕ} (l : List ℕ) (F : ℕ → Finset (Fin n)) (i : Fin n) :
    i ∈ (l.map F).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l, i ∈ F a := by
  induction l with
  | nil => simp
  | cons b l ih => simp [ih]

theorem mem_gateSupp {n : ℕ} (L : List (Finset (Fin n))) (g : Gate) (i : Fin n) :
    i ∈ gateSupp L g ↔ ∃ a ∈ g.inputs, i ∈ L.getD a ∅ :=
  mem_foldr_union _ _ _

def suppsFrom {n : ℕ} (gs : List Gate) (L : List (Finset (Fin n))) : List (Finset (Fin n)) :=
  gs.foldl (fun L g => L ++ [gateSupp L g]) L

def inputSupps (n : ℕ) : List (Finset (Fin n)) := List.ofFn fun i : Fin n => {i}

def Agree {n : ℕ} (x y : Fin n → Bool) (L : List (Finset (Fin n))) (w w' : List Bool) : Prop :=
  L.length = w.length ∧ w.length = w'.length ∧
    ∀ j : ℕ, (∀ i ∈ L.getD j ∅, x i = y i) → w.getD j false = w'.getD j false

theorem agree_wiresFrom {n : ℕ} (x y : Fin n → Bool) (gs : List Gate) :
    ∀ (L : List (Finset (Fin n))) (w w' : List Bool), Agree x y L w w' →
      Agree x y (suppsFrom gs L) (wiresFrom gs w) (wiresFrom gs w') := by
  induction gs with
  | nil => intro L w w' h; exact h
  | cons g gs ih =>
    intro L w w' h
    obtain ⟨h1, h2, h3⟩ := h
    apply ih (L ++ [gateSupp L g])
      (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
      (w' ++ [g.op.eval (g.inputs.map fun i => w'.getD i false)])
    refine ⟨by simp [h1], by simp [h2], ?_⟩
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq] at hj
      rw [h1, getD_snoc_eq, h2, getD_snoc_eq]
      congr 1
      apply List.map_congr_left
      intro a ha
      exact h3 a (fun i hi => hj i ((mem_gateSupp L g i).2 ⟨a, ha, hi⟩))
    · rw [getD_snoc_ne _ _ _ _ hjl] at hj
      rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
      exact h3 j hj

theorem agree_inputs {n : ℕ} (x y : Fin n → Bool) :
    Agree x y (inputSupps n) (List.ofFn x) (List.ofFn y) := by
  refine ⟨by simp [inputSupps], by simp, ?_⟩
  intro j hj
  by_cases hjn : j < n
  · have hx : x ⟨j, hjn⟩ = y ⟨j, hjn⟩ := hj _ (by simp [inputSupps, hjn])
    simp [hjn, hx]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

def Cnt {n : ℕ} (t : ℕ) (L : List (Finset (Fin n))) : Prop :=
  ∀ W : Finset ℕ, (W.biUnion fun j => L.getD j ∅).card ≤ t + W.card

theorem cnt_inputs {n : ℕ} : Cnt 0 (inputSupps n) := by
  intro W
  refine le_trans Finset.card_biUnion_le ?_
  rw [zero_add, Finset.card_eq_sum_ones]
  apply Finset.sum_le_sum
  intro j _
  by_cases hjn : j < n
  · simp [inputSupps, hjn]
  · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp

theorem cnt_step {n : ℕ} (t : ℕ) (L : List (Finset (Fin n))) (g : Gate) (hg : g.inputs.length ≤ 2)
    (h : Cnt t L) : Cnt (t + 1) (L ++ [gateSupp L g]) := by
  intro W
  by_cases hW : L.length ∈ W
  · have hsub : (W.biUnion fun j => (L ++ [gateSupp L g]).getD j ∅)
        ⊆ ((W.erase L.length ∪ g.inputs.toFinset).biUnion fun j => L.getD j ∅) := by
      intro i hi
      rw [Finset.mem_biUnion] at hi ⊢
      obtain ⟨j, hjW, hij⟩ := hi
      by_cases hjl : j = L.length
      · subst hjl
        rw [getD_snoc_eq] at hij
        obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g i).1 hij
        exact ⟨a, Finset.mem_union_right _ (List.mem_toFinset.2 ha), hia⟩
      · rw [getD_snoc_ne _ _ _ _ hjl] at hij
        exact ⟨j, Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hjl, hjW⟩), hij⟩
    have hc1 : (W.erase L.length ∪ g.inputs.toFinset).card ≤ (W.card - 1) + 2 := by
      refine le_trans (Finset.card_union_le _ _) ?_
      rw [Finset.card_erase_of_mem hW]
      exact Nat.add_le_add_left (le_trans (List.toFinset_card_le _) hg) _
    have hWpos : 1 ≤ W.card := Finset.card_pos.2 ⟨_, hW⟩
    have := h (W.erase L.length ∪ g.inputs.toFinset)
    have := Finset.card_le_card hsub
    omega
  · have heq : (W.biUnion fun j => (L ++ [gateSupp L g]).getD j ∅)
        = (W.biUnion fun j => L.getD j ∅) := by
      apply Finset.biUnion_congr rfl
      intro j hj
      exact getD_snoc_ne _ _ _ _ (fun e => hW (e ▸ hj))
    rw [heq]
    have := h W
    omega

theorem cnt_suppsFrom {n : ℕ} (gs : List Gate) : ∀ (t : ℕ) (L : List (Finset (Fin n))),
    (∀ g ∈ gs, Ok g) → Cnt t L → Cnt (t + gs.length) (suppsFrom gs L) := by
  induction gs with
  | nil => intro t L _ h; exact h
  | cons g gs ih =>
    intro t L hok h
    have := ih (t + 1) (L ++ [gateSupp L g]) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
      (cnt_step t L g (hok g List.mem_cons_self).2 h)
    rw [List.length_cons, show t + (gs.length + 1) = t + 1 + gs.length by omega]
    exact this

theorem dep_lower_set (n : ℕ) (f : (Fin n → Bool) → Bool) (T : Finset (Fin n))
    (hdep : ∀ i ∈ T, ∃ x : Fin n → Bool, f (Function.update x i (!x i)) ≠ f x)
    (s : ℕ) (h : HasCircuitSize n f s) : T.card ≤ s + 1 := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set S := (suppsFrom C.gates (inputSupps n)).getD C.output ∅ with hS
  have hall : T ⊆ S := by
    intro i hiT
    by_contra hi
    obtain ⟨x, hx⟩ := hdep i hiT
    apply hx
    have hag := (agree_wiresFrom (Function.update x i (!x i)) x C.gates _ _ _
      (agree_inputs _ _)).2.2 C.output (by
        intro k hk
        have : k ≠ i := fun e => hi (e ▸ hk)
        simp [Function.update_of_ne this])
    rw [← hev, ← hev]
    exact hag
  have hc := cnt_suppsFrom C.gates 0 (inputSupps n) ok cnt_inputs {C.output}
  simp only [Finset.singleton_biUnion, Finset.card_singleton, zero_add] at hc
  rw [← hS] at hc
  have := Finset.card_le_card hall
  omega

def normGate (g : Gate) : Gate :=
  match g.op with
  | GateOp.not => ⟨GateOp.not, g.inputs.take 1⟩
  | _ => g

theorem normGate_eval (g : Gate) (F : ℕ → Bool) :
    (normGate g).op.eval ((normGate g).inputs.map F) = g.op.eval (g.inputs.map F) := by
  obtain ⟨op, inputs⟩ := g
  cases op <;> simp only [normGate]
  cases inputs <;> simp [GateOp.eval]

def NOk (g : Gate) : Prop := Ok g ∧ (g.op = GateOp.not → g.inputs.length ≤ 1)

theorem normGate_nok (g : Gate) (h : Ok g) : NOk (normGate g) := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := h
  rcases hop with h | h | h
  · have : op = GateOp.and := h
    subst this; exact ⟨⟨Or.inl rfl, hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.or := h
    subst this; exact ⟨⟨Or.inr (Or.inl rfl), hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.not := h
    subst this
    refine ⟨⟨Or.inr (Or.inr rfl), ?_⟩, fun _ => ?_⟩ <;> simp [normGate] <;> omega

theorem wiresFrom_norm (gs : List Gate) : ∀ w : List Bool,
    wiresFrom (gs.map normGate) w = wiresFrom gs w := by
  induction gs with
  | nil => intro w; rfl
  | cons g gs ih =>
    intro w
    have s1 : wiresFrom ((g :: gs).map normGate) w = wiresFrom (gs.map normGate)
        (w ++ [(normGate g).op.eval ((normGate g).inputs.map fun i => w.getD i false)]) := rfl
    have s2 : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [s1, s2, normGate_eval, ih]

abbrev Stat := Sum Bool ℕ

def statVal (w : List Bool) : Stat → Bool
  | Sum.inl c => c
  | Sum.inr j => w.getD j false

def statValid (m : ℕ) : Stat → Prop
  | Sum.inl _ => True
  | Sum.inr j => j < m

def simpNot (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | Sum.inl c :: _ => (none, Sum.inl (!c))
  | Sum.inr j :: _ => (some ⟨GateOp.not, [j]⟩, Sum.inr m)

def simpAnd (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c && d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.and, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simpOr (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl false)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c || d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.or, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simplify (op : GateOp) (m : ℕ) (ins : List Stat) : Option Gate × Stat :=
  match op with
  | GateOp.and => simpAnd m ins
  | GateOp.or => simpOr m ins
  | GateOp.not => simpNot m ins
  | _ => (none, Sum.inl false)

def CleanG (m : ℕ) (g : Gate) : Prop :=
  (g.op = GateOp.not ∧ ∃ j, j < m ∧ g.inputs = [j]) ∨
  ((g.op = GateOp.and ∨ g.op = GateOp.or) ∧ ∃ j k, j < m ∧ k < m ∧ g.inputs = [j, k])

theorem cleanG_lt {m : ℕ} {g : Gate} (h : CleanG m g) : ∀ a ∈ g.inputs, a < m := by
  rcases h with ⟨_, j, hj, hin⟩ | ⟨_, j, k, hj, hk, hin⟩
  · intro a ha; simp [hin] at ha; omega
  · intro a ha; simp [hin] at ha; rcases ha with rfl | rfl <;> omega

def CleanL (n : ℕ) (gs : List Gate) : Prop :=
  ∀ p g, gs[p]? = some g → CleanG (n + p) g

theorem simplify_ok (op : GateOp) (m : ℕ) (ins : List Stat) :
    ∀ g ∈ (simplify op m ins).1, Ok g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;>
      simp [simpNot] at hg <;> (subst hg; simp [Ok])
  · simp at hg
  · simp at hg

theorem simplify_clean (op : GateOp) (m : ℕ) (ins : List Stat)
    (hv : ∀ s ∈ ins, statValid m s) :
    ∀ g ∈ (simplify op m ins).1, CleanG m g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg
    subst hg
    exact Or.inr ⟨Or.inl rfl, _, _, hv (Sum.inr _) (by simp), hv (Sum.inr _) (by simp), rfl⟩
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg
    subst hg
    exact Or.inr ⟨Or.inr rfl, _, _, hv (Sum.inr _) (by simp), hv (Sum.inr _) (by simp), rfl⟩
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;> simp [simpNot] at hg
    subst hg
    exact Or.inl ⟨rfl, _, hv (Sum.inr _) (by simp), rfl⟩
  · simp at hg
  · simp at hg

theorem simplify_count (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (hc : ∃ c, Sum.inl c ∈ ins) :
    (simplify op m ins).1 = none := by
  obtain ⟨c, hc⟩ := hc
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpAnd]
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpOr]
  · have := hnot rfl
    rcases ins with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> (try cases a) <;> simp_all [simplify, simpNot]

theorem simplify_sound (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not)
    (w : List Bool) (ins : List Stat) (hlen : ins.length ≤ 2)
    (hv : ∀ s ∈ ins, statValid w.length s) :
    statValid (w.length + (simplify op w.length ins).1.toList.length) (simplify op w.length ins).2 ∧
    statVal (wiresFrom (simplify op w.length ins).1.toList w) (simplify op w.length ins).2
      = op.eval (ins.map (statVal w)) := by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpAnd, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpOr, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, l⟩
    · simp [simplify, simpNot, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpNot, statValid, statVal, GateOp.eval, wiresFrom]

def elimStep (n : ℕ) (acc : List Stat × List Gate) (g : Gate) : List Stat × List Gate :=
  (acc.1 ++ [(simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2],
    acc.2 ++ (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList)

def elim (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) : List Stat × List Gate :=
  gs.foldl (elimStep n) acc

theorem elim_cons (n : ℕ) (g : Gate) (gs : List Gate) (acc : List Stat × List Gate) :
    elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl

theorem elim_append (n : ℕ) (pre post : List Gate) (acc : List Stat × List Gate) :
    elim n (pre ++ post) acc = elim n post (elim n pre acc) := by
  simp [elim, List.foldl_append]

theorem elim_fst_len (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).1.length = acc.1.length + gs.length := by
  induction gs with
  | nil => intro acc; rfl
  | cons g gs ih =>
    intro acc
    rw [elim_cons, ih]
    simp only [elimStep, List.length_append, List.length_cons, List.length_nil]
    omega

theorem elim_getD (n k : ℕ) (d : Stat) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    k < acc.1.length → (elim n gs acc).1.getD k d = acc.1.getD k d := by
  induction gs with
  | nil => intro acc _; rfl
  | cons g gs ih =>
    intro acc hk
    rw [elim_cons, ih (elimStep n acc g) (by simp [elimStep]; omega)]
    exact getD_snoc_ne _ _ _ _ (by omega)

theorem toList_length_le {α : Type} (o : Option α) : o.toList.length ≤ 1 := by
  cases o <;> simp

theorem elim_ok (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ acc.2, Ok g) → ∀ g ∈ (elim n gs acc).2, Ok g := by
  induction gs with
  | nil => intro acc h; exact h
  | cons g gs ih =>
    intro acc h
    apply ih (elimStep n acc g)
    intro g' hg'
    rcases List.mem_append.1 hg' with h1 | h1
    · exact h g' h1
    · exact simplify_ok _ _ _ g' (by simpa using h1)

theorem elim_len (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).2.length ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc; simp [elim]
  | cons g gs ih =>
    intro acc
    have h1 := ih (elimStep n acc g)
    have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
      simp only [elimStep, List.length_append]
      have := toList_length_le (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
      omega
    rw [elim_cons, List.length_cons]; omega

theorem elim_len_lt (n k : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, NOk g) → k < acc.1.length → (∃ c, acc.1.getD k (Sum.inl false) = Sum.inl c) →
    (∃ g ∈ gs, k ∈ g.inputs) → (elim n gs acc).2.length + 1 ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc _ _ _ h; obtain ⟨g, hg, _⟩ := h; simp at hg
  | cons g gs ih =>
    intro acc hok hk hc hex
    rw [elim_cons, List.length_cons]
    by_cases hkg : k ∈ g.inputs
    · obtain ⟨c, hc⟩ := hc
      have hnok := hok g List.mem_cons_self
      have hnone : (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1 = none := by
        apply simplify_count
        · exact hnok.1.1
        · simpa using hnok.1.2
        · intro h; simpa using hnok.2 h
        · exact ⟨c, List.mem_map.2 ⟨k, hkg, hc⟩⟩
      have h2 : (elimStep n acc g).2.length = acc.2.length := by
        show (acc.2 ++ (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList).length = _
        rw [hnone]; simp
      have := elim_len n gs (elimStep n acc g)
      omega
    · have hex' : ∃ g' ∈ gs, k ∈ g'.inputs := by
        obtain ⟨g', hg', hk'⟩ := hex
        rcases List.mem_cons.1 hg' with rfl | h
        · exact absurd hk' hkg
        · exact ⟨g', h, hk'⟩
      have h1 := ih (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
        (by simp [elimStep]; omega)
        (by
          obtain ⟨c, hc⟩ := hc
          refine ⟨c, ?_⟩
          simp only [elimStep]
          rw [getD_snoc_ne _ _ _ _ (by omega)]; exact hc)
        hex'
      have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
        simp only [elimStep, List.length_append]
        have := toList_length_le (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
        omega
      omega

theorem statValid_mono {m m' : ℕ} (h : m ≤ m') : ∀ s : Stat, statValid m s → statValid m' s
  | Sum.inl _, _ => trivial
  | Sum.inr _, hj => lt_of_lt_of_le hj h

theorem statVal_append (w t : List Bool) : ∀ s : Stat, statValid w.length s →
    statVal (w ++ t) s = statVal w s
  | Sum.inl _, _ => rfl
  | Sum.inr _, hj => List.getD_append _ _ _ _ hj

def Inv (n : ℕ) (y : List Bool) (w : List Bool) (acc : List Stat × List Gate) : Prop :=
  acc.1.length = w.length ∧ ∀ i : ℕ,
    statValid (n + acc.2.length) (acc.1.getD i (Sum.inl false)) ∧
    statVal (wiresFrom acc.2 y) (acc.1.getD i (Sum.inl false)) = w.getD i false

theorem inv_elim (n : ℕ) (y : List Bool) (hy : y.length = n) (gs : List Gate) :
    ∀ (w : List Bool) (acc : List Stat × List Gate), (∀ g ∈ gs, Ok g) → Inv n y w acc →
      Inv n y (wiresFrom gs w) (elim n gs acc) := by
  induction gs with
  | nil => intro w acc _ h; exact h
  | cons g gs ih =>
    intro w acc hok h
    apply ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (elimStep n acc g)
      (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    obtain ⟨hl, hi⟩ := h
    set w' := wiresFrom acc.2 y with hw'
    have lw' : w'.length = n + acc.2.length := by rw [hw', length_wiresFrom, hy]
    set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
    have hgok := hok g List.mem_cons_self
    have hs := simplify_sound g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
      (by
        intro s hs
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
        rw [lw']; exact (hi a).1)
    rw [lw'] at hs
    set r := simplify g.op (n + acc.2.length) ins with hr
    have hvals : ins.map (statVal w') = g.inputs.map fun i => w.getD i false := by
      rw [hins, List.map_map]
      apply List.map_congr_left
      intro a _
      exact (hi a).2
    have hnew : wiresFrom (acc.2 ++ r.1.toList) y = wiresFrom r.1.toList w' := by
      rw [wiresFrom_append]
    obtain ⟨t, ht, _⟩ := wiresFrom_prefix r.1.toList w'
    refine ⟨by simp [elimStep, hl], ?_⟩
    intro i
    show statValid (n + (acc.2 ++ r.1.toList).length) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) ∧
      statVal (wiresFrom (acc.2 ++ r.1.toList) y) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) = _
    rw [hnew, List.length_append, ← Nat.add_assoc]
    by_cases hil : i = acc.1.length
    · subst hil
      rw [getD_snoc_eq, hl, getD_snoc_eq]
      exact ⟨hs.1, by rw [hs.2, hvals]⟩
    · rw [getD_snoc_ne _ _ _ _ hil, getD_snoc_ne _ _ _ _ (by omega)]
      refine ⟨statValid_mono (by omega) _ (hi i).1, ?_⟩
      rw [ht, statVal_append _ _ _ (by rw [lw']; exact (hi i).1)]
      exact (hi i).2

theorem elim_clean (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, Ok g) → (∀ i, statValid (n + acc.2.length) (acc.1.getD i (Sum.inl false))) →
    CleanL n acc.2 → CleanL n (elim n gs acc).2 := by
  induction gs with
  | nil => intro acc _ _ hc; exact hc
  | cons g gs ih =>
    intro acc hok hv hc
    have hstep := ih (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    apply hstep
    · intro i
      set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
      have hgok := hok g List.mem_cons_self
      have hs := simplify_sound g.op hgok.1 (List.replicate (n + acc.2.length) false) ins
        (by simpa [hins] using hgok.2)
        (by
          intro s hs
          obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
          simpa using hv a)
      simp only [List.length_replicate] at hs
      show statValid (n + (acc.2 ++ _).length) ((acc.1 ++ [_]).getD i (Sum.inl false))
      rw [List.length_append, ← Nat.add_assoc]
      by_cases hil : i = acc.1.length
      · subst hil; rw [getD_snoc_eq]; exact hs.1
      · rw [getD_snoc_ne _ _ _ _ hil]; exact statValid_mono (by omega) _ (hv i)
    · intro p g' hp
      simp only [elimStep] at hp
      by_cases hlt : p < acc.2.length
      · rw [List.getElem?_append_left hlt] at hp
        exact hc p g' hp
      · rw [List.getElem?_append_right (by omega)] at hp
        set r := simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false)) with hr
        cases ho : r.1 with
        | none => simp [ho] at hp
        | some g0 =>
          rw [ho] at hp
          have hp0 : p - acc.2.length = 0 := by
            have := (List.getElem?_eq_some_iff.1 hp).1
            simp at this; omega
          have hpeq : p = acc.2.length := by omega
          rw [hp0] at hp
          simp at hp
          subst hp
          rw [hpeq]
          exact simplify_clean g.op (n + acc.2.length) _ (by
            intro s hs
            obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
            exact hv a) g0 (by rw [← hr, ho]; rfl)

def initStats (n : ℕ) (b : Bool) : List Stat :=
  List.ofFn (fun i : Fin n => Sum.inr (i : ℕ)) ++ [Sum.inl b]

theorem initStats_last (n : ℕ) (b : Bool) :
    (initStats n b).getD n (Sum.inl false) = Sum.inl b :=
  getD_snoc_len _ _ _ _ (by simp)

theorem inv_init (n : ℕ) (b : Bool) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn y ++ [b]) (initStats n b, []) := by
  refine ⟨by simp [initStats], ?_⟩
  intro i
  have l1 : (List.ofFn (fun i : Fin n => (Sum.inr (i : ℕ) : Stat))).length = n := by simp
  have l2 : (List.ofFn y).length = n := by simp
  by_cases hin : i = n
  · subst hin
    simp only [initStats]
    rw [getD_snoc_len _ _ _ _ l1, getD_snoc_len _ _ _ _ l2]
    exact ⟨trivial, rfl⟩
  · simp only [initStats]
    rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
    by_cases hlt : i < n
    · simp [hlt, statValid, statVal, wiresFrom]
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
      exact ⟨trivial, rfl⟩

theorem ofFn_snoc (n : ℕ) (y : Fin n → Bool) (b : Bool) :
    List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool) = List.ofFn y ++ [b] := by
  rw [List.ofFn_succ']
  simp

theorem supp_noread (n : ℕ) (gs : List Gate) : ∀ L : List (Finset (Fin (n + 1))),
    (∀ g ∈ gs, n ∉ g.inputs) → (∀ j : ℕ, j ≠ n → Fin.last n ∉ L.getD j ∅) →
    ∀ j : ℕ, j ≠ n → Fin.last n ∉ (suppsFrom gs L).getD j ∅ := by
  induction gs with
  | nil => intro L _ h; exact h
  | cons g gs ih =>
    intro L hno h
    apply ih (L ++ [gateSupp L g]) (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg'))
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq]
      intro hmem
      obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g _).1 hmem
      exact h a (fun e => hno g List.mem_cons_self (e ▸ ha)) hia
    · rw [getD_snoc_ne _ _ _ _ hjl]; exact h j hj

theorem inputSupps_getD (m j : ℕ) (h : j < m) :
    (inputSupps m).getD j ∅ = {⟨j, h⟩} := by
  simp [inputSupps, h]

theorem inputSupps_noread (n : ℕ) : ∀ j : ℕ, j ≠ n →
    Fin.last n ∉ (inputSupps (n + 1)).getD j ∅ := by
  intro j hj
  by_cases hlt : j < n + 1
  · have e : (inputSupps (n + 1)).getD j ∅ = {⟨j, hlt⟩} := inputSupps_getD (n + 1) j hlt
    rw [e, Finset.mem_singleton]
    intro e'
    exact hj (by have := congrArg Fin.val e'; simpa using this.symm)
  · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp

def val (gs : List Gate) (n : ℕ) (a : ℕ) : BFn n :=
  fun x => (wiresFrom gs (List.ofFn x)).getD a false

theorem val_input (gs : List Gate) (n : ℕ) (i : Fin n) : val gs n i = fun x => x i := by
  funext x
  unfold val
  rw [getD_wiresFrom _ _ _ (by simp)]
  simp

theorem split_at {α : Type} (gs : List α) (p : ℕ) (g : α) (hp : gs[p]? = some g) :
    ∃ pre post, gs = pre ++ g :: post ∧ pre.length = p := by
  have hlt : p < gs.length := (List.getElem?_eq_some_iff.1 hp).1
  have hget : gs[p] = g := (List.getElem?_eq_some_iff.1 hp).2
  refine ⟨gs.take p, gs.drop (p + 1), ?_, by simp; omega⟩
  have h1 : gs = gs.take p ++ gs.drop p := (List.take_append_drop p gs).symm
  have h2 : gs.drop p = gs[p] :: gs.drop (p + 1) := List.drop_eq_getElem_cons hlt
  exact h1.trans (by rw [h2, hget])

theorem val_gate (n : ℕ) (gs : List Gate) (p : ℕ) (g : Gate) (hp : gs[p]? = some g)
    (hlt : ∀ a ∈ g.inputs, a < n + p) (x : Fin n → Bool) :
    val gs n (n + p) x = g.op.eval (g.inputs.map fun a => val gs n a x) := by
  obtain ⟨pre, post, rfl, hlen⟩ := split_at gs p g hp
  unfold val
  have h1 : wiresFrom (pre ++ g :: post) (List.ofFn x) = wiresFrom post
      (wiresFrom pre (List.ofFn x) ++
        [g.op.eval (g.inputs.map fun i => (wiresFrom pre (List.ofFn x)).getD i false)]) := by
    rw [wiresFrom_append]; rfl
  have hl : (wiresFrom pre (List.ofFn x)).length = n + p := by
    rw [length_wiresFrom]; simp [hlen]
  rw [h1, getD_wiresFrom _ _ _ (by simp [hl]), getD_snoc_len _ _ _ _ hl]
  congr 1
  apply List.map_congr_left
  intro a ha
  have hal := hlt a ha
  have e1 := getD_wiresFrom post (wiresFrom pre (List.ofFn x) ++
        [g.op.eval (g.inputs.map fun i => (wiresFrom pre (List.ofFn x)).getD i false)]) a
        (by simp [hl]; omega)
  rw [e1, List.getD_append _ _ _ _ (by omega)]

def initId (n : ℕ) : List Stat := List.ofFn fun i : Fin n => Sum.inr (i : ℕ)

theorem inv_initId (n : ℕ) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn y) (initId n, []) := by
  refine ⟨by simp [initId], ?_⟩
  intro i
  by_cases hlt : i < n
  · simp [initId, hlt, statValid, statVal, wiresFrom]
  · rw [List.getD_eq_default _ _ (by simp [initId]; omega),
        List.getD_eq_default _ _ (by simp; omega)]
    exact ⟨trivial, rfl⟩

theorem exists_clean (n : ℕ) (f : BFn n) (s : ℕ)
    (hnc : ∃ y y' : Fin n → Bool, f y ≠ f y') (h : HasCircuitSize n f s) :
    ∃ gs o, CleanL n gs ∧ gs.length ≤ s ∧ o < n + gs.length ∧ ∀ x, val gs n o x = f x := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set acc := elim n C.gates (initId n, []) with hacc
  have hinv : ∀ y : Fin n → Bool, Inv n (List.ofFn y) (wiresFrom C.gates (List.ofFn y)) acc :=
    fun y => inv_elim n _ (by simp) C.gates _ _ ok (inv_initId n y)
  have hcl : CleanL n acc.2 := by
    apply elim_clean n C.gates (initId n, []) ok
    · intro i
      by_cases hlt : i < n
      · simp [initId, hlt, statValid]
      · rw [List.getD_eq_default _ _ (by simp [initId]; omega)]; trivial
    · intro p g hp; simp at hp
  have hlen : acc.2.length ≤ s := by
    have := elim_len n C.gates (initId n, [])
    rw [← hacc] at this
    simp only [List.length_nil, zero_add] at this
    omega
  cases hst : acc.1.getD C.output (Sum.inl false) with
  | inl c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    have e1 := ((hinv y).2 C.output).2
    have e2 := ((hinv y').2 C.output).2
    rw [hst] at e1 e2
    have h1 : (wiresFrom C.gates (List.ofFn y)).getD C.output false = f y := hev y
    have h2 : (wiresFrom C.gates (List.ofFn y')).getD C.output false = f y' := hev y'
    rw [← h1, ← h2, ← e1, ← e2]; rfl
  | inr j =>
    have hj : j < n + acc.2.length := by
      obtain ⟨y, _, _⟩ := hnc
      have := ((hinv y).2 C.output).1
      rw [hst] at this
      exact this
    refine ⟨acc.2, j, hcl, hlen, hj, ?_⟩
    intro x
    have e1 := ((hinv x).2 C.output).2
    rw [hst] at e1
    exact e1.trans (hev x)

def kept {α : Type} (b : Bool) (x : α) (xs : List α) : List α :=
  if b then x :: xs else xs

def Run {α : Type} (inv : α → α) (meet join : α → α → α) (y : α) (t : ℕ) (ws : List α) : Prop :=
  ∀ P : ℕ → List α → Prop, P 0 [y] →
    (∀ {s xs zs}, List.Perm xs zs → P s xs → P s zs) →
    (∀ {s a r} (neg save : Bool), P s ((if neg then inv a else a) :: kept save a r) →
      P (s+1) (a :: r)) →
    (∀ {s a b r} (c ka kb : Bool),
      P s ((if c then meet a b else join a b) :: kept ka a (kept kb b r)) →
      P (s+1) (a :: b :: r)) → P t ws

theorem Run.done {α inv meet join y} : @Run α inv meet join y 0 [y] := fun _ d _ _ _ => d

theorem Run.perm {α inv meet join y s xs zs} (p : List.Perm xs zs)
    (h : @Run α inv meet join y s xs) : Run inv meet join y s zs :=
  fun P d q u b => q p (h P d q u b)

theorem Run.one {α inv meet join y s a r} (neg save : Bool)
    (h : @Run α inv meet join y s ((if neg then inv a else a) :: kept save a r)) :
    Run inv meet join y (s+1) (a :: r) := fun P d q u b => u neg save (h P d q u b)

theorem Run.two {α inv meet join y s a b r} (c ka kb : Bool)
    (h : @Run α inv meet join y s ((if c then meet a b else join a b) :: kept ka a (kept kb b r))) :
    Run inv meet join y (s+1) (a :: b :: r) := fun P d q u v => v c ka kb (h P d q u v)

theorem Run.fold {α inv meet join y} {P : ∀ t ws, @Run α inv meet join y t ws → Prop}
    (done : P 0 [y] Run.done)
    (perm : ∀ {s xs zs} (hp : List.Perm xs zs) (h : Run inv meet join y s xs),
      P s xs h → P s zs (Run.perm hp h))
    (one : ∀ {s a r} (neg save : Bool)
      (h : Run inv meet join y s ((if neg then inv a else a) :: kept save a r)),
      P _ _ h → P _ _ (Run.one neg save h))
    (two : ∀ {s a b r} (c ka kb : Bool)
      (h : Run inv meet join y s ((if c then meet a b else join a b) :: kept ka a (kept kb b r))),
      P _ _ h → P _ _ (Run.two c ka kb h))
    {t ws} (h : Run inv meet join y t ws) : P t ws h := by
  have hex := h (fun s xs => ∃ h' : Run inv meet join y s xs, P s xs h')
    ⟨Run.done, done⟩
    (fun hp ⟨h', ih⟩ => ⟨Run.perm hp h', perm hp h' ih⟩)
    (fun n k ⟨h', ih⟩ => ⟨Run.one n k h', one n k h' ih⟩)
    (fun c a b ⟨h', ih⟩ => ⟨Run.two c a b h', two c a b h' ih⟩)
  exact hex.elim fun _ hp => hp

theorem kept_map {α β : Type} (e : α → β) (b : Bool) (x : α) (xs : List α) :
    (kept b x xs).map e = kept b (e x) (xs.map e) := by cases b <;> simp [kept]

theorem mem_kept {α : Type} (b : Bool) (x a : α) (xs : List α) :
    a ∈ kept b x xs ↔ (b = true ∧ a = x) ∨ a ∈ xs := by cases b <;> simp [kept]

theorem nodup_kept {α : Type} (b : Bool) (x : α) (xs : List α) (h : xs.Nodup) (hx : x ∉ xs) :
    (kept b x xs).Nodup := by
  cases b
  · simpa [kept] using h
  · simpa [kept] using And.intro hx h

theorem Run.map {α β : Type} (e : α → β) {inv : α → α} {meet join : α → α → α}
    {inv' : β → β} {meet' join' : β → β → β}
    (hi : ∀ a, e (inv a) = inv' (e a)) (hm : ∀ a b, e (meet a b) = meet' (e a) (e b))
    (hj : ∀ a b, e (join a b) = join' (e a) (e b))
    {y : α} {s : ℕ} {ws : List α} (h : Run inv meet join y s ws) :
    Run inv' meet' join' (e y) s (ws.map e) := by
  induction h using Run.fold with
  | done => exact Run.done
  | perm hp _ ih => exact Run.perm (hp.map e) ih
  | @one s a rest neg save _ ih =>
    have e1 : ((if neg then inv a else a) :: kept save a rest).map e
        = (if neg then inv' (e a) else e a) :: kept save (e a) (rest.map e) := by
      cases neg <;> simp [kept_map, hi]
    rw [e1] at ih
    exact Run.one neg save ih
  | @two s a b rest conj ka kb _ ih =>
    have e1 : ((if conj then meet a b else join a b) :: kept ka a (kept kb b rest)).map e
        = (if conj then meet' (e a) (e b) else join' (e a) (e b))
            :: kept ka (e a) (kept kb (e b) (rest.map e)) := by
      cases conj <;> simp [kept_map, hm, hj]
    rw [e1] at ih
    exact Run.two conj ka kb ih

def Reach (n : ℕ) (gs : List Gate) (o a : ℕ) : Prop :=
  ∀ P : ℕ → Prop, P o →
    (∀ q g, gs[q]? = some g → P (n + q) → ∀ u ∈ g.inputs, P u) → P a

theorem reach_self (n : ℕ) (gs : List Gate) (o : ℕ) : Reach n gs o o :=
  fun _ ho _ => ho

theorem reach_step {n : ℕ} {gs : List Gate} {o q u : ℕ} {g : Gate}
    (hq : gs[q]? = some g) (hr : Reach n gs o (n + q)) (hu : u ∈ g.inputs) :
    Reach n gs o u :=
  fun P ho hs => hs q g hq (hr P ho hs) u hu

theorem reach_cases {n : ℕ} {gs : List Gate} {o a : ℕ} (h : Reach n gs o a) :
    a = o ∨ ∃ q g, gs[q]? = some g ∧ a ∈ g.inputs ∧ Reach n gs o (n + q) := by
  apply h (fun x => x = o ∨ ∃ q g, gs[q]? = some g ∧ x ∈ g.inputs ∧ Reach n gs o (n + q))
  · exact Or.inl rfl
  · intro q g hq hP u hu
    refine Or.inr ⟨q, g, hq, hu, ?_⟩
    rcases hP with rfl | ⟨q', g', hq', hin', hr'⟩
    · exact reach_self n gs (n + q)
    · exact reach_step hq' hr' hin'

def Live (n : ℕ) (gs : List Gate) (o p a : ℕ) : Prop :=
  a = o ∨ ∃ q, p ≤ q ∧ ∃ g, gs[q]? = some g ∧ a ∈ g.inputs ∧ Reach n gs o (n + q)

open Classical in
noncomputable def liveList (gs : List Gate) (n o p : ℕ) : List ℕ :=
  (List.range (n + p)).filter (fun a => decide (Live n gs o p a))

theorem mem_liveList (gs : List Gate) (n o p a : ℕ) :
    a ∈ liveList gs n o p ↔ a < n + p ∧ Live n gs o p a := by
  simp [liveList]

theorem nodup_liveList (gs : List Gate) (n o p : ℕ) : (liveList gs n o p).Nodup :=
  List.Nodup.filter _ List.nodup_range

abbrev invF {n : ℕ} : BFn n → BFn n := fun a x => !a x
abbrev meetF {n : ℕ} : BFn n → BFn n → BFn n := fun a b x => a x && b x
abbrev joinF {n : ℕ} : BFn n → BFn n → BFn n := fun a b x => a x || b x

theorem live_succ_reach (n : ℕ) (gs : List Gate) (o : ℕ) (hcl : CleanL n gs)
    (p : ℕ) (g : Gate) (hg : gs[p]? = some g) (hr : Reach n gs o (n + p)) (a : ℕ) :
    a ∈ liveList gs n o (p + 1) ↔
      a = n + p ∨ (a ∈ liveList gs n o p ∧ (a ∈ g.inputs → Live n gs o (p + 1) a)) := by
  rw [mem_liveList, mem_liveList]
  constructor
  · rintro ⟨hlt, hl⟩
    by_cases ha : a = n + p
    · exact Or.inl ha
    · refine Or.inr ⟨⟨by omega, ?_⟩, fun _ => hl⟩
      rcases hl with h | ⟨q, hq, g', hg', hin, hrq⟩
      · exact Or.inl h
      · exact Or.inr ⟨q, by omega, g', hg', hin, hrq⟩
  · rintro (rfl | ⟨⟨hlt, hl⟩, himp⟩)
    · refine ⟨by omega, ?_⟩
      rcases reach_cases hr with h | ⟨q, g', hg', hin, hrq⟩
      · exact Or.inl h
      · refine Or.inr ⟨q, ?_, g', hg', hin, hrq⟩
        have := cleanG_lt (hcl q g' hg') _ hin
        omega
    · refine ⟨by omega, ?_⟩
      rcases hl with h | ⟨q, hq, g', hg', hin, hrq⟩
      · exact Or.inl h
      · by_cases hqp : q = p
        · subst hqp
          rw [hg] at hg'
          cases hg'
          exact himp hin
        · exact Or.inr ⟨q, by omega, g', hg', hin, hrq⟩

theorem live_succ_dead (n : ℕ) (gs : List Gate) (o : ℕ)
    (p : ℕ) (hnr : ¬ Reach n gs o (n + p)) (a : ℕ) :
    a ∈ liveList gs n o (p + 1) ↔ a ∈ liveList gs n o p := by
  rw [mem_liveList, mem_liveList]
  constructor
  · rintro ⟨hlt, hl⟩
    have hne : a ≠ n + p := by
      rintro rfl
      rcases hl with rfl | ⟨q, _, g', hg', hin, hrq⟩
      · exact hnr (reach_self n gs _)
      · exact hnr (reach_step hg' hrq hin)
    refine ⟨by omega, ?_⟩
    rcases hl with h | ⟨q, hq, g', hg', hin, hrq⟩
    · exact Or.inl h
    · exact Or.inr ⟨q, by omega, g', hg', hin, hrq⟩
  · rintro ⟨hlt, hl⟩
    refine ⟨by omega, ?_⟩
    rcases hl with h | ⟨q, hq, g', hg', hin, hrq⟩
    · exact Or.inl h
    · by_cases hqp : q = p
      · subst hqp; exact absurd hrq hnr
      · exact Or.inr ⟨q, by omega, g', hg', hin, hrq⟩

open Classical in
theorem run_live (n : ℕ) (gs : List Gate) (o : ℕ) (hcl : CleanL n gs) (ho : o < n + gs.length) :
    ∀ d p, p + d = gs.length →
      ∃ d', d' ≤ d ∧
        Run (invF (n := n)) meetF joinF (val gs n o) d' ((liveList gs n o p).map (val gs n)) := by
  intro d
  induction d with
  | zero =>
    intro p hp
    have hperm : [o].Perm (liveList gs n o p) := by
      refine (List.perm_ext_iff_of_nodup (List.nodup_singleton o) (nodup_liveList _ _ _ _)).2 ?_
      intro a
      rw [mem_liveList, List.mem_singleton]
      constructor
      · rintro rfl; exact ⟨by omega, Or.inl rfl⟩
      · rintro ⟨_, h | ⟨q, hq, g', hg', _, _⟩⟩
        · exact h
        · have := (List.getElem?_eq_some_iff.1 hg').1; omega
    exact ⟨0, le_rfl, Run.perm (hperm.map (val gs n)) Run.done⟩
  | succ d ih =>
    intro p hp
    have hplt : p < gs.length := by omega
    obtain ⟨g, hg⟩ : ∃ g, gs[p]? = some g := ⟨gs[p], List.getElem?_eq_getElem hplt⟩
    obtain ⟨d', hd', IH⟩ := ih (p + 1) (by omega)
    by_cases hr : Reach n gs o (n + p)
    · have hstep := live_succ_reach n gs o hcl p g hg hr
      have hin : ∀ a ∈ g.inputs, a ∈ liveList gs n o p := fun a ha =>
        (mem_liveList _ _ _ _ _).2 ⟨cleanG_lt (hcl p g hg) a ha, Or.inr ⟨p, le_rfl, g, hg, ha, hr⟩⟩
      have hnew : ∀ a ∈ liveList gs n o p, a ≠ n + p := fun a ha =>
        Nat.ne_of_lt ((mem_liveList _ _ _ _ _).1 ha).1
      have hvg := val_gate n gs p g hg (cleanG_lt (hcl p g hg))
      have hnd0 := nodup_liveList gs n o p
      have single : ∀ (j : ℕ) (neg : Bool), (∀ a, a ∈ g.inputs ↔ a = j) →
          val gs n (n + p) = (if neg then invF (val gs n j) else val gs n j) →
          Run (invF (n := n)) meetF joinF (val gs n o) (d' + 1)
            ((liveList gs n o p).map (val gs n)) := by
        intro j neg hmem hval
        have hj := hin j ((hmem j).2 rfl)
        have hp1 : (liveList gs n o p).Perm (j :: (liveList gs n o p).erase j) :=
          List.perm_cons_erase hj
        have hnr : ((liveList gs n o p).erase j).Nodup := hnd0.erase j
        have hp2 : (liveList gs n o (p + 1)).Perm
            ((n + p) :: kept (decide (Live n gs o (p + 1) j)) j ((liveList gs n o p).erase j)) := by
          refine (List.perm_ext_iff_of_nodup (nodup_liveList _ _ _ _) ?_).2 ?_
          · refine List.nodup_cons.2 ⟨?_, nodup_kept _ _ _ hnr (by simp [hnd0.mem_erase_iff])⟩
            rw [mem_kept]
            rintro (⟨_, h⟩ | h)
            · exact hnew j hj h.symm
            · exact hnew _ (List.mem_of_mem_erase h) rfl
          · intro a
            rw [hstep a, List.mem_cons, mem_kept, hnd0.mem_erase_iff, hmem a]
            simp only [decide_eq_true_eq]
            constructor
            · rintro (h | ⟨h1, h2⟩)
              · exact Or.inl h
              · by_cases haj : a = j
                · exact Or.inr (Or.inl ⟨haj ▸ h2 haj, haj⟩)
                · exact Or.inr (Or.inr ⟨haj, h1⟩)
            · rintro (h | ⟨h1, rfl⟩ | ⟨h1, h2⟩)
              · exact Or.inl h
              · exact Or.inr ⟨hj, fun _ => h1⟩
              · exact Or.inr ⟨h2, fun h => absurd h h1⟩
        have IH' := Run.perm (hp2.map (val gs n)) IH
        rw [List.map_cons, kept_map, hval] at IH'
        exact Run.perm (hp1.map (val gs n)).symm (Run.one neg _ IH')
      refine ⟨d' + 1, by omega, ?_⟩
      rcases hcl p g hg with ⟨hop, j, hj, hinp⟩ | ⟨hop, j, k, hj, hk, hinp⟩
      · apply single j true
        · intro a; simp [hinp]
        · funext x; rw [hvg x, hop, hinp]; simp [GateOp.eval]
      · by_cases hjk : j = k
        · subst hjk
          apply single j false
          · intro a; simp [hinp]
          · funext x; rw [hvg x, hinp]; rcases hop with hop | hop <;> rw [hop] <;> simp [GateOp.eval]
        · have hjm := hin j (by simp [hinp])
          have hkm := hin k (by simp [hinp])
          have hke : k ∈ (liveList gs n o p).erase j :=
            (hnd0.mem_erase_iff).2 ⟨fun e => hjk e.symm, hkm⟩
          have hnr : ((liveList gs n o p).erase j).Nodup := hnd0.erase j
          have hnr2 : (((liveList gs n o p).erase j).erase k).Nodup := hnr.erase k
          have hp1 : (liveList gs n o p).Perm
              (j :: k :: ((liveList gs n o p).erase j).erase k) :=
            (List.perm_cons_erase hjm).trans ((List.perm_cons_erase hke).cons j)
          have hmr : ∀ a, a ∈ ((liveList gs n o p).erase j).erase k ↔
              a ≠ k ∧ a ≠ j ∧ a ∈ liveList gs n o p := by
            intro a; rw [hnr.mem_erase_iff, hnd0.mem_erase_iff]
          have hp2 : (liveList gs n o (p + 1)).Perm
              ((n + p) :: kept (decide (Live n gs o (p + 1) j)) j
                (kept (decide (Live n gs o (p + 1) k)) k
                  (((liveList gs n o p).erase j).erase k))) := by
            refine (List.perm_ext_iff_of_nodup (nodup_liveList _ _ _ _) ?_).2 ?_
            · refine List.nodup_cons.2 ⟨?_, nodup_kept _ _ _ (nodup_kept _ _ _ hnr2 ?_) ?_⟩
              · rw [mem_kept, mem_kept]
                rintro (⟨_, h⟩ | ⟨_, h⟩ | h)
                · exact hnew j hjm h.symm
                · exact hnew k hkm h.symm
                · exact hnew _ ((hmr _).1 h).2.2 rfl
              · rw [hmr]; simp
              · rw [mem_kept, hmr]
                rintro (⟨_, h⟩ | h)
                · exact hjk h
                · exact h.2.1 rfl
            · intro a
              rw [hstep a, List.mem_cons, mem_kept, mem_kept, hmr a]
              simp only [decide_eq_true_eq, hinp, List.mem_cons, List.not_mem_nil, or_false]
              constructor
              · rintro (h | ⟨h1, h2⟩)
                · exact Or.inl h
                · by_cases haj : a = j
                  · exact Or.inr (Or.inl ⟨haj ▸ h2 (Or.inl haj), haj⟩)
                  · by_cases hak : a = k
                    · exact Or.inr (Or.inr (Or.inl ⟨hak ▸ h2 (Or.inr hak), hak⟩))
                    · exact Or.inr (Or.inr (Or.inr ⟨hak, haj, h1⟩))
              · rintro (h | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, h2, h3⟩)
                · exact Or.inl h
                · exact Or.inr ⟨hjm, fun _ => h1⟩
                · exact Or.inr ⟨hkm, fun _ => h1⟩
                · exact Or.inr ⟨h3, fun h => by rcases h with h | h <;> contradiction⟩
          have IH' := Run.perm (hp2.map (val gs n)) IH
          have hval : val gs n (n + p) = (if decide (g.op = GateOp.and)
              then meetF (val gs n j) (val gs n k) else joinF (val gs n j) (val gs n k)) := by
            funext x; rw [hvg x, hinp]
            rcases hop with hop | hop <;> rw [hop] <;> simp [GateOp.eval]
          rw [List.map_cons, kept_map, kept_map, hval] at IH'
          exact Run.perm (hp1.map (val gs n)).symm (Run.two _ _ _ IH')
    · have hp : (liveList gs n o (p + 1)).Perm (liveList gs n o p) :=
        (List.perm_ext_iff_of_nodup (nodup_liveList _ _ _ _) (nodup_liveList _ _ _ _)).2
          (live_succ_dead n gs o p hr)
      exact ⟨d', by omega, Run.perm (hp.map (val gs n)) IH⟩

theorem exists_run {n : ℕ} (f : BFn n) (hnc : ∃ y y' : Fin n → Bool, f y ≠ f y') (s : ℕ)
    (h : HasCircuitSize n f s) :
    ∃ s', s' ≤ s ∧ ∃ ws : List (BFn n),
      ws.Sublist (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i)) ∧
      Run (invF (n := n)) meetF joinF f s' ws := by
  obtain ⟨gs, o, hcl, hlen, ho, hev⟩ := exists_clean n f s hnc h
  obtain ⟨d', hd', hrun⟩ := run_live n gs o hcl ho gs.length 0 (by omega)
  refine ⟨d', by omega, (liveList gs n o 0).map (val gs n), ?_, ?_⟩
  · have e : (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i))
        = (List.range n).map (val gs n) := by
      apply List.ext_getElem
      · simp
      · intro i h1 h2
        simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
        exact (val_input gs n ⟨i, by simpa using h1⟩).symm
    rw [e]
    exact (List.filter_sublist).map _
  · have hf : val gs n o = f := funext hev
    rw [← hf]
    exact hrun

theorem run_len {α inv meet join y s xs} (h : @Run α inv meet join y s xs) :
    xs.length ≤ s + 1 := by
  induction h using Run.fold with
  | done => simp
  | perm hp _ ih => rwa [← hp.length_eq]
  | one neg save h ih => cases save <;> simp_all [kept] <;> omega
  | two conj ka kb h ih => cases ka <;> cases kb <;> simp_all [kept] <;> omega

abbrev NatRun (m : Nat) := Run (· ^^^ m) (· &&& ·) (· ||| ·)

theorem run_bits {m y s xs} (h : NatRun m y s xs) (i j : Nat)
    (hm : m.testBit i = m.testBit j)
    (hw : ∀ w ∈ xs, w.testBit i = w.testBit j) : y.testBit i = y.testBit j := by
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (fun w h => hw w (hp.mem_iff.1 h))
  | one neg save h ih =>
    apply ih
    have ha := hw _ List.mem_cons_self
    intro w hmem
    cases neg <;> cases save <;> simp only [Bool.false_eq_true, ite_false, ite_true,
      kept, List.mem_cons] at hmem <;>
      first | (rcases hmem with rfl | hr; exact ha; exact hw _ (by simp [hr]))
            | (rcases hmem with rfl | hr; simp [ha, hm]; exact hw _ (by simp [hr]))
  | two conj ka kb h ih =>
    apply ih
    have ha := hw _ List.mem_cons_self
    have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hmem
    cases conj <;> cases ka <;> cases kb <;> simp only [Bool.false_eq_true,
      ite_false, ite_true, kept, List.mem_cons] at hmem <;>
      rcases hmem with rfl | hr <;> first | simp [ha, hb] | exact hw _ (by simp only [List.mem_cons]; tauto)

def diff (k w : Nat) : Nat := w ^^^ (w >>> k)

def cov (k : Nat) : List Nat → Nat
  | [] => 0
  | a :: t => diff k a ||| cov k t

theorem cov_bit (k i : Nat) (ws : List Nat) : (cov k ws).testBit i = true ↔
    ∃ a ∈ ws, a.testBit i ≠ a.testBit (k+i) := by
  induction ws with
  | nil => simp [cov]
  | cons a t ih =>
    simp only [cov, Nat.testBit_or, Bool.or_eq_true, ih, diff, Nat.testBit_xor,
      Nat.testBit_shiftRight, List.mem_cons]
    cases hx : a.testBit i <;> cases hy : a.testBit (k+i) <;> simp_all

def lo (k : Nat) := 2^k - 1
def mask (k : Nat) := lo (k+k)
def goal (k : Nat) := lo k <<< k

theorem required {k s ws} (h : NatRun (mask k) (goal k) s ws) :
    (cov k ws &&& lo k) = lo k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases hi : i < k
  · have hm : (mask k).testBit i = (mask k).testBit (k+i) := by
      simp [mask, lo, Nat.testBit_two_pow_sub_one, show i < k+k by omega, show k+i < k+k by omega]
    have hy : (goal k).testBit i ≠ (goal k).testBit (k+i) := by
      simp [goal, lo, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, hi, show ¬ k ≤ i by omega]
    have hc : (cov k ws).testBit i = true := by
      apply (cov_bit k i ws).2
      by_contra! hh
      exact hy (run_bits h i (k+i) hm hh)
    simp [hc]
  · simp [lo, Nat.testBit_two_pow_sub_one, hi]

theorem keep_perm {α : Type} {xs ys : List α} (p : xs.Perm ys) (b : Bool) (a : α) :
    (kept b a xs).Perm (kept b a ys) := by cases b <;> simpa [kept] using p

def tagU (ws : List Nat) (a : Nat) (neg ka : Bool) :=
  4 * ws.idxOf a + 2 * neg.toNat + ka.toNat

def tagB (ws : List Nat) (a b : Nat) (conj ka kb : Bool) :=
  let j := ws.idxOf b
  48 + 8 * (j*(j+1)/2 + ws.idxOf a) + 4 * conj.toNat + 2 * ka.toNat + kb.toNat

def next (m : Nat) (slack : Nat) (ws : List Nat) (f : Nat → List Nat → Bool) : Bool :=
  ws.any fun a =>
    let ra := ws.erase a
    (slack ≥ 1 && ([false,true].any fun neg =>
      let w := if neg then a ^^^ m else a
      f (tagU ws a neg false) (w :: ra) || (slack ≥ 2 && f (tagU ws a neg true) (w :: a :: ra)))) ||
    ra.any fun b =>
      a ≤ b && (let r := ra.erase b
        [false,true].any fun conj =>
          let w := if conj then a &&& b else a ||| b
          f (tagB ws a b conj false false) (w :: r) || (slack ≥ 1 && (f (tagB ws a b conj true false) (w :: a :: r) || f (tagB ws a b conj false true) (w :: b :: r))) ||
            (slack ≥ 2 && f (tagB ws a b conj true true) (w :: a :: b :: r)))

theorem next_one {k a rest} {neg save : Bool} {s ws} (p : (a :: rest).Perm ws)
    (h : NatRun (mask k) (goal k) s ((if neg then a ^^^ mask k else a) :: kept save a rest))
    (f : Nat → List Nat → Bool)
    (hf : ∀ (t : Nat) ys, NatRun (mask k) (goal k) s ys → f t ys = true) :
    next (mask k) (s+2-ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pr : rest.Perm (ws.erase a) := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hh := run_len h
  have hl := p.length_eq
  simp only [List.length_cons] at hl hh
  have hsl : 1 ≤ s+2-ws.length := by cases save <;> simp [kept] at hh <;> omega
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; left
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hsl, ?_⟩
  apply List.any_eq_true.2 ⟨neg, by cases neg <;> simp, ?_⟩
  have ht (t : Nat) := hf t _ (Run.perm ((keep_perm pr save a).cons _) h)
  cases save with
  | false => simp [kept] at ht; simp [ht]
  | true =>
    simp [kept] at ht hh
    have hsl2 : 2 ≤ s+2-ws.length := by omega
    simp [ht, hsl2]

theorem next_two_sorted {k a b rest} {conj ka kb : Bool} {s ws} (hab : a ≤ b)
    (p : (a :: b :: rest).Perm ws)
    (h : NatRun (mask k) (goal k) s
      ((if conj then a &&& b else a ||| b) :: kept ka a (kept kb b rest)))
    (f : Nat → List Nat → Bool)
    (hf : ∀ (t : Nat) ys, NatRun (mask k) (goal k) s ys → f t ys = true) :
    next (mask k) (s+2-ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pp := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hb := pp.mem_iff.1 List.mem_cons_self
  have pr := (pp.trans (List.perm_cons_erase hb)).cons_inv
  have hh := run_len h
  have hl := p.length_eq
  simp only [List.length_cons] at hl hh
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; right
  apply List.any_eq_true.2 ⟨b, hb, ?_⟩
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hab, ?_⟩
  apply List.any_eq_true.2 ⟨conj, by cases conj <;> simp, ?_⟩
  have ht (t : Nat) := hf t _ (Run.perm ((keep_perm (keep_perm pr kb b) ka a).cons _) h)
  cases ka <;> cases kb <;> simp [kept] at ht hh <;>
    simp only [ht, Bool.true_or, Bool.or_true, Bool.and_true, Bool.true_and] <;>
    first | (simp [show 2 ≤ s+2-ws.length by omega]) | (simp [show 1 ≤ s+2-ws.length by omega])

theorem next_two {k a b rest} {conj ka kb : Bool} {s ws}
    (p : (a :: b :: rest).Perm ws)
    (h : NatRun (mask k) (goal k) s
      ((if conj then a &&& b else a ||| b) :: kept ka a (kept kb b rest)))
    (f : Nat → List Nat → Bool)
    (hf : ∀ (t : Nat) ys, NatRun (mask k) (goal k) s ys → f t ys = true) :
    next (mask k) (s+2-ws.length) ws f = true := by
  rcases le_total a b with hab | hba
  · exact next_two_sorted hab p h f hf
  · apply next_two_sorted (conj := conj) (ka := kb) (kb := ka) hba ((List.Perm.swap _ _ _).trans p) _ f hf
    have he : (if conj then a &&& b else a ||| b) = (if conj then b &&& a else b ||| a) := by
      cases conj <;> simp [Nat.and_comm, Nat.or_comm]
    rw [he] at h
    apply Run.perm (List.Perm.cons _ ?_) h
    cases ka <;> cases kb <;> simp [kept]
    exact List.Perm.swap _ _ _

theorem zero_done {α inv meet join y t ws} (h : @Run α inv meet join y t ws) :
    t = 0 → ws = [y] := by
  induction h using Run.fold with
  | done => simp
  | perm p h ih => intro ht; rw [ih ht] at p; exact List.perm_singleton.1 p.symm
  | one => simp
  | two => simp

theorem next_complete {k t ws} (h : NatRun (mask k) (goal k) t ws) :
    ∀ s, t = s+1 → ∀ zs, ws.Perm zs → ∀ f : Nat → List Nat → Bool,
      (∀ (t : Nat) ys, NatRun (mask k) (goal k) s ys → f t ys = true) →
      next (mask k) (s+2-zs.length) zs f = true := by
  induction h using Run.fold with
  | done => simp
  | perm p h ih => intro s he zs q; exact ih s he zs (p.trans q)
  | one neg save h ih => intro s he zs p f hf; cases he; exact next_one p h f hf
  | two conj ka kb h ih => intro s he zs p f hf; cases he; exact next_two p h f hf

def pt (n : ℕ) (v : ℕ) : Fin n → Bool := fun i => v.testBit i

def encL {n : ℕ} (a : BFn n) : List ℕ → ℕ
  | [] => 0
  | v :: t => Nat.bit (a (pt n v)) (encL a t)

theorem encL_testBit {n : ℕ} (a : BFn n) : ∀ (l : List ℕ) (j : ℕ),
    (encL a l).testBit j = (l.map fun v => a (pt n v)).getD j false
  | [], j => by simp [encL]
  | v :: t, 0 => by simp [encL, Nat.testBit_bit_zero]
  | v :: t, j + 1 => by simp [encL, Nat.testBit_bit_succ, encL_testBit a t j]

theorem encL_inv {n : ℕ} (a : BFn n) (l : List ℕ) :
    encL (invF a) l = encL a l ^^^ (2 ^ l.length - 1) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, encL_testBit, encL_testBit]
  by_cases h : j < l.length
  · simp [h]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]
    simp [h]

theorem encL_and {n : ℕ} (a b : BFn n) (l : List ℕ) :
    encL (meetF a b) l = encL a l &&& encL b l := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, encL_testBit, encL_testBit, encL_testBit]
  by_cases h : j < l.length
  · simp [h]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega),
      List.getD_eq_default _ _ (by simp; omega)]
    rfl

theorem encL_or {n : ℕ} (a b : BFn n) (l : List ℕ) :
    encL (joinF a b) l = encL a l ||| encL b l := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_or, encL_testBit, encL_testBit, encL_testBit]
  by_cases h : j < l.length
  · simp [h]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega),
      List.getD_eq_default _ _ (by simp; omega)]
    rfl

theorem bits_le {m y s ws} (h : NatRun m y s ws) (hl : ws.length = s+1) (i j : Nat)
    (hw : ∀ a ∈ ws, a.testBit i ≤ a.testBit j) : y.testBit i ≤ y.testBit j := by
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih =>
    exact ih (hp.length_eq.trans hl) (fun a ha => hw a (hp.mem_iff.1 ha))
  | one neg save h ih =>
    have hh := run_len h
    cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb h ih =>
    have hh := run_len h
    cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    apply ih (by simp [kept]; omega)
    have ha := hw _ List.mem_cons_self
    have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro a had
    simp only [kept, Bool.false_eq_true, ite_false, List.mem_cons] at had
    rcases had with rfl | ht
    · cases conj <;> simp only [ite_true, Bool.false_eq_true, ite_false, Nat.testBit_or, Nat.testBit_and] <;>
        first | exact Bool.or_le_or ha hb | exact Bool.and_le_and ha hb | grind
    · exact hw _ (by simp [ht])

def diffUp (k w : Nat) : Nat := (w >>> k) &&& (w ^^^ lo k)

def covUp (k : Nat) : List Nat → Nat
  | [] => 0
  | a :: t => diffUp k a ||| covUp k t

theorem covUp_bit (k i : Nat) (hi : i < k) (ws : List Nat) : (covUp k ws).testBit i = true ↔
    ∃ a ∈ ws, a.testBit i = false ∧ a.testBit (k+i) = true := by
  induction ws with
  | nil => simp [covUp]
  | cons a t ih => simp [covUp, diffUp, lo, hi, ih, and_comm]

theorem required_up {k s ws} (h : NatRun (mask k) (goal k) s ws) (hl : ws.length = s+1) :
    (covUp k ws &&& lo k) = lo k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases hi : i < k
  · have hy : ¬ (goal k).testBit (k+i) ≤ (goal k).testBit i := by
      simp [goal, lo, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, hi, show ¬ k ≤ i by omega]
    have hc : (covUp k ws).testBit i = true := by
      apply (covUp_bit k i hi ws).2
      by_contra! hh
      apply hy
      apply bits_le h hl
      intro a ha
      specialize hh a ha
      cases hx : a.testBit i <;> cases hy : a.testBit (k+i) <;> simp_all
    simp [hc]
  · simp [lo, Nat.testBit_two_pow_sub_one, hi]

def covers (k s : Nat) (ws : List Nat) : Bool :=
  if ws.length == s+1 then covUp k ws &&& lo k == lo k else cov k ws &&& lo k == lo k

theorem covers_ok {k s ws} (h : NatRun (mask k) (goal k) s ws) : covers k s ws = true := by
  by_cases he : ws.length = s+1
  · simp [covers, he, required_up h he]
  · simp [covers, he, required h]

def value6 (a b c d e f : Bool) : Nat :=
  let x := b.toNat+c.toNat
  let y := (!e).toNat+(!f).toNat
  if a then (if d then y else max x (max y (x+y-1))) else (if d then 0 else x)

theorem value6_and : ∀ a b c d e f g h i j l m : Bool,
    value6 (a && g) (b && h) (c && i) (d && j) (e && l) (f && m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem value6_or : ∀ a b c d e f g h i j l m : Bool,
    value6 (a || g) (b || h) (c || i) (d || j) (e || l) (f || m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem score_bound {m y s ws} (h : NatRun m y s ws) (hl : ws.length = s+1)
    (v : Nat → Nat) (hand : ∀ a b, v (a &&& b) ≤ v a + v b)
    (hor : ∀ a b, v (a ||| b) ≤ v a + v b) :
    v y ≤ (ws.map v).sum := by
  induction h using Run.fold with
  | done => simp
  | perm p h ih =>
    rw [← (p.map v).sum_eq]
    exact ih (p.length_eq.trans hl)
  | one neg save h ih =>
    have hh := run_len h
    cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb h ih =>
    have hh := run_len h
    cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    have ih' := ih (by simp [kept]; omega)
    cases conj <;> simp [kept] at ih' ⊢ <;>
      first | (grw [← Nat.add_assoc, ← hand]; exact ih')
            | (grw [← Nat.add_assoc, ← hor]; exact ih')

def eval6 (a b c d e f v : Nat) := value6 (v.testBit a) (v.testBit b) (v.testBit c)
    (v.testBit d) (v.testBit e) (v.testBit f)

theorem eval6_bound {m y s ws} (h : NatRun m y s ws) (hl : ws.length = s+1)
    (a b c d e f : Nat) : eval6 a b c d e f y ≤ (ws.map (eval6 a b c d e f)).sum := by
  apply score_bound h hl
  · intro v w
    simpa only [eval6, Nat.testBit_and] using value6_and
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)
  · intro v w
    simpa only [eval6, Nat.testBit_or] using value6_or
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)

def scoreCheck (k s : Nat) (ws : List Nat) (code : Nat) : Bool :=
  if code = 0 then false else
    let a := code &&& 1023
    let b := (code >>> 10) &&& 1023
    let c := (code >>> 20) &&& 1023
    let d := (code >>> 30) &&& 1023
    let e := (code >>> 40) &&& 1023
    let f := (code >>> 50) &&& 1023
    ws.length == s+1 && (ws.map (eval6 a b c d e f)).sum < eval6 a b c d e f (goal k)

theorem scoreCheck_no {k s ws} (h : NatRun (mask k) (goal k) s ws) (code : Nat) :
    scoreCheck k s ws code = false := by
  unfold scoreCheck
  split
  · rfl
  · dsimp only
    by_cases hl : ws.length = s+1
    · simp [hl, Nat.not_lt_of_ge (eval6_bound h hl _ _ _ _ _ _)]
    · simp [hl]

def span (f : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | n+1, i => f i && span f n (i+1)

theorem span_ok {f n o} (h : span f n o = true) : ∀ i, o ≤ i → i < o+n → f i = true := by
  induction n generalizing o with
  | zero => omega
  | succ n ih =>
    simp only [span, Bool.and_eq_true] at h
    intro i hi hj
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · exact h.1
    · exact ih h.2 i (by omega) (by omega)

theorem span_join {f a o b} (ha : span f a o = true) (hb : span f b (o+a) = true) :
    span f (a+b) o = true := by
  induction a generalizing o with
  | zero => simpa using hb
  | succ a ih =>
    simp only [span, Bool.and_eq_true] at ha
    rw [Nat.succ_add, span, Bool.and_eq_true]
    exact ⟨ha.1, ih ha.2 (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hb)⟩

theorem extend_run {α inv meet join y s t a r} (h : @Run α inv meet join y s (a::r))
    (hle : s ≤ t) : Run inv meet join y t (a::r) := by
  induction t, hle using Nat.le_induction with
  | base => exact h
  | succ t hle ih => exact Run.one false false ih

def fld (T w i : Nat) : Nat := (T >>> (w * i)) &&& (2 ^ w - 1)

def bsr (T w h : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | f + 1, lo, hi =>
    if lo + 1 < hi then
      (if fld T w ((lo + hi) / 2) ≤ h then bsr T w h f ((lo + hi) / 2) hi
       else bsr T w h f lo ((lo + hi) / 2))
    else lo

def hw (w : Nat) : Nat := (w % 11400714819323198549 + 317) ^ 3 % 11400714819323198549 + 1

def hz : List Nat → Nat
  | [] => 0
  | w :: t => hw w + hz t

def hk (zs : List Nat) : Nat := hz zs % 4294967291

def found (S : Nat → Nat → List Nat) (N : Nat → Nat) (idx : Nat → List Nat → Nat)
    (s : Nat) (zs : List Nat) : Bool :=
  decide (idx s zs < N s) && zs.isPerm (S s (idx s zs))

def scr (k s : Nat) (pool : List Nat) (zs : List Nat) : Bool :=
  zs.length == s + 1 && pool.any (scoreCheck k s zs)

theorem scr_no {k s : Nat} (pool : List Nat) {zs : List Nat}
    (h : NatRun (mask k) (goal k) s zs) : scr k s pool zs = false := by
  unfold scr
  rw [Bool.and_eq_false_iff]
  right
  rw [List.any_eq_false]
  intro x _
  rw [scoreCheck_no h x]
  simp

def bar (k : Nat) (S : Nat → Nat → List Nat) (N : Nat → Nat) (idx : Nat → List Nat → Nat)
    (ori : List Nat → List Nat) (pool : List Nat) : Nat → Nat → Bool
  | 0, i => !(S 0 i == [goal k])
  | s + 1, i =>
    let ws := S (s + 1) i
    !(next (mask k) (s + 2 - ws.length) ws fun _ zs =>
        covers k s zs && !(scr k s pool zs) && !(found S N idx s (ori zs)))

theorem bar_sound {k S N idx ori pool} {s i : Nat} (hb : bar k S N idx ori pool s i = true)
    (hr : ∀ {u ys}, NatRun (mask k) (goal k) u ys → NatRun (mask k) (goal k) u (ori ys))
    (h : NatRun (mask k) (goal k) s (S s i)) :
    ∃ q < s, ∃ j < N q, NatRun (mask k) (goal k) q (S q j) := by
  cases s with
  | zero => simp [bar, zero_done h rfl] at hb
  | succ s =>
    by_contra! hn
    let F (_ : Nat) (zs : List Nat) :=
      covers k s zs && !(scr k s pool zs) && !(found S N idx s (ori zs))
    have hF (tag : Nat) (zs) (hz : NatRun (mask k) (goal k) s zs) : F tag zs = true := by
      simp only [F, covers_ok hz, scr_no pool hz, Bool.not_false, Bool.true_and, found]
      simp only [Bool.not_eq_true', Bool.and_eq_false_imp, decide_eq_true_eq]
      intro hj
      by_contra! hp
      have p := List.isPerm_iff.1 (Bool.eq_true_of_not_eq_false hp)
      exact hn s (by omega) _ hj (Run.perm p (hr hz))
    have hN := next_complete h s rfl _ (List.Perm.refl _) F hF
    change !(next _ _ _ F) = true at hb
    rw [hN] at hb
    contradiction

theorem bar_all {k S N idx ori pool} {cap : Nat}
    (hr : ∀ {u ys}, NatRun (mask k) (goal k) u ys → NatRun (mask k) (goal k) u (ori ys))
    (hc : ∀ s ≤ cap, ∀ i < N s, bar k S N idx ori pool s i = true) :
    ∀ s ≤ cap, ∀ i < N s, ¬ NatRun (mask k) (goal k) s (S s i) := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs i hi hh
    obtain ⟨q, hq, j, hj, h⟩ := bar_sound (hc s hs i hi) hr hh
    exact ih q hq (by omega) j hj h

def mv (m c : Nat) (ws : List Nat) : List Nat :=
  let a := ws.getD (c % 16) 0
  let b := ws.getD (c / 16 % 16) 0
  let op := c / 256 % 4
  let r := if op < 2 then ws.erase a else (ws.erase a).erase b
  (if op = 0 then a else if op = 1 then a ^^^ m else if op = 2 then a &&& b else a ||| b) ::
    kept (decide (c / 1024 % 2 = 1)) a (kept (decide (2 ≤ op ∧ c / 2048 % 2 = 1)) b r)

def StGen (k : Nat) (xs : List Nat) (PT : Nat → Nat) : Nat → Nat → Nat → List Nat
  | 0, _, _ => xs
  | d + 1, s, j =>
    let e := fld (PT s) 36 j
    mv (mask k) (e % 4096) (StGen k xs PT d (s + 1) (e / 4096))

def Sgen (k cap : Nat) (xs : List Nat) (PT : Nat → Nat) (s j : Nat) : List Nat :=
  StGen k xs PT (cap - s) s j

def idxGen (NN HT : Nat → Nat) (s : Nat) (zs : List Nat) : Nat :=
  bsr (HT s) 32 (hk zs) 24 0 (NN s)

theorem prove_base (n k cap : ℕ) (f : BFn n) (rows xs pool : List ℕ)
    (NN HT PT : ℕ → ℕ)
    (hnc : ∃ y y' : Fin n → Bool, f y ≠ f y')
    (hlen : rows.length = k + k)
    (hxs : (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i)).map (fun a => encL a rows) = xs)
    (hgoal : encL f rows = goal k)
    (hprop : ∀ zs ∈ xs.sublists, zs ≠ xs → (cov k zs &&& lo k) ≠ lo k)
    (hNcap : 0 < NN cap)
    (hchk : ∀ s ≤ cap, ∀ i < NN s,
      bar k (Sgen k cap xs PT) NN (idxGen NN HT) id pool s i = true) :
    ∀ s : ℕ, HasCircuitSize n f s → cap + 1 ≤ s := by
  intro s h
  by_contra hlt
  obtain ⟨s', hs', ws, hsub, hrun⟩ := exists_run f hnc s h
  have hmask : mask k = 2 ^ rows.length - 1 := by rw [hlen]; rfl
  have hr : NatRun (mask k) (encL f rows) s' (ws.map fun a => encL a rows) :=
    Run.map (fun a : BFn n => encL a rows)
      (fun a => by rw [hmask]; exact encL_inv a rows)
      (fun a b => encL_and a b rows) (fun a b => encL_or a b rows) hrun
  rw [hgoal] at hr
  have hsub' : (ws.map fun a => encL a rows).Sublist xs := by
    rw [← hxs]; exact hsub.map _
  by_cases he : (ws.map fun a => encL a rows) = xs
  · rw [he] at hr
    cases hxs_nil : xs with
    | nil =>
      rw [hxs_nil] at hr
      have hc := required hr
      have hne : cov k [] = 0 := rfl
      rw [hne] at hc
      have hlo : lo k ≠ 0 := by
        cases k with
        | zero =>
          simp [goal, lo] at hgoal
          obtain ⟨y, y', hne'⟩ := hnc
          have h0 : rows.length = 0 := hlen
          have hnil : rows = [] := List.eq_nil_of_length_eq_zero h0
          rw [hnil] at hxs
          have hxs0 : (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i)).map (fun _ => 0) = [] := by
            simpa [encL, hxs_nil] using hxs
          have hn0 : n = 0 := by simpa using congrArg List.length hxs0
          subst hn0
          exact absurd (Subsingleton.elim y y') (fun e => hne' (e ▸ rfl))
        | succ k' =>
          simp only [lo]
          have : 1 ≤ 2 ^ k' := Nat.one_le_two_pow
          rw [pow_succ]; omega
      simp at hc
      exact hlo hc.symm
    | cons a r =>
      rw [hxs_nil] at hr
      have hcap : NatRun (mask k) (goal k) cap (a :: r) := extend_run hr (by omega)
      rw [← hxs_nil] at hcap
      have hS0 : Sgen k cap xs PT cap 0 = xs := by simp [Sgen, StGen]
      rw [← hS0] at hcap
      exact bar_all (fun h => h) hchk cap le_rfl 0 hNcap hcap
  · exact hprop _ (List.mem_sublists.2 hsub') he (required hr)

def rows_I : List ℕ := [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 25, 25, 25, 25, 25, 25, 25, 25, 25, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 0, 1, 4, 6, 7, 14, 16, 22, 32, 34, 35, 38, 42, 50, 0, 1, 5, 6, 7, 15, 27, 33, 34, 35, 39, 43, 0, 1, 4, 12, 13, 14, 16, 28, 32, 40, 41, 42, 44, 56, 0, 1, 5, 12, 13, 15, 27, 33, 40, 41, 43, 45, 0, 6, 12, 14, 15, 27, 30, 34, 40, 42, 43, 46, 58, 1, 7, 13, 14, 15, 27, 31, 35, 41, 42, 43, 47, 59, 0, 1, 5, 16, 20, 27, 33, 48, 0, 6, 16, 20, 22, 27, 30, 34, 48, 50, 54, 58, 1, 7, 16, 22, 27, 31, 35, 50, 59, 1, 4, 5, 7, 13, 16, 20, 22, 28, 31, 37, 52, 5, 6, 7, 15, 20, 22, 27, 30, 31, 39, 54, 63, 0, 12, 16, 20, 27, 28, 30, 40, 48, 56, 58, 60, 1, 13, 16, 27, 28, 31, 41, 56, 59, 14, 16, 22, 27, 28, 30, 31, 42, 50, 56, 58, 59, 62, 5, 12, 13, 15, 20, 27, 28, 30, 31, 45, 60, 63, 1, 16, 32, 33, 35, 37, 41, 48, 50, 52, 56, 59, 27, 33, 34, 35, 39, 43, 48, 50, 54, 58, 59, 63, 5, 20, 33, 36, 37, 39, 45, 48, 52, 54, 60, 63, 7, 22, 31, 35, 37, 38, 39, 47, 50, 52, 54, 59, 62, 63, 27, 33, 40, 41, 43, 45, 48, 56, 58, 59, 60, 63, 13, 28, 31, 37, 41, 44, 45, 47, 52, 56, 59, 60, 62, 63]
def xs_I : List ℕ := [0x24dda3ba3761d70ee1e6cb50916b010b4d61db98103377dc861dec20977b0825fffffffffffffffffffffe000ff8007fffffffc003ffffe000fff0003ffc000, 0x3484b11f7be883ef64426a3bdb28450fee288fd779107bebdf48c04107bc7d700000007ffe001ffe000001fff000007ff8007ffffc03ffffff0000003ffffff, 0x39efc20dbdfdee440883f7e0ea3286afbffde1522d0a21790bd07885e21e1179fff8007fffffe000001ffe000000007fffff800000000000000000000000000, 0x3ef7fbde213103887103fbbdf3faef29c831098430107df3ef9ef1f5c4302041ffffff8000000000001fffffffffff80000000000003ffffffffffffc000000, 0x3f06fc1fc1be0bf07e0b7c3efdbcf7cdf0be0de7be5c41820c00810600204181fffffffffffffffffffffffffffffffffffffffffffc0000000000000000000, 0x3ff8ffeffe3ff3ffbff3803f01c0f80e00c00e07c0607e03f01f01f807c07e01ffffffffffffffffffe00000000000000000000000000000000000000000000]
def pool_I : List ℕ := []
def NN_I : ℕ → ℕ
  | 3 => 0x3
  | 4 => 0x117
  | 5 => 0x7a4
  | 6 => 0xabe
  | 7 => 0x43a
  | 8 => 0x37
  | 9 => 0x1
  | _ => 0
def HT_I : ℕ → ℕ
  | 3 => 0xfcd63bb78883805b47ec7997
  | 4 => 0xff80427fff788ea2feff6fc7fe7a4846fd8978dbfc587724fc198498fa44d4c7fa19f11afa1603b5fa084bdef802ba74f77ae5bef68d65bcf4f98be6f4ce6b49f36d4e3ef1ce0b39f0cb2823f09ee4d9ef05b908eb8cca78eb7b969ce7f7a0d1e61a9022e5a0f5aee3ec8416e36719a5e32894c0e1c28f7be121af38e065d592df0c77ebdebc5405de8d9604de874714de7beecddccba854dac4dcb8da7bf0bfd87fddb9d8692714d7807898d73e989bd72bf425d5aa93fbd590c5e7d54b93eed448d729d1361a48d0d3a2b9cedf3415ccb05ab4cab261faca0c209bc7fbf809c7d566a9c557fb4ac48c9b91c40e0d96c3be54c5c2662e26c16c8413c079d44ac05e1165bf103466beea3dc3bb25c32dba838f27ba7db108ba341476b97b0540b3852c12b35e22ddb2bd4db6b293c847b26b01dfb1ee155cb148eb90afa175cbaea6c575ad7475c8ace1565aac37c55eabe13260a9a1729aa9949fcaa97fa502a96867caa921257ba902ec76a76f37d3a76783f6a70c3207a6cd3f7ba6b64ce5a68f51cea661078ea1c82168a142b6f7a0609dbf9f23e5549efd4c8a9e2109219d75dea89cbd609d9c578c1f9c010d309ba9cb629adf0f4b9a86718f97e8c8b196feec359621dd77955c15ea938284a3935352b7923bfe6c8fe696258f2ef9458eaf400b8e7ecb008ce1ba1e8bf6c3cf8aa9bbaa8a9cce718996667e883d8fc186f3f98186a91fbe85fab66785da9ae885b103fb84fa4e3583d803e783503a6682ebf19682632d8981b1a58b816bea178041cb787f4821657f4544577e55719c7d5e021f7cc5db157ae764c877beecec7684d12075ff5f997510479c74fc948774bfdb7e74b29f517472d9397139c02f7110deb56e4ab5d16d0d588b6c7982d46b8dd92d6b566f656b50131a6906370367d050f5675b4254668206b8659aa0bb6543214865316beb64e7cf59643ca4e0622309ca60f404da5ff06e755ee5280f5cff82a65c9b9b855bfca6735afc93fe596a0ca95937e0e45808dbf4579a6b5f54d04bae54776af453b0729f50aa989150179bbe4f777eaa4f446edc4f09d1c84dce93c64dc233774cbbe2754cb927cb49d261214931ac4b47bf6fab45a5c2914451d9ba44468173430f8df041a4a532419cf1554165e1bc4123d27a3f2e73b03b399f7138b97c4c38b1c86f36f2cdfc369c6b7c35c25b5635b21ab43585a00835044cba34606e7233b288d332d831d932c4f0e6315cdaa130e40a0930d2d10b30b1b0283053e72e2fae09182ea7c9282e2dc0bb2e07a5162d9ff94f2a1c038428b4385f27c6dc3e2628a40b24dac70c245da40a2130da9e2103ccd320b1f8b7204e21cd1ffea71c1ef00b071edbb3581e27db5d1bc499981b67bf011b342efd1b196f1f1aa4406c1a7738d7195a52b8195056d817137e36135a7cfb118c0ff11033db1b0fee89180eebb8210d5182500cd6c4ad0c7028530c59e4740c3b84120c2b9a340b6304300b1829880a94c51d0a44c37f089572af07d1487306b0fe4404ea02b503eb9bc7033f4b9003051a05027fc2e10233e09201006aef
  | 5 => 0xffc1f339ffc02422ff9aaec7ff97d9f1ff788ea2ff6faea9ff65e40cff52bcfbff44c897fe6b015efe3f3221fe3e88cafde66672fdd89c2dfdbf5f94fda5fe40fd6f08b5fd53edcffd254c50fd0b7d41fcecd040fcd4d67ffcc38f43fca06fa9fc587724fc248214fbf23278fbc7d425fbbeef13fb5aa26dfb39dafefae86965fac77307fa6b063cfa48bfc9fa42fe63fa1ad71bf928ba72f9204e34f8d6ed4ff8ad3a79f88ecc2df8425066f83a9c89f80db4c2f7bd2e1af7a9ce9af793b520f77f0e3ef74568c7f7165eb4f6febf67f6b96b21f6b2381cf6af85e1f69a0a95f6820f0af6599fb1f659648bf64856eff60b15e0f5d33428f5c566cbf5c2c440f57fd878f572b5eff56e57f6f56b4041f5535fe4f547a032f519b2e5f511ff08f5063e04f501f812f4e5fc7cf4953433f48d8056f4841766f47788e4f460468cf45f6ae9f3e036e1f3c018c8f394e7edf36d4e3ef33b9a16f2cc61fbf2b34e12f2a96002f28ddd16f286467df2774bc6f2683725f2051325f1fd407ff1dc4a21f1975c3bf14ade18f12fc112f127d7d1f0d07e59f0c65f66f09ff901f07ad3b7f01e2100efebc469efe06333efcb1de8efc21193efb3a40fefacc272efabe30cef9847e7ef8ec141ef7dd483ef6d9d8bef05b908eefca921eee8ea06eece2ba3ee219c5bee10b394ee0267c2edec8f6aede13723ed907930ed6f3b78ed523636ed4d5b78ed2a6e36ecb597feec9f13d1ec8193a3ec72cc58ec3c533dec20ac64ebef35fdeba72f6deb9ecc8aeb8f721beb83c4ddeb1be351eb10593deafa6590eac23f48eac01442eaaa62e8eaa1dd87ea8574e8ea67dbafea554ff1ea507130ea4890d1ea2a250eea1ee41de9f262ede9e39ad2e9e3981be9e35cfde9bfe519e9be371ce985af9ee971d137e96de43be8ac3355e89c2991e8880dd0e84005b4e83684b4e7f7a0d1e7f345d0e7e36d1fe7db3680e7ce6f6ae78faad1e76c27d3e73963aae6fd368be6f53a4de6ebfd8de6a3e0f1e67adb9de62a2718e61fc128e6078430e6003757e5a5a866e58bd3ece579afc2e50fdc51e4ef1b97e4e8f117e4e5d253e4b0dc44e4aa2a4ce4877ca9e48301b7e457b27fe445f1b8e3dc946be3b85c43e36719a5e32cb260e319f2e5e314bb4ce305023ae2f62596e2d0c536e2bc0687e2b05418e230ba6be218f57ae216f801e1d4eb5ce1bea9dfe1a4a455e1956bfae179a437e170b92ae11d6e17e0b9aeb8e098ef65e0986cc6e0983659e082bb55e06ee6cde035c6bce02fa257e01bbe35e0092927e0048ea6dfec9a8edfcd0646dfa0beecdf800ff4df4e3650df4b5bcededfdec6decd64e1deca008bdec48b4cde7beecdde6cce79de6a58a3de51371cde443eb6de200562dde657e1dde008c0dde00034ddb416dfdd466593dd3da7d9dd0c9285dcfe3a00dceb8545dce30100dcba7f80dc918735dc41d08ddc2598cfdc1bb342dbfdc831dba87fd5db9c53c3db6d3c1adb6a2b23db1b3b3cdb02df11daf121b0dae3f4c9dab26871da8921f8da71bbffda5036a5da4af5e5da441691da41897ada0889d2da052b6cd9f6b19ed97168f1d95ff859d9587081d92dcc94d92bcf1bd9249077d91bfcbbd9028f7ad8e8941ed8b974c7d8aa4314d88bec38d82ca89ad81efd87d7d5483bd7c6ceacd7adc67fd7aa4baad7965d31d7879c4dd76f002cd761405fd74a160dd7474276d73c8014d73aaeffd71eccc6d71cf955d7045d9ad6e4e106d6d9a03ad69c5250d694e70ed69444fdd6674e4fd6630d6ad61ffa21d617d39ed602d692d5fbb6f8d5f4b5e0d5ded7a5d5b8dd72d5b5a1cfd54face9d51d0155d51ad46ad4f4dfdad4bd43a0d4a626afd47e4ec9d46d56a4d46784cfd3d21eb8d37bc56dd37355ecd3676906d362e99ad33164d9d3308a5cd3239d1bd2fd45c9d2ef361dd2eb65a4d2dfa7a2d2d2fbe5d2ce06f8d2c0e7e9d2924c14d20eeeecd1f1d82dd1e9efa2d1cb767cd182ab8ed17a5d47d141eba0d1302db1d1203436d11d60ecd114e40bd0cf8f84d0bd89c5d0bd6ceed086bbd3d07dcd7cd06d479bd05f3afed05479c6d018351bd0084785d005790bcfc06dbacfa02b38cf667bd8cf3a5a8ccf2ca7bace7f39d9ce757cbcce73e8f8ce581888ce3c19e4cdec468acde7dfaccdc72564cdbf7412cda91c17cd970d2bcd94cf6dcd783912cd67c7d8cd57ab6bcd498313cd2caab8cd29a289cd0ae505ccf3f9c0ccf3de6eccc55446cc77b795cc4a8ff1cc15b2fdcbc69fcfcba66187cb8fa52ccb7c5be9cb179e4ccacd0b81cabfa6a7ca8ca3dbca77c0b4ca179337ca003cbec9e8d77dc9e2f95ec9d5bf03c9c2a773c9bbe4e2c9a7232ec973a97dc94fa421c94e8d7dc8fec6bcc8fdb660c8cc23c7c89782a8c82c1098c80f9ee6c7ec251bc7d566a9c7c52a9fc7c214cec79b92edc7596385c73d69a8c7251509c714c6b3c6c82b6bc6a3a6eec6704e0cc64d079dc6417ed4c622b626c5d44059c5a970a8c57adddfc56fd10cc50ce648c504e4a3c4be5f7bc49c8d1ec49663b1c434769dc422339ec3f3781fc3e45942c3746fe1c365498bc32a8a17c31bfcd0c317bf73c2ea7468c2e7f568c2d65b48c290e9b4c28e9a5dc28dbf60c27310f6c26c97cec2662e26c26457adc222960cc21bc580c1f51ee6c1d04a35c1bbe674c1b42392c19a90e2c17c30b2c156ffcec126d106c11eb2a2c0beff4bc0adf19fc0647b3bc04bd260c031b7efc01c0331c007236ac006ae7cbfd5635abfc753aebfb7c533bf60fe3fbf28f20fbf151ed9bf06be21beda01b9beae9f31be94f19fbe941980be617a2ebe59c651be4664abbe2bf2dbbe205602bda67d3abd764c19bd6c8468bd61f8a0bd53b709bd4eed03bd4c61ddbd36d344bd2ec345bd2065e9bc74f1ccbc1acf73bc1a261cbc00548ebbff237abbc7c77dbb9d0db4bb9afce6bb762750bb525a6abb370df5badd79ffbad8cafcbac4641bbabd156dbab181c3ba8113c2ba718c1bba341476ba001f66b9fb0594b9e06700b9792ec7b96931edb9610410b9587812b92f152ab927d624b91e4687b90cab3bb906baf0b8db869ab8c406b7b8a31059b898ef63b8866dd1b87b55feb84d0d14b8190d33b81033f3b7dcb15cb7c25a1db7b451dfb7aba720b79cfab4b7953613b7500de0b72fb1fcb7199771b7132891b6ebb50bb6d48029b6d306f8b6920d70b68afc78b6717a5db63dc929b632d250b63287d1b61b953bb61639dbb6017608b5cdcaedb5c64fe4b56f5272b5515cb7b51a7abbb4667fc5b4439a5fb40d674bb3f6755eb3e9a485b3afa2f8b31b5619b31aed2fb2f6225db2ef9d71b2ee13a2b2ed9c5ab271a3abb2691da8b25fad42b1f92329b1c945a0b19354beb174a477b148eb90b0c43019b0bffa1fb09f27c4b049d2deb0331da1b02e9f1dafef9f8bafe71e8dafd6152eafcd84dcaf72f98daf66b7eeaf5e03a4af49062aaf117c40aecf1f39aec07e3aaea1fcb8ae7a7a21ae75a6c3ae567109ae549375ae448916ae1be6fbae008c25adbc0085ad941245ad8f4161ad865177ad661110ad2018bfacab9182aca9c3a4ac9b4e4fab1380fdab0f13b8aafba599aac2bacfaab7db77aa4e69aaaa0af977a9fa0d8aa9f8837aa9cbf2b6a9bf1bf9a9867ac5a982ccbfa974845ca9278b57a90dfa43a8f4a3f1a8f243ada8e38e0ba8bd4723a8b1aec5a88d3c94a8897b91a839b0b2a8204cf2a7f027f5a7d37343a789a41ba7801218a76cae7fa70c3207a7096d90a70476a5a6e454aaa6e25bf6a6d8d880a6b81160a661078ea660e942a65ddd44a6484547a6480adba6329593a61d537ba5f04c38a5e0c48aa5d9170ba5a36441a59c2448a58a7ddda57b2deaa55425e0a53b4c8aa5170bfca4fa7295a460f21ca45ca5cba428660fa3f7bdeba3be1148a3bda5a4a3b02569a3a01d12a385e68ca38145b8a360f55ca35360aea32fd602a2e7ccf9a2e1675da2c804cea2c48e69a2b24f27a29693b3a26b8ad9a2678315a26319fba22622d5a2218f0aa20235d6a1fc86fda1f6480ea1a5f6ffa1a5f6aea1985eb2a191d7c6a16d7e2da16af974a1460afda11d8b6aa11d6f5ca1084fb2a0dc9091a0d3f313a0d1c2e8a04f53b9a03a73b6a0097b0b9fe474549fd160879fa908689f995f899f7304509f71094c9f2d4d9c9f1d5c959ef5c7b79eac09349ea835c19e954c0a9e748cb79e6a37629e5622359e21ca039e2109219de413569dc72bdb9d5d4d4a9d5bad469d0523529cf59ba49cc86de29cbb7c189cb8ce089c907bfa9c8bdbd89c8672579c806ae79c6aeae69c5d4b4d9c4b171e9c2be3169baf0e1c9b953c2f9b75c9369b3c11699b2a8f6a9ae82fd79ae53d1f9ad2e8629a9a2c1c9a941e169a933c419a92276e9a753bd19a68a04a9a6837c89a15b6399a0f04009a0ca90c9a04c4de99882a5a99647872994fd280990e858d98f6d88e98ad35cc983fbd969824d8049812fa5c97d62de497cb220097a2d81797642ad397611568975dc58497380ee197340dd39714e77496dc275d96bddf8296951219969265e5968b6b379674f1e0965aea50965941d79657a8ab965670ba9644dbcd96279fd795d13f2095ba4d8995900fcc956f485d952e9cb995199a0694c07e5894a0739b949ce9e4947902b0945f968b942ea14c9415a04293f243ea93a5462493722267936bcef59355bb93935436c7933929c6930ad8a5930451f192ea3f9792d51b2e92c99ba092a7bf3192432221923f6684920ed2f491f29b7991f0fc8591c875df91aeda6d918eaf5e916c7dd3915cd98f914898a8913e86ec91342cc6913043f590f25e4c90e7a57b90de093f90d1326d90c702f6909d0174909c853b9039b2219021e3b8901ee84e8fc58cf48f6af9408f5e65938f3b378c8f0904478ec9e00a8eb984c58eb316928e990a408e6259258e511e268e36900d8e3257448e2750e68deb3ce08de47e288de06d438d70e2008d5f75278d57c5228d3c76f18cef1e8c8cccb05d8cc34a758ca4e6e68c841f778c6982108c5ac5ee8bde075f8bc3c0828b9fe83e8b978c958b64c0758b62e6d38ab741348aa2bf4d8a673e8c89eefb7d89cdb54689cd025c89aac75c899399a98971dffa8957f93b893659b6891568ee8907729388d0b6128861a19f884424cc880130c387fc7c9587bbfb9a87a4d4c8874f46cf873d2ba4872c8ac0872b41738724354286f63f4e86d7c18586a67cef86a517c58671c09c8645a90b86402c7085ea43fd85dc9ccc85d8889a85ce5bdf85b103fb85a0c7f1859d9295854b67278511f61184bc44b584758ff2845c04d7843dbfdd842523d484148e23841174da83d8218f837656738359ea42830e3adc82d196f0827b36408231ea538230fa13822aa19f8207de7e81ef1abd81def86781c581f481a51c7b81248325811f0eaa81015f9c80e28c60804b4e7980466141803c4aea7f390b617f3209ac7f1b3fb27f0dc21a7eedb0d17eb8cb097eb86f167e8d1fde7e7311e27e7015397e5202be7e4161da7e16a47d7dea110a7dc4ff9e7dbd5a3c7daffe277da497237d9f20877d8697b67d74a2cc7d60ed057d5e021f7d58e9177d4606f77d0bf6a97d048f617cfb77a07cf173e67cb4b1947c9daa857c5916d67c4e62d97c3666717c3563a37c3020b57be7c8907ba626897b9e1b707b7f58627b6f18e87b3a76b67b264bf47af321837aec3b1d7ace9cf67ac5f5af7abbb7bb7a79583e7a4ec4c97a2af39779e66e0a79d7814c79b19d1c79ad96fe79154c257903d95f78eb793b78da821878d83a2a78b3bfe9785f5faf781d28de77e9843e778488647735994b7711950276d6a6e376d4247f76b2487676a11895769300d176773dec766ac2cf766271fe765120a1763016cc75f90a6e75db3bde75d7254b75cd463075b0bcce75a1f6f8758744727570d3657564ccd87556bd2c75549ee275472eb1750d3b4b750747c174c56e747496b4417453bc437441e3fb74035f0473f4c63f73f25e5d73692cd5736801e1736339f37359fdd6725cfea27222e41171f1248b71cbca90718852207175e6b77171ed737105250570d1bfaf709cbbae707ed24e7074ee3f7053cd99704d40fd703b4a9470316055702a233f700050556ff50fbd6fd4c07b6f55b6cb6f5041c96efe5b586efba4bd6ef448a06e57c1316e4a70656e494ff26e266c1c6e0a3c6f6e0256ad6df8f40e6dcb3cdd6dbce25c6da9222e6d7f99e96d65f7bb6d24a37c6c342be36c2679746c00e3db6bdb07dc6bc28e096bb898946b5d6a6d6b5aba376b2f04546b2871ec6b19d5b66a89e7256a7d8fb16a76eba16a6ed4f06a4b30786a3952c769ed77d869868d5969774f64692dd50968e16c6568e0a1aa68d67a3d68cf54ff68a95657689d293a6886c48d68842e66680741e367e696c967e27e2867cc7a8a679ab94b6794a80667872f32677f4057677ef0726762181766ffb3b566fac1a566d0414366caed8966bf6a1e66b40f7166ae2628666518e366600fe5665ea29265e6b7ce6565416d650f5b3d64f6c7c764f6216c64f5140664e7cf5964c9c1ec64bff1fc64b475d26483c518647aced5643c869464397a966435940464091b7063f814d263f1524163dcb34a63cbe98a63bc61dc6394e23a63751ae663475f1c632ac0d36315baf562f7824562f2a94e62bb270f625f6203623c8f6e622309ca61fa97fe61cc7685619ebe3f6199ae9a617e0eb5613ecdba612efe0060fd98ca60e393dc60d9bf8f60d80aae60b2fc0b609205ad6041762e6023eea6600fe0e75fddd3285fd8ded55fc754be5fbe2d715f98d1895f87ecf85f8194515f7e40365f73fc045f67445e5f4b23aa5f48fbe65f3a52025f1c18fd5f1a3aa85f0abc515ee151a45ed1fa7d5ea9b7325e93c78c5e7a5d4d5e77cd1f5e5919b95e4ff13c5e2af10b5e1f8c075e190db25e0f98bf5df6eccc5dc011a65db1f67d5da9dd405da4db4e5d84a5ba5d499a9e5d3729095d29600c5d1368255d11063c5d0bc8a75cfeb2c75cc2369e5cacde0c5ca87e555c9b9b855c7a89135c212acb5c09eb205bf8a0655ba5ec725b38c3ce5b2b8dc65b0cebec5b0a97685b06295b5abac86d5aa9b9545aa35a6e5a813fbf5a39bad75a38e89f5a2e3e445a2a6a3859fcc10d59d6154659a2d8f9598bc092595196945937e0e4590f6f1859062cbc58f05eda58e4525558e35e2758c986df58887422587bd20a587b1968586ed993582a18c558126fe457db34de57a4177157827829577ed2d65769bb705763c7ac5761eee1574f09325724b80156c8c02b569471af5690f20c568522985679ca46566ce6015645665d55e6d19755d9a1d255aaf5d95577017e556d0fca556cac2a555334895542bb8d553d11db552f6eac551f22125512e75e550e385b550b0ae754f282cc54e6ef2254beb45a54b7366454a69dbe5472d6dc54576a0f54349cad54209fc154033d2953e9efee53d340c653b7221053b0729f53abc60c53a85ed4539daff8533741b1532ca939530cf7aa52c943bf5274d64651da809c51be51a1519616d95171c213511198275109ed88510239ab50e675f750e611a850cb2a1250b3657750a4071b50947f6d507fa7c8506cc79b5027f011502387944ff9747f4fde5df94fcac6df4f99e4bd4f90a9244f3876e14e9987414e81054c4e71cc2b4e4b6c8a4e071b914e01175a4de614674d8baddd4d7ec8614d6f58c24d39e4054d325a3e4d1818bc4d0015cd4c9522174c72598e4c6a21f94c4c19954c3b09fe4c230f754c1b19884c0759e64bfbc63c4bea53ce4bdfd9c44b8b99174b703b0c4b4469f34affd9b64ab383bd4aab00104a520f4f4a30110f4a1c8bec49dba04949c8d3ff494f7f45491f8cb849111ead4904fd7248f7450648b851bb4844efbd483aed0c4834641b481ec4a2481181f547a95298475ffea04711063046f3ee6b467222ed46706f974663820b465816524601b3d2454aa29a4530124d451edda7451c5b2d4518c8f64517630a450e754144f8282e44df28f844caa10a4497f78744923baa44890782444d5dee442f82a9442e82ce441dcac343ff729743de94c343d7b86c43b83a1e43b425ec43982401436fd6c1436b9572435cf8b643027363429e43014289e8c74236f88142174b2d42134eed41bf117a41a4a532419cf1554131630640b4d7dd40ad344240966446408757a8407c6ada405a06e64049525f4043caaf403819614035693240230340400e846a3fd31c783fcc8bf03fbe62463fb92f843fadc1623f5d07b23f2fdff43f2303273f13516e3eda38393ebe16593e56bc483dee85233d9d566d3d9309113cf6dd043cf1fabd3ce8697a3ca6565c3ca293c73ca1fef53c68bd303c56c56c3c4eaf343c0cff483be0168f3bc720bf3b9b605e3b8370183b82d1473b5b72193b4cb4d53abe69c83ab245e43a71cfd03a61b1153a6191633a4bae333a3217753a01629939814bda3977d2d1396d3fa83954a42a392d7c403921d515390427a938fad44d38d3e89438ccf42238cb613138b5f84a38a6272538a193013898999e388b7a8f387c5a10385cdeba381980b537fc993a37b4824837b2248d3792baa9375b6cd8374d3e34373e071f372c249437235b84370ec38a3700d24c36f2cdfc36f0e97736e735ce36c5e9593695bb75368f31a5368241d7368022ee36514e793644b70e35fab4ef35e47b7b35c5219035c3b3ea356f6981356a9f0c355ffcc9353d5c1134aaa93034a02e98346e9e23346a1d2834400f62342cbdf33402ffa233fbad5833d4a7c033a60dfb338a06b83383b4dc332e8a0532d9899532bffa4132be8c6632be7114326d4955322d140331e045a331c5cfef3146ee8f31416e9331359b283124154830fd2a5630c9e034309057af30697b44304e912530446f5f30080d582fb36a232fa767e22f4d8ac52f420d2d2f39b7982f1a36c72f1170542ea791c32e40fbae2e05c0912dfc0ce82ddac0732dd819732d8551d32d5e3b272d4cadd12d4046042cf952952ca772922c8af28c2c74d3e32c6cf3842c6a73f12c68c67e2c4346d02c16c5a02bface892be447cc2bbf804a2bb529692ba256fd2b9246ee2b5468392b41950d2b2974232b2973772af35b892a9977532a46ba842a1c03842a17a8832a0988c229f0f62329e40d6429bd38692992c882296c29f928bf9b0e2867c4a32865847728326b43282b37bb27d03c832752ecb627021dbc26f163ac26abfec22684f3a92645b7c1261bd4a6261764ba2609cee725fac7dd25a817dc255a8dc425313aac24f384b524d65ef724a688922463e25824551d1e23c9070823c03704231ddc8f22f95cd022f955eb22f91ee622d40e1522d0b15822ca664022a71e0822a3f08d229d3f21229761862275e7ab225caf0b2254050a21f168f921d3b22421ccef9321a9ab7521a705b4219a242f21729903216a8aea2161f81f2150b8382104db8420dbea4e20a5afeb207599cf2045a0c91ffea71c1fea27ba1fd635501fb7b0ef1f9923711f854ea21f59ac071f5492b81f2b96b61f1608621f0b609a1ed9361c1ed816001ec3a5861e57b1e41e5100771e49fb821e3e31161e16f4d61df785f01de97d7c1d7a93961d7639c61d746edb1d4aed441cb6caa61cb633e61cad97cf1c7f85731c7499581c619c251c3c0d031bf173f21bd570a91bb3cd421b857a921ae765f91addde221aa4406c1aa3d57d1a7738d71a348b9f19c7ae2b19b3b2dd19abff0019aa0bd5196e78c019432f791906401318e5e8bf18e57fd518c0b5031887701d1876cf39185cdd111850792518438b30183c365118324aaa182a3fe81826ec411825d8da181fc9291819b29e17fabb0517f0c16817f01e0317eecb8117e19ec717da048217d85e5f17c3b5cf179a10ef178a70e917416408173f371d172f7bc7171ab2a0170d316116eb0c6a16a52431169a25bc168e84351683b5f816576f5c1622871a15d1405415ba323115b6d23015981782155ed29c153da2081528e5931521a87c151802d9151398d015040a5514fe549614f52b4114dc0ee614843228140f3a031350e41d133946be132ef07f132d3f7e1318af2d12fd7d8412e9d5ad12d0536f12ce201e12c28c7412a493e612a2d1a3129108e51289d1dc1280356d126a625b1265e0f512426c7f123cec46123c478a1232ab55120a063511e50b37119928e8115338fc1115c08510be0b9710a8c3a110834fda106eee271065b345105806931032c3ec1010a93d10103cb10fd58c1d0f8c2a8b0f89ae9f0f8339300f510d6b0f01dba70eeedb9c0ec69cff0ebf36970ea50d240e563b220e540e370e51731e0e4452e10e27cbbc0e22087b0d68997a0d2cb6e20d1f0f880ce571410cde72b00cd6c4ad0cbc0e640c367f960c286fea0c18e16f0bbdbf7f0bbadede0bab57300b938dda0b7eccf30b765a2f0ae54d900ae19ea20a9fa75f0a9789300a90977b0a4e1dd80a2b84c20a02405a09f8392209cb300c0999659f0988a3ee0985b5600985a461097f3975097c213a0937c852091df35408ffa8d208aa3b8508891fb208337b7607f8293e07cdd35b07c5e75f07bf838a077f59a5076802cf0762f158073252bd072e8fee07258057070eaa6006cc107606c3c51806a101a5065ebadc06390439063370990623e8eb0620b32b0619e65f0610753b0606ec860602be9905d7d6fa05974a410590ab31058a3e57057af20e05739b0e055d9b63055a305d053ca2d60534faa20531f3f304f7e04204b2fd1004b16e740489d029047b771f0467315c04545235043ae24c040135a903f0819603e7c04d03e0492703c2311c03ac6bef0396850f0388e7b3037d41c20357530102f5738802e79c7702e361fe02db104902d9dd8102d3c58002d2969902d254520270e104026dd8fc022b112f0227ddf301db8313017848da0138960801251322010421f000f4d77d00d3e19000ad65fc00957d4400943b7b00042d34
  | 6 => 0xffe01c0dff9aaec7ff8e6becff68abc7ff510cbfff45ab89ff44c897ff1e29f4ff112b62ff107188fefd903dfef40997fee76ccefee31cd9fedbc5f9fed2e5e1fed17e3dfeaeb6b9fe6b015efe54198efe4d909dfe3373f9fe2aae77fd75fbeafd67b018fd0d1aedfcb77e8cfcb2a3cefc892206fc587724fc1ae054fbd814aefbcc6bf5fb986f54fb95d362fb85f4bafb754412fb735ff5fb547e53fb49f4dafb493ecffb27a1c3fb116932fb1154b0fb0c77c3faf4ba71fae86965fac77307fa47af50fa2aa28ffa14557cfa0725ddfa00769ff9faa3eaf9f0e4eef9d166a0f9d0c221f9cd526ef9ba9847f9b15083f984c1f4f981a6a9f9762538f97105c5f948e328f9237f72f90b37d5f8eaf7f4f8d7198df8b76f83f8ad3a79f884a775f87d0b74f8792604f85cbcaef8502503f82c7b6ff8117babf805877ef80171e7f7f4e69af7e8b72ff7e542f6f7df6feef7d83dfcf7ca68dff794bc4ef7407ed6f704117cf6f4f327f6db3ec8f6d17029f6ce045ff6c660c4f6af90c8f6ac2f9ef6a0842af695975cf689c650f6627ee1f65a82a3f6590928f65145e3f64e95b4f64d87b7f6470c51f643614af627b0ecf5e023f3f5d22121f5cd8b28f5c6ede4f5903cc9f58f6f6ef568bbf4f5657fadf5490c76f52ab1b8f50af0bcf4f364bbf4f11c42f4def818f4afa07bf4a6593af45ba59af45463edf44e396df44c0d42f40f72a2f3ecc4fff3eab1eff3b682eff36d4e3ef33b9a16f31da499f30df59df30b273ff2ff136bf291fab6f2360d8cf2262bcaf2214eddf2206ef5f1f94311f19c9c9af1975c3bf17d8666f1749e9bf1523d1ff1177571f0fab450f0d7964af0d60180f0cfc2a9f0c65f66f0b32cc0f0967dc3f08afc52f07add97f07ad3b7f07abde5f04b43f7f016d2d2effe37bbefe91228efe06333efd42f23ef90ff53ef81068bef69d6fcef51e2e4ef5071aeef4e44c3ef46a8c2ef3b0197ef060742eef4aa3deeed1516eee5584aeecf24cceeb1c620eea4a711ee9a446eee889f8cee760b3cee69c5fbee592517ee45271cee32ad37ee2ec26fee15c5bcedcdaecaed8e94abed666ab6ed63948ded5be36bed4ba037ed455116ed3c8806ed30b622ed27f00ced22a676ed19feceed195f35ed18c688ed1317fbed0a15f9ed006250ecdf15dbecceab95ecabade9eca85e27eca2f02fec9b6e59ec994f70ec8226afec638256ec5de390ec50cd9bec1fc7d6ec0d16c5ebfda7fdebe216a7ebdce06ceba72f6deb80fb98eb7ebda1eb6732e2eb568893eb485464eb1be351eb019c19eb00a8c9eaed283bead28470eab95b1aea8349aaea7fd2d5ea566a06ea493d1fea45ea75ea2e3ebaea22ccb7ea1c2c24ea17b0c7e9ee6a4ee9edd442e9e17878e9d70455e9b6785ae9b03e3be9a95ee7e9a6d1d0e9a3333ae96de43be96a73c2e95bf9f4e8f7252be8f2b617e8d926c3e8d7b8e8e8d50a7ce8cd513de89f4207e88675d7e8814511e873b7c5e8508bcae83684b4e81fb6e3e7f1348ee7c2663ae79b3831e78445dde7601b11e746bc21e71656d8e6f0ad55e6ddda6de67121a8e63ee890e62139dae5fa2f64e5cc96a5e5c09464e5a5a866e5a2d3efe5681ee8e5662b53e552e41ae5336349e52a9cd6e51e25c8e4eaffb6e4e8f117e498c602e4894f86e4877ca9e45a8febe45a2830e43bc56ee4327305e41eed13e415396ae3f3ecf5e3ee0082e3e73df1e3e3971fe3cccd25e3b796a1e365da53e337670ee32cb260e3127f17e2c831f0e2c6a199e296ad2fe295d2b2e283a073e281f300e250adfae22ff222e226303fe218f57ae213fb0be1fc2991e1f083aee1b1e902e1956bfae16d94bbe15ac18fe14f37f8e1429ff9e0f3847ae0dfa59de0b4e9cee0ae273de0a733f6e098ef65e0957607e0857c8ce034d7dae030d505e022b544e00a22a5dffd39e6dfec0429dfe315d2dfc48354dfb9c21cdf800ff4df7d7d71df6d8fdbdf4e3650df25b610dee84a2adedfdec6decbc42edec7e62ddeb76cfade91f010de80f125de7eb0f9de4b97c5de1e919cdde96905ddd9314eddbd60deddba6dc6dd9fc8f0dd24bc68dd0a902edd01b457dcfc5581dcfa17c3dcdd8168dcc5c8fadcc596e8dcc20ab6dcbcf3c1dc8eeadfdc5ee443dc5ae64edc594216dc5926c4dc2a9c9cdbf34176dbdcffebdb8ecf79db73ba46db4a672edb3e97bfdb0ba9dddae1a43fda9fe452da772b6fda66b23cda24eefdda0889d2d9f2acbdd9f1ec31d9d96386d9c89da3d97cdb8dd9658514d9587081d93b0759d927efc9d9212d38d9128952d912826dd9055ac8d8e392c2d8bf728fd8b4ec77d8b3d5d3d88f142dd875db8dd871bdbad86d318cd8104437d7ffa353d7e61c15d7c2d7f7d7a9bc72d79214f9d783b76cd77b24a1d779cf1cd7799582d76deb65d7692e38d753d642d7516d71d73e14bbd72a72f5d7134503d702a41fd700db43d6f516d0d6b99609d6a2b1fed67e256dd65ecd4bd62d73c1d617d39ed608ef44d5f8179cd5d59662d5cc4414d5b24ff3d5a6c72ad59e7b24d5865bdbd56dbf3ad564d0edd538a706d509c165d504240bd4f92081d4e7a6b6d4e02635d4dcd208d4d705d2d4bef50bd47d909ed46a2cf9d46784cfd4632804d4528720d423a7d1d410b272d401d574d3fbac07d3cc794fd38f6648d3877bf4d36628d0d36419c6d362e99ad349a198d3081890d301e795d2f77710d2eb65a4d2d9b837d2d680b2d2c6c451d2924c14d2814526d27ac8a7d23ba39ed20aa074d1f307b6d1e9efa2d1d1e024d1cb0d57d1c9a003d1b57029d1af57c8d1a4cf45d1a3c41ed182ab8ed15a673cd13a8a83d0bd6ceed0bd01ffd0bc4824d086bbd3d02c07fad00c23f4cfe0daadcfc9c391cfb11ab6cf87a542cf3aabb0cf2c9c04cf1d0d89cf147a6dceff1541cee3db79ced9e185ced93dd3cec89cefcec64695ce8ffbbbce8e3a65ce8aa60ece77afb6ce5cb7b2ce436c6ace3f4a0fce38f5abce13e787ce0ec5cbce09edeace094a85cdfe24e7cdf961d6cdf33104cddf0f3ccddce251cdb33d71cdabad01cd92fc87cd913b31cd5a908acd48a849cd211147ccc740f6ccbe50b3ccb3523ecc5f07c1cc5d9156cc15b2fdcbea6cd6cbda3a22cbd35eb3cbbf53b0cbb14404cba1b589cb7c5be9cb77ff1ecb675e3acb659ce4cb646bd0cb4aa7c1cb3ad4fecb2d0fd3cb2cc552cb1d36d7cafae664caea4580cae73d85caca9383ca9c564bca75b749ca6e47baca42c255ca3e1352ca31f309ca312dd6ca208cf2ca2037a3ca12779cc9ef0253c9a669e6c9937316c96626c1c94fa421c9481d01c9466c00c945af56c916aa06c911dfc5c8de771dc8d83322c8d56d11c8c7923ec8c64c66c8bdc068c8aa3567c8a2fe5ec8945d80c88d1e7ac889e162c8838eddc87f0d77c86d8288c85ce1a4c85618c8c82332b7c812377dc7fe37b9c7f49956c7ef70dec7c52a9fc7c10a65c7b2556ac77e5589c76c657ec727a273c7199a35c710ef76c6d960e8c6d73819c6b55636c6b2808cc6ae5471c6a1dfa8c69c7c5cc67edfc7c650fd61c6384f4ec629d5bfc6296933c5a3117fc5a2db21c5981aa6c558d4afc5331343c4ee13dec4d86319c4c576f0c4acdd26c4741b52c46f67a4c46a9fa0c45d7f63c440f83ec3c1acdcc3bec6d4c3b63d18c35bbdb4c352e466c345e364c343f90ac3383c0ac32af0fcc301383ec2fe9dc3c2809e6fc25b6ab3c254e5c7c2320df1c1d6ec01c1c4f598c1c483b2c1b4fd2ac19a8cc1c18f86b1c17cf1e6c1776d27c166cc43c15e6b7fc1185abdc0fe7a12c0facb24c0f89d14c0d9eccdc0b0b5b2c045925fc019cdb2bffdc4eebfa1d070bf9ed0e3bf9865f7bf954dbcbf54e7e1bf4c66e3bf3b5d84bf371fd6bf32cd32bf28f20fbf25cba4bf18d554bee4226cbec36807bec34bfabeae4e80be7be676be6ba7b4be4ca7f8be34678fbddfc277bddaef19bdb9dbcbbdb4b611bd812f51bd7c1ddabd6c5235bd65d47bbd4b7f3fbd2ec345bd27d6e2bcf7fec2bccb5966bcae206fbc968a54bc29a1bdbc201908bc0f0bfabc0096a5bbecb4f0bbe4f05fbbd91c90bb941e90bb55cf58bb515dc9bb50a844bb4b2075bb3bc00bbb2ca289bb110cc4bacc2992baca9af6bab45578ba341476ba280325ba1d23cdba09ae18b9db5d9eb9cf2a5eb9c59871b9a479a5b97041cdb95f55e0b95dcbd0b9313b0cb924644fb901043cb8fc8e80b8f43ccbb8f30a03b8ecf202b8ebc31bb8de5e6ab8d9ccb2b8a7fd10b88cd3adb8734299b859ec47b8578c03b848d661b8410a75b816f71bb7eec3e7b7aba720b7a38c11b7a361dbb79ef908b791755cb78f1d9fb788a659b75d43fbb755704bb751c28ab73e3fa4b738bb99b70e03ffb6eeec71b6e55a6eb6c6927eb6aea9c6b6717a5db669befbb647a44cb6385a00b61d59b6b5e273d0b5c9934ab5c3259ab5b3db4eb5b10678b5ad5331b588db30b57f1093b55df51eb555e879b555948eb5460ce0b508ac97b5016c9eb4efc633b4e07640b4b96e36b4b6dc1ab47c5452b460f5eab45fbaebb4585ea8b457b551b44f8fa5b3d88c1bb3d3a69fb3c63a72b3c305bbb3c1ee21b38dae65b35ab61db33e78d7b324a9c8b323599eb3156dbfb305fcc7b3003527b2f6225db2eb2ee2b2b8a904b2a15077b29cd563b2951e58b28b3dcdb271a3abb25fad42b235579db22d4d24b21cd1c5b217977db1fbdc09b1f92329b1e100acb1d0d32fb18b6b2bb186149eb174a477b1677e2cb1651e40b161cf53b15b9064b1530785b10b3f04b10195ecb0fda708b0f7201cb0e09f8eb0d041cab082d3c0b041d8e7b0393b69b00496b8afef9f8bafe3a05aafe390abafcd84dcafb49c0faf9fbc0caf6ec361af58a641af4ae5b2af49062aaf397abbaf36a8ddaf0e50beaefea7dfaed7363caec66700aea7f8b4aea71e47ae9295f2ae36ce81ae26e149ae0d7e17add8f86badd65aa1adc967ccadc2fb21adb8020dad871259ad865177ad5e954ead2f8b3bad17ebeeaccb64a3acc8b268acc295a0ac9b4e4fac76927aac72cc38ac5ae3faac1e165eabebbaadabda337cabc293a3abb05f74ab9dc97fab912b6cab71f745ab6c8c6bab1b2499aaff2903aafa734faaf6bea6aae61dc2aad35030aaa159bfaa9d43edaa9a4903aa90b56baa8fd7c0aa789770aa3830b8aa1e2565aa0af977aa0229cfa9fd1b00a9f9666ca9f96368a9f8fd4da9f76fc4a9e6e1d3a9d9454fa9cd801ea9bf1bf9a9867ac5a96585cda93a44d6a931a8dfa8ff198ba8f4a3f1a8ed72b0a8cc7a99a8c9c0c8a8c28c89a8b51ad6a8a11cc8a895c97ea8897b91a8636b38a84f1beaa8350774a8166d06a8127e22a7f576a8a7ebb8caa7db17e6a7b088c2a7640a9fa761324fa748ed99a73b763aa7306a56a70c3207a6c97329a6c30ddaa6b3898ea67e0e6ca67a2fcaa66d7d5ba65ddd44a6374d87a5f98fbaa5f7ae3ba5f04c38a5e0c48aa5db3e1aa5da3a36a5c032a6a5bbb910a5b0a53fa5a7edc8a58ce82da586ca12a51f95dfa5170bfca4fc9086a4e7582aa4d200c9a493e50fa487eb41a460f21ca41b9449a405bbf1a402323aa3be1148a393e9a2a3916cc5a38867ffa37ae898a36b62bda3578c40a35360aea34b4fd5a3439abda30a8e7aa2e63e80a2d76abda2d1174ba2d0f239a2c051f0a2bb03e9a2b84058a29e721ca29ac02aa244daa6a23a6384a239d8eba1e754a9a1c05bf4a19cf164a1985eb2a1741b4aa16884b3a15ed43da15eb1cca11422c3a0f3f7b4a0d940c9a0c35cc0a0ade0fea0958c4ba0867612a06e7c78a04f53b9a0435195a02212fca00b8f749ffcc4a29fd763a39fd4384a9fa908689f9efa779f9edc259f8430a49ed42fed9ed041969ec55fdc9ec3ade99eb556189eae3df59ea07fe29e97be739e6e4c9d9e59323b9e4fb13b9e2f6dff9e1ecd1b9e185ee89e0c72579dd1478c9d9eba0f9d9bd8639d8c993c9d85545a9d52b2079d5085369d45b5999d326ecb9d0e66d49cf8d7e19cf305349cd62a569cc4bd7d9cbd0d789cac1f969c930a4c9c680a2e9c5d4b4d9c43539f9c20b0b79bc00e449b869c509b6b427b9b5aa1979b434fb59b2a8f6a9b2908d89b2713ba9b2527e29b08481e9b06d07e9aca08cb9aa0a9309a9c2e3e9a15b7c899ca5d9999882a5a99646470995443d39945dee799331f6c9932fd9c991e2ec199100fb298e9f1bd98d5330e98b6a0b3987ab1449848dfb39835fe68983222019830248897ee17e397d9801d97d7d66697cff03297c6e9f59789e5b197780baf976679199757139a9737ffba97374fb897369a9e973522cd972143f0970a1d1e96e5ec6a96a273fa964ef3439648cede962b4dbc96279fd7961dbb2d961d4166960a601b9600047595d708f295aaf16195900fcc957d89ff956f485d956488559551f40f954f8c53954445199541e522953dd0f09533a4359517942c9509848094f9f60594f90b4d94e32d1294b0af7d9496d97e9485fb009483852a94773e67945d6b3d943931e993fe390493fc0c1993c14d2d93a308339376bd309336f90f930bd7a39304b1cc9302750492db9ec992bf329892801995926f78b192432221923ec5569236df469234dfc991f29b7991de7d7891d10c7f91d06dcc91c1ac5c91c0df5191964269918fe9f5914924ac914440bd912aca4a910a4e3790fd215090e7a57b90b1e1c290a6350b908ae8869066a7f2905ab6019047d4b69021b659901e57f38ff61bba8fbab4cb8faba9978fa408ff8f93681b8f7924e08f46f91b8f44fba28eb984c58ea518bf8e9e53b78e9752028e8088088e52f9278e1e135f8df268348ddffb338db2d74d8daf89b88d882cb38d6342948d606efd8d2a47f48d1d8a218d09df798d0468dd8cfe0d8d8cf918d88cd9eb228cd5fb808ccd7e398cc6355b8cc34a758c99124c8c713eff8c60bff68c56bc3c8c48ff878c19f9ea8c0de2678c04429b8bf8042c8bd209f98bbe5f2c8b68d9708b362ddc8b0b6edf8b0530088b0363c68ae4a0b88a9fbf0c8a8b944a8a86832b8a80b1568a6ebaed8a5183738a33e54c8a0830d48a0094d389fe94fc89eb4b3f89dea09489cdb54689b40d1f8994f1f489903bed898910dd8983b2228980958d897c1621894bb6608949b6e3893cc9a2892ff74d890b741b8904922b890195c888fad33788f8d42988ec286c88e7337f88da147088ab789b88879adb887f16ed887a947b885da7878850c191883fca6e883d8280882056c7880b04b4880792f788031c2987fead3687dd153c87dc928787ae7967879bd815875813d5874ecc9487495a38873d2ba4872c8ac08724670c87061cf5870418f4869fe85a869ed8e18696fa03867e0b23867867858676dd588671c09c866da64d865378a086396cd5863161a28621740c860719c085dc9ccc85dbf4aa85d00b2585cdc2aa85c7ba5485b957bf85b668f78582db1a855387138545d441853c6da1852cb7a88516052484f300af84da7ea884b9e73884aa5bfa8498666084733a94847283a18471450f8455466b84010c3383ec1c5783ea911b83e243d583db7b7383d8a0998391659983774ad98368a75a8362af9a835a0e95830d264783040cff83006dc282d196f082cd4a3782bf462c82b35e36821a07228215499d81ce29a48195887081882c67816fd20c81566ce1813112e68103b19c80d735c980a5d0628098893c8090ed3b8030bfbe80196945800204047feeeb8a7fed4f5a7fd511697fcb19c87fc04fb57f8f6b957f8ac0b57f68d0a87f67ba047f6598ab7f5a58137f433bcd7f3ab44c7f33c08a7f1b3fb27f17f3437f1099957f0642037ecc32147eb86f167eb0af2f7e8d1fde7e6ceaef7e6bd1747e63a3ae7e5990f67e34747f7e18f00e7e0d6e017dffadce7dff59e37defd2357decdf1d7de5ac057de3a8b97dd307d57dbd09877d8bb4727d8553007d72900c7d679f037d5e3c647d3e41907d2619a77d222ab27ce4e23f7ce384dd7ccb40117c897a937c6fffc77c647e567c5aab5b7c5783c87c4e62d97c4033277c3be2ad7c019d987bed6ce07bcd1ef37b9974397b940a667b8bc1ca7b626e597b1de0ea7ade551a7ac6971a7abd5ebc7ab5b9a57aa62b2a7a7f1e0c7a38efa27a17b95179fd85c979ef2f7b79dee67779b078ce79a76c5d799e9b1d7952c02e793529577930ebfa79154c25790121ef78aa163b78a7c6e478931d5f785e61647846b4bb783bc293783765947834f207780e9ead77e9843e77e976bc77e1bdd977cd501977b8161377a53e667784480877702c55773ffd8d7737df297731c2e076f9f05c76ec778876e488ad76e438c876d82bd2767da7c2766009fb765120a17624b27476204ff1761957c775c5583b754c002474ad46077474a393746c58f8745c101d745a5c5c73e0172b73cc6e7e73c9ec91738f78a0736e63c6736ce3907364bee9736339f3735d5d287359fdd673569a977347efcc73399d1573399270724af0987233fbfa723352a3721981157218500171e0f40471cbca9071ba3c7471b4296d71973805718d47f0718852207171ed73716b86f1715fe0547131bedb7104069570f6a68670d1bfaf70bc4b1b70a416107070bf6c7062e120704d40fd7048dc32702a233f701f524b701844616ff86f176ff74e036fed3bb66fd64ee86f825e746f5041c96f4102ab6f260ce26f2375c76f19a2d86eec011b6edd333e6ecc8cb46ebc3ce06eb06c006e9f9a586e9482856e7004a76e54313c6e4952596e4699fa6e3742d36e36ad826e3239ba6e29607a6dcd7e666dc4d3a76dbe620f6db6273b6dae629a6d8334676d7e56086d74e1156d65f7bb6d5c35226d4e70b36d37a8b86d24a37c6d0f25966d0a23a46d04e1926cec337f6cc7d4736c9d38346c9c715f6c78b07b6c764e926c7110fd6c4bfed76c1226626c00e3db6be6f7746bb296106b9d1b226b6f33766b33a7426a9c36266a89e7256a7234426a6b71b16a5cc6e66a551de56a124a086a0fa1e56a08a2c46a01a92469e68815699f032d6993cd966993869a698fb28e69620963693482a0690f4ee46907402968fd587b68a95657689d293a6896ce626878d9c968771a906874b76e686679ac6864046e6848a67d682ecf3568124fb067e11a6067e061be67dbd25967d8b85267cc7a8a67b864db678f611b677ef072677bda956777b83a676218176715507c66fac1a566e41b2c66d9335466d926a666cf03c666c8927066c7373766b8544b66b45188668d4ac4666b3015662ab93c6608cc1265f63a6265ea6aee65e6b16365d22e5765aaaeb3659b941b658c26146577302b6569bd88656232b165503c48654c19ed653ccfa165103e2f650bccde64f5140664f359b564e9b22f64e84bc064e6e97164d9aac164d1f48064b87cdf6494b7026493a6a8648ed34a647d685e64782fb4647380b1646dbffc6465337d6457cb22644c3778644a01ce643960ea6423fcb06419b8ac63f814d263f1524163e0a9a463d81f3263d52d0c63bcb2656399e5036385e817637f3d97633945466338f9886338891c63229e15630da72a62e02e9162c2f02b62be13e262b47ad66291f18f6272400062627d6762399530622e8c15622309ca61fa97fe61dcc2f161b77ba261a5c618614451aa612cad8460fd98ca60fb5f2f60dbe75660d70a6960d107fe608a8a3f6076e07d606993e1605cc732604b59fe602425fe6018adcd5ff9c7c35fe987615fd848805f9bf9465f924f2a5f8db0e35f8bdd555f75fba95f4c394f5f43a64f5f40b7de5f300f355f2726ca5f0dd0785ef5f17a5edb494c5ed673aa5ed1fa7d5eac43b85ea6691b5e80ce475e52dd395e5240fb5e4f5b535e10d1445e09547c5dec9fca5debaa775dd714815da9dd405da2d0a25d85db065d6c63e75d55c4665d4d08b35d4b5cbd5d229a175d1da32c5d16bb145d0bc8a75cfb887d5ce410b75cafaaff5c9f2c5b5c9c3b9f5c9b9b855c8df7715c7e6fc35c7709cb5c655e235c6171ce5c4788155c3ce4f55c0b0b515c0978bf5bf9f1115bf243925be532f75bb4b7355bb161eb5ba3aa645b8857cb5b6d52675b3038835b139f1c5afe9d555afcf1dd5af0e16d5ae0a49b5ad583625aa9b2495a813fbf5a697dbf5a65220c5a5bbc815a4192965a33394f5a10ea7259fcc10d59f10be759e36fee59d73dcf59c951f059b757a5599f1313599559655981d442596c8d35594902895940e89f590f6f1858e1315558e0db3e58da3e9b58d1539058c986df58afc03a5884d50e587bd20a586f8e01586a45c8585c8d5c583f4f5c583609eb58079b0257bf233557b2c10657b18b3957ab044d57aa381357a035625799ac715751812257397d155736b7f157369be357217c3956ed1f9a56ecfef256c77cc156b48c0556aea04e569c2d8956764e86565936c15653a03d5643efb45622a79255ea8d0e55d76b4355d5b7ed55b28c105582840d55467a23550ef43e550e385b54f282cc54e6ef2254afeaf05488edb8548425fd5473bd9754704c7d545d7084543af68a53fdf7ad53fd3fdd53e058625393cb245343dd19533fe2bf533d00c2530ec82b52fd6c5752faf68652e19a6952e1515952d4a89f52d0ddc852c2410c52b6d39e52a9a88152a5085f5299976e5284176d527677d45275fe6052450f9d51ef311d51c83aa351ae68b6519c40d7517978a051553df051495047512459d05109ed8850edc8c250ec14e950b358a35096ab5c5081644f507ca788506e8a135048e9a85025d593501fbe9b501a20334ffbac9c4ff891e94fec9ffe4fe1b3304fbf4f3c4fa83aa54f7da4f94f68ff074f4dda534ec662534ec250084ea6c4a34e95284a4e602e4c4e3f808f4e235eaf4e0b8ff54de44e874dd8a58e4dbc049e4d7a41ef4d4390d44d029ec34cc54b104c6f9d414c5e08544c4db1d04c2dbb054c0cf3964c07dc1d4c07474b4bea6ba74ba93c534b8874e44b72479e4b690b814b455ee54b2c69154ae8b86e4ad9aadf4ac0ba6f4ab6166b4ab1fd2b4a8b75b04a47cdd34a2eccc94a23b21e4a1c8bec4a178e3a4a0b707149dad83b49d7182649c6d9b949975fcb498b4eee4980fb1e496ee81a496d634e49458fd649182edd48ee47b548e0cd5a48d287fe48ced33a48c0ebb848b9ec80489046b248871d6b48809ed248696fff485fd763485c4ea8483930ea481b40a0480bc800480b6f7b47f0c2e547e1a26647bb165447a7dbe5478550b44761c52f475f4f744757b373474d594d4749707c470ec8cc470365f14700d20246fae9ef46f802ff46e02f7d46b5b1c246a34f75467c19f9464c7e24460c79224603d2ce45fb03cb45e78a2d45deb97b45b696cf45a9ff64458425c74575056645572ffe4549c3d14533b1274528fc4044f8282e44e32a7f44e30c9144d4b1d744d2b14c44cc431944c5451f4481ffa0444fbc94444b83cb44407d6d440eef53440576ee4404696743ecd33043d8348143d5b21843cf657e436847f843641d5c4360f5ae435cf8b642ef4f0e42e8fd3242d3b625429d4bfe4298f4d0423ed1eb422542974223d4bc4223b96a41f733e641bf117a41b914c541aa13cb417c135a41686c45410c7d1040d06dbb40bbebd440b8640240895d9e408615a3406272ac400e846a400828043ff5a0053fe62ee33fdb88353fcec39a3fc3f3e33fb3d97b3f8dfe1d3f7125c23f2fdff43f209f1a3f1eddc43f09cf503ef795c33ec6f4af3ea755833e9effee3e889a9a3e7f7f1d3e7ace263e77f9b63e1a5d4a3e15a91c3e0cda193dca35f93dba82b03d61553e3d45b7473d446dfa3d3d61c93d0f6bd53d0421b13cea9a293ce385783cbfa9763cbe444c3cb1f6273ca58e5a3c7a48053c5ed5923c5b85e23c4ae4fe3c48b8133c07227d3c0370843c005fec3bf5c9533bf1b5213bf03ae23be788663be5c7103bda1c393bce0ed43b84a3493b6493ae3b6016df3b4990223b1a71bf3b079f533af8ca1f3af78f443a8ebc793a75315e3a56ec643a3217753a2dbaaa3a2b29723a2aa1613a1e2c2f3a1d19c63a0d8b4b3a09a5a939ac02da397316c9396f422939563e79392280bf390ca67539050a7438eac37738cd2bd238a2346c388d867e386308c3384c4e3c38346cee38210b053808474437fc993a37edc4433797b3993792baa9378c107c373dafac373584d93724cc6836f0e97736e1082836c5e95936647b003655777135e47b7b35c225f635b8eaeb35ab001735811cfc3568c275355ffcc935561a4f355237e8352acb17351ad6523506dd5834d19b9d34aaa9303496830234687c21345a8e613458cd0b340bd0e833efef0a33ec611333d686c333d49c6933cef8ac33c92aae337a198c332e4f5e33252330331a59ec3314a427330aa06d32ec0e1232cdde1b32904d6a32678f60325ea526325e673c325598f7322fae96320bceb8320938e3320287773200f51731ef0ede31db300131c1f76131bf531031a8fe1c319884e9317daee4316a902c3156b14f313f787b311e7cc3310ef3cb310c4e0a30e7c97d30d8948a30d7e159309284c5308adfb530827da7306a23da300af8412fff9a912fe58b402fdae2252fc6c3852fc370912fb2f75e2faae91f2f3ef1df2f2e78ac2f1c82432f04a5c22ef1c4fb2ef166b12ed47e912eb5f82a2e90df0c2e872f772e7b50b82e3179782e02b0c52daf43d82d4ec5d22d4046042d1d46062d0190772cf5fccd2ceecbda2ccb74fd2cba451c2cac748c2c913a042c8a59dd2c83ef562c7b9e852c74d3e32c6a4d282c1b7c3c2c1236f52c05db2b2bf161982be672b72be447cc2bc6e47b2ba070f92b9246ee2b89ffec2b6dcb692b6d4df42b56bc482b2667d22b2074482ada13442a9ee1e02a8e14802a0b8ae42a0988c22a091dd32a00e52c29cd1eea29b507ae2999d3f529812e68297c667a295823502941afa728ea8fa628e7e8d828d3c11628a877cf287f6746286b8869286975c9284b3115283c10982825fd5927ecb87327e4f71727a17ea727979300278f883e278f133e278b21302785117f277efaf4275566592748771b2746e71d273f4cd82728fe2527021dbc26eaec3626e7f7e326c7ce7826a6ac5e26a47f732694c41d267ffaf6267bf0fa2654771b2653c8f9264a8cdc26434fc626197cdc260e3c4425f3cc8b25eded0225e8fe4e25d6b03f25b178f22587cf7025465092253688aa251f7a87250cf7b124fd5fd824bc599624b4d0a624aeb51224a2ea5e248e2de92486f0d2247d4b2f2478e126246952ab24639cec24627c79245eea76244e4992241b8334241220952403a2f423e97a7e23e4696423c9070823c24eb523b3fcfd2398c670237f244223494c632348b31c234809c5233dd003231ab24522d0e41f22bdf08322ad2139229e8f14229d998b229438d5229287d4228d35432282250e224d586a222b999721f4346321f168f921ef1a3221e57dc321d3e0fd21d1c51b21cb294b21a2756821a2349c218e4a67217299032161f81f214830db2127925e211dc71d20dbea4e20b8815220a313ac2096bc3820901828207ae649207599cf20645cff205686c120527f4e20453f6e201035af20028b441ff1ea601fe898301fe194e61fd635501fd4367d1fd0f4021fa614781f75f1931f7585071f4701901f3ad4731ef9ce311ef172e11eeef6f51ee881861eb655c11e6a25c31e66f5e51e5533b31e5423f21e49fb821e2be5551e247eed1e1c9bab1e0a557a1de5a7111dc75c581dbb83781db9568d1db3e5d21da99b371d986cde1d981cf91d7a762b1d4dc7fa1d0c28ba1d0735d91ce96dca1cd896a51c9b1dc51c793c6c1c65dd691c5337021c3c0d031c3438051c0a61181b9bc7ec1b8db8401b7e6df41b7e29c51b6c06611b2887c41b109f861b0ff44e1b0612241af8d6301ae2ee731adba2851abd09901a95c00b1a93fb5c1a8efd7a1a6f7f781a48d9f51a46e6f81a2247f71a0a7ec819fcd18619f5dfd119d58e6319ce1f25196e78c019432f79191a204e190d7f94190bd5d518feadf518edec4418eafdb618eaecb718e1699018c0b503189843371887701d18833baa1876cf391864f128183c3651180f83db1801ce1c17e7646b17e5a30c17da048217b7eac617b2db21179b440317482a8717416408173f371d173eed9f1724cbe016fcc06316f2ec1616e8a3d816e4a1fb16e1e14716cc289216c839ae16b17e1a16ab323416a172ea16a0dd3616979b131693d8441673f2b6165aa2b51644ff5b16290d6e15f20b5c15cfe06115976cbd1591c065158d288b158454b2157f2eb5156fa5b6156c34dc156450311562286d153d1f501523e8d81521a87c151398d015040a5514fa851214ef86ad14eb270414e9e42e14e03a6414c2e3b914acf413149a42f81490f9a61472464014691dc3146750fd1463d65d145d28981438b88e14323a39141845661410195313ee27d013cc79b213b99a8b13a973e01355c9ec133946be132779721324f52e1311b44512e474d812e28a1812db632512bc9b571293b59a124ce4cd1240589f123f25d7123d6f2911c2898311bf18f9118d2649111f55e2111eeaf81116995a10d3f4f410c1514c10b0b068109a6c46108a5b7810696a46105a1fd31052e75e1052152610476acb1010a93d100ef07b0ffc57ad0ffac59a0fbc05800fa1c8540f8c2a8b0f6732180f613cd30f510d6b0f273b940efff7220efd224c0efc8aae0ee2b3660ed4f7040ecb2c670eaf707a0eaa10f20e96c4cb0e9445ef0e43454c0e27cbbc0df389260de5b4320dbd43f80da47a7c0da3d1250d7b1b680d75941d0d71cec50d6f0a740d4baecd0d3de4880ce1ecb20cd451100cad9e360c9e4f1f0c8612880c6a6f3f0bfffe1e0bf2eb490bf2ce590bd3f3140bc422600bbdbf7f0bba15e50babe3940b902e050b82e5640b7659c60b6c61100b384e990b2c13e50b2764e20b24376e0af175470ab92cd60aaf29610a8a31330a4dc9340a4db1c00a2cbb6209ec6d4d09d04e9709c3a0fb09b6dc7f09ae082409a846be0990fda4096032220926243108fcc6ae08f5818808e27046088e02cd0885968f0846d43f083c35aa0836335b080777b207fec76107f4148807d77e2807a798c1078aee9a073a7f8c06ff3e2f06e4569906cc91fe068a8a47067ba70f06411c980612a1060610753b05f78a8005e7576505d2888105ce744f05bee80c05beace605705e3b054f53af052aaf2605280c9b04b8a83f04b2fd1004b2b3c8048990ef0483e18e047efb400467406d044b44d7041a43e103fa7c8e03fa00a503f3557703e95fc103dcd13f03c4b34403a154990397f4e80353108c03457f3c032e959d0319425402fa304802d2969902c782a502ae4e9e029971cd02834e80025729c6020ea85d01ff6c2701cd7f80016a5b80016288da0141927c0119063d00fca49600b026730095096d0035c6b4002ba7c1
  | 7 => 0xfff404bdfff044a8ffe01c0dffe0063bffb08c4dff5ebc58ff45ab89fea049edfe59f293fe525d6cfe346d22fe09ef67fc65aaa6fc587724fc25a5a4fc00b6affbc32be6fb8e31e8fb62f053fb4228c2fb1154b0fb0c77c3fae405f7fa1ea370f9e89200f981a6a9f981747af9762538f9087b90f8b22152f857fe6df83e6f19f83d013ef7d9001bf7d83dfcf67b9f2ef627b0ecf5a72a9ff5490c76f510c245f50af0bcf4b82c70f498ab9ff4912638f3ecc4fff37a81c0f2cb22a9f291fab6f2641180f2198c6ef1e73b56f19dcfcbf1794361f04b43f7f026b7cdef6f6afbeee5584aee1cb550ee15c5bcedb0e01bed4eb15bed0a15f9ecfa34aaecdf15dbebfda7fdebc42c99eb81eef7eb5889cceaafaf84ea81a8a3ea058d95e9053a94e877d1a8e86ec579e848db18e8083b60e7f45c83e7db23e3e728204de6f75d4fe6f1c10ce5feb7c2e5dc9d13e5cc23e0e5c415a1e5956813e5581e61e535aec5e4cf24ace4243d61e3cccd25e3c8705ae2c5a10ee2aa6686e2a3865fe26d60e6e250adfae21f07ade1f083aee1e010fde16fe8cae022b544e0224a55dfec0429dfce3430df915050df716c4adf714fd2df03bc28deeced98deb76cfade645d97de3f29dbddefee64dddcf80cdda8b4c0dd9e3e01dd6e92dbdd58795add445792dd422aa7dcbfd8e0dcadf09fdc951d7cdbefdcc1dbcaa574dbc45017dbc2d9acdb4fb52cdb38a709db262433db249c06db168c5adb06fddfdaa01d54da920da8da827f2dda677614da4c85dbda2fdbd9d9cd297fd9973b5fd9857ff9d96278e5d961df9ed9613647d8f8bb6cd8d71d05d8b6c60dd8b4ec77d8ad6557d8abb456d80846b4d7ffa353d7ed0d7fd7e455cdd7bb611ed7a776e9d77b24a1d7777fd3d759e1acd72a72f5d6f516d0d6d1add4d69412cbd67e256dd6296231d60b16e2d601c4b2d5ea2084d58eb189d5082377d46e6035d46784cfd4632804d4528720d43dab6fd412257cd3d963a8d3d4affad3c2c7b9d320625bd26c6384d1975647d18532e3d129cc08d0f4cf07d060137ad015fe08cfe74ba7cf87a542cf334cd0cf0718c6cf041939cefa9612ce9c682cce8ffbbbce8e3a65ce7e1daace28b05dcdd0f00acd5a908acd581a21cce16630ccba9f6cccba09b8ccb0c795cc8d1f38cb85615ecb1d36d7cb0310b0caf966e6ca7d02dfca76551aca3171e8c96ef66ec940a5f4c92ae0c7c8598521c8585259c843a6c0c7a652cbc72fc5dcc6c9dceac6a387fac6734c55c613f21cc547bc26c51923a4c5164ecec4ee2386c4e458e9c4c89cfcc4c33d74c440f83ec40cb5a8c3c63e40c3bda6fec3bcfda7c2bffe73c25b6ab3c2021db9c1ed1f96c1d6ec01c1c4f598c19a9ff3c18f8648c15e6b7fc0eb5cf4c0d9eccdc0ca6696c066de42c045e7e4bf69df0ebf54e7e1bf48e8b0bf32cd32bf15f330beae4e80be9ec311be4f5fddbe0d410abe0c669dbd3e40c1bd1d4a63bc94d391bc29a1bdbc0096a5bbebb503bbe7a0d1bbd8148ebad1d4c1bacc2992ba806cefba647159ba028c43b9ff9159b9f5fdc1b9dddfc6b9836dbbb97041cdb9677225b95eabbeb924644fb8ebc31bb8e0af27b8b29e4fb89f8d2cb86461e1b859ec47b827d4dfb7eec3e7b79a4fcab77bb55cb75abefeb715d118b6c952f5b6c67aa5b6ae35efb6717a5db618d1e4b5e356c2b5c3259ab5b3db4eb5a79873b55ed810b55df51eb5460ce0b50d361eb4ec1268b47c5452b461d8dcb44ca080b437491fb3ed3397b380dc9fb323599eb2f6225db2d0ab13b2b8a904b2b0982bb271a3abb2363a8fb21cd1c5b1aa22fcb19f2141b18e7099b174a477b125a44ab10195ecb0fda708b0e09f8eb0c41c93b028a516afd3c4ceafb49c0faf8a324caf49062aaf3cabf9af24645caf04247baec66700ae2aa832ae1a9e6eae0e1321adfd06c9ade39566acea9cb0ac73af2aac7235afac6038d8abeb4da8abc293a3aba89bf5ab81e87baa8a7038aa6d9074aa05f186a9867ac5a97b001ea92fa5efa9272224a8ab273da84f3a13a83a7b64a7b088c2a7ae2809a796b2eda6ef2e07a6dd5405a5f98fbaa5830383a58289bca5699e35a4a1cc13a472519ea45e53a3a3750ff2a32c4482a269fa22a1c05bf4a19a281fa098ff5ca06f968da06269a6a0476b41a03bf93e9ff030dc9fbffe579f83a0499e4fb13b9e2f6dff9e1ecd1b9e0a61159d5fe8a89cf706f49b37524f9ab1f2899a6a785e9a54f1f59a006a7899e5f9ac995093959945dee79932fd9c98ee593398e8fa7898e15e7798aeff399869da81983f5cc69832220197c2efdd976cdb4d9768647f97425d9296c753c496bd5c2b96aea28e9689af62960530b095fc425995ddafdb95d2eea39596a9f89586bc629541e52295413d0094f90b4d94e112b494ab1c9793d68d65933de8ef92f6adef92dc932f92db373d92726e9d9236df4691a7fc0090fad0c6900b18b88f9608148f7eb19b8f5433e08f5297b08f3a59bf8ed89f168ece18fe8ecd025a8e9908e08e75e1eb8e18cfda8dd119ca8dc2e8f98d825abf8d72b6578d6d02c98d1bd0a68c48cd338beec2e98bbff3b18ba57b7d8b9f88628b124d088b0530088af952bc8af032598a80b1568a6bb3a78a2bdf708a1b01fb8a0b73808983b222897c16218962ce1f89442ecd8910a3978904922b88efad3988ab789b889a71ad887a947b88031c2987bdfbcc879bd815875813d5874ecc94870418f486d574ab85e2f01885b668f784e1c9768417516e84128e5d82ca073f81958870817ec96b817d985781463c5a81037207805beedc8039b9797fbf966d7f68d0a87f52840c7ee0bec57ea64b017e760e2b7e089d657d9782107d32c6bc7d3064e77d2a1bfd7ccb40117cbb0c2f7c6a29e87c517bd57c4e62d97bb1472d7b4c3fca7b07406579ef2f7b79cf699f7974ea3b796c10ed79154c2578f915ec7899caf67874973a7862a0d1780e9ead77fc16b877de221f77ce29b1777ff8ca777798067731c2e076e122eb767a98d2766009fb765ebee6763e7baa7632fa3975f2931a75d0786b756e1468754bf9b9753ef82b74dc788174cf05de74c77b0774b5849e749512fd74711534745a5c5c744efa85744d9416744c31c773f8eefe73f41ba073d3085273ca7bd3737f0102735d5d2873569a977347efcc7345f1fa72e485ed729e41de724576e77228388172235c387219c32c7205e177719edd8671885220716a8a50715fe0547154ec92711cc3f870cd81ff7062e120704d40fd70412fac703650546fefd2956fcedc376fc20f886f896e546f3d90d66ef797806ef2f9396ef125ab6ea600346e8c6f206e7318ce6e4091a26e3742d36e118c0e6dc4d3a76db8258f6d76199a6d6e9cd26d51e8206d0f25966d0818f86c82eb826c7110fd6c60d0d36c14f3556be3b8196bdc52216b5f39676b4a7b4d6b19ff8b6b08f2ba6ad29abd6a9580d96a78e7726a623a3369e6881569dc324269c104d769a6daec699881a5696209636956543d693c8625692e9a46691961ae690f4ee469045b6968d1d58b68ba7cfe68ae4adf6878d9c96874b76e684679ab683f86f168369be6682ecf356815089068124fb067e11a6067d4d65767a497b2679b5241676ce35867246b8b6718095c6716d38f67104ca3669ec56b669c0047665267f0665247486619d45b6613e8a46608cc1265e6b16365b8e89365a9380a6587efe8656232b1654fd5646517d46664e7cc6364abc279647380b163ee360e63d594d363a03ee06363400362e823ec62b47ad662a52b15628fbf016274108162603edc61fa97fe61dbc02a61aa57f3618b23cc61139fd660ff4a4960dec0f660ba864660ae989d60515d3f601229d460000e5a5fe6aca55fd848805f7eb2545f0dd0785ee2ed4f5ece475d5eb322a95e7c97bf5e2baaa95df4446d5d4996dd5bf9f1115bd4e5975b3038835a1b5ec159d73dcf59ad16295994151f5981d4425970b8c7596c8d3558ff6b0758f0974458d97e7758d430705853900b58341b9057b18b395777de53570d243b56c70d8556aeb8d2563b3f8354e96e1d54bc7854545d70845437f9a254318b6f53b504ea53a5c5c35369b1bd533afa6e52c2410c527677d45238fe7b5173ce1e515c7c3c512459d0511ffd05510f5c2150cdb49b4feb5df94f7d90f74f6d705a4f293c394e95284a4e2c3d054de0167c4d7fa5a04d507c3f4c447a434c238ca24bdf905b4bc41de84b8874e44b68b8da4b5b11a94b56fd774b4cd0bc4b13228c4ac9dc044a5e12754a17658b49da79b449bc34ba498fe9b7496eedff495025964925042a491ba18b48d85f1f48d48a7f4888a538485c4ea848500bcd48327428480bc80047f2ced447da0bd847c851194762513347530c994700d20246fcaae246f802ff46cb0e4945d3e15245ac94a245276e4c44d2b14c44c5451f44b7803e446c25ae42df61e2428a6b86427fa2424279ec7d426fe8c34233267141249b66411e5c8f40fdcd3f40a4c0d14087e774404d11d340215d5b3ff7cd1b3f64e2e73f183fb43f13ffbe3ecdc0d83e93c1023e69ee183e570d513e56af073e17d9bd3df5bf0e3dec77cd3dc9a5473d96c1ce3d71405c3d67f91b3d45b7473c5414303bf5c9533be937ac3be0e6db3bcf957e3b6b23813b4990223ad313bf3ad2964a3ac388813a8bb0283a3f5b9a3a09a5a93a03bda239f4a7fa39199a4938eac37738e676be38a6f7fd37e7562b37a158ee3788fe93374a3f6d371cde2335a8981c357ec5323573849a355ffcc9355c68543553e0d334d19b9d344da1063408febc34060ba433ec345c3380cb8a337768eb3368eb4a333f462e32fe0ec632ec0e1232e46c983270b04f32678f60321aca1f31e76d6431e64b7a31b2a0c0317b9ae0316a902c3156b14f31370d713107bdbe30f781a130d7e15930d68b43308cdab430085c022fc9a5552fc098e42fbbcf172fb7c7a42fb2f75e2f3ef1df2f2e78ac2f0b5cce2eac49e62e3179782dcf6e192dcc3e3b2dbe6aed2d9d748f2d4aef672cfdb5342cfd654f2cdfbe812c6a4d282c3ddefb2c05db2b2bde84c22a8dd01a2a85857f2a753ca42a6b5a7a2a2251e629fb086129f943b229f445d02987904d297c667a296fc71e28d3c1162872c7ea2825fd5927fd8b8d27e4f71727a6747727a17ea727671672274aeb62273f4cd8271d331c27008c5926a6ac5e26a47f73266208b9264dec2e2647299d26434fc6263170e826107a8a25ef7b6f24f708bb24d4ee0c24c998872489312e2486f0d22478e126246d5dc3246952ab24506f5a23d78e9623cc99532397828f237f2442237561a923537026230ebc3622b664bb228a3d8421b647a921a2b77f217299032161f81f2127d1d920a313ac20849e382084334e201ad5ab1fffb49c1fb82fb41facb3211f763e501f7438d11f61a0031ecc7a6e1ec685291eb655c11e7fa6331e7d30f51e61d3041e47fbbc1dfc0d211df98e451da88da21d981cf91d5c5e661d4afc881ce1bef71ce063be1cdadc731cd7171b1c0397751beb5ade1b6546741b296ab61b1f5e3b1b112bea1b0c863c1ae82dba1ad1a9661a915c3b1a8cad381a528d711a1e752c1a0a7ec819b3118a1951b5a3193bca9c18c57a78188b6c87185ac9de1847b89c183c3651176cc00817640fb716f036f0169fc7e2166486851631da541602b3e8155cd2d614eb27041404d6fe12fd3d3e12b858e2127e8aaa1164b47d10f9d122107e4e930ee2b3660eaa10f20e83724f0e75b9e30db961e90db2d8f80d6f0a740ce0a9480c7263480bbdbf7f0afb1bbd0a8cea1e0a769d0b0a4db1c00a2cbb6209acf7ab098feaea09799dd7095fec4509562d4909360a7c091698de08fa7de008ea0a4f08db6d9308d0002507de6e5f07c2050907b56d5e074dff8a073d8657064087230638eb2206334cba0614d9230605cc8505fadfb705c1672c05b2d0120532d38304bff12a04ae54d104795ad30458ad160414e8d603c0edf503b1559d031bcb4a02d29699018b74250185b750015e8b6c0101e4f500fca49600d9e6f6007cbdcc003cdea5002ba7c1
  | 8 => 0xdeeced98dcbfd8e0da827f2dd77b24a1c4c33d74c25b6ab3c1d6ec01c0d9eccdc066de42c045e7e4beae4e80b8ebc31bb715d118b55ed810b271a3abb125a44aa8ab273d99e5f9ac9869da818ece18fe8a80b1567874973a77de221f77779806756e1468754bf9b974c77b077219c32c715fe0546f3d90d66e7318ce6b5f39676a9580d9693c862568d1d58b6716d38f61dbc02a5437f9a24b5b11a948500bcd3e93c1023bcf957e32e46c9832678f6030085c022f2e78ac296fc71e27a17ea724506f5a1e47fbbc0bbdbf7f0a769d0b08db6d93073d865704ae54d1
  | 9 => 0xc1d6ec01
  | _ => 0
def PT_I : ℕ → ℕ
  | 3 => 0xf23200000a32300001e231
  | 4 => 0x13e2120000e16100001033030001f671000019220400000321200006224100004830400005224200054722000015932000004522300024f2140005496020000a63400000e11010000102420005c72010005053430000002410000563200001473400002503400000b13010001233400005533400000142100000fb30300028b31400028134100029a3310007012400006d134000034b3040005982100004603420001c03300004c83400001453410002393140000e310000012e3410001f573000001c2140000b13410004223230003313140000e310200079433000040934300015a3400005b63020004b734000006b10000011e2410000c52320001503410000ae24300079f72000063a2040003a434300005a32000075c3300001563400003903430000b734100011f3410001db2310003693430005f120400000822300026f10300059a2200001473300003353410003f723100033034200010424000030e30100039634000031334300030530400070434100033d20200060c2300005812140003ba3030001563300002e53240002df3430000b82410001f61020001f51020000182200005652420003563410002c03430000253010005c121000009a30300028d3240000142140000b13310000e42320004b4b120001a110200016d30400008330400007932400045c3400002c33210000dc3130000df2300000e372000079f7300004e224300006d20100075c34000014810200053a34000070b3400000d83400002e93200007363410003d33400003063040006ad2100001203310000e3b320002ab2400002073040003cc3030001b23010001342030006b21000000ed3020002a33200001af3430002b33040001f61010000e11020005513300006eb22000018d3420000b43030003f91030000833210001633240005f610000024434000014d3240006813410003f02430002313200003c210300013a3230002ab23000012a3230000583040005773200001143420003a924200010f3040003453040000f53420000f23420001481000000e73140001096100003702140000fe2020005011010000282100000bb3430000e36320000a834300009f34300000a33200031510300008a31400007d34200006830100007134300032523200030d24300005c32400003d31200003e32400055134000003134300002d3430001a171000001e34300025f3300000ae22100000f34300052d3410001bb3120002922430000e31010002702430001ab3300002012420000de2210000dd22100001c2130002f73030002ae3210003c21000001f61030001f510300007b2210002182430002732100001dd2410000f120400049c3020003f910000039524000047b34100070f3400000252400001ed2420001eb2430005016300001e42230001df22300053d3100001d92420001a110300044e34000000c2210001ad2430001a52240006a034300018b2430006fa1000001293410000df24000079521000016f2340001090000006d53400001672240001d221000002523000032232000014a2320005016200000e30000000e10000001342040000ec3410001091030001193410000e11030001052420000e1a100000282410000f024300006b0000000e82430001b13400002bd22100006bb010005c53230001ca3200001873400000dc2420000c924300050e3400001f57200006da10000006b10300009924200009424200008d21400008c243000085243
  | 5 => 0x862520004db1000000852320000842230007dc60100008121200008025100067510300004823000001e31000007621200005e21000007022300006f2530007903540004fe25000006d2530004c130500002d20500029c10200062a351000157a020005481010000ad7130000263100005f320400065110300002610400005924200064a10300011625000005325300005225300005024300004d23400004c25100049630500004525300004425300004225300015230200003e23400003c2540007aa2200002651000005a610400045ca320001d474000003821300059a31400003525100040ef1200064a1000005a6a4100073f3540006a030500003022300002d22500002c2540004db72100002b252000488a0100002921200002822300021c35000059c74100024a100000958204000027253000091310000022254000abca0100082635000002122300002025300001e25400077d22000001b25100001a2320000583500000192530000152210002401010000122510000112420001f332000042a3040001c9a4300000b2510004463040002331010009a6304000009252000008251000007253000006253000004252000003252000002214000433340000001234000000252000975620000155251000026b3000052a3510000b8213000a792400002d92250001d473000092f1010002d21010000e035000029c6040001442520006e73340001d73400006057020007732500006e33240005203040002bd10100037d2130006cb3410005643050000ad1000003503310001292130008c160300024d1000000b33310006ca3540006c835400017b62100059c1020006c53520008c110000040e5020008df2040003e93050000653400001ea1010006352500003042210002a61030005932140003cee03000a8a2340004fe2300000901000006b53140001de1020004f220300025a3500004b56410004c461200029c1010005d331400008a1000001d71010004bd61200007923000017b7200001d41010001722140005711030001d770100010c21200015b7400009d733000049561200043b7210000682520002323300000ed2520003943300006511010005602310001a43140003e12040000ac2050006fbe3100055c3400003ce40200045c71400055023000014e3140000543510000ee10100067f3230003f531300023a10400011fa420001c9101000374b4100040924300054a1030005481030001ea7200002872500004d120400037230300006123100067135400057170200066f33500079020400029c10000066c35400024d1010004596410004cb104000499a1200053020400066335400017b1010001ea1000000a82510002657120005d33120001eab30000112330000407b120002401020004596310006fe30500065435200065335400051334000050a3500000613310002f035000016510000062232100005a32100015c1010000f57400004cb6420004723510006302510008e63500004ca3040003eab1200060c2430001511020000326210004d0101000374a310001e021300043bb100005011020006e5b020000c77320009673400004913400000c5613000425b010004f135200048810200074124000013610100040e4030001de104000026a40000499a030001d71040003433500001d41040002013300006183540006173240009c922300060e2400006133230009d77400003d46130004b43510001a421400014320300060e3340009bd2340002182400000653500000a930100046d1040006063540004db10300039b25000064aa2100092f1000001d47200003a1b120000c57130000907230003912510000693500005fd35200056134100046e7210000f96120006276010001367030001aa2210001031000004b72130004ca1030002693500001021010008be2400005f63530005f331400045f7140000f91020006a73500003ce4030006602140000f71020008b52400000f310000045fa3200014832500046d6430005da2500005e33540000ee1000001952030000e91000000e810100017821300018a2320001cb2050003b4a310005d9325000032a200004173140005cd3340009682050002312230001c12040000ee61400040e5030005c53520000c71000000c61020000dc2410000c510000007f2120005bd35300005e31000005e3200000ad6120002a61000001622040004881030001852030000b23300001592540005a83420001143350009072050000ad10200054f7120006fbe010001552320001e13030003f53140004bd73000059e35400048110300059835200059733500001220500014424300018d2120002a232100058d35400017e213000026b4000019834000046e1030005813240005803240000901010000ac203000a9834000057a3240003ce50300040ef030001292540003eaa3200008a1020006fbf2100040ef310000871010003ad7210003107310005743540004723410000dd305000150251000151b1000015b101000425b020000bb351000157100000011a420001f33500003cef3200043b1030005633450005613540001f23300002d731300055e3540009042040004997320000e864000042410400055935400091a33000025521300055531400049963100013610200010210400011921400096b7400000907240000c7b410001d43400000f31040003cef310004bdb310005363240003b4b4100006533000001c3520000e810400071524000044e31400025c34000052a3530004816410002407030007dcf0100019f2140005016200006516130007e02400005011010000c61010008043040004247010001031030001c63420000e91010000f910000045f6200000f510200041b31400045c63200088524000023d204000265b31000240a400000261010000ee102000a093400003101000003ce1020001f63500005053510005033530000e91020005003520001d32500004fe35300034b1040006392300000e72030004f93530002812500004f23530009c73400004f13450003b41030002c72400005486140004d0b4100082b3400000c71030000c61000000c51020000c7a410000f130300008a10100059d34000008710400004931400009060300039c10300034b6430005292010002253510000eb32300057e3120000d43050004e13530003cef030008982510004d0a41000233b020008202400004ca1000000102030004d73530008633400004d53530004d435300009c3310004d235200039cb420005122400004ce3540001e73040002b620400087e21400026561200037410300009010200015434000037210200011e3500001d930400049530100031820400097f34000040230400019a3510004b63510008662530006172500001993510004b435200026223100039c70100093a30500007a1010004af3510004956140002ee2310004ab3530004aa35300039b20400010121400048163100059c6400006b524000039c10200023123100049e33200049d35100039121400066634000003924200087e20400049235400034b1010000622130007bea010003083050000631000003a1b42000393313000a792300005383400004c46020007e9205000487354000a9e3100009bf74000037472000048333200033025000047e3540002e830500047b3240001026200009281000004723240005bd3500000603300001502140004703530007dce010000052120004956020001f721000010f3310003721000002bda130000782210004593430000321030000261000002a6102000aac34000020c2300001ea7310001e3243000310102000481602000026b2000044432400002610200044335300003f3210005bd33000010d3130004363540008d62410002df3040002d721200095325100042d3340006063400003132130004263540004213520000252040009bf7300000111010002a662000041c3240004ff3500003cc2030001c12430004083540001353140000c76100002651010004033510006fb5000001a42430007d325200054f7130002a824100019f2430000312210003f83530003d32430000f9b410003ef3530001942320003ad6210006efa010000c02040007152500001bf2030001922320003e63530008292500001c13040003e13350002656100007b02430003dc35300017b22100025a3400003d63540007902030003d334300072034000007b2130006fbb010001f32510001722430003c93540002a525100056c2030004542400000ee61000016d3010002a610400079c2540003dea420003bf3540003ad62400019420300023310200016224300029c1030001582310000933410003b03540003ae33100008f3310006843030003a93540000adb410001f7321000289340000a7710100014c2430003a3334000aab10000045e3240002d2b4200043e3410000ee71000039b3530004093040000cf3040007dce030003953530009d7720000233621000501a420001d7b4000096735000039233500000e20300038f35200067134000045f62400069a3500003893230003883540003873520002a22210003863450004ce20400012721000033a31400037c33500001835000037b35200012122100037835100029c71200043e3120003763530000a92130002bd63000015110100033e2130009d7b300002ec33100068620400014b33000036b3250006fb1030001b834000013420400024a1030004443410006f010400036335400036032400024510300017b62000024310200035935400045f6320001361000003573140001012430007352520002d72130000f97120003513520000f774200034e3530000f022100069b3400001d77410003493350001c910400071f25100018c24000071c23400023310300023c203000346354000240a210005ff3500003423510003727030000d62310001523030002b82140003cef0200014763000033635400024d71000027520400010264000021f21200032e35400021a3400003a16420001c96430001cc302000a783400003c630400033e2210008deb010000f71010009bf7200002a2213000aac3300000732140006ec2530001c9b2100003d30400032735100029e2320000a92320003203240000e53500000a42100001623030001f534000034235000031832400030734100031635400090f31000023c20400024431300031235100030e3540006c1b020003093540000c710100030735200030632300050161400011a2500008292400008937410003033540005b93100002bd6200002d4301000087731000310a4300015b1040008cfb010002f23530001d710200025b20200018330500011a2300002b82130002ec3530002eb3530000c561400016572000007a1000006b322300034b1000002e435400054e3400002457100006ac251000257340000424b020002db3540002d83350006a62530003b462400038a3410002d035400005e2120002cd35400017c332000245b210002ff3500002ca3540000b72500002bd1020002c53230009f334000069325100039525000031321400068c2130001de74100024930300011f10400003c30100041e2040002b93540005016100006852230002b335200061723000003210000034432500067a2420002af3540002ac3130002ab3530000906040002a535200003624300003e2040002a035300011f64200066420200029d35400025730300066a2520000f51040005cf1020002783400001027410002903530000f5a400000e8b40000103a3200065333000001d22100015b10200028932400028831400024010000024134000015710300010361300001422100027e3540000e87410001e320400000e2320002763530002743540009bf34000014710200097564000026f3540006372520005db2050002683250002673530002663350009422400000c67120002623540005ed10200046e70100025c3510001d934100023f312000136a2100024e35000061d2540005982510001812100001036100005972510004571010002e130400024835400010b3030004576340005cf1030002423540000d13320002413340000c67140006022530002582030000e8b100002353530002d2a1200007a10200008a71200097c35000054fb020000877410000f51030006fbe20000a353500005f723100022b3530002283130000ee10300054f7140001de1010003b47210002273430005ed243000a0e2500003013510000e9103000147b310002233540002223540002203250006fbe3000040ee020000102010008b82130002456200006757400002163350002123530001d710000007a62000024da120005db25100020c3540002093510000c71020000c51030001d4b40000a373500002053540005ce2530005cc2540002003540002a024100008a7140001fd35300000e2000000ad10300014f2130002972410001f433200016a3500005173500000ee7200001cd3140000e97200001eb351000499a020008b13040005992130001e531400003210200097c3400002eb2400001e03540001df32500010361200054f1040001db35300009010300058b2230001d83540000ee7140000f7b140001d53530001d335200009062300008a1030001d23320000c57200001cf354000103620000248341000567204000229303000090a210003ad6230002b335100007a1030006d925200003262000001110400019c3010001a53510001182140005672530000e96100000443100001b03530000d43300002c723000017a3130002122140006511000004ca10400008ab0100000f30100017a232000136a2000001164200019a3350001993250001973520001c96210002e930200050110400073735100054423200053925400018435200018331500053825300020334200018035200017f35300017c35400053123400017a33200017835400014f3010001733140001683540004d125000002930300003210100070c35200016133500045ca0100068625000015a3520002c435100014422000012930100002610300015335300013f35100015035400014e3240003e92150006f0b300009673300000c5a210002a825100013f35300025c33000013c35100008f3120000111030004ca1020005002410008f92300004597430001a7a2100010371300012d3340004f62530004f524200012b34200010c30100029b30200067a33000012b3120001253140008122500000f97130003de72100034b10300045910300012235300059cb400000ee71300011a3530001173530000e13130000267210000ef2210006fb1000001123530004ce20300046034000097573100010e3540009bf641000459b430006bc3510001093530000e32310000e13010001063150006f0101000105354000666350000790205000a23b01000928a020001b5315000a9c3500000ff3540004333500006fbf2000018c3410000c630100000a2230000ef3230000ed3540000ec3140007ce20500046e1000000ea3530002582210000e53510000e43530002483510000e03510000c66140000a22050003413010000d531400018c3240000d433500057e24200034932500097c33000018230400069b3500000d23240000d03530004ae2510000cb3520000ca353000376240000896230000a792500000c833500045f1020000a03010000bf3540000be35400059c7100000bc3340000bb3530000ba3340001476310000b63240000b53540004571020000b335400081e3500006f0b4000009c223000493223000147a01000102b4000048e254000090704000097232000374b3100008e3130003deb010000a73510003de1020005bd34000008a3010000a532400018a2100003ef2520007d730300009f3530000d63500000ada4100042510400008a61400009d35400009a35400060635000047a2540000723230000933240000923530000913540004742530000722230003b4b0100008c3530009947100003adb0100008734300020b22100011a33100013031400054810000008332400000e3030002e835100005d31200007c3250001f335200007b3540003a11040001ea7300000773540003792040003991020004532520002db34100007432400044f22400006f32400006e31400006c35100044a25300006b35300063925000006a3430004462530000683350000663240000643520000603310005eda43000424b0300005d32300000c3300007ce20400043325200005c35400005b35300003f32300005935300006030100003d3010003de1040004df3500009a07310003ad7230004202210000543250003d41040006511020003721030000513540000443400000f73140006d924300021933100004e3540005173300004132540000493250000463450000453240000de31400003d3140003b410400003b3530003ad1040000222100000852100009006400000393530000383520000373520003b462000017bb420000e43500004cab040000343540000a93130000333530000313540003f023400096b7410003991040009006200000253150000de3400002192310003582400003db25300001f3530003d8253000a973500000173430006543500000163520006d92200008be23000001335300000f35300064635000000d35300017ba320003883210003741040008b523000037310400037210400009932400097f3500003b82530003b62530003b52230000053540006801040003ce5000003a82540003a62430001672210000c763400016a3510007bea32000310103000249350000244213000396252000a8f72000038e25200038d24500038c23400034b10200062c3500004af350000855b10000380253000310b0300037a22400033e32100096b1020004881000004983410000743410005b421300036f22100096820300011a35100033024000036e253000126210000abc6010000906240003692530007083500001e53400004b5a100006f0a400003672230006713500009092200001e933000036423400059510100024561000036225300004330300035d2450001182100001516100001366030003532230000c510100068432300063e203000026b1000034b243000abc20100031010400034025200008533200006231300008921300025b3020002a025100092a2310000e62030007b32140004773510003fb2510000dc2210002da20500097563000060a2430005ff3400001c91030002972510000e723200001d30400096820400033123200033025100032c22300010263000032923400043333000054f1000004d0a310003252230001a71020003222530003212520005481020006ad7100006b13500002d21040000e9a4100031a2530006161020003192540006ad6300002d2a320002a823100031122300030f25300017e3410001d033000030b252000488a0200026500000045f61000028034000045c61400017b1020002fe2530008de1030001031010002fa2530009976100002b2104000372b0300009070300026571400024a1010009bfb4000040ee120002f325300017f34100001b3500008283410001ec20200040ee3100054871300005a3310001fd3500005d521400025c3500005932150002a6101000572350000026a300003ce10000007f30200017e31300008121000024a1020002431000002dc2530000c12500002da25100017231400059c1040000792310005011000002d32140002cf2510008b135000000c3100007093410000713500000e73030006b134000003f3310005e23400004ef10100029c6030002be2540007dce210000693530000c67130002ba3510000673520002b72240000c57140002b52540002b425300053435100005835300011f1020000553510002651040008be2500004db1010002a925400010d3410005ef3230002a42530002a125300029f2540008b52500008882040009a23540004d01020002db35100029625300029525400029325300024d10400024a10400053020500024510400028b25300024310400009335100028523200020334000014c30400002a2210002401040005883050002752140000232320007ce2030004816210001592310001ea1030007aa23000026e25200001c21000002335100026c25200026b25300001822100010371000049910100026821300041a3410006f010000051822100025d2520001ea33000077d2300001c900000025a23400034035100004330200000c3230001a772100023c20500074e25100048110100024b25400061f35000024725300069b3300001a700000094a353000997b100000ec30400023d21400021f3120006517130003b4a010005ff33000045f10000045c10200023225400022f25300045710000022e2130000933310001ea10400017b0000006a820400017bb100001012040007f41030000ed224000651a4100019725100021a2230001d41030002182530002172530006ad73100007233100021325400091a354000165000000425100000245a4100020a2520002092230003812130000433320004983510000243100004ce20500020225300001522000020121300015100000014c20400040e1010002c72410001470000001d471000062a341000499b120004f22050001332210001f12530001d77400006adb300001471030003cee020007532050001123500000b72400001360000003203400001a71040004a72120001eb2430003452030007be1030006b13300004753500003a63510001dc2230003ea1010003de6200001ea7400001d625200011f0000001d02230005ed1000003572500003de1000003d410000017b1040001c92430001c82120003ce1010001c4253000775b120002b82520009152010004742210001030000001020000001651040000c6613000a093500000f37420000f70000000111020003b41000003731000006da21300003b21100004a3140001b125300026c2050001af2510001ae2530001ad2530004123130001571040001623040003cef210001aa2530000ee0000003ad1000000f910100071b3410000f71040000e90000000e800000014f3130001a0253000666330000147104000245b310008963540001982530001962530003991000000392150000893130001902540009d77300000c6b0100013610400018a2540001892530000c70000001872130000c6000000079330000184243000461223000a0933000017d25300034a35100011f1030000ad00000016c24500016b2310004f22040007fd251000245a210006b4b200003731010002ec35100086532400077b7210007093510001642340001632530006302410001602240000c77100000e9b410000ad10100045c1000001422500001c9a400007762140001562340001993100002a66210006392400001031020000913510003fe2320001021030003cee3200009000000014225100008774300008a00000013d25300013c2230000870000002331000000ee1040001352530001342140001322520000e910400008710300042822500012c25300007a00000060633000081232000031734100015710100082935400023362300011f24200022d3520000c7104000087b430000c510400000031000040ee010001162510001132520003302300000e971300013332100010a225000aac3500001072230001062230000ad1040005a773100008a713000a1e7010001ea71000007c2150000fd2140000fc2520000fb2520005da2400000fa2540003813130000f62530000f42540000f22320006757410006cc3400000ea351000abcb0100060a2020000e62130000e22510006da2140000df2520000da2530000c7b320000901040000d82530005173400000d525300008a10400087c34000045e3400000906210006ef70300064a1010000ce2530000320000000cc2140002c72500000c922300087c3140001b02400000473210000c02140005a71000000bf22300023362400007a1040000bd2520007be6320000b725200002600000025f2100006fbf010003731020000b12340000b02510002372210006db7010000ae2530004a223000049d2500000ac2130000aa2530000ad6130008f73500000a82520000a6252000233a020000a42210007ce3530000a32520000a22510002d21000000063210001db34000067510000044c35000002a34000009e2530006c17030004792310002bd10000009625300009521400009425300096b1000007af35200008d2520005a43100001c9603
  | 6 => 0xc826000030a3530001577320001e2a2100026d36000011031200003822400003721300016310000003625100009436000014f6140002557500000c02610000e6f020003043350002f0703000234e100000fb3500000352340000342340001e4a2100013735000015c1000001a42120000312640000b62120003d260300007df02000030241000084330000157100000318a020000e6e3000002f2340002f4363000234f20000192e010003d21000002b2b0400010a20400002e25300005826100002d2120000305020001e330500002c25300002b25300002a224000029253000028223000038a300000cfa520000272640000262340001001000000252230003fc6100000041010000242630000222340000cba2100002125300007c40400014f100000009e200002344020002e536300030ef1000038b60300014f21500026175100007de2100001f25300001e24300001d22300014120300000410400025c7520001faf4200007cf4300001c2340000f5100000234f1300001b2210002b171000013010500000010400007de4100009c26100001a2320001b33120000182510000f11010000172620002a422500001625200001523200012a1050002802300002dd3630002547120001de2040000753600000132640002344040001daa030000b720200030ee3000022cf100000122630001252320002b1b2100027d33000007cf3000027823000001026100029c2140000c430300000e23100005135000009d10000000d24300022cf2300000c2620001e931200012210500000b26200019db40000030e0300034736000000a2240000092420000e610100024720400022c4040000a2a3000028e22500005a23000014f1010000082230000095030000072630000062340000052530000042520000a6a53000003223000261b100000022640003103100000012230001faf400000a4a530000002520000e6f2100024a7510000857240003d533000007a2510002c71000000a0a410002c33600002a234000009da130000c331300030f30600006660300025e34000005a33000016936000009aa13000099a4200026010200037b10000008d70300036f33100009562100005532000025c10300004ae010002bd7210001eb2240000c361200025a1020002427300002c23340001fa40200022a3500000113600001d121000004ae300000c310200011420400007026200023450400008d6030000ff20400027f20300008da530000f235000008ca530002426100002531010001e021400008aa130000c1100000085b4100006a250000102105000303b300003fa10000008d7210002ccb300003672500002fcf12000235340000095b5200008a6040002503510000be1010001c02310000642510002ca2040002bd3530001fa4030001001050001be72000017f3400002697020001f3640000238a210001b77200001d42240000fb1050000f1b500002a6b500002301050002ba3640001e4b210000b510000008aa0300022c5040004136130000252060002b42400001f3e100000b310200001322100005b2620001da60400023f3600002b536300004af410001f36200002b43240000263600000e6e3200019710100025c70400004af310001a67200000a27500002271010000dd3500001b82600000f11050000e640400007c74000038cf2000008a704000221105000033b500001b026000006ea4200022cf430000527240000ca306000038621000420a020002217040002482040002e33510002c92050000a2101000242341000033623000221a210002276130004102540002421020001a32140002ad36400020f1050000e61040002ac33500022165300040d2530000e31050000da20400022cf40000252b310000951010002d3f300000422510000d06500002051050001cda300000304040000ba3060003933040002003130000c32130002d3f31000157a410000e6f4200009d6050001fa50300007a61000007a614000030f4300030aa3000007b3120001fa10400017ba50000033b520000d610500020f652000192b01000066b50000085100000157a510000503300000d01050000833200000be6500002056510000c92430002603300002973310000ae32500030ef4000030aa500000c82210004022230000183500000123210001e93130002933640002301010002cc34000029136200002b10000007d1010000c023200017b7420001fa6420001da7050000c21010000c11050000dc21200019e25000007a100000172b410000336240002c7a4000022710400028a3150000be1050000d91000002893140002c9203000163b020001faf130000b62430001e4a3100007df21000033a5200025461200030ef200001c871000016a34000017273000028536400022a3400000933050000b51050000c72600000b310100006610100007a10100005a33100008836000000940400016b7320001cd1050000c310000020f1030003d22050000c210000002b704000165204000157b03000280362000238b5100022c7200002387100000996500001fae3200037a2040002041020000a81050003ef2230001b9105000131212000004b510001b7b5100015ba4100014b36000030aa4000007d4030002673130000521000003eb2620002743640002f2f400000843500000542120001be73000030c2620000a2105000267232000038a2400008db400001cd6520000a010500007d503000270362000009f1200013e3020000b31000001cdb4000034010100016ba3000009910500004a10000031a24000030225000021a31300009510500013634000026d362000085b010001b965100006660400015b73000013e36000007de4200019d10500007ce320001a673000019c3140001a020500007c4010002cc74000009d721000364240000030a410001562310002653140002531000001e2a3000008c1010003723050002f72600001e21020000a61020002f2f4100007435000026035300009a1000000851050003ff74000002ca5300025c3540000a410000002ba5300004110000025a35300020131300017b6030001da10400018310100009d10200025735400017410000019d65100010c3500001977500000ec35000007ce4200001936000008a20300009a1020002e8f1200007a2320000c633000014f61500022cb2100007a1050001a67350001b7b010002503350001cd1030000b5b5100008d10200008c10000008a10200032110300004ae410002f2f1000004a40200018573000024e33400008da4000031d10100009f3020002f2f43000269a0300017620300004ae4200006e10500018510100004d3030001837200002dd25100039f30300024d3350001b910200010822100026963100004a50200018733000011e36000031610200009b312000118212000085b510000661050002216030000391000002d3f100002e8f1400011321300007c101000039b310003a13500001a71020002fce0300004af42000269731000009a420002d3f4100030b10300007832000002cb510000331010001a66140001b9b4000004a40400011831200017b752000246364000242635000254a0300008db500000652230002b2a020001fae4000019d10300010821300017975000007ce4300011331300017410500010e360000004a520000521050000e534000024233400025c6030000d53030001f030300020b26000007de030000e8350000177720000000a52000240335000424b200002b925000017f35000016a2400000e735000023f36100041c26200013b23000019710200007de3200023e363000370b4000038f2500002e8e0300016823000010831300001e31300004a1040001237310001b82040001b33140003962230002eb2400001b9100000157b410001746530001c42030001b020400016b7520002fcf02000237363000085b5200004523100023636400005b2120001a671000038f2510001bdb410001851020001b231200025263100023236500016310200018310300002f342000192e4100004110200024a6240000542160002d3f4000002d3200001532600000e6e4000022f36400001c3120000d9b510000033300000283310003971000001336500002e8f0200025710000022a3140000122230000c720500024a72400000120100021221000017b10300015710300007d50000037070300013363000007df320002233630000ac32000001c34200006670400017910300015ca0200000b21200017710100007cf400000c3b510000e6500000177103000052b31000116230000242b51000030e32000174101000230630000172102000004b01000192b310000c27130001856150000e64020000f1a50000038100000000b1000015763100003910500016f3400000aa31200020b33400020a36500020933500016a35000017620400006c213000106203000009f300002c7603000204353000052b5200003310500020236500032f75300038ce240000c63020000d13120001d7221000030e420000b371300019db210000f173100025b3400000083310001f93640001a66300001e262100001e21300032f10300028d7120000ec2300004032030000d97120001f33420001631040001f136100016ba500001133120002f2e4100015b1010000f5b020001d931300001636000003810300015324000013131200032fb5300030ab2000016bb5000014a3040001307010000422120002617200001d923200018f3400000a4b410001e73620001d43010001c8610000306a3000015b10200031a2500003160000001e23530002e8e120002607300001e136400007722000024335000004f3600002743610001df3640001f3f320001856140001de3250002bdb310001571040003f534000028025000006c2300000301000001db3640000094010002fc5020000672120002697340002782500001d63150000d722100018361400015126000012623000035226100004031200012210200009d603000030f3100040736000002c100000009e4000002b1020001d13350002f2501000030e4300026172300008c713000063220000041a2100004336000030ab4000012375100021c35100007c4000000753400001ca3640001b762100032b2040003fcb51000072330000009e430001363500001c43650000c32320001c23320000023030000c37120002427410001bf3350002e85020000392100001a6232000254734000163b510000c17300003d26050001b83620001b73520002d3e4100040d7030001b43620002f07510000be2210001577010001a6635000253a410000fbb500001461030001b13360000b5614000030e2100015c6130000b5a510002216140001ac3130002216050001ab3350001b7a420001a73540002ee10500009db210001a63320000001010001a53650001a33360000b57400000122260000b323200004ae210001a13630000cb10000015c7130002a51030000102060000ee3210000f561200019e3630003d2a05000133102000253a510001a6a5200010210400000b216000066a210002e8e1400019a3150000091010001856200002a6a5000004af01000102a400002d350100003636000019735300019536400024a72300019436400030ee100002216210000fb10400014831200000410000000722600019036500018f3640000856210001132120001b7a3100018e36500007d40200007c4020000a272100018b3640001231020000f51010000f16040001221030002a6b400001893360002616200002d37430002f2e200000d72600001dd71200013e3030001883650003d9a3000018736500030ab3100018636300018533400009522100007cf20000192f21000095741000192f4300018332400029b3500001093430001823350002b72300001813650000fb643000157b020002d310300017f3620000d72400002cc714000085624000009e32000085a520000f175100017d36400008b210000041a410000f56100001776150001cda5000017c36500030e2410001bd6410001d13500000bea520000c3b130002536050000857400002d3b43000329b30000081301000221a5100042ce1000017b3540002e410500006120400030e50200017a36100012f2040003052620001227500001836130000983600001793540002c710100028321200028333100010b3400000b3a1300007d731000172a5100016e34000017836400017732400017632500007a74000001d33000002c71300007aa51000173364000172353000185a320003ff10000025361300017136400017036300008d1000002c7b510000c261200016e361000232204000253604000257b300002bd75300016d3650002a6b300000cf10500004a50100034734000016b353000174a420000cb102000172a4300016a3250000fb1010001352210000ff2030002bd10300016836500008a6050000667410002cc1000001926310004023400001663640001f3e2000015b6200000956200000f510300007d10000025360300023d230000205b300002b37530000a6705000095a5200033a3100000f11020000beb500001cd6140002bdb530001ad340000066a500001237100000c17500000305010001613640001f3e400000e6e0200006920300016036400015c10100016bb300002b310300015e3120001dd6120000be751000095b4200005274000007cf120001b426000017620500036120500016f3500003cb10100037126100015b353000242b4100006670300035d205000192f3000007d40400007c40300002f21200004a7200002b92300002b3b530002d6264000197b510000b37120003d41010001a66150000e310200007aa140000c3a130002573400000a610500002c1010000432100001a76100001493010002ee7030001503620002ce2610002bd1040000a41050003623400002a61010002a51010000a0104000085a010000da2030000417400001a772000009d10100014d3650002c92230002c826400014c363000329b210000f5b4200002f231000260b30000099104000099b500000a6a2100007de310000cb1030001b7a010001f3e300000a66530000e67400002c62620002a6b510000a66020000beb100001221000001473640001da2030000a46530001463540002b31040002f2e1000014536400009575100003040200014336400000950200008d10500008c10500002f3310000a064100013b250000009e3000009d613000041b010001262320004053050002ae2030000a210000001e24100009964200013d3630000a660300013b3640001393640001383620002be23400007ce2000025130500013636100007d50400007c50300013335300030ab51000030f4100004a40300007c10400008d65300003973000008c653000257a5000001e34100040d70400029126000012c36400029025000021e1000001a710100028331200007ca400001273630002962060002b626400021e624000095a420002a51020002952060002421010000c370200012636400009132100007a75000007cf3200034735000006e1040002d3e100001233530000b031200008c71400030ee2000030e404000120363000163a010000cbb0400017f33000022710300004ae200001857100001f3f430000922030001da7230002b020400009d10400030ef4300030ab500002872060001cd71000007cf1300022cf2000011f33200043730400006675100009a10400011c3630000094030000b370200011a31600006e64200021e1030001162500002ad2530001fae100003bd20300013361300011936400001e2320000fb1000001173640001cd712000009f2000016f36000000f22200010824300008d10100008a10400011336300026075300020f102000185a520001123640002a52530003363600002427100002a561400025c75400001a22100016b712000019230000009f4200004a50300015024000016436200005275000000f31200020610200010f3640001337130002041010002bda01000041b21000059301000257754000260103000004b2100029d2640000c521200014e24000010a33200025575100041510000025c1040000112300001093650001b772100010834300015d35100000e21000000d232000030f0200029726400004a74000007c1020000c3b030002571040001f81010002952620002551010000ee21300019f260000123b40000238a200000e610000007a102000260b530003612600002912510002902630001f41020001003530002547350000ff365000234f1000002b7030000a2a5000002bb100001553620001f9350000085a4100035d26000019d72100009d70500007de04000257b540000fa3210000f8364000329b50000255b510000f736500028a2340002ce3600003612030000417200000f43630001287210000f3324000289263000041a310000b3b030001c861300004af3000015836000028525300035d20300007ce300000f13530000386040000eb3600001dd10200024a75400007cf140000ee34500024a0000000ed3630000b361200030ef3000001e2120000ea33500029b36000028126400024a10400026010400028025100025c1010001192050000857210001a66340000521030002e4b0400014235100000940200007c501000100a510002433300000e832500002b6040000e53240000381020000be72000030ea410000856200000417250001c81020001293400000e335300025510400007db0300024ab54000242104000009f13000284a300000e23640001bd10200027225300003310200038ce200000e13650000e03240000252030000397500000df363000437b04000009e100001b610300016f3300000de3610000dd3630003473300000db36500028a305000009f400000f561400000950000015ba420000337510003f9b4200026d2530000d7364000030104000242b3400007a63000003862400015b7100000d33350000d236400016bb510002472600000d1364000004b4100002c10500003362100002b1050000411030000f57140000c021000007ce1000019d10100025f223000030f320001856320000387050000c63640000c43130001e32150000b02130000666210000306410003f82040003f9a4000030aa5100008aa200000f56420001532500001363300002f6b5200023b3500000723010002532530002802400002f6a0200026010000042010000002c65300002b65300017771000011920300040b2500000133210002753100002782400000b83310000b73650001f3f100002421050000132020000b53540000a47120000a2b400001dd7100000b236300009d7040000391020000381010000b036400009631200009e2100000094000000d9a320003253310001f34000000a93630000a2a4000024b2340000091040000972200000a2350000030e310000d6a100000331030001337120000d0a2100013361000030a610000041b41000248214000039b410000a23520001983250001f3f3000018835000000410500003010200025735000041a20400002520100009e31200009c3640002452230001f37420000001050002271000002bb2610001f400000013030100002c6130000096420000c2a3200002c1040000d734100002b10400015ba320000923620002551000001f310200023f2340001741030001893160002577400000e64000001f3e3200030d3100001f3e4300008f36200019e24000021533000008e3250000046520001e275300022110100007b30100003375000016bb3100007a6200000391010001007100000883630001c226000030ab3000000065200008636500021e10100008535400008436400007cf100002af2600001f3b42000078212000025204000085b31000039a510001e21030000813620002d236000007622100019db30000030f04000179b510001dd1010000cb30400010931200020c20400007f3640001e72610001be7100001e2b5300007a3540002061040000793640000a8a2100004162000042010200022e22300030ee320000773640000305000000753140001c375100002c6140003f536000006021200022a2630000a2b200001e21000001a66320001773140000091030001b775200011521000007df430001bd00000006d36200006c36400006b314000030f2100011321000005730100006831500008aa210003fc65000022125300007de020000673640000663540001b7a520001bd1040001f31030001b710200021e2530001b610100007d4010003291000003d260400006336400000410300002320300030ee420001a77540001a67320003fc6300000b561300000010300002c71400010821000005e3320002922610004111050002cc1020002152230002142640000411010001a6a3200005d32500019250000005c3620001a71040001b72510000593640001a6102000052b410000f57130001e2104000205b320000573120002b1a2000020b26100020a213000234e14000056364000030e010000ee2210001a21040003633500002a23600001563230000543240001dd1040002072530002062520000523540000416210001c87130002c710200009d703000004a41000009f140000142030002e410000019775300005036500004f3620001c87150001a7b5400017b6040001a6b1200004021200033bb3000004d3150004116530001a2b1400004b33500004a3420000f521000025d3600001971030002f610500022ce240001461010001921030000095010001f2223000047363000197b31000192e430001c81040000416250001857340000453620001c31040000443610003061030000433620000ee2100001f35010001083410001be105000197b530000a1350000404750000009f3200004af320003031030001b71040000ea2100001b610500018510400036620400004132400007a6510003cd2030000331000000f11000003cbb100002e41020001831040001df231000041b510000403640001c86150001dd25200004a4000001373400001dd6130000193400003297400001de2050004023300000856230000cba010001da2130001a610500003f332000185b3400003e36200012810100007d3030002fce020000c3b530001a210500003d3640000c720400017f36000008b3500000d73610001a66100000c1b41000415103000183b240001797540002ef1030001d2223000009e1200015620300000f2120001cf26200007df310000beb4200043710000003b36400040f34100026f3030001cd25200006334100003a36500010824100007a63200017910400038b6040001c82520001727530001226200000d32100001971040001fae130001c22610002d22320000023010000d121000017771300008d6240001921040001bc2230002e8e020001771040000b3b530000393530001b7b410001741020001b62230001721030000373250000363620001721010000c3a43000179b540001836150001b02530000c1a210001ae2510002b1b200000353650000343160000e6f410001ad2610001ac2620000666230002a6102000185105000192e310000323640000bea32000177b24000420b040001dd713000031313000014303000172b530001831050001a12120001da605000038b3000017b70400019f26100006c33000025772400019d2510003293400002603500000623400000b3a430001da70300002e36200019b26200001c30100019a2640001992630003ca35000038920400002a33100019db5000004164100002636100017b10100002432400015b7530000e535000002336500028d10000002236500001330100002036400024c25100014610000038b1000000e73040000b02100000e6f4300017910200030ee4000004af2000017525000001d36100015b10300006332000018a26300000d3010002302300000fb1030001771050002bb232000174104000172104000234f1200007df0400034e232000257b40000019364000018364000017334000253a5300001636100001536100015026000001436500018222100017972300015bb53000095a3200014e26000001136500000730100000f36500000e3620001cdb200000337200001092120002527500003ef3400002af22100022cf2100000a3360003f97500001797140001797200000252050000822040001467540004111000002efb30000041a010000802040000862100000083650004393600000063610001cda400000053640001f3f4000000336400007aa320001532300001461040001762130000bb3040000013610001723510002a510000016bb400002696120000dc3310004331010001fa40400015b10400018836000016e2530000e53300000c26140000e6f4000016d2230001337530002b110200016c26100041e610000238b200000d91030000a610000007120400031ea02000146b54000077301000009e420001faf430000d61010001281000004247100000dd34000029e1050000f160300012a7530001682140001331030002601010002bdb010001672340000d010200025775000012a0000000cf1020000122020001337140001337100001363600000633610000dc3120000b361400012a103000128102000004b310002571010001faf1200014f104000165224000238a530000c310300001e312000133b530000a66050001632230000c210300006610000019d100000059202000039a4100000e32000028d105000085a3100036425000015f253000192f0100012431200015e2340000e6f3000012ab530000be10200004833000014f61300007d40000043770400015c25300008c71200015a36000015a253000146102000230a5400032e10000008a7050001faf300003ca34000015822300015723200032f1000000b31030002472500001542530000732500003f9a5000027b2100000d33250003af3520001532620000aa3410003d920400015125300028f102000334204000221a53000009f100001502530002fb30500038cf400001331040000b33130000a810200037410500021ea5300030665000014e25300040d10000015c61400037b7230002e021300014d2120000a61030000b021200012a1040001281040000a41030000e6e410003217120000a01010001f3e410000753500003f910000011326200028410300007ce1400005c2500001492640002fa71300035526000010075300014725100037075200009a103000099102000206a52000052a31000157a520000396120000d722000040db500000951020003746520001221040000c922100014fa150001402530001ba21200005f2020001b9b300002d9a02000100103000355240000176206000123b2000013c2610001faa4200004af4000007ce1200013b25100036875200008c10300008a1030000f50000003e5360000123a3000001e343000163a5100000e3600000f5104000192e2000001b321000100b530000e65010000f571500004172100003372300000c3610003b021000037b60300031821300001a3320002fab41000128251000192e400001a77100003fd36300025510500022c1000001e4a520001b9250000146a210001856100002fc71200000d3430001dda520003a4b510001cdb50000038a210000332210000d973200004af4300007df030001daa130001202510000d671000003335000023010000022cf3000006e10200037410300037d2500002f07130000c27120001f93300000d07210000e6e4300007533000011f26400025810200011e22400011d26300011c2540001001040000d675300011a2340001cda520000202010002d961300009c21400034510500001c2120001c8a520001cdb300001cd7130000fe2600000d91010000603200002d9a410001192130000c273200011722100038bb040000d00000000001000000957200000f5105000012221000158340000114224000157b4200001b3600000521010001b6a2300030a65000024f1020001da1000000f1104000234e4300001a36100015b6100000c2b0100001e2420001b32120000c200000000e230000345652000085a5100004162300010a21400030a6300000c31010001faf100001072640000fb75000001a23100010326400000d31200028b34000030a250000157a0200028635000018f3600000b57540001e2a500000e420300022ce430001636240000b3b010000ff2130000ba3040000e610300000f2100003ef35000030aa2000000d2420002607500000a872100007a2140003066040001e210100030a2300001f3f200000fa2630000b51040003181010000f7214000257b520000f62640002cc7420000483310001f23310002302210002efb500000a87540003297210000c27140001543600000d52030000a80000001576340000b5b5400001c3130001c03230000a600000001a3100000a81040000cf1040000a275200008c6120000ed2140000a07520000cb1050000a200000000531000004e30500034510300007430400016c30300031e10100023810200030370400023a2260003d0210000030e040000a41010002341010001c31000000a210200009575400009a0000000990000000c53120000242400000b37140001be1000000a8b540000a2b500000950000000e82630000e7264000424a200001b71000001ef305000234f4200000d31400004520600009510400007031200033b10100016362500008cb010000a2b5200007d5010000e6502000230103000221100000030e020001bb31000008c00000008a00000026d340000257b500003077520000381040000de2520000dd25200008575400016e3600001a710000022c1020001a610000001c2130000da2230000850000000d961400007ce400002b16100001a2100000095b54000204105000234f4000022ce2000001e30200022cf410003a33650000387040000336200000851040000d22510000d13620000b12030000cf2520001e92120001cd7140001576350000ce26200032e1010000cd26300009ab50000234e3200007d00000003010100043635000007a7540002b2741000397352000163b4100007a00000004ae4000013361200000d21400007d1030000c7214000085b540000c42640002ea1050000c361400007de4300002c1030000a61010002ee72300019210000007436000002b10300007a104000157b0100033b7040000bf22400006e7530000a210400000d3020002e031300015835000006e0000000bd2640000bc26200022ce31000009e140002e87120001e323200008c7150000667540002051030000b92640000cba0200009a10500006e10300018510000030b7120000b826400006600000007ab54000192f200002ea652000163a23000133b5100004af210000661040000b22520002b21000000d97140001fa1010001c02230000a2b21000009e1300006eb5300004a50000008a10500015ca530000b12130001faf32000052b510000ae26300019da400003f960300009a7040000ad2640000ac263000085102000052754000066b540003977500001fae430000a92520000520000002fd1010003ef36000017b1020001576210000a62530002f2b100000c371400005210400013361400006820500008c6150001c8101000205b4000037733500004a7420000a326300007d1040002f521300000910200031e61400004a00000012421200004162400028d73000009e26300009d21300007a103000133a5100009b26300017210000009a21300004a10200000d3130001cd715000052a41000172710000097263000401100000052b5400004ae320002ef10200015622300004ae4300036d36500000410200036b36300008db2100009631400035e20600001135000010c34000038b60500000010200024d21000009126400016b1020001252610002ea1030000417240002fab5100008f251000127252000163b01000041a5100008d25300004ab4200008a2130002b2b4200004c31000004100000016431300002bb500000033500000661020001cd1010001cf2160000882140000172060000872520003653630001faf200002b9260000086212000004a5100008425200004110400011a306000280260000082214000004a3100007d703000342b510000802240002d91010002f67500001b91030003b92500002782600002162100001da60300019c3120000a670300007e224000041b240000f23300002d9102000052102000078263000303b2100018734000007d50200007c5020000762630001ee22100008da500002f531200007526200015b10000007425400042cf100000722240000712140003573630000a2b30000128a510000e6b4000003975300004172300004a10300019d1020001571010001eb22100006b2620000390000001b9a5000031e613000234502000030f420000692130000682640000527230001633310002697120000391030001e2a400002b1a5000006022000006226100006126300006026300003300000025f2600000e83400003ef33000006120500015833000005f25400005e2640000e6e210000411050000337240000e53600000d961200005c251000000310000039b5300005a261000329b4000005826200022c5010000572340000527200000562130000552610002ba3210000e6e310000532340002c2341000122a0100005126200002c00000002b0000000502230003363400000cc360000260b4000032eb300002b924000007ce1300004e21300004d264000038a0400004c26400004b2640000242500000a46120002a675200028b360000164213000049213000048261000318714000260b500000c92020000472520000462620000452540003612040000442540000bb3600002c52300002e121000036920400003820400003910400035d204000234403000234e20000009f430002216040001ff3600002742600002e53600001b61000002386100002e86120000e736000036c340000033104000230a300003283620003273620001027400000b620200028d7500000fba430001fa50200028460500032336300027424000003f26400003e21400009a7030002f610000003d23200022170300000900000016372300012310100022c4030000df2510000e6e42000238a3000003c2640001b9a300001cda2000002c10200002b10100003a23400000400000000071000002ba50000006360000000000
  | 7 => 0x22e3000000210200000a26000002910000000740400000be52000029362000036100000000726000001105000007f4300002771000000cb40000004241000009e5200002ab3000000010500000ca52000001b40000036606000003212000004502000010106000000706000026b60000022750000000603000002253000007f5000000aa5300001b100000002705000007f3000000f106000001221000002623000024203000022f40000000261000017650000023340000002604000023101000033f53000004e0300002bf30000014703000026362000033e42000001a5100000a604000000a06000017a60000007a41000033f42000003a5000002a34000000e106000018203000014b40000029a40000009100000006a62000005250000028f20000023b6000001bb2100000d10600000a100000009f2000000bf5000000b40300001260300000be53000003a6000000b50300001fb60000012a4000000060400002ff50000001b3100000be4200000bf53000009403000013a3000002672100000b405000009e5300000950300002a740000004404000001b60000009e42000003613000009f5300000c106000004f4300000940500000b10500001760300001810000000a221000013b50000004f0100000bf5200000a10600001d725000001623000003b6100000db60000009105000007e5000000740200002ff53000031e05000007e5200001910000001670300001d606000031e51000007502000021a5000000cb60000009f5200000bf41000001b6200002cf1400001fa51000005b3000001e101000003615000031e03000007f52000031f5100001d604000007405000021b5000003210300002362500002ce05000003a6100001da6100001fb5100000be32000033e4000001161000000810600000bf40000009f41000023324000024604000005b5000001560400003110200000162500001b101000035b5000000be2100003010000002ce0300001db61000007105000029250000003b30000001a6200002f101000009e3200002e10300000cb6100002d10300001e703000019101000009e21000004a41000028f4000002c102000007f5400001ae4000000610100002be4300002bf50000003a1200000bf3200002bf43000002a53000007f31000035704000007e43000015100000001610000028f43000009f32000007e54000008b30000023b5000001410100002b10100001ab3000001960500000fa60000005106000022613000000a61000013102000024a03000011a61000029603000008b62000014b50000022713000011b3100002db60000029650000007f10000001a60000013a6000001fb50000012100000013b6000000070500002ff40000012101000016b21000027102000019604000027b30000027a20000031f53000001100000018605000005a5000001960300000b501000010b50000003320000022f3000002ff42000011a50000003a1000001f61000001d30200002374000000be3000000020100001d22100002cf5300000950100001f36100002e76100002f00000001d62500000d60400000da6000001fa41000004e3200002d105000004400000032a0300001c304000007e20000011a3100001870400001ae5000001da5100002ce14000020603000032203000004e4200000b40200000be1000002bf4200000c610000028e4000001fa5000001fa3000000750100000310600000f605000026b4000002fe4000002b75300002fe2000003570300001932400002b00000000371200000940200001af2000000210600001832500000ca2000002b10300001d62300000c61400000ca6100000ea60000006a4000000110600001560600000410000002a10400002976200002bb5300002850000000172100000eb30000022712000004f31000000605000018604000004e4300001f712000006a2000000010200002ab24000014a6000001532500002874200000aa60000014362000019a2100000921000001d713000009730000027763000026b3000000bf10000028102000007500000028e32000004e21000028e43000014a4200002710300002a10000001a630000025102000028b4200002be1000000b401000029a5000000020600002a105000007f41000024103000027b63000011710000013b30000029104000022f5000000b404000009f10000012362000023b40000033f30000031e0400001bb6000001d60500002810300000aa0400002676200000940400000ea30000000100000027104000009a5100001f612000022f54000007f4000002ce04000009b3100002ab4000001d613000022e13000009e3000002310300000740100000b504000022f1300003460400002725200000740300000a10500001e100000006b20000034a03000009504000002606000026104000023100000033740000009750000004501000012b50000009f4200001b721000027a40000018a03000025764000009f40000008105000001b20000019a51000009a3100002e360000024765000025104000001a3000000750300000db50000003b1000000710400002e760000024105000001a5000001f710000008651000025b64000036605000031f02000000704000019a61000011b4000000a10100002610000002d100000004402000024b6500000764100000610600000ca40000032a60000027b60000006a3000002cf02000022e50000027b40000004f4100000666200002510500002d70400001fb2000000cb5100000c71000001d624000007e31000005105000010a6000002ab6000002ff10000006715000021102000023104000022500000020103000002621000022f1200001f10200001ae53000012a4100002be30000023b2400000565100001e103000022753000013b6200001d10300000121000001c10200000174000000610300001af53000022103000028e10000035100000019621000022e43000022714000022e54000011350000012a51000004401000028e3000001b103000034203000022b53000004f0200001a101000000606000023105000004403000019103000018103000005102000035760000022104000006b4000002eb50000005b40000011b41000007e40000016103000001a61000023263000012a21000015103000032604000014103000001b41000012613000005100000000a21000001b30000004503000011a2100000cb30000005a60000004104000016b6000001eb50000003101000004f32000022502000003b60000002105000004641000021760000027a6000000260100001d62100001530500001f76100001c60400000110200001210300001f000000004f0300001fa6100001f10100002d305000033f4000000176000000265300001e76400001d72100000d60300001c70400000010600003210000002db0500000060200001da2100000162000001e10400001f26000001d101000008b4000001af5200002370300000ca5000001960600001c10400002bf2000002f650000004e3100000ba1000000661000002460300001b76400001eb6400001760400001db01000010a5000000066100001cb0400000410200000be2000001a000000001a4100001b10400000bf3000001a10300002810000000310300001bb4000001ae43000006615000019724000021104000010b6000001872500002010500001bb6400000210400001f10400001800000001910400000631400000a660000028f1000000f10000001810500001b703000006b5000003110000000110300000c613000004f0400001d105000019b2400001776400001c10500000d702000018b2500001676500002be4000001860300000da5000000010300001710400000450000001110100001572500000a62100001610500002c10000001476200001500000001b105000016721000021252000020703000010a30000009f3000001570400002026300001a104000003b50000015105000017b64000004f2100001fb4000001f252000035360000014102000014100000013763000016b6500001860600002ff3000000ea20000002603000006612000029a6000001910500001ae30000013103000015b2500001e25300001d26300000f705000014b6200001810600001c262000026b5000000270300001af31000027b20000004e01000013b6300001ae1000001eb6000002db2100001572100001b223000006640000022f1000000c71200001276200001a251000010b3000000ca51000022e20000022f14000010102000012102000011b5000001a502000015106000022e4000000be40000014104000019263000033f1000001821300001570300000aa52000012b62000033e2000001310400000f101000016604000009b4100001670500001622300000aa21000015213000006b6000002e703000014360000013b4000001425300000872100001210400000be50000027a3000001610000001ae31000009a21000022e5200000f60400000aa51000034605000008b2100001870600001176300000336400000e100000005a4000000ca30000002100000034a6000001110300000236100001225300001262100000d102000003a40000001364000009f50000011b63000002a2100001af1000000bf5400002e10000001fb3000000032400002ff20000008b50000012a50000003614000009f5400002eb6000001076300000a613000017250000008a30000005602000003a2000001110400000371400002be20000010103000001624000011b2000003660300000cb2000001a405000005650000033f20000033e10000011a3000000f76400000c10200002210000000eb50000010b6300000b10100001af5400000172400000671000000bf2000000f104000033a40000000621000026360000005a21000022f2000000a10300000fb64000009101000001340000007f53000013100000020a50000007e4200001ae20000002624000010104000024a60000027b50000021a52000003b2000002bf10000020a63000007f4200001fa5200000810000000f10500000e763000008101000034a2100000060100000ca60000006613000020b6000001ea5300001da63000031f03000015b2100000e10300001ca62000012b6000000710100000d76400001025200000cb5000002d70300000260200000eb6300000a20400002010000000d10400001ba2300000aa5000002cf0300001aa51000005621000006102000033e3000000132100003260300000db64000019a63000002a52000009e50000001a40000018a1300000e10400002be5000001ea60000028720000033e5000000371300000b710000003610000001b51000033f50000005101000011b30000011a2000000c764000016a2300002bf4000000b75300000c00000000950000000b00000000172300000c104000015a1300000a603000014a5300000b10300002fb5000002ab5000001af3000000be4300000136000000be5400000a76400000a00000000ab50000001a3100000cb64000012a6000000975300000bb5300000122000000a104000015705000009103000031f04000026760000009e43000009e5400000270600002d705000001b5000000ab6400000d252000007f20000009b53000007e10000027b51000012a53000008b6000002d72100002cf0400001f66000000c10100000876400002761000000b10400000800000002c71400000810400000775200001a403000028e2000000be5100000700000000661400001fa60000004e0400000a10200001a503000031a51000007102000008a4000002fe50000008b64000009104000007e32000007e5300000bf3100001ae4200000671400001fa20000006a50000004e02000007b52000009e51000031b51000006000000014a5000002fe10000017a5000000c252000011a40000006104000031f05000009f3100001870500000b50200001ae52000028740000004101000006b1400000a25300000810200003150000000310200001d100000011a60000014a40000026b21000015b0500002cf05000005763000006713000007103000002103000009502000011b6000000500000000671600000ab60000008723000028f30000034621000005103000001101000007e5100001af4000002c50000002e704000020b50000006105000007f21000005b63000031e02000011750000017106000035b60000027a5000001d603000000101000016106000008251000008a6000002410000000be3100000661600001eb62000014106000036604000007241000029b5200002ce0200000740000001310600000270400001eb40000009e31000005104000006262000010a5200002070400000260500000f603000012106000001b21000016704000005251000004f42000006a60000007e2100001bb50000016b61000022730000003720000014b6000000400000000376400001fa4000000300000002e36100002c61400001560500002fe3000000310400000276100002460500001af50000006b30000003715000032605000002000000003710000002101000001764000034100000003b64000001000000001104000009e20000017100000000703000005a3000000f704000001725000002b61000000724000009e4000000000000000da52000034603000001b64000011106000000104000015706000004103000003105000000b24000016605000007e3000002a324000003a30000014760000003b40000006240
  | 8 => 0xf53000000e42000000f42000000100000000f41000000752000000000000000102000000e32000000e53000000b52000000103000000e50000000f20000000240000000501000000e20000000404000000f43000000e51000000a40000000402000000e52000000502000000e31000000f52000000405000000e41000000105000000f51000000f54000000f30000000e43000000e54000000e21000000e10000000f21000000500000000401000000f40000000400000000403000000503000000104000000f31000000640000000e30000000101000000505000000f10000000352000000504000000f32000000e40000000f50
  | _ => 0
def Z_I (s : ℕ) := bar 253 (Sgen 253 9 xs_I PT_I) NN_I (idxGen NN_I HT_I) id pool_I s
theorem z_0 : span (Z_I 0) 0 0 = true := rfl
theorem z_1 : span (Z_I 1) 0 0 = true := rfl
theorem z_2 : span (Z_I 2) 0 0 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_3_0 : span (Z_I 3) 3 0 = true := by decide +kernel
theorem z_3 : span (Z_I 3) 3 0 = true := h_3_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_4_0 : span (Z_I 4) 150 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_4_150 : span (Z_I 4) 129 150 = true := by decide +kernel
theorem z_4 : span (Z_I 4) 279 0 = true := (@span_join (Z_I 4) 150 0 129 h_4_0 h_4_150)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_5_0 : span (Z_I 5) 150 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_5_150 : span (Z_I 5) 150 150 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_5_300 : span (Z_I 5) 150 300 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_5_450 : span (Z_I 5) 150 450 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_5_600 : span (Z_I 5) 150 600 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_5_750 : span (Z_I 5) 150 750 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_5_900 : span (Z_I 5) 150 900 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_5_1050 : span (Z_I 5) 150 1050 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_5_1200 : span (Z_I 5) 150 1200 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_5_1350 : span (Z_I 5) 150 1350 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_5_1500 : span (Z_I 5) 150 1500 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_5_1650 : span (Z_I 5) 150 1650 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_5_1800 : span (Z_I 5) 150 1800 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_5_1950 : span (Z_I 5) 6 1950 = true := by decide +kernel
theorem z_5 : span (Z_I 5) 1956 0 = true := (@span_join (Z_I 5) 1950 0 6 (@span_join (Z_I 5) 1800 0 150 (@span_join (Z_I 5) 1650 0 150 (@span_join (Z_I 5) 1500 0 150 (@span_join (Z_I 5) 1350 0 150 (@span_join (Z_I 5) 1200 0 150 (@span_join (Z_I 5) 1050 0 150 (@span_join (Z_I 5) 900 0 150 (@span_join (Z_I 5) 750 0 150 (@span_join (Z_I 5) 600 0 150 (@span_join (Z_I 5) 450 0 150 (@span_join (Z_I 5) 300 0 150 (@span_join (Z_I 5) 150 0 150 h_5_0 h_5_150) h_5_300) h_5_450) h_5_600) h_5_750) h_5_900) h_5_1050) h_5_1200) h_5_1350) h_5_1500) h_5_1650) h_5_1800) h_5_1950)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_0 : span (Z_I 6) 150 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_150 : span (Z_I 6) 150 150 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_300 : span (Z_I 6) 150 300 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_450 : span (Z_I 6) 150 450 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_600 : span (Z_I 6) 150 600 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_750 : span (Z_I 6) 150 750 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_900 : span (Z_I 6) 150 900 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_1050 : span (Z_I 6) 150 1050 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_1200 : span (Z_I 6) 150 1200 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_1350 : span (Z_I 6) 150 1350 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_1500 : span (Z_I 6) 150 1500 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_1650 : span (Z_I 6) 150 1650 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_1800 : span (Z_I 6) 150 1800 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_1950 : span (Z_I 6) 150 1950 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_2100 : span (Z_I 6) 150 2100 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_2250 : span (Z_I 6) 150 2250 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_2400 : span (Z_I 6) 150 2400 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_2550 : span (Z_I 6) 150 2550 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_2700 : span (Z_I 6) 50 2700 = true := by decide +kernel
theorem z_6 : span (Z_I 6) 2750 0 = true := (@span_join (Z_I 6) 2700 0 50 (@span_join (Z_I 6) 2550 0 150 (@span_join (Z_I 6) 2400 0 150 (@span_join (Z_I 6) 2250 0 150 (@span_join (Z_I 6) 2100 0 150 (@span_join (Z_I 6) 1950 0 150 (@span_join (Z_I 6) 1800 0 150 (@span_join (Z_I 6) 1650 0 150 (@span_join (Z_I 6) 1500 0 150 (@span_join (Z_I 6) 1350 0 150 (@span_join (Z_I 6) 1200 0 150 (@span_join (Z_I 6) 1050 0 150 (@span_join (Z_I 6) 900 0 150 (@span_join (Z_I 6) 750 0 150 (@span_join (Z_I 6) 600 0 150 (@span_join (Z_I 6) 450 0 150 (@span_join (Z_I 6) 300 0 150 (@span_join (Z_I 6) 150 0 150 h_6_0 h_6_150) h_6_300) h_6_450) h_6_600) h_6_750) h_6_900) h_6_1050) h_6_1200) h_6_1350) h_6_1500) h_6_1650) h_6_1800) h_6_1950) h_6_2100) h_6_2250) h_6_2400) h_6_2550) h_6_2700)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_7_0 : span (Z_I 7) 150 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_7_150 : span (Z_I 7) 150 150 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_7_300 : span (Z_I 7) 150 300 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_7_450 : span (Z_I 7) 150 450 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_7_600 : span (Z_I 7) 150 600 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_7_750 : span (Z_I 7) 150 750 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_7_900 : span (Z_I 7) 150 900 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_7_1050 : span (Z_I 7) 32 1050 = true := by decide +kernel
theorem z_7 : span (Z_I 7) 1082 0 = true := (@span_join (Z_I 7) 1050 0 32 (@span_join (Z_I 7) 900 0 150 (@span_join (Z_I 7) 750 0 150 (@span_join (Z_I 7) 600 0 150 (@span_join (Z_I 7) 450 0 150 (@span_join (Z_I 7) 300 0 150 (@span_join (Z_I 7) 150 0 150 h_7_0 h_7_150) h_7_300) h_7_450) h_7_600) h_7_750) h_7_900) h_7_1050)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_8_0 : span (Z_I 8) 55 0 = true := by decide +kernel
theorem z_8 : span (Z_I 8) 55 0 = true := h_8_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_9_0 : span (Z_I 9) 1 0 = true := by decide +kernel
theorem z_9 : span (Z_I 9) 1 0 = true := h_9_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem base_I : ∀ s : ℕ, HasCircuitSize 6 (fun x : Fin 6 → Bool => (15948935129713471731 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) s → 10 ≤ s := by
  refine prove_base 6 253 9 (fun x : Fin 6 → Bool => (15948935129713471731 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) rows_I xs_I pool_I NN_I HT_I PT_I
    ⟨(fun i : Fin 6 => (2 : ℕ).testBit i.val), (fun i : Fin 6 => (0 : ℕ).testBit i.val), by decide⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
    (fun s hs => by
      interval_cases s
      · exact fun i hi => span_ok z_0 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_1 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_2 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_3 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_4 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_5 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_6 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_7 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_8 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_9 i (Nat.zero_le i) hi
    )

end Leaf927

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15948935129713471731 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t := Leaf927.base_I

def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [5, 2], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [3, 1], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [3, 1], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [4, 0], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [9, 7], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.not [9], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.not [8], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [12, 6], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [11, 13], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [10, 14]] 15

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15948935129713471731 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_129163__k10

theorem PEqualNP.Outside.V_meta_129163__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15948935129713471731 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15948935129713471731 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_129163__k10.upper, PEqualNP.Outside.V_meta_129163__k10.lower⟩
