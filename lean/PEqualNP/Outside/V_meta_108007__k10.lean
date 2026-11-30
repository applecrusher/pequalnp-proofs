import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_108007__k10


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

def rows_I : List ℕ := [10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 17, 18, 18, 19, 19, 20, 20, 21, 21, 22, 22, 23, 23, 24, 25, 26, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 33, 34, 34, 34, 35, 35, 35, 36, 36, 36, 37, 37, 37, 38, 38, 38, 39, 39, 39, 40, 40, 41, 41, 41, 48, 48, 48, 49, 49, 49, 56, 56, 56, 57, 57, 57, 64, 65, 65, 66, 66, 66, 67, 67, 67, 68, 68, 68, 69, 69, 69, 70, 70, 70, 71, 71, 71, 72, 72, 72, 73, 73, 73, 73, 96, 96, 96, 96, 104, 104, 104, 104, 42, 74, 43, 75, 44, 76, 45, 77, 46, 78, 47, 79, 80, 81, 50, 82, 51, 83, 52, 84, 53, 85, 54, 86, 55, 87, 88, 89, 58, 90, 59, 91, 60, 92, 61, 93, 62, 94, 63, 95, 97, 42, 50, 98, 43, 51, 99, 44, 52, 100, 45, 53, 101, 46, 54, 102, 47, 55, 103, 42, 44, 43, 45, 105, 50, 52, 112, 51, 53, 113, 58, 60, 120, 59, 61, 121, 80, 81, 97, 74, 82, 98, 75, 83, 99, 76, 84, 100, 77, 85, 101, 78, 86, 102, 79, 87, 103, 74, 76, 88, 75, 77, 89, 105, 97, 98, 100, 112, 105, 106, 108, 120]
def xs_I : List ℕ := [0x11f1c71c6e38e71c71cccb332ccc00f1c71c6e38e71c71cccb332ccc, 0x2213f81f82492fe07ef0f3c3cf0f0001f81f800007e07ef0f3c3cf0f, 0x4425ffe0049257ff80ff03fc0ff00001ffe0000007ff80ff03fc0ff0, 0xf0fe49248fc0f92492fffc000ffff0fe00000fc0f80000fffc000fff, 0x884892493fff024924fffffff000000000000fff000000fffffff000, 0xff8124924fffffffff5551554555ff0000000fffffffff0000000000, 0xfffffffff924849249aaaeaabaaafffffffff0000000000000000000]
def pool_I : List ℕ := []
def NN_I : ℕ → ℕ
  | 2 => 0xd
  | 3 => 0x63
  | 4 => 0x1e6
  | 5 => 0x81e
  | 6 => 0xc45
  | 7 => 0x575
  | 8 => 0x49
  | 9 => 0x1
  | _ => 0
def HT_I : ℕ → ℕ
  | 2 => 0xb473ad94a5bc5d639135897f8f571cd88c5f4bc570e6f2af6843cbbc4e18f19141d37a4c21a4c7330ed49eef0db424910324d4da
  | 3 => 0xfefa9d85fd07b716f816bf80f6ac64b1f0b0fb11eff68a3aeed0f016ee0c2e43eddfca60ec801ae1ebbb590eeb8ccac5ea932b7fe657bbc9e19cd9aaddf10044d81fe2f9d53b5e7fd5375123d50325e7d27ca60dd0a194e8cbc3a8d2caedd7ddcad89293c7343a13c684f809c31997b4be43e873bd69595fbc00a909bb12842bb6b76011b1b135a3b1441328aed950b7a7c6a866a5dc958fa5514a28a3026a06a13dbd57a0f959ac927b2bce917b157d87368b1b86d928ed86b0f9db848853b87e9fdda87cfaeecb7c564272785afb0f756aa6aa6bd09fcd6a51363069252f65666e104065df8f5d60d2f9aa5d83748f5d52d5d05b02009b58aeff6158a650e6567843b15408e1e0534994ab4dc245644dad4bdf4afd142d4763812d41d37a4c416ced09412e46733da464833d7a2ccb3afb58343ad71fe53aabd0423aa3629f38c4f5f836265408330f5b691f33772c1e7429f71e6a130812c66afd0f503a5f0dd45cbd0ce6b9f70bcf52ba0ab9cc2c09b89c4207086385062208ee05888dd4045cfe43024bb77400af4966
  | 4 => 0xffd987acffa99314ff719812fed6ddebfe49491bfd76bafbfd712168fd5589d0fcd1e612fc89063cfc76d11cfc54db00fb13d838fac6e194fa758d71f9ecd202f96a7da2f920241bf910ce2df869063ef7591ed7f72c8d48f70ce015f5769f99f4ecc91cf4be652cf23f8cf6f1e8b472f1e0d483f047b889eff68a3aef515661ef500404ef2bbf5dee0943ffed8a7369ecba17c3ec1a3e74ebf0e8fbeb319bc6ea338c83e91e6822e86acf35e7f8cdfee6e805e6e61070ace5f62c73e5c6e169e59552fae4bb0e78e419a95de34bc988e328215de285989be279583de1e56a93e0f8f6bce0a3d1d0df9160eadf64cf5bdf595a32df077214de769572de6d1ae4de09152ade08450dddb33d88dc0456f5daa6d28ada5cbfe7da2a46d9da221042d9aab69bd895c841d8889f87d862643cd83a5438d715a466d64dbcbed4e6783bd3cca99fd3a2dea4d321cb8cd2dd67e1d27df9d6d1bf2f90d14a6959d135f360d052f200cf9250a3cee6d325cdff237ccbf04c7ccb9aeb7dcaf76284cad89225caa9994fca84dc26ca6eff18ca541f1fca476d5cc9b09bdbc90d1aacc904b4a3c8f52707c8b99527c8a15047c88f7270c84b0ec5c7d7ec23c76200e7c6416378c627eff4c56ce8ecc53d79f6c45f3a03c43c9908c35f23b2c3441e9ac2b07b32c05fa9f7bfe8fa78bab9494fba1548ebb93bb11db8fba5efb8ccca96b85cc080b8034119b7d4dec1b75b6251b69d0e5fb59e2311b573e05cb3ab9dc2b326755db30dabf4b28faba3b0bcd6bfb06ec762b00b2382af492d3eaf41fd4daec1705fae7435abae69c841ae4b9c8eae2ade06ae0d40edadd30122ad9540aface451daabb9908faba4ab89ab507408ab4400baab2ac709aaae7218aa22f38da9ab2410a938744da86ea8eda796d96fa62e1c47a6256bd8a5f192c1a4820e7ba46fed3ea40977d7a361ae72a2a1d347a2672cffa24039b2a1f07945a0f959aca05425d3a00d20d49faa8b429f58a2ff9e0a10099db4ae029d7a52e29cc8ff179cc5d2dc9cbb105b9c3c255d9c3544659c2f3e369b7df2529b63d8cd9a2137949a14c5e599de69019940e037992d1d1d98b63b7298521e7597e1c0839771b27b96e2a4a5952f7de79521cc8e94ea305794b865b0941258ba938ffc6f932254e692b707df91a2eb499161f43c903b779a9002c2ce8fba93a68f6782c48ea102248df4eb678de033f48d3144768d3029948d03c5b18c7616f58af3b6d38a3da2e389e2a5a889c6b67f88ee67048894589c8824aec386d928ed8633f5148630752985c7d18084e3752484d529a884a48ae9848853b88469d9358461484483f1e77383e31fdf8374d1e583379d23832a893782e1fa3682343aa78210730f81534a92809fb6008048c986800106d58000b47a7fa653997f9f58757f7371297e3840b47dc9f8ca7d89d39e7d77d23f7bd9f9707b3a870b7b130341795742d879438d497873b9ad786d0c3176bfb704765fe92c7655c0167580be907564521e7513fa7d74ff00f874272138734566b371425bcf707eb1867032c9d870136f616f5c23e66eee972d6ec5c16f6eb536466e5b6d666e46548d6d4569726c8770d46c4d63196c44b68d6b8c69526b6d94096ae2ebb76ae2d2756ad18c796abf899b6a03323a6958bf2469252f65687ffb8c6877831967023ca1656e822964ae6d346419f9686268e8076228d4fe617196d4609fe837603d244d5fb8b8f95ee73be75da45d345d804d825d7b45235d6e66c75cf112945c8b29015c8754b15c67d2445c5230465c2d967b5c0b4c175acfd6815aaae6b85962a89b5933d44158af22d257c2ef6556e14d9e567ab3b8560db65255d12b635565f481542db9ee53260629523eef2d51e5ae7a509704a3505523d9504e213d4fee19f84f37b1644ebf23484eb874ea4e08fa234df569114dad58444d320da84ce71f414c1063a24b85c4894b378d454b19aae04ae138734a8e3c7549b90ae449a0d59b49993cc3493b78ec47ac475e4751661544c5817e43259cbf42a6fa764274ac494258cfe8420d65bc403fc28a3fbc90873f27d5b73ef266823ecac82c3e8d77fb3dc49caf3db360ef3db1c0143d42962439b9e018398f724e38ec71ba380dca3e37be9d6d36a1ef7836410c78361dc32d33e8314733705b77332107d3331eb3d432d948933293579b328b244d320b814531b045d231a285723165149e3138830f30c107b42f98da252f9013f22e5a189e2e392aa62e2972af2de41f4a2d7468d32d4804f02ce37f442c967d682ba777442b1e45e22aa82db729b5584a289072eb27da9fab27bd5c1625fd243e24596c342295094b224239f321388817211293ac1fd2d7301fc5ff5c1f68749e1f2554801ec1300d1e91ee861e731c3e1e27fb3e1dcb12f81d1067801c705ad81ae724471a0694a11802b02f17ed151b17d317f417cb753a178254b317483f581722c5c016fcc5e516618f6f1622a53416104cbc15ae0f5c155de36114eccd5a14e5b69914878ad2146b607713d55fb51380e7e41380b4b312de7fe31261a7fc1235166d11ee6e2211ed9bc811e4e09d0fb816900f5bee3d0efb21a50d03a8540caa4c700b797f370aab8d950924343708ee8ec808e85ada07e4ecc607b73f7f075ee310071f6cb9071b5f5d06e73421051dc9d804cdf4e5049b53a404965eec0459fa8103b8a6ed035dba5302142a0600cf6a8e007ace930021e7de
  | 5 => 0xffda54a0ffc7e482ffb1fdecffa59b89ff611f99ff552ab0feb74881fe6c7748fe500fcafe4fdafffdee888cfde5ce1bfd2b987ffd1c489ffcc5e72bfcbca1b0fca5d101fc93df44fc931507fc382d54fc14c80efc020083fbff86a5fbe36d08fbe0c863fbda5856fbd8c91afba3a3e0fb807c33fb232350fb1e5eb8fb0a60b6faf128e1fa7380a5fa730188fa6e0735fa656c14fa50ef22fa2f1cfafa117fe1fa101160fa0980e5f9f74871f9cee204f9c7938ff9c682bff9bbfa58f9a52694f98d947ff97d8376f969b2c5f9309a38f910e4a9f910ce2df8931ee3f86b9a54f863e07af82e8250f80957baf7f15d90f7def56df7cae81df78b5609f78286d3f7826e33f771d157f750f721f71b315ff71a66f3f70ce015f6d97ccbf6c39cdcf6bebb33f67d8d20f67c7dbaf66e2770f667ac3cf65abaaef65a0b83f62d79f4f6176814f58c644ff5769f99f530c8a7f52af66af52127f8f4edd5d7f4d919aff4d16bc0f4bdc9cdf4b4ee3ff4b275dff48783fbf47b4ad9f4673e60f44eb94af43493b4f42dd286f41ed385f416d707f3f3c9b5f39b1863f3844304f36ae30bf2cd5757f2a95207f275e67ff2634dcdf1ebc785f1e41f19f1b10250f163201cf162ea79f1511d6bf11c6dccf0dbed95f0bf3f30f0b0193ef0a90e55f06b02dcf05c9a65f05669bcf04bb976f0441378f034bdfdf019ca93efd1c2dfefa72851efa27872ef9f38ecef9e8b12ef90c1e1ef75e6e3ef531091ef25bc60ef14c5c0eef82507eef4bd9feef25866eeebb102eeb3b600ee6bf7dcee29aaeaee162968edc0b7c9ed79a50ded6d4931ed567054ed50efd9ed4523c8ed19645dece47d78ecccea6cecbe9e05ec6f57aeec6b3439ec5608f4ec420f5cec39eafcebe60cbaeb94bd02eb94281deb6e3e33eb6d6cbdeb3ebf91eb3290bbeb2d8bafeb0e0d44eac450bceab0d8cbeaac3b45ea881bd1ea74ee18ea7427b6ea0646d5e9e022cfe9d8e279e9cdb595e9c7962ce9c26525e977b1a7e96d6770e95a31c4e9323fa7e92cdc3ee92c2e46e923bbe5e9004aafe8fdac3ee8fd2784e8a8a59de8a0c359e8a0aed8e88d1cfee879919ee84d000fe83aaf8de813a80be811757be7e7167ce7b94028e7b15f10e788da08e7823146e6f70c09e6e36b09e6d69f75e6b8b936e5f74e65e5dc009ee5c11d85e5beb26ce4ff11d2e4cc8d51e4cae06be4c7ce15e49a6a82e46b6755e437a1dce40b104de3f86abde3e97ccae3d827c9e3c73a81e3b9e5c3e3b7ae07e39371bce38b9c8ae37dd9ede369f6c1e35ce388e30774c7e2e90d6be2d9b51ee2b7331ee2afd817e27aa84be2764390e2436724e237e94de20a0dd2e1fd7570e1f9339ee1d8f531e1caf5c2e1b28cede1ad9b1ce1986292e1967c86e1932f50e179e2c7e179823ce166fe04e133bcdbe1316108e1260b82e0c52dd1e0b1c18fe0ae343be04d5b08dfcd1e9edfc27374dfbf79fddf6d9fefdf63bdd6df5388c7df396d30df335267df2693daded69b55deae8533dead176ade81f3a4de103b04ddcb1eb4dd6e2d84dd663330dd649397dd419bf5dd3d281fdd1ce88ddcf40928dcefd82adcd5bb60dc746e99dc51e998dc22502bdc0701c2dbf56aefdbe98263dbe39febdb9d7ef0db9778c1db78cbaedb5d57f0db49c626db13a079db0543a1dafca832dae62cdddad0a45cda5f610dda364395da13ce38d9f56cd7d9c2b8e3d97e0753d97d0070d95f2a5bd93551e7d93298ccd92c8bb4d92682f7d8ffee49d8c55412d8bf0f26d8a91ac2d86fbe1dd84fc525d845028ad8106d06d7f17681d7b4d05fd7a497a2d79a9ed0d798e2acd7787178d77359add76c511dd7396e46d72db94cd6e75430d6d9ed06d6cd6c8cd6c594b2d6c46018d6bb4a39d69fd055d6816a9dd6757f16d6661cb0d639163bd635bd22d62be366d616bb7fd6132578d5ea29f0d5c1dc72d576d997d562d5e4d54e2cc1d53feae2d504e0bcd4b99b0bd497b872d44db090d4250f7cd41a56d7d418deecd3c42e9cd3b16962d393cef0d38a52b2d371073dd32ddb96d320345ad2f836fad2dd67e1d2d9e51fd2d91780d2d4a00ed2c2df55d2b48921d2ad5390d2a8c962d2a5646ed295b5d3d29456c3d27c7c22d27818bad2772cb1d26d3714d243ff6ad2383408d21f6024d21f426ad2158454d1fd43dfd1e71abad1e0271bd1d68543d19a7394d14878c6d12f5c10d106d02cd0f3eba4d08a2966d06fdfbad04bd2a2d0391a0fd012ae05d003f384cfb689dfcf9f9d41cf9e294ecf6b59fecf6afd59cf252caacee6d325ceda54facecfbd4fcebcd571ceb40f3eceae1bc9ce97a3e5ce818a3ace419f4cce35bb5cce2daf54ce05ca48cdd8145ccdc8f5aecd95e4c6cd695337cd56da25cd3dc831cd24c9bccd1c47c5cd081a96ccbee029cc542a1acc077a90cc0545c9cc01b13ccbde1251cbdbf016cbd03862cbc1a257cbba78b4cb77b01dcb2a28cbcb06baefcaf9eba7ca721ecfca4e53fdca476d5cca42412eca3c7fa8ca3011e6ca1f5f25ca15f705ca07a151c9f38860c9e96576c9b8e218c9a5dd6ec9a23983c97dea06c92e04fcc8e2d9fac8a90ecfc89022f7c87bd735c856a18fc84b0ec5c8120120c7f3517fc7e7bf27c7ccecedc7a5daecc7920617c780e140c76c5012c74c354dc73ec5ffc738ec13c72a1bf1c71b7e90c6b93467c6a0fcf8c6a00a54c6889fc7c67e29b8c65ae080c6416378c620593dc60a73f2c606a53ec59c2f9fc54cbf2cc54c9e0cc5300c0bc52d9dc0c506631bc4f36359c4a552adc4847e11c4714b25c4370f96c3f589f4c3ed12d9c3ca3556c3c982cfc3c37accc3c0d180c3964948c386f97ec380f34fc3746dbcc369b7b9c35a1b02c359bd51c34dd842c34cbc9dc34a8d01c3261759c2fee3dac2e6a196c2d8717ec2cfa76bc2b41089c292c3c2c24d9b3dc24a34c1c21f85cfc21965a2c1d1f1fbc1b90497c1ac886ac1a64237c19c7532c18bc99bc179b0a8c1667afec166353fc147a7b1c140f10fc0dc65d9c0d83faac0c985aec0bb851dc0acefcfc0a4146ec09ca9e3c09bc669c070d755c0393fb3c0368ef8c007f08bbfe8ca1fbfc968e0bfbadf22bfb10411bf829236bf75b2b6bf1be877bf0e8e24bf079300bf06f550bede8e68bec36794be835629be7e4d80be61787cbe4eaf18be37ef29be0eabb3be0a6279bde52b59bdc60d9ebdbe1250bd6903b8bd4338d0bd224e0bbd1bde5bbce00ccabcd218e1bca63108bc936554bc8b2c5dbc813300bc4c9850bc4986bebc441acabc3462ccbc30568ebc29561cbc1cf52fbc03a758bbabdbf9bb908693bb21592fbaf4c7a0bae1b188bac2d659bac1f39dbabe1a9cbaa6b737baa5ccddba7b3dccba08bcf8b9dc5950b9b2d223b9a0095bb99a55b4b9969e62b98ca45bb97cfff6b913187cb8cb5940b8abc7d4b89ebe4bb89141e4b883b997b86ee7b8b86be1f5b81db90eb81d0b3fb7e8cd43b7dc1911b78d2cb3b7851d3db740a653b71162bab6ef7086b6d5cb6db6d14823b6c4fde7b6b937ddb6a48a6eb68ec664b6804f1bb679f5a1b66e52cfb65b2359b646c10cb62ded17b5fb9eadb5f42309b5cccc09b598ffd6b58b0c9fb5823211b5548ed6b53462cab4f70ac3b4f06fdeb4bcdc28b46d9a9bb4450afcb4037467b3e1ee03b3bf72b3b3bde436b3969570b35953e7b2a4e330b293330fb28887c7b2411ce4b2040bdab1ee9bbcb1ecdefab1dba805b1ce4237b19fa3feb18f57fcb185a348b15fd9c0b15911b9b0cf56f2b0ce1486b0bbbe11b0aadc68b0799fc6b04abec3b046ce3fb01e385cb01404c9affec9e7af9b0463af7ba9ecaf6a5bceaf2c4cffaf283abcaefb71c3aee4cd00aedd2737aec45e71aec12f23ae59ab06ae56d1b8ae318e4cae2ade06ae1f1cf1ae1736adadae8f18ad85aa2dad496a6bad119845ace7f0abaccdbdb4ac9dbdd5abcd09c6abbcc06fabb2fd5dab4400baab116555ab031084aada509aaad5ce94aac686feaab74950aa9ecce1aa85d93daa7c3e50aa4b0d00aa38420faa1a6d90aa09c6a0a9fb9b48a9fb673da9eddc01a9e8a7aea9a89c28a9a55952a98f1bc1a985efc0a9624751a92b9b06a90c6d5ea90a47e6a8f55188a8a4ffaba89be205a88f67f5a88565fea8770afea84d2a43a8418166a80b5f9da79a7e9fa7665c35a755fa30a743f558a73b24d7a731b342a72968a1a708e812a6f808b2a6f10d8ea6eb512aa6e6c182a6c94f92a6ae2254a67fc2dfa67fa9c6a672128ea66a772ca6517a55a63f5aa9a6266e28a61d05f4a60b2f6da5ed2a08a58f13aba57d75d7a562821ca55c2145a4d8e05da4c98758a4b4f391a4b361c6a4b226fca485c720a481b158a46bdea2a441c524a417d540a3de48f6a3da9bb7a3bdb6baa3514c5aa30ad3bda2ee4405a2e5f0baa2de422ea2a31881a29f1f2ba264b85aa2584e98a1d07f65a1c4649da159f77ca0f4bedca0954262a08353caa06e35a3a041a414a00b26ba9ff365da9fcc914d9fa55ed89f45e32a9f2a451d9f28820a9f27d21d9ecf5c439ec7b8899ebf3c769e99a9e69e7a2eed9e6d32939e440f8c9e3650d19e2e51199e2d8a9e9e2c3e4c9de9ed6e9dcc0e579d6046fa9d2a456c9d1918949d0a078f9cd7e3fe9cbb105b9cb607379cb5fc009c8e25209c3688ee9c1922579c15dc829bf5e1639be9ba989be3b3109bc95b899b90c3169b7386a29b45c16e9ad6da049ad23e449ac56b519aa72dd49a1f4df09a1df2d59a13214399daea4599c107e49965117b9940cb799910cd53990951a398883022987af5619838faa29814a29697d72fc39795d051978b250997847ef19765247a9751ff749749169c9721bb949703930296f2ee9c96e5391d96cb426796add8ff96a9c7b896a4329696927b69964f8b0896404c469630db66960b275d95c3bcc295a98ab0959809a6955f7887955ec21b9552ca75952d5457949b08e49468b02594563e9393fcd63d93d254e69363e1d59355a509933017079326b8d1931f7e2a92fd55df92fa966c92de1e6b92bf492292a1ac09929fe2f692483c6d9234878e9230026191ea8ded91cd8f6d91b103ad91a729b89178964f916678e3915284c2914a9cca9107d7fe90e22bb390ac3ac190aa743d907c3e039067b575905673ef9053a865903b779a90328c539029e2608fc79dad8fae31208f9643c18f898a4f8f4318618f3c64468f29dbb38ee6395d8edbf8358ec5a5ae8eb9a7ce8e9ea0bc8e378ac98e11a4b08de682128ddfefc98dbf25538d7134ae8d6316738d5ea6b98d5da39c8d2bfb3b8cdeabde8cccbb138cb396ed8ca66c4c8c9a48338c99c85e8c94436b8c8a63538c862fff8c6ab15a8c5a1cd28c178cd78c0d4c258c01324e8bda8fbd8bc7c3848bc4cfd58bbf5eac8b3e39c58b3b09218b31f1818b2f06448b0b882e8aff49f48af6a5768aa40af18a91b6ef8a8c930f8a7779628a3a4bc98a1b0ff489b9f9f389ab0b70898881268979446489635582895787d48949e1688931a406890b123d88ff3a0a88d2a87b8884d135883edcfc883510b58834906e881bdbf087b60bdb87b17ce5878ed9668764972e874a02b687092bbe8706f33986f08bfe86e5d51886d3bfd486d1fb23869009e686191e81859786a0857baa2b8548c2df8548832b85196dc184f2fcb184c66b22842dbc0984120932840b054383fa839e83c89c0c837f4b94835d01308359f44c832edb8e83191db68254c16c82220221820f35018207e4e381fc9bd181e11b50819d538e819bbbad818517238175a047816c3f22815bea61814f7c5d812fabd6811bbf9981121b77810ab58a80ff1ea880f600ce80d28d1980b903b180b4eb498046e43b801a52ac7fd977467fd071e87fa7fd157f7da4297f1ada947ee510407ecb2d767ec436817e9ed6c47e95900b7e7d55837e692ce67e4ef3067e3d67877e347b977e33c8467d9898517d9116357d55962d7d53fbef7d1c04047d1b9b7a7d19fa9f7cf2daac7cc546a87ca39e717c929d067bdcdcd17b9d19197b7380f77ace82e37ac598187aa4642c7a5444e97a476ac57a37f8d179fd284f79e911ff79cf8e8179c5a3f479af27ba7990a446798b18087970976c7933553379285dfe7911cd8378f16ad578e0fddc7873b9ad785987347854ac4577f466c477ce85d477ac9ad877a6d8f277a6845d77a603ef7790ddf67790d2ee7779c17f776cfc9c776a78a277329fa37725ded476cdd81376bb529c7689667d76802158767dd96776508647764d3a0c75fdba3575f4dbe275eb16c3755aaf3c75471e2a751d881e7508c49d7503c1497501ac0d74caa3667483c2c17462e6f674466b4574148e3e73dcd83873a72aee73a1cc997391717b7360bf43734e9b5573071e9472f0a4f072d8960272ab9002727a17747276822c725d787b7245c6dd7241831e7230e6ec7202a31f7201633271d327c8718125a6715f50f5710abffd70dd2cff707b3b6f70638f16702ffdae700892267002716e6fcebf866fb169ff6f9e97526f9536246f6ce13a6f4f430f6f47356d6f1ac1ee6f0114b06efdfc776efdab866ef914426ef84e7d6ecf81a36eb4a6cd6ea772bf6e9760976e7485b06e71c0366e6d72b36e608bfa6dc72acc6daa72286d4c59d56d34b48c6d1326a36d0b61986cc369e56cb1f7ba6c8175cb6c749f176c54e43c6c4bb9cf6c2170ab6c1736976bfeb7f36bea4a6e6bbc3de26b9935356b8617036b45eea76b436eda6b1a396e6b09e8956af78b2b6aeda7df6ac2a49d6a9f75e26a962d7a6a86806d6a80fe156a40cc2f69fb94df69f8af8f69e630d269badd66699e34cf697bb9a0695f1ad56956d398693755f568edb0be68d9e01268b57486689e22e6689a7618687221a368507934684fcb6d683d3ed1683af9206831c7b26809848d67d1ba1a67a6357e679177a36790748c672596a1671ff73867076746669e932f667aeb266679705166783d896664987c666483156643d0a866437754663e21ce663cf4146628ea486619445f660ad39565ed403565d8d40165cb0b3f65c888b365aa56c665938d186558d62c6537a2986537a0ba650516086503752d64f21c5964d760aa64d30f2a64ce860e64b43f80648d985d63c01eaa63b852f2638693a7637cbd3b635d3e4f6355a482634786c362fe21e662f84fc862f6189062ca842262b82b8462a98a3d629e237562831f03627191e66269dc7d625b5fdc62478b7161fd43d661ecb0c261aa747e617bf9b5615b213d615069c260e9f58d60cb3b0d60a17084607ace376044bd61603e26d3602a1a89600ae77f5fcdce025fc43c555f83a5485f781c005f4482235efa47ed5eed599d5ee1b97c5eb1c4fc5e87b4f75e7334ae5e2e81475e296a985df3f74b5de1441e5ddff4bf5db4b28f5d79379a5cf704065c9987835c9370305c78a20b5c03ad3e5bebdaac5bddeb985bc815c25bbdefde5b5f64a65b500ba95b3c3cf95b26b1d95b10bf2a5aef385d5a889afa5a51c1845a429afb5a2afdac59f64a1159dca08259d1910659d0dfeb598963725987fc00596fffda5939443c5913af5759079f1e58e7cd7a58b7065e5893e8815890b17b587c5277585ac83358530914584ab930581fa14057f7ea6b57f7919e57ef4d2a57d6431957898ba1577cb4b657718e545733afc5572d61755708b09956ea8f3e56e1c90b56e14d9e56c2bead56b2762156af7dde568b004b567f5da25660625d565701eb563c19c555f224b755f1067955b12daa554f17cf554ed22655393df85535d463552f9e41552bdf8154e96c8354e1708754be4d285483b6eb547e7cbd5445fbed5435345d5408159c5403b1f253f08b2253e8328153db799e535487725351944e53452ef4531c964c52e9226f52b89f015273ecc5526ffafb524339145231a745522202ce51c9e287519d50f851933fb051807de4513db2ee512cade9510be6075104b28f50e1d5d550d65c2b50d233d950c38ce950b3b4c250b0265250af24e250a99103509c8c4a506c8d06505e9481505cff59505950894ffa286d4feb48394fd06d974fc5718c4f9ba2ce4f61f9474f37e5eb4f17bb494f0f112f4efd8a1e4efadd9a4ef438fc4ed857df4eb874ea4e92eb324e635c304e389e104e1341114df78a154de56bb04db811c84db3057c4d71dfcb4d3b25e34d301b2a4d20d9544d12311a4ce11b8b4ccb327c4cc252224c91e6204c73e8314c69eb254c653faa4c5bd14a4c4f06b04c25cc444c2059eb4c0604604b8135ab4b6fb4694b66cd154b466dea4b1fcadb4b06c7554ae633a34ae1ca564a67fc0b4a6016b14a31a0cc49f69cc349e6be6449d123504993ef0c497af9f4496c0cf5494855ca4924631648e0bb9648ca011e486448c5485c6f9e48523aa148492e9747b43ba047619f6a474d275147495b9347219506471e710446b389274683a2c9468399e8465e6b7f4651cf61464f6eac4636d8374633a3ae4627582d4612e52646125a3445f5480d458bfbe8456ebc9b4564c2e8455bc3344553b496454de20945456e98450e23fa44e0b56944974b2a4486046344801cec44662bd844621c994459e58d444fede84434dd57442960944393e88f43828123430d404a42fcc65342ddf40b42b0ffc34297fce5428c7c3c42356edc421932384203d41f41e5e7e841d75f8841d7429041c5ce9841b67de641b12f5a419c24c541860229417ade92417443274160dd7a413fb97841213c9f410b6ecb40f7168640d34df740c2a4254098c2314087d30c407e2d88405fb6ad403852f34037a519402f5edc401770433fac97843f8a22693f7f7cd73f7ee08f3f3eca343f1d2a533ef8e7533edf8f2e3edc49623ea34a443e9b5ec53e747ad93e716c6e3e31a4183e259f9d3de668ec3dd50c4a3da486393d7819e93d6bb7ca3cd8a9533cc4603d3cb3220b3cac93223c8f7fa03c742b963c3a20a23bed2c803beb9ccc3bd93feb3bd793623bd502553bcebac73bcabdcd3b679db23b61ce7f3b593fb63b58da823b5339873b03e59a3ad29cfd3ab3caec3aa1eda33a8df8123a6f9d473a68e1ce3a516f683a323b833a2f7b653a2356613a18df4139f2475039ced2ef39c5b5c139b35d1539a7376e3995bffc3986cb8639823d23396e4c1639692e6d396333eb39550c9239508e66394e3a663948992f3938c1363926df9c38fb28d238e8355638b9add3387908bd3864db883862f5b7385f48c83847229f381caa363765fad3375a9b2c3740aa1f3709cba93695adcc3689604436751aa5366139c8365b911b3659a64a364cd6be3640503036074fd135f4ff2835e78efb34d1a7ef34a120a83473ac5534537938344e9a1734211b813416942533dd5f9033c4908633a7f67c3365f972335d20ef335479be334626e133412c7d331f587e33046fb4330128a132f2c6ef32d9386532b5d3bb32b3f7c0329060d4327d9c1e3272ad56325e9a0a32594c573243e5853240aa043209f91631db033031b15fc331a7a57b317f10d8313cca203115243d30e70a1730ce6f3b30c2d05f307196b13051c8c0303a0ff33038ed912fc9c7a32f9013f22f790a6e2f36a1df2f26ba592eeae0192ede0d062eb83e942e9ec3c72e8b7e152e6d14762e392aa62e38e93a2e3084ee2dc9a30f2d93f6cd2d7b1e682d7468d32d4832c12d1785072d038f9e2cfd35b52ccf34fa2c6f7ef12c643cac2c35577b2bed08bd2bdbfaf42ba897b82b95f9582b8279042b62befe2b46e58c2b4464d12b1b1edc2b0a5c062a77eee22a6839252a45db9c29e352ab29cd59a929c3621729bf1a7b29a60b5c299bfd1d299bc7132977de2929619e342949fb5c2949dbed2938ccb22918d251291029dc286009e228211fa7281262552803828e27eac9ee27e7dbf027c8922027a05173274b51382711e90d2706716126d9dfd226c1bd6826af0c3d269f5e022698bf652690b65d2686c366267e678626780e6c264e373e261c6f1825fffeba25fd243e25bb26a025b7c2e025984809258629cf25745f022557f065251b0b52251a0d8524ebccd124dd091324bc92cf24af34c624ac6da924a0e02e249b13f024239b3024011a4823ed207423a56b7f238663b423854395236a3f92234270bf233f4e62233db8b52319e35f2295d3aa22905bed227ff747224ea29e224e8488222bb4af220af5e62205f58721e192cd21ba3cee21aebd9f21ab22a5218d1b10217ecc342178032d215dba8a215835f8213e87202134123e21336ae520e4a36020be47ad20b7fcf6208b6b672088122b2062834b1fe694d31fb036981f5ffd6b1f2442b61f043fc61eee97b01eca4eea1ec353c61ec194c21ec1300d1eb425751eb3ce1f1eaad3f51e9e25fd1e9d7f6e1e8750751e7e42661e7762881e5e95331e5d04081e50d7a81e4ab4561e481c5a1e40f81a1e31ee961e1bfc341dff7dbf1dd555741dc511481d9351c11cea734b1cbde1bc1cb33fd31ca201151c9bcd901c834bf31c705ad81c46d69e1bcb26ff1bae0b141b8b41dd1b891d431b5eb04e1b59fd4e1b4432501b09d7571af844551ad723471abab2ca1a97380f1a57a9b61a36fe9219ffad5819ec8aa619e2b32219e1776b19d4453119cfd43119acd3281992f502197649971952c3e919293cfe187d81021867889a182e927b17f0da1717e90df517da3aad17ca909c179b036017872665177a8931175b784917483f58170d4fc316d1ac1f16a30b7f16a1b922162f5602162af813162047d4160e684415f64d4015bb3c39157433f31562ced7155af91d153df2d7152fd7c21520c8521513645a150b7e2c14e7f09114a28957146b6077144eb2cb13fb4c4f13fa57da13e13a1713c62c9e13710b5a136bf3921334e42f13228e2b12fb43a112b72c5512916baf128a061c1261a7fc124e59e41245a2711235166d12158a6d11e55c3911decec411bc742311bc1df611aa7c991190fcab118fe294118541a1113f49f8113716e311276a2010d12b8910b7941810a53df3105513510fa259e90f98f3aa0f56c5290f4cbd7b0f25bf880f0180b40ed1238d0ec1b7bd0eaa37af0e81dd870e801f370e4988530dc3554f0db597970daa5db20d9050960d8720ab0d1896870ce708180ce329580cbfbd520c5224b30c4dee7a0c209d8d0bb1a97f0b8985e40b5cf4550b5835dd0b4e27d40b4056060b3fd13e0b2503b60afbf0380adf6ff40acf5ea90ac4b3c70ac2064a0a918f5a0a79d67b0a4b5a720a1b690309f9046f09ecb1b909e6e7e609db755609d8c3fb09d381dc09cb0d5b09c0bfc309a51e0a09a47cda099dfb2b09942e34097d4c790926921908e1899408ade4c0088b48a70886cb22086ca1ce085db43e07a05ddc0797ddcf0788e8bc0767232c072734de070d932806fcbe9c06e91e4306c3061a06ab0f500696748b068a40920627cd6806234b3e060abdf405ffc84805f52dd105bed00205902a840576fd3f0563ce8e05633514050db24e04f5393f04d3440d0441f33903fc923103fc08f103f58b4003f43b5603ccf49803c8f9b103c34c6d03b2e732039a09bc03677cba03560c13034d6d86034ac91702c75e4202b99399027f9409025ed947023a68130195ab69017bfbf7016ffab40143f56e0130c885010436f600dad2ef00cf6a8e008c1c4e008494df0072ddd0003679fb002a36b5
  | 6 => 0xffd911e0ffd06c88ffc7e482ffba412dffb97516ffa77265ffa17a3eff95940cff72c2c6ff5bd509ff5104aaff2ddac7ff22b0a9ff066e38feff634ffec157d6feb2ef5ffe9a6872fe977203fe8cc6bbfe84fb51fe5af219fe4da2d6fe31031dfe2e608afe2bd7c3fe2817d9fe02967efdfd7d4bfdf8cd6cfdf4e00cfdeb90b4fde716dbfdd604effdd5c048fdcc3bddfdbddf3efda029b4fd972ffafd8cc0b1fd4e7a01fd45783dfd1c2b07fd13918bfcf8009cfcc24cd6fcb68d29fc7fffe4fc26781cfc1aff52fc170cc3fc0e46e5fbec691afbc39e2bfbb94c8bfbb76b7cfbacc54efba744d3fb989119fb807c33fb6be1e3fb590512fb39f493fb1c8ea2fb0118cbfae1eb2afadb485afad62a2bfac5aca8fac18933fa8993bafa6734f2fa5d022bfa4181b9fa2f1cfafa218dddf9f739eef9cc6d9cf9c6b384f9c48020f9a5a938f99567b0f995148bf98d8449f989e921f988e5b5f97d8376f97190c7f9414984f938cfd3f902903ff8ec2f9ff8de70cbf8d8c303f8d84f9df8ccc611f8cb4312f8ca7cb0f87cf12ef863e07af8621217f83677c9f82d72abf82142dcf800bdf5f7ce06a1f7c97ba8f7beaca1f7881600f78177e7f76e5d6cf7540138f721694af6f90b9df6f71853f6f703d2f6cfe698f6c39cdcf6aed737f6a35509f6a2a07ff6a0b002f6800a35f667ca75f65378a6f64ef4a6f6302b3df61e6903f539c003f52cf46ff52338c3f503eaebf4e799dff4bb0850f4a50060f489495cf484cb30f4818e9ef47d6bddf450da4ef43df390f4325598f4116201f3d785e9f3d5d526f3a56956f39fc4a4f36ae30bf366d908f35566ccf34ea1d1f34509dff33e4001f327ad3ef3213565f31e230ff311ae72f2f0bf7cf2c5af32f2c1bc4ff2baf583f2b15094f275e67ff24ba0c0f22e7cc3f21d8f7bf2105ab2f1eaa860f1e9c6b6f1e1f184f1de512cf1d0b2a6f1cc4fb2f1c3d3e8f1c1b1f2f1b707b2f1a9576ff1a79ea1f19fbe23f187148af15dc9c1f15a042ef15039baf143e290f1300a18f11ba544f10d8818f0d0fd45f0b19438f0a890c4f0a520aef099bc1ef089e05ff0868e11f074004cf0570518f053ca6af0424855f03c4226f02f4a2bf02a7389f008e1e7f0042910efeeb78cefd037c1efcfd736ef59956fef4139d5ef201e30ef1e23b9ef1b82cbef137c61eed29659eec891e6eeb6b1e1eea9c977ee4e5037ee29aaeaee21c9d5ee09948eeda9ddc1ed9934c5ed89a761ed847711ed567054ed36d941ed2cf04fed1b8561ed17a55ced04da2decdc0d14ecd8489eecc8b4abecb13c7bec924cebec705910ec668ffeec2e0308ebeb2355ebdc5985ebc4827eebbc7786ebbae891eb97f0efeb7eb66beb733d87eb6bac1feb4a5e22eb1f0875eaac3b45ea9e09dfea6a6936ea64efa1ea559222ea4bbfe9ea39f4e5ea307d40ea07a0dfea07076cea06fc49e9f3d3eae9edcdbbe9e2dee2e9cf20a8e9a62c0ee9a44e94e9a01b20e9713ae8e95b989be9501b57e93c81d7e93b6860e9353263e926f956e925ba09e8f80426e8f7564ce8f51e9ce8ecb9aae8a0aed8e88c988fe86a2332e8281dece822068de81d614be806d7ede7fb7affe7f574fee7df4589e7d3556ae7c48a16e7c28c6ee7bb3779e7b57f55e7b564cee79d005fe7981f7ce78b7fb7e788edc6e77f623ce77635ede73a7f38e7311da1e7160ac3e6ef09c4e6ddb7f6e6db18f8e6c99ee4e6c40bcfe6b6b5cee666c200e64b634be647cb7be5e94f62e5e19df8e5cec672e5c9aea7e5b28f29e58fc340e589a442e57ec91be57eaf61e557979ee552378ce53da92ae535374ce5304200e523c186e51ab512e5119f33e4fa2acbe4edccc7e4d003dde4cfa79ae4acddb3e4a23eede48c121ce46ffc5ae46d097ce3ee0b7be3d827c9e3b92adee3820ba7e37486b4e3555c71e332f3f0e32aac0de30ff005e3062a37e2fde321e2fcceeae2fa0d5ee2f8c82fe2f14886e2ef9857e2eb2e6fe2cd7bcfe2b986e5e2adce9ce2abb622e2a4058ae27b6476e2730e48e270abd1e26f33e6e24a9cf2e2467cb9e2227969e21a8396e210c836e2103f99e20a0dd2e207be5ce1e0a7ace1ac0293e1a6c001e194e15ae1843090e1768954e16512bce164d9f9e15f2e0fe14e8bf4e139acb4e12f6c7ae10d1b25e10ade1be0ff1e5ce0f34188e0ec0acde0eaabbde0d75130e0ce6db4e0cd81abe0cb7242e0c38c0ee0c02011e0b81d4be0ad8782e0aabfa1e08b8bbce0759764e05398d9e03db93be03a1244e02af36edfff7a01dfce7af7dfa1e968df863166df85b10adf52c764df49a685df34cbd8dee41744ded2205cdec4c7aadebaa07edea2279cde6902ffde5a487ede4aa6d3de344155de1ce29fde0cded9de040c49de0279dfdd88d237dd4edbbedd405391dd3d281fdd261249dd1ce88ddd19dd2ddd15cf97dd15201adce88e8bdccc2062dcc8bc84dcc631f8dca690efdc99a069dc8d3199dc8c1056dc84044edc77b4b4dc74fb05dc6383cfdc60a00adc5d29fadc471180dc34d4dddc1f4aa8dbfe39efdbf65fabdbbf4fb4db9d7ef0db9826e2db9778c1db7b1eb6db729cbfdb5e6f90db2b4253db17f3f7db1127ccdaf84b17daf244e8dae62cdddaaaa33bdaaa7f14da7f7a51da754604da5dcf8ada580636da40f904da34674bda324510da2f7d5dda10cdaeda0d0417d9f5d18cd9ebdb3ad9df2c12d9d7c638d9ce0517d9bf49abd9aa3286d992d1fdd98a48bbd98109d4d97d0070d9756ab4d95636cfd953fa79d93fdd20d928a3fbd9168568d90a92ebd909923ed905f3c3d8e92baed8ddf82fd8d7cc97d8a29afdd89ff61dd8989628d8979f9fd892d4a2d8866376d86e4c34d86c947bd86c4bffd84112f1d83fba70d7ff775ed7fc3268d7e9781fd7deceb1d7949e9fd78e836ad78e1b60d7714a9cd761f1dbd7378d27d6fe0adcd6f829efd6f35f94d6e677f1d6d9ed06d6d22c2fd6ccac50d6c41412d68fc91fd67787d0d668561ad649a679d6413e97d63e1421d634b92dd629a1f4d62341e7d61b883dd5c2a50cd5b3399ed5aed4c3d5644b7cd54f10e8d52b4b1dd515e48ed515b435d50f8961d5023d36d4fe25d7d4fadb2fd4f751f2d4def4c1d4d29299d4a94acfd497b872d48ae6b6d460c8ecd45d79c8d40e61e6d3ec8badd3b3981ad3b35789d3ac5c65d3a31426d3a2f306d383f2bad34ce4d6d34b70d9d32516e1d313e477d2fba7a7d2f836fad2ea1e74d2e46e3cd2e42f72d2d4a00ed2cf12b6d2c7a01fd2bd8ce5d295b5d3d29244a8d289f4bed287f888d27818bad2530321d24bdeeed24367d3d22f6c35d21fd7c9d21f426ad1ff1f19d1f87de5d1f081fad1d2e4e1d1b06ffcd1b0124bd1a42d3cd184d62fd17a0e91d167cff0d16392ccd152c878d1364181d10a6583d0f1e2ffd0e918bcd0e0d0dad0d54d3ed0b2ce39d0a089bbd0884353d07fc228d06fba9cd0693473d055c2dbd03ca2e4d02c9ceed00f5991d002dd64cffb5277cff2ca2ccfe21e95cfc8c017cfbc8a39cfbc1059cfa76f46cf9edf5ccf9cdf1ecf4513c2cf25dfddcf200731cf1e0626cf0344c9cef17497cee9ba5acee4b563cecfbd4fcec02de5cebb3309ceab9311ce6920f9ce3c3d89ce2a8976ce1fbddace1a46c4cdbe42e6cd9571e3cd8c5329cd79df3bcd64e31ecd5fc19acd5de7facd5d4a4acd509139cd34e362cd33300bcd2a8bfaccd4a27acccd3eabccb9af0acc678b2ecc6500adcc60b773cc5bb370cc4614e7cc3b8053cc14674acc01b13ccbd4b0dccbbf58b2cb9fef4dcb9c208ecb998dcacb9855decb8837f8cb82e2accb78a305cb735dbecb5c7d63cb4c938bcb4190e6cb39b876cb3661c4cb35168ecb33f48acb32bb56cb286ddbcb0884ffcafc8602cafaf42bcae9ba4ecae18157caad2a2ccaa30173caa1a4daca2a0139ca0e096bc9a5dd6ec95907dac9074df7c900a995c8fc21d7c8d192c6c8599dccc83af8a2c7d354f0c7caff4bc7bc1faac7a5457cc71e4666c7021ccec6f51345c6da0e91c6c53cb2c6740e08c6416378c63f223dc62a6cadc610560fc60fda30c60b1138c5fddb1ec5fc45fcc5fa8dd7c5e4e4d2c5e03430c5d4c654c5cb3560c5b3a2a1c5b366aec59c2f9fc582894ec577db10c574d660c5635569c545c580c52c2067c5279d1dc4fadf68c4d6b970c4c4a7c9c4b4005dc4aa27e1c49d1606c479b315c467e044c4661d70c451f3a7c43fcdc8c43e08d1c43baec6c41ca3e5c3f8a5b8c3ef54d0c3dfda39c3d33012c3c982cfc3c704ebc3bf975cc39511e2c38ab7c4c383f5ccc36927d6c32b46bac3244ef6c3133122c2e30664c2e18244c2c3ef95c2bf9190c2a1289ec2a0b320c2971619c292c3c2c29253dcc279c68dc26aec96c25d7caec23cd634c2143930c1ed8fe9c1e8ee31c1e6ab8cc1c05838c1bbc96cc1a72196c19c7532c1716a16c157e106c14f372dc142b33bc13869b7c108dc7bc0fb382ac0f74159c0a39978c0980b58c083fa24c083494fc05a26f9c02d956abffeb855bffc2b5fbff5f8f8bfdbf842bfdb01b9bfcf99d0bfaf66b3bfae702abf9bed4bbf982c44bf7f18d7bf7a97f9bf6a8991bf657619bf41b1d1bf335853bf30cefbbf25abecbf246980bf12130bbf0eceb5bf0e8e24bf079300bee7856abedcda22bed6f705bed6b203bec401edbea113bdbe971358be7e5668be7e4db4be748d56be695a4bbe625f27be55c9acbe0fb04ebdfb9b0cbdf1595dbdf1386abde52b59bd8bc8b8bd74d2f4bd74c207bd56a0e7bd478b43bd3ff780bd337c31bd1ab36bbd17841dbd0d3780bce00ccabcb0e5edbcad26b2bc43365cbc3ad8f1bc39bb88bc250570bbfa15bbbbd10437bbcd842cbb0bd055bb0553a4bafc2151baf412cfbadb76baba7b3dccba599441ba13170eba0db1dfb9f91685b9f2fd01b9edcddcb9d609f3b9cbab95b9be4070b9b08a06b9a2d920b99a55b4b96870cab93c4306b92c238eb919e0adb8f8407db8abc7d4b8a57f85b89a44e3b88e9709b8791b3db83efca8b83928d2b8260e34b80693fbb7e00f5bb7b89c4bb7a7fa73b7955692b78d2cb3b781f000b74ba682b6fbca1fb6f236ffb6e7f8dab6b4b902b6a4b205b69ada2eb694ef11b5e32c45b5cccc09b5bcb12fb5b57497b5b42787b59179d1b58695f8b56359c9b55f3d0cb5479985b541a624b5279830b51fa48cb51b07f6b5146c91b4f92bc7b4eaeba5b4d617d9b4d5fec0b4b9b37ab4b1c045b4adaa59b4a5a32ab4982f3fb495afa3b492dcd1b4840a45b46d9a9bb44df6c2b4437f02b402fa8cb3ff8271b3e568a5b3d3cad1b3c93e44b3c866c2b3bc6673b3b9ffebb3b8d716b3b2763fb3981d49b3804228b353b099b3447c02b32f3557b32f3497b30b488bb3087bf6b302ef6eb2dc1c1ab2d3d042b2c2339cb2a73eb3b2a3e720b2981a1eb2912a1bb2739cf0b26e2a3ab26d3218b264988cb2480f9cb240a089b2378b47b2349df0b230f0b1b213da5cb20f4270b20af9b8b1f7d9abb1e2b0e1b1da7ae9b18e6b92b185a348b1753dcfb15911b9b14498ffb13d3ea6b13c45b4b10e36f7b10dd773b1008ac9b0f96d7bb0eea658b0e06f6fb0d2c502b0b3dde0b059de0eb04b276bb045678ab01ab997afe04eacafb04c76afac7338af9b0463af9897d7af78970faf6830ffaef5d08aaedd1bbcaed9a8c4aec7e98baec48a9daec45e71ae9f1fdaae97f90eae8c5d41ae69edf1ae617bb4ae533e4dae49bad4ae48c44bae237fc1ae1f2a98ade5b309adc06b6eadaa234ead9374f0ad809a17ad66e361ad4ad5f2ad29bd47ad15af8dad159170ad0fe3a8ad0e1088ad07e2d7acf8586eaceffee0acb8a232ac9a77f8ac8a9072ac84a613ac7ba696ac404268ac1e5bacac0bc29cabe767f5abd6cf11abd1e771abccb262ab71e9c6ab6f6d8eab605c89ab4400baab2e38f8ab108d6cab0b4b9cab068079aad5ce94aad5a4cbaaad5bf4aa9ecce1aa8b6c4eaa8090a7aa6b5d95aa67d84daa4c365daa400f92aa3660ffaa309abbaa1fb083a9f26dfaa9e39291a9a42511a981f18ea95de7b9a928933ea8fd82cea8f6714ea8c9dfbfa89dc677a88aad23a875a2eaa87447cfa86d74b2a869763da846077fa845d6efa8313f3fa8175cdea7acff56a7a4ccd6a79ee268a7972073a7706019a767224da736de9aa72b2c5fa6fe48c0a6fa11c4a6afc073a69acb8aa64bf31da6318e74a62dc968a62d84bda6067361a5fa8905a5e07814a5d30aaca5ce233da59f6b96a59124d3a582a12ea578108ea555d886a5514628a54d4bf7a5494396a5219761a5211814a5055f17a5001cb2a4a7637da4a5e002a4873060a48639d7a46bdea2a4617c57a43b49b5a43928b1a42082cfa3ffdfaaa3ef1b38a3e33b8ca3de48f6a3d4eba7a3c6aac9a3b5cd81a3b55c17a3945f6da375cd48a36533dba34fe80da3394f65a339151da2f15ddea2eece32a2d839bfa2c4da77a2bf051fa2a31881a2532b37a2336e48a203701ea1fde4a8a1fb5d6ca1fa4240a1ee04baa1bb88f7a1ba36cfa1b56c9ea1a72835a19f35bba1948ad2a1866c01a17d0dcba175d324a15b8d00a153aad9a153111aa150eb66a14192d4a13f1198a133dd35a12ba573a1268553a113b0f8a0feecada0f80103a0f637f0a0f05ff3a0eb4de1a0daf4aaa0da3749a0bebc52a0a54dd9a09dfb80a09881d3a07d0502a075d951a04a3ae1a02b0861a023e4679ffe76d29ffd7eb29ff365da9fb999f49fa55ed89fa0f61e9f97086c9f802d7a9f5e2cf89f4e32019f0c64989f002aff9eacc8e99e88e14d9e8454bc9e80375a9e6a58aa9e22c75f9e19ff879e145ad59e04861a9ded84909ddf24b69ddb6f399dd6d8ee9daa475f9d9eef259d92b9409d90e0049d449d009d41f1e29d3e95ca9d3e4aa19d3c8e579d324d2f9d180b719d0ffcc89d08f1839cf4f5b69cdd70339cd7e3fe9cbf36869c74a7609c5f3e919c5a70b99c3cd70c9c32b0259c2a94439c157a4d9c0137829bfbaabb9be01dbb9bc4cfeb9bb4fbb39b8250359b662dff9b262a699b23100d9b1a696a9b09ebe79af09d2d9af01d589ae0b84d9adc84f99ad0f93c9ab78ff09ab071cc9a9d38a69a679b249a63a11f9a5507f49a13214399fd503499f2d1a399d8dbfc99b5d00699b087e399948ebf998967659988467b99855b3e996ded6a99559eee991e5fa8991ba209990d120c98fa5feb98e80be998d2856e98cdce5c98cd6a5c98c921e598c0e9b19890a0c39865fe279851255c982ee218982b7a46980a435497addcce97a03662979a794a9787f90097840288977f0860976433e097608d14973d4adc973c623997186a3696e4ef4196e2c36596dbf9f196db262f96d1bbbf96cbb59096ba7a8e96af6862969fb66a969f4fa196959c00968538989674f272967230ea9630db66961a69ac95e2b68495baec28958ba78d955d4833955c00e69546e0f8953c2a12952f6f57952afba594e65ee094b13d3f947c3710947be66494742bfc946f737b94637495945ffea0944cc67a93e78dc5939ed825936fc2bb936bec7d9365de5e93490fe193303e45930b41cc92f05f3992bdec9a9284110392615a3d925b08a8923ead0e921baddd920e29d591d4e2fa91a729b8914bba3191259a5d9106b5069101f5df90e4f45d90d4841e909452e9908ca70d9082edbe907405bf9064e529905e39dd905d7a3790487f779030d70b9026c71a901f4a5e900e2b068fc2941c8fb23f5b8f99c6108f7a13758f791cec8f6870718f6490cf8f6262f88f59d8778f5910738f3c64468f1300508f0b40438eea3cd08e9d39358e98caf38e97306d8e70a7a68e42c1ce8e33dc458e2c73c98e1fe52f8e08dcdd8e081b868e0813138e0415c28dfe520f8df651328ddb81848dc9f2a28dac55898da1a96c8d7a9f618d757acb8d712f8e8d5fc4a08d5ea6b98d5da39c8d537f398d204c538d1a8b7b8cf975aa8cf808f18cf52bbe8cebe5058cd3aa7d8cc718388cbf81e08cb972e08cb86fc38c9a48338c93bc818c8a1d408c691f198c449b808c24c4438c2098c48c1baf378c1a70bf8c072bc08bf5145a8bf170a58bb25f928bb0d6788baa50e98b7729338b5226b48af9f36b8ae1f41e8aaea8758a3fc7908a1336018a03fa1e8a032c8c89c9d5f189949a028983ad918952e2da89529fc289395ddb8924d7dd891d083388d4478088c91a9d88c43cc288a7465088a6cce28884d1358841c209883f66f98838d82e881c5e53880276f387efccc487e16d0287df9d5c87ba752c8784c1f387821beb8768227d8760a5eb8747bfcf8735ee0b8735db048720068686e432af86ab013f86a62c97865bf41a86037a158602efd285fcd95785e732f085e381c785c4e9c785c0cd9c859685ff8552795a8549bc8384da1a3d84d6407f84d42e6184cc849884a6db41844b30dc8448b91f842dbc0983f9529583e5254983c9c92183c9c378839d17e2838888308372400f83580107833afc2f83250c358320f860830fa4f782fa506682dde11482d7459582cdbed782c1ca7482b93bf08298c61e828d9f388282110c82618dbb8234fc2c82332d3282178b26820f35018200c3df81fd7fe881f8219381f1233a81efd51e81e7c67581e339bd81de918381d9209981d8233a81b6a82e81a4f04f819da9678175a047816a012881679143815bea618146f9ea812eeafc810eddee81045f508101e4fc80f600ce80f3219b80f0833480d5e6e380d06c6e80ba77d780b6b68880af326380a38158809c1bd78097d8188091b78c8077eb49806f32ad8058f8198057b82c8056c1a38055db2a8050ccf58030b92480297cc280238a8c8022b6ad80172f197fee58af7fb5a5ef7fa7fd157f4c85227f2b49d27f19bf3b7f0d540a7f02c93c7efdbf9e7eef28577ed58a0a7ed190697ece69cf7e7f168e7e6121de7e5ee7207e2514807df4ec4c7deb8b1e7ddf55857dc700917dc336347da598097d9d8a677d99ea1d7d818e757d4f693c7d4ea3777d47c12d7d250ff17d19fa9f7d0afbc77cfdc7b97cedb5917cd0b2017ccadaaa7cc815307cc3c7ad7cb6e0f47ca3bd9c7c98de4a7c75d5a57c74c6c67c47be3f7c1b2cb07c17062d7c0482b37bf372e97bdc66217ba2aecf7b9fe83e7b9869ea7b87320f7b697b9d7b61b6927b55670b7b37c9f27b084cb47affa73f7ad7cac57ab985437ab2f27b7aab39367aa20ec97a9952107a97df377a8153417a550ced7a44444d7a42caf37a4186d27a3bcfcf7a20e2627a1c05777a1292dc7a07390479ef8a2f79ddb8da79dc6bfd79d7ebb179b9a9f379ab5a22799c43a1799a760e7995a23c79708e687943fcd97919682878f5cadc78dcd56778d9331e78d7530f78d66c6078b0d3ba78ad8a2278a9dad178923579786cfc87786180797854b1b07854ac457851e9d978406af878144999781132607803d09e77d20e9a77af786c7790ddf6778daaef774bdd867711643176f477e076f0cb1276ebaa1d76d9ce7876b0b8c976a6ce2e76a20d3b768a20e576881cac765fd98776508647764f3de3763ca7a7761b921575fc8a7875f778dd75c3596f75b8041e75af7a9b75ab526e75a88abb757beb9b75764c3275742911757124b6756f8a5c75493f2e753dc49a751f979c7509c6e17504efad74e5d7c374e139c374cfc54b74c1627474bad80f74a82f43749801eb749476c87493490e7461288f7443952f742f28fb7426512174216039741eddad740a4c3c7400abc073fc021273e9e21273e004a373a28cef735dad8e734f902c7348715373392670732db5a4730cea05730a947a72ecd13472e8f20272ce33fd72c1698272b34b3172982303728b025a7282d79972760535725cf5df7241831e720ea7ec7201633271fdfc1771d3123571c288d1719c4f45718e7a19717fcd74717485e471722e19716812f871612a9f715c2f59715476e071533be5714ea4c2714c6d8a7122d8697121c43c711d5907710e807e710b160b710108d870ffdf3770d973fd70cf504d70bdc20e709de06b7099285c708ade07707b3b6f7070dc2d7054c4b1705398d07050fc4f704305bc7041ae007000c9786fd607966fd24eaf6fce57e76fa3efba6fa1d76a6f404a876f23d3596f15c06c6ef914426ef84e7d6eeaffae6ee562976ed123316eb8d1086e9b76e06e9b125b6e613c796e53e0696e531aa46e4da7ab6e2422fc6e1127c16e0f34da6de99e2b6ddfb80a6dd9fa426dd7c9396da62a946da146156d9ad71d6d74b4866d6363146d509ce76d4c59d56d380e766d145e8e6cde09f16cdca02a6cc796716cb9e0176ca725fc6c8d4e886c84d6416c7fbf926c4bb9cf6c4a4c456c464a9e6c43b9586c21e9a96bfeb7f36bf413a46bd8792a6bcf8c946bcc77376bcc43bf6bcb49106bbf6fd56bbc3de26ba685f66b8692706b59841a6b2fc9b06b170a096acf41326ab580d16a9016886a86806d6a3440926a1e6abc6a1de6f869f89b4069f817bb69e14c9469b5b9a069a660a3698723f5697d06d3697842b6697231386964ad2d694b8d3669458d576925b6f868edd9de68e1858c68deeff468c4131068a8167e68a5679c687f37e16878d60d6877fae368600c156845ae436838b01b682734e568005ee967e1abd967de50fa67a588846790748c678f9936678debd467837c1b676a856f676a04516753047967442ef26716cdbe670cc5d966eb40b366ea3d7b66e7067566dabf1966d2a77166a9936a66a4dc9166942c65668e71db66783d896675f63a666eabec665a4029664b8209664a9c6c66421a5d663f5f99661ef07a660a0b6365f9057d65d309b0658a04bf65500ceb653ee14565381e056537a2986508cb1b64e1554564bdd0f664b6b75764ad56e564913f67648248106459ecc664475b73641dee3464176f516414905763c7a2fb63c5e0af63a56cc9638f92f26382347b636e78ee633fc17d633ee1996337c5816308259562f84fc862da0be562d81d6f62d4d1b762b6385b62b2b14062b17a986289a6cc6267f22c625e6a96625a06ec62531bef623222b36231ce986205800561fd43d661f2ed8a61cce4cc61aadc6c61aa747e61a7e94861a32481619b83ee618b922e6183f09c61670dcb61580ffd61438120613f7769611d2179610ef3fb610540a560f2f65d60c0bb1c60b595d360a6c84b609c4cc9609a4e4860998e0e608318a7607ace376065f23a604cddeb6040bdc5602037815ff3a5f25fed90065fe994aa5fd59a5e5fa01b715f9a98705f8302e35f382acf5f2888d35f19e1e35f1285c55f10dd745f0cc5705f067b4c5ef8e5bf5ee99b8d5ec2e2005ec28cf35eafa5835e96fc835e8c7d415e8323cf5e5298d85e3c13505e36a7e65e2db30c5e296a985e26c2915e1bc6865dd755505dc05cea5dbbcf765db912335db84e415da7517a5d9bb0ba5d9205495d8e3ae55d88020f5d8436bf5d82ad435d81a47e5d6e10435d5bea7a5d5904ea5d5325295d4a8df65d2ec7275d2d4bd35d1834a55d1639515ce9402c5cb9b12a5c8ef30a5c78a20b5c3bc0aa5c0f08a75bf7d5fb5bf1f0b65bd36e325bc834c55b98b88d5b917add5b8f3d8e5b8670245b772e4e5b6886145b5c74dc5b5451df5b3b06345b3770855b3294215b28634d5b27c6015b27a2a95b18a71c5af438115af37c685ae83b1a5ad99ba75ac6ead95ab7ae8b5a8efef05a889afa5a76aee55a4554805a20d30c5a1c1ec15a18c2f159e3672159d78aa559c2e36459761fd5596ca307595d1c4f5946c535593c7fbc592acdc8592366e3590aea7e58de842258d1893f58be510558bd5a7c58b78e96587973e358603d54585a56bb580c20cd57a72674579eaac4578c6b8e57853c6e576e84f45757b9db574807e35733afc5572d57d95720561857132a2e56ea826856e1c90b56b2c498569f8391568e7bec568b004b563c95325636b638562b0592560709dd55eb61c755e5cc7255d7c0d055cad53755a37c4b5577ea005574c5fe55475e12552bdf8154f9adab54dc6e7e54d9f7c354d9eee254b9449b54b35cfa54a5c3a65486aba854693a205468af2e5442742e5403b1f253e250e253b5f1c5539195ec53909ab5537373d6535e7e19532b938852f8f0e552e9226f52e36e0452dc595d52b03a8752997426527fb58e5254c856524c7e3352494f9e5243ee96522593045225375651ea3d8951dccd5d51c9e28751a23122519d50f8516e1eef5165183551531b4d514dacda513507c4512d0da05124aeae5123faed50ffa35650f81d1f50ee51df50deea0750d64a6150c3d350509f8c62509741c15047a0dd5041310a5038bbf04fd69b4a4fc704204fa260e44f960e724f593ff64f4d6b804f29a2f14f1e1bdd4f18f91f4efceccb4ed482824ed30c104ed05b3c4ec836a84ebaa7a14eb60ba74ea67a814e8dfa134e83d2fd4e7b1d424e635c304e58267a4e2b94eb4e29f2484e085b024df9d5f74df444964dbe28574dbb1bdb4d53a1714d509fba4d35e4284d329e5c4d2b8fda4d14953e4cf99f3e4cf1b3bf4cdb66874cc988754cc7c1684c87f9124c7bf4974c6bc29e4c629aeb4c58cc1a4c00e9df4bf81ad04bde12d44bce6ee34bcd203a4bc20cc44bb629054bab57554ba249944b968d724b7382de4b6a9a9c4b5d59754b4f8adb4b24b0b44b1ab5374b19e40a4b0977054b02e81c4af6ba274af19b334abb877a4abb07564a92ed8d4a90759c4a7b3a2f4a75d7664a70a1154a708ee74a67fc0b4a43817a4a41f1c64a2de85c4a250fc149e0ae0a49d72e2749c2c83249b8237949af94b049af2f7c49aa9c98496909144961ecd449613efa495a3a94492ee24448e44d0c48c5f24148bf36c848bb5d8a48b3171248b1ee4748981e3d4892e3884891e06b4885d05f4885c757486b1ca94849bd0c482527e94809b20f47fd8c6847ec14f647dd208047ce850247bf836747ab618c47a6e360479b064f478f16304771259447617079474d2751473e8a5047139aec46cf9dec46b7472346b59dc246a7f378469d77994693b7db468399e84675cdb34672ff30464f6eac4612e52645e5272c45de660f45bc4fcd45b0f02645aa3ad345a28cc1459ab7fe459795364590ff36456db14d456a317d453734a94516c66144ec02c644cff7cb44cb6f9f44affb44448604634464c20e444b5422443de3f543fe8f0143e0d08a43d8d1aa43c09aab43b90e04438e8ace438bcbf543761050431406ed430a430e42fcc65342e7755e42dd4da542d2249a42aa288842a4ef11429ba24d4286275d4277ad87427547ab426c843f425ef9a74257927a4233b48a42065db841d8ca1141b375e941aaceb841978177417fa76b4175ad78416eb18941577d9b41491be94145315e4131b595412f29964125fa4a410a4cba40e539cb40d3f11840c9025040c7feb040afa1514079f2bb403852f34037a5194031582a40274269401894363ffdfa753fe6e7663fd565d23f9eb4863f931f1a3f9271403f61f8d83f3d5f113f3195e23f24c4353f1925593f058ece3ef08c9e3ec7ebab3ea81dba3e8f428b3e716c6e3e4090783e1bb21e3e1106d63e02c69b3def208f3de475473dcf5f683dcc38953da486393d9d780f3d89c0673d6aaf5d3d6712183d529fc03d4371d03d40cea23d3462003cff52603cfd11ed3cfab7733cf518c13cc5e90c3cc37e293cb2b45c3c9027303c86d9e83c77fa0b3c4f75a33c3adce93c3a20a23c2a3d9d3c1ff8093c1708de3bf612603bed2c803bd173623bb220713ba017a93b94ecc93b538aaf3b47f8a73adc39e43ad89feb3ac5d7e23a9e5f7e3a8bac753a61e8c93a5986633a56a22f3a53ab9b3a1edb733a0f9c0939ec4e5239eb3e2339d8cdfe39cda6a439b913f839b35d15399657983986cb863986bb43397173d63958321439550c9239522c4a39508e66390e293c390d612438fb9de638e8bc7138e197ad38ce43dc38bff38238be8e1f38afd8b938ab5a8d389c309638706fba384e376e3844f0b93843de2b3823aea337f21c0d378f21ac376f274b374dc8e9373229d536b9cba236b931b136af205a369a9310367774a136751aa53659d7883659b7ef3652f252363e30ea3626f5c33625a25a361ee71a361e57f13614456c36136cd6360bdab4360a087235e6807c35d7490335d3984135d028c935cfe6cc357d2b7f357cf943356f0b6e35683e0735391120351812623505613734fb9aae34ef145f34e70b5734d4bc8034a48c383472c4123463c510345653b4341d96503416942534117b9a3401297733ff516633f2b16d33ee9d0333a824e9339fa3933388e9143382067a337e442e3371604c33665e27334d35e53312e7c933035e9832f168ea32c54eb632c51ac532bee12432576f4232453248322ace2931fbc07931fb8d5e31dcb8ae319ef8283198c5b93195a35c3184c3163183edfa3181c97f315402153144826d310e893e30ec28a430d64c4130b0c1c530a4f79830a4d98230a01b4a30802bed305c4a8130526a45302564c62fe3700a2fce58272fbe52b42fb40f842fb3f4062faea0bc2fae8af22f68f0b72f6122812f53faf62f4f7bd32ef722982edb378d2ed906b62eb65c4b2e8266452e67524a2e5f48412e47e8fd2e3e59a92e3ce9cd2e1d05ff2e068b922deb58c92db652652d88d9912d75bfed2d5a94c02d3af8e82d35a0012d20a3e42d19a8c02d17e9bc2d0a7a6f2d0a23192cdda56f2ccdb7822cb4ea2d2cad5e582c974d142c95a37c2c8974b02c7ec9682c7a53262c696d202c05da772bccd6ec2bc61ec72bb5c5f22baf783e2b94eb5b2b8279042b5416a42b0994cd2afd51ac2af2228a2add452b2ad41f672a9d2b982a6dfe872a2d51112a2c8b4c2a1b9b992a18098129b4bd5b299bc713299a874a29882bcc294e994f2938ccb22932a3ea292127862918f00b291107c4290d59dc28f6933a28ed8d0928b7f35028996614289398d9288d538c28873edb288096a428560252283f313f2839081c2837cc6528211fa727e949fc27d9ad9427c9013227c8922027c140ba27bf3f0b27bd60a527aa4a8827a1a166277ff69e277f91f8277bebce27750fd72732f4c2272ecf8127235e47272019b2271c5f9726f07ab126efce0826ea6bd626de324c26c741f326bddd94265f591326472f112632c7842620e596261b95f02615826f25d7d7ef25babd3c25aa709b2563a4bd253990e0252801192500d33424df64c824ac2c1824814d0d246bc7a72464bd3e245eb3a9244ca23a23c296dd238663b42369b9542361d326235cd1202331f8452322205322fed58622e6147d22e12fdb22d560b222d2cd1222c6ea3c22c4b15b22bc3ef4229c84e62252d6df2251a14922378f11220e0f3e220a802f21e192cd21c7605421ba703821b7213221aeb83c218f5485218b39292151989b213c5ef4210282b120feb71620f6dbb220e952d720e7c0a920e05b1620da957520c4edca20c2c9e120bcc148209bf76b206a5e7720508f2e203fbaea203bb133203523be2001bf321fba791b1f8d6bdd1f7dd2c71f7dcba01f62b5021f2780831f10377f1efd72971efb92ed1eddd95a1ec194c21ea2ac3f1e9e19931e5e95331e2c8c971e1c60e91e1070511df8aee31dd65aef1dd555741dcb71141db9615a1db881701dad1a231d8befe11d57d5ae1d4a98a31d3180a51d30219b1d1ba7d81ceb333b1cdeb14d1cd832811cd674311cd31bd91ca68a4a1c2a82201bdca9291bcb519b1baf0b061b9ec00c1b6f3c521b43e67e1b1425961b09d7571afe38ce1ad817461ac592801ac1146a1a87a1de1a760d171a45ae0e19f136b119e1776b19c9227019838893197b58b019766b46195da76719524532193d7ca3193c4392193aeca719293cfe1925b3a319141c00190576c218e7e45418a1af6c18840925183d3ce01831ca5018232dc718227fed181714bd180539b717fb730417f0da1717ea832e17e25ed017d3a17317b8c57a17b8790817acdeda179d6e94176c27a717630ecc174ba63e1748bfee17367d3d170439ba16cd176016b409381682b3621661f91216569af4165649f0162f5602160f63f815c2a13015bcd7c915bad4de1599efc0158f49cb158a22291571355d15531396152a170214e0958c14de46be14cd1ba5147e2262147bef1a1479a038146fd302146cadec14696b1f146112ee14561d42142d8aea1400f95b13d24cb813ba238813b5e09d136ed57a134b8e391334e42f132999071324658812c1bc6212ba4474128fb056128a061c12898c75127cb31f127b504d1267ec94125b89de1252e72b12525deb124be03a1245a271121f4eab1219a167121605da11f05eb611e4d24311dffac311bf3d1a11bdd1b411b8c52311a06e98119b1fe611972eda11775dad116fe9d911589e8c114f554a113f933a111db33c10e6296110b52e4110601c50101491e1100128500fdc6de40fad475d0f871d7f0f85aa590f78da0e0f78acb50f5a8bf00f5715690f4ecbfa0f4cd52c0f3b6b310f37eec10f356d110f0703120eeb653c0ee271480edae9d90ed3e6640ece8a6e0ec932ca0ea359bc0e65de920e5ff5790e3a311a0e224ce00e1e39810e1d5f3e0e0852eb0dfbf0880dfb717d0dab7faf0d9f21f60d7f16140d699a5f0d68b8df0d262c120d172fb00d08a9e40cfe1f560cd18dc70ccba46e0cb419340caecc150ca664c90ca62ffe0ca5875f0c823a860c6cd20c0c4cd9840c485dab0c44dd8b0c3c231a0c2644020c2392870be35b690bc797b50b729d9e0b58f0f70b40fb840b40de6b0b3fd13e0b2c5f680b1c3c2a0b12f6af0b0b9ae10b0a91310acf8f0b0aac57e10aa7d5ef0a86503e0a70d2dc0a6b1d0d0a6226370a621e940a52ee110a39142d0a25e73f09f9f8df09f9502e09eba2d809dc7d7909da595f09d6d1320999c859099798ff0979784f0960b5b50915816208e831a4088571f90867d4e00866665f085fd5e408253703081de88e080fac7507e3e97e07d7faf007d3d87507c7bb5a07c007c407baf1e407ba93cf07aff2b507af57170786ef3707511965071c1be9071aafe906e973e206e91bd006ddd63f06c004a706ba35790684d74f06839ed806769224065facb90647b28f063b1986062348e006213d1c061872ee05e1ab0805d0d15e05b724e005b37503059c38da059b425105948af50571865e0570bbf20563ce8e054ce5990537a6c9052fd1ca052aaddc0519f1db050b153a04f9167b04f11aba04e836b604e2c00d04d2d2b904cc84ec04c47c6f04be9ab504b0608204aa16190483cef3047e984a047b4226046dbd13045cb5a7040b1c6603fc923103f70a7b03c623b7038fc6d7038e03a203814b69037ce5d303777cf703575e5803505444034b866c03484c3203442ad6033f6a2603245261031951fd0308cade02ecc06e02df924b02ddd8fa02ce745402c75e4202bd935f02bd3c5002af0d0e029b4d7c028ae8b302842785028164200263b98e024c24570243d1ab02222a690217401c01fb39be01f16d6201da980301c1380a01b7d6b70187c05f0183ab7b017e53f70172d1c90153bbce014721f50123ac5600dcf3f300d3774800cc3b7e00b9a2cc00af4c9800a6e5b9009d7ba6008fecbf0084fd04007689b900616dce00590e8c0007574f
  | 7 => 0xffffac69fffdf39bfff6131dffa68eb4ff9a378aff71fa3eff5104aaff2ddac7ff07e932fefee5befedce30bfeca5546feb163d6fead5a12feabd0d1fe989d4ffe80c883fe5a7e0afda029b4fd76732afd7478b3fd0d06dbfd001e71fcfaf5dbfc7fffe4fc781ecffc5fe988fbacc54efb989119fb71da5bfb6be1e3fb32620efaf35d40fae8a1e5fac6ae0afabfbdc1fa41784ffa2060ebf9d50b65f902903ff8f45ed9f8c0be30f8bb449bf886d23af85df5d9f85d5c66f83933dcf7faa38ef7c97ba8f7a67051f78b875df74dab46f74b7396f70553b7f6f703d2f67e72e6f6785b87f673b645f64bc9f8f6359a83f6118c73f60bb9c8f5f35559f5e1d4b1f5d5b736f5cc8ae7f587729bf5455ebef51ff3def51a60c9f501e36ef4752945f4419deef43fa45cf4333411f408e423f3d5d526f3d51e15f3adec98f3a88c86f38b8c46f3507fc5f34421c1f330a14df327ad3ef325fc94f2f893e7f2c65154f2827965f22e7cc3f1ed6e7bf1a9576ff15b328df154381bf1418369f10fdbdff1042396f1020b1cf0a0f1ecf078ce63f0715e3cf0671d30f0669493effd14fbefc6fb15ef2da62aef21c73cef16750bef0e7245ef03dc7cef01149beee1e0b6eed446c2ee90673eee24cff1edf83e62eddc8660edcffb9ced8b20d2ed3a6c3eed287556ed1b1ca4ec733799ec58ced9ebdf2731eba530b8eb96a88beb703227eb1c86f2eafce5e9eaeff563eae38693eab9d8c9eab6f504eab37ef4eaac3b45ea8b29d7ea07076ce9f3d3eae9a62c0ee981974de9729673e961d393e900f835e8635911e7df4589e7d75ecee7d3556ae7cbbfaee7b564cee7ac8bc9e796321ae77ef8f5e76cda62e760e7e5e73f80a8e73a11b0e71030f5e6f8eff7e6c2e975e69767ebe63523abe5e4d864e5c79f96e5b846d5e58de221e5545fd6e54e7ee9e549b48ee5304200e4e61e19e4cddccae4979391e47ff6eee471dd37e3baa076e381a017e36c3988e3589230e3547ad1e3513029e328e793e2e13bb0e2b986e5e242e0a7e21ea8a0e214530ce209ed14e209ac83e202b15fe1a1c5d3e14e8bf4e140736ee13a846ce12567b0e113e1dfe0ec0acde0e899a2e0de4d82e0ce6db4e0759764e0557413e04ed2dfdfdb2b29dfa91d72df4837f9df092333dede984dded61722debf896dde92f7dede82f1e8de565d1dde126553ddf33418dd9b68bcdd7c34d7dd765c2bdd3b0a5ddd118803dd01e80bdc929283dc32f3e0dbf65fabdbe2a823dbd03435dbb61694dba6e633db898505db2393a5da9c69e1da580636da2f7d5dda2b05d6d9f64447d9de8cf2d9c9b2b8d9a2e885d9900d70d98b6b88d98a4984d95ed9f9d9514925d8f633a3d8805633d75da2f1d710e5f3d6fe0adcd6f35f94d6aff2c6d6914d9cd658d703d64e2bbbd6215445d5f9cf4ad480c1a7d4543018d4529af6d450e2d1d42b1b4ed409bba8d3d8de48d3ce300ad3cb2b5ad3b9aa63d30a5557d2d0f4a7d2d0080fd2bc726ad29622c2d295b5d3d2945dcbd29203c0d24efab2d229850cd1f081fad1da4ac6d1bf7cd0d152c878d1395b5ed137d73ed115e68ad0ed6b13d0e918bcd0d01b87d0c14190d0b3d1a8d0ad949fd05e53ccd03f432bcff2ca2ccfc7bf10cfae3600cf990835cf8ebeb1cef9ee72ceda4f1eced99e49ceb07bf3ce83ea64ce528059ce25eecacdf24245cdee813ecdd56dd1cdd0ecf3cdc0de8bcdbbcb13cd9806cbcd8bbb52cd79df3bcd6523afcd64e31ecd5de7facd2d4bffcd1a56e7cced6852ccdbc21eccd4ab62cc839214cc660548cc478d64cbcb1701cbacf5e1cb638c7acb3661c4cb073ae7ca901082ca506ab5ca275931ca23d926c95ba89ec931cbb4c8d192c6c8696c08c86406d9c84f6b7fc84422d6c7f92e1ac7e66bdec7bec5c4c77035a7c74e9577c7021ccec6f099ddc67c632ec6366455c5fe4f6dc5ebab8cc5966301c5521f19c4f12f28c4eb440bc439813fc40bc991c40a7c81c39dee7fc3715cf0c36ac18bc34f80c1c341409fc3100874c2fbf824c2ee8439c2e931cbc2971619c281f51bc2594f86c1f1e240c19106e2c12a253cc0fd93adc0fa3c1ac0c9f1eac09e6496c08de041c083fa24c0781bfdc06a2f56c0614eb2bffeb855bfdec64bbfdbf842bfcb92c9bfaf66b3bf9393a0bf56dfc3bf44fb52bf41b1d1bf2919fcbeb03308bea17c65be9c7df8be9bbc84be36a3a6bdf1595dbdceec09bdbe85f9bd3370b6bd1e3e85bd1ab36bbce2b23bbcc042ebbcbbfd29bca99347bc79d4bbbc3c0803bc16c068bbe9c9eabbbd385bbb801241bb646582bb5e37d1ba854179ba621796ba3dbcefba283c6bba23075cb9cbab95b9c83ec0b95cd573b92c238eb92bf9c5b8d46683b8c1b28fb8be2d47b848c2f4b81a1034b6f41b71b6cccde8b69c2be9b69ada2eb6035450b5f5a655b5f53762b5b57497b5549dbab51040beb506156db4f12084b4adaa59b487e36eb450ddffb436cd0eb4295fa6b4247837b3d8f628b3776d0eb35bb411b2fdb877b2bcb19fb2919eafb276d7c9b2457032b2399086b2349df0b20bb111b18fa45fb0f96d7bb09cd2dfb089c342b050973ab045678aaffd7d2faff58ab5afb1e1faafa96614afa033b1af97e7ceaf8a322faf41a2dbaf15114caf0a11f5aefba2d3aeeed6cdaecc2e4baea08fdbae815d5bae5bea0dae54cbccae49bad4aded5d66add68274ad0fe3a8ac705481ac6aafcfac43d98aac31c433ac2d2de8ac009c59ab9af1faab9846dcab6e606bab5f467dab578a9dab2e38f8aab5938baab0c5b3aa80e93daa578c7caa51ffb5aa3672b5aa1b24e5a97c7f63a970be64a9274e36a90de4eaa8f38da0a869763da853a52ea849269da82f30f6a7dfbc5fa774b4a2a771f703a723bf56a71f76dfa6bc5321a660984ea5e07814a5d55d5aa5b6e20ea59124d3a53b443ba539185fa4ebf0faa4cb476ca4873060a43b49b5a4390b7ea3b255e0a39615dca385c451a3138258a2e9a19da2d28c0aa1c24177a1bc3358a146b433a0950208a07202d7a02b37f49fa20f2b9f5d0a009f3b49579f2ad9189ee2fc079eca5ab99e9ed4719e759f589e19ff879dedc3b49ddb6f399db8b7f29daf656d9d92b9409d74cbae9d4091ca9d363b609cef1fed9c763a299c5f3e919c5e680d9c4ca62c9c31d67e9bfbaabb9bba0ab89bb6199a9b76a14d9b5676e29b4fcaa49b4e5deb9b262a699abf74139a9af07a9a80f6909a7204319a08b48c9a072b7299b5d0069904fd6f98961c8a98698afb97eaeefc97a8f4bc978fb2d597735d2d973d4adc972a9c7a971f6f9796e4ef4196db262f96981703968f2d289672b34d9658cbed964621be963fbb689610ca2695d870e595b6fae595765b8094fc81919446746593ecdaf9936bec7d932c957992c6b8a49274ee63924fa78f923247ab92279c639220187291f5d93991d8492291c947aa91c89509919151299150a5609134360e912d9a8f912413d191181f6e90ef1b1890d8660690c8406f906de0209058170f905718d99047783490462a189034e67d8fb23f5b8f6262f88f5ab44a8f46d82e8f2c3bdd8f10ccd18ef9d6528ece40438ebd2f1f8e6d84138dc9f2a28d819ecc8d7014358d5fc4a08d2bdf048d24bec98d204c538cba90c78cb776d88c98852d8c8705478c7b187a8c2098c48bd7e36f8b7b64eb8acc2a9f8aaea8758a93f2bd8a6d5b278a49c7e38a32bb1b8a09749c89f63d3889eebee489abbc05898e1eec89395ddb88942a0288725a71885d8dfe880ffeed87f0cb0887ba752c87154153870728b48703df1c86e88a7386c3518186ab06aa86ab013f8696bff2865a259885e732f08567b92b8530237284f8623584e075df84a6db4184a592dd8471e70f8419ae6983fedfb583ca7e0b83c5df568317b76e827ca61b8260a13681f8e1e981b4028881a5e526818f7b6a812488f78109a02b81045f5080d92c9380b34ad98097d81880639bcb805f2b778057b82c805451117fbe67f27fb77f997f7819367f616b057ec731277e9802fa7e6121de7dcb52e87dbbee057d4154a87cf1cbda7ca3fca57c6589d47c3ff3257bdc66217bb9b80e7bb836f37ba2aecf7b6ab3887b55670b7b3732487b32f5247b1deb6b7ab033327aa20ec97a9a0e527a783ea37a75eea07a550ced7a2ece247a22cc317a2298b97a1c057779b9a9f3799a760e79861eaa7976d19e7914761a78f5423578e66b8278dcd56778b0d3ba784e6cb5780b9fe177ce97b077a1e230777c0bf27737da8676fbbc9676d58cdb76cf2b0776ce4fdd76b6610f76a1115775fbdd7e75f778dd75e440ce75c0da6975a88abb756f8a5c753114137513e34a750356e274ffe86474ea815f74ca568374c500e674986f57744f5a7773a661e5731425f072e7946172d89d0a72ce33fd7274432e726dc44b7229002471cf16fd714ea4c2712e72697129f8ca70e9b166708877ad7070dc2d705398d07000c9786fe1e7286fcba8546fbd62c56f99d61a6f8f4b796f7376736f0beacd6efd1d456ebc47346e6a505b6df0ed6a6d67326e6d631a6a6ced517d6ca8edd26c92684a6c8cfce06c7fbf926c16b1e46c0f672d6bf205b46bd9023d6bcc77376bb23f746b851c216b79a4596b6e899f6b6c8e4b6b27435e6a4845b069ef0d8769e9fc0569915b2e697eb847694b8d366949d162691d3fd368a6595d689ba97a686f17eb68005ee9679d1a2f6792d4b6678122c26779bbdd67613f786734d91c6727de3966cfc8dd666eabec66421a5d65fd7b6e65c9781365c4d9ee659ce684658a04bf65697f286540d76264e6ea9a64e15545648248106441b6c1642e15ca64176f5163dd143763723b78633e20006332c3786309b1f4628b5ccd622b0ff061e7eae66181e882614f45df613f77696139c2fe6114b4e360efc920607be7fe60332257602037815ff3a5f25fa401d45f83629a5f7b03a85f6f86845f55f8505f4e72195f353f015ec28cf35e9df5d75e9786045e296a985e1d591a5df8b5de5db912335d8436bf5d5341c55d29610a5d26b0365d1e8ba25d13de5a5d10fc9b5cfccf7b5cda27f75c8047425c5eaffc5c502af15c1170d55ba9f66b5ba6f4b45b6aea385b1fdd6f5aaf21145a4e6fca5a2375345a0c7dff5a01ac4f59c0ef9659703904594e3c56593c7fbc5911dc7459115c50590fac0858de842258be510558bd5a7c58974be358395049582d832158191d2c5800f19257bf5e0e57b793f457937b605785373e572fe78a57096c0c5708434156ee7337565a673855f15b4955c77a8e55a37c4b556193b754ea0cd554dc6e7e54d9eee254cc22ad54373aa553edea3053c08677538d89a352dc595d52bb170852a06306527199235254e3fb52192c105216efa551e220ef51cc654a51c9e287519d50f851609808512879945124aeae51007d8250f81d1f50ce028150cb9ca550c2d939505cb2b24fc506834f9b86584f857e904f744c814ed047b54ea0294c4e8dfa134e7d97634e6ee9304e29f2484df509804de8c63a4d84be6f4d5be3c84d46e1984cc7c1684c96e5724c7207184c675bd04c629aeb4c591b954c4575894c3aca414be015614bc104574bbd67124bb629054b97239c4b7382de4b510c6d4b4f8adb4b19e40a4b10f52c4afb07cb4af19b334ace4f054aa5ca9d4a969fc74a9131e34a90759c4a74b0314a6d5dd84a67fc0b4a4c675a49f66ca349c2c832491c2cdc48b83dc348acf7294894016f485489224823fb9e47dd103d47ae870e47ab618c47a6e3604763b61e4751f2e0473f116b4716487c46c6c4b4469b45b3469a33254675cdb345e2e54445d099da45887ecf4510209c450f86ab4505755444f0e80a44cb6f9f44b00ce9447d4abd446d9aaa44605d6c443cd576442d9dfd4429ed3b44263bc6438f661a42eeb1fb4255a6604249066741fe79e341d8ca1141d85b7441d4992841bcb321411ba3b0408123234037a5193ff54d223f9ad7673f9271403f8e5d063f64de383f63e7af3ed680e73e7bb9c03e1c31763dbf45b13daa4ff03da5d0cd3d2f5bb03d0cb1453cd8bb3f3c94aea33c41adc33c389c1f3bdf2e8b3b914de23b03b3523aebf8763adfc9aa3ad51e623a63305c3a1c73c13a0c1aec39eb405539d8cdfe39cda6a439955ead392872cb390d612438c453813871f09338682d4b380b125537f21c0d37de80c6378f21ac37777c80376f45053763aed63710a2f036efbb0e36b931b13689a3da36751aa53630028e3626f5c3361ee71a361795b43613fdd83613b59f35f7f66035cfe6cc35cb64d13585247b3581c1ea35766eac355042463540c0d03534874634ede6c234e5025334ceb2dd33f9696033e5108933ccd7d1338fe5da3357282e3335b9c232b508a3329bbed231dcb8ae3178754d312bb5ac311d3f36311293ee31037c8430f2d9e030dcc78a30a92bd930a3c72b30646438305e48ab3010c53230050d362fe5a97f2fbe52b42f550c102f30ea6f2f191edb2ea6e4282e960fe42e58142c2e3e59a92e0270cc2db909fc2d9925d02d668c792d17e9bc2cf46e8d2c9782e42c2cafe92c21c60e2ba518fc2b71fcd22b4188352b2970d32afcdf442ad831fc2a32fe2329c5914c29653d1f292e6c40291be77a2917696427d9dd8d27ccc040277f91f8275bcbbc2700b40626ea6bd62678d4e7265b8eb126472f11264537fd2638b3ca25c27ca125b963c6259f14e8258cd23724ac9eea247fca05246d805f2465b8f22418f62a23f044ba23c78a5723806bfc23349bb82322205322c302e6227cec7a22672bf221a2e8bb218b3929217aba822176572c2118115c20feb71620e05b1620d3081920d1a547209bf76b2059833d1ff6c3921ff174e01fcdb2a71fb684df1fa5aa441f4bac201f3c7e5b1e6ae6db1e577d4a1e039c571dcf01af1da520f41da32a261cbc338c1cb64a731c9086141c78a1da1bdca9291bd56b0e1bbf0dd91b7c810c1b6d84aa1b5efede1b5474501b43e67e1b422c851b3775501b27e2c11ac592801aa32e7e1a9eb2a51a79e7811a39b0631a205ea719af45f11997507e199733651982b462195da76718ed4f0218dca53818b8738e18a9430b18a4a17e184fa5281841f7d21666016f161146de1610e8c915342b39152a1702151659a11484e32914799dda1470bc8b142726581412c0f113f28dd413f1974b13ba2388138dfbc313616a34134f6b75133e8bb0133915071322d9e612d1972012ba447412b30aa1126171601252e72b124d5f751245a27111d33acd11b8c52311a6a93e11a1db6611a06e98117aa75b114f554a1124c94e111db33c1113914a10aa217110a27951109a26a5106de082106d951610518eb81010ab4d0fde15590fd4a8f10fc926c30faa10c80ee641b90eb7c2c80e26c1870e1e39810db22a080da759a90cfe1f560cedc7020ce31bba0cd18dc70c6e45120c58eb7d0c2c59ee0c2c15470bf67eb30bed84f90b9bcd3c0b4e559b0a7ccd1b0a7154510a649be40a6226370a42be1909eee61809c236e209bcf25e09904992095e2f1709576dca09384029092c7f2a08dfe8b908b3572a0897d6b8084d8eed081d0883081ad51f07ebbcaf07e3d94807d3d87507c7bb5a07979e830742849e07231b1006ea65d406d3462d06ba357906b867160683c7aa06839ed8064e20d905de6aff059c38da04f7050104d65f3404a9cda504a549a50486803c03798dc2035a3fea02fb555f02d3c0dc02a72f4d0294488f0267b700022ddae8022c2a25022567b601fbbe5501c1380a01bd2e0701aa0a82019b5ede0187c05f017e023d01114a8200e28c860066afb10040fd5f0022a4b1000d5cb1
  | 8 => 0xf902903ff85d5c66f6359a83f60bb9c8f10fdbdfeaac3b45ea07076ce5545fd6e549b48edfa91d72d0ed6b13ceda4f1eccdbc21ec40bc991be9bbc84b436cd0eb2919eafac705481ac31c433aab5938ba97c7f63a5e07814a53b443ba1c241779db8b7f29bb6199a9b76a14d9904fd6f978fb2d59610ca268f5ab44a8cb776d8880ffeed87f0cb08870728b483fedfb583c5df567ec731277a22cc3177a1e23074c500e674986f5772d89d0a726dc44b6792d4b66734d91c6332c378602037815ff3a5f25c8047425a0c7dff5970390458be510554cc22ad4e8dfa134823fb9e4763b61e450f86ab44cb6f9f447d4abd3c94aea33540c0d03178754d2f550c102ad831fc2a32fe23209bf76b1fa5aa440fde15590da759a90bf67eb3022c2a25017e023d
  | 9 => 0xf902903f
  | _ => 0
def PT_I : ℕ → ℕ
  | 2 => 0x932100000c30300000d20300000123000001421200000e30200000620300002e32100000121000003f203000011331000044202000034331
  | 3 => 0xb720300004634100003f32100004a22300003433200001132000002b3300000283400000fa72100009220400010b20300002034300001b34000007332000001233200013923200003123200000d22300000c23100000b2310000bd7310000993400000a721400001a2230000c72030000d92020001b233000009320400005a2200000c52400000b93320000a92030000f5213000076332000025220000007330000080231000059331000029304000182332000137a3000005c32300015733000013633000008822100000b2320000992310000072100000f520400004a22100003922300011c33100003f23000000521300009121300001b21000012123100010c34200010233200008d2030000392210000922030000eb3420000033420000082400001bf2400000faa320000332130000d63310000bdb310000cc3420000bd3310000612100000bc3410000db3130000b133100014d2400000b03030000d92140000c823100014d2300000b521400010f20300016c30200015b2130000803210000202140000683410000d321400007324100005c33000005e33200015e3410000563310000f633200009b21300006722300010b313000060213
  | 4 => 0x3232150002332130001f920200049d3200006412040004ad2530002553500003c930100011b34000016d2310004e473200016b23100028931400004322500012f20500007e3230000d32300000acb3100000d30200009d340000089a31000086a4100000130100001a3320002d421500012ba4300011b2310005632400003f134300059220300008631200007e3130000a834200030735000009f3420000073240000e923100009034000011e3140000d2a4200007d34000005b3310005a635000025d21500003f3200000523210000b2223000005a3100006333100049e2500000f120500009762100004f3420004ee35100004632100020e35000014d3420003fd3400003a73140003a432400002f3300004203400004d2351000027340000507232000487b2300020b2050000143420004a53510004d431400000b3210001282210003f134000004f2130001d02230005c72200000dc22100038d2530004d23310000fe2040007d8a420001ca351000086a4200032732300045b34100021a2030000e03400002c463200035125100045b35100005631200030f3140001212410002bf34100001731400016e3400000eb33200011230200033b3130000a82130002b332000026234000046e31200021120300044125000032231000035c3130000e621300039e23200005431300003322100000f30100050b313000487a410002ed23200071e34000019931400069e34000037b34100009a341000005a4200029d21400054c2140001bd3240002073300000013130003f52310002e1203000088321000487a130005d42050003093510004876130000f032300001b2140004ec3100000eda420002313040000d2a400001d83410005ea35400008c20500028c2310001f83300002797340001be32100023924200016b2320000a024300035e3520003d8620000755205000166b410000372320002a130200001732000067633000038d2410004cd2140000622050001373430003b23500001253420000e3320000166b010003642410006c922100004c31300018e34000076f34000019821300032d31200038d2230000aa23500048721300048221400018f3250002133320001af2410000d03320000eda3200057225000023a3420005bf3400000a22020002f1350000413224000086b120001982420000d2a3000005424100006e3240001d823100011d20300017f2400005cd3300007fc3020001772410000be32400068931200016424100009d2310001922410002da23200011d205000089a42000154213000005a320002bb2430001472400000fc32300013e24300076120200040922400026534000016c7320004e03430000e630300016673400012224000026235000043b3120000e23320001623400001062410000b22030001463130000642130000ed2320000dd242000005b020000d27210003e321400024d2310003e02040000d223000011d2040001e532400049a3340000d02400000edb4100011932100053b3300007883030005463310001162030005403510000ac7310005383410000b32410000aca4000025222400052f3410000812430000a524200015d25000057035000051b33000002822100008e25200032d34200004d2320002ee22400005730400007624000076c2200001193200000b12200000f13420000f93230001c12320000632400000977230000d635300008c2230000123140004c23310004c134100030022500024f3130000622040000ac6400002d4214000176a400003002200007ef2050000a23410000b222100008671200049d3410000ad202000499351000010213000447304000091341000487b030000ac2400000a92500000843430000693030000f12030002a921300036b3410007cbb3000012f2410000543420004993210002f433100003f3430007e8a4000006220300020a2310000313420005a32410004ec3510006c62200000283420001c324000011d22100025e2140004253410004a832000041d3300002c12130000a222100019523000000835200002c31400025d2140001cd33000001b220000097a4100027963000071f3420000897210000883240002c47400002522210004a43130000d2b200003c63200005f230400001b2100003be3210001e53310002f23540001e52340000782050006d321400061a25000039e3200002dd3240001cd2140004d62130001ba21400035c32000042132300068563200038e32000012b7310002f43240004222200003002210002e530400028d34300035d34100034c3400006da2400002cf2050002623030002c46420001fe3400003c5313000327330000330340000086b0200073c24000079a20200030b33000031f23000024a3020007fc3120000b22040001be3400006692210005863030003312320006642510002e43510007e8a30000166a210006162230001492210000fc2140005d73130005d234300012b6210002c634000017232300030b24100003f31000002c3100002b53300001613120006322430001cf2230001502240005c333200029f3400000622210002e53300000b22050002893510001723030001162420006a325100025334200025134000008022300024a33000055533200060f3140002ac32000054e332000005b1200049833100041c21500054333100008c20400022734000006331200026a2310005882400000142130001fa3400002f23150000332430005687310000a93020001f33300004043410002d823200016c6310004313230002f231400016663100023d3500005602400000fc33400000621200010b343000089a3200023222100055625300005c30200005b3040002e4331000058331000166a310001ae3410005352520000ed6320000933410000d26300000bd3540000662030000952310000ea2130000f93130000cc3130005a63040006c83500006aeb2000016d34000016b34000011f3030003e12140001373120003f13300002053030000eda3100034134000003120500000031200006f33400054e331
  | 5 => 0x12d6200000bc3320000ba3540000b93140004322210000b734300063eb320007013410000aa3430000a93540000703410000a235400081122000009d3430000973310000963240006cb36000063eb420001d261000034e20400008e31400002834000039fb510001323150000cf31300000820600064b2020000883650000412100000803420000fc63000007f3430000f6b200000f664200039fb310002c22210001913500006c0b3000007c32100007b35400007a3120000793650005012410000783650000773540000493410002c230300018935000007534300007331300007134300006c3120004f6203000825b0200006834300081db0300006431300006331400006034300005f35400017320300005c32300005a3240007a53510004f62040006dc25000016f36000005335400005235400016d33000004e32400004c32100016a3300007c52060000463420000443520001653400006d225000004235400004035400003d3420000e120400039f2310003bf22100003531300003331300002e34300027335000039824100018020400056a31300002a3210000273240001bd2210000243540001bb22100002035400001e303000987a500004a93240001b721200001735100000f34100001533200000d3430005b963200000a33200000934100013e35100027625000000035400075833100058e32400084b20500086221500083136100068f25000065923000004d31200074a2310001923610004ee2210001263420008a13500004723340009693040000303320000bf33200068db3200013236100013136100054330600068da52000099b0400014d23200063b61000073a361000311a020000cb350000167a2100021c22100019b34100002631200011b20300019235100029db020000983310000182210004972250004caa0200017322100066a26000080836100016f23100026e2160009213300005666420001ae30200066f33000003a6400001ce3030006aa30400033f22100071f3400000312310003852210001783400005b1b130000ea34100002563000000f3010000cc34100003c31400085233000047ba400008c02030006f7a050005a3b140000f92100004da3130005fb31200038e20600098830400094b20300004f2100007ad30300010b30500004b2100006183060007ba36100072526000040a32400035e3120001b72050001ed3510001ea35100039f101000635b530001e3324000635a230002733030001d6a52000a3c2040000c4350000485315000b1420300065d30400005331200060a2410000bf3610004a93310000e12210006fa20400025b3400000fca510006d432500025631400011a3410005c13520005be35200053a2040006667340002edb310004de202000095340000515b100002b7313000679313000093351000aee2050007aa23000064b20600010c22100043c2130000bf31400039fa5100074e3050002472040003bf2030005b961200014b3020008dda5000034b36000067020400064c745000b7b3240004bc321000b7932100007d33000030631200015f33100014334100047e32400007c3500005c6250000652240000ae734000063574500002931300007d3240008322120001ff304000058350000162202000432205000700340000508b230009263200007cd24100026e21500051a313000aee2060005183530006853230009453140005a3b540007b92210005a02500005a3a34000142301000332a20000a1d2030000c424100055f35200003834000049461200041d323000899a430003a5321000ba2b40000b453650000902130000fcb01000afa20400002234000022432100052931400036b34500049332100042a230000af0a40000331a52000176304000aa634000000e3400006d120400098a3500002c531200004f23200055425200004b23200066123100009422100020b32100058531200076f33000075e202000297610000af6314000a32340000566b130002493130006052040000d831400063d31400049f2050000233140006a530300049c2040006e620300053a2630001313510001d43130002bc3140003e43320001eca510000f92150003f13400006233140004a3b1300016f3200004dd6400001b3340000635b030001bd2050004c53320001bb2050005086010004a93320006cf35000068e20400039e24300012a3040005aa2030001ae301000317323000051a520009622200002a82030001923410006653500004f8221000a5b2030003ecb210003533400002bba510001ea314000825a3200058e31400079121400010f2210004543310006a6220000508a5300059d3140004d63410000223120003be3040007252410002512100006cf3600002ea2140004a423200081da4300049f203000025a2100026334100056874500082550400029c3010001802060005e43510004ae3050001b33130001a635000070a20400039d34300043234100085e2030001562300002c9331000a002060001f532000001223100068d6010005c33310004d72520001642200005663130000cb3600003063020004cd2530005387230004ddb530009ac3040004dda2300055b314000543315000a88334000423b130002ca33400030d22600053d3140004caa5300039f6100003d76120000bf35100042c3420001993150002ba3140004a3b030005157320002c22500003623310008f420400059a3250005c92040001d6b320005107240004582210005883510007082050008251010003242210006cf3300003ec3210002383150007c3a430003063300007953140005113140003db3500000223130004a3a530006ad3120002c13010003e4331000366340000baa30400028a3140003ecb1300013b75100066d330000a272020006b22310000cc33200055c3530009bb3300005623240006a82410003ab3200003e0b130004f43130004dd7450001a42210008e62050005dc32100047c314000a1e34200082120300030b2040002d33030002662020002713400003322200006e5305000a143320003bf20400032c2300006653040004b43400004cd204000533343000331a4200053136100087f30400010c204000770a430000d421000052234100036321400020f3120003eb3010009fb230000402601000440b4300080622500029db12000433253000440a5300004f21400024831400082a2040005c330400042f252000820b1000094b2500003893210001323140004252520003be33000053b3210001a530300020731400082540300023d315000539704000494734000862225000423b230000b12210005f0361000423a53000272325000490734000501343000053305000144241000335620000a3233000023a3600009c83540003326210009303500002692150002b6a410002b6b1300011b204000a7aa310008254020009bd31400062031500023a30400025d2150000e12030000533040001252120000b32210007e93040001e52140002f63240003ec72000026d230000ab22120003f72620003e062300044b332000213334000369b0300055a3400007bd21400077b2400009a03430003913140004d331400004a2130008f834100099031400098e3540003082050003e32510007f42040003ecb230001fc334000440714000825f410005b33610003eca530004bf3240006203320001a12130004463140003e0a5300029fa52000bf121000009420400032b3310004ae3620004583140004471020001d6a4200015634000042c231000baf34000036830100055a35000042a24000097f3240004012400000c721300039a21200038234000037a30500049832400076c3500000de21200048c35200024d30400081532000054b3510004792320001c332400064ca2100081b3200004027340006daa240003d335000064a3600007f92240007922140002bb620000825e400001ee33000004a22300014420600027f31400034e221000510a5000036f3400000953210007a42300004303150000043050006fc2500007583050007cd32100054b3610002bc3610003243010004cab0300094c6200008255000003e07200006562300006f760400019c3140003d774300036d25200036a2520004cab2300043b3140002d9b0300073134000081da020002c133200091d32100032b342000369b230007f4205000369a530004ffa51000568a04000857b300000812410000a623200003e2140001b222600068da4200041d3340004193520000871010001a12040002b6b230001fab100002c22400001e861000011f34000065f2040001ab20300016c3240006bfa500001f03030000a833000033124200039f734000401221000538a5000032725200003f304000200204000322262000297b030004e6204000a3235000006e2320004ac3240002b63010007972050001a43130001473120002a1214000331b510003e43240002b030100014631200093b630000c443600001d43230001643400003ecb030000b4206000aab202000162340000494b4000064ca130000013040003da33400016a2250000a43410003d335100043220300040126000063ba5400013e360000820b40000635a130003d131200044623100053d21300012731400022233100013e30400001b21300035c3140003f72030008af3240003b83210002eea1300033e7410005562240001892240005a73130001946400006603030004d531500016c23200079e21300021b30400039230400011633400021033000048234000014d215000332734000510b400003423240003153410002d9a530002563510001a8a130008ec6300002bc35100029834200088535400059620400028330400003f23000031f72300087b31300004822100087434200010a212000825f4200029f73000046336000003e21300029d74000017f2030004d53320006ad34200053a2230003e0b030001fb3300000303610000d832400065a224000751a14000297b23000297a530000f42140002ed7230000ca33400000830100045430400021035300062e30500076e21400040735100050f30500083a3340006da7510002723200006c335000055e203000274251000463315000145b0100027326300046030500025a7300000ad34300070a2030003f421200038235000019a1020006f72040003473230000e12050003683130008593210002582230006f32050002bb73400001033200040736100013bb14000683350000c443040001d2b0300024722300080e34100046332000003b3310004633430003153420002d531400046032100045e340000899a42000299b41000299734000c09b030000a13300005913300002b13300001a42050004db3130003e01020000ca2230000382230000932040000573040003153130007e83540001a8b0300050732000002d3040001073230006772250007e0332000b53203000539a230000f67400000ea3030000563140003a63500002e135100059b3300003fda500007d03420002733040005e030400020a3400002d6330000490a50000bcfa030002cd32100025a7450000f67500002c2352000170a510006802030003a636000010c2030007af34300029d7120001912240007a7343000094203000baa360000b213600001ee25200081da520004802300006342340000b43020001d67300008d42060009883140001e72120002fc20300011530500061d2130003eb2420000a621400073135000004f2160007c5205000825a3100078b31200004b21500070320300038d21300081da410001283200006f760500015c3130004dda130001d2b2300028d31400001d3300001d2a530003a730400061d2030004caa430002543040002833520000fcb41000084340000b11202000145b210000363020002402030000f66320001fd31400075d36500013bb040000ed6210005053200009c62320003c32130007593540008903500002ea21300075c3200002d53160002683510001a925100016a24300020230300006e2140001fa7340000f672000074934300021134300068e2050006db2200003a63300001a8b430004a3a430007c36200001a8a530002543210002103500002b6b030008c52300001f72210000693120007dba4100011131500073435400065d360000825e300001543040001523040001413410000b620400004130400092eb1000013820300016d730000116323000384241000458204000332a50000788304000717331000715324000714354000145b30000c097400003703050001faa5000061bb400000d833100083335000021f343000250341000167b43000167a53000069302000440a2300001133100034c232000245330000346242000b2130400023a35000081b3300004ddb030000d8332000423a4300007e3100000652140007516500001442510001063050001f83620006cb3500000122300006e43240001ef3120000a62150006d12050008063300001d1332000276304000145b310000fe301000145a510002c6351000520a5100019932500013ba240007f93500001282120002af3130000d53020006c235400011f25100030b2060001de31500052a3140006b83130001707320003ce303000975e200006b131200081230400017e32500039f6310001677140007a53040001c63140000256200007c73030000e434000020a3120003eca430005f034100006e2150004237210003e0a430005ee2140000b124300014e74500061f35000048d3240008843120005f7340000a3236000068b3410008e62320000413120000e121300029f7210002d53240000de25200095a3300006cd2400001a0314000500331000051b040000993040000173030000edb400000d525100009970400012d7230002b724000014a314000666a500000563310000d126300003ab0300008a30400004a21400078a34000067722600017d3520000c12620002ae2530003ec72100066b3540000d423100077e350000041350000176331000119723000b9734000029e2410005a13400005d02060000b422100065e31500065b3320004ac2340000f92160009c4b4000083d2200000d030400048a2040003f9a4100064631300015e31400064033100010a2030000fc73400063934100017421500008c2510007993400001063140000f6745000213323000099a1300011a3510000ed7340006213420006bfa0200050b20400047921400073834000013c2100007c520400034b34000014134200076135000046b2230009bc2500001e871500060b35400013d331000607314000569213000510b1000006725200024d25100053a2050001292100000de20200063eb020001313520005fd31300012f33200012b3230001c735000017b331000299a5100047bb300000033040001db30100023c2210005e83410005e732400012c3130002bbb41000051b24000638321000051a540000652120001133530006643240001b33300001bd20300010a30100009c3310001c73600005cb34300013e3500000b23240001f931400002825200003aa5300040734100027e214000311a4200010731300022621300053a20600036322300021b2510007123140004142140008a62210005b334300000e25200027322300040d2130000f13410001023300000062630005ad3240004b03310000e73520005a834100084eb100001ae3310007082040005a53650000e03520000dc3630000bb30300061b63100014d2120001953120000cd3310003782120008e22030003eb33200010d3410000d833000022f30500058a343000966a420005263030002ef2410005863540003683120000783140000d032100058434300018f34000058135400058034300057e33100022e2140000213210000533020000c8312000bfab020005ff6100000bf3520005753410006ad350000a873130001663320000b8352000b353400000b23520002b6a430005643410001c73200009a63400006f7a030001c921400012b313000557334000440b0300012f31400055035400004131400002573400049c205000aaf3310006d121300054c34300015f3010005443130000ae3200002ef2130000a73130003cc2400000cd35100008a35100008f31200001d2020005323320005b96420007dbb030000f6b5000052d3320000932210005283540006413300005243250005213320004ba75000051f34200067736000051d3130003e07230003d330400000631000051435400049f20600006d31200049c20600050d33200066734000073931300066435000015e3010000533620008162200004fe3420004fd31400065a3500004f83650004f73420000413510004f535400003f33200004331500002f3010004ea3140003eca5100016f3430006312320005f133000002d3530004e23310009755000000323140000273510004dc33500002c34100034c2140004ad3310008e62060004053310000a52140001583310006f7a0400005b2040002582030004c93340007c430400033e70200038e20500005e3410001802050002b6b210003eb2300000f23120002b0313000003351000975e210000ea3230000f635000068e22100029c3510001a8a100000df3020004322060004b63520001533200000e83600002ae20400045f214000975f210004ab31400063e1020001683410005206400009755030000d83120004a734200026e2320003b830500030721400031822300063ea0200048b22400031fb310000ca313000539a210003c222400001034100030d22500033ea5000048d3540003162140000bb3230002d9a510009751000004ff63000047d3410008f7a50000b7e24000001b212000019212000474353000ae0303000a6a2310004703150003bf205000966b4200046f31400048b2200001e8a2400046d313000508a420004693240005c7330000652232000aca34000046634200013230500036c2120004643540005af34000068e3140003823600000a523200094ca500001d2a4300045133100044c3130001d6b020006d12060006c33600002813310000c33050000f63200000472320000813130004413540000e832000059334000043f3210003e0a5200007433000040934300019f314000436332000435354000434343000430352000a7cb1000042b3240004283240009e92230000ac304000975e300008dc2030003bf206000975e4000031b31400097510300041c3240004caa410008e624100056d3300002aa2240004183540000c923100038634200005030100011b32000063564000012a31200016da420005563500004906310000dc32500054d34100040832300029e20300040832000003c36100047b62100030822100053e3300003fb3250005ef350000966b3200001e32300033f2050001962410003ee3150000303010003e935400001430100064c6400006173130000123020000b83140000de20300026921400000e3130003b63130000063210003df341000167a230003d770200048d325000708206000b3533000020231200025d214000a8e2230007313030000c03120001bb20300030b2050004406100003d4321000a7aa500002b67130003d23410003cb3430001b7204000a7a6300000c73010007f42060009ba33200021622100033f2060002b6101000b7e260000a632500000c1212000171250000a5f2600005db3430005af3020009d13130004cab420005d7312000145a410005a36010008251000003b034300011f3210004442300001113410003ad32100013ba5400014eb030004cab0200012db3100012331200013230100001032100003f231000a42223000966a32000c253040007e72060008f13420000362420000c43430004bf23200039434300039331300039035400038f3240003f96200002d130100038b35400026620500036831400064cb030002c73120003833210003813540008f7a400003773540003753320003743430007972060004ac3500002b23010002b03230003673540003fda420003663420001d3350000365341000b3f2600007cb34000036132400017e2150002be34200086ab2000035a34300029fa420003e07210009fb25000035835400035734300035635400048e34000048b33000031e3420003eca410008b3b020005f221300034b3430005f12430002963120003493510003483540002532240002c134100027432100025121400003620300028e301000176330000975e3100047e35000034135400026a3320003e0a4100033d324000324314000446304000c01210000a6120300012b31400003c35100005531300032e3540001fd3510008f76200004ee2310003233150003326200000113010002293400008ae34100032034300033164200045234000044a33000031d3410002bd32100063ea520006f023200071b2310009a725000030c32500009e321000186330000304354000c443500002ee70400042534000018f3300002ce3130005ffb030002ff3540002fd341000a7a6500002fb3240002fa351000099a53000194a010002f535400058e2130002f33130002f2352000b072020002f03140005497040006343120004503320002ec3540006e83300000343130002e73240001353210003ec7130002e23230002e03520002df3650002dc3230002db3210003473130001182140001442040002b63130002d234300029db420008d42040002b03140002c83210004793120002c43130001732050003356300006f72050003326310002bf3210002b93240006f32060002b5314000a7a25000021d3410003e33400007e7205000051a34000a7226000031f6200003da32300029c34100039d31200021734000014d21400014c2240000dd33100012da41000332a2100031031300029b314000331a4100029132100015c3230001ab2130003c23500000c120200088735000092f2400002fa312000a51303000114312000975f200008f53400004953130002023520001de30100028433100042a2310005012320001ca31200026e21000027b342000331b30000170a410001c63010008d420500091026000026733200039e34000039d350000185223000264331000269216000262354000261332000319230000260343000a0570200025f34100025e34300025c3140008f72400002593420004793300000d423200023535100063c2320008f12500000e833000038935000045431400014420500024c3540002b021300013b710000825f4000024a3430002bb63000024633100013b6300002433210001a030100094c7340000b420400023f32400023e33400002b2230001a4206000237313000538a4000023632400011a3610002333140002ec3300008d823000023031400002d30200032a31300061f3300005dc24100022d341000987a4000022c32300022a3140002273540002923230002b6b41000194b410002b6a420000cb34000034a34000034735000022533000029f7200002193650002173420000303510008b3730000212354000194b0300020f35300020e33500016b30100033133000003a74200020b35400029fa41000949303000483221000025a5100029da510001fe2240001653120000b621400032b3300001263400006b62400002063340002f8330000327340000a8e2030001670000002b6b010009573040008b3b320008b3a520001f835400040e3150001f6343000167b030003ec3130001f33650003e4314000b2135000029fb3000040831300029db4000019735000009022300012a3020001e93250003893300001e43140001e13140009ac3500000393510001da34300073c3140000d42410000c92300002f63500004a52160006c33040001d53140002f1340000966b020001353010000b42050001be3510006522210000f310100068f242000825f300001ba3410008bd315000b6022000019822000027332100029d3120001b43310001b235400029231300034e22300011230100001122300036a3400001ac3430001aa354000a94b400002c334000083d2600005903030004783050003326300007b22010001a73540001a63430008fc35300063eb5200033222100047f20400019835400032f23000019734300032c231000025b410001fa6310000f73010000d132100018d315000508b130000e03140000e832300029f33000081623000001321300029d3400004bab4300017d34300017c3420002963400008112600003162320006cb3400002923500001ec6300007c023200017932400063f2030001753240002ae303000172343000770b1300016934100063f2040001633430001c233000027d3420001313140008c635100027233000094b24000015a32400015936500047b7200003e0620000825f020007a234000027336000023c3300001d6a4100032b314000975f4000093a3400004bc24100025335000014931500024b3400005f22420005f12520008a93230005e131400012632100009900000014235400013f3430002c2241000048224000825e0200002b3300001373540003fda400001363410004a42410001d6b3000025ab300001343250001333320005893400007bb24000081b32100013031400012e34100026923200010b30400012c31500012a32400002d2140004b23040001203230000ff34100081db0200013921300011e3240005db31200006e21600011c3210008d1b030000a835000021c35000011035200002d31200002b32100017063000000821300010e31400010b354000109312000105342000104343000975f30000167610000ad630300063c2140000433010002083420005f73120000fd3150000fb3430002fe3300000323010000ef3540000ee3430001bb3130004422410000ec3540000eb3140000516100000e93540000e535400016da41000698340000099b0300001a3010000e12060006522300000d9314000899b0300055132300016a2210007e72040007cb3120000d33540000cf3540002472210001d63300000c63130000c53540000c231400016db300001ca340
  | 6 => 0x21961000004e34100004d3320000a932400037b3210003e3206000298b030001733400003f120400004c31400004b34300009422000004d73200030a2200003d63030003742030000f537000040b340000049354000048315000064b030001f334000013330500025e3400001ee3500001f5a420000623210000453210000a032100001a3500000cf3700005206100002a63070000443210000433760000193600000f2a120000423430000413540000d923200004320400004034300015435000007c64100003f3540000fd3500001f5b5200005e30100003e36500003d3540000f536000003c32300003a35400008932000030135000017de5000001a21000025921600003932100055820500003830300012032300003634300013430400003435200003336100055420600003236500015a2070000003040000313540001c821200003035400002f32100006663000007ca5100002e3540002e930500002d34300002c354000198b4300002b33200006322000002a3540000616400001e322100002931300033174500002731400005f6400000002010000263510000a2350000391b2100002971300002535400006a3040003e63300000233430000223130000213540004192030000203140000fa3030001f9100000452b4000004621000002271300001d32100031330500013a2240002f03070002f27400001c6350000385b4200004030100012736000055820600009272100012536000033632100001b32100001a34300012131300001935400001835200001731500055420700053120300030b30400001635400001531200004a640000047640000014342000044313000170b14000088b520000133430000123430000113650000a037000001035400000f34300000e35400000c35400014ce0100000b33200000a3430003582040001433120000083250000722050000063540000b8a6000000c20700007120400015430400000b7320000c63400000053210001bd3140001f9a500003c523100002330200027522000000333200000233200002970300031a3120000852320001f5a60000001341000466e30000262a5000000032500001e323000343b510001aca5100014ce500003002070000fd30400014c50100051c2210000193120003a67210000a0303000375304000149b6100009d71200008b20300043bb3000006bb0300005fa410000bb2210001aeb51000427a600003fc614000223b010003182030001acb61000029a6000011c5040005693040002577120000d53400001f9e41000331b320001b250100017de23000517330000028a610001f9e210003ff3400000c522100014cf510000f82300002a532100019e71400011122100035a3500001f9f21000452b300002a333200022423200008810200015a20400017d1040001f95030002f73140002ec7250002c8a6300018c34000022124300005fa21000149b01000325b31000088a5200011c1010000432060002c3b630003c5b300002c12600002c3a230001dc713000244a500003386200004c2203000256b51000007211000233a1400017aa310003c1b510001df3120001ef321000043203000066e5400014cf2100000422200029db4000008620200004430300011cf54000523204000018302000188b32000141321000007640000349b53000223b410002b52600003f010000004aa2100051ba5000025f23100045330500014c40200017ab510001f5b420002233320000e93040004fd35000018810200004ab51000066f240001c1b6100021f343000047b6100031761400018a30100011ce50000466e4000023f101000072221000087230000224a610003893400003123300000712210002a5b3100017d1030004664020004e3b2100028ba60000114b61000171b61000066f200001687140001c2a5100012fb320002adb12000088b0200014e30400012e71400015f35100005c304000332303000289b5100034f2040002986230000452210001c3313000343a610000442210000cf36000025a23000011b302000181304000126a600000b52060001113210001c2a42000126b310001d8b410002987400002852210001063120001d8101000124b540001f910300014cb31000344360000466f510003f06030002ed324000149b420000d3b050002c6203000150340000364a41000119b410001b2e400002373210002bb22100038334000014c1040001b1e5000018d713000114b0100014ce52000325b41000073a610001b2e3000046c20200017720300023f7140001b1e300000093210000f534000010a3210004dfb400000923210003133600004e220300000c2040000552120001ff3310001ca330000180a6000004832100008d3210001b2e100001253030001b2f300003922030001b1f300003332200002c03130000c63500002da2100001ff30400004a10100015121000034437000009da1200019f20500001cb510001b25020002ec7140000471010001b150400005da200000432210003f0a60000149a410001ff3500004bd60300004aa51000047a610002ecb610001063300001f03230001f5b3200011c402000271a4100045eb61000149b510000ab3430003ee20300018c3300004b22070001f6b3000006650000001b22100012fb200000af2300000476120002d8a61000061a310000477120002ad3120004402040001f9a400002b361400025530500007220600007120500005da210001f9f4200022121300034ea1500021f2130001aeb310002a63140005462030001f5a500001282300002167410001acb51000343b310003bca630002b31010001ad21700007ca210000bb2200004664030003fc21400017de400001b1b010000a03600002c43540000f93040001823130003fb3050002987240003f72250001acb0200026225000040432100025db030004b22050003373050002937410001d233000025f2600004322040002c3b4300021221200028f7150000616120000e6b31000224b0200033fb4000028b724000243221000223b020002ec7100002f2b2300019a22100028ab5100019e31400001c10100017d50200001fa610004dd35400011c10400017f2210002706130000c522000028961000011ce5200046610000019b3250000b4b51000489221000147305000146314000048360000274b0300029d70300001ca510002913140001dcb4100025da630001f9e420002423400002e6b430000661050001f5a320001b21020001f6b6000019ea510001b11040004cf3240000eb5010004cd36500011d2030000d37600001dc3130000e6b300005581000001e23500002ae314000114a410000a23210002aa36300011a6140000b3b400001d532400047da4100000c22100023371500027f31200004320700049930400017a6140000a735000017ab31000282b410000ea240000034304000114b510002e2b510000b41010003d020300019130300012b7160002f5340000244250000233a6100055ca5000001ca630003c63040002a33130003437140002d861300012b6130003133040002643120002a13530001ea21200011eb320000cdb12000171b510004003040001b2a510001aeb4100020831200028ab6100007c2210002d8b61000385a520001acb410002982200002b3a1300017df0300033861600012e2320001aea6200029c3510001d320300007a2210002de30400014ca410002b361500034e61500029422000012c2430000722030002953530003d42030004a9354000149a5200014ce400002963320001463020001f6b130001ff3300000eb10400030232000014ce20000092b500002d2a510001373040002e2b410002a5b410002c3b530001b2f430001b1e010001b1f5300017d1020002577450003f121400003b1050000162020002e037000029862400025674500023f61400014cf200002f2a420001b2f3100028631300014c503000364b310001f33210004a32030001ee32100007c64000012b6140003f020300051d20300034d2040001b2e410000b8b230002803140003ec20400050f250000407710000047a620001f67400001b24010000b0b320000ca202000223b5200009b2100003b63040003386130001222030001b140100004830500015922000013a314000088a620003f060500000b7040002b0b420000ea23100021973200001b3050003a720400017a33100006650200038a2300001b2e4300003a3500004acb5000013731400023f72400000c2050001e63040001b1e5300017a7310000eb10200007cb400002231010000702020001aea410001bf2130001612120004333510001aca4100053c203000149b410005002040001aa204000148216000466f5200030020500012d3130002336100001f63300004f93400002337250001f034000024331300023d10100014cf0100017df13000022a500002e27410001c632100011ce4000011ce200001ea2020001e234000025db130003833600000d37050001f92400003cfb3000017df2300056b20300000d30500011031200017de5300014c10300016721200010f3340001fcb4200045eb4100011a6100001fca62000066f520001f525000010c31300046e3540000d0b4200010a31400021e745000349a130002083600003932030001b2e200000702120001681010001b1e40000162304000108314000529205000282b5100028fa6000009d61200021972500019e1010000f62130000d010200039e22000049562000021672400029d30300028971000018b741000066e5000037b304000188a4100034e6140003fb2140002973040001813700001b1f4100023fa610004b0b40000061b61000262a3000001fb0300018d6150004593130003c5a500000d122100011ce4100011eb1500005db61000307220000459713000407b5200028b6030000ff314000171a4100019eb0400011a2140000fa313000149b3100024e22100009da610000f831400020830500020b752000111225000224a4100003536200000771500028aa5100004aa61000047a310000d73300000b92130005253300001d7b1200016b3500000b62130001d7a6200016934000044632400006bb0100033e22100012e6140001b1f5100044135400000771000018db03000035343000283a600002b0a050003e9b400002d27130002d821300012b21300029810200011d22300014cf420000a33500002e273100006c2050000ea331000061b010001fc734000325a510002d72240001282240002aa30500043436500005db31000082100000216b1300017db0300018c32100017de200002303210004313430003ee20400017ab0400030c20400010320200025db4300003522100042f34300019eb610001bbb3000030b35000042f7430000e131300007cb030001c2b420001b2f510001c2a6200033f10000006640300004db3200027820400014cf410003643310003c570400042635400014ce42000175321000168b0200034ca6100036134200010022100007cb600000d7331000149a310004b034000036131200045e64000002e2100000bd71300001ca6100033821300011ce0100001c61400011b312000147360000257b50000343710000066e41000335224000364b510000903500002701010000d131400029d2410002083610002fca630000d0a520003cfb500002972510003c720600015f33200003b5000001b110100041334300028b2210000592030000042210004113250004112040001ff3140002f2a530001c575100019eb240002c531200028722100001d30400019ea640000c53150000661020001ac71200025d62400039a212000066e53000029b13000208302000028b0100017a7140001c1745000066f410000d9216000466b300001f831300028fb500000eb1030003bcb510001c73130001b43500000be313000461b400002802500002e6a13000198a62000154360000022b130000de3210000dd32100014ce30000101a0200015a2050001813600004642600001686100002be20400018db530000bf25000018da130003f72210001bb72400018bb420000cc212000027330000189b5200018ba62000061a51000189a620000b931300006f2100004b220400015d221000185b530000b63130003c7207000185a630002aa3120001fcb0200017db230003f535400017da5300024837000012c32100006c203000092b4000011e6200003f23650000ee2200003f136500017ab34000061b3100017aa640001dc1010000ab31500023c3120001303400000a931400006237000034434000009d2120000f2b0200009d61400005fa51000094223000338101000378a030001d5314000170b2300034e21400000bb32000170a63000289b610000552130000b22040003e03410001a173400010d34000019eb5100034822500017de42000343a51000088a60000168b520001c9362000168a6200012eb040003da32500003b104000460350000055202000364a6100011a6320000ee2210003497600003bcb0300025a252000088b62000248316000152b030002473060000c032100009d6100001c2a41000095332000289b410003d332500017d4050002182030001e23600004663300000fb1010001e520400018974500009d71400012e21400001c7140001857450004613400001fcb12000407650000215321000149b2100018074500005232100011eb0400012c2250000d3b0300005fb5100053020500011ab0400008733400012d3320004b5703000069330000152b53000152a630002b3a230000b92430002483320001b43510003fc65000019330300016532100010a2210002473210002453300002ae2210001433520000a9231000171b5000003b10100017174500026e3320003f064100028aa12000028b210001d920400003532100007c7030001687450001d6b030002733120000c03410002a5a5200000922300014ce21000282b610001b43030000d12200000b4a4100003220400034e7100002e931500018bb12000293b200000bc312000343b6100007831400047235000001e2130000b375000007530400007431400007c2400001f136000000710100029db2100017de130003573030003af31400028632100011a2320000b634300007a2500003e835000014ce430002d2710000066e200003f0a03000262a40000066f31000111243000195330000066e300003adb0300012e710000256a600003aa31400018f32100001cb210002626300003aa7140003863300003a731500008a3210000ebb020000b3760000066f300002191010003a43140001527150000e6a6000031c2030001f13700002a5101000180b3000028aa5200003f33000014c4050000d0630000066504000186332000028b0300019131300018431300002e23200043cb3000029db5000012eb54000189b3200053020400012ea3400005531300016a203000271b6100017c3140001aea21000282a2300004ab6100024e203000047b3100002270300014c723000274b0400033f321000495b030003933540003923540001a720300014973400004533100033b3210000722070000153400003c563100007120600007ca5000006bb21000007b6100008d3300001e52030001dcb610001723120001d933400011eb6400011ea340003c16400000df302000274a1300011ab240000cc213000189b130000ea221000001350000170b4300011aa34000119a63000061b510001f2303000189a020002892410000ca212000233a100001ce323000223a5100001730400028525200034ca320000b8b5000016631300018d610000364a310001c210100024463000014b20300015720500018732100013130400011a7150004c62070002de21400028fb3000020320300040f32000023361500016861400019f2030003793520000d0b0200019330700040035000037835400021971500003531500012e61500016f22100001fb2100012f74500012e72500002a20300013833200037875400034a2200001c2b610002d2a410002ac315000101b5200025da5300033f703000101a6200012b61600001cb610003bcb0400015332100034e616000088a500003a66300000533210000661040000c03050003e736000017335000030b3700003c5604000024314000152b4300034ca5100001532000018bb3200002031300007c60100001e31300005922100004122000029b205000047b02000185b13000057221000344350000088b3200023f6100003c5a6000011e7560000d220300001c3140000ea26000011a75200024320300001b32500051e3030000ebb320003da20400056a3600000eba520000647400001da3040000353250001c2b31000088b4200028b10000012fa6000007d3030001f61000005586030001f9f5000013e3530001503500000bd612000061b4100029d100000028b510003012140001d8a310000623500003803040000533300001f9f2000000931300011732100007832400020033000007c303000168a610003be30400005fb2100007a304000066f2300011e615000558a030000d0a510000b220500035134300003e30600007b205000066e0100028a712000364a0100003b1030002a5b5100003220600038e2040001293010000a33210000332210000f27300001183210002a030500018230100009db0200012c31500034935400047db0100029aa600003473250000f93140001283140003482270000d3a13000092b2100029db6000004aa620001b1e51000087321000364b010000d0b5200019e610000039204000270b510000d0a6200011d22000017534300040e20400036a62000011e6100004c62040001763010001f962000029d3210004acb3200017530100000c2060000d0b5100011cf5100029e3040004acb300000e674200005fb0100020b7030001f563000029732100006662000049d2020000ed31400001ca21000117315000364640000148210000066e2300012e6100003c021300006163000029e305000111315000061a41000119b130000333410000143320002e033000008732300016730100004ab41000047b410002902040000d22040002df2030002d861500003a34000012b62000011ce2100000432100009923200011e7320000a931200017de410000eba0100007cb1300011e7100002fb3410001f033000055a30400005b31200004ab31000224101000047b510001933130002f4352000156301000032205000282b13000101b3200028ab3100028433000001b34100021971000014c1010000183120000b0b500000d07450001fca5200034e6500000cd7340000d63300000753300001bd33200029872300007020300011cf52000066e400000ef31300008734000031631400003e30400005fb030000a52200000e933100034363000033f3030000ab22100033f6410003aaa510000e831300029870300033b304000216b61000124b5300011722100000230200055ca6000033864000009db420000bd72400009da3100009da620003063240000b520700012c221000066f0100011ce54000001321000096a620000a43030000b922100034e21000011a71600025320300021aa500002ff35400011cf53000119b43000092b410002a57210002bc221000028a41000092a610003aa624000298100000088250000348220000558a040002fc3540000b874500057030400054234000013a3010000e72040002e634000029da610002896130001dca6300008526000001cb310002fc7540003002060002336140000b375600016331200039b2300001d8a520005703500000c63600000b074500002635000022c3150002e435000003ba010000183040002483400001f95000002f33140003c5b5000028c2030005582030000552030002f134200011a61600007c62100055420400012030400034c6100002ee3410000392050002ed332000461b0200012d30100004120300024a2120001247060004cd2040001f910100035e34000047b240000101b420002b12030001f6b500001823120004402050002da3040000921000002e43510000643400000cf3610003a43300000ce332000452b430000cb3130001123600000ec330000171a60000329b0300007c6030000cc31300005c35000007cb2300007ca630002e0354000185a410002df3540000076100001bc3010000d0b4100009d7340000e03210003e4b300003b720400011d31300012e632000180b500000c4351000073b13000137305000101a04000073a630000031010002c62040001f9e5000009273400010630200014333000015d22400022461000043bb130000c13120000bb32100001b34000011c10200008c32000007cb6100011237000000134000010c30100006ba630003d933000010a3010001f9f4000009a313000068a6200001cb040001612040000bc30200028b604000142204000064b530001083010000bb314000064a6300011e71400005fb5300036aa510002cc325000066b410001d321200005fa2300035f3050002292040001b2f41000344321000061b5200001c3310002252120002fb6400000b6212000459a6000026133000001b34200028a7140001a7204000572330000188a510000af31400003e3700000ac36100011e3150000b631200036723100011e10100020b7040000d9210000066e2400013e23200020034000011732600008d2300001343030000a33300000bdb610002f32040000f83010002ef6300003a43400003c5602000298a62000007b0300007c7420003c57020000be350000270b420003e320300002a20400033fb500001a32500005292060000a432100004db500000f335000004ab2100041b36000003a3300002ba3430004382400002132130001442040001c820400011ce510001b21010000664050000a036100019b32100002630300018ba5200003222100000a20300020f213000055312000120251000188a520002e2640000185a2300011a10100006b7420002b134100011e33200009a3610000667340002ac3650002e430400034733200011734300039934000003bb310000647150003c5b600000943130000b4a6100006174500011320300003ba510000cb30300040e2030002d864000005fb41000262a310000ce30400005f74500010f22100054930300005d7450000903130002f2b020002c92210000b37300002993400005582040000e13010001f1340000029a2000008d3310002f320300011e7160000933020005542050001a32030003d02040002d26200002f2b400000a33600003193410001f9f510003f02040002983030002a2314000028b53000415203000028a63000270b130004723400000b3b600003ec20500029430400029b20400049c20200009b2320000d0b3200029e3150002e933200004d7450004fd34000013d20300001fb530004bf20700001fa23000271b410003e830300029a34300043cb500001ac61200004db300000fa31200029531400001cb3400029a74300001ca640002083040000383020002892130002e03600001bc31400028aa61000216b410002332140005002060000d07320004a43040000d130100005fb610002613400003c931200007c342000285224000466f0200023022500028832400007a3520003e9b2100007a3340002843410002833310004393510002a030400003b7230001dd20500014ce5100028373100003220700032d304000466500000393206000168615000152a23000092a60000007714000073b4300027d3420002b364000019e751000242350000092a500002f3205000007b53000224b41000007a630000b4b610000bd61300006bb130001333120004ac7120000be2100001da306000068b32000114101000274304000029745000224a510000287450002723250000603500001f940300005c314000248350000096b3200027470400022033000009120300005b3140000de33000026c3140001f9f2300012e616000188a020002f23400000227420000b930100030e33200030a2240002a56300000b630100001f7450003072240003cfb430002673540002ed35000010e3120001663210001f9e400004b0b030000b3360000173360000190302000224a4200032d3600003e9b20000223a420000076140000b52050002462040002613140000a93010002ac31600029932100029d64100055f3040000e333000001b23000035a3400004c120400029862000015a2210002626500002163410001a920300025c3410001b52120001b2f5000003b7200000d12300001b1f200002c73400001bbb400002da35000021435200025935400005235000028b62100011ca410002373400004303500001ad2140000473120001c5a6000028a6300002ac332000255315000289640000066f53000114a52000007745000205a50000219b6100003e32100004432300011cf300005292040001b1e3100012ba63000298b50000282640000305304000152b040003c520200011a615000298a5100015a2060000013100000103100000373120000343630003c32030004542500001aeb21000073b530004eab40000124a130004c02030002a432100024a34300017d4030000083040000183050002db2250004fc2040001021010002a620400011ea1400028ba21000445314000066e52000246325000219a620000bb2300000883020001e2370000068b42000311350000066f54000495b21000087313000119a5300017de1000024134200027163000004d71200030e35100008530300005b212000064b430004ec33000023e354000270640000028b1300002132100023d332000298b4000011c50500023a36500006e22100024465000023a2210001523040004fa35000001d3140000f5350000223b5100015270400000bb410002373240000ff30400010432100028132100036f30400001a3510001f9e2300017df50000235354000018361000088a4200023431400019473000001b3150000173320000d0b010001b24020003aab030001cc3210001b14040002626320003012150001f63400001b73040001b2f32000189b1200006a3050001b1f340001f03500002aa30400031d3140001782130000343120004e1a6000022c36500002422100021671300022935200022835100007630100011cf3100000630200000532000000d363000223b6100009674000025863000010a2520002223540004972230000b37400003ce2210002203410000263210001f13500000d03320001b1f0100006a3700000043140001d8b31000466b020001aa2210000003610000cc34300021a313000461b03000262b6100011c10000030535000021831200021a7130000661030001cb2210001c50000000f72500003133700002a437000017d61000029db0300005530100042fa600000b0b300002ab22300011a71400005db3000017a62000008524100000a2120001c435100029834000056720300023f62000017d4020000533400004c62050002943500001c2a3200020c3430001b2a4100017d40100000a2020003a320300012b6150004eab3000017e34000001fb130000463300001aea5200005f7310002fbb01000394b1200020635400004a30100007f3400000473010004e220400001cb1400041534000020331400023362000020234200004530200014cf5000017aa2100004430200013b2210001fd3240000ec34000012730400003e3050001253040001c2a310001b1f310001482140003b23510001f83210000ebb310002b23300000967200000c03400003ae2030001a82210000d3a630001b2e320000cdb4000004aa310001b1e34000066e510001b2e510000cdb20000047a5100000a2010000664010002ae2300001f964000022464000022364000000761500014cf310001ea34100003b1020001f56500001e93520001e833200011c4040002643300003c630300007ca400001e635200034971000039722000004a7200001e531400000622100035236000015720400021962000018e21000011c501000216620000066f5100033f7210001f83030001dca5100042fa500000243010001e035400020320400019f20400018430100000922100022c316000020301000256b6100002a26000001e3010003b832100000c20300027522100015d2200000bda5300011e616000101a030001800000001f9502000092b600001dd207000088a3200001c3010004b074000042e20400043ca600002b63040000623400001d335400001b30200041c3400000ed2040001843520001d1343000188a320000f930500014c4030001fa2210000bda6100022c33200043a20300038337000011234000014cf2300005fa610000b4a53000088630000120321000041221000466f4000035020300028ba5000004da6000004525000030b36000001132100004425000012022400001032100004d7020000e93300001c73540003de30400001ca3100011cf500001b1b410004bf20400014b2040003b23410000143410000cb3040001acb5200006a3600000783310001c1313000007713000074304000066b010001f96210000513400001c171300037c204000131360000061b020001f66410003be3120001be3540003c5a300001f56310001bd3240001bc354000466f3000041e3050001f5a620000297010002592320001bb3310001ba3540003f32040001833210001b73150001bb731000185b030001b53340001823520003f0a040001b432400006110100048535000005fa310003c5330000483350000096a520001af3240001ad3650004bf20600007cb500001b73050000b4b4100017df530001a9354000092a510003c334000002a27000017ab210001520000000f334000019031200026736000024b2210003f671300009db6100043bb500003f47340001a63430004f622100012b7130001dc6400003f6a6000030430400050b2020004b22060001d863000026c3500001a33410000d3304000149301000394a5200005fb3100019f34100006530200022d720000029b5000011c4030000d37040001490000001cc3040004b32030000cf30400001836000022c37100006171200011cf2300047b26000002f3400000c320300019834300019734200019635400004aa41000193365000192354000047a4100046420300019874300039132100039b221000188a3100014ce2300018e3410002e03400001dd20300018c31400052434000038f33200014336200018a35400050f2030001c2630000066f400001f67300002a43600003ba33000018434100014ce410001813150001803130002e6b400004d620400017e34100017c3210004667300003e4b4000046235000017b324000180713000073a230004617400003c720400029d72500017935200055a35000017333000017835400015534000009da5100006ba530003436100000d92140000d82130004092210000aa32000012c3010000cda500001b263000029d7210001b16300001733540002f8303000172341000171331000064a230001703140001ae64000002432100016e35400005fa630001ac6400003c430400016c3540000df31200017173100017071400010321200016b351000064b4000016a3430001693410000b87030000143010001240000002577030001bc315000165323000164354000007a610001623150001613520004b0b1300011430100034a24300015f3250000d53500000e6a5000011130100019e7100001190000001f9e200001f9e5300019e650000092a4000015c34300015b31400015a3650000665010001c431400011400000033fb0300034ea100000a03050004a435100012e7160000f021200043826000009673000027f36000002d3200001bc33200048920300056a3300001483500005013030000b52040000b333000041db500001f9f430001553140001543520000a522100011ce2300018d6400002cbb4300012ea320001503140000b3b3000014f3420003fc6100004d130400018863000052920300014e31200001c7310001f9f4100024033000005fa0100014d34300034522000003ba4100010100000009db31000022a600003763030002c3b5400047da01000422340000298a6000014a35400014736100012fb30000459a500001482170000c63700001c634000025c20400014534300033730400037c2060001443520003947130003fd2120000ef2100004b5704000092a30000112350000363224000142332000028a23000066e3100014036500016931300033732100013f3540000b4b1300013d33400018b73100016864000034e6100000e830100015720700001fa6300041da6000011cf410000623600000bda510001dd22100025020400013835400001ca5400043c7450003702250000e600000006875100014136000005da600000362510004b0b230001373150003182210001363230001353430001343140001f6a620003c5a020002337100003833500001323540001313520003c72050000af22100005f3310003373140001bc37100017df100001c730300005b3420003f87210001da37000012a33200029020500011d3040001293650001f95010001273540001263310000862120001253540004683610001243540001f5a52000007a130001223540002fe2200001213650001267310001ee33000043220500011f35400012475400006734000024621200029ab4300012fb500002403400000a52300002b524000014c62000043034000011b33400037c2050001193410001183540003283140001163520001c1a2100011535400010a2240000d30000001496300001133650000c52250000d0a610001197410001103130003f8b4100001c7300003f8a6100000761300010d3410001b32040000332050001b2f400000b11000001b1f50000365714000284340000185b2100033fb60000283b310001af3320003812300000d0a420001ad23200010535400010433100051e3400000532230001d6a610001253130000d0b610001402040001f9105000101343000300204000408221000256a21000066f500000bb3010002c2212000298b600001017430000ff3150002103040000fe3340000ff3050000fd3140000fb3430000f936500011331300033a2120000f734300036ab030003bc30400005db500000f535200012e6200000f43420000a92120000b80000004303700003bc7040003023120000af30100012b6400001953210000ac3040000b0a600000f0334000194a120000ef341000191321000026310000262b600000b4b420000ed36500011522300049f3040000ec3410003f873400015f3410003282310001d43030000bd6140002cc2040000e736500017df40000198b02000262b300000e633100011e6500000e533100011c6200000a93520000e673100011a6500004833030000e33540002332100000e23650001146300001b25000002db2240001b15000000cf303000181305000257b230002302200000e03410000df365000047b120001af3510000432050000de3510000dd35100007c10000009430100012730500025e203000125305000066404000090210000092b300000b33400000d93050000d835400008d323000066f340000d92170004bf2050001df3040003023400002622300001f9f300000d53520002ad7120000d4354000085302000127321000466e5000025f2400005586040000d335400006f2130002c8b6200009db510003742040003fe3300000d37540004ab3600003d53120000d3b040000cf3540001953400000ce3510000dd3030000cd3120001913600000cb3520001c1a600003f06040001f950400055f305000466e020000ca3410000c93430000cd7120000c836500005f2230002b93210001f9e3000021aa6000031c2040004e434000017d5000000c63510003f83210000c33540000c23430000873500001da3050000c13410000343050003f8b210000c036100013137000007a30300028fb400000be31400014cf4000020ba6000007cb42000458304000096b120000bc3430000f93060002db2210003e7330000391b41000391a610004b32040000730000001482320002e67400004303600000b83230003b03210000b73430000b535400006b0000000b8723000066a5100015d2300000b23250000b131200000924300025b3400000680000001bc361000385b12000007213000385a620003cfb400002f2b030000f9321000061a620004e9b0400021ab1300037421200005c2100000042240000ad3540001f9f540000ac3520001af314000262b3100005b3010004e9a6300005d0000000a835400016233000001c6200000a73250000a63540002621010000a53650001273700001373310001f9e51000066e340001253700001343210000a33150000a23340001f6a6000011d350000562b010000a13400003c57300000b87120002a83120000d06400001572060000483030001f5b620000a13410000a034500009f34300009e32400004d00000004aa520003e4b600001e52050004e9b0300016d30200055860600009c3320001b2f1000009b32400009a3540000993540000983240000453010000242240003917340002c8a020001953050003d53500002c3a03000262100000191305000558a0500009134500009034100007f3500002b0b1500014c50000008f34300008e3430001043300002c133000008c35400008b33200008a3410000d330500008935400025c2030000a73400000bd62000011cf40000466f5000006c2040002b12040000863540001723400000ee23000003b0000000853320000843540000cf30500044433000037c2070000823210000813240001d6b210001f6a400000392060000793400000886500001bba600000162120000d92150000b46400004362500002532210003fa30400036f3700000f937000024531200008034300051ba600002342120000290000000280000000cf32100007f34100007e354000558a060000c134000041db30000069340000131350000262a600004c73300001f940200007d31300007b34300002200000013435000001d30100013333000013f20300037731400022d7300000793410000cda600001687100004ab3040000773320005002050002e035000001b3010000743120000fd3210002cba6000007e3600000733540001623050000723650004cba6000056db020000392070000713540000703540002e6b0300006f35400006e3340001bba5000006d3540001543700000737540000722040005586050000712070004e370300006c34100034120400006a32500006931400006834300006736500009d630000332350000297323000293b300000653430004ca2030000687430000633430000623540001f6b40000068a0200007ca600000603430001b2e500000053040001b1e20000262a410001c1b5000005e33200005d3310000df33000005c35100009263200016533000018a3610001c5704000047b5200011c50000005a33100005935100005d7310000573410000563430002ad71400005135000000b0000001c1b1300000430100043eb02000053341000052343000051334000088631000068b120001f9104000331b52000244a60000385b3200033fb210003952130001f9e520000503230004c62060000a030400004f31500002a205000349b03
  | 7 => 0xe401000035b60000018e5200001250000000060400003a710000003332000007203000012f61000007702000005a5000000a604000008102000019f5200000373200003d603000018f6200000e505000002343000019500000014e12000021605000012f6000000274300002933000001770300000d604000020221000043f50000014105000012b21000000a72000042f60000005a10000012f21000010a2100000e10000003ca0100001c703000000201000021a03000014e1300003bb60000006e65000012f3000000710000000ef65000015b4100001522100001fb50000019e03000012403000014f5300003c70200001f321000015101000019f53000006f15000018f63000001a50000022100000001604000020a70000041b40000029b40000014102000000a2100000ef6200001370500001aa60000011b54000006103000010b1400001170300001db21000027b60000001343000019e32000035a70000018e3200002660400000d70400001aa5100000174300000035400001bb5000002760300001b100000000754000012b4000000fb5400000eb1200000db54000038a50000012105000003b7000000ef12000012e63000000704000013704000008106000027704000045b5000001aa30000008a01000019503000007a02000014f5400001950100002e70300001850300001850500001a621000012e41000019e53000018e6300002eb70000028a0300000e403000025a5000003fb70000012f51000014e43000018e3000002ca70000006e12000018f3000002a605000020a31000037a0600001fa31000019f1200001d750000018f52000035b4000003330100002a10000003230200003d20300003e304000015a5100000cb3200004240100003e704000006e20000043e23000028b60000017303000014504000033a4100001450100000010000000e10500001560300002460300000ee63000042e34000032a52000009b60000014e5400001cb50000006106000019101000017a60000018105000045b3000000c500000046b6000003160400001c303000012f5200000ee4200000d603000041a50000000b60000014e32000014f13000026b5000000ef5200002db60000009100000010707000021a70000043f51000012e2100000bb43000042f6200003570500002c60300001060300000fb21000019a60000019f42000028b7000002cb70000018f4200003224000002aa03000034607000011221000012a5000002a60600003760600004670300001660300000c10500002ba6000002db50000029b50000019f54000018f6400001410100000ab14000022605000019f40000012502000012504000038b20000010605000044604000019e50000012e52000009b1400001d34000001940000000640300001fb6100003460300001840000000ef5100001e72100001471300001a221000006501000019e54000000724000018e6400000c10100001f100000019e4200001aa21000018e42000012f41000026b0400000ee12000000b62000007b31000041343000033a31000012f20000014f02000041743000032a4200002d750000033e02000014f12000014e62000012104000029a5000003fb50000006f6100000e501000002b6000000bb5100000e50400001310000003b74000000ee51000026b60000007602000043620000000a6200001710000000b101000000624000042630000015a5000003760300003f341000018f50000022a70000006f62000001a7000004533000002260400000ee5000000fb0600003f741000033f40000000a7100000d203000015a31000012f31000007a7000000ef42000020a50000001b60000028a60000019e63000018e1300001bb5100001ba7100004573000002db40000035602000011603000018f60000002b7000002a704000008105000006b3200002b70400002c203000010203000012f5300002d73000000ef0200003c000000006f32000005b43000000a7000001db03000021704000041b20000017605000046303000017b7000000e10400001ab51000019f6000001aa71000006404000012f50000038320000046b03000012e5300002e705000036a70000012e31000008101000038b3000000a703000014e64000034203000014e42000006e50000038b6000002410000000ef3200003310000000ba61000032100000018100000002100000004603000045b60000017b13000017a7300000ef53000006101000018f20000006e6400003bb40000014f32000006f5000003e354000009b7100000c10400003e75400003eb04000016b62000016a0200003d60400000ba30000006e52000015b5100003d354000021a0500002c604000015a7100002533000003d754000014b1200003da03000014a6200001170400003d60600003eb70000043f40000006f1200001c10000000ee53000042f5000003a00000000ee32000007202000007605000005a60000034100000012e62000037203000027b7000001aa31000004b43000041b30000017b60000014e51000035a60000013b61000013a71000040b70000038a7000000d621000003b3200000760300001aa50000027b50000040b5000000a221000014406000007705000011203000014f42000002b4300001e704000012400000005b60000026a51000006f13000033f6000002760400004350000002a60400004250000001d62400003b341000028a0200003b74100003660400001770500003e305000013756000006e32000009601000012e30000026b70000009a50000035b7000000ee61000015a2100002d740000004100000014e02000002b4000002870300000d221000012e54000006f40000040350000008104000014f0400000f70500003a33200001e100000005a4000002910000000650300003a732000012406000006505000011b63000011a23000001b43000015b31000025b70000019e02000006e13000010b63000000b54000010a23000012734000041b7000004610000001b330000004b7000001bb3000001cb70000003b4000000fb7300000fa2300000db1300000ba3100000da23000006f5200003ba7100002725000000310000001fa60000002b21000013b31000032a70000038a2000001a100000016703000000b7000002160600001360500003bb5000003e37000001e70600000ee54000011606000000b7200001ab7000002ba5000001060700001075600003760700000610500003230100000e406000036a6000004030400003200000000e40000004070400000f76700000e73400003834300000d76100000cb4100003874300000ca61000033e34000033e4100001ab40000000602000006f42000002a40000013b4100000f704000038b40000013a70000005b10000006f1400000f60600000ba60000044100000028702000029b60000037354000033f62000036343000001602000011b43000037207000037754000040750000036743000010b43000018e6000003533200000bb61000024b6000000ba71000043e5000003573200002f000000016605000042e6000000bb6000000ef60000034341000014e0400000fb43000034741000006e1400000db43000006e4200001022100000160300000ab5300000aa7300002c60600000ee3000000470300000f72100004534000001db40000014e50000032321000030350000045b40000005b30000009b23000020100000009a7300003272100002b000000026b03000028b4000001210000000b75600004574000000ef6300003134300000ef6100003174300003a10300001e605000033503000033e3100000cb21000008b41000040b04000008a6100001db7000000f604000007b52000000725000007a40000007a72000006f3000001160400000ee65000034a21000020604000021a0400000d70700003e70300000db5300002973000003e360000030343000004704000027602000006e6300000975200002160300000ba4100003074300004010000003363000003f70300000d60700002f332000030b3000003264000002e35400002f73200002900000003eb05000032a7100002e754000037204000030b4000003760400000bb3100002d341000008734000037100000038b70000032a6000002d74100000bb50000007745000032a4000001162100002c34100002c74100000a70400000cb3100002800000000110000002b32100002b72100000460400000ab4300000f703000005b62000045b70000006b50000005a12000019f5000000935200001ba70000028705000015a60000009b4300000f30600001fb4000000f100000006e15000003a2000000ab70000001703000000714000019f0300003872000000ee6000001910000000640600001770400001570300000bb4100002a31400000d10000003f10000000f32100000731200002a71400000674500003e770000007b12000009a70000005b5000000575600002300000000f707000029321000033e6400002972100000ab13000024b0300003d60500000bb2100000d605000043e40000025b50000033f5400003e303000018e20000043e20000042e50000025b30000009b13000042e30000027202000028a7000001db50000033f5000002120300000b721000022000000005b70000043f20000028313000027343000040703000042f30000028713000027743000038a3000003f303000026314000012e60000026714000013606000004705000034a03000017760000004b62000000703000004a72000009b7000000a603000008b21000007b32000037205000020a6000002aa70000025332000024341000005b3200001cb0400002573200000a621000011607000024741000001702000003a70000044606000013703000002b51000002a71000004605000043f01000041a4000001d000000042f0200003350000001d35000003b100000009a21000032a61000037a0300002333200000ea50000018b3000003e705000023732000006f6400000475600002f10300001eb70000018e40000006f6300000d606000008103000019f02000025b6000000374500000fa03000006e61000040b6000001ea7100000e702000006f65000032a5000002ca03000005a3000002234100000062300002f710000033106000005b4200003771700002274100001fb60000006e3000002b102000041a7000000bb40000021354000001b02000001a72000021754000000b13000000a7300000922100003e76000001660400001d70300002db7000002e704000003a3000000ef4000001fb7000002034300001f343000002b5000002074300002c10000001f74300000b321000004b3200001bb4000000870200004030300001e35400000770300000610400001d34100001e75400001d74100002ca21000003b2000000d70300000aa21000026b21000001750000002b3100002f106000019a5000000072100003340100001060600000572000001e70300000130200001620200002610000003fb03000019402000033505000014e0300001840200002a60300002820300001aa40000018f40000043b0100002860300000cb40000043e30000042b02000019e41000019e13000018e45000006e60000042e40000019e60000018e53000006400000001a60000012f4000001fb3000003460500002b106000004b42000024a6000004510000000e500000006f6000001ca60000005100000041a60000013604000003b30000033f6500001c314000006f4300000f607000033f3200001b32300000030200003f34000001c71400001b723000020b7100001440300001fb21000002b41000001b3200003350200000aa70000033e60000000b43000005a70000006f53000032b71000000621000014e14000018b5000001d74000001062100001a332000006b30000003b6000001a732000027a5000001cb0300003eb0300001d303000000603000023103000006102000011605000032b0100001bb60000028605000006502000019332000018332000005a20000040b03000019732000037a07000018732000000705000014f62000041b60000014f03000007b70000041a20000010703000024a61000027703000031b43000012000000005b2000001d100000017354000001b42000012401000017754000006f20000000b5300000022100003b703000019504000019e4300002c22100003da70000018504000018e43000015a40000012e3400002c621000016343000012e4200001d321000017b0300002632100001532300001674300002573000002630400001d721000012e50000030b4300000f60500002a203000015723000044603000014343000026704000028a4000001474300002c60500001eb21000007a6000002fb3200002eb54000011000000038a60000020603000018b20000045350000010000000014500000005a72000038b50000019e6200001ab71000018e1200001334300002db41000013743000012e20000000102000004a7000000062500003bb7000000e000000045750000001b7000002cb41000023106000005b40000014f5000000650000000e40200001170700002bb2100000ba4000001da6000000ee34000021205000011a2100000ee4100002db30000034604000018500000012321000007b40000030b50000012721000037a04000014e6300003f74000001410000001db6000001da61000029b70000006e40000046b70000027a70000009b03000015b7100000c00000000ef5000002ab1400000aa60000030750000000605000028602000012503000012e3200001ca7100002765000001da70000009604000005320000011354000029b2100001175400001031400002b10500003eb60000010714000019e6100003b303000018e15000037206000004a02000027a60000000a60000033e5000004460500000f354000033e3000000e312000015a7000000d35400002d350000019e4000000f754000022a60000019f5100000e712000018f6500000ba7000000d754000035703000033f30000003a60000012e61000028b13000024b71000027b43000019103000026b14000018103000002a6100002e10000000ee0200000bb7000003ca0200001e32100000a00000003760500000e50300000ee31000008a02000023640000025b32000014e61000024b41000027702000007a0300002da7000002260300001da4000003422100000170400001bb70000034621000000715000014f51000041a3000000c332000033f0200000a60500000c73200000f70600002d330000035702000014104000011100000014e60000023b3200000ee62000017a71000019e52000018e62000008000000007000000001a62000037a05000017b21000032603000000a6300001da50000036605000014a61000007b60000022b4100000b343000012e6400004670400002820200000b743000024a5000000bb3000001910600002e706000005212000017604000021b54000024a21000012f54000035a40000013603000014e5300000970400000962100000a31400001aa7000000a714000012102000020b4300000ea6000002310500001fb43000013b70000009314000006a6000000ab6000002b70200000420200000971400000640200004460700003fb6000001eb5400000500000001db41000013706000040a50000014106000011b71000006e45000006e5300000ee4000003660300000ee6400000b100000026703000007331000023101000010a0300001772100000da0300000970300001940300002422100001b730000007731000018403000043e0100000ef54000024621000025b40000036100000042e02000019505000025100000012e51000018506000033b02000033e40000030b60000032b0300000bb7100000e10100002b701000009603000002721000002a30000002a60000035603000043f30000030100000042f4000001fa3000001cb1400001210600001bb2300001440400003fb40000017360000019f65000018f16000020b5100000da2100000ef3000001fb5100002d10000002d34000001ca50000038a4000001732100001450500000633200002010100002120400001f101000018e50000006732000035605000005343000029b30000006b2000002160400000574300001ba30000019f6200000c103000018f1200002062100001ab3200000400000000ee52000012e4000001ba5000001510000001e705000002b30000012a6000000a100000002b10000019b32000006504000006e43000018b32000015621000019f32000018f32000014f6500000200000000072300001f72100003d10000002e60600001450200000e106000043100000021100000010704000012402000042100000027a02000017b54000024a70000014f63000014f6000001940400001840400001c604000011a03000012505000002a7000000610000003e10000002630300003b340000010100000006e62000002a50000016b4300001ab50000009303000041b5000002672100001c304000015b2300001c704000014b43000014f43000020a2100001fa61000034606000046705000030b7000002460400003bb03000019105000018106000019e64000018e1400000c106000000601000009a61000012f6500000232100001ab41000013b43000009a60000004343000000000000010604000004743000023a0100001a101000019e1200001cb60
  | 8 => 0x401000000e34000000e42000000f60000000321000000721000000503000000e32000000e61000000e64000000f54000000102000000e51000000106000000402000000505000000f65000000f30000000500000000f61000000b21000000f21000000403000000e40000000105000000e63000000e41000000f51000000100000000f52000000e21000000502000000504000000e52000000e10000000f41000000104000000f31000000f53000000f40000000e60000000e53000000e31000000e62000000e20000000f10000000b40000000a60000000e54000000406000000f20000000734000000f50000000b10000000f63000000f62000000e65000000b20000000f64000000103000000e50000000f32000000f42000000101000000501000000a50000000506000000405000000400000000e30000000404000000f34
  | _ => 0
def Z_I (s : ℕ) := bar 112 (Sgen 112 9 xs_I PT_I) NN_I (idxGen NN_I HT_I) id pool_I s
theorem z_0 : span (Z_I 0) 0 0 = true := rfl
theorem z_1 : span (Z_I 1) 0 0 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_2_0 : span (Z_I 2) 13 0 = true := by decide +kernel
theorem z_2 : span (Z_I 2) 13 0 = true := h_2_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_3_0 : span (Z_I 3) 99 0 = true := by decide +kernel
theorem z_3 : span (Z_I 3) 99 0 = true := h_3_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_4_0 : span (Z_I 4) 150 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_4_150 : span (Z_I 4) 150 150 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_4_300 : span (Z_I 4) 150 300 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_4_450 : span (Z_I 4) 36 450 = true := by decide +kernel
theorem z_4 : span (Z_I 4) 486 0 = true := (@span_join (Z_I 4) 450 0 36 (@span_join (Z_I 4) 300 0 150 (@span_join (Z_I 4) 150 0 150 h_4_0 h_4_150) h_4_300) h_4_450)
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
theorem h_5_1950 : span (Z_I 5) 128 1950 = true := by decide +kernel
theorem z_5 : span (Z_I 5) 2078 0 = true := (@span_join (Z_I 5) 1950 0 128 (@span_join (Z_I 5) 1800 0 150 (@span_join (Z_I 5) 1650 0 150 (@span_join (Z_I 5) 1500 0 150 (@span_join (Z_I 5) 1350 0 150 (@span_join (Z_I 5) 1200 0 150 (@span_join (Z_I 5) 1050 0 150 (@span_join (Z_I 5) 900 0 150 (@span_join (Z_I 5) 750 0 150 (@span_join (Z_I 5) 600 0 150 (@span_join (Z_I 5) 450 0 150 (@span_join (Z_I 5) 300 0 150 (@span_join (Z_I 5) 150 0 150 h_5_0 h_5_150) h_5_300) h_5_450) h_5_600) h_5_750) h_5_900) h_5_1050) h_5_1200) h_5_1350) h_5_1500) h_5_1650) h_5_1800) h_5_1950)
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
theorem h_6_2700 : span (Z_I 6) 150 2700 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_2850 : span (Z_I 6) 150 2850 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_3000 : span (Z_I 6) 141 3000 = true := by decide +kernel
theorem z_6 : span (Z_I 6) 3141 0 = true := (@span_join (Z_I 6) 3000 0 141 (@span_join (Z_I 6) 2850 0 150 (@span_join (Z_I 6) 2700 0 150 (@span_join (Z_I 6) 2550 0 150 (@span_join (Z_I 6) 2400 0 150 (@span_join (Z_I 6) 2250 0 150 (@span_join (Z_I 6) 2100 0 150 (@span_join (Z_I 6) 1950 0 150 (@span_join (Z_I 6) 1800 0 150 (@span_join (Z_I 6) 1650 0 150 (@span_join (Z_I 6) 1500 0 150 (@span_join (Z_I 6) 1350 0 150 (@span_join (Z_I 6) 1200 0 150 (@span_join (Z_I 6) 1050 0 150 (@span_join (Z_I 6) 900 0 150 (@span_join (Z_I 6) 750 0 150 (@span_join (Z_I 6) 600 0 150 (@span_join (Z_I 6) 450 0 150 (@span_join (Z_I 6) 300 0 150 (@span_join (Z_I 6) 150 0 150 h_6_0 h_6_150) h_6_300) h_6_450) h_6_600) h_6_750) h_6_900) h_6_1050) h_6_1200) h_6_1350) h_6_1500) h_6_1650) h_6_1800) h_6_1950) h_6_2100) h_6_2250) h_6_2400) h_6_2550) h_6_2700) h_6_2850) h_6_3000)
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
theorem h_7_1050 : span (Z_I 7) 150 1050 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_7_1200 : span (Z_I 7) 150 1200 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_7_1350 : span (Z_I 7) 47 1350 = true := by decide +kernel
theorem z_7 : span (Z_I 7) 1397 0 = true := (@span_join (Z_I 7) 1350 0 47 (@span_join (Z_I 7) 1200 0 150 (@span_join (Z_I 7) 1050 0 150 (@span_join (Z_I 7) 900 0 150 (@span_join (Z_I 7) 750 0 150 (@span_join (Z_I 7) 600 0 150 (@span_join (Z_I 7) 450 0 150 (@span_join (Z_I 7) 300 0 150 (@span_join (Z_I 7) 150 0 150 h_7_0 h_7_150) h_7_300) h_7_450) h_7_600) h_7_750) h_7_900) h_7_1050) h_7_1200) h_7_1350)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_8_0 : span (Z_I 8) 73 0 = true := by decide +kernel
theorem z_8 : span (Z_I 8) 73 0 = true := h_8_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_9_0 : span (Z_I 9) 1 0 = true := by decide +kernel
theorem z_9 : span (Z_I 9) 1 0 = true := h_9_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem base_I : ∀ s : ℕ, HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282346559300678426203636881011245056 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) s → 10 ≤ s := by
  refine prove_base 7 112 9 (fun x : Fin 7 → Bool => (340282346559300678426203636881011245056 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) rows_I xs_I pool_I NN_I HT_I PT_I
    ⟨(fun i : Fin 7 => (0 : ℕ).testBit i.val), (fun i : Fin 7 => (42 : ℕ).testBit i.val), by decide⟩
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

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282346559300678426203636881011245056 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t := Leaf927.base_I

def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [1, 2], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [0, 7], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [8, 5], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [9, 4], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [10, 6], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [5, 6], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [3, 4], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [7, 13], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [14, 11], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [15, 12]] 16

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282346559300678426203636881011245056 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_108007__k10

theorem PEqualNP.Outside.V_meta_108007__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282346559300678426203636881011245056 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282346559300678426203636881011245056 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_108007__k10.upper, PEqualNP.Outside.V_meta_108007__k10.lower⟩
