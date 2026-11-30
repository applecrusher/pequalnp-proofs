import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_108183__k10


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

def rows_I : List ℕ := [7, 7, 12, 12, 13, 13, 14, 14, 15, 15, 16, 17, 18, 19, 19, 20, 21, 22, 23, 23, 24, 24, 25, 25, 26, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 34, 35, 35, 35, 36, 37, 37, 38, 38, 38, 40, 40, 40, 41, 41, 41, 42, 42, 42, 43, 43, 43, 48, 48, 49, 49, 49, 50, 50, 50, 52, 52, 53, 53, 53, 54, 54, 54, 64, 65, 66, 66, 67, 67, 67, 68, 68, 69, 69, 69, 70, 70, 70, 70, 72, 72, 72, 73, 73, 73, 74, 74, 74, 75, 75, 75, 96, 96, 96, 97, 97, 97, 100, 100, 100, 101, 101, 101, 39, 71, 44, 76, 45, 77, 46, 78, 47, 79, 80, 81, 82, 51, 83, 84, 85, 86, 55, 87, 56, 88, 57, 89, 58, 90, 59, 91, 60, 92, 61, 93, 62, 94, 63, 95, 98, 39, 51, 99, 44, 39, 45, 39, 46, 102, 44, 56, 104, 45, 57, 105, 46, 58, 106, 47, 59, 107, 56, 112, 51, 57, 113, 51, 58, 114, 60, 116, 55, 61, 117, 55, 62, 118, 80, 81, 82, 98, 71, 83, 99, 76, 84, 71, 77, 85, 71, 78, 86, 102, 76, 88, 104, 77, 89, 105, 78, 90, 106, 79, 91, 107, 98, 104, 112, 99, 105, 113, 102, 108, 116, 103, 109, 117]
def xs_I : List ℕ := [0xe38e381e723c3ce383bb33335accf8e38e039c870738e06eccccd6b33, 0x249fc0f27ce4e4fc0ebfc3c39cf0c003f03c1f38383f038ff0f0e73c3, 0xfc0249ff90ff00249fcbfc03e0ffff00003fe03fc00003f0ff00f83ff, 0x492fff24804949fff543fffc00ff0003ffc00000003ffc00ffff003fc, 0x9244924927ffff492013ffffff0000000000003fffc00000ffffffc00, 0xfff9248048fffffffffd555508557ffc0000003fffffffff000000000, 0xffffffffff9292924826aaaaf7aabfffffffffc000000000000000000]
def pool_I : List ℕ := []
def NN_I : ℕ → ℕ
  | 2 => 0x2
  | 3 => 0xa
  | 4 => 0x40
  | 5 => 0x174
  | 6 => 0x4c5
  | 7 => 0x3e5
  | 8 => 0x44
  | 9 => 0x1
  | _ => 0
def HT_I : ℕ → ℕ
  | 2 => 0xe83a6c218458cd7e
  | 3 => 0xeb1e934edb9bb4a7da878d79cadd28d0c2a34c43bf8a10e7aec663ed7785cdcc3b677e892cb06857
  | 4 => 0xfe5d1cedfae28dbbf2d2c2a6f0f6bb66f09076a9ee1160e8e792d206e66f239ee414ba5ed6025c7fd4fa6804d31f38edce6492e6cd135ed0ccf2fae3cc4d611cc71c86ccc62bd1a6c5ad35fbbc8feef5b8bd8947b24b5a74a18384f59a3f19399965472698e72e3b949bfb41937548b48e6333a086337313823437eb7f2faaa6763e05ac6acfc04468f26c0568bc9c806850fa5962c2e3bb5cd3569559aee1865991ac405502ad304f5891f548409baa44957723414d534e3fe0bde03d8008803b4563d635082a31301ad3102ec8c70f2b326dac24bf5aa8239c6bb6209406931eb9fbea1e0a3b38186e93f918024a6a15d05eab12b7234f0f20c9ec01c7b0ef
  | 5 => 0xff18b282fd8e5134fbdde339fb56ca45facdfbdefa170b05fa1688a3fa15b743f94e0e87f8e2bef1f8c2e317f829c961f75cf617f4fed7e4f4513286f433fd40f39691c1f2ed6e33f2b305c1f2abb238f295d07bf2032840f1d99609f0f6bb66f03b6b01ef8f7440ed931a29ecec214eeceb09b1ecc2f1b5ec951f77ec411cefeb140468eac367dae8e2ed1ee8b83c98e848d384e832f767e7f47db6e6a25b17e5d3b719e5b93f7ee4fd81d3e4c4ec3ae432b441e3f2a733e3bb2741e369c0dfe2d1ea7ae25f51bce106834ee0d72ca8dfd5f3e0df39ae41de576e9cddf9eca0dd87647ddd6a2f37dcd11b31da9111fad9fe60c0d7fa4126d6b4f9ead58e8370d50ce22ed4f14282d257aab2d1fd0b84d1c0a9d2d17edb84d14e1de1cfa7d83ccf2f2cd7cec663a6ce836f03cb3612edcb3013bacb0e9779ca358eb5ca07af40c96b180fc85ccdd7c80b64d0c78f1f60c6b5b0f2c61a0d90c550b5e2c5372a58c3c45020c3630ab8c2a8a3fdc1fbb228c1e848e0c1568802c00738fabff87e1abf83e878bf1de6cdbee276ccbdfcd2a7bdf301e7bdd7d95ebcd141eebc735f85bc40dab8bc080028b7e7b359b795546bb6bee1eab65c9b69b5c02cc7b47ec859b4629419b229e424b12eb177b088c55eb08596b7b00b8914adfa5436adf734c2ad2d1c40ad262873ab406e70aac4f62ea9dc8e3ca9459a86a9286540a9258698a8db6064a81cc917a7c5bb6da774eeada76e960ca75e023ca60ebcb3a5ea0e68a023859d9fbcd70d9fb7cfda9ef1df7f9ed354669e46092f9e1db9009e09eb6c9db216d99d9990599d7844f69cca896a9caea4a99bd60f999ba9aa529b6dae0d9b5dc1f79b46a51997e65b2097c289869799878b9681c0d395f99bde953d59ca940bc5ad940b8fb193b0c01e9367aa7d935fec6292233c03919e9ec1916e80ce90ea029b90a4fb298f929e938f3374cd8f0ffe068ef2c8c08e6333a08e154b068d7513ab8d33f6c68d16c1808bd032738adeff978abc5a498a0c635988e1f5f0877a416c872207e386167a5485cdcdf1849ee331849db7e682f8b86481d03218813e7efb812c11df80cab34b808883278033e08880001f877fca763f7e5f800f7e2feb437e207ac17df5c62c7dc4c6ed7cfbb8d37c9ff8987c97e46e7c446c667c324e267aabbadb794aa398792a4fe278644d6a7744fee9773129ea7696a02a7651f07b763e05ac7613dfe774d7e707748280be7426dfc5705bac5a7047297c700eb5ee6fb78da36fa6283e6e1aefc36d2754506bf156a16b9ba65c68ab6275688a9c7c678ad29366f558386646f7d164693d0d62f57a8862ea738062bf18796274060a624ddc4f619e75e760e86ea25fc830c35f9875325f693f705e337a225d75f3675d1409a25c95bc505a723aee596ed21e581bb4ce57cb16b457ad48d65758a6c6572f056c551cad7b550a430f54eac46854e5ee8b54a05e415459553e53774aa75337428852c5ef52525f056b5185cd30515b3b4850c9491e50b9260c509c062c4fd9fa394cca2e5e4c77bfc54ad863064a427fe74765fb7d463cc7ad451fa8a94491a49143c754c142512eb840272fae3f01d0ec3ea874743e3743e23d8008803d2448143c0e7e473a82ac0039ad6a54388fa219385ed5f1372ce82136dda14936b39ad9367c54993633ab843605dca3340d476932696b66320acdb131fcfb8731a62587307c4bcb304854802ffc7fb52f988ef72bed530d2bdd04a42b4902012b13dea92ae18be52a3d3b892a2aed8d290584a52888d7a9276757e0269f32a62599158424ff1a202491210923ba4c03233d94fc2198e8c92191a54e2175fe9721342be120f0f4981d973f3d1d7b0cfe1d3dca221cbd4e1e1ca6e92e1c89b3e81beef1021b6d14671b385c2b1a8d71fd16e6bca516c66c2415ee967e159481c71409534b12606bf5123bb69c112d49591062b2cb0f79646a0f5650b70e1a30ab0dab61540d9967660d75f7730d2405dd0b12d0ff0aa576ff0a954157060f1b44060cbae7060a189006023ced04926dc602f34b5e02e9ee460263e0de01ff48bf01e2137901c7b0ef01c0c0c0
  | 6 => 0xffece417ffd6c4ffffd1271cffcee95cffa38febffa24214ff7cadecff0b8e0dfefeaff1fec9c4fcfe9653e1fdc27ad1fd56ed96fd4a4298fcd8b3cdfc5372cafc2f2b92fbf99ec3fbd69f63fbcbf52efb691c6efaf94789fad7182cfa98dd03fa6f2321fa5ea157f9f88ccbf9ec62def96b9857f916df6df8bc3f98f85b03b5f8596dc5f8284494f7e750f6f78e849bf75cf617f725263df6d645bbf6b2bf32f66f7bcef64e5380f5d20d02f5caf2e5f569096af52376b9f51beb13f45a4ed4f4513286f4342f51f40f3c5af37eab35f37752bcf35e6eabf3516bb0f34ea9f0f33d90f6f31bf932f2fd247ff2d4e9a6f2a01082f279754ef2678c0cf25c4008f1c94cbcf16a879ef1271aeef0ffd747f0e99be4efae55b8ef69fce9ef28cc3feec07710ee6c47acee691babee2d2132ee0d08efedd99388ed633e35ed587604ed3e0e81ed21ab9decde6861eca7fc55ec9a3211ec83e56cec509723ec4bb15aec0d373fec08b59febd14addebcfd4b4eb3d33a0eb136d83eac367daeab3e0faea3b3595ea081775ea0438e5e9c6d0d1e99c1c04e992d53fe94662b4e918ce1ae8f7ba34e8950cc1e84b2be8e7f6c17de7d9ab51e7d24705e78793c3e7001affe6cdfd7fe6b526eee67147cbe64c8901e62bf480e5cd4a56e5bae018e574af48e5359ae7e52bc4a3e52ae960e4e4503fe4e10dd8e4d412cae4353ddfe41f1787e3e44b19e3daee01e3a41681e3909e54e3856440e3585142e354e099e34b76dbe2d65a99e2157ff8e1c12a2ae17c4a02e13917ede13557c1e13031f9e1161dece0dd3cd2e0da56b3e0bdcac1e012ff90e00f4bf4dfb319bedfb03707dfa29fcfdf549d4bdf17f214defb6bc4de56c413de529404de39a928de096c2ade0308eeddf9eca0ddd9d028ddd7127eddb07513dd87d3b5dd4d71f8dcf62222dce01834dcd11b31dccee2f9dc850221dc154f90dbbefb9edba6b62adb8d63e3db85cbcddb6359cddb62c226db3129bddb215753db1341b8db06b703db069338dadc6d83da648069da0819b8d9e52480d9d3beb1d99f02b3d989de01d981b4a5d9806c9ad94452aed8f90fced8ec385cd86229e9d85ed8c9d8241b10d819fd56d7dd4aacd7c69914d78e6517d76f67f0d71e3986d7010440d62979d7d5f6f88ad5dd1d06d58ddf1bd55e5027d552a032d5423246d524fd00d4f4903dd4a1cc15d4748923d45dbe6ed43470e6d3de6df3d3b8738cd3870595d331f319d30126f1d2ca95c9d29ec3f4d1f3e602d1d0acc7d185912fd1175a51d0b85235d0839d05d05042bcd03b1417d01c0d80cfef4ad8cf5b2fe4ced98ea2cebdeef6ceb0e5fdce24b5d4ce1e63b1ce189e51ce01f6e9cddc0971cd9cd5f2cd968f64ccecc30accad1eb1cc7b61f8cc5853accc1994facbc90726cb3612edcb1aca55cabed806ca5fd7dbca5e7321ca573bf3ca154aa4ca04ee01c96e77c2c96b180fc9065cf4c8d8eecbc8c108e2c80dc7e6c785a998c6b4ca54c67f1bdec583dce5c559d230c5027ea8c500581cc4e2488dc4ac6c36c3ea99b5c3e5b020c3c45020c38ab6b4c36bfb18c31775b0c2f84a2ac2f7c52fc2f57a2ac2eef63ec2dae616c28475aec280f76bc26a0afac22b886fc209a8e0c1e848e0c1b19c2fc1442d62c12761efc0c6f3a0c09c3d1cc02d0eddbfe7013ebfe3dd69bfd8233ebeeaec60be9d1996be6a9bf7be655173bd90fc94bd04852bbcecac38bcbd5997bc6cc3a2bc4e3905bc231f63bbd7b569bbb4f554bb9ce78dbb7e20d5bb2d8550bacdf443ba2e6ddfba15977dba00c649b9edb383b9d3e56eb9c86d4fb95094ecb8f05001b8b4bbd6b8a59917b85d2367b7e6670fb7e5ca60b7daa1aab7bfae5bb7a485d2b7659225b75bb78bb6f2061fb6d01cdeb6bdc409b6a93229b69b6378b68d2e5fb652add7b61b486cb5fdeb7db5d57e7eb5c5bfe6b5746d11b497f7ebb487bfceb483b046b47ec859b479fbe9b420d777b3fff60db3ff9221b3b2e219b37111eeb348aa72b3426f63b3337a9db2ee35eeb2d35ba6b2b3e63ab17d9196b15bd534b10f3049b098d7fcafbb7de3af3a7fa9aecdcbe8aeba0edcae58a274ae553351ae15be80ad93bf79ad2f44c1acde079cac8a97daac84c5d3ac815bbbac7bdfdfac321782ac2f420cabdd943eabdc468eabbaa6f8ab5ead76aaf8af00aaee4db5aae5a010aac283d6aa77b59daa6f3ca2aa5c17cfaa3f7d8ba952cb1fa922c064a9058b1ea8f308a6a83fff84a7c656dda7a6b0b2a7989225a75a9365a70aa984a6d911c9a6ae700ca641b5a2a6282a18a61e0a8ba547c7ffa51f6c97a51e9cfea50fdca4a50d1ae4a4523b57a4118baaa34e74f6a31246faa302bbc5a2ecb1e8a2da16a2a2d46753a2a80cd8a20c1547a2081cf4a1e8c83fa1c180b1a18b6129a17d7753a16fc234a1538ff5a13c1c5aa10bc3b6a0dcd7a2a0a02ee9a03f9ea79ff75b549fdb69279f45975e9f2a1bd99f0421729dc8a1a69da2aca79cf8ffe89ceb297d9cb27f5c9c6790be9c5811759bf482ff9bd60f999b9535a29b7013399b3fe9469b205c809b0b80e19ab3e3189ab2e5719a54814f99be36bc99b532719989838199696d2e99644c37993302c89927b75798d8b31998d0873c98be8bf39856970898494899982eefd297ea6574978ba68a96a6fa6b9645f1e79638eeec963139ef962d7fed961a4d3c960a85ec95f241c295ea36fe95af27b395a2bc0d958d88b0957656c6952a6e6b951498499513518d950767909505cc50949707cf947abe6d94325eef9429089893db4e5c93c3b9f093a1add693416597923ffd4a91fafc3191ecfa4291e6e331917fcaf49171ea5d914ca47f90fc88d490f46bbc90b3639e90611a5790572a26904e2c8e902df673902863169028132b90272d84902346fd8faa3dd08f9583728f52400e8ed6649a8eadb7258e936ab38e6dc44e8e679cfb8e1e1c008e1728338dfcfa798d7d6c928d5556c68d5083868d3821808d3456f18d33f6c68d21331a8d16c1808cc527f78cbb01148c74021e8c5a16fc8c2002328c12a1868bf56c408bd590418bbca2f98b922fa58b5d73a78b43af8f8ade44b98a672d618a5e7bbf8a54018a8a369a468a19650089e79e3b894779a288f8ec1d88e803b988d2d5f3889bf9ac88503311884cb61a8842cba788356b2e8829f1698802459f87ffe7ea87f58ef187c671f287befdc987100c6c8700a33a86e7caeb86e36df486cdcda186cbce5586c2713d86aebca9868dfc288653e738863c63d5863a92198619a229859cdee785837732852e759a852291ac8517dd9f84ff654684a3a7c1848906bd844e9add839ea4718396a53a83827bec83191dd483085b3c82d07171827a01b08253368e81da7e7481a186b181a05b668146ede08142a6f2813a1740812c11df812c03b480eeb45780d2829480c8e99c80be95ba80362add7fb666357f9a7a657ed2d5987ea67eda7e9458587e8a90197e4a45627dff94207def8e017deae92e7d2691837cbb41ed7caa7ea57c9b66137c8685ef7c12f39c7bf984277bce6cd97b635f0b7b57c3c07b3579137b08008b7ac76a6d7a975fbf7a7844e57a6ac51979f7276179f6e6a879ee34f279d6b08d79c00112799a87ee794f7376794156137928ba8f78da1820788baae9788a874b787f1eb4782c2c837829b582780c803c780a2ce077fa63a977ae5e5b77978ad777558b4d774fe93876fe10e076c5f12f76a9d13176a0b981769971fe76928ddc76445ce6762cf362761dc85475b2190575966b9175643d2c7559c07574fc8f7174d1908574c6fe19743eb68c7433cd6a741e06fb73fae20f736a8a467361754b734fd17d731204c372856494725f808e71da8a8771c4803e71c0c86871a2c624718d6388718766be71574aef71419d097111ab5d70c38cad70a95d54701e9cef6fdd03946f73ab436ede34116ed7ae8b6ec569c16ea55a2c6e87fefb6e73491e6de6d7316d90cdd36d3a85846d219fd26d1cbe826d16160f6cbb701a6c9f5c896c9b37cc6c41b7c06c2885886c1e591d6c05f8886b4bd07c6b27b29f6b15b2a06a9f1e6e6a29441769843a176966614568d604cf68d423e068729a76685cf8a7682a9e0667d6371c67c9cbc967b46b32679da4c7671b9aa9670127f166e58cb266503d346604a94865e7426e65c9f74965be0315658d3ffc655e2638652ff7b665071b6664df064a64cc1fcc64cb899e64b09a59649ee2b7649b13fc643a372d64304816642639da63fba99a63f918df63b098d163ae76dc63499b51629bad7d627d225862668de7625748f0622f7ebb61edaea361d26f9c61a324456124e04860c204ac60b634936088d41c6042a8655fed17005fdf9f715fd97b5d5f8d5b225f52da005f0f67d65f0aa29f5ef1a0e25ed8178e5e66a1255e0617d45cf51f265cc772755cbabedd5cb71ff45c9b18b25b91ed6e5b361da25ad820a65a9c0bb05a2d59a65a16ad225a0a262f59ec3fb65994dd375984c7d15969c9e6596521a65962d619589e0b92584456b35800269657dd223b57879fea571d599a5704dfa756302dae55d9d22655992cce5539b308551e584e53805b38537676a5536a667d534b95d052f85bbd52ea89cb52da1c2852a9cee752a79bc05277d30d522f0b3052197b87521039bb5203a11151ed67e851885d57515bf8be515b3b48513fe7a750fd209e50b01104509727fe503e7bcb4f6b2da44f61a8eb4f0e95e94ee959ef4ed6ef834eb770dc4e3ae0064e2601b24e1eda0c4e1854104de0323c4d620a044d5dfb494d43f71b4d439b0b4ce354d14cdc9db94ccc35294c929bc64c5383f24c1e307a4c19e9544bc175374b9dd82c4b3503324b27e7bc4b161b6f4b10cea24aadda194a97240d4a8e33ee4a8823474a6aea6149f6e52a49ad5dc549a78143498f387c49715fe5493ddea2492a1648492938de48b821f0489985c74870df7c482bea4c47b090284799018f47706a634743e042473b8db446fb59024688fe8546856928468126f94668cd37460539f5454070e04536f64b4517aefd44c365014454874b440f2c5b43c7d79d43c1400f43a5abd2438945f4436505ca431302a64285225d4249bec6422c89804223dbee4132a7f140c9f84140a91b1d40a5a4c2409ef06a409da85f40483d574012abff3fe083243fdc8cf43fd599273fb9a2543f3f94b13f1ad45f3e5e51053dab2e743d29d32e3cf44fea3cbffb123ca2f8d53c22d7bb3c0fefb73c04746c3bf50b3a3be59d963bd7d5f43baf31e23b7ec0593b633aae3b37db513ab9edbd3a82ac003a36c10f39c6017c392169c1390d3a1739050ff438da1f94388572ba38750caf38606cce385467de3849a68637e6e5b237d778a637c9b06c379469e236cd15ce36b39ad935c6ea94356ac6db3507347334b3cb29341fd1c63409fecf33e044c933b4c20c337ef81933628318333f9a96333ad7c3328d700f3276ccf032313a9831cfb7be31b34b7c318d05ec314759db3110e2cd31059f3c30feab6f309296463080474d305439ab3049010d30220a802fed26532fd289172fbb8d4a2fa884722f7dcd822f44137b2f2046a02efc46b72e704cf02e4694d72e0f065c2df75c892db23bcd2d7eef4b2d7b2ca12d4b44bb2d1e1d822d00e83c2ccc83652cbe129c2c7fba132c6410a22c40efc62c01e2792bce7a6b2bc962c62ae29f4b2aaf88d52a81db2e2a70d2ff2a6259752a48f83f2a09a72229c92c2929be0a6329b24f0b299519c5290ea0f3290b2756290584a528b76a1227e6e88227a84ed6276757e0275462a1272dc76d26f55f0326bb006526ba73b7264bb2ef263347c62623ce8c261ed9bd25ed5b2925d6dd8f25a9b118255e0fd72515ae7524e08b1d243b60ef241df18223da955c23759a9a236b74ca22ea067022ba235222ad467422abd762229f4d7f22674bc422508d8d224ac115223e2fd321ffbcb22193c48921721355210aef482040387c200d8bc6200a1aa01f66bc281f65c1f81ed3cdf01e9c5cfe1e50cf541e3637b11e260f351e0555ec1dcc901a1dc88be01daa6a241d973f3d1d86f8771d6fe99c1d2a660d1d1b27421d1b1db31cff7e071cb498fa1c8c07c81bd9f4b21bc3b10f1b720a871b6ffebf1b6d5e461b42ab0b1b28124f1ad5c15b1aa971011a96e1d61a9294d41a5a43cf1a30361f19abaddc19a9f37f197f593319054b9018f43bea18a9a92f18a500d11883ae84185655f91839b65f17e412ad1790157d175af5e71746eaa817386f5e1733c4f016d49f2b1689fa921680b118167395a2160f926915f987ff15ca700b15bb9d7615aa9c93154703ca152d7d0814cde35d14c2859714847e5f147d7e25146a85a4146955d613edefaf13c90fa41387d93c136b218f135b092513155b8012edfb47129725471280d0b9124a8af9123bb69c120f2c5411aa74411139544010b4aa2e10898eb70f8c3a130f7c363e0f5d3b490e792fd10de4e6550dd94c850d90a3670d65564b0d13c2240d0f8a760c7c07ea0c37ad150bf4c9030bd793bd0bd28ba50bbba71c0b2e3b490b1cd42b0b12d0ff0b086ebe0ab81e2f0a822e230a6682450a5b0b7b0a0b203b09f6846509ee7bfb097633fc094610de08c3509b084fa1f30800467f07f82a1107def1cb0795257f079223fd0720087c06d13b6006bed37a06ab613f06763bbb064ea95b061d49c4051701f7050494db04e21fdf04a8fabf0460d56b040c638403c9e62103702fe0033fe68b030cbc1002ab33ec02526349022732ea01d11edd01ce492801c09d2901b4523a00fad16200d9c5fc00bda05400972f720086a8f30064463d0058e7f600296b32001cef62001c4fbc
  | 7 => 0xfff058fdffe9f633ff9354ccff170ef0ff0b8e0dfee2db87feadd6fbfe9b69dffe6a1fc7fe61d420fe60e957fe53f7a1fe50c7dcfe2d81dafe0c26fdfd99d2edfd4d4bb6fd19d90afcecbea5fccfdd18fcb86803fc9acb55fc61df28fc60fe7afb651e2cfb13ed6afac77dd1fa71f4f5fa63dbe1fa515c05f9f64b4bf9b3c466f96eee88f8cb42f7f843daeef82f6edcf7fc944ff7ec20f2f7bdb633f787c1fff6ea87baf6852ca7f66e3bd7f644a583f63d2b74f630618ff61584d0f5fe5dfff5bee318f540fa71f5314bb7f512d369f4d63368f43d7d8cf38337e7f3726f15f3574d3bf3516bb0f33844cbf2e6ac33f22c4e61f223a658f206cbb7f1f1d8bef1db286df1913379f113087bf04e3b04f01afff4f0181d27efc320d6ef8718e4ef6a2f8cef41dd61ef1c4da7ee9c6b23ee54165fee29be6eee17f4b1edcb045aedbd3d60ed700a93ed5ea8c3ece75e71ecdb9e0becda5600ecadf956ec7277beec343880eb90fc81eb8cee29eb5cb7deeb0fac6feaf3c762ea2a6bcae88d2384e82ed52ae7f6c17de7d2241ee7aec9c2e7001affe69578bfe6485767e645cc7ee61e0debe61aba75e5a65eeae56be099e4eeea74e4615713e3e44b19e35f81b3e354e099e2fc956de2e7f5e7e2c21e98e290fdebe2716b09e1d6b64ae1c47337e177a8aee13917ede127601fe11e7f0ee1161dece0f078cae0ce1b8ee09341d4e08b0babe064d288e05af4c2e046ac70e012ff90dfa29fcfdf7706cbdf5c6636deb535ebde7eed82de7a1874de51192cde16e417de0182e8ddd7127eddbefb41dd7d460fdd5d4ac8dd27735ddd11ef74dd09012edc82ca5ddc1cd9aadbbefb9edb62c226db4fa117db48f676dae26a99da5ae0b6da2e5ae1d9d3beb1d9a258cdd99f02b3d964236dd8864f14d7c69914d7aa42ced7a3bef2d782610ed7607b8ed6bbf2a5d6a14eb6d6845825d683101ad67c51add5f67dfad5f5a380d5d88ebfd5423246d524fd00d51ca0d6d4dfee2cd4c6c163d48893fbd468527cd4390e94d3de6df3d36587d7d34e6119d34d190ed3320ca4d3051a3cd2ca95c9d1371466d121e2cad05afca9d01742fdcfc3a4fecfa16774cf74130bcef6d0f3cef52530cee7a7bacec15d48ce9f4ad5ce9c37a8ce876eb6ce865d10ce6ff22ece60cd46ce38a11ece0b5e2ccddc0971cdcf6821cd479ce9cd3cb11acc7208becc4a3967cc1ecd81cba4e0bacae978a2caa05411ca9932e4ca6bfce2ca61720ec9f5d56ac9ef668ac9e8b9f4c9e717c5c9d29ceac9ac973dc97d5c29c96eac51c957d4e3c7633bd8c747f05cc6b96f7ec610d947c5d5b6c4c5c3ac62c56bab24c5027ea8c4e2488dc4832478c4777361c4762b56c3ac1fadc38ab6b4c3096419c216b242c209a8e0c1e848e0c1ce6bb2c1ce3c92c156eb8dc144c5dfc1170a6cc0c6f3a0c05a161cc053fa1ac01cbb80bf3ed46cbeeaec60bece254dbea2fb21bddba697bdca5c90bcf98d31bcdac6bebcbed565bc972ed3bc8d010abc3c3712bc17cc74bbb4f554bb99e8eabb8b520abb0005c9bae43570ba68e990ba362497ba1f95acb9bffd17b9a4cfb2b950dc85b94fd889b9261eaab8c956b3b8b798d4b8aeb565b89f8b0db89ec220b88c4e20b8672d19b864f1f8b83028d0b7e281c6b746e137b6f05703b68a060bb6439ff2b61ae579b605c3bfb5f2f381b5e12a30b5d561c8b5beee2fb59da8bbb5699401b51e905fb515f955b4fa31c4b4a9734cb49aa0b7b495a5bab42922e3b3ba5ff7b38fd1dfb3555157b348aa72b3008efdb2bcfc75b26352f1b1dc0b27b17c9f69b1749cc5b0ee913bb098d7fcb059dad3b01f5a4bafca97f1af6c5387af411985af2e368eaf0f6371ae4955f6ae0dcc7eadb7ac80ada0f644ad6c61b8ad10211daceb7f8facde079cacc35694acb21e33ab91bd8fab8e70d8ab4f72e1ab39ff31ab06a6ecaaf8af00aacde1faaa46e954a954f576a84bb53ba842cb4ba7cf732ba7c656dda7b31853a7ac9389a7a6b0b2a795c896a77c4e15a743f7c1a7324837a6fc2364a6ba6255a69b4efda692a649a685c96ba674dca5a641b5a2a623440ca615a4afa5fbee80a5d83fa9a5968b10a542a304a5233d91a515be2fa4e3723fa4b738c9a49151d9a4169cfaa40e8aa6a3e60ebda335fa27a2ef6cd8a2d27ab0a2ac2974a21861afa20cabf8a207a08ba2043588a1fe922ca182ed1ba16fc234a1486c93a1233f62a0f3aa39a0cbf82ca02677849fb400629f4881b69e9051f09d946c319cf8ffe89cd4aa359c7424f89b06973d9aea64fe9ac28f6c99a06116999698d799635cd0994e232798dc6c6798d2668898885f00984cb74b97b6869897ab7cbb96f08ea096b7d5f1966c10ae963ed07795a2bc0d95593a88948b424394808f8c93c3b9f093a99deb933619a29335be40932456ef92a0bfef927ef2119223437c91b309eb919f67d6915065a4908cd78a906a505c904409179014ca048fcfc3f58fbecba88f0aef618f06cc0d8e9ca1598e973a058e1e1c008e1728338e07cf858d894ee28d19ea788d0e120b8ce3b22d8ce1f69e8caecee28c9826f28c54e38e8bfdca0a8bc90cd88bb05aa58b7309188b6443c38b4200988b08bf668a6951bd8a369a468a32176e8a23d69a8a19650089dfd1f689622fe6895cba7c891eec8288f2dfef88b7569d887a639988601727883706348828144388221ecd880a834b8804995787ffe7ea87de7b64871201468700a33a8650cbb08626c37086033d7e85a9a1d485028b6a84dd73f7849b866f845f2bea8451f19f844b045e840346ba8403153f83c5671382b21c7e8231191a810456d780e85b1480d2829480c3eec9809948ba8093f727806a3e45805aa89c804a35b57ff521327fe64e9d7fd7ebec7efb220e7ef12c647e8a90197e3724537e2ea7347e07bb1a7dcc604a7d7d84b57d6351ae7d4f28607cd507b07cc04aab7c30e9067c1fe3027ba72ae87b3579137a8b422e7a5b11577a556ac37a47feca79c186fc79a375e17919b2f878b80f9e788a874b787ca64a7829b58277d37b337786630a774fd5b8774a4f997726bfdf76fe10e076c2a49276bd668c7698e0c9767e8870765216f6764f037f76366e7876323b1c7605980975863bf074fc8f7174cc4e1c74c2e2fe7427d75874272d3873a35d01738cad8673427fe572e2966f727e8aed725f808e71c1f66871c08a8b7164374b71574aef7149270b711962d670a95d5470a4a18a708210ed70708a0d70322f9d7024345670211e926e8c63f66e87705c6e764fe06e4440896e4183466dd127916dbb9bbc6dac00d46d640f956d621d9a6d5f1ee16cc919956c238c3b6bab632b6b169a656b0e497d6aba60ed6a7609c86a45408569cd0e80699ddb4c69445b4068d423e0685c2659683df4a16803592567e79e726760c79f66e58cb2666904c56667e440665245236643d81d661876c96613916c65fc306e64e246bd64b5bfce64a4dfcb6499d10d6403cb7163d61d2963b098d16398653163797d2c63330db9626cd9d862668de76260c9b862415288622f7ebb622687c261dd6f2561d26f9c61b9e95c61b82eff6154abc360cdd46560b63493603b901f5ff9ea2a5fd6f0295f96a3bd5f770c355f2ad2ac5ed3d1cd5e75db535e66a1255e63720c5dce41e85dc8560e5d454be55d33a8385c92b9df5c7791565c375bc55bac94035b9f1c105b6944a55b4bc6e85b35bd035b0d895c5b0a798e5af3ce1f5a5279f35a3255d359f7c2a65988ce84596474dc5937924b592b232e5900966f58f97966584c592058334d995790f688578a71be57879fea570cc9af5704dfa756876b5156823d7d55b4ffa354dfc5bb545c20015403048353d6d2a35381156d52ea89cb52599f9e522c121f51f6e6ad512e60475126f7e3511288b85053e4f4504e39504ffaff3d4fc702b74f3001d74f199ff34f0e95e94f02be674e8b00d74e84773b4e428b274e36f61d4e2b85444e22f9754e1854104d5dfb494d5c3cc14d554e754d411f4b4cc508314cb54bf34c9b0e4a4c767b5b4c6dd1244c3408fa4b9047964b81c2804b5509cb4b40cf184b3503324b27e7bc4b0c941b4aadda194a56dbde4a3a86d84a1f4e894a0b283f495c5fe148a56af24818beef47abeed446b362c146b0014546740365465c89bb45bb919345971fa34542148f450d34e244ffe4eb44b333a84418af4e43f7ed0a43c8543043c350e5436ba1c3436505ca43313e9d424b88f141ca365641a40927417d3c9c4179d3dc41688afb415145ef40d262bd40ca7b1d40a91b1d40a3f1ab4055aaf9405269184017fc023f3978073f1ad45f3e76eced3e5c8f053e097c993dee1a793dabbe9d3d37258a3ca5652d3c81540f3c7e1c133c6510bc3c35a6633bf088623b343a873ae60d193a75c7913a72c4e63a02da2e39f6f36a39dfd6ae398d312c393556733895c0e93849a6863807938f37d6648c373997483711845036c9818536c0fc5e3667e0273645c9163607b37435e1ca1935dcc31434e9893234cc53ec33b5b1ed32c1813132b7a9a232a6cc0832a64ee43276ccf031b567b431b3922631a110c4318d05ec31665aea315f3f5230e0316b3080474d3052624b2ffca15b2eb5eefc2e9e097c2e4941282d8cd9772d4c860c2d368d2d2d1b35122d0597422ce24e4f2c255d1e2bc962c62b9ed9d92b7ff7f02b72f0702b668cc72afa00092af052d32ae4b3ae2a9c74452a9580782a50fbec2a3b173e29dc91e129d2153b29c0b61c298a8587293d7f052910bfef290ea0f3290584a5283cf96427ea0ea627c408fd272dc76d271ae65626b4f28b2697bd452697aaa8268abf10261ed9bd260dcad625633e59249118b723cfde5023bd1737235baab12346b725233d76372335eb4622e48c3422dca46e22d7d3ca22d61fa422c3d784218ff02a218ea81f218b8307203094711ffff43a1f5fc1011f3596511f186c421f087bba1edd80561ebf831c1e4ce6351de873da1db73caa1d42470e1cff7e071ca90a381c42ac6b1bf498441ba429131b6429861b07f96c1aacff79199412c21977332a19660bac18ed1b4518726cc9186f583617d2026017b3d1581795385417840ed1174a75e916f0162616ae515c16ac96ff15ca700b15a4cae9158634be14fafe8f14e5b43214cac65714638e4a1400e61213f118d8137c692513785a501360d8bb12edfb47129a8d5e12848c2d121b8d76117ae7b6113954401129068210cf446710cda3dc105daca50fe92d730f55d9f20eddd8d30e7cec830e5e2d620e595aa00e512ad30e36024a0e14532e0d27b5990d01f6980cc581c20c7ed9be0c3be2450bdc960b0bd28ba50b61d2bf0b606d530b2e3b490b19eb0d0aef70fa0ad1148709f68465097633fc0948e2b2093929f508fb14a807e65ec307e22612077bbb5e06c0ba2706232e0705c17577050494db04cb951c04a16c9804810459045c748a03b4808003ab2312039e4634039bf9d9035bb426035734ab033bc0d503283656031fed4402f0bc7202ec52b002d84892023a8ed601fbef0801ab9e3f018ade6d00fe8b8600b5b379006810690042e82f0036f2230014ed43
  | 8 => 0xfe9b69dffe60e957fe0c26fdf7bdb633f3574d3bf04e3b04e2c21e98e177a8aedb4fa117d7a3bef2d7607b8ed6bbf2a5d5423246d468527ccd3cb11acba4e0bac1ce3c92beeaec60bbb4f554b94fd889b8b798d4b4a9734cb1749cc5af0f6371ad6c61b8acde079ca674dca5a21861af9b06973d999698d7994e2327984cb74b8fbecba888b7569d85028b6a80e85b147ff5213279c186fc787ca64a767e88707605980974cc4e1c711962d66e4183466613916c61b9e95c5b6944a5578a71be4e2b854448a56af24179d3dc3a75c7913935567331a110c42b9ed9d9298a8587218ff02a218ea81f15a4cae914fafe8f09f6846507e65ec304cb951c045c748a03ab2312033bc0d501fbef0800fe8b86
  | 9 => 0x9f68465
  | _ => 0
def PT_I : ℕ → ℕ
  | 2 => 0x1331000007331
  | 3 => 0x1234000000b23000001222100000522300000333100000123100001820200002f232000003240000007313
  | 4 => 0x5720100001c3420000c723000002231200005724200006f23100011825000004722100004222100003224000003024300006e35000002c33000000173400002324200008b2130000302100000252420000103320000b123200001624100000224100009ab020000492120000263300000b92010000a021400011631300000d30200001522100000a3130000a021500001220100009aa4200003f2250000003020000e32310000122020000016100000c57230000c620200009334100003f22000009aa310000d833100000163000004f3140000503320000b53510000443320000103140000ac24000003132300012c2100000553420000d332100015820100008d21300008d34200001b220000110312000053a02000082330000001000
  | 5 => 0x47a20400002035100023c21300018335200025a35100025535300016d34000047a2030000a52020001b930200025032100032122000007330100014f3400000433400000c320200014130300000d2210000bc7340003e43300001352510001833120000993500002ad2130003cf3050001252030001232510000253520000ff3210000bf24000045023100011473200018423100005f30100008c73400007533200018b3310001062520000593320003bfb0200012930200043d2300000883130002052250003bc204000033b1400017c34200041720400004520400047a20500015a33000014e2200001ca3300001d33500000c122100000031000004b7340000d62520000d42100002802140000c32520003412100000b62500002e530200013421400007634200008d22100009d25200019534000021e34000014e22100019232300009c3310003bc2060002112320000062230001733140003fe20200014d2230001713610000c06200002e52010003bd2310003657400000b92400001c520300015336100005b25200005125000014a34200014634000008cb200000023020003bf7300000fa33200006525100028021600002036100004225100008c6320000592430000562420000e93320003b82020000382510000053210000422320003683430001c330300024622100003e25000002031000047a20600000b2210000b9203000365b4000000025200004b7200000336340000f33300000ee3510000ed35000001d33100005f30200005e2300000d73400000d633000013723100005934100018f3040001e935000007832300012833000007c32600023033000028021000002822000014833200011c2040000c12250000a433000017f3500002eb33100007f23100030164000009c35100028630500012c34000034834000007a32300010822100014d24100024230200010824300046734000014f3320000813420000783500004946020002cf3320000e920100006c32000018334300004422100006831300001034200022620500000e32000005a3400000583200000523300000103250002a53540002a434300004b32000014d3210000c421000003933400003832300027b3340002772500002743250000413400002f42210002673140002623230000753410000c124300026934300026834300002035000007931400001a3210000193420002463340000f835000001534200002922000034920500023632300031934000005f33100000c3420002473210002282320001036100001612320000013410002262060002313410000bf22100022634300032720300008e3410000b73130001bd3400002083140003bf3300001e432100010e21000008cb400003ab2160000993040003b833000037d3030000392130000ca3400003b22400002b03410001db3340003bfa4200046f34200011c31300029f3400001bf3340001c93320001122030000423210000c12260000c621600037d35000004223000004d30500003d2210001a33140001a031400018823200018336200021a3210001a63430003bfb3000041720300033625200012a3200000303500002433120000ff30500033a34000017833100017731200014e24300035b2040003d92040001743310000a932100018164000016931400017a3210003853210000003210003ee3530002c122000017e20300016b3310000953230002647320003753420000983030000e233100021b30300029e30100005633200013234300005f33200012334300011d3430003a535200035220300011433200004bb200002603420001140000002742010001036400002262040003da3140000fc3210000163010000e93250000c621400000b30300037a3120000d22060002692210001273030003c8b200000c832400014d3030000c633400012731300047035000006a3020000ae3320000ad3140001bc2020000aa3210001423520000053100004a32040000bc000000264a5100009631200023634000009d34300008b33100009a34300003230500026463000007e33400003630100021b34000008c0000003033310000662420000653340000633430000c320300005f3240002432310000d220500006b343000033a0300005434100002531400004e3210000af2040002e734100003723100000d20400003e3320000293130000103620000343410000bf3420002ca34200039b35000013722100003300000005023000008a3040002983510000682050000113420002792020002333260000ae33100008034000008a3210001037230001036200003653400002fd221
  | 6 => 0x1ef35200007235000003b3300001e020300003e20600010ab02000056204000126202000085b0400005b34100006c3300000b77350000412400000c83140000b373500014d2070000f633200023b221000250a140000af7340001082070000542040002c533200037c31200013c6310001dd31300012b2050001c322100015aa4200037d3210000e762000025ab510000f2b540001013040002b43320000443210001d13310000033600001df3320001d03230001cd3520002ebf2100006634300008f105000250a120000f27350000ce34000009074100008f7230002653210000e1b3100029734000008ff4100000c35000002a20200012134000027a3040000c83510003bd2300003a320400004f20600008b7240000e7b1200008b620000383b040000857510000e7a3200003f3400001543500003203400001ae32100021723200021930400019220500008ff5000002235100037522100010c72100035f70300010ca510000cab540000d520400010aa520001b33320002236300001d1a5000008234000008ff510002e320400028933000035520400009070500027a35000010a6300001fc20200019d3130000d83200000ca7350000153500003b23300002dc3040000e7b5200012b20700024b20400008fe0100027c3400000103310001252100000092040000a930500028875000011d2100001d17030002cd33200000e2030000d83520003632600001533130000523210000afb210000bd2610001f02030000013610001293120000d43020002ebf400000b772400014a30400004b2100003cd3500003813500003522310001e23050002ebe400001e32210000b37140001223200001143400000353210002eb4040000503030002f720500014e22100005172100008ff53000029a020000a2b140000803200003513310001562320000c03610000312020000b63500003b93040003162030002d82700002ba350000045735000067a51000090b5300008fb010000f822000014f221000187b040000a27310001fe33000031c2040003182210001ff3020001482120000407450000b925200018f30100008ff40000108205000124b4100038137000018d2100000ca6340002d825000012232100031920400000e20400012b20600014c3400002033300000ba3700000942020001673210003606030002eb5040002eb10300019e34000008322400004732400004571500008fe5200007922000033234100010f32100003220200011631200014220600002c7450000882610003493300002eb10100027c3050003c12300000dd33100010aa510000103300000882100001d92040001782040000b36100001e52050002ebe5000000532100008f4020001663120000af72100003e2040000053500002eb5000000533520000f92200001736030000fe2120002d020400013531300001a7310000b63700003033210001877300002cf3040000d52050000473520000a263400016635000008f50200001220700002a2040000503210003493400002ebe5400015a1020000a420500012a31300025ab400000043410002f720700008fa410000ed220000051b4300026334000010ab610002542250000183210000a635000007225200008f6200000856340003767040002ebf3000025332100006935100004f20700008f50000008f4010000c034100005420200011d2160001b03010000457140000ba3400000482610002e53320000f0210000045a3100023860300004f22100004073100031e2210000db330000051624000358340000124b510000c03170001583400000482100000e73120002002400003842150000f933000002cb210002cf3150003912040000183520001422050002cb31400000d22300014b205000024b3200014932100002c73200010820400002324300015aa3200029fa030002b9313000013204000045b610000232230000e7b320001382040002af3150000be22100029735000008fe510003606200002aa3130001de7150002f92300001e52070002a531500000337000008fe5300008f4050000c334000025ab410003952400000352520000342510001743700000d433000028633000000b20300018220400034520300012824200015ab4200029d3450000d33300000e7a62000045610000085b5100029a3320002f720600039220500018620500036b20300011731200006632100020a2040003af25000006531200011f2230000ec3210000d72270003d025000027830400001832000036d33000015833000006033000019220300014e3230000c833200028530600008ff4200002c63100038070600006036000027f23100016536000006934100001833200004063000036732500008fe300001e233100034f20300027033400019e3300001252320001573300000a534200004221000007822400011d23200019120400001aa600000ba3600001392400000693160000b7a0200008924300008823200001220500025f3340000a134000002024000001e2300003b620600017933100004f2050000ea2430000982200002e5a31000139332000295240000129325000312b120000ed22500000234000003822100008d31200010cb410001c6b420000a3216000045b4000014220400001a7420000353500000a32150003b62070000b82200003df3400000676230003552300000732320000733300001bd20300004931200001220600005531200006e2040000813520001a834000006624100029622100007a350000326a030001de73100010221000008422100030133200036324000007335200008422600023c32300035433000017434000006f35100023b2600001382060002393450001deb150001862040000392400000792210000e532100023634500031c2070003b53400000d7243000376b130000663300000792260000e77200000be24300022d37000023126000006233000023734300026f3500000b822100011f2210003083250000b0212000210a040000a93700000482320000b634000004b31300005d3410000b52200002f570500005c3300000b52430000533420001f820400002f22400019220600000435100013172100005834200004330100019e3500001a4b310003623210002832400001743600002ecb0100011b7300001d1a6000025731200002ca310003c120400012234300009421200009d2310000d722500017231300004a3600003162040001b921200035c20400022c2400000322130000e7a5200019524200020632300005333100020024100001120600009a21000002230200002a21200010f34300008925200003f3520000482410000232200001fc33400008c23100020d3320001e5204000168b2000023220400015ab5200028c35000021065200020d6510002342050003c52300000c43030000473310003ab63000004a2260000a93400001dea0300008b63000008932300003c24000004a2250001482130000422170000a323200024222100033533000004f204000144232000045a2100008920200026433200004221600001d2100002f72040001952210002b736200035c26000001b3240000992400000322420002112040003532400002533500000153400001e53340001ca23200007a24300002f2300001e23150002392210002cd34100015ab620000213500001d23210003cd3400003583700002a536200006b2040001a13400001a4b4100007c3210000523500001d631200008424300014d2060001d333400015aa0200036e2050002e5a610002ad34000035a37000014335000001a3420001dc3210001d33210000f72100000183300001ce2310000b3a210001247200000792430000573050000d834300003031300009232300005c24300029233000001aa500000e234000005d22000008d3030000a930600005c2210000183430002863620002d931300020330400003f3120002c020400005830100002231200037f22000023c704000048303000348305000124b4000008422500008f1000001183310001af3450001032210001bb33200010ab510002583300001c065100019220400000f22100013b23200034163000007a3240003336310000c03320001772500003abb4000002f221000333a510002a330300003c2300001f822100028323000010633100008ff210002463120000d72210002e5b51000281b2100026535200008f4000001eaa210003cf33000004130100002235000005160300031c20500008030400008fe2000008fe5000035830500011333000030a3050002817340001a46500000043010000bf2200000013600000d72200000fa31300017937200030a34000003f30200018e31500005734000004a24300003232300023f340000181a1200027c3600000422320003cb3500003d430700014220700027933000031f2040000ea31300010d6030002817240000676240002f024000014b20300017e253000333b4000017f31400018834100031c2060001252150000b131200023420600011d21500023420400034834000002ca4100001b20200017031400016f22100005721000004a2200001b56300001433210000ce3120000d434300008fe410003d434000026235000016431400018100000032033000004221400027830600015f3140002702500001e835200015d3140000c733200029e22100015b21200023a33100031920600009060300015c23100014d2040002eca5100009822100013722100009f21200002cb510001543300001562420003203600002342070002c535100006b2020001d83520000d920100004b2320000482020000b63600001d43410001fca020000b422100008fe310001563430000842270000693320002816200002b43610000e42040001c93520002752040000982300002243130000323010002893400000b92030001c53310000e761000007922700027eb4300001d3030001223720002b1204000077312000131b1300020da510001333130000517200000517040001393310000d722600027e724000179325000248312000281a3200010f3720001363320000093010000823300001043210001272310003642120001262210001a1350000223b5000019d35200007e2400002e320500001b2430001173130000073010000d92030001143120000013400001ec3410001ca2150001372040000ce305000312a030000f824300010f31500023b24000010c32100010b31400036b603000281b5200002b34000010631400011333100014730400010423100029e2300001d63400000ed24300026734000023124000038373000011c00000004a22700006b2120000bc2100000683300003c42400000942030003513040000a42040001e23400000823500001ea73500013aa020001ca21400006a20400010d0000000af60100010334300014c30500010a0000001a463200027e62300014b2120002f9204000281a510000862030000952120003b23400000ff34100035a3300000a32140000d837200016d34200008f4040002b02040002816300000ed31500008fe400002d8230000273a0100003f3030001c0a510000e533400022e3600000e324300005b3320000542120003922040002b43410002372040000ff2310003813600001ea7040000e83130001382070000677210003b53500000f200000005a3600000e76500001c07340001c06310000d53340000913400001032050000d231300023320400008f50400008f1030001b57450001c6a020000b824300007922500010f32500010ca6100010aa6200004e3200000343210001723520002106020000c43130003a83500001a77320003b62050000b02040002372600001a473400031f2030001a463000015433100008323000020f2040002dc37000006034000020d2510001b331500009e31200019b3300003922060000023200000b933400039b20500007822100039a20400015a6300000503050000b53150001c0a610000bd3430000ca7060003a83400000af3210001eab4100013ca030000ab23100008fe5400014b20600008f5010003883040003813400001223630003b62040001612040000b92120002092520000b700000011224300009e2420000a03140000b300000007820300007733000004a22100009924100000334000008622000024630300010f36300000335000001ab420003e07040002b83600001b131200037833000009131200004221500017234200008e3230000e233000019e36000008c31400014b20400019a34300016b7340000043320000892530000882420000013120000863310002772210001c0b4100003e20500016373500012b2040000a20000001382050000fd3610002dc35000010aa4100006937100018e34300016b6200001e525100009522400008935400008834300009000000007931500008f00000008ff300002533400002d82040001c025100010820600002f22000008f50300015d3240000803210001a7b410000723340001e620400000130200035a34000038630400016e7040002183040001d22420003687040000ba30500010634200008fe2100006831200008f10200034235000027634000010a1010000652420003192050001c220300004934300008ff520002c232000010aa6100020db400000d835300008f10400010320600008fe430001032040000d13610001a77040000ce3630002f472100012a3030000fa34300010ab310000593140003a935000005731500008ff3100008fa510001fa20300008fe2300000130500025735200020f2050000103010001772300001c22040000bf24300015121300015232100010aa310000663200001fc6020001912050000c036200017a23200004b3240000573410000492530002a92420000473140000523430000862210001d173100002833000005e23100011834200006f22100027c3700002ad3050000412410001032070000f822500002b35000001a7040002d820600003e2070001e52060000fa35200010c73400014d20500010a7340000372020001e2224000163b420000392410003273320001c0b0200003624100003533400003324100035a36000003433400013322300023f3050001a7a5100003122100003231300002cb010000450000000b3b400000922300003d436000002c2310000a63510000122040000400000003363300000733120000f631400002331300008f4030002ebe1000001e2310003bb2050000372210000bd32100008ff2000035a35000013cb410000a632100001b3350000e763000002c0000000b82250000193210000842200000853510002226300002f635000036ba030000e172400017435000019123000000131000019b31200001422100013c73400013a72400007f3130003823500000857300000073140002dc3060003192070000a27210000032410003d43050003583600000023230001e232100000d3410000f922100001a00000034e31200000733100035672000006f34200022025000034f2400001c220500007c35200006935200000d2430001ab63000008ff430001d170400036e20400039b2040003973210002273320000ee23000015aa5200008fe4200002ca610001a63300000ac3420002f2312000032203
  | 7 => 0x21b5000001072500003560300000db3000003620300001a605000028603000007f41000042b70000008a20000007e24000041b4000001563100003a730000007e60000012b51000000a7000002af5000000e74600002ca30000000100000036100000001103000005a3000001370300000e60600000f704000014631000012735000028a0300000db2100000bb3000002af30000018b4000000510000002b100000040a1000000260600000710000002cb3000000d735000006b70000011b51000009605000020a21000037e03000019707000018605000032e20000019a04000017a50000034a6000000c746000010705000012721000000b21000007103000023204000011735000009603000016a50000004101000024730000027b60000005a50000039b7000000d725000000b10000031f30000043a30000001101000028a70000010b13000014b60000011100000023a0500000a10600000fb43000026b50000000704000004103000009721000030b70000009b0300000b74600000634100003c10000002710000001072100001cb3000001263100000110400000e60500000f71400001ea30000039705000023a0300001920600003660600000060600001920500000eb5300000bb2000000f624000030a7100001aa6000002062100003ab5000003510000001163100001024000000e71500001f221000009705000033100000007f54000017a30000024b30000032f5000001f100000007e5200000930300002360300003f101000037a0200000975700000ea7000000db4100003cb70000010703000032e5000000873500001633000001420300000e621000005b7000001470400000cb53000019100000002b71000009606000003605000015221000028705000008a7000000d72400001071300001360500002d605000006b2000000da3200002632100001b221000007f2300000c72500002ca40000033606000003703000021303000017b4000001632100000e703000017a6000002ab30000016b70000007e31000039b40000007e5000000710600000970700000bb5300000ab42000024b50000008b60000043100000008a60000007724000015240000012b5000002670600003970600000db62000007f51000035607000000321000042b6000000b72500000a714000006741000026750000000350000032e6000000410600000da40000005725000031100000032500000028b60000003725000027721000037f50000001106000014a70000010b7000000271600000d620000028b7000003360300003360400000e60300000932100000da61000001735000007f6100000c623000000751000013a21000007f43000002605000042b30000009b6400002d603000010a7000001eb30000008b41000010603000037f1300000075000001f621000036a0300000d740000037e6200000973600001ca7000000872400001e100000026b70000032f40000000a3000001920300002432100003810100000b62300000a612000016704000028220000037102000026721000015230000031312000027b21000007f6400004210000001cb20000011b3000003265000000bb60000003b6000003810400000a630000007b3100001b605000037104000008b20000018a70000036604000006b5300001fa70000026100000023a2100000bb40000012b60000007703000037401000013a4000001e730000012b40000009706000000721000024750000005b41000006725000004b32000007e62000016b60000011b70000007403000026730000003b43000011b60000009634000021b70000033704000002b54000008621000040b30000001b4200000573400000da60000004713000017a40000000b64000005b21000033605000026b0600003070600000371400001f70500000970400000273500000260100001f605000021b40000003a21000001714000015b51000032e34000011321000032e62000000736000018740000005624000027b50000007f53000008b30000034352000031f42000031e34000010a7200002060300003ab3000000260300000450000002ae40000037f5100001e70400001d710000007e6300003750000003f61000000760100001fa6200003210200002ca6000000060400000db70000024b21000008605000019207000006623000000a71000033607000028313000006703000026b3000000d340000005631000005721000006240000006b10000016a6000000461200000f604000005a6100003da7000001f72500000361300002a500000005b10000026370000002634000003a60000031f0400002ae6000000664000003240400001ca3000002832100000161200000fb7000001eb70000012a50000043a70000000634000042705000037e43000028605000037e5200000750300003140400003710600000f60500002af2000002af4100002723100002ae2400001410000000da72000012b6100001aa3000003674600002ae2000003d605000005a70000023221000013a62000024b60000007e61000027b3000003c704000011b21000007e64000023a7000000260200001262500000bb70000035746000007e43000032f5400002bb70000034752000019606000032e5300002a103000031630000032f2000001f603000031f5400002b330000032f30000031e5300002a404000015b70000013b70000002704000031f02000019605000024b7000001960700000fa70000018100000032f3100000a102000023604000007f5200001174000001fa6000003d604000010a4000001920400002630400001fa21000006705000033751000031f3100003b100000006b4000001eb61000015a21000032e5200002da7000001fa0300003210600001ca6000003460400000270500001aa7000001470500003273400000e70500001b621000032630000020a03000031e12000015b61000010a6200001bb61000003601000031106000016721000003621000006605000023606000037e6000004270400001022100000fa61000017b60000031734000030100000031f52000008b7000002af54000007e0300002a10000001fa7200002ae52000016b2100000ba7000002f74500002110000000db51000002100000015b7100001eb04000007f6000003520300001d703000032f41000000b30000037f04000031f6000000ea21000007f24000037e04000015a40000031f62000016b0400002635100002af2300003210000003ba60000036603000000b50000031f4100001870500003560500002d75600000db50000031e60000031e0200000d32100002ae3100001f10200001562100000da62000007e5300002a106000023a0400002b75600000222100000710100002a72400003b605000043a6000002af51000024100000041706000032620000032f6400001ca20000012b2100000750000002170300003ba70000000b7000001b604000007f6300003b60300002b304000007f0100001675000000f100000002607000024721000031f6400002ae3000000410200001eb2100002434000001310000002973500001460400004323000002ca70000007f65000031b1200000bb50000001102000005a4000002cb4000002af6100000ba6000002af4300003070500001ea71000030b54000007e0400002d10000000fa6000002fb0300002874500000ba40000020604000006b6000001610000001b706000026b2100003073500001ba2100002f720000017b20000003a7000002eb43000011b50000023205000023705000013a7000001b100000004b4000003670600002022100002db1400002e72400002774600001d10100000360300000750600004363000002675100002af6400000910000002574600002cb43000011a70000024330000024752000021b6000002d73100004170300002320300002bb1400003ab70000028203000043a4000001d103000015231000007e23000015a50000005a6000002c72400000e22100000e604000009703000037e0200004170500002ca2000002b731000016b30000012b3000001533200001460300001ca5000001ca40000015660000009b21000010605000010a6000002ae6200002862000002a403000007f3100001f71500000270700003d60600001fb62000021a70000037e5000000db60000020605000028a40000017a2000000ea0300002ae50000019704000013603000000a5000002972400002a402000007f21000011340000028b1300001232100000db4000000eb70000037f03000021b0300002af5300002273500002872100001460500001e321000006a4000001ab7000002a50200003d603000017a7000001970600002ae63000021745000015a71000011721000039703000019a06000012231000000706000026b64000010100000025b5300002af60000007f04000019a05000018340000013221000006a70000028a60000024b14000027735000039a7100001cb5000003660500000860400002074600003fa0200001cb6000002673600001f72100001e33000003160200002572500002a73000003ab60000002706000008720000024731000029620000007e51000032f6000002362100001b60700001a604000005b40000013b7200002bb6000002bb5000001d10600001e756000028623000023b54000035a03000009b0500001d724000019603000017b50000026350000003705000028a2000001c735000028703000023735000007e4100003910000001b756000018703000015a30000010313000006a60000031e30000027b7000001a73500000ba50000008320000041100000003704000030703000027631000022b42000012a7100000ba2000003a100000026634000019757000025623000031f50000024634000008a30000007f0300001eb60000008705000021b13000034a70000018741000007e2000000ba3000000930500003560400001673000002b73000003710000001b603000010621000027a5000003d10000001cb40000026770000020b5300001fb54000032e3000001362100001eb50000016a70000010b72000023634000027321000024a7000001f735000007f5000000e20300000fb71000017746000012b7000003a33000002d706000018b7000001eb14000006603000017b70000026a5000003c705000014a03000020606000016725000015b60000019a03000024350000007e0100001e73100001cb42000015a6000001bb14000027b4000001f60400001960400002670400001971700001d71300002ca5000000eb71000015b31000000b2000001fa7100004360500002633000002a33000001010200000d62400001b73100001630400003c706000015745000015640000036a70000010723000026306000019b64000035b6100002310000000db72000003604000034a50000005b50000002621000018b5300003c70300001f634000019736000014725000016a61000001500000007104000034a3000000da71000010625000006a2000001a10000002af4000000270300003ab4000000f61500000fb6000000e706000026b0400000870400001635000001e634000015a70000004104000014a60000008221000017b5300001510000000110500001374100000d10200001b63400002bb0400002d60600001772500000d721000023605000030704000020607000041b70000016b14000032e4000001f203000007e65000037f6000000750100001cb70000013a6000001064000001963400001274600001563000001673100002cb6000002020300002cb5000002bb30000019a0700002b70400001e30400000d625000015b50000018b60000015b0100000e10000000a101000024b40000037f0200000f705000002604000031e04000031e5000002d60400001573200000f703000011742000014b41000005b30000006a1000001526000000da50000005b6000000532100002010000000a104000003100000000310000003221000014734000035606000017623000006000000002a21000017b30000010a2100001210000001074500002ab4100000500000001663400000f725000004000000011a5000000300000000d10000001fb6000002cb70000016b50000002000000028b40000013b5300000da70000028b2000002cb20000011b4000000100000001e72100003b60400000000000002474000000960400003150000001b606000034100
  | 8 => 0xf41000000e24000000e60000000100000000103000000404000000f54000000e52000000f23000000e31000000e50000000106000000724000000f51000000f61000000f43000000f64000000b31000000703000000e62000000403000000402000000f53000000502000000e63000000601000000401000000503000000e61000000e64000000406000000e43000000f52000000400000000e03000000f60000000f24000000e53000000101000000500000000f63000000f01000000f65000000e04000000506000000e23000000f31000000f21000000f04000000e51000000e41000000f03000000e20000000f50000000e01000000405000000505000000104000000e65000000501000000000000000504000000e21000000102000000f20000000f62000000105000000e54
  | _ => 0
def Z_I (s : ℕ) := bar 114 (Sgen 114 9 xs_I PT_I) NN_I (idxGen NN_I HT_I) id pool_I s
theorem z_0 : span (Z_I 0) 0 0 = true := rfl
theorem z_1 : span (Z_I 1) 0 0 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_2_0 : span (Z_I 2) 2 0 = true := by decide +kernel
theorem z_2 : span (Z_I 2) 2 0 = true := h_2_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_3_0 : span (Z_I 3) 10 0 = true := by decide +kernel
theorem z_3 : span (Z_I 3) 10 0 = true := h_3_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_4_0 : span (Z_I 4) 64 0 = true := by decide +kernel
theorem z_4 : span (Z_I 4) 64 0 = true := h_4_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_5_0 : span (Z_I 5) 150 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_5_150 : span (Z_I 5) 150 150 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_5_300 : span (Z_I 5) 72 300 = true := by decide +kernel
theorem z_5 : span (Z_I 5) 372 0 = true := (@span_join (Z_I 5) 300 0 72 (@span_join (Z_I 5) 150 0 150 h_5_0 h_5_150) h_5_300)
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
theorem h_6_1200 : span (Z_I 6) 21 1200 = true := by decide +kernel
theorem z_6 : span (Z_I 6) 1221 0 = true := (@span_join (Z_I 6) 1200 0 21 (@span_join (Z_I 6) 1050 0 150 (@span_join (Z_I 6) 900 0 150 (@span_join (Z_I 6) 750 0 150 (@span_join (Z_I 6) 600 0 150 (@span_join (Z_I 6) 450 0 150 (@span_join (Z_I 6) 300 0 150 (@span_join (Z_I 6) 150 0 150 h_6_0 h_6_150) h_6_300) h_6_450) h_6_600) h_6_750) h_6_900) h_6_1050) h_6_1200)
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
theorem h_7_900 : span (Z_I 7) 97 900 = true := by decide +kernel
theorem z_7 : span (Z_I 7) 997 0 = true := (@span_join (Z_I 7) 900 0 97 (@span_join (Z_I 7) 750 0 150 (@span_join (Z_I 7) 600 0 150 (@span_join (Z_I 7) 450 0 150 (@span_join (Z_I 7) 300 0 150 (@span_join (Z_I 7) 150 0 150 h_7_0 h_7_150) h_7_300) h_7_450) h_7_600) h_7_750) h_7_900)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_8_0 : span (Z_I 8) 68 0 = true := by decide +kernel
theorem z_8 : span (Z_I 8) 68 0 = true := h_8_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_9_0 : span (Z_I 9) 1 0 = true := by decide +kernel
theorem z_9 : span (Z_I 9) 1 0 = true := h_9_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem base_I : ∀ s : ℕ, HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282362880302102057626137190576685056 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) s → 10 ≤ s := by
  refine prove_base 7 114 9 (fun x : Fin 7 → Bool => (340282362880302102057626137190576685056 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) rows_I xs_I pool_I NN_I HT_I PT_I
    ⟨(fun i : Fin 7 => (0 : ℕ).testBit i.val), (fun i : Fin 7 => (39 : ℕ).testBit i.val), by decide⟩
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

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282362880302102057626137190576685056 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t := Leaf927.base_I

def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [5, 6], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [0, 7], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [1, 8], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [9, 3], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [10, 5], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [11, 6], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [2, 7], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [10, 13], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [14, 4], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [15, 12]] 16

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282362880302102057626137190576685056 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_108183__k10

theorem PEqualNP.Outside.V_meta_108183__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282362880302102057626137190576685056 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282362880302102057626137190576685056 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_108183__k10.upper, PEqualNP.Outside.V_meta_108183__k10.lower⟩
