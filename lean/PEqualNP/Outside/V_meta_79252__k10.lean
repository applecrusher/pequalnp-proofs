import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_79252__k10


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

def rows_I : List ℕ := [0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 12, 12, 12, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 16, 16, 16, 16, 16, 16, 16, 16, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 32, 32, 32, 32, 32, 32, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 36, 36, 36, 36, 36, 36, 36, 36, 40, 40, 40, 40, 40, 40, 40, 40, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 48, 48, 48, 48, 48, 48, 48, 48, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 3, 17, 3, 7, 11, 17, 19, 21, 25, 35, 37, 41, 49, 3, 7, 11, 14, 19, 22, 26, 35, 38, 42, 7, 14, 21, 22, 28, 37, 38, 3, 7, 15, 17, 21, 23, 29, 37, 39, 45, 53, 3, 7, 14, 15, 22, 23, 30, 38, 39, 46, 54, 11, 14, 25, 26, 28, 41, 42, 3, 11, 15, 17, 25, 27, 29, 41, 43, 45, 57, 3, 11, 14, 15, 26, 27, 30, 42, 43, 46, 58, 14, 15, 28, 29, 30, 45, 46, 60, 7, 11, 14, 15, 21, 25, 28, 29, 31, 37, 41, 45, 47, 61, 17, 19, 21, 22, 25, 26, 28, 49, 3, 17, 19, 22, 23, 26, 27, 30, 51, 54, 58, 17, 21, 22, 23, 28, 29, 30, 53, 54, 60, 17, 25, 26, 27, 28, 29, 30, 57, 58, 60, 35, 37, 38, 41, 42, 49, 3, 17, 35, 37, 39, 41, 43, 45, 49, 51, 53, 57, 3, 35, 38, 39, 42, 43, 46, 51, 54, 58, 37, 38, 39, 45, 46, 53, 54, 60, 41, 42, 43, 45, 46, 57, 58, 60, 14, 28, 37, 38, 41, 42, 45, 46, 47, 60, 61, 62, 17, 49, 51, 53, 54, 57, 58, 60, 19, 22, 26, 35, 38, 42, 49, 51, 54, 55, 58, 59, 62, 21, 22, 28, 37, 38, 49, 53, 54, 55, 60, 61, 62, 25, 26, 28, 41, 42, 49, 57, 58, 59, 60, 61, 62]
def xs_I : List ℕ := [0x15a55a55925eaa85a5a55fffd65595655e5ffbb2a257ffd292bffe9497fff800000000000000000000fff000000000007ffe00003ff80001ffc0001ffc, 0x264a64bf7ea9352acadff92aaaa6299ff4a910f53ffe49e5fff24f2fff12e8000007ffc000000003ff0000000003ff80000001ffc0000ffe00007fe000, 0x3813f7e62531f9f31fea624c0d387fca6133bddff49891097fefedfd2a2440007ff800003ffc03fc000000000ffc00007ffffe0000000fffffff800000, 0x3f7f813849c1fe7ff313847031ff4e1381c3deeffffdfdbfa4c4884a4c4887ff800000003ffffc000000003ff00000007ffffffffffff0000000000000, 0x3f9ff9ff8fffc05c1c1c078141fffffffbfe1f09c8e11e0e4708f070708f17ffffffffffc00000000000003fffffffff80000000000000000000000000, 0x3fe3fe3ff1fdff9ffffff7fe7fc0701c0203e00e0f01e030780f018380f007ffffffffffffffffffffffffc00000000000000000000000000000000000]
def pool_I : List ℕ := []
def NN_I : ℕ → ℕ
  | 4 => 0x1d
  | 5 => 0x65c
  | 6 => 0x12b8
  | 7 => 0x7e0
  | 8 => 0x32
  | 9 => 0x1
  | _ => 0
def HT_I : ℕ → ℕ
  | 4 => 0xe64b29f0dc72ecc5d60259accf2edf86c883bf22bb63d181b6b29aa9b2be16999da8c856948d0fd38aa73b787b110c9f7a648eb57924b66a7405e623688004175ecc744f57c05ba95422bb784d11f9b047fd6be739d8ade7398f4ee8373639f829fcaaf526a4b5bd0d5f95f00280751a009e7fd4
  | 5 => 0xff9bb1f8ff3589cdff046bd4ff03222dfedcae43feb94abcfeb35722feac3a9bfe2aba4cfe0e2067fdee8a24fdc5254efd6d07c3fd5c1c0ffd36ce9dfd1c7fd6fd14f7cdfd12681cfd110853fd030805fca2e681fc594072fc5619b0fbf14230fbc310f0fbb03459fb4c25f3fb449e61fb1cd6effae7406afac43ea5faa7a345faa60932fa6f47baf9f1bc4ff9c25bbaf97f845cf9574de4f929d08bf8ffd733f8de442df8439261f82032ddf7e288edf7dcba9df7c219faf7b47e40f79ec16ff767cb50f74ad378f7483a56f72d2d24f6c6743ef6c3d386f6581dc8f6530621f63cee7ef5eaddd1f5c64b2bf5bb3f07f585d675f57e7fe8f573b96ef566b44cf53eea0ff4f4cb0ff4f1644ff4e355e2f46932eef41425bdf409e336f4003408f3d16d84f3bd1692f381054af3677f9cf31d7758f2e3f701f28108dcf270febaf1ecdb93f1e4bcd0f1aa0c65f19e7ab7f199b900f18f7ecbf157a5faf1563555f11bd70ff0c9a313f03958ebf029c06defe71e3bef4c6c0eef3617d9eef6a5caeee20c8eeed1e03ceec7286cee9da46dee3faf06ee31369fedbee9d8ed858c6bed7a7e11ed6c3306ed577554ed32f9b5ecf8ae8bece0ffb5eccede84ec729f7eec6e02c6ec630163ebedad29ebebea17eb896b43eb40c005eb3fe15eeaf0694beae2884fead94db7eaae8f6ceaa60e31ea89c083ea721145ea6ac00aea65a46bea5b80eae9d782bae9d691e7e9aee184e9a3d3dde98b64a2e96557cfe955c86fe93abfe5e90737c6e8fff7c9e8e804a2e8b2630ae862f015e8329abde82e4a9de826a1d6e80d192de7e75a6de7c244f7e7a3fb6be79f0e6de7939b02e77a10a4e7603f80e7597968e6e6e12de6a2929ee69c5ca2e65783bfe64f8373e6459efbe5e0a2bde5c6c218e5a76bd9e58ca27ce58b05fce57e628ce5580d99e552f22ee4fafeb2e4b3e7f5e49b9eabe48bf213e4830c91e43a7fb1e3fe422de3ef8d52e3d16f3ae38836c3e37ade23e3446d84e3115096e2f9410ae2f38ea8e2ef90d0e2d53209e2cacd17e2b8a2c5e2ad55b6e2a8a323e25518fbe2495262e23db641e22c877ce22a7904e20139f0e1e7a85be19df676e16e56d9e16de659e15cdc85e119ecd8e0e85e4de0da5317e0aec42fe09359a1e07ba529e077a731e012a6a9dff4342ddf71bc58df2503d5df239a0bdef90e01ded3c218dec6aaf8dea98e82dea8a288de9076d7de6c9bc5ddd8b1a1ddc53522ddc378afddb22134dd42b46bdd0c8ea3dcf8bf9adcdec346dcd98945dcd1fa5edcb75b2cdca982cddca8618fdc915b9edc4a267fdc43b25fdc332a7bdbf120a2dbc5caffdbc573bcdb8c3681db43bc98db22e875db0ea89cdb0d9dbfdaf0b6e3dad18968dac4c7ccda742978da5dd04ada5a721cda22dc26da172372da064318d995dba8d98034ebd9782674d9771492d9674ffcd94294d8d92f9f77d90b076ed907e4f2d90535d8d8b9eaffd8acc789d8a27697d88e1e8cd87412a0d85ee0add850fba0d83f89afd83b72efd8097c07d7f13074d7b5cbadd778d192d74da07bd7434942d72c8135d72672edd6c8fbafd67f6c1ed61d44a9d61d25d2d615c663d5fb439bd5d68710d5a3ee20d59f7f02d59775fed54c424bd50cb632d4c44ffcd4b84aadd4ae9dd3d496fd6bd46ae650d41f78dfd4022553d3c17a33d39927a1d34b0252d33a92ffd3092808d27e901bd2740074d1ff6e33d169971fd11bddbbd0f8b6f0d0f7a289d0e56059d0e33fafd09a30e8d07f5155d07d3e61d01c73b2cffc78f9cf828749cf7ab26bcf321b24cebec1e8ceafe27fcea7df7bce9df995ce812eaece7b4925cdac63d1cd9ecdf6cd94fd19cd7cb00acd4a8bf6cd1cb2b5cd17c261cd08cc2acc501a1bcc4739a6cc285dd8cc1e7bdecc10499dcbcc9e46cb7b16a8cb408263cb28b03dca92b199ca4da7a7c9ef9d64c94c95a1c92dc9bec924521ec8f5e4d3c8e47b21c8b5739ec891a2e2c871621fc8442d8cc843fd03c83c078fc81d834ec7fe06e3c7ecf315c7e8c3f0c7a7b076c7a72e70c76b36aec73086c7c71ff642c70c943ac6fca691c6ec6b60c6a54cadc6a4ad1bc67236e7c666908bc6340ba6c6312d19c605df5bc5e75997c5e4c94dc5dca305c5bcf45ac5a99b42c5a1013fc526f5b6c51d94a4c4e4c9a4c4846b63c4549e75c452dfd3c40af086c3bc43e9c3b99808c31323d3c2c4b627c2b0462ac2ab9acdc297366bc2433d83c20f01e2c16af495c0fe4eb9c0e50943c0e3bf53c0b7eb70c05ca25cc05663b3c01206e6bffa4058bfd15678bfaa61fbbf945a50bf5629d3bf23fc71beecbd95bece62d4be97185abe8d5b77be5115a3be1f9702be101f23bdb4ac18bda811b0bd79313abd72a328bd699693bd56c2d1bd3bc435bcbf37e4bca63c4cbc2a6c37bc014953bbd0fe8dbbcb3250bb9dbaf2bb84241cbb79181dbadc9c65bad51ac9ba5d3f1fba4ddf4db9e3b0ecb98f2ee4b9415006b8eaf58cb8d0c2f4b8ad145bb8a42b33b8406961b7f54f25b7b79ba5b7a9bbe4b7777a38b7703c99b731a88ab72d7647b6efb40cb6b29aa9b6807ba4b642fb45b635be74b612e312b601c1beb5f0761ab5600e5db5441d9cb508edceb503ae5eb4eb3da6b4e02d9eb4be6258b4abfebcb45ad5bdb45a4c81b42b7c5fb429e61db426dc08b41f18a4b3ea3976b3b8a1b2b35a5155b3149fe7b29fb196b2688326b23a5b4eb216c67fb1fece70b1af4d98b17ba382b163c7deb0ae6c9ab08082edb07d89e7b05da7a0b03765fcb019d987aff7bb1fafd40471af90864baf188ca6af16c0ffaeee8706aecb26b4aeaaf174ae4ec18dadeaab44adde6df1adbdc617adb28650ad4c5544ad45abdfad3cead9ad36ae98ad317fafad116aa0ace93818acded07facd1a060acce8111acb4a9d8aca90bf6ac54a16dabfb973eabdd9340abc51242abb9db9aab6c77feab495595ab45297aab39ece5ab33ef94ab24e0daaafaf555aaf5b75baaedf1d6aaedee31aae717daaabdbbcbaabcb5c1aa923d8caa82cb72aa713aa4aa6e3632a9fea641a9eca0dba9b44bbfa9a786f3a982cb23a9561e4ea9312109a914432fa8cbc724a8bbc1b8a889f1f6a878bce2a856109aa81b45e3a7de9f2aa78d6ff3a7864665a77d65d1a76636e4a7427f4ba70692b5a6d1cb0da6d13858a6c34875a6c33e76a6a28fbea6652959a6640d11a6629c6ca6456851a617fd82a5ea269aa5e167eda5d6d2c8a59767dea5548caba52c1a59a4d5292ca4c728f9a47b3335a46bbf33a44e480ba43bcb10a40bb55ea3f4a7e7a3d38f83a3b2263ea3a7d296a39a4f3aa380f84da354263da3316c70a3314ffba2f76944a2ec5bdba2ebc55ca2898ef3a2643ca9a233e5afa233ae03a1f8f75ca1cf1126a1bb7c61a1b8efcca16d90a0a130e2b4a10e8b6da0f8512ea0a5991aa068951ca05be4f59f7804349f14ae689f10e7f79e830e0b9e6141e49e24b71b9df719a29df4e16c9df46bb99d35a14a9d2dbe8a9d12f2479cb43c559c87e7f89c6307aa9c3dfff39c395c719c26d1a09c23b4e29c20ccf89c04ffeb9bf348449befed8d9be00c259b7f546e9b713d4b9b63ead69b58ce109b54adc29b3cad809b2696d69b14bfd99b0e82579af3073e9a9a5c069a9909939a7b0c389a7321df9a607b349a2308a19a1b854299efcc899970023d996c77db994c90de98e4107198bf585498b908a698a24fb1989f580a989583c09877f00e986287a2980afdd897e3a12597ae02bf9748807297478eeb970e068796d3c3c596bce30f967abdf09666b350961028a39605acca95cbd2e695bb2b46959fc0b8956cf525954be9349521db57951f0dc094f1c7ee94e22476949354b9948bb0c19487944d9486c19c94769c49942e49629420a3f193c41a7d93c07bb093aaf116939cddee9397b950937902dc93588c6a9337a48992f9c2e992aa53159295a68b92632fec924662469240e80f91f206f391de6175919dc2b591816c0f916c6b2f91438ebf9124fc7990fdaf8190dba4f790cfa8bd90ccc76f90c9e69490bdbb16909c8c039096dc5c905fc0c4904bfe16903db3f28ff6f83e8fdf44bb8fa72fe78f7668938f66d9338f49bd528f45ef6e8f3ec88a8f238a898e8737c68e4d0b338e2b7db98e256fca8df3aad08dd080fd8dbe8a108d9a85a38d4df1348d100cc58cf410b98ceff6ec8cd98d118c8538a98c8196978c5c39478c404cb18c05bd378bd7d2dc8ba7a7ad8ba3f0ec8b7ceae68b6faf018b51db4e8b37c1a58b1aadbc8aedc3d78ae9d9588ac87c308ab45f2d8a7f76dd8a0444cc8a03b54289bb04ea898f3f8b89471c4c89401a0188fecd4f88f0762c88e9943d88b9b3e78898d0fb8882dc598825ee6788158f1f87dfb81387ddcf9d87a3f07e8782e83e877ae72c87038f6386e1d6ac86a8d297868f63d08687ce0c863b516285ee24a585e843d885aae9e28598a88b85961c85854d345d8543da2084f978fd84c199bd848719828485a3cc847e4d2e843e823b842ca2a78402980083b9d6e1839d2525838556028373237782fdb23a82dfdc1482c05da08293e082828b2e1f827d94df825c73ae82516ca7824f154e822429788210398581c2f775817e80c9817b0a3b8118be35811130a680d7154980a77c9480a3e83c8098df2c8087b6888077de398064441b8062bf19805dc569805c78da801ed1fe7ffe8f6e7ff6641b7fbd6f337fb545ca7f8a6fda7f6a8f387f4d632b7eea1c237ecca4707eb664ef7e9b60537e8c7eec7e415b5e7e0cd5537de4f0987dd219db7dc5b22a7d3690827d35beef7d330d417d26dd167cbde3237c5b32dd7c2e14997bc213187b8fd5787b5535cb7b50a8847b25bacf7b14eeb27b1246727ac95b717ac4ea9c7a465ae17a3f068e7a264e3e7a1d32b67a04938979fbd73e796ff308795c13167938a01c791c899179175f067917579d78e1f23a78dc124a78b5d1ac786f531078635f25784a137777de6f8077cad49f776e6aad7750adac77283bec76e8e72e76a45171765dbd42762fd2e4762d91c5762c05e3762430f475d3fb6675a5452f75a1e09075838d9b755568a5751e6dfd74ea2f2674e8bf41749757ee7458f78e7403ffb473f924ac73dac9eb73b12c6c739358be7367cff4735d22ab735b9cba7336745d73238dbb73042c0972c1d78472b2e7577201eb0b71ff7dad718e8a5a70dd65a470cef27c6ffabc7a6f8ed0a56f69a6366f4c77616f400c966f21b26d6eb7eabc6e9c601c6e6b6c286e4bba146e4480676dfedf776dd066de6dbdbb816cf8cc5d6ccf7fae6c827ec56c7ca3b06c4efc156c24e6e76c080f576b8cfae66b7bfe7b6b4f625c6b3574536b32130c6aafcf776a86096f6a4c7eb16a35c4a26a0fc1c46a0a281e6a08b77969fab7f869bdbc9669905dd76984207f696109e9694b4818694772d66937e376692385246916f9b1691453ad6907853b68dffe3168db5e0d68a8472f68034c8567d1666167ca9b1b6756971866b66a0466b2ef04668ff159668b5576668adbb06655e2fa6636892a661b425c660c609a65f1c82065bad3b165a8dd1f6597c6426594083a6570bc3a64e8fa91649e6c3b649867b16415f8826413cd3463f54e0663b7588b63a70b3a6393b020637ddca16304e2776304cd4d62fe34d862cb3ab4629d4a1b6274daa7626f74b8623f902a621b4a38620f4f46620a6c4b620209d761f8359f61dc431461ca24bf61c24ce36199d3c56106434b60f63c4060d9f37d60d5b29b60d1795960907fd2608f90bc60807b05607832ec5ffa58ed5fdb9a115fcb6f605f9866675f4152e25f316f9f5ed28e475ed102ac5ec0b2d65ea72cbe5ea41aa95ea33a875e64b1eb5deb0e4b5dca110e5da112015d9e983d5d96590d5d2a73a15d2013e45cf8c7fe5caca7f45c9d71f75c7be9365c4a1b475c3e79f95be619845bbce7525b7595fd5b3c83615b1547cf5b14bf225b0b8ed15ae339df5adf09a05ac7f14b5aa3cef55a5ecfd25a2f3bc65a2a2b275a20d8fd594b30c7591bb64359010efe58d0917b58c528cd58c198d0588cd290588709895866d14458579de85843371a583ca75f5831767f580683ba57defa195760c8f0573b576c572da34a5716cf345714cd33566c350856383ce055c6dab655ae8cd355847c82558077aa55346b2f55274efb54df617e5479e624541d4f0e53d378e553cb8891538ba10d532d1d59530cf4405303cdfa5301488352c5ba9c52b80302527d8576525682b25245b8515226864951fc0c3151852df1516f5eec513e34485139c2b950dd3788509a555f5071be435059a9c04fcdeb864fc8af4c4fbc2eac4fb599444fa505a94f902d6c4f8308b74f764f724f6ce24b4f3b7bb44ef4ee9e4ed61a624e45a5684e21e30c4dd2a4bf4dc0b1b24d692a8f4d611ff74d581fc94d38da374d302ec94d11f9b04d02e9f84cf74e0d4cb2b6434c6f52a84c54e7894c24c7024bfacf694be639754bc11d224baf0bdd4bae5bb34b561a704b3e240c4b1213e14af2f4914ad9da9b4a92f19a4a89acc44a3708fc4a1514144a0c26f949ba9ac64983472749830360497c27cf493442974921e65a491c504848ff09e548fb3c8548c927d548c79ffc48aff74748905af048826f624864f381482ffa424804a14147cff35347cd681e47b41d1447878250476ea893476575c6474d4f264720073946ec772e46b6a9de4655e8f84651f0a446379e34463163904619a38845dad95845d3593345a8f31a4575018b4568c2bf4535f9fa452a52d14509495944c701cd44731d4a441d6979441beeaf44082a6643ef85fa43e9ab7b43d2c8f643aaf861438088f84315ec7942fbc44642f7cbbe42f7ae84429b6673421c73dc41fd77de41f4ae4f41df52ed41bedaaa417f9c9e41359b54413442a1411f4c104115c267411358dc4106fcaf40cf7b1540a8a8854061e2ba40552d734042a91c401bb0d73fe44fc33f41e16f3f27bdbd3f16ee043f111d203f0f8eb93efcd0bc3ebd24493e8c77993e8c4bd03e6f767e3e68d73e3e5af02f3e1c0e9c3dd78fef3dc61afe3db04da43daaa0c33d6e1c293d2871bd3cd1f44f3ca151e03c9c44f73c86c97f3c76904c3c07a9173bf469333bdc72063bad4d573b0412333af576483add66703a967de93a5faca83a599b743a4c63f93a1bd5633a0195ea39ffbd3039bc01da39920ae33952e5a63917bbfe387f8a8e3879255938705045380a195137f4a31437d3949237c7a0e237ad903b3789fbf6377d77703766386c36fb7de436c0e99f36b6a03336aeb63a368ae7e0363458f335f2236035e510c4358939123582d9f63561b5ab350f3a2934e5c965349a0849347efd903449615d33fdfda533d662c733c2cc0633830b4e336da6d7331a3ac432de80f232a19bbe3292a75b32828977327d0dcd324bb837323692c431fe4c81317efa543167c0d33123fe6230fc564330c4fc543089be8f308874c8307e9eea307486bd305d0f9b30521859304d981c303221e62fc721732f807ce52f4bbf5f2f2999cd2edac96a2e5821bb2e45ac322e39047c2e147a572e04e9842de2be6c2ddc6eb82dcd74b82d84fb892d7bba272cd73bb62c8a96a12c608e9a2c4617f42c3638a42c1be1332c0cd3792c021a3f2bf54e452bad34022b386cfa2b00111b2ae7cd1b2ab1ac462aa356f22aa212212aa1a20a2a944d692a7b49292a5eb6ec2a1732f929b806ee2952fff628be53b828a5ba2228816f5a286803d1283b7440282a89df2764dd0727292a0c2723649e26ebd76b26cf2f7b26b963ed266bc51a264230fb2602418a25f939c825c99b1c25b571f92594553825650dd7252a96c92516751424e1f3bd2480badf247f6ee5247d7abc245ae8ea2458809b2407b56b23ddbc9523c852b22378b7a2234679bc23354d96232f9e4623276afa231800412303510122ed859522b6fc87228eb2db22697da4225c0038222edfff222d20fc212aa92221182cee2110dd9720fb2a3320ca1ffe20c2804a20a5a7e1209b546a2095b8f22087b42120419ce2203fdb39203240e0202f535520004f201fd772b01fb0de5e1fabe39b1f8a96591f717d651f58e5c81f0e89ad1edb27001ed25b1e1ea2b7591e9ce91c1e8954ec1e61b0fd1e4244411dd818951dd3c67f1db4ae461d41e02b1d00b6c81cdb76301cd9c1a91cc165191cb018c71c7ac10e1c62fe2f1c33df5a1c1733a81bfdf1231bcd450f1bbfe5821b8dc9d61b8730ad1b1c819c1b11a3941b0aca131adaf0081ab7ee521ab2d95c1a98e1d61a731f8a1a54d6511a4c7d701a14743819db392219bde49e19ab5bd4198f492a1985851519225f991905876a18ecd0a918dbacd618a0173718906145186c18601857b638184646c317c36a1b17b2c70117b1994017a89a32179a327117883d1f177493a617310d0e1729b8f216e8aa2b16d6a18c16c79d40161c1aa2160af65515c2b774159ce6e9158f6947155165b41544b6d914f8ae0e14df688914abb65d14a4cd7e145963ed144db9f9141b98ba13faa7ba13ea9cee13d89f5e139f55e0138d0c1d135361b2132fa07d12d6782512954ff8123ed9ec11c5c8981156825e110bb17910949a2d10648e641030dc4f0fe370c30f8270620f694d420f64ee9e0f4b9e420f19c1b20eafdcd70e9e85460e98f2d40e98d7ce0e5007d30e48075b0e39bd020e1a6ba00ddcf8920daee2cb0da57e3f0d9939a70d7ce1240d12ead10d0780e30cac9c9f0c9203b70c78bd5a0c63b19e0c2339da0c03a1ad0bf3ab0d0bae3d860b9e7c740b83aa410b789c1f0b31e8b20b09f45e0ad688ad0aa2155b0a9fb14b0a6c6c5b0a5daa6109db90d309d4953b0996bb47094f0e27094c31ed08dc4b7808b5bf26087da3a108793e9b08663c16082f5d230824bdd907aef661073368680708311306ffbbaa06a3329c068cd3c9063da76905eab87c05c2dd7405b40183059ad318057082a105006b5c04f3a2fb04e0c62504bb56bf046412060434e8f40401e14703a33b00033b8465030db41202f2f09102cbd15e028161b702433a7e023c95e0020a71b301b2e088019618ba017aaa7401755a14016f99020136b7ad0102fe5500f2a08c00e40f0800d01ac6009ca461005ba1370037b68a0035c6cd
  | 6 => 0xfffbc412ffd9978cffd60b0cffd09f88ffaafe55ff7d50a9ff3f8c77ff2f39d4ff1de822ff1cfe4efefbc54efef34696fee41d44febbc0a5febae6f6fea94a18fea74106fe8560d5fe70bc21fe5b5a77fe3f8005fe34c29dfe28cef9fe20273cfe177610fe145adbfe0c99ccfe0b896ffdf9a20dfdf74a58fddb387cfdd81654fdd698eafdbe70f5fdbc7340fdb5d16afd882c74fd6e1b18fd65f89ffd63f691fd5ebb4cfd5c8980fd5c1c0ffd55e55efd55dd80fd551919fd50a61efd435ba1fd35d9a4fd2bb9e4fd12681cfd0dd7f2fd0bffeffd0bc591fd09b28bfcfab595fcfa3f5dfcf85450fccc596efcc2dcbdfcbdceacfcb66ae8fca2e681fc9d2472fc94c406fc59c326fc4a34acfc43be8efc3ca45efc3209d1fc172e8dfbffcf77fbff49fcfbfc1ca4fbefe9d6fbcd2782fbcab6eafbb52e91fbb08f3efbac028efb88107dfb507d18fb5037e3fb50192afb3ba9bdfb2a44a8fb276b8bfb17fd30fb1689c1fb11fab3faf2aed4faeb12f7fae7406afad391b8fac43ea5fab12686fa96ff6ffa93b57efa72f01ffa6b7603fa417acefa302d48fa1f547dfa1c9dbafa149af2fa131343fa06fc08f9dffa04f9d6dd78f9d4ab7cf9c7f4ebf9c51c1cf9c37df1f9b28704f9a43257f9968fa3f990746cf98e5eb2f96e96bdf95ee881f95caa7df951025df92c3ccff922c57ff90f97c2f8ebb977f8e183fef8ce8525f8b753d1f889265ff86f7c99f8655eb8f862a5dcf85e8bdef84c604ef8462136f83f7394f83850dbf82c8146f827463cf802f02cf801cd73f8005edaf7fd9f1df7fa3cbcf7f3a3cff7f327bbf7f0695af7e6ab7af7e4ea3bf7e34a1ef7de01cef7c66c87f7c219faf7bd260cf7ab745af79516cdf76b23fef7583fc9f7530b1ef74ba249f74ad378f7483a56f6f4cbcff6f3a033f6ea7106f6e8f4cbf6e32199f6e22ef0f6dc88b5f68c35c6f679518ff678f1bdf676e9c2f675f256f64fea73f64809bcf6405660f63a815ff63615c5f6142ca7f5fc3fdef5f95505f5cc2943f5c2e941f5a6fc7af599b747f58dad6df57e1026f568841cf533aa4af52bb3cbf4f7defff4f1290cf4e1c714f4e17959f4df9970f4cfd617f4c8d3f0f4be62e2f4b07bfef4adb414f4ab3ad7f4a4591af48deb8ff463b093f4558ec4f431df4df42e9513f41cb23df411d70cf3e5c135f3c9550ff3ad6112f3a9c4bbf3980e91f37c8ecbf373f44cf37220d2f365ccc9f342e437f3300dbff320a9baf3120a8bf30c5faaf305d865f2f3433bf2e42f86f2dfe151f2cd192df2c1a7f0f2ba85eff2b471bdf299337df28539d3f28108dcf2797d52f2759ce3f270febaf261a5a1f2613d8af25613d3f254dcedf24ecbd3f23dfafcf2196d4bf1f96b00f1f89e92f1eedbf0f1edf795f1ea5c81f1e4bcd0f1d6f016f1b4651df19a94d9f185c1bff17f0194f17ddee2f16fd9c8f1604246f159ed3cf157a5faf1563555f1478b1df1323c79f1275e7bf1117451f10d95acf109a22ff103b360f0f4fe72f0d9a7bff0c8a384f0b97535f0a3a804f0800226f07f6a57f076a179f06a4629f0699481f05cb078f04a88ecf0488e23f041c570f0377ad4f02911c4f02743a7f020e44df0107ef1f00b8051f0033e73f001d826f0004d63eff06f0eefeaacacefdbff1eefb446d8efad5ce6ef964dddef91475def82c547ef64178bef521f30ef3e8fd4ef3a550def38f0b0ef352831ef320cd4ef2cfd4def1dc3a8eefa9dc6eef6a5caeef2b8e5eee86176eee7408aeed0e95feecef16eeecd80c9eeccca25eec7286ceebf624deeb8215dee9d9923ee83af77ee820ad8ee7c79b3ee79db77ee52fdd6ee4a7fcdee2aa636ee0c1d74ee0119f9ee00e5ededef9d78edef88aeedea3a83eddb1fe3edd1fbbdedce92b0edcd12c9edcbcb56edad3d3beda244baed8683e8ed793bcced73e437ed539d9ded4aeec0ed471bffed459416ed365a71ecedc2c5ecdfa69eecd8d267ecd22cb5ecbb9a48ecb79b73eca7c453ec99492aec96392bec920a89ec8c59c5ec875cb5ec82cb24ec7eb2c1ec767c75ec71e93aec630163ec5b9683ec57878cec3089bdec20f94eec0ba6cdec08cd4febffabb8ebf15713ebebea17ebe1875cebdec5ffebda3904ebc6d1d5ebc185ecebb5c778ebb2f1e0ebb0457beba5cc73eb896b43eb85f0caeb84fe3feb8064a4eb7ce1b4eb7adc6eeb4a8b4feb43587deb3ccc11eb388d4aeb364cbbeb1c63c2eb12bdd9eb07788deb022b25eaf0694beadb45c0eacf4413eabd55e1eab37ac5eaa98e38ea91b2e0ea8976fbea722599ea5cd3e0ea5cd257ea5c4423ea527a56ea4e90c0ea405d46ea3e2564ea26985dea21edbcea201197e9e8b2c3e9e70446e9df4767e9d94e1be9d1b1c5e9ce2ef3e9ba1d69e9b53920e9a3d3dde98bbdeee98b64a2e980d330e96fbe5ee963358be9558ce0e94b116be944f1f2e93abfe5e93999a9e928b300e9260896e922a62ce902ff1be8e61712e8e04d03e8cafa82e8bc6a81e8b311b9e89c2a19e862f015e8629fafe8583a15e845d897e8390d5ee837628ce83205f6e830e890e8250b94e7f654d1e7f5ffe2e7e61c8fe7df38dfe7db5af7e7d8c120e7c87ae4e7c05993e79f0e6de79d10fee78ad29ae78795cde7821f79e77dc36ce770de61e755c15de73218e9e72164c6e72013e1e7083c0ce7082879e702b016e7006728e6ef55bce6e6e12de6de049ee6b08836e6a48312e6885ecde67fbab2e668c4c1e6578138e6537240e64ff955e64e949de619c6ade5f811fae5ecd63ae5e8eb31e5d80fa3e5d6a9c0e5a8035fe59c1de7e59160a5e590ec7ae58ad797e5855365e57f8e2ae5765d62e573319be552f22ee5279e5ae51f245fe4ee0c78e4eb0488e4e65c29e4d400e8e4d26981e4c1aa38e4b82cdde49d8e70e4844d93e47d38b9e470674ee46cccfbe46a917ce45ca9d9e4469d34e445dac5e4271243e4020ccfe3ef8cbee3edaf4fe3e7d899e3debcece3d39454e3ba55ffe388fdb9e35c089ae35a3891e344aaece33eb250e33e8c3ee33a5533e3222165e3058dcae3038475e2f76216e2b93d40e2b5ac3be2ad55b6e2978f07e29495c1e25c6881e2385660e235faf4e218840fe20139f0e1f3349be1f24d90e1dcd606e1d89fcee1d85e26e1d6c8f3e1cf9462e1cf8734e1b926cee1b7428ce1b0f95be17b803fe16fb265e16e56d9e160a6f1e11e66eee11d4df3e1185a19e11604a9e1131effe1009dc6e0e06ba0e0df0c6ae0cab599e0c7bad5e0c2da83e0aec42fe0ad2c8ae0a40afde0a247dce09d3907e09359a1e0816bafe07bef1ce07938f5e0706c6ce058492fe0323e4fe012a6a9dfeb3239dfdcfe6edfd6a607dfd012d3dfbd102adfbb44d9dfacbd32dfaabb0ddfa2b4ecdf98f0c4df8ff4addf8c1b4bdf7cb0e6df6712c5df5c69f9df25bdb9df12a740def720a7def59ad7def3e65bdef212d0dee8eedcdee55146ded38988dec9f2e3dec50885deaed3aedeae20cbde9076d7de8ce2c0de77903fde718821de6e3192de6c9bc5de6343ffde377259de31e8e9de28db8ede260080de2469b7de2183e0de1f5df7de016526ddf3d001ddeb3d06ddd8b1a1ddd4a113ddbef33add9e193edd9c2549dd9bdb0ddd96f182dd9666c8dd94ef92dd946211dd9165ccdd913155dd89f21ddd757e30dd7560fcdd6d3321dd6b61e8dd5c8cbcdd49f835dd3e0c89dd3bb719dd2147f9dd1733f8dd1049d3dd0c8ea3dd07f2d6dcffeec3dcf8bf9adce0698bdcd8b250dcd1fa5edcc76a77dc94beb7dc79a712dc700188dc5fc490dc55d72ddc43b25fdc2464a2dc1e6a5bdc11f5d1dc102308dbfec6eadbf99cc0dbf97a95dbf120a2dbe56f2adbe3e739dbc1f494dbbdafafdbb6d8e2dbafc9dedba18215db982328db90a788db80e342db6b7324db5bfef2db4ffd15db2b1b48db0df7e9db02c76bdafbb038daf1c385dac8aa15dac355d6daac4c3adaa67744da96249fda90f649da765464da676638da629bdfda5a721cda557609da4945d2da2b6a38da1836fada0c6f0dda077c1fda01ad3ad9fd4556d9ea050ad9e652b9d9e39f94d9dd0c95d9bafdd3d9b6e211d9b0a2bdd9a43015d993f7d1d97ba252d963b359d94eb5e9d93a3526d93887fad9044a66d8fb5cadd8f92613d8ed0950d8bd2ba1d8b423abd8afb7afd8ab6483d8a2c350d894ace6d88e1e8cd877f5c5d8766f32d864603cd85bcf65d84dc2e7d846cba1d84291f0d83dd25bd82b75c8d8154d04d80fd2e9d80650e5d7fd9438d7f84d87d7dab807d7d304f0d7d1bd90d7ccc17dd7ca8bdcd7b14dcfd7942857d78ac334d778d192d7721aefd76c4053d768221fd76340edd75cfad6d7531b2fd72dc297d7285883d70d6573d707fd15d6ffcbcbd6f408add6e88744d6e6b64cd6dfcc86d6db51ccd6bf310bd6b579f1d6b44c2ed6985b99d6726befd66c1b02d6647dcbd64c82ead64c2632d64479d6d639f5f8d6335c77d62ee198d613ed83d606a443d5f596a1d5d68710d5d2994ed5b879c8d5b7f761d5b28f65d57d14a7d5476242d53eb18dd537b96bd5358891d527a11bd524c97bd51d1cf9d50cb632d50351bfd4f8a330d4f72d2bd4f581ddd4e421c2d4e152fdd4d924fad4cfae9fd4c1fa45d4b56d76d4ae9dd3d48d7a71d4782796d46ae650d46315d4d44bce6fd4451c41d43fe704d428004cd4235b49d4122d8fd40c9e34d40beb53d4001d32d3e2ab2dd3e26368d3c48333d3b09f19d3aac944d3a6f234d3948834d38fa0cad37db8d0d3710c16d3449019d340f186d33e411ad330d493d32dcb93d31be888d31adec1d316e43ad3092808d3084b98d300ce11d2ef3654d2e5503bd2e18079d2d073a1d2b85f5dd2b3edbdd2ab5f7fd2a81f81d285d04dd27e901bd24086dcd239cb72d22d82afd22873fcd223052ed21e503ad2143200d1e231c4d1dd19fcd1cb935dd1cb46ffd1cad993d1b5f47ed1b5e9b4d1b0e9abd1a9b202d1a44606d1a2c717d19b5467d198f338d18ea29ad18c34bdd16bf94dd15b7169d1582041d12992c9d12324b4d11cdf9bd115cf53d11477dcd112ad26d104f6ced101a25fd0f5360dd0ee3442d0e90a6ad0e7f08dd0e5dd56d0e21819d0de7698d0cc937ad0c0ed1ed0721ee7d0560ea5d03bce7ed019169ad00f5300d0073b50cffebd4acffb5dd2cff2f407cff23aedcfea74edcfdd3592cfd81fa5cfbdda67cfbd5bcdcfba28e1cfb9b9f7cf9a7883cf82bb84cf7df33ecf79298acf73ae90cf63b5a2cf53367ecf344588cf321b24cf1fca1dcf1a3928cf02056ecefcaf24cea93086cea5d39dce9df995ce895871ce79e5a7ce6b6ffbce5d9c7ece5390efce4d5854ce403fc5ce3d47ecce1f2216ce1d5487ce006a5ecdcdd2accd918eefcd857e2ecd7eb558cd7b443bcd75ff2ccd74176fcd6c7fcacd6904f4cd650cb6cd5484eecd48c67ccd456c6ccd44dbdbcd2ceb13cd2bd30dcd297d9dcd1cb9a5cd1cb2b5cd17c261cd15a670cd0da2fdccf39516ccd29a48ccba9123ccb94ed1ccafe47fcca96698cca86943cc796812cc75d568cc64cac1cc51d370cc51306dcc4e83d4cc48ec35cc420f39cc3e0808cc38d87ccc3030a5cc2fbcaecc2af7c9cc203bc0cc18f463cc1770a2cc0ec7d9cbf8e853cbe080e6cbdfdb51cbc65d3bcbb9ee45cb9e4135cb943c0fcb8c6366cb7ab3bdcb72cb65cb6ef617cb66dba4cb5c09cdcb49f876cb2aa832cafe54b5caedce82caeab7fbcae5bdb9cadebdeecacd9f6dca815f0fca3da82dca24a329ca22842fca1649dbca04be8eca048b1dc9f3851cc9ca86f7c9c8e38ac9bc5fecc9b76400c99e5470c98e555cc980ded0c97de9d0c9737ef7c96c0f3ec96876aac947791dc93d0310c93ce758c93b58e0c937631dc929fe3ec922177ec91c1a63c913e30bc9025d92c8d3e0dac8cad6e8c8bc0d66c89a0b8ec89a0843c8998848c8974c02c88d7380c8715142c8675e4cc85c80fec85b5a77c84b1ca9c8430f1dc83da4fbc83b26edc838ea21c80f08abc807d791c8063356c7ecf315c7df5132c7d55c15c7c9feb1c7c967e7c7c13725c7c04c74c7b86f4cc7b65d5cc7818204c77db1bac76c8720c76b36aec73b8ec3c73ae4d7c738d11ec705b775c6fd4df3c6f88483c6f73033c6f0d8a9c6e9eef2c6e12947c6c5ec84c6926a6fc673ea1ec6670202c64786b8c634f7a8c62b97ffc6211699c61b815cc605df5bc5de697bc5dcc711c5bcf45ac5b3feebc5a1013fc59ac64ac58d7547c580d6b8c57c6854c573020bc565c745c5608677c54d8270c54c7ae9c547c9eec53b8624c5388299c536f8f8c526f5b6c50863b2c4f9c010c4f68973c4eb98c6c4d7593ec4cec5fbc4cdb310c4a0ba8ec490e998c48c80e7c4811809c47bb7fdc475b111c45d27a7c43deee2c4340b23c43079a5c427c2bec41625b9c4132183c3f9e7afc3cad7d5c3b3e310c3a67510c3a4afd0c3a1df1fc39f36f1c3930456c3816924c37f0462c37b8150c375849bc361e1fcc3453b03c3343fcec31ff191c3184cb3c3144ffac30956e6c3073a0cc2f39abac2e4f217c2db771dc2c0d4efc2ba1fafc2a9cc46c27d6fadc274ae76c25b50f6c2429a98c23f364dc238ca70c21f3ac6c20f01e2c1fe28cfc1f8e811c1f0205fc1cb3f9cc1be07d4c1aba3a9c19163d6c1900c81c186374fc18380f4c154efbdc14e8b06c1415c94c12e9593c1280092c1248647c11ae3d7c118e830c112ff5cc0fb461fc0e209a5c0d56259c0d3c261c0d1d668c0c71bf7c0b434bac0b21523c0a914f1c09a7753c098526ac0821a58c062fb2ec0596910c05670a6c047f618c0253b1ec0247c83c01206e6c00a4cd1c0056b8fbfe2d36dbfba6af0bfb100e8bf968077bf7fb9c4bf60a41ebf557de7bf541a7bbf4b7809bf459a39bf1fc1acbf065b4fbf0473f5bef83906beecbd95bed232ffbece62d4beca1e32beb330b0beaf5505bea6ffbcbea404e1bea373c4bea00464be995c4cbe7fcb8fbe7b91f7be628791be58c0febe48a3c0be44ade5be3bca51be378a0cbe281e30be1a821cbe101f23be03acb1be01c2adbdf1c5f5bdaff54fbd9e40f3bd89525abd7de419bd6927b2bd523c5bbd36c000bd23fd85bd1d0abebd1cad96bcc2dfb9bc9ac7acbc8d5db4bc792bc6bc7752d5bc712312bc5690d7bc45ae48bc3f7507bc3da980bc2fc002bc2ca19dbc24802abc24686bbc0cbe23bc09aa2bbc054b4fbbfbd45bbbe1240dbbd0fe8dbbaed580bb9774d0bb93554cbb910638bb8e826dbb8c0251bb86a450bb7bd34fbb79f16cbb74ab5bbb7490a5bb64ea34bb621d1bbb5d7309bb4f8978bb43359abb171959bb13956dbb01d0fabafca540bae387f7badaa522bab016adbaa3f198ba91d65aba91c28fba8d1776ba803f4bba7d4fdeba74361aba5d3f1fba3b005fba26f235ba183206ba089602b9f386f6b9f2d0f2b9e05e81b9d0322fb9cfc966b99feb24b9932c59b9810d3eb97bb9a6b9711cd4b9501f0bb93a2e1db9258347b9170e9bb8f2cc7bb8ec194cb8c6a867b862408bb85ed836b80ce2e3b7f7007eb7e90944b7d48a93b7d01b8bb7be1266b7abb0e0b7912503b78d27f5b78c5e2db75fee6eb75ad016b75490adb73a49fab7392d12b7209e20b7185c77b70f066bb70c05edb700a536b6fc447bb6e79181b6e6f1fab6da5232b6b8a273b6b51927b689bda4b6834f2db67e3eafb66e6cbeb635104db62cfbadb6193966b615c30fb609e807b5e8b254b5e88586b5e0c987b5cc7eaeb5b46f22b5b3d78ab5ad4dc1b5ad4be3b5a72d94b5a35f5bb5820017b57892b1b5783896b5722337b57187d7b56c9bd5b56bd5f8b55f40acb5599384b547ea3ab53fa9adb52d0935b52a063bb515f40db5144f01b4fde49db4f20183b4e6f768b4d1b9a1b4c8fb69b4b914ffb4aafc43b4a4b964b47036ceb435fa1fb42b7c5fb428dbe7b40c096bb40290d9b3fb8faeb3f8aa1cb3dd3d67b3d55be8b3c2a5feb39e7259b3951e84b35fd0fab3253c41b322566db319689eb307a2a5b2f31c53b2e30001b2e1b102b2d850e8b2c3deb5b2add633b28a356eb285947ab27a1a68b2705da8b25d0d35b23ee115b2371300b220479ab21619a2b213d814b2135eeab2019946b1fff7e0b1ef9c9eb1e7cc86b1df7743b1d7c264b1d6b1e1b1c92d80b1c0aaf5b1b841dfb1ad63c2b1a315e8b19e4521b19cdbdeb19b5895b19145e7b18d1031b16cee61b1536bccb14ce690b144244fb13c7db5b138e60cb11ea7beb0f5d8e8b0e66348b0dd2944b0c0f964b0bf5d92b0be69a4b0ae6c9ab0a39e3fb0947794b0866decb0822c4cb06f173cb06d3e07b05fa15db04a1db5b03b71b1b0391c41b036abbfb034cb34b033f165b009cdc5b008a7acb005d1f3aff77a0eaff74043afaee93eafa84865af7e154eaf75d59caf54c64baf24dd9baf209d28af20543baf1ed9b5af166aaeaef5c27eaee11293aed4ff41aecfe508aeb458ecaeaaf174ae9ac5c9ae90f20bae90015aae7dfbc4ae7c1485ae7afdd4ae6f56b6ae691194ae6611f1ae5d6974ae479715ae354cd7ae2dec16ae149818ae142ff9adfee938adf7efa2adebcb5aadc2d667adbf4e9fadba847fad8e49b1ad7be3b0ad742f62ad60ab0dad5bd6bead46b86ead26ee3dad1d8298ad09bd25ad06a3d3acf15152ace87bd1acdbb8e4acd7185aaccce4aaaccaac69acc4f483acbaddfcaca26a36ac4c85fcac3519b7ac223ce8ac1eb402ac0eb366ac0dc722ac012979ac00074aabe9215aabdd7d99abd2678eabcfc57eabc51242abb5a3f7abafcd27aba9506aab947a79ab931e6dab72b00cab704f86ab63b9fbab5f7c48ab5a9873ab52adc1ab427cdcab1f3a9cab1e6bcbab1ba1b9ab0d8cc5ab09e81bab080a27ab05bc1caaf3dc44aaf02eedaaef95a6aaedf1d6aad9973daad076daaacead09aacb98c5aac1cbb3aaaf2ab3aa96e285aa94790aaa900cb1aa86022eaa7d77c9aa1638cfa9f5f49ba9e79f81a9d53b07a9b44bbfa99c0145a997ed27a982cb23a9597c65a9445a5aa93a319ca91e52e5a917518aa90abeada90400dba8fcd44aa8f71453a8e5637ba8d5bc26a8c8ee83a8a5d053a889f1f6a87667dea86b8e5da8697804a84f6efea8286f80a807f660a805a0ffa7f577eea7ea41aba7e8eeffa7c9ab2fa7c06f61a7a6b3c6a79cd100a798bbe7a78dff4fa76bf3a2a75e1bf9a757579fa755889fa6ff49ada6e8a384a6d6f1aea6a81e1aa6963d5ea693b904a69144caa6907448a6794c0ea674efb6a66ecdd9a6640d11a6597b58a64f4824a64e32f0a63ab0cea621dcb6a61e4021a61dee1ba619fcc3a6160946a61411cda606ffeaa605b65ca6013d6aa5fdd617a5d6d2c8a5d12ed9a5b32aa3a5a4ee52a59767dea590c0fea573a322a544a93ea52104a0a5205352a51d0fc3a4f713c3a4eae5e1a4de4c3ca4dc802aa4d93485a4d1865da4c65d6ea4b93185a4a02c3fa49dae74a4865defa47d6534a4622e43a45d9f26a43bcb10a42886d4a424ba14a41d742ea41a44c3a41776c9a410956da3ff1ffca3f5f9a8a3f4a7e7a3f05369a3e5e120a3e4925ba3db5885a3c6d46ea37d2b81a36a6c8ea367c48da35d32a0a35c68d4a34e6dbba3412738a339ae1aa30feafda304acb0a2f82aeca2ecde50a2ebc55ca2de62d4a2d70b9da2b1e656a2af9d39a28a5fe9a2721a8da262468ba259a822a25900d4a254eebba253d080a24d9a35a232f6d7a228393ba2141960a20cfa5ea1f5eb52a1e5397ea1e22960a1d25dd5a1b31684a1b0d0dba197ee9ca1943285a18e4550a18b887ca182e38ca17e6e11a172874da16bf35ba167fd9aa139809da13734e3a12d6065a12cc7cba125ddeaa12181f8a1155606a0f8512ea0eb2d16a0e6a01ba0d60d3fa0ce5836a0c50affa0887317a07d72a0a073428ea0669ab7a05118e5a0457094a03d2939a0284f1aa01611b4a00b0825a0060acf9ff034229fdee3999fc9bcf89fc6d6099fc565b09fbb6e959fb9307d9f936ddd9f849d959f7fba439f796a539f6d7d129f5ea9009f53b4709f4cc45d9f1cd6a99f1162139f10e7f79f03ff859ef32a849ef140969edd40799ec0a0999ea9f9b69e6f9ca29e39e8339e394d869e3725f19e351a179e116f9e9df78d679df4e16c9de253c19dd30dc39d92bbb19d722e359d5f29f89d4dfc6d9d4114089d3f754b9d3516439d3296439d224a7a9d2230229d145af09cf548a99cf0ea449cec5dca9ce900119ce7e7ae9cdeccc49cdd9cda9cccc0aa9cbce8029cb347c09cb103b59caadea89c93abd29c88336b9c73524d9c6525799c56611e9c49ca429c460b0f9c38be089c1f3a599bf9fb159beb9cfa9bea2e139bdd3d3d9bd5ac879b9db0f49b961f069b8c21c99b84bb389b7158be9b6f68b79b6c2ce09b6b1a849b67a3ca9b5fd9579b585a809b540b059b48c00e9b0994839b03987e9af552489af4dabe9af44fa39af251779ae475a49ac8f5269ac6928c9abb52849abb0e019ab46a769ab0b2c09a91ba7c9a7bec139a76731f9a71be989a65233a9a607b349a5618389a3499069a31ff949a1a107c9a0a8b479a04cbfa99fa738f99ded09899debfce99c135c699af66b699a9f5879972e238996ee22a9956226799321b94993053b898f0cbef98d219fb98cb41a298ca85c898bf74be98b5eb4498a96ccc9885da4c987f007a985b655e9852d6d2984f4366984f210498452f16984518c29824fbfc97f7676197f4e23697e7312797e6258197d0d30097cf32e397c9765697a3f61e97730fa6976a9e40975b5b93975841059748807297332d0097294a27970caef696fc4df596eaa53b96df953c96c0f75696bb023796b954a096ae23de96a5f90f969d04e0968f8a80968c94f3968a7071967de66396768eae9631f5119629b50a9628a03d962679629621fe8a9616b9cd96000ec195f38ff095ee1af595eb738195e53dca95c56b3a95b5724595b41fa39582054d957bfb0f956ea2fb95653e569563244a955d2315954b595095459e899544d6ce953b1fe4951f0dc0951913ee94f44bcf94e30d1e94dfc3ca94dc450494b4831c94afeacc94a7bd6c94a5b826949c5bc4949041df9480ec11947379dc9472eecd9461ff2f9451b293943a73329434a75a942d7e93942c4cdd940d90a894004bd293f555f393e2d2f193c0195793beb4d493abdfeb9390b42793827074937be0589356628e9353bb48934cc3e9934b8e5d933d263a9338be10933542a5932e3dc0932cbdb993198f55931641d3930dcc3d9305dd7a9303b57292f32d8e92ebe0c092eb5e3c92d4e51392d2051192c0adac92ba5f6f92ac75d892a2708d92970ed9926febb2926678869240e80f92382c309222992d91fe4d1191f458d091de617591dd7c5291d9a687919e220e919ae5e991961a3f9190fc9991860e2991623e44915e8e3e915debf6912ad1729123ce9d911f0a629111cbe790fe425590f9db2590f2cf4090f1186c90e9a25a90e8b27c90ca16c690babd7f90b5fc5e90b22185909c8c03909c598b9091db36907c3d1c907b066e90763935906866099045e07b9031a8ae902f4a24902aefbd900546759000faf18ffe37288ff298218fd976808fcb55188fc311458fbac0f18fb91de08fa91cd18f9e99fc8f98fd288f796db88f7668938f66d9338f639e5f8f45ef6e8f3ad8de8f2f24ed8f249e118f1fbfb38f1e45218f1af6518f17866f8ef77fe58ef6b25e8ec0261d8eba72e78e9f1c608e9a1dc18e8be7848e825a718e80fcd28e4d18ab8e4881a38e1433748df8e36a8df5c9888de0f1278dd16a578dcaef6b8db2d8988d9c11388d82d12f8d7dda628d5aaf918d54d9f28d5435028d5390608d4a6ca08d23f64f8d1ece4f8d19eab68d12d4588d0ec6368cedb4078cece1958ce8c65b8cd5e2da8ccb43908cb91b6d8cac86cd8ca95c178ca0da218c92d1508c7ff7a38c7e860b8c75647b8c6fa8048c62653a8c586c1d8c4fbfec8c20eb598c0ce2138c0b8a498c019bb58c0140248c006fc48bf1dce38bdf81c38bd7d2dc8ba30de18ba131eb8b98c27f8b8950cf8b88ec0b8b7b77228b5df31e8b54a6188b4328588b305c9e8b2767798b1e10538b1df0d38b1cff8f8b19e15c8b012b5a8afeb6e98afe44cf8ae832c48ac0d9168abef67c8aa5b11f8aa1c99e8a9ec2428a8a28aa8a8744548a6dba9d8a58b1a38a41efa88a3a01878a31c9aa8a30aba08a2d4a6c8a2984108a1a052b8a19df958a0c7bf489f177a889edba1489e58c1189e1e6a289db9d978999e1888988eab2898201918974ba418968547a8966ab80894f1e508941bdca893467638930aa5b892d4d4e89283c5e89239f0989169e8e891611b188fb63bb88ed29e188d681d188b9b3e788b883c088a763aa889c07e1889bb7f188889e388885ec9d887993f88873d59a88735286886d2782885ce7fd8847be0088284f9f881ebc9b87f211c887e1745487dfb81387cbd29387ca875d87c6963787c5a91d87b795b887a342c2879c00a087931def87828a29877ff8d387771deb8749a8a8874632898738726e87340d748727156d871fa802871ebaf3871805588712b59e86da19dc86d0bb2d86bb361c86b49eaa86b0ad1d86aac9d586a7ad85869a2fea868c8f71868b1e62866ba3778647b52c864149c7863697b18635f9e0863154b686289e87861d903f861632da8614ad11860afcae8605b7df85ef0cc785ed776d85e617bf85d11ba485c2928585bd92c085b743d985b0a8bc8591eca1856fd2b5856f4b45856bddaf854a8b2f85446c0b853264be8523b80485218a8c850beed6850b2461850a696384e99ca984e0800084cbca7e84be524684b2d76784ad2f7984a07d16849ddd0f849baa498497c81c8492d5f68480aad18472e0298472ad91846104458457b1378448c94c843911c184274cab841980a98414717c841314168411798d840b1d7e8409163b83ff45f583f6d23083f2a7b683e21fd283d3c65b83c2ccd083a4f20483a0bc1e83915bd8838782c58371af748365b6ae834cc7dd8310962783014db082fdb23a82ead5e582cd18b382c84ca882c2678082a4700a82a31f46829ca636828cbc9a827d94df8269042e825b5cc5824a7d808234e084822c16d9822920bc822838b7821f2bc48209dee4820701ed82049b1f820431ca81f826e981f7e87981f408b381c8c74081aaed49819939b881958525818bfc338188c9338163d610815f8ae6815e3a878154b0b8812aa76e812581c28121b3e6811b2ef08113289881054f6a8101e3ed81000d8380ffc26380fd973b80fb133880eed12280e59a1480c37f1c80b819d580a7226680a3e83c80905812808f12ca807e8d8780641fc1805e605080565f8d8041b7858031f1bf801511b97fff567b7ffe8f6e7ffa35997ff4e0537ff37b697fdfe27b7fbe31e17fae79df7fa298957f9256a27f8a6fda7f74c41d7f2b445b7f1806377f1305ba7f12dc977f0a13cc7f0310677ef20ee37ee67d6e7eb7ace97eb77a9e7eaabb877ea5bdaa7e94772f7e88f8ee7e74ddc17e5ff3c87e5f48677e5e5c477e496a277e3d16b87e2e61757e2d18247e26afd47e0ee3667df991177debf70a7dc603127d81f90a7d762cd77d73c27e7d63cdfb7d3d5b207d3947667d126ae57d0547a97d033fdc7cf77e747cef8bf57ce823547cd91f027cbf95a17c8de91b7c82b0687c60eb217c5a82277c3ff25c7c0c20b97c09b50a7c05a5737c00edae7bfd3fc07be4c7307bdc16187bd0f3e27bc49f4b7bbe0eee7bb12e747ba24a597b9ed1867b9d66317b7866d77b77615f7b7636987b701a897b58466d7b53cae47b50a8847b4dd1ff7b4925377b47e7b77b3fe7397b32793a7b2d7cae7b25bacf7b1a45587b14eeb27b0366187afeb8f67af2dd167af0153d7ae17ecf7ae09c927ac95b717ac582e57a895c787a7f69227a7651367a7426987a739ecc7a72f1287a4b9e9f7a3a19547a3461c07a24e3367a1d32b67a1c75157a10788b7a06600d79fcaed579fa92ad79f7ffdd79f2120279f080b679e5d9e979d1b8b979c905bb79c21c8979b922e879b918f3799d50af799a692979912d5a798a67a679698ebe79646c3c795e51d2795c1316794ab2e07949be2a7940723a7936826d7921dae8792190f17915a8087913dcf77911567a78fcdbbe78f114d478f078b778dc42a278dc124a78d7ad9b78cf349f78ae92b578a70b5d789edcfa789d0643789235067863162078593c0a784608ff7841538c78410c8e78361b78783199bf782e0d22780d25b47806cb6277f4376777e279e177d581db77cad49f77b2fbcb778713167785269377842d5d7773846f7772845a7767b80d776755f6775dcd5b774fccee7743e346773f744877266f7c771a1f467704c21276fff02c76ca6eeb76c26a73769ac74e7695ff13768cd9fe7662fe6876626bea764d19a0763ddc647638d37b762063c4761b42237618a25c7616a5737607ad367605bc1375fe2bb675f7c73275f5dcdb75e42a8975e1ed2a75d3fb6675a5452f759f50d67596f19d75959d72759007bd758c6f9f755fce2d753fb84675398f67751e6dfd74d7395774ae03ee749757ee74972b2a7494f5d7748457ef7478ff127461a9477439344d7432d824742eebee742c28c37424d2fb73de9a1673d94da573d92f7073bf982f73a5105f739de30b73924009737d0787737cb969737b898f735b9cba734f973c734769b77345a6cd733a8e61731c90a372cc7a3c72ca5f9572c8af8d72bbe9a57295b971728300c27276001572643117724e95dc724665e5723e6939723580107230649c72201328721bf4da7218aa6d71ec897f71cfffa271bb4fe271a44cc67192642b718477767170f96c7169f3e071637b4c71618ba771455075713b6b2f712eb08b7127ac4d7121febd711fcb8871173d70711528007101a7ed70bf845a70b5521a70af464870acbee070a3dbe770976c5f7092853470926fd37069fe80705ad464704929db7041697d704057297033dc7f703394f370244b27702363bc70203a297002ff546ffe44c96ffde4b06ff029286fdeb1336fdc51ec6fd7eb066fd1161f6fb9be026fb9b7686fab6f6b6faab4826fa321156fa12e176f980d116f923de46f8bcdf16f8101b66f6e49306f639ee96f531f7c6f3648996f33594c6f27d77f6f1728896efdcac76eecc5986edc99466ed1557e6eceeb996ebab6e26ea50a6b6e9ae32a6e968e7b6e8820bd6e767e926e746cf36e6ff0516e6f77f26e6d91c26e5bf78f6e4937ad6e4480676e35216a6e34fcec6e249b9b6dfb72d86df684146def7ffe6decc6206de34c226dd543386dc7026b6dc018cf6dbf30186dad6f2f6d99c74e6d5f29e06d59293e6d5312b56d49a02b6d31e0816d1506e56d1445af6d092c466d0367956cff94d56cf4d8466ce482c76cd5c82b6ccf7fae6ca17d676c974e546c8833df6c81d5066c814c706c802d376c797b296c68eef16c3236576c2d05376c1bad836c15cf526c0f7b996bff16626be53e136bd1449f6bcddbeb6bc3b1716bbfbeaf6bb3778c6b96b1aa6b956e4a6b94244d6b8fb6446b5d9ed76b5a36df6b5672486b363cfb6b300f2e6b29d6b06af4d8e06ae927056ade13ae6addb8b76aa4755b6a9409b66a9292af6a9228cd6a920e9a6a8eb54c6a81a0e96a7902ec6a5451516a4c10c46a4276d86a26f7946a225b246a1e476e6a04974e69f35e7f69de22e469cb295a69c5530b699d84f9699cc789698d34266984207f697661d669749f65692b5f3f691a0d6a68fe773c68ec52fc68e2ae9d68dffe3168ae139d68a8472f689f4631689e4f9b688b52aa6889fe2168894fe3688645e36879afad684c272567ff836a67fb5dbb67f3f35a67e0fe9b67dfbe5c67cdf64767a2749a679e861d679851a467943f8d678c3655677c0f5a6770ab0a67569718674b2f9567437a176737ae646725171e67241020672311c7672265116710f77f670dbf46670b83e3670aacaa66f11c2766eefdb566e6e74a66e12dec66c9a7b766ad57ec669da7ec66997748668ff159667834c066594da7665720036628925e65f2ca5f65e9905b65e195ce65bad3b16596dff4657d3b71656c0874655ed9606547d8c865476bf4654583586542a3b36528fe99652826916522f96965228193652148f565188b5a64f24b2f64e0f0b664b92c6564b9190764b7271f649e6c3b649c66f5648a7c6564884ec16471f5cc6471e47064713e3a646ac9ce645a518564538a2e643ec4e06435206664245ae36415f882640eec8263f5e89863f54e0663f52d6c63f4822263ec393a63e1ca2c63cc33da63b06fdc63ae8e1c63aaa26563a8c63c63a3af3e63a28eba639da9fd6398e7f36393b0206377591763606f91632e4d066317bc43630dd1f4630b504f62ea427662e7a8d162d821b362cb3ab462c6edb562b2f9c6629bf88c62944e54628bd312627f375d627a87ad6276d2e06252486f6223dac862205c7d6216243c6215b7af61eb0c5361e37f7161dc431461c759a861c0f72361bcd57361b4ef5561b1dcf461a916666178801a6162ee1b615cb2ed6158ed13614ec1f7614c06906143dc47614180ce6138e79a6119a53a60fd2e9160f81fb060f2434b60e7e90560d1178360c9c7d360c18ad860a778a6609d4e766097662360956bb06090ed5860902c0860807b0560737ed56070116e606ed12a605f14d8605a594c60596e3f60428628603f83bd6022a8dd60164f326005dd805fdbeeb65fa4d9f35f9c73c85f9866675f7183dc5f5eab575f53a2095f494d1e5f4152e25f379aca5f37133b5f31b61d5f00f7d85ef4c2475ee2886a5ed40d415ebebac05ebd248a5eba0ca75eb8e55f5ea41aa95ea21cf85e8d3d535e86b5f75e80bac95e77aba15e7560ae5e408a6b5e365b3f5e2ee5fb5e2a7d285e19a4395e08b2a55e025cd05dfe31565dfbefab5dfb14925df7c6795de5fda05dda751d5dd51a3b5dcea1765dcdd60c5db3ff205db3f0b85da368f85d91f7b75d84eba55d4d5d9d5d401b715d2db56d5d2a2be25d20172f5d1dd2205d0fb1db5cfb84235cdc19c75cd84d255cb89e565cb31add5cb2a3b55c7ef0575c4694445c4621115c42ffbe5c42bf5f5c1719d15be5fce45bb5e8e85b9f51805b7839145b6f704b5b3c83615b3721945b1e09505b14bf225b0a44ed5b030e0f5afa62df5af96e525ad915105ac395015ac0f31c5aaebe4e5a9517a35a7ddc955a7870ac5a6ac9735a67d5a95a5aad555a54383c5a4538cd5a343d685a2d22445a2976da5a21dc7c5a0dbeb25a03ec6c59fa968059c5989c59bf095f59bdcd4f59ac9356598bf83e5970717359667bbb5954e8b85945ce605934edeb59337a5a5926abda592175a55916403a5905627e5900b0d258ffd6dc58fcba8058fc76fb58fb3d9958e362b858dfd59958d268b658d0917b58cce4aa58ca282958b644dd58918660588c0a96587e5a6d587b7f745876c7ed586999b75866fbc4585fd47f583107ab5822fbef581b0e4558161080580e404b57df399957d3ab8b57c2051157c0789b57b84ef2579d4a42579b71005740a316571445e8570ea2a55701bdf256deb44756c9af3b56c4143656c1445156b4af0356af441c568bae90568b2a39566d95ad566c3508566150975660ca615660591a565eff9e564c103b564a2d055647dcef563e29dc56392ee256324501561b79b55610fc9f560b1d3c55ed86aa55e7ae3155ddb0b455d95d4155c30374559fd81c559ac27e558bab6b556e6cb0554eac395549fc01553cc6895534b63155176f3c550b60e5550855805505f70854edf3d054eb7a4554dfc63b54d7650c54d33d2054befdee54be940c54b343d154b1490e54ae0c2854a202cf5492ea4d547aa823546d76f2545d695e544adbca544530db543b1963541d4f0e540e8116540216cb53fda16553fb3e8c53f6d41a53e9a79053e3b7ed53e3807c53dc4f9753cd07bd53c8d61d53c5f02d53b5eeb153b4819753b26d3253b0b5a5539902d3538654a0536a4d5853656610535fdb6e535e933053504cfa534c1f525344fc775344309c53438d08531ef8b8531dd6b5531b097c53191fb353116c4b52ddaaf752c5ba9c52c4fc8352c1330352afaa0252a1686252830d9c526ad38052664719525e6bda524d055e5230dec052236ef55215084e5201e15651fd515b51f1bc5d51ef6d8651ea03f151e92bfd51e8413d51e7ae5651d8719351d3d97c51ce4db351c00f6351af3d0e51a483fd518967b45184899051836f4a515007f551483f8b5146d3c15145251f51404b795138cf5551369ebb51366d7e510005a350f6aa4350f676ae50e2b95350e2139e50dc76f350dc5fb750a9531750943ba15093cc375089e632506cdda35063660b505b18e35053668c504db08750482edf503d0610503c122f502d765450275a76502411e2501bb71a501b5cd6500fff95500c5ae54fe2b9434fd704784fc8af4c4fb6b0df4fb2fdcb4fb1351c4fa266b74f9a717b4f9947644f97fbd54f8acaae4f7e25af4f75f42b4f6cc63e4f61cde94f54360c4f46167a4f429f184f41001d4f2b4c274f2677934f1bcf714f0eb5064f0cdeb94f0155e14ef9ad574ef64ca94ee454e74edd2c3d4ebaafa94e9a97b44e81d60a4e6ac9c64e5b39474e4b1cad4e436a514e396f7a4e32e89b4e13343a4e0efd034e0627764e05350c4dfb87514df4e7804df0d6e04de8026f4dd759e34dc1d67c4dbcf0c84db05d9f4daa92824d9f587a4d8b67914d83a6594d80c6b24d51962d4d2c31584d27db954d2487534d0b98a44cfa88de4cfa53434cf3983e4cd23c984cc2fe8f4c9b69d84c86007a4c80eb034c5f7cde4c5ab3854c44a0fd4c4222ee4c386ec14c35b13e4c2eabf44c08b50c4bf70c524be997f04be8b7c44be639754bc7a7a84bac3a064b99cbff4b98fc0a4b96d7884b8e9f344b8b964c4b8a7fae4b7d2d514b7288384b56c7ed4b44be4b4b40bd9c4b3e96864b3e5c284b1690514b0eb74e4b0289304af8b6904af181074aef5d004adcaf354acf4c644ab4a9164aac65174a9769ec4a8e6c644a87f7cf4a84d3fd4a78900b4a70e9974a637a164a5032774a4f34754a4e40fc4a3986b14a38d9814a2b2b0b4a0fa31b4a049f3649e5e29449e2874249d3080e49cba1b649a2ddd8499c55244973af96496a71b8495f8ba3495e215c4959d4204958fde04956f2f1493318f3492c8c6d49197a154915da01490f9ca04906a11e48f51ff248d91cc448cbaf4248c8bf6148b8cdb048b32e06488fb7b6488a362648865e18487668ee483e9c05483c16f84836f48f4833a4914832558e48307c9a481fcbeb481d362848101c894804a141480170e047f847d747f4df4c47d64f5c47d23a8447af3148479cbec8479395b4477f05e64776c7e8476ad19147570288473dcd9a473bd48947303d4c470ac77b47041b494700bfe746fde23246df003646c05a6246b6a9de46a1f54d4692cdf8468f744f468eca5946656bb64656acbe464f6390464ef62f4643b218463f945c463035b446214b50461cddb8461cbe964611bc01460aa96c4606423c4603583845fd7f8345f6097145f1261145e647c245dc6a4e45dad95845da282745ca547f45c7249645c054f145b501fe45b4a66d459a4f1b45881316457becb54578fa94453f47d345233708450833e04504f671450201bd44f4be2f44e99f9a44e31b1344b8b50a44a9004b44a0d9e8449f9abe449f841b446333104452816f4448cc7d442a93b844146f9943e9825343b7e0fd43aaecbf43a4871143a389a8436ade5b4360cc324358f7a6435224cc434e25c8434b527443392789433571984315ec7943108ad44302309f4301873f42ecfb1642e1baf642ddd16e42da446842c7449342bd9b9642b875d542b70bc84293ae91428826ed426cbca0426716a8426446444256916a424b95f3423cfe09423642e14235cf77422e8537422484b341f24c3441e9062241e3181f41c58284419bee1a418e8b6c41758e5441667f87415367ed412942dd4125a6f741152985410e5181410e02cc410c57c24102901240fb7c9040f6683740f2077f40f0f08640df0ed940dadde840d0817740af74f840ad990240acbd0c409deb5e408d50354087ff4a4077fdb440765d97406a3b35405ff260404261814034c9fe402eea88401437df400b1e00400aabe6400613803ff4c54d3fe2f9e93fd560023fb2cb133f7d18793f7a21b43f78a21c3f76f6663f6bc4d03f6af9203f50d26c3f34bef63f1639dd3f1619923f0afb043f083a193ec9293e3ec158c23ebdea193ebb7e0f3ea88ab73ea0fa003e8c687e3e8ba77f3e859cf53e72c8043e678d3a3e5965b73e421c9c3e2305a53e1d80ed3e0c920c3e07cad23e0651cf3e028cd63dfd58633dec494d3de555613de4014a3dd78fef3dd3d5303db75f8c3db1312f3dadecd83da80aab3d99d42c3d92b87d3d7fc42c3d7fb99d3d7d3d0b3d6c10c13d64b68b3d45445a3d2b3a393d147eac3d0eb0af3ceda6f03ce74c093ce051b43cdcd3093cdc248a3cb65dd93ca7fe0b3ca012493c9ed4373c8fa5583c8d60353c8064f83c779f0e3c625bd43c560fbf3c3b9c6e3c3b4edf3c39556a3c337c843c2665653c2117c23c1b5c153c0e3f263c04bab63bf735e63bf374043bee3f713bd577bc3bd56d473bc552a83bbf40c03bbc3c723ba87d7d3ba691e33b9ca8d63b8f8cc93b5f54db3b5d2d6f3b5049663b4edb633b42fec83b41a4e53b355e5e3b3349983b1883fc3af4bf143af4887f3af27ed63ae666553ae4f7f23ae41b223add82bb3adaadda3ad4c27d3ab8e5273ab46deb3ab34c383aabc0da3a7bb25c3a765e353a6ade153a69714f3a5969063a4c134d3a47b2ac3a4694383a45b81e3a33c1743a301f1b3a2f84283a23bc193a20963b3a115c9639dbfa6439dad97839c0a51039be862839bc738d39bc01da39b2fb3b39a81160398d34283985df3b39774865395de505395cf7ef395a328739408fd63935a8bb39349b1c3932a2e13917849539139bf73908f2ca3904aa0e38ff0ecd38fcb6eb38fc3c8338e7812738e59ca938da338d38c3d39638a52d6838a0d629389a44db3896b75d388b1fc9386cd4ba38592ef43852fd6f383ab4ed37e2f54e37c4a51637c41b9937af865d378ce218377b2554377af5a33776641237756b4537749aa73774456e3772a4b23767e7303766386c37349fce37334d4e371b292e370e40f836f59ea336f1217236e4f00136b7061736937966368b988f367d72463671c5bd363f6330363064ff361dddd636172b543615eaaa3610331d3601b32335fb117b35f412e735f39da835d7c26a35bcba3f35bb939235924ad6356e7fca356ac7673552c8cd354aee333544cdcd3533fce63522df26351501c7350f3a29350bbd9235098fee34fdb38534eea9fc34e2fc9c34dc5e8734b40cc734ae4d1934a1c659349bd7163492bf31348a509634812b34347efd90347c4c9a34746c1e3449615d3437ab7234246d4e341f6cd1341d4d7433dc002f33d62eec33b224c133b0410d33a336733389f02833781b22335b16d0335abd6f33397185332afb7a331c0557331250d732f3ea9232dfa0a132d2160932d0e11f32c7b69232c2606432b495b232b2641132ae57db32a5657e32a281443299c1fd3297f3053292a75b324b3603324741c032098cb23206d0ec31f97ea131f6490431d4c06631cabb8a31c9799c31c674d231c158fa31c0acd131be2505319cc252318f177f317efa54317dc1313163d17e315be8d331576b2d3154859e314c5973313fc071312d8e533120dcea311d68b2311b7e88310fb762310d5f9b30fa974630f54f1030de6d1430d1afe530d1066230be61f430bd958b30a9cd4830a112c2309f9edb3092ea623085b9463083c876307e9eea307e7085305d0f9b305658c030241b2a301b37483009f2cf2fff442d2ff2cb212fec30012f9b3f552f8538a42f83f16d2f807ce52f7e067a2f788d802f77e6812f61e3ab2f3ff8342f3174a52f314a4d2f2904312f12ce2b2f12c7242f0e287f2f0cb7da2f0915ec2efaf6d02eef7e312ed56cd22ec523912ec1c1272ebfdb3a2eb8af8a2e7ebf222e730d122e6e68cf2e57e4682e3819282e2320a62e1914b12e0942d52e04e9842dff45fb2dfd7beb2dfcdfce2df839192dea6bc82de7a4362ddf5e6e2ddb98212dd917202dc876312dbd531c2dab44112da736782d9924782d882eaf2d7e97e22d7e900b2d7866422d657cfa2d5dad942d51302a2d39f5ba2d38fbc72d2677f62d1a4ec72ce1582c2cde16d32cdbd97f2cc320222cc2f9722cbf13012cb548462cacbfbc2ca11d0a2c9b23942c8a3fc62c75dd5c2c6d44d02c65e2d32c543fdf2c3f966a2c3b084b2c38db5d2c2b10232c06b7ed2bfe24202bd4048e2bced18a2bcd1a902bc53ba72bbefff32b95bb3d2b8e84d32b84c0c42b7c34f82b7926c52b75049d2b48e8162b3d36122b37c1a02b22aaa72b1a408e2b0ebd112af76cdd2ae7cd1b2ad6a2062ac20aab2ab9a32c2ab193e92a8118ea2a77c7262a59a3622a3ded9a2a38ae6c2a1732f92a0b2ae029ff68b429df12ba29d3cfb929a3924129a26c9c299a3c7229856629296987d1295328fc2935217b292c16b5290e12192902875328fa590f28f39a3228edf3d528e250cc28dfbf4928d053ed28c42c3928a5ba22288f3be5288375ec287fe49b28713901286e62112869d3db2868f9ea285cf95e2846f5782835c8f228126ad1280f0ad927fd69c927d6c6ac27a4d96a278e7e6d277fe55827787eb5276c648a276bc126275b135b275afcf32751b80c2742f13f27418095273b846d2717fd902712fe3226f1426a26dfde1a26d7465926bd72bb26b963ed26b13e8c26abd8882692b148267d6083266fe26326677f99265f0c1226570abd2651b78c263ec43b261d0596261a42152602418a25f6605925ef5d7525ddee3225b6eec4259ed6ea25945538256526a62562a690255aff26255af9ac253ffc0a252fcad32524941f251f46ab2517c304251675142512345e250bfa8424ff082024e0ffc124c61e7f24c483c424c0674324b71b9924b527b824aec7de248790bf247f4f042453002e2423d80424238cf92422675f241fe12b241b760224110bc1240acfed24052fe523fe450e23ef126b23e9a5bd23b8cb1123b76db32395701023947563238ad94d2384d3422379f8d923798cfe23790f8d235892d32357f92a23565f9623522a9f234164032338b0a2233102b2232fc87222ff429922e209c622ce50f522c674f322a93cbd22a62e65229fd06f225bbb0d225607422254eb73224f188322303c2622216dfc2210df99220ffec72202f6d02202bc362201ac052200fe6121fc6d8121ee7d3321ea7e1921e299b221d513cf21aeeb4121a228af219ac4232199837f21928fa2216704fc2160f730215fb88d21509c7c2146ec27213b64b0212aa922212a94442126f56520fff05f20ec3d3420ddabb620d89deb20ca1ffe20c9249020b6159120a001e6208fcab1208b0e7b2075bb9b2063d80620460e12203fdb3920004f201ff6eaad1fe5dc061fd303611fb415d51fabe39b1fa906641f9ef9c61f9e8fe41f9b4e921f970bf91f8e08001f8d4b131f8a96591f85ef091f8351101f757c131f74f6391f745dc91f6446bc1f60ace21f40ccc21f3df03c1f2d7f7d1f16f4371f1579cf1f0c69dc1f01dfdb1efeee7f1edd8b901eb81c211ea438071ea2eb261ea0d75d1e999b3d1e91a66f1e8b8e501e81067c1e7707501e6e3ef61e6c2e071e44f9811e3829071e2674811e1cdd6e1e1030891e0ade531e0a418a1df9b2731de09f2e1dd519671dc9292e1dc40c8f1db726ad1dadbe451d9bb86f1d92acfa1d66b71d1d4448c11d232f0f1d211b9d1d182caf1d02b9251d01e1cd1d0106ce1d005a711cfd121a1cdab8e51cc1d0711cc165191caedbb11ca982a21ca541081ca2ecd21ca1ae361c8d9a511c8238991c7fcdab1c7005e71c5e3ace1c3fbdb41c22b4431c1dd2d21c028fe71bfaa6971bf6b6b41bf53b4d1be0ee751bc297ff1bab43c31b9ecd901b8f34261b7fab311b755b071b4193561b34f9751b1fd3df1b1d45b31b131b801b0583b81b0222871adf12031aa3aa971aa3470b1a9e230f1a8a52fc1a887ce31a7b82cc1a713fd51a6cd0cd1a67477e1a5ec1431a4ce8ef1a465b6a1a365e0e1a2f60801a2a632419fc6b7119dd021d19aef3cf19a97fc519996c8b1993bd40197e5ce31979f1d619742258195df2c4191b3608190eb0ed1907cc651902098318f8a05118bf681318aa1114188527dd186c414b185150aa184a498b184646d5183b8c3918370bf21826b7151822559d1819987d1810f4a117ec97af17e0efe917dcfbe717d73db717c509af17a490ab179ea79d178ac56f178965f0178339f71782a1f61768c310174df94717458c4e1742f82317407e18173971e2171542361713d4ae16f32db216e0866316d33eef16d1ce4a16c93c8a16c83a0e16c3f1c216b3df5216b0f88f16ae53381691da23168dd72e1654de11164ae26b162693d01624b08216089a1915feaa6215b935a715a6a889157b38411579576f156ff828155fddfa154bead415411cfa153efde9153dc1b1153d1d84152a40d715051aba14f8240b14ea9e1d14d8b9bd14d54b9c14cc56bc14c0f06c14bcfb1f14b9c4c514b1091914a4cd7e149e5a37149b34c81496020a1490e066148c97f9147182be14690f17143e1d34143dafc8142dfa1a142afc0b141da73f141cee4f140fd5a3140fb35114077bf913e266d913e10e1113d06fe413c94f8513c2c95d13be136f13ba699013931d0e138bcaae138ae4f013878bad1386048e136aa8e7136a906d134ef36513467951133f6b93132656811319287412f6253a12ee522912ded8b312d39b2e12cff9a612c8f50312b6485a12a0e03d128607ab1260200e125bcc64124c82881247a2f612307b9d122c7e4612210cf7121c18f211f8103e11eac92111e3b23711dbe1c811d4c23511b5606a11ae1e55119ca2121199126d1169426a1167830c1152882811400aae111f2c8b111dd06c10eb30b310dcfaf410c24fff10b8263410a4e3ab109c73ce10949a2d1091bd06108d09cd1086513110832e7c107e5898106643981065c0ae10545e9c1045150f101f7db8101bf7df100dbd4d0ff9e3490fc4a7eb0fbe12470fbb25650fb0d4190f9e2c680f88a8a70f7e96400f73d1e30f6f50eb0f6b1ef10f6605f70f5de0860f5a14240f40a47f0f2e43930ee477350ebc05050eb0ab5a0eafdcd70eaa48110eaa1cd60e9a0dfe0e99bfbd0e8ceb800e8792fc0e72e2d20e6c46ed0e6572b20e597a870e4b02580e42a1540e2004b80e1ca7490e0be5a10e08de120e0823f80dfd009e0de202d70dd9bb1a0daee2cb0da2d51f0da042b80d9ff7780d9d65340d6bcabf0d4a084a0d468b9c0d3a44a90d26a4260d0622f50cfefd7b0cfc05bd0cf1e3c80cec1aa10ce5e87f0cce0e190cb514c70c8f857a0c7838d30c76cf990c540f080c38faf40c3294940c30b6ae0bf19fb40beec0600bc56f560bc1161a0b9e8a2f0b9caddf0b8c25fb0b83aa410b79fcc40b6d31780b6b66b50b56941c0b4f207d0b4323620b3bd5d10b3afae80b16e84b0b13bc140ae98ddb0ad426760ad3353a0abc7a800a968aae0a8dc76f0a8d891a0a7e11920a7ad3c70a70c3af0a63c3520a61fe2d0a485d110a358e5d0a2fb27b0a2a60f20a0924d609f80ce309ded66b09d9ace309d650c109d4953b09ceaed009cafb2309ca631c09c33d4209ae69e6099f5164099f2761099a98aa09939d52097b199709791ceb096f2ae5096d9cf20969f7fe0966ddd6094e2164092487e4091a685b08fc94cf08f675b708f2324b08dc4b7808d35f0008c255c808c08ae408a89857089e2bc10891d9e1087ea1ad0876b46f08663c160850191c083ee932082f705c082f5d23082770930824bdd9081d7bd4080bdd85080a39b50806985007f5012207d76d4b07c700af07b0d95c07adcf7907a2b76c07a223f3079eafa6079b53360772e9f5076cc4b4075ff29d075e95ff075d8bcf0759ebff075938f207481d3a073de8b0073d45d7073afc2c073a52430730bea707180159070e486d0705189706ebfd4306e4d8aa06da978906cc767a06a270c10686c04b0683ec7b067a3d3e06682993065396ec0642f5cc063b753d062eecee06137a46061185b3060ab24705fb7ec705eaa2b305dd878a05d16e4105cb368105b5b9d905a6a89705a3759a05964d49058e3f9e0577d32f055cd1d5055aca1c05419d02053fc3890539dd6b0526df360518aedb05142e1c0511b8660506d8b005063d0005035a4504eb402304d5e17304b0baf404a6d89204a5ae7b04a501cc049731c5048ff7050486c54704814b8f047937680463cc5a044f062f044999fe043fb16b041b1c1d041092dc03f9b30c03f36eed03dfb23a03d06ca403c8693e03c29b1403c1c35403c189bf03bedad203a783bd038e83370383fed7037376df03544a960343d3a1033f3df9033b84650336a1fb03203cc10315f73a03128e8d030bfe820307ee6802fd3df702e24fb802cce5de02c8047902c3b47902bad27c02b16bc702a8fa2b029deef9027ff71b02771e8c027603fe0258f1cc024d935302433a7e0233b2e60230ee6a020823ad01db446301d59b1501d48ee001cf84ed01c920b201c2cae2019267910188f70a016f99020169f0e5011b8a430110088601095bfd00f51edb00e5699e00e40f0800d40ebf00ca546900c2f26200b5a91800aa95ab00a0e6af007467e7006520c5004ca3a800434a3a003c3b2f0037b68a0035c6cd00275ce90024896800234a8a001edeee0004af08
  | 7 => 0xfffbc412ffe723a4ffbf0c36ff72590aff3bd5ecff1aac4fff13f7afff05976afee80dc4fedaf9defebbd16ffeab85fcfe60e42bfe2ba14cfe1b02cefe0a22d4fdee88effdba0087fd63f691fd50a61efd4bfc5bfd14e282fd09b28bfcf5ce3efcdce0c6fc2608c6fc023984fbaa33defba1e7b0fb88107dfb821186fb7e8364fb7aaf0efb68f02afb50192afb2a44a8fb17fe39fac7f192fac6a8f2fa71f876fa5c7a11fa558e3ffa4e104ffa4acba1f9d9e750f9d4ab7cf9c37df1f9a8d50ef9968fa3f98e5eb2f97878e3f978203bf970d583f96e96bdf954bffbf951025df91a6549f90b39baf8fa0ef7f8e265ecf89a2f3ef88bf7eef884cf1af86f7c99f85b4280f82fad40f81c3aa2f7fa3cbcf7e4ea3bf782735ef7814c62f77a830ff770e54cf73ac965f7120a6cf6cc0b6ff687830af64a75fbf63615c5f6272b6df5fface1f5f95505f5ea5214f5e6c80df5718830f55c35aff54c073bf538f58af53567f5f4da1aaaf4cbfd86f4c8d3f0f4b7b468f480f4f0f47b3fcaf453e76df4469987f3c9550ff3b4cf9cf3a6fed2f38b975af374e177f3692604f35ce73ff323d350f3141779f2fa4acaf2e92b23f2cc768df2c59eb9f2b53c99f2a9fd5bf291bf1ff28e0d57f279a76cf274de1cf233c94ff1d7b644f1ccb741f1bde4fbf1bd9ebff1a47572f1855856f1709e46f157a5faf155fc03f1296b39f10d95acf109a22ff0f43541f0ef3968f0e0bc26f0cb69a5f0a8f130f0274181f017381defdd2e20efd9eabdefcefb12ef514ec3ef4e3ed5ef38ae84ef1dc3a8ef036910eefff49feef11a02eed9d3a4eecef16eeec3fcd5ee83af77ee6b80b5ee5c8e1bedf1f431ede8ca8fedd1fbbdedab0ac6ed908587ed13d073ed0d5b9ceceef254ecd4dd3becd40b6cec7b4288ec767c75ec5b9683ec5a3889ec3b4849ec396978ec36e218ec2a7bf5ec20f94eec02e090ebebea17ebdec5ffebda3904eba853abeb07d0fbeace5d8deabd55e1ea84f7a8ea703d35ea676b27ea49e057ea405d46ea03087ce9edc7e9e9d98360e9d30706e9b0b4ece9712d81e963358be938677ee93392cce9093041e9040093e890dc27e844290fe837628ce82f4d69e82adcd0e81a1172e7e22612e7df9174e7c12bcbe7c05993e7a4a10fe76a5197e75bd65de754ff16e6da80ffe6b87b27e67fbab2e66f92c7e6537240e62a8851e5d4dd0ae5a8035fe5855365e55cfbdfe557e721e55080fce537a507e52c2552e4ee0c78e4d26981e49d8e70e457678be4467242e4191895e3fe8ca8e3e6de3be32a3f4be3288569e3250903e324968ae307a3b6e2bc78c0e2978f07e29495c1e2503ac1e249b4f5e242a9dce2139424e1c88894e1c69ce6e1c5faf6e167c206e16734a4e15637c1e11d4df3e1185a19e0eca6c8e0df0c6ae08dcbe8e0613865e057868de044c2e2e013334ce012a6a9e00eda7bdfd6a607dfadb431dfa1bed5df9df36fdf8ff4addf88a0eedf5dae52df494117df3fd408df18b801df14e8acdee8eedcdee76a35dec7c8b7deaed3aedea9a400de8bf784de783701de28db8ede24a86fde1edfc6de016526ddd8b1a1ddb8e8ebdda9308edd96f182dd71066fdd421098dd3e0c89dd2ad034dd28a27edd0a1e82dcd1fa5edcb5e50edc79a712dc5eb5a9dc55d72ddc1e6a5bdbf6dcd1dbe69150dbe56f2adbc7f21edbc655e0dbbdafafdbb5cdfcdb807848db5bfef2db0e3cf6daf0b2bcdaec5fc2da91d7dcda918cfdda5a721cda1836fad9d27f32d977997cd9488886d8e9ada6d8d34a66d8cbd4abd8ad58e2d8932d17d862dffbd828b3b8d810d30fd7ce39a4d76340edd73c1108d735bea9d723aa75d722a6aad7187c98d706aed6d6f408add6c87f80d6379657d62449cad5ed2a7fd5b70aa1d5b28f65d54c87e7d5358891d51d1cf9d5107bb5d50351bfd4f06bb6d4d924fad48d7a71d4451c41d4427e5cd428004cd41a3328d3e87791d3c48333d3b53abdd38fa0cad36475f3d3565fddd3484180d31be888d2d073a1d2c01330d2be0b30d239cb72d2355e15d21c702fd1f0673bd1cdd279d1c81eecd1bb4206d1accbfbd1a44606d1905cacd1723a57d13b85dad12c8631d12992c9d106ec3ed101a25fd0dda1a3d0ce46b1d0cdab51d0b79090d055afecd032e4d0cfe99211cfdd3592cfbae30acfa61bb1cf95e2b7cf6daeeacf3707d7cf07a820cefcaf24ceda511dcea1de8cce6626cbce544442ce1ac0cfcdb4f3b7cd9a3697cd7a4e24cd7104a6cd699338cd63b379cd3bd53ccd1cb9a5cd0e7fb6cccb3024cca05806cc8ccd00cc762034cc51d370cc304727cc255221cc0ec7d9cc09ff30cbf8e853cbb72ffccb87ecd7cb49f876cb2dc48acb2c3f2bcb2aaa51caedce82cacc13cdcabd57c1cab2e321ca8bd93bca3cf5a2c9959bb1c96876aac90edd5dc8fe2716c8c35a00c8b75fa5c89a2c46c8999912c824b0edc8243d1dc80a1784c77e5a18c7133c0ec70f0424c6fd4df3c6f0d8a9c6e12947c6cd210ec6b3d57bc6a463fac6926a6fc682fc43c673ea1ec63b4642c637eedcc5e4cf08c5d62fe2c5bcf45ac573020bc52ecf2ec4fc39c4c4eb98c6c4e90c70c4dd97edc4b4a85ac490e998c4864f98c4834df7c45d27a7c438bf45c4340b23c40ad63fc3fa47b7c3f000a2c39ce293c38d088ec3245059c2ffb5a5c2fbf110c2c674f3c2c4f30ac25b50f6c22a781ec1dc6ae8c1be07d4c1b337f6c167d70ec12d1fcec11108b0c1034a5dc0fb461fc0efd20fc0bdd9f9c0a86feec09d9c5cc09771cbc062fb2ec042e219c042023dbfa98ccabf75b225bf68ebfbbf4139bdbf247a6abf1fc1acbf0045b8bed232ffbeb7e24dbe78bb2ebe59076dbe13058bbe03acb1bddabb88bdd07912bdc49276bdba2d8dbd7c199ebd5b3935bd581b82bd45e6b4bd39eca2bd2b469dbd23fd85bd219f1fbce0376fbcbf0433bc93043cbc5c402abc49c456bc45dd10bc3471d5bc238a13bc1acd2abc106b2bbbf8f00bbbe8ac62bbe2d093bbad8e01bb9774d0bb68fd2ebb4993f5bb33577dbb3215febaeec101baa4873eba770bceba2419d6ba0970f3b9f386f6b9f34772b9d0322fb97bb9a6b96cf7efb967b0f4b92a419bb91fefbfb8ff37e0b8d0187eb8b79b47b85eaf06b85ad8a1b8458620b82aa918b7f7007eb7d64043b7d18131b7d01b8bb7c4cdb9b772a651b7610066b757c86eb74bade5b730669eb7209e20b70ca6b6b6e44363b69f678db6834f2db6572af6b6193966b618f9e2b5aca320b5a03a0cb59c9f11b5740e4ab56c9bd5b54d9fe9b547ea3ab53fa9adb53c192db524ea50b515f40db4e939fbb4e6f768b471df94b466a428b3e33ba2b3ba4270b3a575b3b37fc4aeb356190eb34d0347b332f836b2f31c53b2b0be3bb272555fb240f622b2371300b22eb466b1dfb036b1d778eeb1d13a2bb1cfd986b171efafb14ce690b0dd2944b0c6040fb0ae3488b08e789db080e215b07de01db05fa15db05692b6b03b71b1b036d979b009d655afe9538dafa8cb64af8f9f93af7e154eaf69ce97af34958caeff76a7aee43bd4aecfe508aec43204aeaf0edbae92377eae8fe4e0ae7f2729ae48f253ae3297a2ae1227eaae042054ae011484adfee938adea1773adb2bd25ad7be3b0ad40589dad3c1457ad2016d8ad0fed86ad09bf6ead09bd25ad06a3d3acf15152acd7185aaca2ae5dac4c85fcac4c490bac3519b7ac2e6d60ac241442abe90378abdd401fab89735eab52adc1ab4589a9ab09e81baaeaa190aac1cbb3aabab873aa9ce610aa950220aa900cb1aa7d77c9aa6b938baa3365faaa1fc243aa0a6fc2a9f2cfe4a9d8649da9c3d170a940470aa9359ff6a921f11ba8c9f935a8c860cda881488ea848ab4da81eda8ca81110d0a7fb98faa7fa5cbfa7a6b3c6a7009aa7a6d56026a691bf6da63d0565a596919aa55d9c36a5330566a51d0fc3a4f05d0da4d5c3fba4b93185a4a934b4a4a28208a4a02c3fa49d7064a48e95c3a46f9f7fa45f288da43e9584a43bcb10a4392d2ba42886d4a421569aa41a44c3a4134622a40988eba3f05369a385326fa35ea1d8a35d32a0a30e02f3a2ffc6f8a2d3b0c6a2c77549a2b771dda2b58793a2789253a2786328a26a9246a254eebba24047b6a22af535a20bb766a1b29d98a1863e4aa182e38ca17c30a1a14584faa139c3c7a12cc7cba125ddeaa0f8512ea0bcfb6ba09bc104a05cfeb1a045b435a03ce624a0284f1aa00b08259fefbf889fee68eb9fab868c9f10e7f79f0dcd359efb62779ef37c159edf6e1d9ec1b84f9ebc5bc29ea67b439e9d295e9e9c01fc9e7dafba9e7874ae9e76e2f39e7314509e6f9ca29e3725f19e1a75ea9e116f9e9e1067aa9dfedfca9de265a49da7611f9d893e639d5e5ad29d3427809d3221429d1ccec19cdd9cda9c9146749c6a4b409c38be089c2e3b839bea5fc49be1142d9bd5ac879bbc9ad79ba8fe319b88bb129b03987e9ad699af9ac2c29c9aab72f49a9b79fe9a54fcd99a3499069a24923a99fca39199dfbcfc99ded09899ca6a7b99afca64996ca493993cadef9914cf7a98f09d4398b337ae987f007a987abb499845f88598454e7798452f16983fab3c97e6719897e6258197df28649779cbb19770479e97294a27971502cf96f7ef0896f14d1f96ee326896eaa53b96bc876f968c94f3968a7071967c0d42967b47ec9679d6f69666bac1964dc664964c8e7a963e47629631f511961c6d0c960e08c395af2de3959a31109582054d957d88079524f133950f9eb294fea947948c263d945669db940e2b8b9400af8593f03caf93e92ab293c511d893abdfeb93aaa7ef93a94085933568129327c922932015919303b57292f664749258854f92350995922e6e5e9217de2f91fde82291ae60fb91812c5a914bf0f5912b17c091245bb79123ce9d90fe425590f9db2590ecd09790e9a25a90babd7f90aaf99990a0d018907b00e690686609905121a2900dc1bd8ffe37288ffd19d38fec49348fd05a5f8fc3861e8f9e3ef38f7668938f5b1a828f4a6a798f45c8018f18747b8f1253168ef839a28e9b1a118e5bfcb58e22450d8e1e43848df5c9888dd83bc28dd16a578d8184798d4c57f78d43adcb8d2968608cc537868cb91b6d8c8ba1938c7d51848c4f72428c019bb58bf8569f8bec33128bd7d2dc8ba131eb8b8316c28b6ef5878b6dc4418b48b5cb8b29502c8afeb6e98afe44cf8af84cfb8ac17e738abfaf948ab4104f8a9ebdce8a6dba9d8a552d968a4c953f8a3c82fa8a1955c68a0a4e0789fcd2cd89dd0e1889d5ffa789a229f289a130ec89169e8e89165f0a88fb63bb88ad036088a5df80889c07e188735286884bba728838f2808836cf1088224f7888169b3387e5061187b1a7cb876e34d4876a3a30874632898727156d870b5f5086feaa8186f7b91a86b8eb9186b7e9c1868dea0286827edf8682793d868220b6867a2542866ddc3b866d26bc866a1b9286537e36863697b1860ce1e785d11ba485b5265185a209ec856f4b4585455c1f8523b80484ab5400849e60e1849baa4983f2a7b683e4c43983d75a3b83543a07834cc7dd832d03f88319b5978308ef4882d0bd18829bb01f8285f0eb8269042e822ef92a822838b7820ed11d81fd1df881dae70b81c1ba018169f32a815af3f1815ad5c381564ee181506df480fc919480e6d77980c4135180a1f36f8093e3788091010b805e6050800d94d77fff567b7fe8e5c97f74c41d7f5e10407f52327f7f4df2177f488d467f3050087f2b445b7f1f2ff47f1806377f1305ba7efa5d917ed8b23a7ed23f657ec35fb97eb79b0e7ea5bdaa7e7b31387e6a03ad7e5e22ed7e0b28cd7de098787dd5abc47dbb8f057d6f7dfd7d417f327d1602557cf972027cec0f917cc77f737cb727757ca0c2787c8f51ab7c8b6ff77c8ac12f7c82b0687c819a997c5a383e7c45259c7c41e7987c3ff25c7c3347477c33051e7c2c95177c1d091e7bc5c5f57bc49f4b7bb12e747bb0cb117bada1297b9d66317b77615f7afeb8f67af8ae317af124447a8adae87a7be4677a7426987a6a0cd87a6691e67a1d9bbf7a06600d79fcaed579ddcf7879c905bb79398e4578fcdbbe78c78550789edcfa7886b3697869bca7785b438777eb720c77cca99277c7df16778c3d147767b80d77576203773edf5a7715bb4f76c26a7376ade30976a07b7276972a48768b28f17649cca275b4d705759c6e2a759b86cb7575d9337575210a7547934d7503917074f78d1f74c7400d74972b2a748af94b748a4df674847e8c7478ff12740caccf73f7e18c73ebd11a735aa6027354f1f3733a8e61731deb6e72fa8d4372ca5f9572bcdcb8726ed893722aee9e721171507201996a71d9190971ad82757170f96c713dc529711d023170e17dfa70d8351970be275170ba554170b3aa3a709c0d9670926fd3706af5f07041ab09703394f36faab4826fa2355b6f2473426ef824206ee4d8f86ecacc206ec41eb36ea332a16e9b59366e795f066e6d91c26e34fcec6e249b9b6e1c5d276e15d2856e09bb476daae0676d74f6c86d49a02b6d21f7626cdd8e9b6cc5678c6cb14f3c6bf0aa7a6be97f096be4dd366bb4a4cb6bb349a66bb0deff6b79cd2c6b6d082e6b3eb12f6b1cbb2b6b01d5396af7ab096af07e906ab9716b6a9292af6a9228cd6a81a0e96a5a07006a1db4eb6a1aadc769efae3b69e43b7369a3a9b169950c2d698d34266978ef3d692e69d4692bf03f691a145d691a0d6a6919175368fe773c68efb3d968e2ce3368c9b39368971036688645e3685473b6683f21356809744167a2749a6758ef1c6754112c6735fc0b67187ad066594da76649745d6628925e65f72d7f65e67f6365ae5c186596dff46547d8c86522f969650e252b65031ded649e6c3b6477d6b46471f5cc6421c0df63f4d29163ec393a63e8940063e3665c639ef59e6378a83763726c17635dcad763344cab630b504f62cdbf8762b03ccd627996a96276d2e06260f73862587faa62432d29623a74706217dd4b61c7275d61932f406167cca66158ed1361259551610541ec60f2434b60b05574609b02f36086c180605f14d8605460b4603f83bd600284ae5ffa34af5fa3a9ce5f9c2f2b5f95957f5f8cf5865f7d16a55f6051225f31b61d5eb39e2c5e86b5f75e720b835e4d0f975dfe0cf45ddda69d5dad6d2d5daaa98d5d917fe05d7833485d20172f5ce648e05cd0b36f5ccd76b75c6e9ea15c4a76235c4621115bc45b0b5b92f18a5b9247885b7a8f0f5b6434635b6139e65b1d07ab5b178cdb5b14bf225b07b52a5a9762a35a817cab5a7469625a6e16485a5d94545a343d685a023da859bd6c8559ac935659abbdcd597c06965920cfd65913d393590992fc58fc76fb58e1f26558c6f0da58b50a7558a6946a5894531f587f009e587472cc5836268657d74ba657b90fcc5772ef8256fdafa556e85d2456deb70c56d4bf6356b4af03569290f65684cb1656809f725667489e5660ca61565f3ece564a2d0556392ee2561148755606969955ebf0e25598b8bb55735637556e6cb0552ca07b552c952d55176f3c54be940c54a202cf5492ea4d549051bc5401eb3e53c1787953b5eeb1537106c8536a4d585333b927533266d0531dd6b5531b097c5303c79f52c5ba9c52c31cb25295a57a5235df805230dec05220f1f152194e435201e15651cf0d2051846a8251844e26514a3e3f50f8592c50f4c6ac50e926f350903e94508a92475089e632507f7783504644555036f52550003bde4fceb7164fa82a344f9c2f024f9947644f8b44b54f429f184f30ac6f4f1e058c4f0eb5064ec16d524ebd42374e7b693e4e779b074e6c12204e32063c4df0d6e04dcd5dc04d8882394d6626284d382e014d1092d84cf2d8af4c902c0a4c8811e64c86007a4bfd89514be8b7c44bc7a7a84bb635ec4b79ef5e4b769d074b4c64124b3e5c284b3883854aef5d004ace56824aa978264a99fa244a02c5d749fd4bee49d47e4749773a73494ecfae490d169c48adc456487d62384866a87448577a984836f48f4801bdcd480170e047f5347047e8f07047b8f0e0479c4f774787b152471d25df470ac77b46f9f0b74694ef18468dd9174643b218463035b4461faf3b460e0714460a5cba45dfc2c645dad95845d0df3c45ba41e04572839d456c7fe44538a925450b8bae450833e044d5c09644c3cde244a9775e44a307f444a0f43a445ff90c4452816f4433b511441217aa4406ba2343e9d7c443d5dc6a43c44bb743ad63c243ace4a84395f77d436df88a4358f7a6435224cc4350b25743495424433fa57f42f5454442ddd16e42da446842c721e042b38b87423d47c741df032641de13664170d43d411162aa41028f54408d5035407a36f94078000b4036799b3ff6efde3fd560023fd523113fae8dfc3f9c72013f7a21b43f6194ad3f394e1f3f23fb9e3f06598f3ee4f3753edb87c73ec3ae323ea35f2f3ea0fa003e8ba77f3e7ec9e13e68a81d3e678d3a3e5965b73e2305a53e22c6213e0c81543e049ba93e030d743dede3b83da80aab3d4c63583d2eb68f3d13bd753ca7fe0b3c9340243c45b9823c337c843bf615553bbff0bc3b77c5453b69d9973b5fe54d3b5fc2893b5d2d6f3b5049663b3c24153b355e5e3b00f0933aed46f53ad4c27d3a9beef43a765e353a5f71db3a45b81e3a20963b3a115c963a0bc13139ee6ff639de4bc739dbfa6439daea4239dad97839bc01da39b2fb3b39968154398314e939812ed3397748653963727f394c9af438d6e44c38a0d629386cd4ba38592ef4383ab4ed382d9ce5382b5c0e3817755137febfc237c1515837bd9a4e3788a80a377a00763776641237505b253719e72f36e31bfc36ceb50a36b26bb9368e8a1536838e6f365bb323363064ff3625ff1e35fb117b35f77b9635f36c4c35c0810635b0bf41359b6cc03594916c358fe67e35724d64356c75c135110d2034e1f76d34b75ea134b3c597349bd6ec34831c8d34812b34347efd9034746c1e3429b72d341f6cd133ce8e3b33b58dd833b224c1335ca98833397185332dae0e332afb7a33137ef733094edd32f7dc0032cd05aa32bd195c329313b33292a75b3231233f31f6490431b042e1319a49a4316d2067313f6c35310d5f9b30f30bb830d22d0c30cb433130a246ee309430d8307e708530369b6f2ff9337d2ff325462fb6ea972fb5563f2fa59f232f9a589d2f2c69f92f0f36422f047ee92ee1b0672ee190e52ece2da72ea835ef2e9598d12e4e83142e12c10d2ded72b92dd4556c2dce7e872dbd730c2d92d2d72d882eaf2d6d47c72cacbfbc2c99ac1f2c8faffb2c7a7d2f2c5ef9f32c599a792c533add2c35067b2c1812e62c117ae42c06b7ed2c053d522befead12bd4048e2b9ba0692b3baea32aff7a232afc1ece2af2c4b22ac66ec62ac13e1c2ab11c452a479f112a2cfefa2a04559b29f8ec7729e31dba29d25f3429cccf2729bd0cb329bacf1729a26c9c29817171290c95ad28ef8b2328ebc8a428ac8c922884ac632878cdcf287031b02868f9ea2861ef9f283f4d69283bd8e028296b6028038df227ee3b7127d7cf5927d6c6ac27986f142756d6122719b8102717fd9027093844266eae19265f0c12265cbbb72641530525f6605925b6eec425a8e5f3259ed6ea255aff26253ffc0a2532481d24efe51c24ce218624ba319224aca8a324871c5b2451c9e423dda23023c34e792379f8d9235afb102357f92a234d534d22ce50f522b7f55a229b10552288ec06228113a8226240c322591a7a222e5e792200fe6121e96ed121ce986321b5134921a71d8a2193ce75216f9ec9215a445d2126f56520af45e520a001e62095a8ab20931749208b3dea20817d0b20777c5420448cdc1ffe7cfa1ff6eaad1fac560f1fac0b1e1f9e8fe41f42ae7f1f3f16e61f16f4371edd36241ec856771eb81c211e87f3331e5854b71e4e9eed1e417e901e3829071e02a8111dfe02f21df91bc61df694a31deb158e1de314da1ddb4cf31dd519671dcdc2591dc40c8f1d80b3141d75d5b11d6e36211d6083301d278e301d106a8f1cf8438a1cb7ae541ca982a21ca6bcf61c9f78941c86dad91c7fcdab1c59a6d81c2f67951bf53b4d1bd072211bace4bb1bab297e1b3b58031ad87acd1aceb22d1aafef731aada5a31a9ae7b91a99b49f1a799fed1a67477e1a02ff4819e0e900199d0330199b7ed619996c8b19868150196c86c1192e27f61912817718f5f71e18f18a6918dd6a1718b39cbc188527dd182227381802441b17da269e17beb3e5179edb0f179e9b8b1764e6c1174f94401713d4ae16d5a1e316aac8ea16aa8bf91691da2316069b7015ca545915b0f0af15af51ee156b7979152be56215200ea115029eb414f8240b14dbbab714d833c714b7dcee14afdfd5147182be146fb17f14595825141cee4f1408c67914077bf913a5764813601864135e3ca01323fcdf12c8f5031277f013125f5493122e97b0122c7e461219153311f2156a11eac92111e6fcf311d5045e11d4c23511c1dfa11167830c115f913d11528828114c301b1146234f10d58814109b485310949a2d1053120210505979102f1f120ff5140c0fca0d530f6f50eb0f66ff880f4c0da90f4746fb0f459cb60f3ee49a0f1440590edece800ed2071e0ebcb49d0eb565790e9a0dfe0e7578b00e6ba6980e2830fc0e0be5a10e058aeb0dfd009e0dbd244a0d93b8170d5e496a0d34216a0d2dfa2b0cef62480ce69c5f0cb331a90c77a90d0c4953a90becc4240be1267a0bcd9b290bc700e50bc56f560ba09e520b9caddf0b9846390b6ec0490b6550280b56941c0b4ff8e50acec47a0abb419f0a5620aa0a4e02760a2b3d5b09f80ce309e7891809ae69e609a8bd18099a98aa09939d520913f95308dc4b7808cddf900891d9e10884cb81086fb28c07f34d9907bcdd44079b11d0079aa160079472b9076cc4b40766222906c78856068c2c0b0683e989067a3d3e06682993065bd2d40653399b06471078062d2e30060ab24705d1d09b05ce6f8805cdbe0505cd542305bc7e1a058433280567c34204f30f20049384120486c547047dcf4304687cc2043d1386041b49d9041b1c1d04088f6603f33ce503dfb23a03ddea6403c889b303bc6ef903a4c9ef0398f20003920e54035346d5034e46d7034c4366033ae04d02ed688602c3b479027ff71b0257fbb50244686f0207a7af01f66bc801f3069301926791017e059701529c160144d71001343a8d0127ba3b01276555011b8a430114f47900fab9fd00d797e7009037ff006520c5004ce796003affed001de71b
  | 8 => 0xf9c37df1f86f7c99f7fa3cbcf7e4ea3bec767c75ebebea17e963358be4d26981db5bfef2d38fa0cab14ce690b03b71b1ac4c85fcab52adc1a0f8512e9e116f9e9631f5119123ce9d8dd16a578a6dba9d89169e8e8727156d834cc7dd7f74c41d7ea5bdaa7a74269872ca5f9570926fd3703394f36e6d91c26a9228cd5d20172f5c462111564a2d0554a202cf4f0eb5064c86007a4aef5d003a115c96332afb7a2d882eaf29a26c9c1ff6eaad1eb81c211dc40c8f1bf53b4d11d4c2351167830c0b56941c02c3b479
  | 9 => 0xebebea17
  | _ => 0
def PT_I : ℕ → ℕ
  | 4 => 0x2823120004e035000015035000015721400003122500018020200015a2100005a43120003762130002952040001e1a2100017934100008120300017935100027220300000c2430000312240000712030000ff31300001d23100034634000029c30300019d35100008120200039521400017933100049370300006b20200009f304
  | 5 => 0xcb7360000fc93500002562030001fb34300035f31300039b2300003903600005a53600003d7260000808350000a6336000069a3500002a62020002e43040001dc35100066136000052835100009136100054175400018c340000053205000ec026000017b35100035e22100052b75300054e2160008fe7210005f33610005f93510000653600001b6202000001214000f703500001fc20400002021600095334100044235000019f351000e8f3050004c034000015730200002b361000d6d2040002d226200040b21500001e3010010822610006b726000034636200003c31200010d332001080260000737321000dc1350000744321000d2526000066e3600005a22600002b0262000104351000b40206000904361000892b52000cce3600002d836000108f350000c873500004e97120008e9361000e7c361000270206000306363000105623000d4c350000d162500002ff361000dc13600004827530001b4320000104301000e0e36000000570100038c321000aed321000373320000e8c3600000072120001a92230007a5204000e8a2040005cd2400012462600001553300004712610002c634000037a3120002f72040004bf33100027b23000105e2050000da26000065134200082a2060000583600003052300004113600011d22600008b930300080133100028c3600002972600003f575100022e20200000f32000009733000000231000027236000005835000014626000005e33000027426000008431200009535100022720300018f3600003583600008e620500008c35000065a3430003ed216000f55360000c783620000ad23000037d34200038f36100038c361000020210000f2a36000027732100086f20600044036000008a2300012952040007853150003632060011ad360000a903600008903600007b53530001d52230001cb3300000262320010f32020006b83600002442200004f7360000ff720400024a350000fcc360000684360000ff725000034235000044e3500000852150003777540005ee3540001852600001123200010ea3600009d82030005743310008ba360000fae230000e7930400034f2600012933500006a1260000a2d26000005d2040005ba34100034d7150008cf20400036136000035f20200069e3600000c5b020002163610005a4312000882204000e5b3210005f33510005a73210009d03600002f720600020f2400007f0216000ff726000016430100085235000071db500010532500007dd3140011033030000c924000010e320000684350000f9e2600000473010007cd2210000f52050005b6340000302754000d6036000105e206000f55350000614260000bc833000045a32000042633000003d2340002bb3500004f73500002ec7530008ef21200020a302000094210000ccd3400011793610000262340004393600009f2305000e373600006a8206000bc63400000e72600000e62600001e53100002cb753000134350000c9c32100029d36100045a3600002be754000c21351000db5362000a88321000cf233000001e361000bc63600000082340002183400002507130005033430004d23600008d332300037b2600009b3214000594215000820320000361350000d2b360001265350000c3e36100086621200008b2600007b97500001dc33100066031500068e331000de47310005833600001f7361000b8036100009f22100003536000039d1000006d0361000335350000bc12040008e620600105320400066134000082c243000b803410006df351000a7b35000025a7320007fd340001138206000c5b2050002517540000362030004a634300020a35200007d3010002437150004993120011d1360000f12340000507360000c513600001f23410002c720400005f34000046e3120006ce360000ad236300096e2400006663610001c73400005dd7240007812060000072600012a330500010c250000ab7362001096350000d3626000004b3600003252050002b63120005623400000fd33000077f36000002c33100098f350000c72204000d31260000a41203000440350000c793060001933510000d821000002e220000bef34000125636000096236300004b35000008b204000cb035000128f2600009563620008c23630003e532100048a2610011c6305000b9a350000f6a361000c56360000a8c3510005b63500000002600005ad3610003cb361000b352060003b623100108f3600004da205000a5735100003aa0200006b21200000f360000b6b21000001e3510003993010006f5260000d8e20400071422100090432100065d2040003ab36100058d321000184731000de8212000a88361000a573610000023300008e9351000fcd75000016b26000003e2010002d522300008932300014c210000852360000c5d3400004d33600006832030001ec24000045220600011a7510004fd3300009e3360000ff53510000c43310005dda320000d532100036d2120002d0230000cb036000039e3400005123610003a7350000a3a3510009c8305001025323000101210000e4d360000aad3600001af351001295250000d012050003793600000fe301000798302000e1935000007c3400003073600002f53120002c7230000b743300000cf2050011552410000a6751000fc93600009452600000a27510006012600003ac3600002d8350000470350000041320000044341000900240000e0732100100f3600007b023000066a36000025d2010006b835000098f330000765215000f7e36000026e221000278214000a1e3210007c03600006033600008cb3610009d43600008c7361000bab7210003fc332000ab43600005416500012933600005dd2320009b134000066e350000b47360000c312600010d33050000127150003d933100000671500003a7130010ab263000818b13000742360000c312040001b62210009612040007883610006663010005dd632000c63206000b0d36000020b7050000233600006e3350000a43250000bfd3600000e4203000aed36200051b24000022a203000d862210011c636000028031500026e213000207360000761361000792360000388362000d92361000e8535100061920600036d314000bf72400003113050001da34300086e3600000e7212000aad35000052f22100099e2040008133620002f7203001162202000750350000bb6341000deb360000851351000ea436000077f35000086e340000554360000c8a350000d683620008453410002fd3050002953600012797500001a13010001e03600000a72100000e236000084a260000ec936000058335000003d232001231220000cc42600002eb2100010ad35000031c3510001c13210008453510005a12060006e3360000b51360000090221000ab43500002413500004c633100018134300006834000040f23000081726100056d3210006d0341000e543600000683300001962130007f021500017b36100067b2600000e23400011f0360000d0d3610002a5314000b372210009d1360000034313000a313210002b8724000c72260000c892060002c634100013e3240007cd2260002ae721000c82205000b14251000d9026000000f3010002ff3310002fa3120001a13610006992030007c8263000ec020400086236100044635000000323000003331200004b340000cc53310003ed21000079d3400003432060000f920300010e32100044636000029b323000002360000cb73610000ff210000e8e36000075b3600011d13500007a02630008e8b5000101fa0200079d350000a4b26000089034000100a6130003532500000112010010f7351000bef350000cbd2400007962150006e525100001f340000e653610010e1360000050332000a823600002073300002d62060007503600002bb330000335360000096343000be13500005012040005c23210001af342000f8d331000dbb36000096e2600011df2500007843600000813210007613210005c5351000016362000f7e350000702350000d2b350000a2b360000db43600005b63600012963500002ca36000052d362000594216000156360000882221000334332000c20361000353260000ef736000050d3610007023600010b32060002c12040006763600000413210012033510001cb33100003f3120000c7361000cec3400008822600009f7205000047361000035320000796216000373243000f083600004e636100021835000026d20400008b250000231340000c5e350000de82620002183600011d63600002a13050004ca330000222240000d71260000349232000197351000501205000bc1205000ebd3620000852160006d0351000514340000e86705000b30360000eb4363000a323600003313600007e43500002313600001783530011f620500051f3620001b8321000512321000d86220000259101000c7f350000036210000113206000e393230003c732100030522100055a36000014d36300079f260000112360000adb20600070c3600002fe2210002272020008623510010402050001933210009c136000013f3630002f032000053a36100000d20100038c30100061e3510009bc30100042521500011e342000c4635100044e3400000583300002d22430010d336000084c360000ed7323000820330000c53230001191205000502361000418360000f7036000092d22000060d350000fa2350000e19360000025705000056201000e1e362000474361000ec9305000870360001206312000f0f2600011b426000079f2500011f62060000d83240009e4360000536203000e0e350000466321000f7d715000ebe3600005bd260000a1c3020007ef3210007cd2200000103600000712020002453310002d8340000f452050004ac34000009d230000ad2362000415216000870350000dbf3210000843130005c53610010b32050011b6343000d5426000103e350000ef1206001102705000aaa3310000d53610003793500004522050012a1350000f123500006d835100107d20500017532000056735100069d2050000f520600015e240000a8736400077636300058d361000804206000339204000307350000ee320400079f2040008bf230000001210000fa6202000ee32050005113500002fd3400009f720400002c3610009df36000127f30100051d261000f5b2120010e436000006830500004d1010001d924300109f206000068360000696205000511360000ed835000032b341000c563500009670000003233630000753310006a43500000ba2010006ca360000fb6750000ab223000004436100086f20500107f20600080836000066833000051f31200038f3410005b5330000512351000eae3140002a5361000ccd3500001a73500002f432300077f3400007923050005af3600005d621400000f35000015730100049435100024533000031d35000020a312000cfd360000342360000d6d20500068e3300000c4301000d7f206000caa3600001582430001f23210004de362000a2b35000059c3610011a72060004c035000006d2300011d6305000231350000a30350000454351000a4b20500001f30200098c36200108626000009f2040006732040006e52410004543610011d225000035036100105822100096f36200018c3300000fb331000d26304000ccd36000043326100034b203000853360000cad22100006722000041c261000818714000de675400097f3620006e52610011382050010d1360000ba72600000d7331001265360000b10360000cab360000310301000964351000ab036000000235000019d204000c8a360000431361000f9c3030006b020500092d2050003ab3510003ed215000ce63600011df260000d603500003f220600024d3610000632040008d1361000250721000501206000240330000130303000ec72020006fda20000439305000541a020008ae3610009e3305000ce63500000e23500000fd301000899361000c7032300021232100119120600047e34000079d3300000382210003432050004313310003363610001e03500000463400000292430005dd73400038f35100020a3620001ec2600009bc341000358350000d342060001e23600003462600000d533100103e3600003363210001f235100005233100093535000073235000013530300015c362000dc52310002ea320000acc3500007da3600007e33400001a335100027f20300034234000129526000069a3600000c5b1200064626100001d3100006852300006641000001b8351000029213000cd2754000e0b3610001063310011c97500010853600001983300006a026000005930100107e7210005023510001f5203000b1e305000d923600005e33610011c4350000eec23000039e35000004432100019336100106c721000abd262000c6b34300083c3610009d13500007df3610000e93600006e036000029a3510006ec3120002c125000022e2620003dc304000e7b2140000d920200003f30200006024000026d2500007c036100088936000092d21000022232300029a36100091c3600000cc312000a7d2060002c126000021a3600004ac36000074b71500100a724000d0d3600006ee350000acc340000e44201000534330000bb42050000e9320000b1a36100123a20600000b31200008d361000009321000d3d3600004ac305001296360000e0b351000378305000776362000541a01000474315000f9c3040001ec25000061920500082036000021630100021d260000036321000b40205000541a52000a4035000063c2060010f92050000523610007463630001653600000bf230000a8a261000207340000ab92300000d53510006402010001a422000059c3510001bd35000091d36000001d36000019a362000c4561000008320400083a361000fc52010005933500005b53400002163510005933300001f236100007c3500009612500005ab36200000d3320001343600006bd350001209260000b7335000032e360000a4326000016920300018c35000048334000005935100060a33100005620300084c3500007943120009d43500000292010002bb3400009c8360000431341000b9a36000018c3600001b8361000b6473200079d36000094723100017b321000c7f3600002bb360000cbf3600001af3610004712510012963040003df260000dfc3600003252060006fd2200002506230002163310007a635000067a36100067636100096e25000091b2510000503300006673610005f6360000350351000166351000c02705000f6c340000d712500000ba261000744351001184360000d152200012462040011df24000030b3630008db263000db621600047e3600001c426000023531500065d2500011d2204000350314000e9a34100108e3600008db204000153350000660361000f6c36000085c3500002b020300039035000064621400043322100034d7320011152060006ee3600007e43600009c73140001af341000002340000d882600001673610011382040012a33600004e022000004833000074a361000ab57320006e4360000db9204000208204000534340000c52312000a8d3600009df350000165305000b367500003bc36000030c750000e543050008d8321000f12360000337260000176340000c793050008c83210003c0202000294361000c2b205000cce350000153360000a7c36000096934000000125100019121500058a362000408212000890350000a9a7310001b13130008313500008d1360000d30360000047321000655260000da634200001a2600009fe32100089d3620002b8714000a5036100026a206000c903610000832600002eb26100085133000003e2600000473510001612320001d92600001ff202000a1d75400010632100071e350000ae1361000a4620600024d314000707360000059361000c0a360000aad34000069b35000030d24000003735000004435100109f204000ccb26100061e32100089fa0100105e2040011a72050009ed36000073236000060d34000105630300005c340000e9d3400001bd36000107f2040002782060005d83600003c32050009a5751000b6f206000b1e36000096231300003820300022e252000c632050001e230400024b751000953351000b2f350000d303500004423600005d8350000c123600012a13600003442600007b72210005e73610002aa2100007692630004d1361000049340000396301000ef12050003832150002d6205000b733600005533510008ff206000034323000216341000180340000842314000167351000778360000dbb35000056732100029230100025d251000528361000169206000a7b36000043f3620009ed340000053204000c2a20600007f210000d942150004712140009137530010402060001c32310006a436000037d362000d6e25000007c3300005dc2600001ef360000ce2205000228202000511340000c5b206000020215000572350000f6c3500008c575400009f260000280361000ad63510001123500009a4260000f9c35000082a2050000e4204001096360000895a21000e4024300030c0000008893500003cf36100072b323000d712400003ce36200041c3600001b136000013a7120001bb2060000f0305000a423500002c03120001a13510003aa3410012462500006fc3630009ba35000012c2600003913630008957350011fa3600002cb0000010d23600002a136000028e210000acc36000047f331000a0520600013b210000f4135000066130500024a330000a34350000ba83600010b2360000a303600005152150000df360000c6b36300035136200011c321000f18350000425216000f9c3600003d43610005e73510002eb214000339361000f9f35000050c36000060b2600000ba2510009d03500002b124000040b21600011023000050835000013e22000026d26000008521000065d260000a05205001104206000a903500009443500003a73600001c132000110726000013121500025000000127a36000127026000021530100020920400038f301000c2b206000e3a204000e5f2030010f826000027020500033d362001296303000fb13500011ad350000c312500009092230000e9330000ed42050000233300005333600009023610001003030010a8215000f273600002fd360000961260000d6d2060007613510000c73510002bf32100055a305000a5e3600000e62120009fd3610002b7361000e53b500003db3600001bd3400006f13610000c8260000db5321000086360001090260000ed83600006df3610000b220500029636100005132100022e22400103b2600003d43510000fe341000755753000ee3206000281361000e503500009f7260000b4c35300066133000038e2600009443400011c436000026e3240001483210004933610003bd36100073b754000f0830500029d35100000126100047e35000076371500015536000111520500033635100046a361000ca4360000b1934100128d73000003430300093536000037836000024d31500090235100022734100056f36300008931300056836300021a361000a7d2050004da206000998360000cd5260000e132500006c9a1300034c3510000832010003113600010532600005a924000108e35000051f3200004972410004a5313000bef36000011a0000002ca305000dee3500003c3260000f463400008e4321000075341000666351000697753000105000000c8e2060005a12050001bc361000e8f36000084c340000dc9340000683206000222220000f4635000029a34100065136200064523000019c331000a8d3500000401000006727320008aa31200122b35000042c263000efc351000321202000c72250000d4c3600009e43500000c500000081435000064b30400040b26300003c212000efc3610003db35000015d36100002b20200006c3010000a00000003103610001a630300047a3600005c53410003ce360000e4d35000063c205000131363000ab03500005ad321000ace623000dbe3600009cf3410011193600005f936100020735000049335100024a3600000ba2140001d035100003a00000127a350000a4320400023536100023f34000002500000107d2060004d3350000b6f2120005dd7150002293630003e9340000019000000ce22060009f23600005907350000120000003013600000f03060006e1223000006000000005000
  | 6 => 0x533700006102230001c0a20000461e150003e73520000b435000054ab610003393410007a13030001a63720000e7b400005127500003d12040001a623000005064000060b70400060e6400000e7a30000224320000295605000257a020006b9b300002f06040005113050002373510003d831300033db6000019d3230005c13230001c36040003293130007bdb5000028b220000313e4000078e1000000f032100015e230000637b6000032635400000c320000436320000299a60000728360000281221000616f030005d43030002d6b210002477130000e7b3000033366000003f3610001f310000033137000003e3740003d3100000268b3000015e27300079a3600003b17210001d47040003f8b4000004423000002a20500029f6040003b4760000321330000239a040001de7030004cbb3100032637000023e7650002c5320000313e010000bbb400002942300007c9a600005ba22300066ca6000072876000003460600019160200023c22000058460400023a7210002512200001f510000022d7030000f77600002ef23000013c70400041ea050003b32300002153520003512060001cd36000018b2400001bd3040004bda500004c02200002a8b500000bbb600006926040005a532300017e36100022d76500040910000013331300019b503000049100000366b600005fc36000055537000002f2330006851000006e3b600001422700006e6b600000af22000004d230000125b6200051a605000166b500002583200001763710003b07600001ccf040002a562600019bf510007bdb300005f136000000220100021b765000656b50000215b520000495050003e135000013325000006e7140006a33400003131020000bba300001f810000020731300001437400001231000018a50300034427000059b223000214761000015b10000033303000393b400007aa61300078e34000032c71300068d204000323b310003e13600005d02230000143210006623030003bb36100038430400009d10100051a6040000753600006de22000027ca6000018af510006a6b500003b1b400002fa34300029fb2100027f30300007c3200001282500001edb600002bda500005e5a400000133010005127400003722400000122100006e610000030260300009b10000020b76300036f60400006b33000076060500003f70400058ea4000015c27100002a70600019c10300031e63000019b1010001b7b50000016b60000157a500002476120002ec3410002157140007916050002f5350000500a6100031871400020d20600077c3300006bbf04000590a0500019b4020000023010001f97630004eb3700001f87630006237030001f576500004b60600000fa4200039f760000299b51000008b620000c410000035760400006b23000018a101000656100000572b5000070c1000001c26040002907160001ed726000461105000318a600001df360000350a6100010d250000193205000129b500001442700000732030000221000004286040000b2a6000018ae0500018a40200013d3720001dca60000130b6000013b321000313b500002956040001e97620007d635000031660500063eb6000032633000027cb500003ca3200002f67040002d632100059020400020271600051c36000072db4000007523000013cb300001113030002f0b60000015b6000036272400041e70600003a705000584a60000049f320002727050001b630500073160400004e60400000fb120002cde500007422030000b824000033b7040002ce34300044ab400001bd3230004615050004c7b600005a26060003847500001c27050001f373100009670600014c36000029232100021d2210000d03300002bc2210001d7765000003a500001d576500046ea6000013c705000020321000356b600001aea600001d4765000134b120002cf3600006f13120001812300001cf7360001cd7610006d71000002c43300005906040003b07500002452600001cb7610002ea2040000eb26000011bb2000021ba400001c2606000461f210007b260500020260200000037000002273100026d2030001e6731000286a4000020c2030000333630001cce01000003a100000e02500003ce3600007dd3700001c37650002a32200004e83700001c27130001d77040003fa2300002266050001c07650001d473000035536300046f70300036f10000023aa4000010d31300020ba41000707603000050a4000041e604000029352000119100000327b500006cda020001b77630004e731300001a3210002b83700005b836000014b20200065da04000447f0500002434000002335000018a100000188a50000198b600000153100001113730001d372300028732000068a100000030205000510604000623b5000024771200040771400010f3600001ef20200077ea400001133300003134010001152700000f82300000753300001ae7650005863600001f561200061570500018f3530001ac7200000273300004463600002b13700001f9a410000f52100006b6a600004a2373000612b60000685b5000068570400068576000001335100053d37200077ea6000059060500015333000029e3430001c173400002a705000012351000333a60000538373000183b500001f4b6000053737200022122000057860300001024000027236000064530500019b75200019a765000015b40000001301000492372000226b60000313e5400002a2060000353510003d91000003a236000019aa5100072db50000313e5200048f32300048e37200060eb600005f51000002373600003dc2600000ff221000362a610000fab620005966140001341020004c53630002a8b600001a030500016730300017d6050004676140006b6a500002c0305000380a210001ac71400017934000018a75200060ea5000034e20300058f323000286a6000032e6040001ef23000075c303000697220000527206000548223000117b5000010a3700001887630004ceb600001d46140005723500004be312000133203000188a3100040760400002e2030004ba3630007c323000009bb3000032035200028d1020001837360002d522100019873400051a1000000de27000079110000033732100032eb500001c06030007bb35000009272500018033000019571400004cb40000409b610002ad360000407b610007c2b50000115220000514f200001c26160003a660500002722100007e33000018ae240001c270200067ea02000327b600001c0a600002c6a3000061270300015e3400007362060004e9e0300065da060000ca37300044437000032a371000000360000164b500003b1b60000623a600007dd36000019bf40000615704000313f31000707b600006377040005b9a600002741030001533500006c133000012a60400050ab5100058410000032336100026f102000134a6200006e70400033d6040003b1a400001e9b600000fa2120000872700000c027000033b10000057b30300054a612000245b40000609a5000041e606000164765000333a0300032c6620000de32000018af040003273400000fab0200063070500016d30300006d32300014335000015a73600010510200008872600009133000015533000025b3430001cb6040000502400002fb323000681a400007732070006dd10400032735000039760400017d10000020b7610003c0a5000022db50000572b6000008f3010006bc20400059b34000014e32000043c350000237350000077270000623b600002c6a400000bc34000026121300002270200012a7050002bc2070003c123100007327000018ae0100012f3510005b810000050da600000a9373000649100000350b200003ac2310002cdf200001cce02000188614000134b420000506030006853500001f976100025237100025d71400061271300059e3400004e03610001142200000f83300003a660200009ba40000289a4100027410500019ab400000b21000005a2712000520b3000024730100057a30300016330300021b70300044aa40000461f2300026f10500006624000036f6060001edb300000a93230002002230006dd40300033da5100011b6060002e510000017337000042f3610000a82500000513210001243500000bba5000010323100031cb600006167500005d03050003b4b500000ae2600000d810200018ae430002e53030002e035300051c3700001d71000004fa10100038a2430000d510100005b26000013072600037323000003f6040000a72210003b4a60000302703000622a600002cdb5000033620200059eb4000012ab5100005e1010001acb5000049fa600000913730006603300002a8a210001d7b2100012d763000005223000467b210001d4b31000578b400001277250007bd7200000ef703000393100000129765000012370000735a6100059370600025da6000021c22100012672600008fa4000009b3300002cf3030004173720000433500002582120006b9b6000012db60000528100000238370000164b400005b9a5000040ca600000ef60300004a27000019be43000268a4000013471400011ba2100018ae030001083310002bf23000043d3700006532030003176210002223420006dd50500005f204000107b6000015c32100027270400078e7600001812040001023600005b8350000520a500007b260600009262600009ba5000040022000007c2700003626050000733730006c91000000a5b6000069e23000068c60600073110000015ab5000011771600035a2700004423520002b83030001f861400003a6030006a6b400001cc1000006232500006c5e020000926160000faa04000212302000299a400005693500003b4b6000063b71400009261300006f27000040eb6000008c70500038c22000006932300017422100007332300024710100046150300040c604000299a500000a0b600002d037100019be310003e83200006d0a60000313e30000083f5000004e6060003bb7410000682700001e733200008350300041e206000313f520003f437200071620700009c3020001e672400011b735000447e030000bc23200011a22000027ca4000012a1000001b333000028da020000fd765000313e43000059323000313f50000083f510007752300000ca2300000d86510003bbb01000198a500001df34000025ca3000018ae3100020b3610000d734000001e221000058260000510606000003b100000f776500008fb4000034132400036261200003320300010b3200003b0b600000f476500041e100000700a600001d5b500004c537300001d1030007142030002ad75000000fb620004183620000c9b6000028673200012d6140000fd74000016d32300020037000044036000054a714000188b510003a31000006792500000e77650000926230001b62300007846040001571000002a5b60000126a600001f93610004be36200005770400029c10000076060400025d70300012c3200003fb3500001f037100028c35000029f10000040761200054a7040004b83620000dc71600027cb4000019be530002a23020001c17210004b735000019033000022d6030004fa1020000fa71500028de140003187040002e57020000ee2060000403230006e3b400001f8715000461e130004561000001e131200008310100039fb600002853500001e662100053f221000357a5000073620700021c206000050a500002c6b500007c9a40000083e03000766205000234e30000193a040003d9b4000008340400060e6030007b260400075f70400006a30100027ca3000028d10100018ae5300019bf530000a0a600000dc6060006dd50200008fb50000418220000088a1200003b27100039f1000005961000001d43310002687130002783500000f7b500000642100001b7a500000c476500078e3600006dde300000382400000ef70600006c1020005f5b600006c9b6000066760500004950200061430300056f3700001aa32000018af530000bb7260001cdb50000286a5000003c3400006151000001ca3700007c2b4000019872100027732000047d22300045337200029963000001f361000461f43000049f010000a735100000a3010006cd2020003843600004cb7320001c162400070aa60000623b4000005d7050000a13400000ea2130001d47310004d033000025c1000000173230001333230002813020002a030300012d6040002cdf5400039e31200063bb5100060eb50000340203000034100000700a500000b276200031871500028f7060000f460300000c2200004c371300019be5100027260500068a7040000ae7620001b132100051d7150003f8b300004711000002cde210002a03310004e9f0300022b23000025da5000013d3600000f4a600006f72210001d5b4000030f2430004ee70400009536000025123000000c2700000913500001b820300010a3500000a573600018ae510003ca3620001a03430003e67230000052700001842310001a837000009d7150000a076500006623100066cb4100008ca600005e0a610004f67040000491010004cb6340002c360600028c23000035d240000088a0300009b76500024c34200019862400003f6050001cd703000707a400004c7b500001cd7130007bdb600005c5a5000003d3230006a8207000082360000239a02000542a5000004940500007a2200007d92210006ddf30000003b6000019b10300016b2300000f736000001236000009671600078eb5000046e7040003131030003ac22300010770400008fb41000181232000685750000088a0400046f3600002af22100035073100019be5200016b20200032a32100046e10000008f76300025630100007261000008c76200041b37200008c70300008a7650002e9243000459351000728b400006022200004a110000018a10300039334000078e7500000a820300032330100042cb60000083754000318b61000461f050001e9a5000040b37300030f2100006753600005d563000024760500018ae5200033f250000127713000313503000584a500001c32600007c2b300002353600000de22000021ba20000428b60000015a5000068ab600002f061500003532100023134000006334000002510300036937300000e23000017533200012230100019be0100011970500038a207000114320000092b21000008b020001972200000727120006ddf40000313f540001cb605000514e50000461e53000520b40000047b30000584a610006b0a300006c6b3000044236200008871600006e76500050623000019c61200019b10500071f2030002476060005e5a3000008f10000006ea5100074aa06000272a6000070cb40000048320000461f1400052a33000048132100013d35000051236000038935300009bb600001f5b500004096040000bbb100005613700003237410000aea4000050c3030003b11000001d4b600004614040001de60400053ca600004c7a5000004433000018a105000237371000234f50000116330000572a6100064530600017522000005d7360000b260500006a20600070a10000005b7650001cc4030006bc20500068b20300004eb20000616e03000656b40000681a500007db370000323b510001c720600030260500051c33000015937000003e32100020832100017a24000046110200062210000020ba510002333210000c4b6000018ae0200007f2030003026060000507650006371000001d534000017532100064034000078d2210001cdb4000003910000004c72600015137000041837200004b7610007b210000073b7600002013700001cce2500012da500001de6060000c970400051d7140002cd1010005fb604000350b4000073b36000013b302000362a6000009d61600014937000000fa520001c76060000543200002522210005ed3030003cb3720000577140001ef35100030eb30000728b6000061da60000022a5000003f7610007de370000472a500007a8a60000640b400001d5a600005107160005e5b600003b570400032eb5100041ea060004e830500002a60500035120700011c32000013736000078e3500002cd5010000cc212000083e010006b3710000768303000214a6000003a71200004e73500051d6050001d5731000039716000286b610006a7e5000019b4010001d471200066e207000034761000072615000049e530006dba600002f671200006e614000616e0200005ba120001936040001e33610001e7330000590a0400064073000022da500006232030007281000005352300002cdf5200041f32300011e2200005b87600005fe60500006832000005b70400029071300002a7650005f57040000b920300018a4010004c3b4000003f71400019be24000580b50000578b6000002276500019be230001ccf4300011834300015ab600000f461200023f2600006236030000167260002adb400006683030001f5b400003337030000157650003dc6040004b11000002ad1000006c5e040001f8a31000253101000334321000234f42000472a6000019bf5400038b2600006dd500000333a5000018ae2300010b34300010d2030000a5b500000dc1000002b533200020a33200021aa41000047b4000007f223000306b3100063ba600001b3360000025714000119715000083e230005a2603000485b210003061000005e7b5000010435400019a71200013f2030004047140002cdf5000031c70400000372600001c21000032a351000461f250007c96200000192030000193030003ca3120001f4a6000008a7030001f8b610001c3100000461f1300017f3020006c5e050004567320006a71000007d733000024570300007a32000005f30300032335100006cb5100044ab500003a66040000a0b3000013b2210001b7b6000060ea60000129a5000070a60400041b37000000f715000188712000049e320001e9b300000b26600000c470200071aa0200003961300007e223000313f510005dc20300062365000043f605000083e3100000fb32000088b4300055110000001610000020b10100019510000021b6030000727150003116030006c5100000472a400001dfb600001f36240001936050000ec3710000927160000e93700000db33200017d7240007c9b300004046120004fc22100073b61500006eb600000c12310001de7040000e337000002031000022332000073b61400018af4100017a220000199313000433230000050a200000ef7120005145050000d334300067420400070222100071a62400049f703000684b50000447e050004a173100008f602000514e1200000310000023440500000fb520005144050001f91010002072030000d81030002d7372000088a0200012a704000380b5000025d6030000d51020005b936200012aa600003fe2050006a75000001992210001ccf0300005ba0200017822100011ba200003b41000000483400001c210000005b2120004b9a40000234e53000214605000456a500000292200005753500003442210002c3605000268b500006f1b1200010d3030002ba205000245a6000063eb50000049e42000057606000731a600007743020005e5a50000083e5300060e7030002f73610000b832400075fb6000038936300059a20300021ba5000037427100028d5000001873020000b433400004eb1000016936300016720300054c10300028f6060000ff270000446b50000047a60000072a500000182010000a5b2000004a22300008fa500001c523000025da400003937600002c3604000553203000313501000706705000083f530002ad3400003db3700004da60400006f22000016131200006e6040001f8606000551a600001cfb6000072db600005727500000346010000b43400001593630004e33230003cf3030000c02200000fdb400000d81050002906240000523200001ccf2100012e2200003332500003a57320002f67050000f7a600000dc704000049e2100058e60300049d2300001a52030000167040005b63700000d51050001cce5400003d23000052c3500002a5b300005e735000076b32000013c71400060b3600005e7100000289b610002cdf5300014c3610001d760400023450000059e74000018f304000731605000725260000557b4000021024300025da6100044035000029f7040006997040003dca50000594704000003a60000015a400001cf604000083e510002d032100002a70400069527200043d30500000e33000000c3300001b760400012d712000471706000049f4300019aa410000e7a500003a563400061d6050006d7b510002e7b5000037e32300010a33100019be5000010e350000049e0300021a10100076e37000008834300070cb6000030260400041f350000313e41000485a2100049eb400005b87500003b3350000429a400000f222000015334000058ea60000440b500000812200004403040007be37000019bf2300004b6050003b03040001df10000008f10100033232000012f3700000d730300011c2120002c370400044ab60000234f430003ad330000188a51000551b5100051410500029fb20000057703000306b21000572720000015b500005cf350000580a600000722100000912300001e9a4000008310300013b3010000463400006bb10000061ba020007c9a300005b83400000763400000f7a40000520b6000008874300018af230000703410002f53300002c6b400001e23300007a8604000083e540003c92300003093720002c6b3000014433000007d1020001f861500059020600000fa3200022b2400000397050000753500001dca4000051061600066e2720003a3a600006fe6060000642200002cd50300044e60600026b37200024771400012f3710006a7e030003567040007bda400000a0a500001de71200051440400032776000003b22100031b2200000f63050003027040000603130007aeb5000028f1000005b8b400000faa1200071b20700066ca400005507400000482200000fd72100026537300033b61400002510200009271400004e7060001d410000032310100060a37000003d33100042cb400005af3300006c6b5000028df050006dde4000012434000028f6020003506320000576040004fb36000003f100000157b5000008862500055a7050002906140002913520000f82050001aeb6100004e6260000dc7030005a63400006b0a60000706706000052340000317604000083105000472a300000fd34000023d22100025db5100064074000019b405000050b5000028836300000f10200059eb500002e43610003c932000019810000000b10200007d1050004b13500000f532100063123000046f60300070770300009db010003d132300021ab010002dd37100019be5400024e3610000721010001c270400063eb3000069260500018a40500078460600019aa500004e73230001cc10400008c604000215752000609a4000043c3600002cde2300076e35000015a7040000e23510004077600000491020001a32430006bbf050002f91010001c630100074e2060003c93720000052400001512230006c6b600000f410000003c3420001023500000b42400003c43730005a260400009db210004b1b50000289a5100057e207000215b6200058330300042ca300001f8a610000cf223000191a600002c31000002ada40000072b5000068c612000471705000188b5000004ca600006ea20700026934000012510200072d100000565603000126a400005153030004f67050001eda2100070c3600001cc504000047100000528b600003d9a410006d920300028d5030007007620000273210001cdb610002643620000333230001957060002e71000003f6b600000ac3310001576040003bb7610002f73710004096050002cdf430000ef7050001ccf250002f61000002e027000059eb600001ca3030000293720001a43030000ec2210001622030001ee23000013a30300046fa600000bd3620005b8b500000dc706000013302000023370000447f040002d92710000251040000834010002d82700000c976000028df1400060b350000707b50000016a600001aca40000674a0400006e602000623a5000062260400050f36000010233000028f7040002af3710001e725000000e32400015b3200000ea2200001a53230002d227000000423300011b60500068c10000000734300001332100019b5000000c4a50000268b400003336030006e376300001237100028c23200018a1040004cb6060000fc20300024b302000623a030004077050002fc303000784100000164a50000117b60000592303000083e4200055034000018810100070c760000557b5000060a271000083e4300033f3130001973200002c2260000683102000257725000447e0400046fb50000092a0300008b30500028de530004287140006c97050001d5730000580b40000183a50000485b31000234f410001c1b4000074f3030004d93710002f661400046a6200001e9b5000019bf240004ce1000004e83060002603300002d0361000126b4000015e2540001d7a60000317606000049e0500018a5040004f6730000083f52000557a3000039375000008c71300033bb310000b822000018af050001f86040000aeb5000036f60500044e6040006e3731000155213000237361000440b600000ea33000059e3500005383500005e0b6100021c20700055a7060001f3330000461e0400065d10000048f3300002e637000018af020007aa60600000fa620002f91020001aea40000286b51000239b6200000e3230002bda600001042030000f7b1000001730300066e2060004ed720000191a500006dd10000046ab3000000730100041b3600003a670400070c3400003a360400025b22000028df23000130b21000129a400002f2100000542a60000380a3000031870500004940000004cb6000036d3610002793700006926060001422320003372700001222210000494010001cc5000003a3a5000025db4000000637000024b34000009d3010002153620002e57120006e336000005b602000072a400000921020002cde1300062c2700006841000001e9a210001dd32300065d60500043f6030004b43720001cf704000350a6000038b25000013322100007c36200064b3600002d03700006b12300006436040000157020002cdf24000022602000234e4000028d10000018e220000049e5400077ea3000004b7060006dba5000055160400006934100049eb50000049e520001c632100023450100041f3030001f4b300003533720002cd4040001dca300007be36000069b2700001ed100000183b60000409704000129221000128221000207363000384b6000009ba41000198b30000447105000456a600001aea500001277160004aa7410004d937000029a100000520a60000202b12000701270000514f4300031722000066122000006120200038b2700002e5614000393b60000064321000082350000072a30000129b3000070c7400005693600002cd1050002913620004a67040000b270500054d230000138210000072100000471704000580b6000004eb3000044676000060b10000066ca50000049f0500027327000001e20100008fa4100068a763000049e0100028de150005727300003181000003176050002702700000cf30300028837300040c603000429a30000125a5200067537000008223000043325000037a6040003f8b500000ef60400011960400060d3210004474040006b0a500004b9b3000069971400013a32300065f2070000dc60300001b31000024d32100008c1000001e23230003db36000019320400010d22100010323000042900000003f7320006496060003131000002f01000003b560500029a704000612b500003323120003a61000006787650002483700004a67050001ccf230000b2260000282360000234e500002e57050005da33000021933000022820400004b70500046d310000049f31000617323000234e310005fe606000092b020007a33700001f975100003023400019360600020bb510001943730002f0712000333b5000028de430003ac3300000413530001257240000bc2300002267040006bbe0500013a20300059470500001322100029e3200001f4b4000002f2030001957040003f8b600005287040002693500003b1b5000027ca500001196050007aa605000126b500002513200003d9a4000009e10100044750000007e3040002c03700006a6b3000028df520002997320001783010006a6a6000008fa5100068a60400018a40000012f30100068c604000015a60000198b400004583200000927240000eb221000700b3000075c3400004916050003f66050001bd35300028d4020000a5b300001ab20700032376100050ab500006496040003b56030001bf3300001cb704000485a510006e37600003bf2210000bd220000049f030002f07040000e02210004edb6000024c2500005c5b500002ba22100001671300033ba610006a7f400001051040004123210006d0a40000234f2100027f32300010f703000690206000010230000218370000689b6000065d2050005e5b30000286b6000022132000063770500019bf210001cbb6000032e71400039f7050003332400001d622000025c612000008734000380a50000008b6000020135000008c60500075fb5000016d373000700a300001aeb60000684a6000008f61200027323000060b760000083f43000699604000245a400002996310000352300006f420300051d6040006c97040001277260007601000002146030000495000000e02300006407650002e7b6000046aa500003e5213000116331000047a210002cdf510001cc50300006ea310000bbb5000052c37000018af2100045323000043f3210002cdf230005a733000073b70400057210000002d22100029072500000a361000609a30000119a610003e21030004aa3410001f2250000333a40000384b040000bf2210002073700005121000000d810400018f32300033326000001121200035a3010000d5103000057603000380b6000043d3060007662060003237600002ef3720004911000001533730002a5b3100000923000049d36000004cb5000018424000044661200035760300039f7040002a57040000f7b300004443600005c630400038470400075f10000012f2210006c6b400002e636000042ca600001df750000234f40000126b3000008fa61000211271000003b300002e1220000228230000415303000380b300005e775000066760400011771300030671400012330300079d3210001e8370000179350000428605000215102000628203000461e05000125b5200013837100028f6050007a81000000bbb2000019b50100008fa300003dc6600000fab1200003f60200044710000000022000020a2500004e9e400001cce530001333730005fe20600008fb610003fe206000447502000706100000208271000015a510001f93510005b12400002573120001dd3500003aa1040000834050002147040000b71010000b260300021531200005b660000188b010005352500000ef60600000d2110002d03600007afb6000051276000053a3040001d51000005f03210003b13500003b5615000049f5200029a70300012b3700001acb3000031ea600002956060004ce70400021a61200018a5010000167030002f0714000700b5000054210000060e76500020d205000316604000402332000088626000380b4000032a260000623260000083e5200003470400000fb42000049e430000e7a4000019ab600002f67130001c5350000183b4000008a7060003b333000026233000015e3500005b92600004c7b400007de350000092715000234f3200008a6050001f03610001a5204000003b500000ef60500076060600028df5300017c37000008722100040460600024832300011e37000039d2230007de360000207323000245b6000060b3040002344020006b66040001533600000a0b400004603500001ccf130001843400001a52500000f637000003b2700001cda40000022a410004c7b300002b53730003902200006997160004b9b500000232300000dc712000299b6000061610000044ab30000119b310001dcb6000037a60600015aa6000021aa4000019be4100019d203000161220000202a1200075e330000077221000403b620000b5320000234104000707a600005723600005e73400000732210004bda40000143360000409a600001aeb5100054a1000003161000001a435000074a2060000363030006847040002cd72300000423000019310000008520300014e2200000e7b6000025cb610001003700001ca3400001c1a400005966040000881020000662210005ad2100000ca323000540a41000234f3000012f361000749330000461e03000447f430005e7360000384b5000044e6030005941000000a73010005e7b4000043b35000000d1000005f571500025d71300074a606000293a600001b822300009ba6000005d7060001276140000c4a6000019bf31000092b01000485b410004407600007bca4000000870200033db5000012436000024232100037a6150005b874000017230300020d2070001c76050001863600000b83200005fb60300006e101000407a600001ad27200006c10300057e206000313f400004c7a300005193030004c360300053c6040001a82730005c57620001a72720001803400000003100001e9a300000da36100018af310004933040001acb6000013837000001731000038b2040004edb500003a67060001bd36300024770400004a22100063070600020610400009d7160003b4b0300010f76000060b7500001c77060001f5703000016b500002936600003c8360000083f4200068f2030000d434000003460400019c1000004ad100000551705000616f04000202a020004b1b6000032e70400012da6000039760500046ab4000041933000029fa6100049fa400003166060004153400001a1303000215a62000130a5000068a6140003b461400016f372000009310000072b600005c5b6000039f3610002112050000e7b2000008aa620002bd60400052c3600000bf20300032f320000108341000623a400001cce430004e9100000005220000293a4000037a706000126b600003b1a6000040c605000046220000027213000318b6000010237000067933200023974300004cb3000022e34000028df150000a0a400003b4360000129b600004ad7040001ccf510007aa1000001aca60000612b400007afa3200046f76000042a20300031eb60000049f04000590a0600067535000004910300019be0300003fb60000685b6000021ab5100005da0500023e74000031350000032a2030001cc4010004b9a3000039f6150000b6361000234f310006d7a60000157b510000bba4000018f3630003fb3510001d910500069210000005d60400065d60600003122000001031000043432000001e2430002483030002c124000004ea3000011b60300008b37000033d1000005907650000b2b21000357a6000058e7650006572030004bb3040001cc10200037e3520004f32700001153200003b03600000495030001de7060005a2605000099301000145b520004ae2230000d73500000c9360000295a050002ad3500006307040007732060000727130001593400000302030000166030000a5a500005332700000887250000733130003d9b500003fe207000049f5400056a65100012f3020000352500002cd50200069910000007c2200006bbf0300003fb610003843500001513600005807260004c2204000333b4000021ab600002cde530004daa6000022da600002cd402000293b600004d22300003d734000065da0500054a60600001561400030d2050002b5230000159360000565a2100039f3600005c5b3000019c5020001493500000172030000faa020005787650000c9b0400041e20400005530100008b371000092624000151350000057723000005320000234f540001aca3000014d26100025ca3100001e3010001cdb6000050330300005e260000514e400003f42300003c435000008fb600001233700001452600004c626000019c10100013734000008ab520004e950300050635000014936000008fa3100008132000015e36000037a10000017da60000333203000193a06000003a300005f536000003d33000023737000025fa60000551b4100049232000007f3700007bca600000e7a600006952700007c9a5000048510100023ab40000350b600006853040004cb1000004e9f510000835000002cd10000059b2300003060000005967060001533700002c03600005403410005b037000066d2030001373500003ab36000064e35400011637000076e36000004cb200004046040004615000001113700001277240001312720006c5f030002f91050006232400001d4b5000035a2210004f61000001cf6050006463320000a736100006b35000030d221000022a600002f900000019d3030000bd320000072b400001c1b600000a13500000693400000a510000014337000008a6060001f4a4000049fb60000083f400003a42200000fa6120003403250003dc60300003f7050005aa3030002951000007636500001de60500022610000023aa50000092621000103350000039714000540b410002f0000000128230000542765000289a610006d0a500001ccf2400053c7360006742050004e91010006fe60400005a37000028d5050003b03500001ccf5300020730300003c33000009534000012f3210006db60300009261400028d405000613331000083f4100039135000028d72300009136000004ca400000d43300005452200004e940400003a70400003970400030a3200004e94000002ab230000049e0400032774000041c330000188a6000015a60400049fb5000074c6600004a1b5000044132000022671400002273000010710000071620600038b3410000f7a5000019aa6000011421200007e3500005fe1000003277500001cce0400001431000012437000067460500040e10000008234000059e7500003b0b50000429a6000021aa610000dd3700005d2220000007201000656b6000032a204000681a60000129a3000061e3210002cd10200004337000046e60500023931200050f3700006b61000000083020007933300002cdf0100004b604000119704000289b410001cfa600004da6030001c76040006a6a400000ec35100055a6360003d12030000e93400004cb60400073b1000002cdf040002c60000004046050000fa1020004ed704000613321000050b600000e3360000290b620003093200000c6206000134b02000643a6000054a6040000397060002623400001083510001256240000a5a600001ccf020004cd370000707b4000040a32000006335000040760500020274500015ab2000011961400063b6040006ddf500001d132100057234000025c704000461e020004cb6050000ec3610002cd401000226a600000e93600001023400002026260006343030004842200003a670500005bb5000010a3600006227040000e334000005d605000083501000318604000461f0400030eb600000a5b40000313f02000083e500003a110000001b321000049f5100050a704000640b500001177030005b8b6000000622000060bb500000ee20500014133000010930500070c350000453270000144220000003a40000262230000172204000004310000572b400001c3a500002a50000000fa643000520b5000032375100000635000044533000010fb60000047a400002cde040003847600002ee372000117612000384100000070303000446b600007ab330000456b5100031760300029c0000006293200002a8b30000164a600004ac3210001cb7030001df7320001aa37200030670500033d71200028a30200040e704000313e5000022b23200003d31000007f3030007067040006236600006bb5000004f57420000d73600004611000004e97540000c0272000272b60000584b320004002120003c07040000b43600005e532100070cb500005c5a400001acb4000035b3700001a132300004d330000689b5000021ab610002c6a6000002a6060000a0b500002930000006f93030002a03230001cf71400028d105000130b40000520a30000514f400004da76100003fa6000029000000002e3030000c4b5000053ca5000046b24000009230100056f3600003dca60000512b5000023aa600002cdf03000157704000119a6000023450300063b100000083e210001c07040000953300000862030000b43700005d33210001c27240004ce763000234e410004b1b40000578b410004ed7210002344030003b4b400005fea060006e3b50000234100000461e01000083e4000005222000007330300003520200008fb31000092a02000096100000447503000117a600004e9e4200070c750000446b40000293a50000268a500004c776500005422000039374000010510100009d71400041c35000008e2020003263600006a82060005c3321000578b500003ac2300000dca0400028d40400060bb0400055a7040003123400004a6b600002ad76000004950100028b24000019b1000006da3030001823610002022020002721000001ae7320002adb600005c5b4000023aa3000026f10300021122100034b2200002a57050000dc6130002e5b030004c37030005c5a300003ba3130000f4a5000031eb50000082330000198a4100021a10000000b31000007937000000e340000164a300001243230007aa60400009db310003343700001a530300040a27000063eb400000ee207000083f310006fe1000007aeb3000007037000074b3600000f7b400004cb71200002a1000004f6615000050a600000ef1000003f670500012e32000017c3600001aa2200000782300007a33500002bd1000004b17630001881000006437140004ad7160006bbe540002c52400001c71000000a737100027276000025b32000071ab0200027cb300002f67060000a1360000061200000685b040004332400000433040001f870600008627300044710100019560500046fb4000041ea0400020262500035120500006210100005d205000183b200002a33140002f73600001c110000049e7650006a7f420006897040007393700007c7207000129a600000753400005e5a600006bbe0300044740200025700000021bb5000017c30500033d704000616e50000472b4000005320000024566000010630500070a6140007be35000047fa620001957050004b17500002cd505000049e410003003500000953500000ca34000003460500018ae04000050b400004041000001197120004a173000009134000056f3500003a5b510006d33030005b036000060eb400006bbe040003e82700000753700006d0100000038232000245a500004916060004e9e230004eda500002e635000002aa040007a62300004cea6000031d230000446a500005e774000023ab500002f53600000396040001cd76000006a27100043f6040000c0240000504320000082370000130a6000004533000075f7600004be3200000bbb300006227140004a43200000fab14000584332000245000000557a200005f57050002d93200001a12030000642210004407500003cf323000514e3000030d206000616f500000aea6000055a61500077ea500003a5b3100008a6210006431000003067060002991000002d73600005b966000051235000005ba60000049f210005e776000003d35000023410300013d370000615b600005b43030000571000001cc5050002390000003ca27000038a27100006a205000580a4000031e7040001e660300078460500029c73000046f761000400320000674a05000126a500000223300002d03500001cce23000088b120000ef7040001cc4050001383600004916040006bbe250005847320003a571400017d6040003bba4100008e3020005937050000403300007d2330000440b04000333b600006a74050007bc60300027722000006e6120000b52200000633600001b7b2000054261400051da600004aaa4100039422000024830400023ab30000514e2000042cb300004e9e50000083f2300021b000000022b300001055000001e9b40000119b600002cf34000075f36000070aa6100023972500013830500030a340000464320000134a420000181010004717120003a42700002cdf1400046f7130005c920700046e7150000834030002c3706000446b300000333130002f66060002ba2070002146040000921010000402300000f7a300001df76000051010000005f2030000b834000011637300035b360000699605000072614000580a5000037a6050004ea2200002aa36000008310000004e1000007c2b6000002936200000b3600004e9e310002583730003b46150004bd603000175230000268b6000031ea2000000fa120002b83500000831040000243500000c970500002336000019bf50000033373000206103000426351000766207000164a40000447e0200004e60500043f7210000e03300006bb10400025db500002060000006e233000053a32100020200000007d104000072714000130a400005d5a210000b2604000643a210000293120002b13500006a233000002510000001336100023450500010d323000126a2100018a50000002436000001232100002333000006e1000006c5501000020210000050601000083e2000005762400009660500069524300042c76200006c10500072c370000447e2400006a2070005323500000a0a300005123400000cc3300000f23200006d82230005901000001b12100006a7f500001a334000039f61400004e7050006a71030006bb50400050f3500001dd3030000c9b0500016132000025db60000623640000049e3100013c1000000133710006c5f250003413700000682200000123610002cd50000073bb5000004b10000033436000002a6040005e5b500003976060004e9e53000700b6000045931000005772400012d70400006eb5000068910000012976000032ea50000350100000728b500003e13700003f61000004cb71600023837200077d370000034706000049f4200040e70500007261300004ca300001d9104000166a60000061302000512b4000040e736000520a400001dc00000033b60400068a7050006dba400006a7503000198a400007da3100006d7a5000051623100040c72600009b7310001d9000000371271000049402000141230000551605000257b12000129b1000047b20300022b3740002112060004e9f530005727600001cc10500010e220000157a60000215b12000373240000247b0100007622000001c3100001cf00000011322000030a220000193a050000d03730001cc0000001a63200002623500001dc6120001cce0300005770600070ab5100032c612000700b4000051d70500003960500003961200007a34000029cb6000021c324000313f300005f5760000403736000047a5000078eb600003a51010000491050006bfb3200021830300066e2430000383300003c010000050c3210001647120001c200000005762300010770500008a7230000c470400035e26000013f30300031eb2000067460400035a27100024c2300000a93030003f87620005b960300053d3200005e82030003da6510000c93040003f67630001cc4040001ccf0500049f60300007261200010a3400003d9b6000020d3740000aea500003ec32100006eb510004e9e51000649605000015703000447e43000616e4300011c330000083f2100044e70400002722000025c71400040710000029fb600001b77040000552210000992210004c7a600002577430007916040002345040001ad22000025c6040003b0b040005162030006b026000019c10500019b104000047b5000019be200006676060004a610000020b7410000ac3730003a16050002cd40000019be4000025ca6000019c00000018830100006f3200001312020003bb3410003dc762000025101000134a020003c837000021aa5000012a6050000576210004142060003c0b500007792060003373710001d76030003c0b4100004a3030000cf2010000c471200027cb600004d5321000117a4000003a706000616e040001f97410005e7b6000006eb010002523510000c96040002a722100032f3120004e910300006ea6000018a0000000f7b6000029f7050006cb3600001306030005df30300018800000012a7140004e9e5400046fb600006442200003ce3700003bbb41000311a2100049eb300002907240006c63600003952210002e56040000953730000aeb300006997320002157620004ca34300049eb600005426040001e3372000101310000447e5300018300000066c1000000dca050003a6b4100010c23000034b3400005482030003b47610003b176300020a331000293b400001da372000323a41000125a6200002a20400008c70400039720600003a6060002e927100061640500018a404000083f5400033522000021bb60000500b600001c3a60000707a500001cd3610001dcb400000a0a210001f223000033bb50000047b600002bb2300002a5b2100030120300020ba6100004e7040004bb3210007732050001c63420001352210002e77040003a3736000049f530003c06040004adb5000022db60000172223000616e540003dc704000049f4100023834000017c3210006e310000011b7040001df3500007bb370000088b020006f1b0200007737300043f6060004adb6000010f71300021aa60000293b30000500b51000447e3100039f76100030eb500004e91050000156020003b471300010e3400003b560400019b5050001aeb5000005b612000293b500003fb3700001f9a610003a237000049fa500004e950000006ea500006746060006b9b4000058ea500004407040000a010000006b323000072b300001033300003b0704000512b60000293a3000024330300018e32000016d3400004f5b420001093230000396020006c5f2300003823000012762400014c35000031d3300004037240003722200001c270600049fb400001dfb5000018a5050005fe604000129b400007aeb400001d4a5000060a2320002fe27000050ab600004cb7140005902050000ac3400003a5b6100069f37000005f3230001d5a500000a9340000447f5400000030500044aa3000008372100030ea500003135020007dd3050002f07050001f3a5000006431000078eb4000038076500003a60500001571300028df040001cc50200025ca5000048f3500001ae1000002f06050006567120002ef27000061610300037632000061d10000020b3410003336500002ed2700006a7f4100043522100073bb600002bf22000013c00000010920300037a716000528b5000022da400002adb500003ce3500000fa6230001edb5000006e7320001333030006a6a3000006ea610001f4a500002c6b600003977050002003400002e570400043622000066e20500004cb100004823500002112070001043030000443230000727160001f93410000c9605000514f5000047734300031770500074a6050003c0a6000003f603000616503000557b200003b01000001f03510003a160600060e2400001197020004e94010002cde0300012900000009d7030006922060006b9b500004693210000f021000017837200012500000029cb5000064010000005b7130006c55030003273600006a6b600004097150003131010006b0660000202b0200032e1000004077150003627360000f632100003a60400045523100063a27000010760500045c32100008fa600007162050001df74000021bb4000066037000046032300031340500068c60500019b5020000e7b5000046fa40000519313000117b400006c67600001cba6000021ab5000005772600060ea400000c82200004e9e430000ac3300003a235000018860400035776500046034000004e7140004573210000263610002c52700000d222000009bb500002c0371000215b020002476040004332320001e660400031c10000015a100000019323000239b0200035b3050001cce050003d130300018a50200070923000010f00000069d33000003470500076071500021c2050004401000001ca3500005937040001c533000068835000050331300031cb5000044b3210001ccf41000643605000640b600004da605000393360000105105000016a500002c522000032a341000687b020001dcb3000067420600022e35000059eb300000673100002c372400017a3200002772720004bda600007233030004e97210004ed32100000a20100009b71200043d34300037a6140003233410002012300001e66050000fa00000025cb600002861000000926250000347340000dc2040001d5b600006a6a5000040e6150006c5e530002a237200026d2230004453600001c523100012c330000022b600000f70000004b02070000433300000003720003d973000011d33000003820100067410000044aa5000008622300033376200043b34000003971500000fb020006c5f0500063437000006eb610006d0b610000ef000000257b6200044aa600007606140000927340003621000001da36100028f60400008a10000008f712000022b100004e13530001d7a500004f6b600001c1a50000116340000572740000323b410004ed1000000835020003343050000dc6040002ca331000198b500004a1b6000036260400069122000019320600012f372000003b2000019bf03000083e410006fe60500008340200032ea600000d51040003f53700002471000006e6b500001887140002e570600001571200029c72100065934000001d20100020a3300003a66060004cd3610004c92210006b23700003c532000025426100032a2700001956040003c0b510006e56030000966040006453700000c910000069a303000704302000239b1200000871400042ca4000062037000024f272000243203000681a3000007020300063ba5000009d61400003620300018af4300011b7060007bb3600004a92300001a037000015e330000157b6000006ea30000514f300003117610004c3b6000029ba6000043c37000061d6040002f7351000350b500001eda4000030e71600040e7120007bdb400000bb000000568260000003b400006dde500004e9f50000365232000286b4000011337300073620500005b60300063c3500002ba206000569321000047a30000022b50000245b5000030eb4000030ea600002f73500000022210003027160003e02200006996060001f5b600002a8b400006bf6030003f732100010a37400010932500003b30100050a1000006671000003f23210006a82050002a5100000226604000313e5300037a7140004917140003fb3710000ae0000002ad7400004614030003c835000018310000018af030007aeb6000018120500041b3050001713210007bda500004cd3500002612700000495040001e66060002f73700005b9a4000002aa0500019a1000007bca500007a86050000a5000000049e5100028de050000494040000aeb600002563710000aea300001ef2500003f671200041e2050004cd36000001510000025b27000046e6040006c5e030000a00000005967050002e77650003fb36000040971400051a60600015935000009d00000005d6060003b323100008a60300017334000060bb600000c83200006b0a4000037e303000461e240004e9f400002e57130004a1b4000023ab600006c5f040005fba600002d035100015e2320004eda60000327b400002273300000e436300050d6600006d7a4000000636000008fb5100023eb500002d735000006d3030003d73700003da1030002102720003b323200070aa500003971000004c3b50000095230000092000000461f0300041e60500011b62000008f0000006723700001c366000003f70300059cb120001cb6030000f63600005313300000c032000007620000008800000077d36000008310200013cb60000580a300005d43700003b3321000618303000664370000692a0600005b2020000966060002e56050002d73700007916060003c437000010760400030823000021ba600004753630003bc37000013733000063010000007d10300061650000002271200074a60400065e3700005c73700004ee70600041832000021470500007d00000046932300015f32100059671200051060500011b10000029c704000313e320001063700002332710000c930500069c3700003a5b210000720000001f4b5000077d30500006c104000257b020002ca2030005fc3500003ab3500006c550000054a605000444305000461f5300004a2030001f3b500007c9b4000006c0000006513610003db3050005bb36000049d2230003da10500012d1000001c7a0600013a2050005906060001d57400001e82730001c06200002aa3500007dc2200006165010000726160001d77030001cf1000000967050001b71000003b5606000578703000609a60000467a6100042b3030003bbb310000dc60500003a70300053ba1000005d000000215a520005e5b4000004a30100033bb5100070726000028df030002a8762000198a600000482000006e6704000072a600002345020004c830300002932000042cb5000035770400033bb600006cd6020002aa3700003a16040007a336000003960600039137000029f7630002133210005df3500003353200002a42300005d120300059cb62000234f5100045d3200000500000001ad32000043c351000313e4200059c3600003b17500000fa7450005c5a6000042ca5000004e0000001f37040004ee10000004c00000004b00000008350500038b3710004383620000853030001e72300000491040001aca2100028f7050000703400000dc70500012db5000054aa3100004900000053c10000011b7050002c6a5000059470600048b20300004700000046710100012710200065d2040005967040001dcb500003793210003933500001957030002932600006a7f030005fba500007c9b6000028de04000022b40000700a4000042b31300018b2300007bda600001a03600005b03500000ae66000022f221000684b6000003f00000057e2050001f72600002ea232000043223000616e410003271000007c9b500002897650004c7a40000580b30000049e02000674a06000286765000083f030004ceb5000028de02000703303000397a0600010b2200001dfb40000313e2100003a00000000433000004940300022db400002341010004e73030001a327200008fb010000340000000e935000009bb4000065d60400044e70300019432300039e320000393b500002d937000027c7650000e335000015aa5000035670500019f27300023440400070766000030670400040d3510001edb400000507030001b7a600000bba600001f3721000428a600000793720001e52700005407410007bda30000025105000447f0300000fa020005a134000002a00000008b3600001063600001e7240000272761000428100000072312000025000000022a400004ee7050004ff33000002200000001235000059360500001c32100032a25000060737000051d1000001f86050007d5310000622a50000616f210006043700004263710001d62700000497050002bdb60000313f4300005d10000028de01000318605000257a040002687650000fe2210001ea32100004ca500000012000004cb71500054a70600014c37000019ab500000150000002e937000009b7300001e23400005623700001293600003fd34100074a1000000cf20300023c32000002aa06000456a4000078e740000313e0200037a10100000f0000000aeb400006853600003f670400000800000027271200033a23100025d76500044e6050002952050001c1b500006a7e400002a0203000245603000461f2400055a10000005537200000300000017727300058a3600002e7b310000dc20500065d2060001de603000593100000151230000333640000083504
  | 7 => 0xc76200001be40000015e5000000b503000027e50000016106000027f50000012e1300000fe54000006e0300001510600000de5100000bf61000011e43000013103000029e60000030710000006e6000000a701000011b21000013e6500000ce25000019100000014102000003f0500000af30000004e30000000502000012f5400000a602000010e53000014f0300001ce05000016e0300002350000000db30000009e30000011f2100000150100000ab51000022f60000030e1000002df53000012e6100000fe14000016b6000001070400001740000001e66000002aa30000003f1400000b402000011e64000020b6000000d613000009b50000013106000002f4300002d400000019e0400001fe3000000a50200002de4100002c503000012f61000010e3200000ae30000017a5000000260200000ce03000011f6400000af6100001640300002bf6000001540300000de1300000fe4300002af1000002fb6000001df4000001af50000007a50000029f6000002b50400002be5200002b40400001440300001640000000ce54000015e25000010f54000000b6000000f500000012e6300001540000002df1000000ee32000030b2000000fe04000011e6300000a101000010e03000028f60000031e0600000ff15000014e61000001f54000009503000008f4000000bf60000014e6400002af1400000a40500002fe6000001ca2100002ae30000000506000009f6100000fe2400000de4300001df03000001f04000010f0300001340100001132100002a50500000ff04000011b60000028a5000000ee2100001440000002ae6200002a40500001210100000ce14000013f6000000ff24000012e62000011104000003e60000021500000013e5400000b762000008502000011e6500001cf05000013e5300001172100000ee40000023f0500000de32000030610000008f6100000910100000a601000010e0200000db41000013f64000025f0100000940500000ce43000029f10000003f0300002c103000013a50000030f3000000de5000000ee5200000be24000028f0300002f73000000fe2300000031000000b72300000f70500001210600000df41000011106000007a40000030e50000015e60000000f1400000ef5200002660300000810100002b104000004f2000001010300000de6300000cf15000000b10000013400000029f64000008405000010e06000020500000003f6000000a765000027e6000000f10400000ce64000006f0300002950500000df6300001f730000014f05000029e1200000fe2600002940500002b40000002ae1000001960300000ee5100001fb4000000cf64000019f0300001510000003160600002a10500000750300000ae5300001ff3000001d50000000b10000001010000001970600000be43000007f6100000650100001240300000de6200000f10200001bf40000005500000011403000006f6300000ff0300000e10200000976500000ce6300002a40400000ae60000005f6200000ee54000012e25000001f05000012e21000028f6200000450200001460400001c723000011e5200000b603000011e5400002df20000007101000004f5100002850400002f33000000d103000030b30000009e54000012f65000028e5300002170300002840400000740500000be5300000de65000006103000007f4000001bb3000000ef50000011f62000008765000001a2100002de4000000c104000026605000005102000006405000030a5000002236000002a40000000ce6200000e10500000ae32000029e1000001b721000005405000010402000025f5000001d36000001450000000da4000000df60000004101000020b4000000be31000029105000023100000008e53000012f43000029b20000012e0400000f40300000450000000d106000010e65000011f13000010e63000002f0300001f340000012100000027e0200000c10600000fe6100000fe64000029404000010f05000028e5000000bf5400000ae4200000ae50000016500000009e4300001bb6000000be6300000350400000ff2100001ef04000026f0300001df50000003705000002503000014f04000003f6300000e401000002f6100000fb6000000bf6300000b60500002660400000ae21000007765000010f42000015a40000013a6000000465000002950600002ab20000028104000008e3200000676500000ee43000005b3000000d40200000ee4200000ff53000007740000005765000009e2300001be50000001704000003103000007e5200001ae2000000c40300000210100001ef0300000af4300001570300000ef5300000be6100000340200000de54000019704000028402000023101000006e5400000240500000de5300000150400000ae62000031f06000005e53000008b50000012e60000001f2300000ce21000009e3100000ce2400000df64000008a60000008e4200000650000000af6200001240000002210200000d71200000b103000011f5400000cf61000001e0600001ae4000001af40000007b6000002af2000000be62000011400000022e50000028506000016705000018e40000002a21000006603000009f24000029a40000001103000008e21000022704000029f2000000df1200000fb21000006a60000029400000001401000009e6300000ae61000007e2300000cf53000003a60000000500000006e41000009f63000022500000015f5000000b106000000504000008f43000005e30000010f63000000f2300000ee5000001f100000015b40000003762000008e6200000a102000010e54000003703000003a21000002765000004e32000009f6000000ae6500000ff6400001f35000001ea60000007e4300000fe15000027a40000009e61000008f6200002650000000910000000de60000018e5000001160400001e50000000db20000001f03000003e21000006e2100000ca21000002e54000000103000028505000005e40000003e04000027f10000001705000000406000007e3100002ab4000000a106000000f04000004e42000009103000008e6100001ea5000000b40100001bb21000010400000006e13000001e0500000172100000ef42000009e65000005e02000001e0400000da4100000ba21000027f6300001ba3000000ff2000001110000000be25000007f4200000be23000026f24000015760000004e2100002750400000ab0100000df53000001e15000027e5200000f400000027404000006f24000008102000001714000007e6300000de4100002650500000bf65000008e65000026e61000005f4300002640500000cf24000003e14000009106000014f06000025e01000006e61000002e4300000c100000029e4000000ce15000028400000007f63000005e6000002af40000004f43000025f5200000a50000001c621000006f61000029b30000009a3000000e405000008e50000024f64000004e52000005f6000002550300000bf41000009e5000000aa5100002540300000810600000662100002450500000ae5400000072600000ee5300000ae52000024e02000007e61000024405000004f52000027b40000003e5400000d406000002e2300002aa2000001ae5000001b623000006e6300000af64000018f20000001e5400000af4000000ba6000000c40600000fa6000001460600000de64000005e62000002703000000e6100000ab3000000ce05000009f10000018e30000003e4300000ce61000007103000004e51000002e31000027e10000011703000007e65000004e40000006101000000100000009e52000013f4000002710400000af31000009e53000006e6500000510000000aa30000026105000021f60000001e64000008401000005e65000012603000003f5100001070200002fe30000009f62000002f2400000d101000012a2100000410200002ae20000004f30000003e64000003500000001725000027403000019101000002e63000026e03000007106000008e5400000aa0100000c10500001cf03000000e60000001606000008e52000026404000023505000006106000001e4300000d400000003f64000000e14000016703000023e12000023405000025103000002f6300002500000000510600001bb50000009f41000008f64000022f6100002410500000c50500000160100000bf23000007b40000014e0500001f760000030f50000016f0400002250500000070400000410500000be54000027506000022e2300002240500000c400000001f65000025402000029f30000003e63000026502000024404000002e61000001e24000008f31000022e03000003e05000000e5400001ae01000028a4000001cf04000007f10000001f2400000072100000640300000310400002550500001310000000210300001c500000022b50000000e43000005402000001703000007e54000003e6200000b40600000af52000007e53000029260000024506000015603000002e65000015b6000000fe03000021f6200000272400000ae43000006e5200001e604000030e20000006e5100000440100000be65000001e23000021504000007f64000026e05000005e54000008660000021e53000021404000005e50000012f04000003e0300002310500000ee10000000f51000006f62000001605000007721000001302000027505000016102000003106000005f64000015102000026606000001604000002106000000e24000026506000007340000016e05000020f6400000de2000000110400002df40000009f53000020f60000007f21000022105000001e03000002f06000004f5400000ef40000023404000030b50000002e05000022000000001e21000000f24000009e2400002050200000a406000006f4300000b104000020e53000020f20000003604000007e60000005f3200001db60000011f0400000df5000000ae6400000610000002550400001ff63000022f1000000aa60000008f5200002450000000b504000004f3100001f504000027b30000000e23000008e4300001fe5100000110200001f404000008621000026e04000030f6000000bf25000027f3100000340300000c60300000cf0600000240100001ef61000028a60000013e4000000940600002f760000026f43000014e0300000ce06000000a6000002de1000002250600001e50200001df2400001e60300002110400001b100000030a2000001ee53000003e2500000ce0400001e40200000a103000000104000009e62000005a30000003e24000002e52000002e5300001d505000019705000000e2600001de6300001d40500001cf24000012e05000003f65000031e05000008406000025f21000002f6200000a50300002966000001c505000021f2000001ce6300000ae4000001c405000003713000024f43000008e6400000140300000af54000006a21000006e04000020102000011e60000000102000007f5300001bf24000005a4000002770200001c60600002771000000aa50000011b50000009104000000f03000003f13000023501000007e42000002f41000022760000001e16000006f5100001b505000019500000001e1400001636000001be61000028e4000001b405000021506000006e24000005f5000002040400001f104000009504000005e43000020703000001f2600000560200002250200001af5200002df50000012102000008103000030b60000009f52000019f25000004e4300000f10000001a50300002a71000002f36000000da5000001ae41000000e0400001a40300001f40300001950600000f60400002ab6000001e102000011e50000007e30000019e1300001940600001e000000007406000027e4000000850300000af50000020506000001f5300000fe05000021f0300000040300001d105000005a60000006406000003100000007e64000008f54000023f4300000f70400002a71400001ff4000000b400000005406000018e2000001e40100001c105000006e62000000e65000023f03000005b60000000e64000022e0400001850400000b62100001f50600001d404000000f50000018e51000006f60000005e64000002e06000018404000004e10000004405000031605000007f3000002ab50000022f14000021505000021b50000000f2500001fb50000004e5400001c404000009b6000000071300002af6000001b10500001e506000010602000013f03000007102000003f2400002fe50000002f53000013e03000029a50000003e51000003605000006e5000001d502000006104000002e24000000f1300000ef30000027610000020f4000000af51000030e3000000510300001b404000017f6300002050500000750200002172100001c50200001a103000028e6000001a000000000e03000006504000017504000031f03000019106000029b40000021e50000004103000001603000007f54000017e5000000df4000001740400002af50000010606000016f60000016f65000005503000015f6400001be60000021f21000006f52000022f0400001f505000016501000009e6000001a402000005f54000015505000016e23000004503000016f10000001f14000022703000027f4000002a610000014f25000015e2300001f74000001b50200000340600001540500001940500000240600000db60000008a50000001e65000009f51000003603000015a5000001810400000c102000014501000003e65000014e6300001800000000a400000014401000002e6200000f70300001d76000001e505000000703000019e03000002706000020f4100000260500001d506000013f6200001a505000018403000009f30000008f51000019502000023f04000019f06000012f05000013504000009a50000027400000013e5100001c50600001340400001bf3000000140200002650300002f50000001ef5000001ff32000025f2000002de2000000310100000950100000060400002640000000210400000be04000030a30000001e26000000f6400000af0200001840000001710400001fb60000000e51000031f0500000260100001b506000003501000008e3000001ef14000002504000029e50000025501000013b60000025e20000016101000008501000003f2500001510500001df4100002450300000ab61000016000000002f52000017403000005a50000000b50000024f6200000940000001410100001a50400001cf4100001bf60000021e40000029f4000000110500001070500000ab40000002a62000007f5100001950100001640500001540400001cf0600001c603000000f20000006f5300000f721000004e20000001505000005f5200001440500000ee20000024102000017506000000e25000006f04000008e41000013104000013e50000012f6400001bf4300002440000001c604000013000000012604000001f16000011f6100000b102000015500000018505000012505000020e4000002f100000016506000012e2300000de30000015506000021b40000012405000008b52000026f0600001f50000001150200000cf03000000603000011e53000011f2000001340200001f750000008400000014502000007501000027b31000023503000019f54000015a60000006503000000101000001500000020b5000000172300001470500000cf04000005502000008260000026e06000002b52000010f0400001ee6000000da6000000af60000019f04000014e04000013506000022504000000501000004501000023e05000010505000018f1000000ff25000027b60000022f63000010e62000010405000017505000018f32000000f65000007e41000011f6000002310200000f50100001fe6000000260600000fe6300000ff1000000d710000023401000006e2300001c605000016502000003f23000015502000002e04000027f30000002f5100001ee50000005e42000006604000020e03000012a6000002210300000ef2000000df10000014506000007f31000012105000004e41000022f20000005b5000000db61000011102000008500000006f1300001de0300001100000000df3000002150100000e503000005f02000025e5000001fe4000000ee41000011e0300001e26000000e403000012404000021f63000030e40000017f3200000df61000014100000013505000011f10000023f02000004f21000001f13000015e4000000350300000d50400001db40000001f0600000cf65000002f0400000250100000de5200000d40400001ae30000016f54000015f4100000bf0500000c50100000ce2300000c401000022f50000010105000007a3000002110300002050100001be30000003f04000029a20000027f02000000b20000023e04000014f54000012506000015f03000021405000020f6300000c60500001150600000f101000023e0300001372300000f00000001d70300000ff05000007400000010404000006b60000003e53000016100000013e6000001f502000022762000019703000002e21000012362000006e43000001503000013f2300000974000001ff6100000f405000007b30000005e32000020103000006400000025e40000016f0500000d610000000f63000005f40000020405000028100000008f60000018f30000022400000004e3100001e504000009f4000000540000000e103000003f43000006a50000010500000002f3100000e000000004f4200001ef6300002de3000001d50100000de1000000aa21000030a4000000440200000f50200001df2300001f40500000d104000001e6300001250200001c50100000d000000021b2100000aa4000001bb4000001150500000c10100001cf23000012500000021765000015f4000000c00000001e10300001af3000002ff5000000050300000d50000001e40500001d103000022e60000001f4300001b50300001d40600000c405000021e52000022b60000019e0600001d10000000e50500000bf64000030e6000001bf2100001c103000004f40000002621000030f4000000b50500001c40600000110000002076500000be2100001fe5000000b405000003e1300001f330000029e20000010506000002e4100000d506000013f50000018e1000002110000001a400000012f41000008a2100000af01000003f54000000e53000015b50000002f2300000f506000019504000011f1400000c50600001af5100000aa6100000340400001bf50000012f6000002010000001fb30000002500000020e54000002403000019f2300001f76500000ab5000000ae0200001b406000008f3000001ee04000003102000002105000012f0300000af6300002f740000000f43000021400000008e4000001fe5300001a10100001850200000a50400000ee3000001e765000001e5300000ae5100000a404000019103000031e0300001a404000026102000004e5000002f75000002fb5000000e50400000ff60000027a3000000da20000001624000001f64000019f1000002ff40000007500000010f4300002aa50000026f0500000140400000de40000029a3000001ee5100000ff5400000172400000d50500002de50000007f50000020e41000001101000009f64000009a6000000db5000001de64000030a6000002df30000009f5000001810100000b105000030b4000000c50200002860300000260400000b000000009502000016e60000031e0400001db50000018405000027a50000015360000027b50000009e51000002e03000009f2000000170600001df6000001ce64000006f5000000670400000c60600000162300000272300002850000001750200001fe32000000e50000014e0600000340000000b404000008f6300000c604000002f54000017f60000002400000000e1300000d71300002ae50000004f50000020400000009b3000000850400002aa6000000cf05000016504000026f04000008e51000008404000015501000000f5400001be6400001ee0300000ae01000016f63000011e0400001ee14000000404000015f6300001a75400002f340000008a3000000df13000023e0200001450400000a10400000162100001de41000002704000020f0300000a00000000b50000001fe4200000b506000000106000014f2300000cf5400002f35000001740500002fb40000016f0300001ae4200001ce41000001f15000031603000016103000001f63000019e1500000a403000015103000003704000020e60000016f2000001350300001f400000021f5000001ee24000015f20000011500000002f0500000be03000013f6100002ae60000014103000022f03000025f3000001de5100000910200001b500000014406000007f6200001af2000001be4300000900000002971000000a702000018e53000006f6400000750400001ce51000009e4000001ee4300001ce06000029e3000000a506000031604000007e51000007404000011704000005f6300000650200000940400001de1300000ab31000006e53000001400000006402000005504000008104000007e50000013405000019e05000005e52000004f5300000540400002110100000570200000b50200001ce1300001e400000019e54000000f6100001be53000004504000015e03000014605000015f60000000f53000019f0500001de50000029612000004404000027f6000001776500001df5400000ef1000000840300002ab3000001ff5000000950600000b60400003150000001d40000001670400001e10000001cf5400001676200002aa4000001576200001be31000017e5300000df20000018e3200002010100001af0100001ce21000019e6400001350000000172600000be05000012605000011f03000027a60000016e2500000a50500000850600001250100001c400000015e24000000f26000012621000028e0300001bf5400000bf43000011504000012e03000012f6300001f102000000a50000020e50000018b50000011f63000014e65000019e4300000710400001be23000028f4000002af30000007000000003f61000018e42000013765000006102000002f64000008100000021e60000007e40000005b4000001bf2300000350500000510400002ae4000000db4000000bf0300000fe6000002ff3000001af32000002502000003e23000029610000002100000003405000005000000012103000002e51000007f20000002402000019f65000017e32000009505000013e5200000ab6000001110300001d101000012402000004104000018e21000006404000004000000019e24000011405000010503000005403000016e5400000af3200001c10100001b40000000c500000010f02000015e41000011a5000000f504000019f24000031f04000000400000013a40000018f50000004403000001f25000008505000018f4300000ff23000007506000014e54000031100000028f50000017e42000001506000007b2100001d102000006506000001e13000001406000029b5000001ae51000010102000005506000022100000019e23000016e1400001040600001c102000015e51000009f4300001ff6000000f103000014603000004505000013e2300000bf04000017e2000002760200000e502000018f4000001676000000f406000002603000014e14000021f4000000ef51000000b21000008b60000016e43000003105000019104000012762000015e1300000210200002fb3000000d50300001b10200000300000001de40000002000000019400000011765000017f43000008f3200000df62000000f21000009340000014e4300000c50400000c621000017e62000013e4300000e101000007505000003401000000505000012e2400000cf63000016f15000002404000000e63000000405000015f54000029a6000000e404000011e51000006505000009b40000017f62000018102000016e64000008f50000015e61000005505000019102000014f1500000d102000008e60000013e31000025e3000000d405000001106000016f64000004f1000001c704000000f60000013b42000014e24000015f6100000440000000100000000c103000020f5000000350600000c402000002506000017e60000007100000030f10000001626000014f2400001c100000002705000013f4200001f36000000140500000da3000001ce03000010e64000016e63000013e63000031400000007f23000015e63000007b50000012e4100000fe65000011e14000029f50000029b60000021b60000006f41000017102000030f64000009500000006b5000002ff64000014e2300001ce04000013f6300002ef64000017e65000005f30000030400000003621000008b3000002f50500002e50000000150200001610400000e75400002f40000002ee5200001360300002e400000027e3000001510100001ef60000004f3200000be6000001de60000000105000016e62000025f40000015e62000000000000008a40000012e5100002ff6000002fe40000014104000013e6100000d765000011e2400001710600000350200000da51000007f60000014e26000000625000011f50000021e03000002505000010e43000026100000030f20000000f10000016e04
  | 8 => 0xf52000000503000000e40000000403000000103000000000000000402000000505000000504000000f21000000501000000f50000000100000000404000000754000000e42000000e21000000e31000000e10000000f32000000e51000000f51000000e50000000101000000e54000000105000000400000000e43000000e41000000f53000000f20000000f41000000e32000000405000000e53000000102000000502000000f43000000f40000000500000000e30000000f10000000e20000000f31000000401000000104000000f42000000f30000000f54000000e52
  | _ => 0
def Z_I (s : ℕ) := bar 243 (Sgen 243 9 xs_I PT_I) NN_I (idxGen NN_I HT_I) id pool_I s
theorem z_0 : span (Z_I 0) 0 0 = true := rfl
theorem z_1 : span (Z_I 1) 0 0 = true := rfl
theorem z_2 : span (Z_I 2) 0 0 = true := rfl
theorem z_3 : span (Z_I 3) 0 0 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_4_0 : span (Z_I 4) 29 0 = true := by decide +kernel
theorem z_4 : span (Z_I 4) 29 0 = true := h_4_0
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
theorem h_5_1500 : span (Z_I 5) 128 1500 = true := by decide +kernel
theorem z_5 : span (Z_I 5) 1628 0 = true := (@span_join (Z_I 5) 1500 0 128 (@span_join (Z_I 5) 1350 0 150 (@span_join (Z_I 5) 1200 0 150 (@span_join (Z_I 5) 1050 0 150 (@span_join (Z_I 5) 900 0 150 (@span_join (Z_I 5) 750 0 150 (@span_join (Z_I 5) 600 0 150 (@span_join (Z_I 5) 450 0 150 (@span_join (Z_I 5) 300 0 150 (@span_join (Z_I 5) 150 0 150 h_5_0 h_5_150) h_5_300) h_5_450) h_5_600) h_5_750) h_5_900) h_5_1050) h_5_1200) h_5_1350) h_5_1500)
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
theorem h_6_3000 : span (Z_I 6) 150 3000 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_3150 : span (Z_I 6) 150 3150 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_3300 : span (Z_I 6) 150 3300 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_3450 : span (Z_I 6) 150 3450 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_3600 : span (Z_I 6) 150 3600 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_3750 : span (Z_I 6) 150 3750 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_3900 : span (Z_I 6) 150 3900 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_4050 : span (Z_I 6) 150 4050 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_4200 : span (Z_I 6) 150 4200 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_4350 : span (Z_I 6) 150 4350 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_4500 : span (Z_I 6) 150 4500 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_4650 : span (Z_I 6) 142 4650 = true := by decide +kernel
theorem z_6 : span (Z_I 6) 4792 0 = true := (@span_join (Z_I 6) 4650 0 142 (@span_join (Z_I 6) 4500 0 150 (@span_join (Z_I 6) 4350 0 150 (@span_join (Z_I 6) 4200 0 150 (@span_join (Z_I 6) 4050 0 150 (@span_join (Z_I 6) 3900 0 150 (@span_join (Z_I 6) 3750 0 150 (@span_join (Z_I 6) 3600 0 150 (@span_join (Z_I 6) 3450 0 150 (@span_join (Z_I 6) 3300 0 150 (@span_join (Z_I 6) 3150 0 150 (@span_join (Z_I 6) 3000 0 150 (@span_join (Z_I 6) 2850 0 150 (@span_join (Z_I 6) 2700 0 150 (@span_join (Z_I 6) 2550 0 150 (@span_join (Z_I 6) 2400 0 150 (@span_join (Z_I 6) 2250 0 150 (@span_join (Z_I 6) 2100 0 150 (@span_join (Z_I 6) 1950 0 150 (@span_join (Z_I 6) 1800 0 150 (@span_join (Z_I 6) 1650 0 150 (@span_join (Z_I 6) 1500 0 150 (@span_join (Z_I 6) 1350 0 150 (@span_join (Z_I 6) 1200 0 150 (@span_join (Z_I 6) 1050 0 150 (@span_join (Z_I 6) 900 0 150 (@span_join (Z_I 6) 750 0 150 (@span_join (Z_I 6) 600 0 150 (@span_join (Z_I 6) 450 0 150 (@span_join (Z_I 6) 300 0 150 (@span_join (Z_I 6) 150 0 150 h_6_0 h_6_150) h_6_300) h_6_450) h_6_600) h_6_750) h_6_900) h_6_1050) h_6_1200) h_6_1350) h_6_1500) h_6_1650) h_6_1800) h_6_1950) h_6_2100) h_6_2250) h_6_2400) h_6_2550) h_6_2700) h_6_2850) h_6_3000) h_6_3150) h_6_3300) h_6_3450) h_6_3600) h_6_3750) h_6_3900) h_6_4050) h_6_4200) h_6_4350) h_6_4500) h_6_4650)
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
theorem h_7_1350 : span (Z_I 7) 150 1350 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_7_1500 : span (Z_I 7) 150 1500 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_7_1650 : span (Z_I 7) 150 1650 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_7_1800 : span (Z_I 7) 150 1800 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_7_1950 : span (Z_I 7) 66 1950 = true := by decide +kernel
theorem z_7 : span (Z_I 7) 2016 0 = true := (@span_join (Z_I 7) 1950 0 66 (@span_join (Z_I 7) 1800 0 150 (@span_join (Z_I 7) 1650 0 150 (@span_join (Z_I 7) 1500 0 150 (@span_join (Z_I 7) 1350 0 150 (@span_join (Z_I 7) 1200 0 150 (@span_join (Z_I 7) 1050 0 150 (@span_join (Z_I 7) 900 0 150 (@span_join (Z_I 7) 750 0 150 (@span_join (Z_I 7) 600 0 150 (@span_join (Z_I 7) 450 0 150 (@span_join (Z_I 7) 300 0 150 (@span_join (Z_I 7) 150 0 150 h_7_0 h_7_150) h_7_300) h_7_450) h_7_600) h_7_750) h_7_900) h_7_1050) h_7_1200) h_7_1350) h_7_1500) h_7_1650) h_7_1800) h_7_1950)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_8_0 : span (Z_I 8) 50 0 = true := by decide +kernel
theorem z_8 : span (Z_I 8) 50 0 = true := h_8_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_9_0 : span (Z_I 9) 1 0 = true := by decide +kernel
theorem z_9 : span (Z_I 9) 1 0 = true := h_9_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem base_I : ∀ s : ℕ, HasCircuitSize 6 (fun x : Fin 6 → Bool => (18368756714660612232 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) s → 10 ≤ s := by
  refine prove_base 6 243 9 (fun x : Fin 6 → Bool => (18368756714660612232 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) rows_I xs_I pool_I NN_I HT_I PT_I
    ⟨(fun i : Fin 6 => (0 : ℕ).testBit i.val), (fun i : Fin 6 => (3 : ℕ).testBit i.val), by decide⟩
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

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18368756714660612232 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t := Leaf927.base_I

def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [1, 4], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [1, 0], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [4, 5], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [3, 2], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [9, 0], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [6, 10], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [3, 2], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [12, 8], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [13, 7], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [11, 14]] 15

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18368756714660612232 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_79252__k10

theorem PEqualNP.Outside.V_meta_79252__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18368756714660612232 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18368756714660612232 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_79252__k10.upper, PEqualNP.Outside.V_meta_79252__k10.lower⟩
