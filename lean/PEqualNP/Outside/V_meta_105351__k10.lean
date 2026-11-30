import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_105351__k10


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

def rows_I : List ℕ := [2, 3, 4, 5, 5, 6, 6, 7, 7, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 16, 17, 17, 18, 18, 19, 19, 20, 20, 21, 21, 22, 22, 23, 23, 24, 24, 25, 25, 26, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 32, 32, 33, 33, 33, 34, 34, 34, 34, 35, 35, 35, 35, 36, 36, 36, 36, 36, 64, 64, 64, 65, 65, 65, 65, 72, 72, 72, 72, 72, 96, 96, 96, 96, 97, 97, 97, 97, 66, 67, 68, 37, 69, 38, 70, 39, 71, 40, 41, 73, 42, 74, 43, 75, 44, 76, 45, 77, 46, 78, 47, 79, 48, 80, 49, 81, 50, 82, 51, 83, 52, 84, 53, 85, 54, 86, 55, 87, 56, 88, 57, 89, 58, 90, 59, 91, 60, 92, 61, 93, 62, 94, 63, 95, 40, 48, 37, 41, 49, 38, 42, 50, 98, 39, 43, 51, 99, 37, 38, 44, 52, 100, 66, 68, 80, 67, 69, 73, 81, 73, 74, 76, 88, 104, 98, 100, 104, 112, 99, 101, 105, 113]
def xs_I : List ℕ := [0xf00f80f8733333333333366bc01e01e1ccccccccccccd9a, 0x1110917f83c3c3c3c3c3c78c000001fe0f0f0f0f0f0f1e3, 0x22212f8893fc03fc03fc07f000003e000ff00ff00ff01fc, 0x44fa021127fffc0003fff80003e000000ffff0000fffe00, 0x884444224bfffffffc000000000000000ffffffff000000, 0xff800ffffd55555555555aa3fc003ffff00000000000000, 0xfffff84402aaaaaaaaaaa55fffffc000000000000000000]
def pool_I : List ℕ := []
def NN_I : ℕ → ℕ
  | 4 => 0x39
  | 5 => 0x43b
  | 6 => 0x898
  | 7 => 0x48a
  | 8 => 0x45
  | 9 => 0x1
  | _ => 0
def HT_I : ℕ → ℕ
  | 4 => 0xffe1d973fb3bc624fa17d251fa17cc02f7724a3ef732a91befdaa637ee1d4f03edf8f67deb91edf8e84e5d31e7a0cdcde44f3ea8dbe89e38d7c93158d7b2e839d776942ed259d968cfdca3bbcb2cba20c90d433ac8e3031fb36d7ee1b0508e84afff9f57af8ef285aeb995cdacf7eec4aad075cfa49d42b49e23f7429821c928974114aa9209876a8f30e58c8bac47707f7fe681799da35375dcc60475d685df7171f2fd686b57b7624682985c0e3e66581dcdcf5663f4715375aa303e5a529e39859cee243f1c9f1c7665f817a0dea51635cffd0d5fbdf10820723a02f8c393015d86c7
  | 5 => 0xffdc8272ff0a03f0feffc99efede3d34fed7ca9efec98daefe9e6ed8fe205967fdb19ec1fd51fce0fcec5646fce3497efc648d83fc6190f7fc2d17d0fbf5bfa4fbe47f05fba6307cfba57acefb77b8f2fb6f2d48fb6b77aefb5d97b1fb5aa164fb1c26dffb19499efae845f4f9cc86d2f994b13ef9656fd5f9534b7cf90e438bf88f4161f87cbd89f81817b7f8157fa5f79983a6f722e55af71eb3d8f71ad3cff7131f3cf6be75e6f608060bf5c659f4f58b8fc9f526ecc3f4b2f8fbf47f2c98f44931bdf42f2d20f3f04f77f3e6078ff366c73bf36156def338151cf32d5803f317a913f2a8272ef29362caf2899d45f1fbfe05f1f2f54cf1d7e6a7f1af3cccf1a0f6f8f1988b59f113f1c7f0c81881f01bac0ceffd23bcefe9b5a0efda82e7efb9c212ef8fe876ef7feaf2ef5f64cbef426dbfef21ddb9eef9ce6feed781c0eecb6c46eead0cdeee1bcfd1ee169fefede2d17fed7ca8d9ecccd107eca02ec1ec910bcbec5c7690ec2ebd69ec0e4996ebe722edebc0b510ebabc062eb8ee688eb5f2f5beb50d7fdeb3f2d54eb35bcd2ead9af14eaaaf097ea9e08ecea6b44c7e9cffd07e998531ce97346d7e8e69f0ee8a038cce84498e6e815d7cee77aac12e7287fefe6b68bede6a56b26e69544c4e68f2ab9e67f8984e67946a1e64f1f06e5f8a230e58519a2e5757d5de5656b6fe54dfde6e4f25265e4383a38e38ab406e3638787e32a9aa6e2fadceae2d84e1de25a21afe215857ee20caa93e17a3571e14b22e8e134524fe0896538df94ae73df3844badf0dc71fddde799dddd17bf3ddb38e64dd939619dd51d5fedc6cf210dc59e05edc152e08dbf64445dbcc50ccdbb4788fdba613a6db456978db16e9ecdaeca9d1dad28162dad0d3dcda889efad9f6fe7ed9e3564ed9d94230d9926166d915469cd90933d0d8e0a06ad87f9454d8778e35d778f854d772ed19d74380e3d6ff846dd6bc998fd685a9e0d67f8295d64fd360d5c8ec0cd4b0fc8fd3c355dcd3653ab1d359132fd33b2e62d33322e7d3253427d3230534d2c84ce6d1f4985fd1d09e26d1af5215d1a21576d1957393d145c664d11990b5d0ca9620d0b75404d0acc19bd09ac32dd0525be0cf8b5aa4cf7f5aeacf3f8d7dcef0c242cec02b75ceb2a495cddbf6a2cdd8c6f2cda92488cda8016dcd9c9890cce19c5ccc248cadcbf801d3cbeb7616cbd4026ccba44c48cba37771cb7a8ab0cb5f57d2cb59fbbdcb174fd6cae90afdcabd3826ca245d5eca08690ac9cc0c26c98c1403c950ee64c9471986c91cdbe3c91266c8c8d74c9bc8c46205c8c39b8dc8a2cc78c85e6d78c85d5c90c852b126c8468f78c83cb439c803b3cfc79a121ec77adab8c6b7b07cc6b3f7bdc6a94d0dc68ccfb4c6429131c631fba7c6056020c5c16c6ac564b345c5194a40c505f5f3c4daeb61c4c951d9c49d1f71c490b750c475e285c268cddac23b600cc20e78e9c20254a9c1d03400c1bcf43cc1b73b7ac192fbb1c15c3dffc1330c3fc0d52f10c05fa8ffc056a8dcc003a273bfd8c1abbfd0c8a3bfc355f6bfbd26d4bf6dbdfdbf68992bbf52b9d2bf3b4a5bbf3396d9bef621adbec4e40ebe93cc78bdbb5a9bbd1188f9bce8c952bc5a9dd9bc1e16f7bbd3d91fbba1d7f4bb5726e3bb13c4e1baa27fa2ba9f7c26ba388ff9b990001fb9895e6eb9696623b9311067b8fafa38b7a5b73ab779bfe9b75c93b8b7342f28b71ab3afb710d396b6fc0850b6ebfea7b69a25cbb685ee6cb6353ae3b5ece4a0b5c1489bb53a6147b42faed3b423e691b3ba774bb386b410b38481f0b36c8974b36b2c69b32af6ffb32a89d3b31cba0fb30243b9b2ede881b2b2f306b289fb3cb27268f0b22cc0e7b21cd9dab206f184b1f40c87b1800a30b13675dfb0c948afb081e874b07a6695b0796022b0635967b058968fb04dced2b048ec05b02d9df4b014e5f8af88a2a6af45f6acaf36c568ae98aa5eae1fb333ae091c37ae06c510ada8e300ad8234e3ad616fecad152668ad066942acfdd04aace1f2f3accfe9eaaca7eb41ac89dd5eac5bd8a9ac45f6fcabc6e5d2ab6e0030ab4521acab11a247ab094f2aaaee1fdaaa5b326caa3632b2aa004796a9de7368a9cecc69a97a1924a96d6f97a8fb3644a8d189b1a8825981a876f76fa867016aa7b4833fa7ae8ad9a797c57ca78e12cea77258d0a729c47ca6f7a134a6c21182a6a2c335a69be359a688a380a66669c5a64758f7a5157d77a49edf0ea42daf48a3dad495a3d320e1a3959a20a31ffa7fa315a5eea3024efea2f305eaa2bb93aea29ce8d3a2983df4a292b485a27537d0a22cccf2a228f6e1a1c13a5aa1a3333ea0c136a2a081e9caa06718a1a059f694a0394310a013e1719fd425659f969ab09f91f02d9f6ec4019f19ef3a9f15eded9ef6a2fa9ef1354d9eec842f9e7698ba9e62fe0a9e5f93949e4f9c8d9e193a2b9df28bba9de6a06b9dba40479db7ffe79d8c926d9ca512289c787f019c60d5c29bcdd8739b7bac509ae871259acc73029a3df5ba9a30863a9a19976a99abdc9599969b619968c594994294629928a62499231d5f98c40e989835c1249812f09797c8149597b261d2979dcc9d97718163972b7a7e969f7d719605f1a695de6a3e95767a7095435dac9533fd7994842fa79453109d94315a04940a9fe393c38939938805eb930bfda492edb57b92d9f30f92c7e996924998c092422973921d2a5e921b53bc920a443e91d810ae91d470ba91be95359129cff290f201cc9079f134901360ff8f1e06038f06ae148e6758568e2cf49d8df9d1b48db72e6c8d957cbf8d2ddcc28cd0a26d8ccaba968bf712328bdba9e98bd995358baced048b9fb1ae8b1d41a88ae5fb828ac3b9638ab692c68a9d46478a73c1218a6aeca78a6285958a4c961089e9d8328927ccf3890428f088f9d14688aea4a688acd81988a8ce1888a5c3a68897528c886b8c2d8845413887b4a63887a1b1d0879ca2698768560a8739458986ea409986e16eb6869a8f11868d9c048658cff786289419856660ab851dc28184f2665984edef8e846f620084355ee08434eef08430cc3e84019fd283e87aac83be26f683ae778c82191d1281cd34fa81c9851b8146a4bb80efd19680c8a6d48083f610803ea27780189f8e8016f530800be67a7fe681087fdd066e7fb284337f854d8b7f561f1a7f3939f67f1064877ee264ac7ea61fdb7e1f38877da41ac57d9100417d7ce02d7d3228167ca765dc7c400cb07c30ae6d7c2a83067bdca9387b8705337b5384777b4c9f4d7b31770d7aa8eb637a9b801f7a74fe697a3a7c367a22040f7a1eee1d79f2f66179e4a84979bdd0c0795d991f79323578792e17c27903751a78f5305178901b3f77932ef976ffe74d76bbfa3b767c7b017661a54a75b0ec137520d55674df548e74c539c474c13bc574b2d5607475a7947450294a743e52707418cd4f7367f01e73309a40732ae6b9724f6711720edd38720e86fc71ec9bfa71a1c8d1718e1cb670adca3a7074163a7047dbfe70347e956faa61d76f80731f6f4e308a6f4c92196f12a3ae6ecf9c796ea8a8116e8bbc5a6e54ccab6e072c9f6df6ce4f6dd53bbe6dc10db56d9406566d7dd4956c8d8fc26c223bbc6c19367d6b8f91dd6b7f4a906b7439806b6545f36b5a78f36b02f13d6a976fb16a80a3856a4282f468b45c32685e95a5685799f4682f92c8680da3ac67d7ae5167be58ca67a663b167a0bea2679469a16787cfee670ac4486701297766dc649966cadaea66a8ee9966557d4565e0c4056546e14765407a126534fd74650ece2d64df153a64c65f0a647012ea64681259643f2c7d63e361a863c7249e639abb0e6352862c63139563630b56cd62e0d8c562d9999b62a32962625c48986208bb4a61d31b026191321561728d9a61497b8660e3214560d3a46960cc759f6003efc25eebc39d5ec71c5d5ea581585dfb735c5dc09bf85dbc6d035da920df5d2ebb035d1316955cae4d115c01b73a5b4bd3755adbcfe15abc81145aa692bc5a9a85585a209c4859ef912c59eee372596b24265962a5f0588c7b7e57b91967579375435757aa525701944e56ca36ee568e0bc05671e89f562ae6b955d4908555985e7c554ccce954fc6e0754ee73df54c2c3c45486f28b548148ce547bc0e5543424e953e51c8e535ddc99535a58e75302699f52e7dce452d2503c52b7161d524365cb51cfdbbe513db63551196f2150f195d650a2f5cf50565f1d504efc8d4fc815394f758f034e5ac81c4e5422194e41d73e4e0712294dbe795e4d9cbdb14d526aa74d3bf3994cfa301e4c75a2394c4262554b4dd4cc4af345ac4ae6817e4a6b9ce84a591e0749a8dd4049968a0d495ed1524959ffd5494645b7490c4fbe48edcd0748e56ae8489aafd548870e06486f76a1485ad3114811612747dce29d47c58bad47b07859475f2a0546d7cddf46ce516846c61d42469cc521467056bf4650e68b46333b2b462b3d0f454acaf244d7d67b44b7e3f8442bf75243e0c1c943a50ffe4315a229428020fe422c358b422282d3420a1f6a415a76314077a5e74051da2a402cbd6d402c003c402b28af3fc0bd663f88c9f93f706e093ee4e8c03e6b06243e3d04933dfd701d3de9a3bb3de11bd13d9fc8f03d8dbe703d8bde053d84ba4b3d5d66093d4cfda73cbeb88e3c9acc183c76b61e3c07d2993bfc957a3bf4de313bed2d5e3ba9f7603b4b1b153b2d4f7c3aedbb723ad0d8b63a1826db398fa523394592ba38e9bf0f38d267503883f89f38596e1d3829195f37f9555237bb1d3a37b6f81b3762919037219f7c36abf2e53625eb2a35c9e54b35c2a8153599d11c357ed4a3354526c0352b1d3434f5e95734c094bd34ad335f349372b2346b634f3447a1cc3331db0b332a78cb330b46c732d8673432ca2ec832bd6ad63298b39b32523eca3249ddb4324449fa323bfe5d321d4d4f31dfb4e231b5170931750b563131ed4631123f1330933911303c4002302fd5993002f91c2fefc8c72fe50ddc2fb844892f66a54a2f3787aa2f05287a2ee88db62ebdacee2eafd8bc2e8f9b9d2e40b2ba2e10fd212ddd02392ddc06472dd03e9e2d9393c32c272d972b8338602b0cdc6d2af6b4242aba9ac32a60ef21298b4d41297401b7290465ed28fea9a228e5b8c428c0899d288da948281a2b462804fa6e27f64c2d27dfd51f27bb1c7f2752e74a27297ac627224b7c271983bf26842779253f350a251cfb0424fcff8d24c7429b24c39d1124aa9b3924902150244b3f3b2408beda237c0fcf231fc0bd22fcfea522ba972022950a65228f68742276175122696d33222c563921d100f6217baf652151de2321143845211261a320ffa85620caf6cf207915ca1fe2be3e1fd569d01fc3e6821fb872541f975f861ef726d21eea9c121ecfd8d81eafbf761e9a1be61e48f1841e3196511e0fff2b1d7d71ca1d7436361d54e77c1d4e16d91d2402841cfffe431cceadbd1cc801c61cc664591bd4f7e11bc73cf41b64248a1b2f90fa1b2c2e8e1add3d361a9d95e61a3f3c291a32c0d71a2e48d019ce56c7199c57c5198b4b9f1955f82c1954e1a218bd755d188f2717188b082117a6b41417511fec170aae4a16ca389816a567221684d4eb15eb05d315c5b9fb15014ae114f3ed2a14651d4e14571c2313a1301213729390136f31101302091a12f8adb912e8d67112e849bc112692a910be56c610adf1f2109ede671095ec3b106dc6d11066899b103d8af4102be2431022b629101afc860fbfc6840f9761540f8cf5f90f6e8ef90f205e4e0f0fad750e4d3cd80e29f56e0daf284d0ce2e08c0cd6ca910cbd5db20c880e280c58aa930c2172b90bee5a2b0b7263d00b6772d70b3c9b6a0b156ccf0abc15e40a743bf40a21f2ba0a1045130a014d7f0867d50b085fe8c508346c9c081afc0f07ad85480703fa87066afb5f05714d0e053a4c220513e036050b63ee045b65b30418f7330417e33d0406bb4003fb5e3f02fcfe1b02c7875302bcdd9302ae8f7b02426bf30211a5bf01e44cee01c2f22301864bbd01286f4b00f571ca00e734eb00d6a11700bce72900a187f700958eb6
  | 6 => 0xffb975ecffb17979ff5f4d56ff311256ff0bf417fef10be2feed122dfee4ec4afecc122bfec9c1f4feb01408fe5e5beffe35f2b4fe00fb45fdfc840efdd2629dfdce05fbfdb56714fdb093cefd99725cfd8d4152fd46d44efd291fccfd120ff7fcf35513fcdac739fcdaa280fcced671fcce92e8fca7af9efca7343efc4e9639fc4b1abdfc47ab94fc463583fc20c84afc1a00a6fbead5affbb9919afb9602d8fb8f2691fb5d97b1fb3f6fd3fb385777fb31aa51fb0f1b84fae18851faaaade4faa3f017f96380ecf9430595f906227ff8f3c675f8e60b3ff8e415e9f8c0329ff8bf68cef8b14ba0f88e65d0f857e60ef852632ef83b9f09f836b1a3f7cb7bdaf7b4cf47f7836d19f76f1221f72042ebf714fb3ef6e4e942f6d15681f6bd9415f6b47d06f67a0d89f636acc1f5833638f553c0eff54dbfdef5245f95f522785ef4fdd4bdf4e1cd52f4d5a2d2f4889968f460bc5af4326ecef3d95535f3b3fc1bf393d0f5f36f2af3f36af8c0f32d14c7f2efcfecf2cddaf9f2c81282f2b28b7ff29c6ffbf28ae68ef2848b1df23d482bf235ae3ff2100f97f20faf45f1e65684f1c57894f1b5b6e2f1ad77fdf19e5525f19cd8daf148201af1176dd1f0f5b980f0dbc0d6f0b1c69bf0ae5b9cf09ae0c6f09ad0ccf094ddaff07839daf0725e41f064344bf04d5912f034573af013e978efe7aad5efc3f94aefbfa5dbef7a4e4aef69a408ef374715eef551a9eed781c0eebc7747eeb4e018ee9a33ccee86a0c7ee81d8eaee74bcf4ee638710ee608dd0ee4e8dadee303716ee2d7919ee1ed4baee0f3259edcf8a2fed4cd6d6ece7c9f6ecda7a8eecc34a3deca0b444ec9245acec61f8aaec5dbfd9ec46fc41ec3bc1e3ec28e23eec250746ebf47ffaebe2e8e2ebccf08feb9c0818eb805148eb6ae55beb5e8605eb5c018eeb1af965eb12da82eaff1a4deac1fe74eab9d0faeaad2760eaa372e4ea941211ea893b06ea5d99dcea370d96ea2c48feea2b65c6ea0c351fe9c850d6e97c9eb8e97c93cbe97a1766e922d41ae9016387e8ed4f88e8d19094e8c4a172e8892947e8677940e854b235e7f70ca3e7e540d8e7dada8ae7cdcae1e7c2280be7b2ce0fe7972ac0e78a263be75e5984e74244a4e71a2fdae6e6714ce6c4c8ffe634d1f5e61e1ebbe5576e3fe52613c6e4a3f01ce453fc14e424b689e422437de3fc4094e3fa9636e3f91957e3e2a3dde3da44d8e3962539e390c924e3755940e361b258e30f1297e3057eebe2f4058de2e38e17e2d84e1de28dfb11e24d5332e2169d4de2125e9ee20e90ece202d98de1fe1db0e1f964aee187bbcbe149342fe1380e06e10e1a02e0fa68f4e0addb8de09f13b7e0994e15e08b06e2e0897e8de06b9a5ee04abf36e03a8136e0275b10e0144f73dfc37f7edfc14275dfb1a81fdf989e2cdf94ae73df6aa639df151813df0dc71fdef8ed11deeac524dee7dfb3de8c8c69de7205bdde3c2d87de3117e3de2e335fde1cad55de05a515ddf839d1ddc8494fdd56e918dd413a25dd3cc35add11b8c8dcf0900bdcba52d1dc120fbcdbc8e342db4a0fa7db3ec27edb3e95eedb335084db1e7fcfdb0ae751dad421d8da9f9b41da83ec34da4e5dbada454650da3b2561da16dd2eda06cf62da02e057d9f929fad9f1c498d9e2b54fd9d6f8d9d9930b66d946ebe3d9411984d9384fdcd8e0a06ad8bab8fed8b2f3bfd8967666d895edffd88d7643d8610a0ad859489ad850da78d823b509d81b1b6dd7fa235dd7c25217d7a48b64d7a0bdf2d7831f9bd754342dd7520591d72cef14d716ac85d7159b7cd7143b46d6fc1fd1d6e011c1d6bc998fd67d396fd66c35f3d6665490d647a29fd605a2fad5f22802d5c8ec0cd5b1a4a9d5abaebbd54cd974d4bcb3bbd4a7706dd495158dd4916b40d45ffa13d45f0dd6d42b7d04d42436dbd4181f9bd40a9a54d3cc0345d3c04f59d3a495b0d3a0bacad3913847d38e02ddd382aee8d358e898d3253427d319d376d30aab4ed307a292d2f644b4d2e89cc0d2d6498dd2b63ecdd277dc57d26f5d60d2274e9fd1da6f55d1c6cd86d1c427b1d1bb8e67d1b7a8b0d1a94958d1270d78d11def0fd11ca21dd119e8cfd064a223d05e23bbd05ce3f2d03f0f3ed03a34abd005dcc2cfe521b4cfdc84a1cfd9d7a5cfc857e6cfbef871cfb827eacf7ef56ecf72faabcf6afc8fcf62eb96cf5194f1cf3e19f9cf2cd432cee69243cebabc49ceb37778ce64448bce55fe05ce4d09d6ce49770ace3e8960ce31e721ce27b930ce2623face23b207ce1fe890cddd5d37cda725c8cd8cec57cd4f9e5dcd4e3a74cd060503ccf88884ccecacc1ccdd8499cc8a438fcc8a380acc7aefa4cc5e2cf9cc4236abcc2aa0bbcbf144b2cbc200b5cbbb4f57cbbad310cba356dbcba1f9d0cb4d81c0cb3eb252cb1be261cac8a5e6cab7cafecaa93657ca94c1ffca8c8f9fca68ccbfc9e4532ac9d4f863c99e01e8c999332fc9958d46c98b0135c925ba70c9164e78c8c3960fc8bd8018c8b02d89c8aedd8dc8a9aaacc8827953c8684cf9c84bb35fc83cb439c834c63cc8077801c7faa783c7eb4cfdc7dda2fac7bf8f63c7aac5a4c7a1effcc7a011e5c797d5bfc77e5c14c77cc413c766fa5ac74495cac731407ec725419dc7075ad8c701a15fc6f73669c6f2036ac6c479cbc6bdb2aec69dc274c6734cd7c6540f4ec63d9277c62432cec5bb64a1c5b8c8f0c5b6bc08c579e06ec574d31bc565dffac54bf3cfc53d36a9c5349db1c518c05ac4f2f91ac4edebc7c4c99d15c4742797c4429ca0c4109836c3fdb339c3f3749cc3a8079fc389b0e2c37cedcdc3686691c35b0233c3401c91c306f621c2f893bbc2e927c3c2e5aab0c2cf64a3c271ac67c26d0019c25a43bbc2487d4fc2452cd0c23ab955c20c00e4c20599d0c1fa6a3ec1ea6d86c1b3e791c1a43cfec17f44f2c17d9355c17382eac1386ef8c11ad141c0fd0707c0f6b79bc0ce9609c0b40f95c0a25110c003a273c000d2b7bff07495bfe55840bfd8c1abbf836750bf7b457bbf79eb63bf6091e3bf4cb9b9bf414aeabf2a31aabef4a780beda262fbed9909cbec5d265bebf70e7be7e903fbe7e265ebe233e38be185bdbbe0b8a0cbe088268bdf1dfadbde3fefabdd33232bda904f5bd99b7f9bd863112bd552a1abd4ec52cbd4c4adebcfed971bcf3f996bcd5ac75bcbf4560bc9edf66bc77f21dbc701c84bc48c090bc11a1fcbc09ee48bbdeda2fbbdaf8e8bbd8731bbbcfe429bb771649bb57f2dbbb521e3dbb518bc7bb1a5572baf02ef5ba71acc6ba639a59ba4e44e5ba388ff9b9f807c1b9eac572b9bec408b9bdf3ebb9ba38c5b9b8318bb99934b5b97bff82b94cc4aeb9314a37b91e69f2b90a6622b8fcd9f5b8f80409b8d99d07b8d214e5b8c5dd5ab8a664cab89de608b888889db8734e4db8701077b83b7e54b81f7d76b7f05fd6b7eb3526b7ea6236b7c8bd94b7c03ea2b7bf19bbb7b0c2ceb7a59168b7a25d3cb7928920b768ad33b762b002b756061db750bca1b747b78fb7417d9fb6a8bc48b69ab723b6500792b5f48c76b5f10daeb5aec8d7b5a11321b594a3f5b52ef123b4ed2ebdb4df06e7b4d7423db47e6ab0b43673a4b4329d93b4230ef3b40faecab3af8c50b3ad21b2b3abb63fb38481f0b374245fb35e9a84b354b1c8b33ee8f5b2ecc97ab2e9a4f0b2e1e6fab2c1eeafb2ac7652b2a342b6b25eeea6b23e6922b230ec8cb2257844b1cd68c8b1c48f23b1b781ceb1a8ea26b1a70fb4b191f306b179e9afb17961c9b15f738bb159eac6b1437a42b1360badb121bf49b11f949fb10c166cb10b0bb2b0fadbffb0ef10f4b0bc92eeb0af2459b09961e4b081d438b0693a46b05b186fb059433fb0310bf7b018fbf6afe92f39afc3e6f9af929c34af70c161af53277aaf3cffa5af302f2baed3527fae9aafe9ae6fe4cbae5f1bc8ae4dd1cdae49021eae3cbf0dae16abc1ae1393b9ae06c510ada5eef1ad7a2b13ad6acae0ad271b60ad14d22dad04c5d1acbafd0eaca68b4caca27407ac5317a7ac410308ac1a6558ac18a197abfa56a0abcaeefeaba92cb3ab88e448ab7def12ab42cb0bab22455fab10c076aae2f0c4aadeefb7aac741f6aabb6ee5aa9fc35daa8c5245aa806627aa53f7c5aa522123aa3f67d6aa35878baa348791aa0ede15a9db0241a9d66299a9cc8c7fa9c95dbea965757fa95c6748a934f9b3a92ce75fa8d5c8a7a8d09dc9a8a866f0a886ef31a87bae2fa86e5e9ea855c358a80f9858a7a281c9a7914e57a7908e47a788b104a781661fa779632aa742fc4da6f02964a6e5521ca69fba8ca68dd659a6730d57a663c204a65d278da643db64a606ef05a60623d9a5e8d46ea57f3c85a57d2e26a548e5e1a5486ca8a545dd25a51db210a5157d77a50c692ca4efe7fda4b2e9d7a4b13e90a43e7464a42ee2bba41085a3a3949bb7a3876b59a364a941a3540f0fa3225490a32145c2a2c3fe78a2a37714a29400d5a28a196ca28059f2a27d6441a23dec4aa220a599a21c8fc0a1c9c67ca1c4bcd7a1a8ce80a1715f76a1535b12a1309eada0dc910da0b9a025a0a25994a098d728a07c900ca047ac5ba02c1b72a01dc1f49feb739f9fd87f379fadaa0a9f9f23719f6e25c69f5007719f1bbf2c9f0a37999f0053c19efaa5e69ed15c789ece475c9ec9201d9eb125db9eabcfb49e8a39f79e7f755f9e3972509e0c48179dfee3b99de51c669d8d09499d76007b9d4ebacc9d2933c09cd4b10a9ccd60159cbaa5a19cad66d59c6c2c479c6799a59c5378519c4a39049c4528e99c3ca27d9c386d399c17fc719c1764709c15395c9bbeb2c79baddfa29b57f11b9b4632969b3e81eb9b16eea99b0540829acaa33f9ac7587b9ac447459ab634b09a4b0cf29a073a5e99f99cc299f09b3f99d5f71b99c4259e99bc156599ad865199a6491b997d72229969b3eb996275a9991ca88798db8e5598d32d0c98b240fd98a435c3986b586298524eaa984f6cf5984c45b8983c52fb98390aed9835d03e981d4e6f98072d9597b4deb997a2baf79770075d9748d9c6972b7a7e9719321396eee7cd96a10bdc967100589668007996657546965cf64996514a11962d7eba962be47495f5ffc395f1da1e95ccbe0195c7cda895bfde42959f92739567b568955c03ee955ac8c9951c2c329515bedf94b6c8fa94a65dc8947b88a99476da179413769f93f3d62993ebf70b93e69a2293d04b7e93b419b8935f7ff4934c1972930fcaaf92f9784892d24d8692c9e76e92a1e4e3928f16ac92844444926fd9b6926d5aa792436d639218bb2091f49e2791bfa74d91a7948b919da8bb91946686916b7923913518439117d77890fbdb6190d5454a90ca09ef90c6e8a69088b551907c892e9024235c8ff55c1f8fe37d3b8fc9fc608f9110438f7970b18f6432fd8f06ae148eedd77b8ed3ab7f8eb4cc6f8eb10c8e8e97f8058e0fdc0c8d9445e58d80a19b8d6d91d18d57a2bd8d5057d88d3b1dbf8d3224b98cef20f68cc73f9c8cc2c8d18c6e47ce8c1646ae8c116b748c04cc9c8bfc9d138bee4efb8b9ebd858b61b4208b3bdc2a8b3b221e8b3786d58b0d1bcc8afaaf728ac506618aa81e958aa152a38a49e6cc8a45aa9f8a4454b98a2137418a0b629e8a04d10a89fe3f2e89d6043189d519b889d4efdc8985fe9489370c4888ff4fc188b7753f88b3267488aae3a188924bbb887ea965886b4bfc883a69bf8829afd988137bba87f3e72b87e9b17987d5db4987b9944487835f8087825d97874d1b2287497115873e7f1b872be90d870e6914870669e087022e3d86e4061286e16eb686d875f586d5bf5d86a8f6698695a21c8691bc65868b9a12867a7b0085dbf72985b4a1fc85711b7085357f2984fbe9e984f6793d84b7ce8484ae97d584a804a884a4dc74848c845f8475d6af845909238409570583e0308e83d7aa5583c75bd583c65f4483b1827b83ae778c83abb977839c135a8350c301833fa9a182ce3d1882b770ec82b66a6782a92a668293607c8291b5c18285ffbf827dbcec8231734f8204d8c881ff186b81f6d59881e6550581c6c07681aff27181a2cabe816b72778157d73c81346496811c4a608101091380efd19680d9432b80d70f5b80b24ec38095630c805e735d80525bd7803a5610802b676f7ff4049c7fefb0147fe681087fd78c097fb10edf7fa636567f6e56ea7f4a6feb7f47c5907f3f753f7f0619797ec0de3c7e78757b7e44da337e22dd2f7e03c07b7dec5f907d88f1427d7e92c27d6f114d7d6eeca57d67347a7d4af41f7cf4f1877ce805517cd5a5b47cc93b987ca116637c7c03b17c72c81d7c70ad9b7c3e795e7c1a2f0f7c0ba47a7bd3224f7bb2f2037b97c22b7b7e5a787b79245b7b75a4097b54cdc07b3ea9147b3b61097b25a8cf7b17a62c7aed7b0d7aeb8de17ad9f6c97aad289e7a9578567a775f2f7a39397a7a38cefa7a12074c79c7ff7c79bfa0b279a95b017923b2c879211d7f7919eeac78e4682a78d1c42f7893257378605e44785defab783abd2978398df478371bfd782f9dc57819e20178179ab177fe5d3f77f8e9e377c98abe77ba83e377b208df778c1474774bc01c7722910476fde9c476dc4ebf76c0976e76a87eff76159bc0761152a975dfee4675d8a5f375d0cb5075a86512759c86b2756f10d675637f3b7520f84f74eeee7874ebe00f74a1f7cc749192f874798d41746851a1743e52707404abbb73cbe0a4737c4e56737b025a73770e927344a3bc73415f507333be2473309a4072f6303072f41b0672f34e7b724f671172265e9372235df9720fc4c6720d967471ece45a71ecbb4c719aeffc719a32617186af207165d3f870ba6b97709f9be170709f8770338443703206906fca42aa6f3861b56ec4d9276e8f39aa6e8bbc5a6e66f08b6e2c51496e0b5dec6deffaf86de4ee856d9ff10f6d41492d6d3c2e9b6cffad2b6cf8be356cbd09e36cb74de06c84bf7e6c6afd156c6af2506c42fe0b6c180da26c17e6256be2085b6be103b06bd8f9c96bb97e706bac36be6ba2a55c6b91264e6b64147c6b49e04e6b2c96d76b1675c96b05b38d6aea14ee6adf70ac6ab0802e6a8ae26d6a805f006a7411d46a278d196a01f53869fbab8b69cb058969c428bb697360fe6954ee14692771a568f7813c68def1c568a5453a6871dcc9685e95a5684a5ec7682ece2e682b8f8267deff4567d7ae5167b1c6e567a0bea26793027c673cd151673ca697671a6fa86712295466d50391669db1206692308166919583668aef80668238c1660e712165f546c565ea5d3365e51f6765cbb30365b6f20d659cfcf96596a6a3656a80be650c105164e8b33b64cab71564ca8e5764b5ee8064a0882f648528fd6484a1c164792fbc64722c0964274e2e63f135bd63e361a863a028a0635654d76354067a63463a496326a0a963252f45632315d362f65b4a62c3112c62a26a4f62a0fe2e6297c8b16293304362407acd62343408622d4d7c61e9a2bd61b4dba961a21f71617a47c1616d2669613983a261359deb6100367660fe69a960f1980c60e63f1560cf8d4a6083406860482e8e601e1b5f6010b8db6002bbb85ffc59145fc820105fa74a8f5f9d92135f89d1875f764c945f697fee5f52ce535f4138bc5f361d255f2d25765f1c3e965f11c1f15efceaa95ecf8a2c5ecc40de5ecbe6ff5ea6e10d5ea317185e7b8bdb5e61c21c5e41a5605e1c8a1f5ddde1395dcf151d5d9400445d5a4bed5d54378e5d29e1455d28f5085d1316955c8a368b5c7aede75c73d7795c72e26c5c6aa1fc5c62c4b95be3baa85bd492805baccaf95ba943935b78cade5b4fec695b4c6f905b305e7d5b2f322a5b18bcb05aef119a5a59503a5a58ce4e5a40ecd15a00bd555978fd54594cb6205928a2f75915cc3b58bfe72b58820f1c5862cda35840565f5834990c582cd2c857ef636a57e7593f57e045d757dd6c0957bf976057a6f1ae578e2843575b5bab57502ce9574a684657281e7f571fe537571bb6275713dee356f6a37556b69d4a56b2b6245656d3895619858f55d6965755c2ab6c55bb87b2556730b65562ccca5552c6285518ac1154abb98c53ff4d1753e0c4c753a333d253641ce3535a58e7534e289b531f8f6b52fefc1552de049a52cee3ef52cad58a52bb7c3752adaa665298a8175290ade9525f74785209c69551e28bfd51e035aa51c6728a51a1e72d5194734f519270ab5183b2a851710488515b3aac514c6085513b37325127dd6b511f22ec510b8957510934b750d7372650cbda5b50b5342f50b0721250965a3d507cd1705074acd65055bf47501aa8f6500fbc424ff1eaa14fb962b64f8f616d4f71bb2c4f5cdedf4f51b2154f3d13d34f32f7b44f195ddd4f0b37294ee7a96a4ee2c04c4ebd88eb4ea472ca4e9327194e5a66bf4e43c7a04e402bee4e147ea24dd905394dbce04c4db5a20a4db39e124d85f09d4d7bf4274d78c0a14d6fd4e84d56f1004d4b3f0e4d2cb6be4cf762244cd1d5604cce96144cca40194c50af354c4b78464c1d927f4c0e17c04bf5e7584bd466274bb5d4c14b42142e4b3c6acf4afab6b64af6faff4ad5e8164acf81024abe52274ab8c7bb4aa7a3444a9cff654a890c314a8077a14a72cbc44a5cbf294a492c244a32c0114a26feb549fd679c49c893a349adf52a497454f5495d6772495220ac49490c7a48f98a2948f3be2a48db536448bbe41c48b0e0be487d44cd485407e24843d2954826962e481bdb4347d38bfd47c58bad47842f10476e5511475094bd4745f54d473ecfff473bf5e146f5114446e2430d46a820eb4651487e4650184445f9268945f0d51c45cb8e3945c930f045af58ff459b7ed9455dd67c4549a812450a5cd944dd3e9b44d4c05f44a7a8ae445db174445384664404b9b243e43ca443c050dd43ba05c743a50ffe4380ce7543784f7e435ce12343593144432d818b431be5c542f8489042f1682a42eed83d42de1ecf42cc08d442cbaf7f42b1ed684297bc884294fe714276238a4274cb25420ad59241c21aa841b19d1e41a38439413aa81941357709411a6bfd40f7570440cf4c0240c7ea8f40b97f6e408900ed405b5df94057f8fd4050931b404a596c403d8169403bc7d53fdbdf373fd9e5503fc3ae673f89b4b13f64f2753f1bfe973eff41853efb4af63edd36243ecc0c563ecb2fb43ec1d43f3ebaf4e03eb474e73eb017e63eaab9cd3e9d132d3e7aae9d3e37ba323e3680343e281c3d3dc6f0043daf4a333d5a4ba13cecd4db3cd1fd943cc441753cc2487a3cb415e53c820ca23c4f67c93c3d5a213c0cc0a53bfc957a3be50faf3bd198043ba960f03b5c995f3b568e243b33cc0c3b298d6f3b2721ee3b1ecb713aed45483aa03a9a3a6323a03a61b3bc3a5c02b13a4ee7f13a3330683a2eac8e3a0d61743a00cda439fd7a0a39fcb4c239d5fd9e39c3b95c39968175398d8e57398973603988ab8a39867a20394597a1393f8ae238f4bee938b99373386fec7838688167385c8366380fb13d3804aedc380066de37faf58837da0f0537ce2ced37b6f81b37b11c553793c8d0374d383c3748dbbc3720303e3717b8ff3706a63f36ecb25736d0e94d36c1f4683686db3f365732e93654e5ed3643ac6a3638c6d235edf6e435e0fab035cdfe9935b43f3135a3ae2e358bb4e335890eb03585b6813584e44035592b18354d23f33529676f3506a55734fd31c034fc66ba34f5e95734d6c29534a2801b349062a6347fbe033435fceb3411abf7340bc54833d2d70a33af1597339b6eb4339af1f13369aa8f3362fbf533601c9b332caee73318b5db32d4634d32cc6a19329344f032665f9032204bf031dcd38731d7882731c2190631b51709319a84fb318cc5933175aa7131750b56315697aa30f442c430d21a8d30b7a06d30a51bd330431d68302f6c803008a1d130082db82ff215ac2fdba2de2f87187c2f7222542f417bb12f0031282efd15072ecdfcac2ebf83962e48f5762e4715582e3bd99b2e1bc2c32e12cd132dde9e932daabda82d9393c32d57b73f2d2aba912cf86e492ce4e1aa2cbc3d8f2ca73c982ca6f6452ca079e42c6f207f2c5aaf312c45c8b32c420e832c30efc02c2055442bd7fd792bd22f1d2ba5fe772b9b77c62b5e35fb2b4571d02b38d6812b00f9df2afcd7cb2aba9ac32aa3d07e2a9a2f202a94b3572a8a71512a7a7f752a7a128b2a3cde1e2a36770a29d51a3829541faf2913f4a6290465ed28df02f92890d5a02880c07c2874585b2862afaa285ed4a6285983902857d81c2816357a27f0147b27d6b7f127cf7ab727ce2ebb27ca3af327aac89d27a21ba3277826852775b6e627624ea527495c91273fcaf92660c2d52644e72f263fe7ad2630d3a1261f011725e5f5b425aa584e25a5fd9e25a09547259e983c25687a83254d11c6252187c4250d97f824db8c6124b8783d2453da2d243a49e7240ab13b2408beda23b362932381e44f237151f4237045bf236f25bb236cc023236c39c1234c3a36234985072331850b232b80822325dbc0230107d122ca0ead22b5c45f22b1dc4422a8851922947793228bef5222776d832276175122696d33225f77d4222ab1672219099721f4764321e1c77521a3ca1321a25402219fa01a218faed52185c96821805913214ad2fb2108c78120dc8c0b20caf6cf208feafa206b3a03206b1286200be17a1feff6f51f8bdc2b1f8578ff1f4c192c1f3ac7ee1f1b31431f1653d51ef765ec1ec6a71a1eb8fd171eb77ef21ea1eb321e8a3c381e831d311e48f1841e27a42b1e24affb1e21eae81e1c259d1dfc35dd1de8424d1d9c2a161d7119891d561cfc1d0a0d851cc801c61c8ada341be85dd01be01b231b8958451b8116b71b6bcc151b64fb8e1b5bca721b17d0331b0d54951b0270f11afe54ba1add3d361adb1b521ad9a7d61a90e8df1a698f771a678fed1a619d821a3debd119f19a2519c3977419aec6b8199f2c7c196ad419195eb576192c3f31191e025219101a9a190d6e7e18ecda35188933461875ab31182e1a2f1814cb3118134fde17c8b95317a63a021767a6b4175a3d51171cd48f17150aa0170e980a17005b1a16fbf5d216d53c4416d00c4716ca3898168223a8168079dd166d9c471615aee8161061f215fe504315c052ca159126ce158cb003154260ea1534fc8c151a16ea14ebda4814d7032614d335f414c3221c14b31fa514985e631477890d145d012d1446596b142c8d10141b4c7113f0be7413d619d913ae865e13a2451a13916ed0138051d71378c5be1368de94134d7d43134ce589132997b71320781c1313cdfe12f4cb9a12e849bc12ceb83c12c6ddf012a2b063129ed70e127c4b691203543e11c4157f11b59b73118c840b1180d43b1175579a114510f71126f92f1126b41211017b0310e1715510dd62ec10dd302710bdce5d10b38af510a8158f109fccbe106d7e691066b4fe105a8a0110535328104c4d11102a001e10212e3b0ffddf1e0fe0a9da0fd051120f932c150f825e8b0f6e8ef90f6be9110f5581440f54db430f51a13b0f3d46680f246f550ef91dad0ef543520eecf0350ee9498d0edb38160ed8d3ca0ec0801b0e9409700e927e540e6b37ae0e6608e10e4d3cd80e41fc380e3ed3770dfaa05a0de4505a0dc607130dc397bf0daf21850dae0b600d92ec690d751e650d5dba2f0d532b220d2f9b3a0d2c18960d283a310d20568e0cee37110ce2e08c0cc7a4e50cc3df480cb52abc0c996f3a0c88e14e0c7b69ad0c75a0a90c65fa8c0c4aa2750c40bd910bd10b090bc83d600bb0f95f0ba319910b98be610b98244a0b879e010b7a3d3a0b7311980b2bb16b0aff8e350aee7d7b0ae251560a8664400a7220200a6cb1f00a37ef5d0a30b4c30a2783ef0a167b5909ff7cec09edf0d509d7c46409c52f7f09ba5d1709a5f28909a0f68d09594548095537d6094abf33093ec25c093634c9091cc5f308d40c1a0895de9f084e9f2e082edbd70811505307de704b07ad8548077ec4ef07793b2b077499630772bbcc073130fb07039b8a070239b20700fdb406fa04bd06f56b2606f4561306e3da4a06c7291606bc9fb2068089de064dfec1062826f305f9fcc6059f8ce6059b9fdc05706df2055399f20508609004f3986304eeeb2d04e1d1bc049343fc048c5ed2048670ab04658ad5046259d9041df05903f7827c0395fcc7038d3662037a9b50037a3bbb0378cbd4035f5f880302b62c02fd904502fbb9a202d4d65802ad33c102a21233029614910276a8f10259492f0243349f021c080b0206ca730206b05201de638b01d62cc501bad4d801a1601a019ba0f2017726690158ec500126357800ecb35900d70638005b4c400018efc4
  | 7 => 0xfeffee74fedbdefbfea81b7afe988180fe6b9f5cfe51f49efe3fe2d4fe2eadf8fdfc6116fdd2629dfda7c6a4fd249e4bfcee1dbffcb6ce12fcaed729fc6d59fffc47ab94fc35efb0fc2fe6befc20c84afc197144fc133f7efbeace9bfbaf085cfb987fbffb8f2691fb3ecacafb36c8d5fb2c7accfb0f1b84faa59378faa1973bfa493f97fa34eb17fa2328bcfa08c42bf9d8f4bff9d2c653f9b05f07f960767af7cb7bdaf72fba78f667e54af6537abcf6483a16f636acc1f5f32635f5ea0bc7f5800c14f57158e3f562832ef518b949f491d1f5f46c5657f3e3f8f2f3953574f380dd0ef341b4b8f32109b7f2e643cef2a5e662f23a4ab2f21692a6f209ff64f1ad6f56f19e5525f177e6ebf1350c52f1176dd1f0f18665f0d2c1fcf051e8d4ef95111eeeb23b5fede87210ec96c77aec94dd51ec93c5faec7f90c1ec571c89ec5201ffec02d0acebf71cc0ebd78831ebb97c4feb64c65ceb5c018eeb3cfdcceaa4abb4ea941211ea6d3defea5e1c06e9f25bcee9a5e19ee9666415e95ddadfe954bc76e8ec42d9e89b6f8ae875dca5e86bc12fe853bacbe7cdcae1e7bb4b5be75e5984e7346407e6e10d8ce69a0b6de68ccb6ce688b61ee67556c7e669a0c5e668b488e5e2b971e5c9f60be5aa617ce589b377e5866bc4e5573248e5430eb7e5237a28e5145200e4c110f6e4b66ef7e4790412e42baa74e4263ecee402df0be3f91957e3b79498e3af8a58e390ba2ee381e179e3755940e2dfb499e2da7f1fe294f818e2200128e1e76181e1d4d105e1d00096e1c1ce9ce174588ce14c0057e0b946bae0a87306e05fa4b7e0221a64e0053cafdff65ccadfe1ea6edfd8bd63df969309df94d012df7b6331df6f9c24df680de5df59450fdf386ec6df0fabb5df0dc71fded25dbbdea28c4ade7205bdde5b0035dd4b190ddcc4edacdcba52d1dc1fc7f7dbfb3bb7dbe5b720dbd9d738db9f33f8db96dcc6db80674cdb51c4a3db2f6122db1ff52adadccdb3dadc096fdac54f6ada8c2005da64f417da241725da0538b1d9f4f3afd9d6f8d9d9d42a14d96e0c5bd90eca10d8f92236d8e0a06ad8610a0ad808ba4fd7c50b53d7838720d7175f2ad7143b46d6fc9fccd6aed534d68f1a73d5f34d2ed5d08560d5cedb52d5ba70c4d5b1f84bd5ad3b0ad4d46b52d449c0b8d444d495d41fba0bd415a796d4061b43d3a495b0d3913847d388eba4d347c814d32ef5e7d319d376d2c37420d26f5d60d1f66122d1b7a8b0d1839215d09707bbd022028dcfb827eacf8fd7c4cf7ef56ecf5194f1cf08f070ce896792cde5963ecddd5d37cd7f2036cd64b39ccd23fc24ccecacc1cc69f2a8cc4236abcbc060e7cbbb4f57cb9567ebcb20dd3fcb207257cae343b9ca6a5849c9de4b52c9c8c06dc9c5120ec9ac03eec9501b1ec8bbb27ec8aedd8dc891e5d6c867d95ec855cd0fc80aef34c7d4d6c3c7a1effcc72435b3c6a6b232c6849f34c63d9277c55de8c7c4edebc7c4e92070c4b2ced6c4590142c44ef67bc401bc65c3dffa1ac3c43441c35da148c34d20f4c319be2bc315bd1ec2d690c4c2c639a0c2b5e19cc271ac67c262097bc2487d4fc239e942c2002b25c1f253aac19c42e6c136f69ec10c960ec0fe3b1fc0f6b79bc0dd3466c057787fc0295639bfd0912bbfc75baebfbc2ad4bfb83386bf96e272bf8b7be6beebdd0abee25939bec5d265beacd205bea9dabebe9f64cebe970099be463c05bdde4262bdc1f63dbda04c23bd6d19c2bd63d109bd4c4adebd154eb2bcf96d41bca96a0fbc65b022bc2282bbbbd30470bb57f2dbbb518bc7bb4c1d1cbb36fda9bb2fc4cebaf02ef5bada447bba96572aba179d7cb9f75fedb9adf687b93f505fb9314a37b8c5dd5ab8a9613eb82698f9b7f33f10b7cd7e87b79cdaabb786d4d8b7528c93b6e7f342b6e29d1bb65698f2b643157eb602b61ab5c3d6b0b5858833b554a58eb5392386b536c6ecb5237d1eb50b7e71b4e4343cb3fe49fcb3af8c50b38481f0b2f2de1ab2e3fa82b2d1debcb26b6cffb25df2f9b23e07c5b23542f1b22768a6b2020a6ab1b781ceb1a08152b15375eeb14334beb10b0bb2b109fa73b0b57666b0891c11b02e8f12b01fc446affdfdc3afd9885eafb24cfeaf8906d3af7fa72daf5d981eaf3cffa5aede57bcae940f88ae577068ae4f7f68ae2df4e3ae2ccd2aadf6aba9ad919630ad8721f7ad4c8c46ad210877ad14e45eacdd2b2faca5b5c6aba92cb3ab3435c3ab22455fab205b60aafc5df3aad8b24aaad3cad3aac5e413aaad4e6faaa4280ea9d47622a9c0b6c0a8fb85c5a88b49b4a87ea1c1a85af0c3a7c7ddaaa7bb98a7a7ac707fa788b104a7646f7ba6dd8827a6dbe996a69db136a683b62fa60da83aa606ef05a587253fa57f3c85a4fe0d03a4ab8b95a44d1415a43b9a03a424a441a3df8c1ea3a74f6da39e2c21a3793bc2a368b26da3490bfca3206819a2deebfca2b40498a280b433a261e299a21c8fc0a20cd198a20bbd43a1fb4687a1e2ae53a1da6b5fa1d70e58a19409b1a17e34c9a16dd9afa13fe202a13697c1a0738c16a0207ee0a01b591c9ff061ab9f2e51b69f1f298e9ed0e64e9ecc6f839ec9201d9e49fefa9e28671f9df2ba1c9d878bfa9cbe63509c538d7e9c40246c9c13985d9c0e77bc9be84fe29bde968e9bcca62a9b57af3a9b2d17779a1d226c9a12fb5c99fd8ddd9969b3eb98db8e559859206c9858ebcd984c45b8981d4e6f97f7e54596a59e679668007996371c9696299d5095bb292d95b5602995aa0b86953441d9952accb8950b3a6794b2d118946901ca93edc10b93db943893ac7170937d827293675f0092f9784892e0b60d9252d98991f66e19919b63d1919501bd918e5eae914e2b889107775a90352aa68fb5d0238f7970b18f76ea628ef764d58edf4c668edde69d8e891eaf8e4820108de3ffc18d93c3328d1c87388d179a058cf434148c9f1f088c58520f8c4275ac8c3b79228c038de88bf878e88be6c46a8bb31bbd8baddbf98badb1c38b5bc78b8b2cfd978b0fa6148a2cda1b8a2388b38a21374189c4726589b7e32b8985ef2087ba5ab9872ed3b28721471d8712614486a0b82a869ff1178623b495860e95f6860e526d85876b198585f5088526381984ff0db484ee1b4784ae97d5844eb38c84388695841244a3837654e08350c301820b45318201d2f081f6d59881e5e7ec81dfdf8c80a14e898095630c80525bd77fd78c097f994b1e7ec0de3c7eb385817eb266187e9028997e453e887e218cd77da14e257d9aa5837cf3bba07ce805517cbb6f287c6cd44c7c58128e7c1a2f0f7bf020f47ba71a747ba2b7fc7b7d07b07b4d0c287af60da97a9fd4697a887c607a641ae379d49d3479a3f3d0798df3e67970510978deaa4378a2f877788bc53e77ffa7f577d45f7a77a04d5577780adf7763f2dd77605069775ccf587707ab1876b2594276410e77757bcac1756b253f755ea2ac7558f8a0754916d974c103f274aaa4e074a16f63745e682e7436f42e73e3986073b00cda737ad2927376cd1b7365ff91734f8a177320e76e730995d87308105b72f41b0672efe5c772d4dc24728129077255e42971bb33ff71a738c57186af207165d3f8715d6421714891c97136cc287120517170e4e98070afe4d470338443702630d17017133e6f98f2196f6b3f076f5dde406f56b29e6ea4f6766e5052f66d9dfe1d6d89938f6d7de4566d38d8dc6d2263626cb1f1886c9b7c0e6c6cd9656c1a8a896bdfbd886b91264e6b565cd26b3249a96b14d2016a93f39f6a8ea6696a5df31169fe0ac769e26864698a7ebb69832dec69040d2d68ec01966879f1516869b4d667d7ae516789e4066770d768675c6cda66e9f01466d5858666b478756678e16a664d26996640eab965ce208d651717826508a2c764d981fe6423acfe639e7bd1637421fa637338366331841d6303d64762ef952262c3d9aa619434d9618af1fe613bad0161294e7960e7ae2560e63f1560dde50e6099e3c2608ad549600fe9795ffc59145fbbdf345f94eb155f8762245f6363fc5f4138bc5e5113935e3445ec5dd4d5125d8532945d527bac5cc814f15c94ecab5c8a1e535c3b87195bfaccfe5be3baa85bb79bdc5baf1ce55b670e245ae026d05a61e1085a5dae945a41a2f95a10f12959d6c74059cbff245906196958feb7f658f493a458922b6057fa7bce57bf951b5752cbfe5714038b56f7619156e6e54d56b17c04566e8799564675235638480956194f4a55e741bb55c9f78f5599d3fd559119085581f630554fc7865543103b54fb0edc54eae34c547e71d75427f9fa5408656b53f78a83538389fc535bc35b532412af52d8f2b452baa19652a64cad5298a81752988123526579f552520b605209c69551f8492851f4014651909fe0514882b6510b895750a6b9df50a4bf8e50965a3d5084554f504160e45031c2ef5006f1cc4ffd6dfb4fba79904f63f2534f56fda54f4e86664f34549d4edd0aff4ed607824ebda8a64ea59f7f4db748fe4d3334214d2cb6be4c3853404bb16bec4ba077f64b966f1a4b776e214b04b33a4aedee744aca12574a0e558e48ea23f448dcc74b48db536448ce2b4448b2564b48879127488505ba4852f79e483af41747cd208e47765db74771adb4476c09e446c4645e46958c464652902a451baf11451795ae44917c98447c7d494446fb51442907674410697a437c3f3743784f7e42f1682a42cb80be42b427604294fe71425e498041d0ed1c41c19fc6419ff9d941979b5b411912854059f366403ac8133ff773833fac844d3f991c0c3ef1e1aa3eee885c3edaa0483e72079f3e67a1083e58e7c13e236bc73e1ec66c3de078ed3ddccb053dd565a33d27e1e13cdc1f423cc441753c9e5a093c3d5a213c1772b53bc7d93a3bb8b1b63ba5f3223b4c125a3b37d5383afc15ef3ae8a9ab3aa03a9a3a617ece3a4fd6fe3a2b43aa39eabb8c39e95baa39d9216939b6d4a43989dcf239897360395936e7391bee8b388acdfb3842aee1380066de37e7545737ccba1137afa4503728bcfc36fd748136ee4c59367bf5ff367b8c38365b7d623638c6d235cdfe99358cea63355b8ccd353e3b2a350aae8334a2801b3483c72f347fbe0334320cbb3422b04933dd3a5033af159733a2997c339bc8f53310753d3301cfa332f1af4b329e5d543274b9383215882c319582dd318ea0d830d04dcc30c125a43096b1513093530230496678303a3e502ff69cb42fa5a1c02f9e741b2f8548572f0031282ec0855f2eb57c6e2e36c4312e146ba72ddeea932dc7f4352d792e512d6ea2402d57b73f2cf9ef832ce7baec2cbc43002cb63ae02c48bc4c2c2055442b98b7322b83b2f02b5153bd2b4a9b652b076dfe2ad5a4752abbb0382aba9ac32a92770e2a7a128b2a31085f29da0af0298c3590295d817929541faf2941414128d69a2528b419a9289f644a288bca5a288a208f27c9f97c278ba8aa274c079c27472fd027469e36273ea33e26ccc8ce26c94bbb26c5204826a43e852645e17a2630d3a125fa65262589f8892562e5fd255723f524fe724c24e7e1b724b237142497b0a02401039223d026f623b3629323305ac42309444722fd155722a9737022646c1d223b00d822228c1c21fbfce621d580b821a3ca13218c053d217710bd21758fc32163c3962146ed1a20e27a7c20d79aa1205b93282023a74120153db21fb592561f6ea55b1f35bf481f293ef81f137a551efdf67d1eaed7f41ea18cc41e861ee21dfc35dd1de598d91de513751da265131d3c5bab1cced3c21cbd3e121c1df8cd1bced6311bc403c91baf993b1b64fb8e1b47eedd1b2473561b0270f11a90e8df1a2227ef19d82d8118d0cfc818d0547d189a8fcb18954f341849e8741844e55717e7e3f8176600ab16abb1611690175d1609300915fef48e15c2736a15afd66a15056054149290c2147d02ef145dc35e1421a31b13d619d913763d3f13241f7813098f8412a2b0631205535c11f734c410f7d18610e327d9109fccbe10726c75106519a5105a8a0110212e3b0fd6b0d40fba3a850f3951aa0f1bb6ae0f02f57c0ee330a90eb0daf50ea696a80e947ef50e6608e10e3ba96e0de4505a0dc55f0d0dba03a40d9dc3e90d49168a0d2eea3d0d189abe0cee37110ce9fd020cc22f360c996f3a0c40bd910c16059c0bc83d600bacd1bc0b3d89db0b3b49aa0b269d580b212d7d0b0a0ca40aefb1f60ab1916d0a40c8980a3c9a7d0a20dd0909ff7cec09e37a0309d5229109694e28092c86ec088d7804086b0375072c1f15072612d30705f59b069f94920683a8d2061dad4a060ffbb8058a89aa04d781b004948d4504807aa4047dc9ad04728f4f045bb4fd04576e30042d3a92042b4d6604192d1c0405cfb303b71eb40351c6d1034d112e0306195602ff603702e3f4cc0299af7a02878907027878e30276a8f1026ddb020263166a01f05cb101d2e4f80159a186014a2d8901498ee201082e8400fa4368009e46ac008b7fa1003316cb002dda0f
  | 8 => 0xfc2fe6befbaf085cfaa59378f1176dd1e7346407e5430eb7e5237a28dfd8bd63ded25dbbda0538b1d96e0c5bcbbb4f57bfd0912bbc2282bbbb4c1d1cb02e8f12ae577068ab22455faaad4e6fa6dd8827a424a441a32068199e49fefa9bcca62a9b57af3a953441d985876b1984ff0db47d9aa58373b00cda72efe5c77120517170afe4d46cb1f1886c9b7c0e6c6cd96566e9f01466d585865ae026d059d6c74054fb0edc52520b604ffd6dfb4fba79904edd0aff4bb16bec42f1682a411912853e67a1083cc441753c3d5a213c1772b53728bcfc3483c72f339bc8f5318ea0d830496678303a3e502ce7baec26c520482645e17a22a9737022228c1c1eaed7f41b47eedd1849e874160930090cc22f36027878e3
  | 9 => 0x3c3d5a21
  | _ => 0
def PT_I : ℕ → ℕ
  | 4 => 0x11a34100004931300017a33400002a33200010a3130002a633200000933100018931400010b3240001173020001cb3130000513310002133310000453130000173210000e230400032d3200001ab3010000d431300033c30300021f33000023c3300000553130000513120001ab3140000493120000e732300000431200030a3400000823130000fa3320000a434200006433100012531200011a3120000373010001e630300003733100000f32100024f33000004531200012d33200004e31200003d32100024d3130001893210000b33120001203030000d83200000093120000643410000cb3300002133100000a53130002c3330000065331000081330
  | 5 => 0xeb31600060733000011d3300000e53150000a93310000e33310000a434100009d3230003ae33200035c32400053434100008d3410003553310000863410003533310000c93240000c832500034d33100007d3430000c5325000282b0300007a3410000c83120000c33320001a13030003443230001a03040000083320001bdb0300044a3410001933320000ad31200032f31500005a34100045d31500009e32100009931600033d36200009431300009233500004734300008e33100008232500044633100074432100007931400003234300016720300029720600006a31600021e34000014433000002b3510000623160001b73310008052320003713140001323140003b032400002533200057d3300003003230002fe31400049435100005133200021f61000004a3250002f93120002f833500000d3410002c331400004231200014132100025131500010f7100002a933100003e325000704313000393325000125301000039315000034313000190323000072b130002e531300018a3320000fb3300003043040002d23250000253250000223250002ce31500002033500001f3340002cc3230006e533200001e33100000934100053d22300017533000043b3040001c231400001534100001333200000d31300029720400009231300005f3410000023120002d33010002a73310003d532300054e3300000ba3150002923020002ea3020002993120001a83040000713050002963140001a53040003ce33400025b30400028e323000152b3000003f3420002843340002803230007863040008873400002383130000be3130002723030002763210006d435000016a3320003aa3210003a832100007130600026232400025e32300004e31200016e3300007e83510004e33410004e332100024d3250002443150002423140000d430400003233000037f3350006a236000001930300037933500003232100007d3210001c43400002333140000d43050002ab31300036c3350007093050003812510004ca33200022831500001a31200041c30400053232100021b31200021a31400021731400067fb0100003b3010003947230002133130001893120000952010001453300002603320001f133100019fb1300033131400032f3120001953120001ee3250001ea3610007e53360001e231500015c3030001de3150000923230001da3150001d83150000333020001103210001d332400035d3430001d13140005d1304000040a520004d42140001c531300014f34100010f6140000623210003b43410001bb3140002753120003593320005223320001b03250001ae3350001543310006eb3500000dfb310001ad31600021fb32000195341000168330000512312000096a4000022f3030000093120007833310000743140000af3410002ea32400019d3230006823030004a72150005973040002df3410001993130002e7331000193326000072a400002e23140004f733200019131200016835000010b3030000473030001cf3430004eb3310005993140006803400002ab34100023632400054e3050003783150002c13240003eb341000282b1300015e2200001972320001783140000fc3300001743150003023030001613310000762250001603240001a833000015d3240002a231300056a31300076e32400029931400019f62000064631200015431400012c32100019632000003331200003f32500068d2200000e834100014a32400057933000020c3310003593420001f033100014131600013e32400074c33400027832400018033200054c34000000e3320003b13620001193320001243340001213250002ca32400011b3230002623230006532200003c53410003c532100007430200017933200010b31300006b3040005372040001063140001033120002443140002413340002a63510001613300000f223200048e7200007023260006913300000f33120000eb3150004e7314000087361000152b320000183120002463500001292210000e43150003a93140000e333400018d3040003b43130001bda420000dc3350002463400000da31500021b3150006a73230002193130006a33130000d33150002c034000042f33200057d3400000cb31300041f3130000923140002063120000b83300002c13410006ce3300000093150000bd32500010e3130000b43150000b33230001f13350001623200000b03240001eb3350000ad3150001e83230000413600000a93160006ad3260000a531500035b3310000a23340004bb3120001de3140001d9314000092334000072b1200008e33500008d3150001527130000823240003ee31400017a3320000b12320003ba3040000793130006553410003aa34100006f31400006a3130002aa31600006932500005f3610006463510000d233200057935000064434100024633000014c30400031233100005a3160001ae33100049934100026d3410001ad31300004130300011834200004231500038033100014233200003e32400003a3120003093140001933250005713120003063320000313210001903350001323130006da3150002fb3210002533040001893140003e07210000f534100002232400049b33100007c33200023234100001f33100007532100001b32500011133100043e3140000173140001453400000b9720000015346000096b3200029d3400002bb36200000f3240002533210004eb31500000a31400017bb040000333430000073120002c331500008b34000019f72300015d3230001583130002e434100003432100068931500075f33200014e3210001702120003423410005be3410001413150005f933500018933100040934100023e3620005b63320003c53510000dfa4200039b7320003f736100044921400012b3130006013140003ec3600002c030300035b31200011b3250001ea3310004e53050005d63410001123140005082210004a72140003453120001113410007d23500003fc34200034231500010b31400055a35100005a3210003ee33200033832100010631300016e3200001033140000fe3240007c63310001ff2300006b53410001bdb020001702020000967030000173210001143500003c13210000e13210000dc3310000da3140002bf3320001f733200007270100011433000010f7130004f63420000cb31500021136200008a2320002203050005b63300002373210006853410000163240001753040000bd32400066532100015832100025e3200006a031500033d32400015336200056d3250002953420000873320007ee3300005273410000a93150004df3040000a431300010fb0300001930400009c3210005233410003a52050002573410003753610004c32320001273010000d7331000040b1200007d33100007a3150004ca3140000713400003fe35200007533100049132000007331400036633000026133100026034200005a31500026e31200012731400011d340000040b3200013524300026b3150003453310001503020000473350007a73310004c035100004533500048a23200032130200021231400069130400046d3200000343150004583200000323310002353310004313420004fc31600002b31300032533100006c34100079831500002532400002432100045f3420005333300000f531500032234200001b32400052e3300004c03140004be3310004ad3410000173130001fe24300031b31400077221200000f3210005783500001f03410004d73120006773400001653200000ca3400004a035200008b3500002f236000010fb510001e83530004a53140000ed203000267350000084b3000017231000030b3410000fd3620001193020004ab3310000363200004b13210005b1313000164332000822303000096b310002dc34200035e3030001bf3430004a03260000fc34000053e3150000ba31600049831500045b34100007622600045632300034830100019b3400000673400000f530100021c3500003e73610001103620002d63420001a532100047a31300006331400007622000043f35100014430400003336200057e31300070d3120004353410002a334200018f3410002d33510002be30100012c34100031b31300069b36100000d31200041a3410000b9b0100011132100008836200010c33100018d30500017934200064f30400017c32100026b36100064a3040002793410000f732100031234100026f33100053c3410005523140005d03140001b9b030003a931300017c34200003f302000173325000484224000552315000119342000084b3100042431300010fb040003083150007f63350001d036000005f31500041a3150004183360000183140003883410002583400002363620003ba3030004023240003783610002de3420000923150003d03320001253310003fb3150001cf3120001363150002393200003c934300025b3500002203400001ef3430006cf32100035436000015f3210003df3250001253300005b134100011430400012d70200030b3510003d032400010d32600007d33000001432100034b2310001dd3200006b13510003c933500043f3120003f33400001943050001fc2050000902140000e030500026e3140000463320002893250006303120006243140000be3120002533600000cc34100046031400057e3410002ca32500002f3310004043140001273150001f23500001b533100010c3120006153350006103350001c935200023e34200023831400042d32100035334300035034100011a7300003b534100002b3120005393510000902320001953150004043150004b532100007730400008631300017336200054a23000026734000005c31200006432100032731300034c3410000cc3210002dc3130002473050002972030005cb33200007735000035533500072232100004b34200067f7300005c23120005bc3350000643420003443240005b93130004c23320005b43350001b534100016333200014936100067fb0400003832300013a36200002b3530001363610001683400005963130000383420003213260001ea3150002233120001dc3600002cf3030003be3150003173350000093420001b97200002872040001672040003073160000163250001fc22100000130300010d31200026b3410003003240005703210002ff3130002fe3130001303510000d931200048022100026d3320002723040002b434000010432100056431500036436100019b3300004943410001e83200002b03420003023040000f33320002e531400024c3030003b533200023b3320005473150003fd3320002423130002413210002ce3120001133120002e622100053832100013ca510000433600000d832400009d3030002972210002b93160002b63160000b73040001013210002b03250001c93420002ad31500061b3210000bf33200074bb030006a93500002633420001923510004862320003743400002a032300029b3130002693420007792020002993130001333610006053210001972120000e731200020d2400000333250002b93210003143200001fa3030004f83130002853310000e83310005a434100063a3340002803240001503250005433320001723500002483310004c03210002433210004e831300009d32100035f33200023f34100006e32100010e3210000413130002df31500025f32500000832100025631400025132500003c3620000f83120000fd34200030232100024b33500020933000003634000023233100027733100034c3120004bc32600023d33400016334200002f3210005e83240002343350001f13430002df3160000163620000d83230001163500003bc35000001e3120001453500000523010001b03200001da3410001d93310000ed2040001303410001863410000633120000443010001d13310000293320005bc33400020431400038f33200001932100020d2210000952020004a83320004753150001613210002a63140001be3410001f631200015b3400001b73410001ee32600046a31200009832400000e3310004943230000d931500014536000045d3160001e03150000fd32500028032000014f33100042d3040000da3010001d83160001a134100013036100013a3420003ce30400014533100006130100019934100044231200046f3320001863310001273610000cd3120001be31600010034100048b3210001b73160004333240003c43410001c73040000dfb320001ab33500006432000010fa210000b9b030003c734100022036000008472300019d3240002a633100012a3240000f53610000dfb3000008631200003f32600002d3420001bdb010000353210001b82120002633030003e533100007622100037433000013e3320000f730400017731400013c71300017431600043d3120002b633100016e33500054434100000030100043b3500003e13240000103210000fb3240001183320000720000001583150002a935100009931200056333200035332100068230400055e2100001123310000ea36200014a3250000e030400019f7210006973410001cc3500002a822100045a3250000fe33200012b3140002cf34000003b33000008a3020003eb3510000293420000fb31200039f3120000e532100020c3410002a73150001ee3320000da3210000583400002783140000cb3210004603130000b83400002ec3410000c83420002963040000af31300015b30300037f3360000f43250000743310000f131200037a312000379336000377312
  | 6 => 0x5ea140001ffb5100032e3400001d53600001c933400045930400015836100004b73000017c7050000ca3050000ab30500005d34300014420700005c30500011f33200006b3160002e3202000157b5100005333100015d22100033cb2100005230400009034100005134300004a34000015635000004bb620001ada500000673160002d937000004e33100008c2030000a92030000673010000653160000e730100036c20300006332700018833200039a73000028833000009b31400004533100014520700019b304000011331000232304000100b210000883030002993500000413320001653500000053510000353310001df3320000ab3060002d72300001b1332000131203000176321000141b1400005833600005c34000002e33100015637000005331500013db5100043c20400037f36000005133600015f3600003d035000022832100004e31500029230100004733500033730400022230400020c3040000293410001b93500000433130001543400001c42120003ba306000049b300000ec32300024133500032a33100019c3310000ca34000023e335000038336000021351000337350000415340000181204000020341000207a5100023831500018822100041d30500001e2030001923250003717300001a037100001634100002e3150000fe340000015341000002221000012341000119a200001b321200031f33200032331400018a336000119a210000d772100031c33100000c33100042c3600001093600001873360001a03320000c2750000246350000119b1300006832500024c7340000293130003a032100024b73400017f3140002c03060000c7b400000023410003a2341000110b430001ddf030000a83500002783040002d82040000b630500032335100022120300046536000001534000004e2250002f02040000213170000b630600027320300002031600001e33700001d3160001663300000c9e130000193160003f730600024073400022926000001631600016b315000248341000147302000015316000101b150001673700000202120001563400000113250004582300000153010002783050000c2b0300000c31500000b34600005837000038837100020f3350002652040000fbb5300003f7300000083250000877050001e136000022f3420001ffb4100004e2240000033160000023160000003160003d435000047e33000000230100038130500006822100016837200026bb040000a63200000ab33100026520300015b31500042f36000025d2040001fa3130002843160003f63400001543210000d23500000dc3610000a572400025d2210000333150001247130001f23450000e0b6400014734000013234000006f2100003255000000c9e510000362060001983030003783400003257200003c03040002a23310000673310003c13050003e6b040000ac3050000c9f0300009033200017cb530002c62050001493150003593050000d1b210001473120001553060000243700003cf734000177b130000a5a200001e332100013236000002f205000174b510000fb72000015631300019e3020001423350001413140001663600003c97240001403130003d03400002f334000013f31600048234000004a33000032e3060001db3340000c2b540001da34600047f34000023f3050003c47320000b73710002b52210001bdb030001282020001c821400004421000003530500013331300007c7140000c26140000f62300000db37000024f3040001303150000e13500000433020002b33410002d82050000ad22500001631200041535000045a340000030a160001283130001273130003403410002243010000473210001583320000b932100015631200012431400012333600033b31500033db500002812700000a5b430001ae320000157b540001e43600003ba30500017330400009031500011e3130000e235000014335000042435000011c31500003333200016c3410001f82310000e83500000ff3300001e820300002b20300011931300002b2050001173140002762060001163130001282430000473040000c734000014161400027f350000349a6100032b3400002a03410001b5321000329350000059b0200010c31500029e35100007731300008e2260001d5370000108331000059723000018301000141714000017210000245350000325f2000003a23000038630500010631200010531500017ca21000141b130000af230000087b510000583130001023150000113010001aa3240000753020003b22200002bbb0400029e3400001d92120000ff3120000fc3160001a73140001b53500002b32300000c9f5000033a36000006e3600000f731500035f205000108240000022350000079b410003e72300001452040000f43140000f33140000e1320000340351000078b230000ad2270001072210000273040000f231500015f3700000ef31600003eb0400030a350000141a610000463600001ca315000325e200000ed31600031235000028734100001e2120003ba34000004820200019933500007c62000007c6240002823210000072120001953250000ea3120000e931600018330200019232400042434000024a206000124b130003b37300000b43700000e33320000002220000e233500019f35000010c2430002e420500018a3350002a231200011971300018733500019f3400003a07300002ef3710000a5a600000da314000088350000207b620001833240000d93150000d831500017e3140000d631600003eb050002a9730000062b5100008a2060000573050000c9e420003e12050003f63300000d13210000642300000fe3210000fe3600000c9e320000497200000ed221000277306000124a610000cf33400021531300010bb1300005eb530000cd3140001733460003867050003323700001433400001723350002533510000cb31400013033000031b7140000c773000007a3500000e0a0100012d33000016d335000379230000022321000101b140000c33150000ed243000166314000100b51000091370000056b640000633040000c03150000eb2210000f835000004c2050000b52120003f130500000c3240001643240000ba3350003ea3050001042120000b93160000b631500004bb540002ce3120001623150000b53360000b43350001a723000000032100027a30400027f3210001382200000566140004582040002f23400002583050003cae100001cd2120002762040003447240000ad31600018072300003fb010001bb2210000ab316000240a010000122200000a93130000a831300003cb540000d73210000c9e0100017772300000b20500033d3500000f8340000174731000059a0100019f3300000a43250001d43720000b83050000a5a2100006e3700000213430000a13150002c03400000dc3320000e0b610001e435000009d3140001912310002c534000009c335000180760000350b150000aa361000325f400000c9e1200046a3500000473500000913030000953350000943250000d7b410002463400003ba3070000933350001943300000d172100024334100005122100018a3030000aa3320002443050001b6205000344b4300009f30100008e3170000ce30200008b3130001a33020003772400001f532100002a3600001413130000c7b4200037324000008431200015c20400017823100033db5400029937000038cb6000007c6100000c52020002212050003023060000ce3040000ec3400000813150000c2b5300000720200020f2040002c234000004820300024633000019935000035a35000020b2040001ee23000007f31500008d3620000ff34000015773400008b3120000b733200029d3040001c2b040002963320001e731200008936100005572100000db420001c331600016634000002f2300000273500002f330600007633400000b2210001303140003a574000008933200022830500007531300012a3140003462050002052200001da32100018a3050000427140000973320001d83210000b830400018730500012431300016831200012333500023533000015636000024f3700002fcb0300033d730000100a0100006c31600022836000003fb040002d934000024f3500003f132100037534000036c20400005232000011a3350001812050000753120002103410000583050000c77140002883500000c9f130003a634000006731500001530600037534300007136000019e3720000463400000597140003a334000006531500043d30400030d35000038670400018a3210000b072000004974000024d732000075343000061315000430b2100024a2300000713210002c934000013d730000104204000108335000100b4100007ca6200023f30600027737000027d33200005c3150000b0320000351304000087b53000167330000059a020002bb73000036f7020002e27350000573300001343410000d173000014f3700001442040003b82030002c62040000fc3130001247230002077210000497300000ff3500000012010002803420000f73140003753350000b837000018a3400000c91030002d7204000079b4300003070600027a321000377221000062703000187340000078b2100029934000004733100028c3700000c9f420000453160000bf2060000433150000c7b020000ed31300017e2210002302700001433600000877030000693310000ec33500025f3700001ae3310000e0b510000ea3150000ab3300000e931500035f20400003833500048930400010b7230001c2b020002d930600000720300000d7040000333260002c536000004130100017330500008f34200007730200030334000002c3160000ce35000007023200010173400035031500025633100031c33000010073100005d3310001d33320000d831400017c7030003302170000c62210000f9723000062b53000027321000100a610002ca3520001622210001cf3310000c521200036620400041334000030720300005eb520001612210001b72700002ef3410002c5350000154305000030a1300013db500000583120000cf2320000b432100031234000042437000001931500028c3400000c3314000319340000056b63000248332000055b210000153150002bbb020000123160001c03430000113240000523050002a47310000c271000002d3010000b0b200000c950300000c31400000b3410001343510000b93150000b63140000e07310000b53350000083240000122210000da3300000596240000952210000033130000b5203000042b140000ab3400000a22120000003150001b53410000693420002833520002cfb050000ac31500002d3320000ab3150002553600000a831200003cb5300043073000002a312000194340000344b520001e434000014f3600003a5b0300039ca210002bd34000033cb040000a43240001a83400003222210002283300002313050002d3305000030b630000a131400008e22500031933600001b2020003163250002f92170002a4b1500023934100031433600011324300009a3120001a33120000c27130000983140000583020000963140001dd5010000953310002bc22100030d3250001dd72100017f3040002a1b42000387350000030a1500000530100042f3500001a83500002ed32300002c24300026123000008e3160000ca3600003b234100024cb60000304326000049b600000cd23000006e3500000596230001807200000b07230001963410000c910000028c3060002a87060000a934000012e30300003d3300000a834000022434100000533200046f20400028031200031e20500019b3020000ec30500027c3410000c950200007f31400007e31500007d3150002f33210002dd32100011f31600000db41000381321000033316000059a5200017624300033d7400003cae5100014520600030b72100004733000022d21400016c35100009b7340001442050002ed3350001bb23000002d35100032830600007531600000e2210002c63430001743310001d53500002a4b2100040a3300002803520002463600003497300003dd32100009f31500026bb030001eb37000006c3150002943520000a023200009b76100007c6230002bc3430000213210002dd3140000c2b040000c95000000353040002b23500000ef3720002ce3400001ea3150002b63400001ad73200026c3520003023400000223400002d331500043d37000007c7230002f33050003b533000002732000017a2040002b23310001312040002ce33100044b30400007c1020000aa3710002c633600013820400005c3120003e9f1300023130300038c72000015a3430003b222600037f3400001113300002ac3510002aa3320002c23310001ddf210002c03360003f434000000534100015834200024d731000156342000349b040002212040000ad22600024a27000003620300005532100013120500030ba020000fe3500002bc33500007e2430001493520000533140000513350001e034200004e314000259b2400004a33100036c2050003e9f5100002733000042f3700001f43400001583410003462040003a5b410000453150000733140002b231500008d3720000ad2200000c9f3200004231400029d33100008b37200022521000008937100023c7310001cb3520000af22100029834100041e3050001dde210003caf2100021430400046f20500014b30600007e3210000353020002ac3140002aa3250000353120002943310000c2b610000ab30700047a30500024db140000333250001c230400008e22700013f3120003f130400002e31400013035000008a2050004153300003ea30400020c30500013b3500002a43150000ff320000174b310001113700000ce33100022d360000249b150000567130000557310000612200001d436200030933100008430500011332100002931500038cb6500029d31500002a3050000753720002c424000005d3210001ae32100007137000028335100001823100023cb1600029831600009c312000317b2100028034100001e2020002243510000427340003cae2100002131600003f7340001d53400002943150000203150000f134000009f37100003e734000382b2400001a3320000193140001f930500003c72300027a3230000163150001ea3140001a2203000015312000380b530000123150002c037000034623000013da610002453400000307230001d02030000093320000852040000c77400002077240001953710001b620400004131500000832100009bb610002883130001292040000a57030000043250000f137000003e72000000231500004e23200023f3700001e23420002843260002833160000903170002803150003f430500002f204000118326000153360000180b0300035135000026832100006e340000325e130001033420000932210000e334100038734000027a335000100331000141a510000fe34100007cb620000fc353000272325000380750000030b0200025473000025434000026f3460000fa33100006524300020634100029834200015334000046f207000207b410001ddf4100026c3150000733710001793050000642200002060000000fc3520000243600003053410000fa33000019e3120002943240000d7b4000022924000000630400024d3310000e433200042436000031420500019c3300000e23210000ee31200033d7500000e132100047d360000056a010001ae30400025a3360000dc34200003e7300001c331500000f2300001417030000072130002d72050000bf204000325e510001452050003a63350003a5b02000011330000207a520002093500000d434100014e31300005d3720000c9f5100047d3400000e13520001b53600003e67300001e33500000dd20400024d61400026bb520000b07400000dc3410001f53400001e03520001d432500015f350000237217000441350000056b2100024d3140000c53420003d33500000d43260001f73500001ad3010001dde530000b03400004433250001bdb210002253500001263400003ef3210001c2704000030a1200022335000019e35200019b3050002d82070002453150001b87310000413710000ec3030002a47150000b73420003072040002293430000b0b3000018a370000100b3100046f2060001553700003d334000041e34000018737000023f33600014730500016432000009b73100027920300023c31600014f3050000523210001adb600001da3400000283400002ff3620000ec3060000b73410001adb41000049b4100021b33100021a3420003932320000a63210002c03230000c91020001e53520003a332100021d3320003813350000f723100022f3350000433430002a23500000c9f410001343320000f32210002762300001bdb1400000b2030002a5a610004823500002f921500009a3420001b8b150000dd2050000c9f4300047f350000430b0500022933100009534100005c30200024db310000c9405000058306000256350000384252000127343000349b050000933410001a03410000173210002233250001683300002762050001fe35100013b3400003177300001093500000032210000c9101000325f210002a5b6100009b31500021c31300016635000021b31600005c30600021a3250001183720001ad0000001dd4040000b0b400002753130003072050003c73050001323500002563400000c940200007c7240001cb3030000213250002a87030001673050000bf2030002d63620000812310001c2b03000254b4000014f3040001dd40200026f20300014e370000206b410003052270001fe3160002c93720001fd32700026520500017772100024a20400035f20600024f3600002c536200011c36200033cb030001f931600023c7210001b43410000022310003692210001bdb61000325e210001f734500041b321000288340000382b230000073130000f43210000c9e430002302040001473060000382060001493420001ac3120000153050000c97020000dd20300006c2310001d13310001e93250004893500002302300003e032500002733100006b2210000122240001dde4200000e20300004a3500001ddf5300036fb1200032e316000060331000177b140000db313000254b6000003eb060001e23160002843320001cb34100006832600004e20200019c32100019d2040003abb030001e03150002443120000fa35000033a2420000673260001c82170002a5b6000006422100032e30500020672100008b3620001953410001ca33200005eb600001442060000893510002783300001e135000019f3600000583420000d437200019932100034862000018431200024d7140003ab740000030a140002093040001dd4030002a8b6400013034000003d3500003052200002302060001dde4100015235000001d20600012d3400002983250001d13150001912150001f934000047a3700000ce31200003e7100000463120001ddf130000573270000ca3210001ac3520000b0b500001cb3130002323050000ef3120000433250002e42040000c9f0200037e20300031e2030002a17040001b03210003a5b400000567150001ddf54000110b410000dc35100010934000023c7160001ac35100008d3250000c910400023020500008b3250002fe3130002673300000713500001523400001c33260001782140001411010000433120002c23500000e23400000bb3250001bd3140001263500004712300001ba3140001653400003a570300011f3150001a13410001dd105000317b050000ac3320003a633100019435000019e3510002b63500003922210003e9e100000bf20500027033100020673100019b33100019934300018120300009bb1400046a34000019e34300007c7130001ada610000c950100009131300009b3610001ac3140000c332300012c3500000b736100000324300007532600009b71500000831000048724000002f20600001c33100004821200004a32100029d3300000713040000173410000c9e410001a632600001534200046a37000024db510003d33600000ef3520001843410002c03050000591020001a131500029d3050002ec31200016d2300002dc32400001223000048530600011072400019934000047a3040003cfb4000019e3130001f733000013120600019c33500023f31300026bb0100019b31200048936000038832400012c34000026f22100010b72100019933100035f2300001763410000c9e540000c950500008332100017133100007731200027e2200000c9504000101731000151230000012223000083340000172330000100735000348a510000042010001dde510000793210000012210001883250000d422100041e3060000fb7250000f9721000164332000119b1400015c2030001843150000cd3230000f572100017f31500020933000024e3400000b8306000141b61000325f130000223130004153700000362040002a5a2100033ca510001533500003f430600008f301000259b210001ad7040001e43300000597030000797030000a571300017631500047d3050001ddf4200033232100015a34100008621000017131500046731500032830500036731400006837200027e22600015d2050003772600000b073000016b3160000673720000f13600000bb32400037326000016731600002b2040000fc36200041536000008030100042c3400004133500000c53010000e073600014337000048530400002a3400000c2b500000ef3260002f62050001f43500000fbb540000f9b140002e0b630001643250000b03300000173400000be2100001b87300000843020000f5b1400001b2060000d77340002c323100002b20100017b20400011834200016031400011c30300024a2050001db2120001cf3300000d173200021c20300015b31600005731200020c3060002d820600015a315000240b610003a53400001f93210000f2340000458205000110341000119b6100023cb1500007336100020674100002f2700002223130002372140000797210000612260001953150003677340000e0b65000178215000058340000017320000290316000325e100000483130001553050000e233000013c31300014a3260001ddf430000d7b420001bd71400003f3210000973010002f72200001382030000c321300005d3020000d1b2400003b33200039335000043c20500014731600028e22100003337100022d2320000a83200000ec37000009b714000049b4000046ca520001292070001423360000903160000c7b430002f62040000593120001107310000aa341000059a620000f57200000f135000007a21000005d3620003487230000223030000402050000e133000020e35100011a3430000b73510000b63040002453300001197030000292210002a8b630001183410001e82040000243400000a5b610001133310001bda630001dd40100033c7230001c53300002703260001333150000b0a600001adb610003553300000ee3250000d335100026c31400003d21000019c3500001023420001093700000597240003aa3320001273140001dc2210002372160000413610001ffb53000087b4100010f2400000893410000a5b4100027c3320000c733000006432300011f3260000e132400037f37000011e31400009823000004b714000142221000180b040000262250001c33320000852050000c9e520001dde0100029936000011a33600008e2200003267230001e134000000c3250000f932100011931400036435000011831600007cb12000116314000079b2100006830100011331600003f72100018a32300023232100026520600020e75100018731300029521200025432000027f3310001bd7210000ee3410000c9f520002663620000ec3430000e33510003a4b300003103420001ddf2000039f2040000ef3430000c940300000a3300000c94040001082210001df3610000753520002e93140002533320001023130001e82210001c020300004d30100022b2030002e63250000ee3020000ff3130002093600000c23500000d23040000573060002a2340000079b420000413410000f4315000007323000138205000078b240001dd10000003b30100006270500009b33100003d3400000f23160000353300002412210000ef3130001712120000ee3130000463700002fd2300001ce3620001f734000013a2030000ec33600011f34100007970400024133600032834000003620500023e33600027f3400001ddf500000883400003b3b600000c2b620001c82150000e233100008f35200011d230000485305000056716000381304000129206000008340000349a310003a53030000bd3320000bc3310002e97340000e7212000045220000317b040000bb3310000da3150001adb2100007ca5200006122100004b73500005d32500022533000006d203000059b6200007a34000004972400042c350000062b5400023b2120002233400001183250000af34100001f21000023f3120000427310001637300000ae34100003fb21000348b620000ac3410000cf3350000452430000f9b210000cd3150000ab34100004934000021a2210001f62210000142100000cb31500003c72500007632100038d20200039330400024970300035133100021e33200002c22000033a370000059b12000167321000056b6500021c31500033cb620001adb01000030726000055b2400000730100009c34000003231200001b3010000bc31400035930400027a30500001a3010001b534000000f34000024cb640000bb31500009a34100034832100009833100024bb240000ba3360002c034100009633100020f33600008f3320002f233000004bb510000683420001a52210000953430001c623000009f3320000b4336000049b4300002a3020000493300000a031300006734200013db2100000a2100001b62030000af3160003a63500000693520003c7304000042b1500017f3300000ae3160002d021200008e3510003a335000003fb0200000430100033c32100008e2210001c821600006123000003f0000004413400000a9315000133221000240b6400027030400003e00000021521200003c00000047a3600000e13040000843310001f937000009bb310001fa3140001f93150001b934000023534000004635000039b340000030b6500046a3600001ada3100001b2120003993410003cc3400002762700000300000000c7b3000025234100007f33100007e34100007d34100029031500031e20400009a3150002a473000009831500020c37000018a3060000d3314000187306000119714000056a0500004bb5000007ca610001bd3210000903270003193210003643040001183310001bd71300015f34000016730400032333200008520300021c21200000a35000017cb5400007535100037535000015436000042f3400001ae3500001553400001e231500039b350000174b540001e13700001e03130000733320000dd20600043d3500000ec32100037f35000006c34100003822100015c20500023f34000019c3400002ce35000007e31300030c33200003334100007d3160001dde2000027831400000db430000673410002f237000005236000024334000015333000000d00000000a340000008350000270325000163b2400035f27000029172300017f305000430b0400007633500008430400043d3600001292050003583120000243050001323700001b7230000348b21
  | 7 => 0x2960400002170400001fb50000028a61000029606000034b40000001604000013e04000005621000002316000007605000019a20000025605000013f13000028b04000011a3000002a314000013f64000012f4100002f370000022b5300001bb20000021b4200000cb70000039500000042350000005705000001b72000013e13000039720000012e4100000fa70000010724000016f03000028750000003730000001a05000020a7200000572700000da21000016b1300003ab50000020b5300001fb6400000060500003a33000001d31400000260400000d60700001d70500000d621000013e60000007a7000002a73400002971300002710200000e704000014b25000030a2000001771400002ca2000000260500000860700003ab60000008621000013b1400000970600001b703000012b42000011b6500002a77000001a70700003aa50000005a07000016e13000016f0400000960400001770500002872300002ca60000021103000010b51000016f42000016f13000039f2000003c70300003d305000033500000019b7000000f360000014a6000001eb5200002bb5000004360400000871400000fb6400001db13000017606000016f6000000eb1400003cb6000000fa50000017315000013e1400003b33000000ca5000003ab30000025606000016e61000034b70000039e20000013f2000000db64000007b30000007714000013f1400000510000000e62400002ea3000000670300000cb5000000bb6400001b70500002b10000001cb0300001da60000008703000010100000013713000002716000003b21000035b20000019b40000029221000035a2000000f76000003032100002710100000eb7000002672300001bb5300000ab53000042b50000032b10000016e52000036603000013e61000016e3200002573400000d60600001d620000012e64000013e2000002472300001ab7400003570300003d705000013e24000019b63000007a3000001631300000a60300003070500003a350000018b6300003f10000001b60400002d22100000170300002ab7000003cb70000017715000009b64000023720000022723000021712000017b14000008b6500002110100002eb6000001e103000013e5300000d60400000260300000b603000013e4300003a34000003db0600000c60300000060400004273000001331400003c34000003bb3000003ea30000007b25000040740000040350000006b54000035b70000017a21000025a70000039f5000002072300001f734000028b7200000910000001a60700003770400000572600002962100002fb60000019a3000002b331000005204000005b75000043a03000043605000016713000028b70000016b1200002cb20000020221000028b5000001d313000004b5300000e314000013e03000010230000010221000007604000042740000014b2400003434000000070500002da21000003b61000013714000014a30000013b1300001f714000012b41000011b6400002cb60000033f04000002b15000010630000007724000003b6000001e712000026b0500001e10100001d72300000520600003d70400001473000003570500002a730000044604000013a61000015610000010b5400000ea72000014330000016e0400000d22100002a604000022b72000026b7000002bb3100000fb6100001c72300000e714000010621000013f0400000eb13000041e03000016103000007705000019b30000017314000020a2100001d220000043607000016f52000028100000001b6400001b72300000db6100001510300002a306000033f60000013e62000010a3000000aa7000000cb5300003ab4000000bb6300000f100000031b70000033f0200001a73400000732500000161400000e60500001972300000870400003cb4000003560300001872300001da7000002010000002d60400003d330000011a71000040b5000001310400000ab52000012102000013f5300002f36000002830400000b70300001d70300000d10000003c303000017621000017734000040b60000042750000009a7100001ab03000043204000028350000026b03000010a6200002ba6000003bb40000020621000031b50000000b65000014b30000016503000033e60000009b63000005a04000008b64000000606000040b70000031b60000010a21000022603000016e4300000860600000d70600001f32100001331300001da20000028b03000007725000026703000034b6000002eb50000040100000007b2400001b60300002f330000006b53000039e50000033e50000003360000041f1300001350400003eb7100000c10000002ba40000015712000039f0400002cb40000015101000041e1300002870400000332100000761500000560600000660400003a100000027704000005b7400003db30000016e42000007a72000014734000035a7000000fb5100001610000003b100000013723000013102000012701000005a0600001173400001650200001fb70000004b52000012100000002606000016e5400000571400000070400002ab04000025704000041f20000003b6400001f72100001fb2100002a37000000761400000660300002a70600002072400000870500001073400002f305000002b1400001a30300000e623000013503000041100000016500000012501000021102000007a61000001b7000001d70400000f731000003721000006a6000003cb50000009a7000000e72300002fb3000001722100003e60500000e10200002870300003570400004272100000fa71000022a60000019b20000041f6000000fa4100001170500000d731000044605000018b10000039e6000000c72300000b723000013e23000041f0300003135000000a602000018b70000018a7000000e100000014a40000013f23000001b6300001071400003ea21000016f3200001350200000a70200000a10000000410300003fb5400002f70500003eb0100000732400000520300003e10000002560300004171300003d30400003174000002d60300003133000001f70400001a703000013f4300003560500000971300000c70300000873400002f60400003db15000018a50000038770000028b6000003cb5100002cb3000003a730000026305000011b6000001e102000000b64000018b3000000561600000773400002070300000672300003fa5000002a70400000022100003560400003db0500003bb6400002960300003810000003ab52000010604000005734000034730000003760000029607000041e2000003e72400001b605000016e5100002f10000003fa7000000970500000eb72000039400000033100000017607000039f6300001e104000004712000042b2100003c35000003fa30000004101000005603000035a6000000373400001db60000031b30000038705000029100000018b4000003ea60000013e5100000b606000013f6200003b73000000ab7000000273400004033000000e625000030b2000003f604000000a2100003e22100004075000001475000002630300002ca70000003a3000003fa60000039b1300000520500001435000003d10000002a330000034750000017603000019a5000002ca50000007a31000014b40000006a20000013f6000000337000003ea70000007b7000002d10000003d370000010b3200000171300003a75000001fb60000005a0300003c74000004310000001ba60000016102000033e0400000e621000003100000039f03000026705000043a04000015102000010b61000016f53000041f0400000961500001640600001a70500003e62100003a740000039e13000036a70000014100000022100000000621000040b3000002fb0400003fb51000038b64000039f13000005605000013103000014b50000012101000010b31000013e2100001640200000e724000016104000003704000013f5000000f33100000a605000026a70000000706000009603000038614000013f5400002830300004232100000073400001510400001340600000b704000003b70000003b2000000f330000036b6400003db7000003060400002ab30000013100000039e6100001da04000039e2300000e725000016e53000031a40000013403000013f2400000d60100000a703000012103000044100000032b40000016702000002621000026b04000033f41000033f62000010a60000030620000031721000018a30000033e4100003bb6100000fa6000003ab5100000f730000019a70000039313000038704000007b31000013e54000006b2000000b604000030a70000009714000003a6000002f71400002eb40000036621000035b51000001b7100001d60300000fb31000009b70000014b60000034b5100002f770000016f02000005a0500001610500003070300000010000003ab7000003d73000000e22100000fb3000002bb7200001650100002ca40000033b42000015105000005715000032b4200002660400002a304000019b5000001db2000001760400003cb0300003bb70000000a70000040b4000002cb5000000e703000020604000039713000031b54000016401000013105000012105000014a5000001350100000270500000db4100001250400002ba30000016504000030b53000003770000018a6000002fb6500000d704000039e03000020605000044a30000041e04000016e6500001650600001170400002ab05000033e42000015a0300001350000001da05000016505000013401000018b50000007100000002601000019b60000013e50000033f31000033f42000007a6000000d60500001ba2000002eb53000007101000004102000031100000002221000030605000016f6100000610000000020300000d703000022b7000000ea2100001da0300001d20400002db5300002ca3000000f350000013e6500001350600002cb5300002270300000ba70000004500000013505000014740000038b6300002960500000b100000003a71000033e64000019a6000002d623000041500000014340000013f61000012f64000037b4200001fa60000004104000033f5000003c100000036b6100002bb52000033e5100000f75000000335000002ba70000011a70000017605000018a40000033e2100003070400001610100000960500002da70000010a70000001715000002a2100000270400001473200001d604000043606000042b60000000b70000005704000003604000039f6000001372100000e30200001173600000060300000330400002da6000002860300002cb7000001310100002610000001210400002e100000008a21000034740000035b53000011a6000001bb70000007a2100002f704000005a21000006a5000002b621000018a10000018b60000002b70000010735000034b54000026603000015a04000007301000007a71000000201000006a70000018b2000003db0400003910000000871500000f73600002eb70000041e50000033b4100002ab1500000e721000032b41000004106000027610000029b6400000070300001ba70000031321000010704000030603000015a0200000d73600001d205000026b6000001f60400000771500000670400000c72500000b726000011b7000000fb50000031b5100003d30600000f340000010a50000008604000030a6000000fb6500003622100000f00000002630400002860400000eb15000036b5100001d203000030b5100000a70500003bb60000003a5000000210000002fb64000028b5400000db65000041e6000000d00000000cb5400000bb6500000110000002fb70000003b1000000060200002eb30000040730000039e0400002862400000f370000003b5000002da72000030b6000000f740000022a7000002eb5100000971600000ab5400003134000000873600000160100002a71400003c750000033e0300004034000000860300004473000002260400002db5100003310200002cb52000008605000013321000032102000022221000033f5100000fb4000002510000000773200000120500000970300000672500001db70000036a21000026704000027b42000026b14000016e50000009b6500000960600000f770000001606000007b71000016e6000000900000001bb60000006b70000007221000025b61000024b64000005737000034b5000000560700000375000002bb5100002ba50000014b70000001603000033b31000007b01000020a7000000fb70000006b50000020a6000002f760000000601000004715000044a6000002a315000023b5300000d603000022b51000031b40000021b43000013f0300000ea6000000770400000410500000ea7000003d770000031b21000005b76000003b51000033502000003736000005000000003b0400002262100000333000001d605000034100000022605000033e3200001710000000273100003d706000004b54000020b5400001fb6100000e315000004000000022a21000034330000042330000001a70000016e02000003b6500001a70600002f730000036604000003000000000a03000029a2100001fa50000030b70000002b1600000200000000970400003173100002a71500002ab14000008100000029b6300002db41000002a7000004320300000171600000e60300003072100000122100002f73400003660600001fb30000018a20000007332000044a7000002aa7100003837000004234000003bb5000001eb53000001605000041f5000001f100000019a4000001db14000003b3000000170400002f30400003e60400002b22100002bb41000016e0300000fa30000001b6500002d621000028b5300002a30500002fb05000001000000034350000005207000007621000008221000034b3000001a100000042b30000016f50000036100000035b6000002d60500002d72100002ab0600002c712000010b3000000522100002a10000001cb0400003175000000073600004210000003660500001bb5400002560400000e604000001a21000011b30000003a70000038703000033e0200001ab75000019b64000043603000002b72000001706000020603000038b70000042b4000003870600002b731000005604000018b6400000fb60000001621000011100000000b61000016f1200001b70400002ba61000000000000030220000026b13000016f6300002ba21000042b70000016e12000007b3200001a70400003173000002a705000025b64000017b15000033f03000024b63
  | 8 => 0xf41000000f62000000e41000000b42000000e42000000f31000000f42000000e64000000e02000000e51000000e21000000b41000000e60000000102000000f51000000502000000e32000000701000000100000000e31000000501000000e53000000e01000000f01000000500000000f21000000e54000000f60000000e03000000101000000e04000000f52000000406000000401000000f02000000103000000f03000000e52000000105000000504000000404000000503000000e65000000506000000505000000f64000000704000000104000000e43000000b43000000000000000e63000000f32000000e61000000f04000000f61000000402000000405000000400000000e50000000f63000000f43000000403000000f65000000106000000e62000000f54000000f50000000f53
  | _ => 0
def Z_I (s : ℕ) := bar 94 (Sgen 94 9 xs_I PT_I) NN_I (idxGen NN_I HT_I) id pool_I s
theorem z_0 : span (Z_I 0) 0 0 = true := rfl
theorem z_1 : span (Z_I 1) 0 0 = true := rfl
theorem z_2 : span (Z_I 2) 0 0 = true := rfl
theorem z_3 : span (Z_I 3) 0 0 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_4_0 : span (Z_I 4) 57 0 = true := by decide +kernel
theorem z_4 : span (Z_I 4) 57 0 = true := h_4_0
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
theorem h_5_1050 : span (Z_I 5) 33 1050 = true := by decide +kernel
theorem z_5 : span (Z_I 5) 1083 0 = true := (@span_join (Z_I 5) 1050 0 33 (@span_join (Z_I 5) 900 0 150 (@span_join (Z_I 5) 750 0 150 (@span_join (Z_I 5) 600 0 150 (@span_join (Z_I 5) 450 0 150 (@span_join (Z_I 5) 300 0 150 (@span_join (Z_I 5) 150 0 150 h_5_0 h_5_150) h_5_300) h_5_450) h_5_600) h_5_750) h_5_900) h_5_1050)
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
theorem h_6_2100 : span (Z_I 6) 100 2100 = true := by decide +kernel
theorem z_6 : span (Z_I 6) 2200 0 = true := (@span_join (Z_I 6) 2100 0 100 (@span_join (Z_I 6) 1950 0 150 (@span_join (Z_I 6) 1800 0 150 (@span_join (Z_I 6) 1650 0 150 (@span_join (Z_I 6) 1500 0 150 (@span_join (Z_I 6) 1350 0 150 (@span_join (Z_I 6) 1200 0 150 (@span_join (Z_I 6) 1050 0 150 (@span_join (Z_I 6) 900 0 150 (@span_join (Z_I 6) 750 0 150 (@span_join (Z_I 6) 600 0 150 (@span_join (Z_I 6) 450 0 150 (@span_join (Z_I 6) 300 0 150 (@span_join (Z_I 6) 150 0 150 h_6_0 h_6_150) h_6_300) h_6_450) h_6_600) h_6_750) h_6_900) h_6_1050) h_6_1200) h_6_1350) h_6_1500) h_6_1650) h_6_1800) h_6_1950) h_6_2100)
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
theorem h_7_1050 : span (Z_I 7) 112 1050 = true := by decide +kernel
theorem z_7 : span (Z_I 7) 1162 0 = true := (@span_join (Z_I 7) 1050 0 112 (@span_join (Z_I 7) 900 0 150 (@span_join (Z_I 7) 750 0 150 (@span_join (Z_I 7) 600 0 150 (@span_join (Z_I 7) 450 0 150 (@span_join (Z_I 7) 300 0 150 (@span_join (Z_I 7) 150 0 150 h_7_0 h_7_150) h_7_300) h_7_450) h_7_600) h_7_750) h_7_900) h_7_1050)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_8_0 : span (Z_I 8) 69 0 = true := by decide +kernel
theorem z_8 : span (Z_I 8) 69 0 = true := h_8_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_9_0 : span (Z_I 9) 1 0 = true := by decide +kernel
theorem z_9 : span (Z_I 9) 1 0 = true := h_9_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem base_I : ∀ s : ℕ, HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366683253971142874879422923538432 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) s → 10 ≤ s := by
  refine prove_base 7 94 9 (fun x : Fin 7 → Bool => (340282366683253971142874879422923538432 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) rows_I xs_I pool_I NN_I HT_I PT_I
    ⟨(fun i : Fin 7 => (0 : ℕ).testBit i.val), (fun i : Fin 7 => (37 : ℕ).testBit i.val), by decide⟩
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

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366683253971142874879422923538432 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t := Leaf927.base_I

def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [0, 1], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [1, 2], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [2, 3], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [7, 9], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [10, 4], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [3, 11], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [12, 5], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [8, 11], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [14, 6], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [15, 13]] 16

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366683253971142874879422923538432 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_105351__k10

theorem PEqualNP.Outside.V_meta_105351__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366683253971142874879422923538432 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366683253971142874879422923538432 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_105351__k10.upper, PEqualNP.Outside.V_meta_105351__k10.lower⟩
