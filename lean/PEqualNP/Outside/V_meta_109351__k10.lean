import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_109351__k10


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

def rows_I : List ℕ := [0, 1, 1, 1, 1, 2, 2, 4, 4, 6, 6, 6, 8, 8, 10, 10, 10, 12, 12, 12, 14, 14, 14, 14, 16, 17, 17, 17, 17, 18, 18, 18, 20, 20, 20, 24, 24, 26, 26, 26, 26, 28, 28, 28, 28, 32, 33, 33, 33, 33, 34, 34, 34, 36, 36, 36, 38, 38, 38, 38, 40, 40, 40, 40, 48, 49, 49, 49, 49, 50, 50, 50, 50, 52, 52, 52, 52, 56, 56, 56, 56, 64, 3, 5, 9, 65, 3, 66, 5, 68, 7, 22, 70, 9, 72, 11, 42, 74, 13, 44, 76, 15, 30, 46, 78, 80, 19, 21, 25, 81, 19, 22, 82, 21, 22, 84, 25, 88, 27, 30, 58, 90, 29, 30, 60, 92, 96, 35, 37, 41, 97, 35, 42, 98, 37, 44, 100, 39, 46, 54, 102, 41, 42, 44, 104, 112, 51, 53, 57, 113, 51, 54, 58, 114, 53, 54, 60, 116, 57, 58, 60, 120]
def xs_I : List ℕ := [0x447c224f84527c24a57c001e0003c0001e00001e, 0x8bc45e388bc5c5e39cc401e00f1c01e0e0f1ce60, 0x13c889fc13c8e89fc1f081e000fe01e0700fe0f80, 0x3d111e4923ff011ffe011e000f0001ff800fff000, 0x3fffe08003ffffe400801ffff00001fffff000000, 0x3ffffffffd10000890001ffffffffe00000000000, 0x2222311246229231252a200000000000000000000]
def pool_I : List ℕ := []
def NN_I : ℕ → ℕ
  | 3 => 0x16
  | 4 => 0x11a
  | 5 => 0x5e5
  | 6 => 0xc66
  | 7 => 0x655
  | 8 => 0x4b
  | 9 => 0x1
  | _ => 0
def HT_I : ℕ → ℕ
  | 3 => 0xebc470ced4d44fb1d14c90ecba59dffca8e25be6a085f69f97162513945a68ac93e9b42a8aea651177c82e4a6a709e0961db36e45fa1f4df5f1f7a7d5e371c9d4ff40a162e970de02e1104542dd73c4b23c292fa03793b44
  | 4 => 0xff8ef115ff6249d3fd54880afaa6b95dfaa3825bfaa3249cfa18a22af8bbb96af881f161f5cbf4e0f54c88dcf459326ff3d3fd36f38f91a7f1ff3598f1676a6aef1fd09feee60896ebede67feb8477bce916c8f1e7f4b412e7f187bee7634018e7083764e549bc47e47cfb41e3e323c0e3831793e25d5b7ee20d355ee0da5e67e075928de03bca84df58f3abdf33f00cdf2b3729ded50a44de4a4497de36c498dd1da422dce3dc19dbc1778bdbb97a1adb9429e7db6ffd72db48dc84db28291adb233548db0f147bdaaa7548d8b4c5dcd8061fc6d600faa0d46e4021d3d95018d34edf38d2fc3639d26650fdd12f3f75d0ace704d0731efbcfb53ce1ccc4a17ccbc8d346cb429dcecaee3cf3cada00ffc6d790d8c607144bc4ddb3fbc41a6433c3124f9ac18e16a7c09106b1c06e9effc02b60eec0119aadbf8ce5a9bf317d40be0bc12bbdfaabccbc35cfb7bb102259bac7c6b9b98140f3b4732341b373f218b31e977bb18004f8b16e7c09b0b6b486b062db14af64b243af606535af4edc46ad37e27cace99ff7abefbc49aaca0034aabb4d56a9da16c7a77fee86a6597a03a645180fa441344ba43d4561a4037d58a1ce4b73a1a79c76a068e5779e4945b49e3e44019dce94249d6f51f49d00bfe99c1d04ac9a7a4eb29a7989ce98a84738983815d6973e32289609928d929a999e91bd89819197d3cb91498f729102b9a990de388390c69dba8e4492d18d4d24448cd90c538be78e268af143628ab77b598a53d2b0898cb9e088db43b588727ffb883432ed85f9c9e2856863f684e81bd9849bee67846e80488439b6d38348c4338277f7b08269d792813b026a7f5339797f1971707b68e9c57a5f7dd97882254677f3e1a976bd080075c6a21c75ab27297429b994730cac437192aa47715428c76e86a9ce6e31c2c56df7fabc6db86c336d223d196c4512f36c28596b6be66eb16aea4fd46aa4d1376809b40567d931e4669192a065e73b3661e26cdb61743d8f616300d7615a07b45f4c45eb5e76e1235d5fab6f5d2fd27c5c1e6954597c97e45874ee7658504aba579688b15789831757801cbb558eb9df5554f1d653a1cc5751bd28634f6100384ed4b7534e78a2584de5a4604ab4cff94a350f7b4942590d47e258eb46483aea44f405f344eb1efd44734a5d4311daf741c9025d40e97ef1400b23fe3fa55aa33e66a3c43cde35773a2546d0384edc8837ea2fd836f34e8435667f583554f669337eb6673344ee5e3244d02130ac4d07308ca8e62f4f8d6f2d4dc1052ce5fad42aceb045284351cd26e385d926a2589e267ac21f2361550a22452e8c2224be6122160b832155cc54203cf57020032d671b8e770d1b4ee80f1a62cb5919950ffc196ed74a1915a3f818523868179dedee16a40a4016154c9b15da57e115a403e1157f11f9157e4e2b157361b81513e64714664689140418b51377c2d9136639ea1231fbb80f7212830cde9c5c0cd294d50c1584b40bffe4050bac828b0b77b4a10b1d39880b06005709e0444208f291f807fa6b5005d629b804071d3d03d345bc039d33ea02786588018b2545003601e2
  | 5 => 0xfff0a2daff7f53e1ff5ab5ecff33175fff306431ff22ed16ff1dc47afee320e8fedf3200feade08efe617224fe446f4afe260bd6fe01d43afdd0fc7ffdc251dffda27ac5fd9a0de9fd7f7542fd4afadafd16b188fd0a2603fcd851d0fc969402fc7df4c5fc44baa2fc18d544fbd161c1fbca8ab2fbbd12a2fba78d98fb94b8fcfb790452fb60d856fb5e5a6cfadbb9cdfa293f60fa251adffa1a0027f9eb4dcff9e589f5f9df0abcf9d08dc9f9cb916ef91b7547f8e4e2fdf886bd9ff8800451f877ebeaf870585ef83325e7f81e2f31f80794a4f7fdfec2f7fa3dcaf7e4b8aff7e46728f792d737f72f9168f72c5868f72b77e1f71901aef6eb66c0f6d949a6f6c0dad6f6a8cb10f642f1bef591bfe8f5888646f560d72bf54c88dcf521469bf51f9ce6f50f663df50d719af4d6c79cf4906174f48f51faf41c1d01f37e88f9f34516fff3324899f2fb41e5f2ec8e3ef2c179dcf289f3fbf26fb237f2636211f226cbddf2213041f211efc8f2096d08f206ee7df1e3cf44f1a5b3f2f1625febf0a5ebb3f081a791f078d43bf0682b55f045660ef00efe91efdc7428efc29e15efbb7c64efa23e07ef6eaa6fef55e358ef36b301eeebdc78ee8193f4ee506f45ee03af83edfc649aedf2e3bdedef5eceedda6469edbcd465edaf1913ed87b046ed79b13bed5f2a90ed481839ed42fc2eecda2df4ec8477d7ec18fa45ebf8446febe6086cebde2eaeebbdaf49eb9e368aeb8200dfeb748e8deaa314e9ea9c2149ea7eda10ea6c7ddeea5a27e5ea2e1771ea0939e3e9ea7c5de9c76ca0e9a85470e9a07629e9345943e8d59672e8c3f818e8b4bc51e8835a71e879c628e865cca1e85f3a4de80e977ae7e67bb2e7cf9b08e759eb4ae7373caae7268b8ae71aa36be6f042b6e6ebea12e6e54489e6e0db62e6b35ba2e6a0b8cce6832658e655e573e5eef7b7e5e7ba9be5cbfc72e5b977f4e5aab8b2e5a6efe4e58e0e97e585fb2ee53c3409e538449fe4ca216ce493bbdfe4266155e3bece3de385c4b0e362e25fe35ea7d0e32a1a4ce2fe700ae2f501fee2a706aee2557165e250ddb7e230369ee1a8f025e1927c03e1740054e156c7afe13c240be10eda01e0d93c1ae0c7f427e084f8b5e07da8cbe067d465e035d1a2e031c50de0313df4e000b970dfddc7d9df840b58de615e0bde1b88adddd39618dd6b681bdc9b683adb567fb5db54e0a0daeedf5fda7f647dda5761d8d9f5f9fdd9991836d98f0cfad963663ad9584eacd95544f1d9446701d8e12ffbd8c905a9d8759cded86f66d9d8399a51d8385748d8136d43d810a65bd807ffacd7e4de38d7af2830d78c1063d6922cb5d65b32d1d5bb0e97d557afc2d4fd1da2d4f8bec7d4a0fa61d47ebe56d43efe2fd40b7940d4053626d4030e4fd3f9f051d3e9b854d3d87d59d3b44280d3ad3829d39807d1d38697aed370773dd36ef96dd32f4417d31ce499d3163fdcd304b6edd2f28cccd2ddbce0d2bcf6a7d2b5f01ad2ae7113d2aac24ad299395bd1d00441d1b2e95ed1a95544d1a2ae24d11fc486d11eb3d4d11be422d0ef1c5dd0cb4bfcd0b38bc4d0b103d6d08f6f95cf269696cf13b06ecf08597fcee15a94cee02122ce993f3ece2af141ce0038e5cdee726ccdb8d03acd1751a3cd0e15f9ccf410abccec9f2accbeec8ccc55d3b6cc464a8dcc33d87acc2c9a6dcc184602cc08dcbccbd5afa2cbcb4615cbc22e40cb993077cb2bad7bcb254191cb04d26ecafa6adecaee7636caa89325ca513b2eca3633f3c99d3cd5c98fc6d0c9461261c92e6de5c8e0b46dc6b29bd7c67b33dcc642805bc60b4b5bc5dddf8ac59bfacdc579536dc5549398c521bcc7c4def03dc4a84c88c49a6041c48a4910c428e084c3cfd93ec3bec3d4c3b4ccedc35f30c2c351636ac310f62fc2ffd551c2cea8d8c2ce80a6c28f50bdc289d5edc287fde2c267939ec1efcde4c1979d1fc15eac32c13b5dcdc11fc38cc0e490a0c0c9b849c0c85688c07a3c19c0515d65c0293ffcc027d749c025fcc3c0119aadbfe5dd5abfd47ee5bf9993acbf690153bf580b76bf0d7444bf003d99bf001e02becd2e27bea0694abe2a9d27bdf197d0bd8a3fccbd7af6adbd7ab909bd745499bd6c541fbd4edd12bd4738adbd40e1b0bd276a78bd1386debce4ccabbccda208bcb8a059bc7ed850bc7659d4bc729f10bc65aee0bbe02ababb7c87afbb1df74abaf2fc30bad3b385bab93427ba62264dba3c4b4ab9e66c46b9b93b4cb9182f31b8e44826b8d70f82b89509eeb87ba347b87357c2b85bff06b84a7217b816c304b7b7170db79454a6b77a12e2b75f97aeb759a6c5b6db061fb637650bb59d53e4b5819649b56202ddb55e1e36b54dae72b54c7c06b5460ebcb52c6e4bb51f39b6b4ca1047b4c7ef1cb4859efbb46135b1b43b9b26b42ed4b9b425f3deb4234813b38c20b4b380e075b37c3f77b373f1ffb353d555b34f348fb34476a1b342cca6b32e0eafb2a03f00b27b7ad1b1ff8748b18eefe6b0ce6ef4b0b809b3b0ad7b71b05be855b0532068b00927a4afd24becafc035eaafb7be7bafaeacfbaf8261e1af6f5023af54f247af1b2a3eaf139a8eaf0f43f6af0b7d56af031ccaaeaebbddaea30c06ae20588eade796aaadadc610ada4e335ada09627ad9961c1ad8f0d38ad64e848ad5e48f4ace99ff7acce2a33acb007d2ac775572ac26ce74ac182e28abf64abdabefbc49abd8f7a9aba733c6ab9f2fa0ab5a77f8ab51a814ab25a860aadef0f7aad1a550aaca0034aab77732aa9414a2aa6136a7aa0009c2a9ff20b9a9d670faa9c2f0fba9afa489a9aa73f8a994b756a95704f6a94b74fda94384f7a93498dda91b45caa8d7b28fa8d4791ba89e69c3a8853e2aa87da4eda842dcb4a835a609a7df80f6a792746da79004c6a77093eda749a1d5a6c9a36fa6bfa83ca6b4557da6b05f1da6910358a5fb12aba5c6abb9a5b90deea572d4aaa570e1c1a56051a1a4bd1d0da4bb0bcea48db05da4091bf5a3c71976a3b0bb5ea3a4bce7a371b3baa36512e1a26e9e25a25bacdba250eb38a239763fa225390ea21a0c47a209a927a1dc863aa19eda04a14cf46ea12249e7a0fd442ea0a460cfa04efe62a014ae489feec1aa9fe615d39f810bf79f4743ee9f3f80ea9f339b679f0b37c99edb0b9b9eb5e45c9ea641549ea2f0c79e8cd8519e88629c9e5174069e48e9579e3e44019e3706349e15f94b9d787ba59d41902d9d3eb39c9d322b479ceb630c9cb1accb9c849cff9c7e74f39c7b0f7d9c79ff6b9c46cbc19bd5a7709bb4940a9baf82e69b2cec0a9b2b99869b1767009b16932a9ae8ddba9ae3c27a9acf45ec9aaea3469aac35bd9a8f990a9a3e251c9a1df22099c4146099898066997be37d99487c48993b6ad698f59e5a98f0779298a2687c98676856986610c9985342e4982a08ad97f0b29397e7c55297c099a197a2b7e09793f43096ceca31969b514996821932967a6956965ebcfd960e075b95d38bda9583f6599567a0f9954d96989509a2b595032450949120039476a45f944ded719446a104942ed2f6942201f89414596793ecdfa293645663934a9d9b92ca1fc6924de2b491f3284a91d33b7991d2e6d8918767fa9181c930917ec9169155d381914d59239093da45901a68599015c51b90063b5f8fea558b8fe8ada38fe27caa8fd804bd8f8d46148f7fe9e98f7371558f4c4d908f334b428f12176f8f0988328ede83d78ebb1dae8e63f6678e6119a18e317b718e1a6b258e1912a88e13f1028e107f288dc318cd8d6c90088d42209b8d14f13e8cfc81e68ce623ce8cd1c1738cc038848c9344778c84c3c38c33937c8bf2a4f68bb78d518aeae6ec8ad438548abda9a38ab6ff048aad75e28aa671188a65a33b8a1f97878a1bb51d89e7ceb189935b58898d8edf8937e1dc89242a1a890939ed88db43b588c86458887a5c118875d6cb8852038887fff7c487fc155a87faf00d87e1516687d5a60987ccead287c82eee87c240c187ba8ea08798417f876ce24f86a716128676f89d8625b9f185f2e0f085b3dd63859072ad8556aaa4846fcc8a844bfb9a8439fad484061a2e83fa1d0983f0f2d083da1e9b83c895ac83ab9555839c21538366c78c8354fbc3833d5e168330b427830cd78282fb4e9382f97cd082dc1f5982ce813882c904c8827de4b8822cbbca8225e00281efad9e81c0b71f81bbc0eb81b35cdc819cd0c681443f64811fbe3e811f42fa811d2dc28102556b80f184cd80ed37bf80dbaed0807e167b800d1c077f7d48d57f5cd96c7f497ee97f0f6bf97ef8d6647e7d795d7e61fb327e3f0b257e13b8a67e0cdd007dd1e64e7d0c315b7cfaa86c7c23cad17be096b57ba6a85b7b97ccae7b834b247b3c89e97b0b206a7a36c8497a17b3857a14f75f799447e079640f45792a473c791fbdfb78c8911e78c40edf78b4406978b2b4ae78870ff37875cc5a786d215f7867197c784fe17d77f0861e77968211777be8ac7754b7a0774e7b187736312b76eaf06a76a8f15b76a7b99e7698ada5761203cb760729e37606067775cd0a267592fe8e757d3a687543725f75280d6674ff3ad674fd38f274da336f74a5b9077494301874204f5c73dd8db173a9187573a8b0c7739b0bab73888f23734856c1732cc125732c1fee73241be8730cdd9b72bb582e72b9189972b901e072ab5d4d728a6652728619447275aebd72749055724d964871ab3f3b717fd90c7102534270fec7ca70eb37bf70c46ccd708bbd8a708b5534704662126fe17bcc6fcd60ae6fcb168b6fb786e86f6d16816f54fbf76f0d64a96eeeee456e73bfdb6e2cc1216e03893d6da8ca6e6d9dafeb6d87f61c6d84b4d66d7455e16d3a99bc6d0eab7e6d0d0dd36cf3bba06cdfee456ccd50506cad96f56caa72786c8a218b6c6a246a6c6850b26c661c976c423ff26c374ce96c33ebc66bfd16146bf511da6baa6f806ba3b1e26b3a18d46afc44a76ac2a9876aa4f0d16a6dcd336a54ab6a6a37bddb69e4b22869ca706469c8d0d269c1149669bad840697893cf696d35ff6956bd1f692e9d386909bfbb68fb7e5768b334d7682e3ed467ebe8a66788d9896742457067069fe366f5075266ea19ec66e1328f66d7570866065d946605b63165f74b6d651792926501842564eb958963fa227863806f35636b90df6352fc536352e95e6346a72c6324a65562f5fcd8626692ad623e5a0e622436b961d430026163f810611adeb660e61b1860ad418460546a08604b2a8d6021c7ab5feba64e5fd1655b5fa356c25f7cb18c5f439ff15f2b7f585f06e6e85f028b0a5ee70e0c5e54b4315e4b00e35e46a83f5e32a1625e0f9bdf5ddb21775d53693b5d49b5e45d24002e5cde19375cb712155cb0bb185c96f2365c61885e5c1ae5525bf1a3ac5bee7a0c5bbb81b45b198c6a5aa4a40159f07bc059c5065e59b7138859b09135595645ae59007efb588a6467584114a35833fa4757d90ce057cbd86e57c27ec757a9284b57908fcf578bfc2157869c6c577f06e057510173574d0e8d5738f1ad56d3185b56ae648456870fdb565f3368562924105628c0f155dfff1355c9b40955b9c43455afc38355ad27165591e102557646da553bc17255019a5d54f30e4e54d45c2254d1dc4554bd87da54bc556e5467701853a59608535f1855534d8f665335e82c53308f0f531ef834531a1a9852ea0b4352cefd2052baeaec51eb543951ab10e651a486925185f645516a46e0510778eb50f49059503eae3e5004e6354ffaacab4fcb5e944fc5e3364f5716744f2075b44e7f856b4e1e95454e1645054e0312124e029f854df603f54def512d4da1312a4d353dd74d21e6594d0fa22d4ce006b44cb26def4ca920e24c98de284b8f90fd4b42e5ed4b0cd5764af2c5fe4acb356a4abbb5f94aaa406d4a9960804a8ccdd94a10ae474a03ee0a49f3f788499df157496efa2149654ae5491f7df14906366748fc080848a2214d488b1f324879c0bd486b673748682a4e4849da8a47fa579947d457c547c1a27647b4e70b47b2b61c477c10af4745ab2246db6e7c4682a99f462289dd4620388545ec7a8545e01f6d45dc10af45cc5aa64578d61145751a86454a4ccb4549309944f1f579446102dd444ef4da444eced84409abc7435f765e4356f34f4326044242f4ac3e42f3eea442e18d2242dc6d9942aacb0642a4ebc4429ddbc1425e7d2442516a6f4249346341f889f241d585ba41d15b5141cdf3e541947caa416962b7410c25b340fcc05a40ed932740d25daa403c6907401d575e3fd23cf83f9a305b3f73cb513f49c2f43ef28f143ea810153e98d8a63e6688993ce0552a3c34aa8a3c15557d3bf476673b8284213b6237743b4580d83b4429ed3b1982013ace093f3ab9eeef3a4a1cb439f3f70039e2bc0f39d4259139c7fe6539729d6239578bcd38ae697c3872a7ab386577c23864347c385e435c385d005338500bbc382e7c9337b485ce37a85ea23783fe29377a095f3712914836f34e8436d682b23690f5fe36700483365307e83627ec5435e7d65f35855b543584fe0a357de0c3357c4527356060563542674e34bd7000348228a53479bb043469d7e734508e30344c759e343f8ad834009dda338432cf3364b612335360b2334616b7333ae8e733295ff832f19f0232f09a8932db3f92328604ca3278b5773239f92e3237151a321dbf03320a8818317f42fa311f9632311b49243109c03530eb6bae303f0653302bde383003b3ad2fd4095d2f2cf7942f11d53a2f0762612f05d3da2eccd9d82ea8297f2e7e99092e572dc42e5119c12e35c44c2e29f47c2db6c1b12d937c002d5352b32d198aaa2cef6e4f2cdd62932cd6712a2ca167d52c6c5b4e2c55fd362c24ce742c22ad492c0a54b92be05d282b7e06402b2df2622b11fdb72ad6fda42a9f34ce2a9d8ad32a88ccdc2a81c8122a774ad62a724c272a1d4f4a2a10aeec2a030d8629aba122294d4437291655a128bd723d289403822883aa3427f219ba2752b56d27445b3c272dc67e27051c7426e385d926dd200e26a12bab25e6d20525c7446125c3cdc425b65a9a255ecab32556eea32523b6cb24baf311247b7112244eea712425857723c78dc223bbd5022398936f238b5d7923536eb92318247f2315af7a226956382224be612200ee6b21edbe2021cce677219c95322195b96a2188a6b52112c6512105322520f884bc20edd2c220d6f46920a6332a2090cd1b203cf570202f374820032d671ff927f01fdffc571fcf330c1f5d54c41f3a3f231f358adc1eeac2f31ebac3c41e7f45611dd5e10d1db791151daee48d1da9c5d21d858af91d74f3481d2169e61ccd92d71ccbaaef1c35be4f1c35438c1c2602f91bcd46cc1b9cbfa51b8e7fcf1b72724e1b3ba1d61aaf37261a5385f41a0c030519cf4b3719ada709197ff73b19746ec319741da1196f2b7519391c1d18a892de189c1b5d1884d788186266ed18609c1f18473daa183c3509181fcdaf17d7a55017a9bc8f178512221779542a17605f861755dc1717065b7916e3de5916e15ef316bfacfd16be548016a60a931697dd28162114971608231115fdaef4159762331577034b155a8e2a155a36e4153ce38e153ba7a41515c59814cbc1c314c64e5614b36eb01494197c148ce974145714bf142283a7140c661413e8e6d413d4bd9813d2f34313b82cef139028c4137662a5136e854e135f6ab4135417391352b7ba1347e8e0133263d6130f523712c7017f12bfd1a81296eb23128c9ca31287aa371286b4471272252d12609c3e125e64e8125d231a12439be71233580511d4674d11b51dd51198e3491197f6881154fb49111b18a310e1b57d1096290310774b6010722caa1056d2781052856a1040fc7b103d83571023fc240fff76c00fbcd2c60fa147d30f84c6da0f5aac7e0f472f290f24a56a0ed4884a0e9e24a90e795acc0df60f760ddf24550d7c04300d18a3d60ce864cd0cc414aa0cafe01c0bebde300bbd379c0bb2195a0babaead0ba15f310b906dca0b8cf6fa0b682cbc0b4a95570b479dcf0b10cd4e0b080cfa0afe9efd0ad1fda20ab5d9190a974ec90a3a9a9509c484d209b19afe09962f3a0981bf6e09649fb8095729b3094c1e3009425af80934a52a092df9a6092ab1a8091564c7090b26f608dc875d084adceb08261cc407fc53bf07d9c87207d112f607cc36ce07b4add1079e183c0773ccc307436bd0073dbcb80732c2ea0722bb35070e59e306c887a406b21ed806a70bbd069e06e8066cd59c0659f3540656d2560639420405c097b405b17333059fb99d0540d4b6052853e504d1fdea04ca0f4b04a8e7e104a7cc440492c3f104876bfa047b5168041c9d9e03e92f0503e483fe03db08eb033e59b902d8591202892eaf024b9f5f022d477f0229e4f402012f4501d980e601719d79013f01cf0130014600d1aa5100843e3800669baf0055f480004ccf17003601e200214e65
  | 6 => 0xfffe4e7efff0a2daffe5c54fffd8a1fcffc565f5ff8cca38ff6e8c52ff5a5e94ff54f39dff489b9cff47e870ff3f65b1ff3cde36ff306431ff105f2dfef0e270fec71545fec577c7fec46f25feb58c56fe7dcb60fe7cc6e7fe7c40d4fe74ddd5fe4192a2fe3fb221fe3b0524fe1fe6d2fe14be13fe096fd8fe062640fddfa2f9fddeaebbfddd833cfdc6258cfdbf7871fdaf7fcefda6cf20fd9c5a00fd886d8bfd6fd0befd658b5afd5df56cfd4d3bd8fd2437fcfd0b6f58fcfacd95fcbb2608fc9aa205fc882c82fc6c5a61fc5bbd4efc266070fbf00acafbdf6e5afbb80a96fba78d98fb9352ccfb8fe00bfb6035bbfb4bdd04fb2f4584fadebe56faa97299faa51b68fa82ddfbfa74d2a3fa6a062efa590636fa4b85a1fa3081fafa1916fdfa18276ffa0ac567fa055445fa01c957f9f7545cf9b620daf971ccd3f9485721f91fa85ef91c19d0f90f36c9f8e4669df8b2b9d1f8a1f931f89dc656f895dc71f87075a1f870585ef8698ef1f8629d88f8597766f82d9433f8110571f7e54efdf7cdd105f7c91b6bf7c89452f7b18874f7b0fad2f78b7eecf76c8986f7576d43f708ce5af6dd384ef6d59020f6ccdb37f6c03543f6ba1ec0f68202a8f6632a02f6623759f6554df9f652f9a1f63fcfa3f6354229f62b612cf629b731f6108e98f6037734f5fe6c65f5ebc02ff5d2c56cf5c19bbbf5ba2f87f5abb8d4f5a9986ff5a97ba8f59cdb4af584a960f57c29e4f56fc25af55cc924f53fab35f53835ebf526c8fcf51c9f25f5104462f4fbf686f4ea6d97f4dde64af4d2173df4b1f7a2f4a281fff48f51faf48372c3f470f892f44cdb1bf4202fe0f41a8ec0f3f9941bf3e0afc2f3d1f0daf3ce83ecf3929e26f37fdf6ff37e4618f3641ad8f35a822bf302bac4f3018e1ff2cf82ecf2aa59b8f2a79f9cf289f3fbf26fb237f2694c6cf249516af243d1f7f23f7953f22d5809f22d166bf1fe0826f1f57ffef1beb9ebf1aab9e7f175c4b6f172fe63f167a123f1414852f134d073f12cbf30f0eaf711f0afe329f0a9d22ff0a82165f090153ff08fc34af05e885af057abf8f0471f6ff02de947f027b591f0152259f0079d70efdb16cfefda8e5fefb1b1d5efa8493aef998a41ef7d3018ef79f096ef6ae3c9ef486153ef47a465ef41858bef36b301ef369857ef1e28d3ef18080eef125d7eeef27a78eedf9b17eed0115aeecf0265eec1fdbdeec1d883eeb8764feea450ddee6a43afee4e129dee38d34bee0792bcee02cf07edf8a2d9edefa066ed28c190ed21e5c8ed14d313ed0067e7ecfd04e3ecf7d288ecf4ec0cecd9c07decba5927eca18e5aec955e52ec80911eec6bef3aec38e379ec2ccb5bec2b1182ec2a8a69ec1cc2adec1a955bec163021ec02ceb0ebe65776ebbd4fd1ebbb63a6eb98d58aeb88492beb85544eeb832d20eb5ab0aeeaffd1abeae98122eadb9ac5eacec03ceac64802eac1b73aea847213ea7eda10ea730ff1ea6e18c1ea60964dea46f022ea3a0dafea0b71bfea0939e3e9fbcc45e9c31bb1e9a5d481e979502ce943bd73e9426379e940e13be93b10ebe9331bfde920656ae89ef0ade8751090e865cca1e8638afae860c44fe7dfa72ce7dcba12e7c1eaade7bd66e9e7b22f57e759732ae73e9e36e7150b69e704290ae6fe9eace6ebea12e6e4e83ee6d137f3e6c7ce34e6c4e0c4e6ba77dfe6b0e9cce6a99513e63b6384e634f136e5eaa50ae5e32280e5d333fce5af562ce58e0e97e50c2ba7e50c2399e5045873e50049ffe4fba511e4fb57d3e4f56ba6e4e8be72e4c5487be4c40c9ce4b9d152e4b7da10e4b2279ae4961665e46a20a1e451d6b4e434bf3ce422451de40e5ae2e3fb5229e3e8f746e3e720d6e3d9d552e3d6920ce3c86167e3bb24f8e3a7aa97e3a799cce3924454e3807182e3721928e35a64bde32cbccce322cf6ce3113e80e301ae16e2e8afafe26d8b51e2685198e254140ce24af2c3e24a80dee243b2efe232c83be23215e1e1f7dc8ae1f480fae1c2eca5e1b3c0e3e1aef317e17c4481e17036abe151c882e13bf4e5e11fe997e104e2c7e1033975e0fea051e0fe83dbe0e66342e0cf79dce0ca79c1e0c90fece0b6b134e0b177efe0ab3f03e0a3af28e0a1f1f6e03e36cae0168b17e0147d4cdfcd8a1ddfb76b18dfb43146dfaf2539dfa3b501df989272df979fc9df60e9f6df5f1fa1df541b62df330921df21289fdf1c5522deeb9712dedee418dec6e4c4dec4067ede9b7e95de91f500de88e5f2de4c1093de4bfe06de4a7178de1df8cbde13d695de097f5bddfe518bddecc89cddea9146dde94f78dde65cf3ddcfc845dd9f930add8f67d4dd4a0701dd250fa7dd19c97fdd15eb01dd09204cdcf85e95dcee159cdce715fedcd58d0fdcbfed5fdcb88cb8dcad2747dca74501dc8fea9bdc5910dfdc42ab9edc2ad1b5dc2a0db1dc24f9badbc804aedbabb19fdb8af076db7a8d56db5c6021db54e035db2a673edaf4225bdaeb54eedadb992cdad3b2b7dacb138cdac46ff7da932e16da726a3fda62736fda2f3577da2b2c94da2a5107da0a6deed9fca34ed9e91101d9bd69bbd9aa74cdd993f0cad9823bd4d981c220d9726562d95de57bd95766f7d94fe105d94201add911de3fd8f871ddd8f6d2acd8f1f026d8e1b97dd8b8281dd8a4d034d87dc9c3d8539143d8463741d83c0c7ad81c343ad80d0a91d80ba4a9d7dd109ad7d1dca0d7af2830d7a34edad799d9ced7780a8ed77050f3d76624fad7536364d74f1821d74837b1d73e45b8d73af94fd733651cd72d8b8fd722bbe9d71ed556d7192358d7119df7d6df6ac0d6d67dc9d6b51eb7d6ac539bd69e2956d6943958d688db88d669b219d65e2a00d650d74dd6438fe1d60584ccd6011684d5fcabced5f15b06d5eb22dfd5b347f4d5a04a21d58d4dbed575fbbed56d1483d5658373d56079f2d550b130d549e45dd53ecaa3d538f49ed4fc57d0d4f0cc16d4df81ead4ce8756d4ba2604d4b6de06d45deaf9d45bf144d43d0932d417a3d2d3dd0c0bd3cb831cd3ba1a04d3b44280d3785d39d365f4d0d340da2fd32bf1e4d32a449ad3283698d2cf982ed2c9e916d2beef48d2b75479d27d44add25b5a20d254b402d24a5974d247c72dd23e4b36d233381bd1f7f27ed1f35284d1e61fb2d1d9c6d9d1d81cded1c56e62d1a27350d17ee18fd15d158bd1505fbcd1317dd0d12be5fbd0b2ac3bd0aa9704d06bccddd0627b43d05e2a48d05cfc40cfe10e75cfcce391cf6a426bcf60e50fcf2d09a3cf20253ecf169269cf13b06ecf125315cf089c6cceca8617ceb79d2aceb2c003ceb2ab04cea201d1ce88b351ce648570ce54fe5bce405fbace17b219ce16d75dce01c0a1cdf88ea1cddb8d23cd8d5ba3cd7d539acd6df0b4cd4390c9cd20412dcd0f3dc2ccfdc9d7ccf541a6ccf410abccea8514ccb15bbccca82d58cc73d7accc6780e6cc0cee07cbf03b70cbe3135dcbc65d43cbad7ac3cb955b33cb903f0ccb8c835fcb84b200cb701fbfcb56e74bcb4e46ebcb44cb2fcb2b4168cb1714cecb1465d8cb13cd48cb1298d5cb0b8044caf6c700caf4c5efcaecfcc5cae06ab1cace50fccacafb50cabc9094ca6f6a1bca6f0ec4ca6b5e63ca2e9baaca258c3bca20bd68ca0cd6dbca03c920c9f9bec0c9ed9e87c9d7f1d5c9d4fbf7c9b47524c9a55507c98e009dc97e2c68c97d2de7c97cdd94c96d9a06c945d8cac92ea728c922e1fac90e8749c90ba1a5c90a2692c8ffeeeec8dd10c7c8d7273dc8bc63f2c8a2ddebc89eb049c8965266c88b536ac8849a6bc87af9b9c86460e0c8385becc822c065c80a2128c7deef1ec7d0e705c7c97738c7c66864c78cdddbc77b54ecc75d8e24c75d8726c74c2979c7493f05c742b18ac733b9fbc720e55fc70530b5c6ef30ecc6ea86cfc6e96b9dc6c34586c6b119d5c6980193c67f6f71c671868bc64aff2dc64a3ba5c63289c5c61ec1cfc61c2484c60894e1c5def20dc5a609f0c5a59cdec574e9c9c571b658c568e3cec55cba2cc552fb89c552f005c53ea35dc50b5b83c4f30efac4e2801cc4c4cdd4c4ab8f5ac4a7a1aac495df06c4800c93c47f0507c47960c8c47127f7c4710f60c46ca6fcc45fcfaec4549736c437d767c42ed9a8c424af4cc412ea02c4091b27c404184dc3fc84c1c3eebde4c3a915cbc39e0158c39aa773c394c48ac393c107c3866a2dc3660f31c3649de7c363131bc344c999c3346679c30b07c0c30aa64ec2d81201c2cb690cc2bb3263c2baead7c2b95eabc2b7a444c2a52e11c296b39ac291a103c2779323c2670697c24d0739c2437889c2320583c20e7a1bc1e70b36c1d49fa6c1cf1e21c1a06358c19f61b4c191665bc1900627c18aea61c17615e9c1438354c1354840c12e7ed9c0ffa027c0f5117fc0e490a0c0d9fedec0cebb93c0cbf45bc0c9b849c0ba8946c0ad72fec0abc949c0a631a9c09b92a0c0999dfdc0720140c063ebc8c062f3ffc04e8aaac0470667c035c021c01d9f88c01b7e5dc00bcb3dbffce1d4bfd92e3cbfd47ee5bf8f2a67bf76d754bf76c714bf690153bf6736f3bf6311e2bf5ff47ebf3d0eb6bf32143ebf24f720bf0e2c11bf0442d0bee984b1bee2ddbabed6e7b7bed4eac3becfceb8be9c2d4bbe989afcbe9805e2be965be7be947efabe7c7da9be4bd90bbe189534be16205ebe0fe043bdef8e74bdba934fbdad5ca4bd96e312bd926d05bd8c26b5bd67488abd4d0c42bd21cd8cbd01af7ebce88c37bcc9d475bcc5a55bbcb0dd68bcafb58abc8a4e2ebc3f5849bc31c8c2bc05009ebbf457b8bbd878c6bbac8511bba5b860bb9b2af4bb6d3336bb68a08bbb4eca78bb107692bb0af6b6bafad6d2bae20fbbbad5f122bab449ffba7808dbba6ec88bba554577ba50caa2ba49e442b9eefaaab9dcab89b9c4c66bb9c23c42b9bcb8a1b9970cfbb980d290b977c687b91f837db91dbd01b913dca9b8eb56f3b8cb2d10b87ba347b8665a57b84bfad9b7e2b7fdb7b50609b7a526a8b77234cfb76a5b11b7372911b733c26eb70e2d42b6f1ccd2b6d8ccebb6a43d08b66520f2b64f6d03b6333a75b62f414cb6147aa1b612424db60b0673b5f8aa41b5dd8088b5bd535cb5ba43d4b59a2426b5956646b594af00b5539903b52ca28cb4fe0339b4c1ebcfb4c085a6b49c0edcb497b638b487bd86b47795fdb46dc154b46a663fb450247bb44bf3cfb44b41e9b44119a2b440e8b4b433d938b428085cb40f86d4b3f1f904b3d8cd6bb3c1c73bb3aab5b2b3aa38e8b3a75ba0b39e4f28b39386c1b386ed37b36c8c42b329400ab3102e93b308200eb300d2deb2e9dd94b2e8002fb2c3690db2c139a7b2b6c53fb2b2b7edb29d3116b2781675b26624d0b261a01eb2511783b23f8805b21c8966b20f52bbb1cc51a6b1b3ea79b1a97c2eb1a12073b19d81ccb17f818eb1759d11b16a9a63b15828d5b145a457b11e9327b1001878b0c8606cb0c47102b0c2464bb0a58281b0a07d0ab09c5c71b08aeb24b06dcc48b06b6844b068b03db0583061b0564dcfb0532068b03fb83ab03ab734b0189dcdb00806efb0043d5aaf9d9955af8d49f1af8c2662af78def8af726ca9af159d54af05d12caeed0009aec35606aeaec1f0aeaa5239ae850840ae812e61ae701f05ae69e6deae64dd86ae5a89c4ae40c3f3ae283ac4ae22dccfae0d6807ae0960b6ae01c25dadfd7cffade2c8a7ade26922ade19dc8addd9133addd0a1aad78c84fad73d40fad5e45e9ad293b8cad1a6e7bacfe9161acfa8387acc8506eacb424cbac7b423aac7b27f4ac65687dac4a471bac35061dac2b2d63ac2a8b82ac21b8edac123772ac112518abf400c8abf05347abe9ac27abe7f0e4abe43462abcc1c0aabc754d3abbdf170aba36897ab762f37ab17bb1fab1037bbaac07600aabb5ccbaa9baedbaa7670b8aa5452d1aa0f674eaa042403a9ff20b9a9ed8a6ea9ed6506a9df05f8a9b2fceaa9b0264ea9aa0aada9a54826a9a4880fa98c1002a9819d08a97b9982a95a4a7ea93bc150a93498dda918953da8e17587a8d4791ba8cca3f3a8cc5c56a8a4d64ca89e69c3a88c4a85a885ba88a85fd274a85a5f90a84f1a99a84e2f51a813fcc1a8019e44a7fdc911a7ea81fea7cd8eaca7c4a582a7aa20e4a7911714a75c3ca6a7318402a70dc794a708234ba6ed5f52a6e2ac18a69a6673a6937548a6830da6a6807b4ba66af641a65c81d2a63c6cfba624b5b0a616491aa6102d77a60b90e0a6050391a5f013fca5e4236ea591b45da575b533a54cf757a5254499a5158356a50de136a4d09364a4a9b723a499b463a48efa17a46d5c5ea4636179a45fc295a4509aefa43e20e6a4127274a40bf104a401c941a3fffa6fa3ffc6cfa3970bf4a3942c0fa33b5493a3037be8a2f51045a2ee2e1aa2ed4ac9a2ea9eeba2c6d39da26dd53ba2550916a2532571a23243baa2241906a2204baca1fcf067a1eee08aa1e4edd9a1dd7360a1d398b9a1d06ecaa1a8d3cda1857d70a17c6492a1738f60a143d3f7a1285da2a1234f76a11c4363a0ee5c8ba0a4809aa09bddcda0941d19a08c508ba08b91a8a061bc40a05a3d39a0575957a0568e70a0560757a049da19a0450581a013723ba00ace9b9fe4af449fd9a5789fc11c499f9a30459f8f3ab29f6e27e69f682f9c9f64a9bc9f627ad99f406ee39f2434349f042ad29efca3a09ee491c19ec352c09ebb707a9eb648e89eaf3f199e9be0b59e9ae8839e8ab2a99e7b333d9e7229829e3b3bbb9e36eead9e30e2889e2565be9dee06199dc13ce99db106409daad8179d8cdd559d8774e09d5b2c789d4ecab99d4ade0e9d4740329d44c2d19d39f75c9d26caba9d1185b49d0b2fd89cfdc9069cf1b8449ceb630c9cdfa1589cbc55a79cb425a59cabf0e99c7e74f39c7b48c09c57785f9c0fe3719c0730989beeaf389bb8ab649bb6b4469bac0f1f9b9a3e929b9639d89b7247b69b6cbf4a9b5592519b3c3ce49b39aed69b2b93fe9b2b01799b1767009ac462559ab2c2f99a9fdcd19a6d86f79a65a6b09a426f859a3213189a256ba19a102a5a99f216b399c1619799a0d0b499988ab199988955998c654899850ab2997a9ecf9977123b9962d8359944fc9d9940d2b2992f977c98d10db798ba9e9598b58566989b446b984b18ef984997eb981a162397f7835b97f54e9897ea959797e9cfb597e2001997d276f097a47265979d969d978cf9929765bacb97577278973ec9269716c9e197151fe696e1662296869741966e65579647c687964298a89634bf88961947da960865e39600ca9395fa005995dd679195ca284495b5538495afa8129566e016955d9c56953c82a295296938951bd22694ec034c94ba9a4894b3e0699496a2649467c3b6944c9aaa942ed2f69427e059941e1398940ea8ea93f62c6293d3911593ccf4ef93ca151b93b6c1c09397604d93807401937e2b89937824fa9354b5219329354a932548d79304e1a092fdd6cc92efb8d792de11be92d8031992cf210392af38dc92ac9616924c3f21924291209241163d922abc6f91faa55391b4a9d3919bed73918eb620918397c1917592ce916a8ffa9161e88a91559a75914d59239149f10f91266636912574b7910afce891057fd090fb01bf90df895490b2598e908f651b9076c5de906b1ca0906a639c906670439050a54f904c141b903478eb9033ca0890279b8e901d31a79019ab978ff982918fc3ab5b8fb50ce78fadaa5b8f8d8a158f8cc6928f7e6a5a8f5c05a18f4af0378f4369458f40f9508ef926a98eeb5d258edc999d8ed482ef8eafbc5d8e9d22928e8fd0168e73c7028e5c8cad8e5ad53b8e5aad098e4aebc68e2210798e1602508e142a458de706408de18e7f8dddcc788dd50c228dbdec058db201528dad42d28d7dea3c8d49a9218d47dae48d14cd798d1446608d095a398cf630f08cead8958cddf3e08cddb4168c78fa4d8c70bd038c56d8a48c55e4ac8c5396a78c413bf18c1d85b78c16cc598c06687c8bff8cb48bfd91ec8be5b3598bdd89c88bd6694d8bd39d088bc10af98b845dc98b7209bd8b67ac2a8b4752638b44c0c18b3c4e518b23ed3c8b1bf5158b05eaef8af52db68ae437d98ad438548ad3369e8aa30b758aa0a54e8a99a0a78a9098d18a8c69fc8a595a8a8a4e66eb8a32f3398a0144ce89ddf22989bef47789b6c98a89a86818898bf6e089776c738941a882892ee7d58917b39e89166c2f8915ade98912c246890723108906e56c88f72ff688f1db9388e1e23d88d3651088d1309688c9c37088b396db887a47a7886a7662885cd9568837d52688285a2d8818b7d787ef83ea87db3b9187d5a60987c43795879b67b387775a1287747616876ce24f876c571d8731171a870e68d386eaf0c086b01d5286ae6d1c86a87aca86a6828a8690144c868fb0bf8684e4d18680865c867bfc21865fdfe88654c1a6862973bf86149b3d85f78c4e85cd93b885c877ad85b3dd6385b2c66885a7f13e8562e333855f2e72855cf7d6854567af853b733885200d4f8518f33e84e1778f84d1ae1784b3ca1c84a45b9484a2d8aa849bc880848f2f8c8486d24584737c1d846f1746846655fd8445779b8439b4148407cfaa83e82b6983a2ef67838c59d283588691834d046d8320810982ebc41182dd2bfd82d83a7182bd456682a846e1829c96348275dc6d82682a9b8266907c82533d998241f30a82316b218225e0028225c59682257db98204822f81f176e981ead3d781e7674c81ddd33281d6c71881cf143981c267cd81b8b03c8197593c8161e22f815acda9814eb98a81497397814344ce81383d4981280b9d812804708120a22081174bdf810dc2ac81048c5d8103c8ef80f042c780ee98cc80d9dad580d8a86980d3aa4680d23b1f8092082e807312dd806e5d438060ce4880563caa801209318011cb5e7fed62147fc7ff447fc0d8217fb02eee7fae10327fa6b6d87f86e74a7f716d817f6ed7567f4291bc7f328edb7f2744807f1f531a7f1df9b47f086bda7f0779317eff3f4a7edb60f27edb45d17ed0a3047ecef9097ebe476d7ead20fd7ea23bbe7e9be6027e9102077e7e0e5c7e77ab297e3c585a7e2c6b637e18f3cd7e0937327e036ec37da125897d8758277d74b85d7d6efab47d6ce0677d44115a7d2e2e077cbcc9317cb9fc0b7ca22c247c9851627c39a7d47c15cff37c1217407c0629ed7bffc4037bf639ad7be814b87b8bc3d77b81a7917b5e784f7b4c624d7b43eade7b3ad95e7b2369f57b1422827b0e8e447b0878a17afe23357ade771b7acd3bee7a9fc6f17a97a9b97a7ed0047a77bcd17a63fbc37a614cc97a3ae8407a0ff97379cfaf3e79c5f73d79c5434779ac84f179a3ecfb79a2430079747710795d191a7949fa5e7927e6617903ca3278ea755778e08a8b78b81b5b78a74a587883d2457875cc5a78634358785a5696783c75c8782c4d3977eda32b77da5e3b77c36aab77abe151779c0acc7794fdf77789fd5877827720778130e1777be8ac7764e3c37756401e774c9c07774ba7ed77438e987733602976f7851476f7412376f0ed8176b1d4c376afb1ca76a359c9769f4bde7690126f76804541766b1d5a7666113f764a35e976405480763fc94976310a50762b99607620410576144c197606067775e1d83b758b4d1c7589fa877582ec80757f0ede75668274753bd0ec75396ce87532fa5c75253b577520e3b9751d834e75193c2b7514a3d774f7182d74f56dfb74e7ea9074d0535a74cdd19f74a8532174a7722d74a76bf67474ff3a7460a57e745eb13b74558bc2744e69bc74385075742a96267429867f73e94adb73e87f6573e070fe73dda70e73d968ff73d7708773cf091773cd347f73ca901773c4dbd573c1d26c73b9ac7173ad446873a6ded1739b675873967bb1739484f27387527a733f6bc8733b923e73241be8731ea0d072f45ce772d5ce3872b0d71772af1c71725a2f247252c0f5724bd49f724a6892723c8b807231335971d93ef9714025da7124ec5a7124b497711bf222710dde8170ff7a1170fda7d870fcd47670edbccb70d4167870bbbf4f707412977059ff427058e5227044fbbe703589907016c59a6fd105346fcb57b06fcb168b6fc9439d6f9548586f8eefde6f5345d96f45224a6f349bf06f16197b6f02fc286efde01d6eed29566e8e9ad76e8d43026e78c4586e7875d46e7835966e1844fb6e0893bc6e05f5346dfaca886de49faa6dc589fb6dc07a6e6db165716db0174e6d965bfa6d91e94f6d835b006d6d3ab86d2f1f376d22dedc6d20dee66d0ebade6ce486c06cc8b80e6c7f172a6c6e6df76c5effc16c4ebced6c2108f46c1653706c00d0c56bc5974f6ba7f9496ba260186b8f5b5c6b7aee0d6b6890c36b6490186b63f0426b4424f36b277a1e6b1743756b068cec6aedb2156addf76d6ac1adcc6ab8c6916ab758516a7edc076a39315f6a28457d6a25cb916a1904b469e4b22869ca70646999c6b6696fbb9969606030694d6c2b6948f10068ffc31b68ee73ef68e57d8c68d8b83068cdbc9068c3332668aea71a689fafac68993e426894a9e06884af68686ab4fc684b40f26810c962680aa15668073be068062bce6804737268044a5967e9489167b26a2567a0e136679d652b6794159c676ece2a6761d3d36749fb486740c06d673baf496735160966f5075266f365c966e736fc66b9186d66a393636699363b66750a1d6660527e665b724f6648065466444738663b3510663acfa9661bc56d660de0bf65ef48d965d5d4d365ca517f65c90a7b659b8172659717706593917865930a5f658160ea655dc0906541fca5653fc05665376088652f5d366518959f651787fa64f92a4f64da097d64a9d4ef648bfe876481cabd647ca3f56451d56e6447fdf664471f7a64471d6f643f83ef64377c5f642e94df641ba60163f73e1f63db446463ca14de63b7833463b3ebb7639de9976378f48f6373f1b56371f50a636707c8634115a3632ee44363248b60631f67af62f090ee62ea6fdb62da2bad62d4774f62a9df8062a6c0066296895d626cf7fd6269d188623cec2962361846622d2c04622ad66462277dac6222708562120d65620e4946620e459561f26d2a61e8e2e661a92740619a33be6198abc86182d4fd617da98a617b7c4f61765e686163f8106154998e612aae2561036f0c60f3cd5c60e5704360df4c6860ca66676095cf18608f50b36075e9b2606f341760546a08604caf7a604999ad60256b86601d4c666011171b600fe4af5ff304155fe51a3a5fd8c2395fd2cd675fb6dfcf5fae2e5b5fa085ca5f9ef4705f8970355f8016455f7f079f5f79398c5f70e9de5f4fa82c5f3a65595f2d95565f2578e45ed6c9fe5ed0dafb5eaac6a45ea1eda65e564c295e46a83f5e2c809d5decc6315dda0f175dc191415d9479c95d9284ce5d8af4325d83d0e35d6bb04a5d68e5e35d5f67dc5d5168fa5d4563375d273efe5d13945d5d0af5795d05bc955cf819b65cf7d9445cf54b445cdd06785cdbdfbd5cbde3955cbce5aa5c8a4ffd5c87ded95c7571815c5029d35c2006a85c0fc28d5bf596495bdaaf605bc200cc5b74da065b6431205b4411415b2baaee5b26f3a95b1f50fe5b0c164c5ae64db05ae072545adc868f5ad879f35ad839815aaf77985a95b4955a82b8525a7404f55a6ab03a5a5f9a445a45b85c5a2423675a1506be59bfb6a759bda7d459a53f0b59a01d65597224865944e27b59007efb58ce4cfe58a11da1589cad58588a5c6d58726b9258523d3e582bfe5d5821b19d580fa90a57cd8d0957c8fddf57bbd441576d344b57574dc85722b84a56f2508b56eb527656e1195256d98d9656c01d2556a7027956a30c3e569113fe56870fdb5686231d5683e01d5677134f567160aa566f4b6e564c0e695639a24556329d7b561947d656193dd255f1cf9e55d061df55abc3ea55a7e1805581722f5573fb14556aafe0555ffe3555577d4b5530e7d7551f87bb5519bb4254d7dfc954d7c88854ce581554cdd3d554c2896254b0567d5498a3205495665054730d325470a92e5455d7525452e2385431c537541e663e541491685402032e53deae7353ac974b53949ba853858fe25361d26c534e6d245346bb035322c2db531a1a985306455d52f90eb252e1c5d65290f9e05259b6fc5252b5735251bf765249a57152334275521b98b052198307520ae9055203250051e5c6fa51b1e65451a70072518310e55176191e5173c7c651672b4a51652c1b515dd294514009c65139ed5150e7d29550db639450b4be4a508cb048508624c1507b4ab8507a4d5e505c28a0503eae3e50355bfb50321fb3502aa55050218a8f5004e6354ffffc394ff5d57d4feb41d84fc627374fa607584f86496c4f6c83454f5eb8d84ecc849e4ec8f9e84ebce08a4eae21914e9903e54e877af64e3a386e4e351c634e1a2ba14e0711c84e02478c4de399b54db8e82d4db20c654db09d5b4d4d6a9b4d4ce3824d31d3d84d02541b4cfe25664ce006b44cab6f5d4ca95a254c86bc804c7b49af4c767e134c5c6b0d4c2db39c4c2484a24babbae04b9e78734b9cd1e54b95958b4b6f4c6b4b602caf4b4fd31f4b430f694b3bf5724b3b1ceb4b10303b4ae905cf4ac8c1ef4aac6c854a9b985c4a9960804a8502c74a3de5f84a2e42b24a17b41749dcb40749cf96f749cb378849c2aa1a49b6184d499fe509499909634987562e498316df497f40b64973fd6b496efa214966e217495bfe4749005e8a48e7566248a3716c489589994879c0bd4877c2f4486fcdc948348c28480db3dd47e864a347dcf53e47ca38f847b5710d47b3db8747a492184793281a478c83ef477c10af476cc318476c6de047548b5b4750c5c5474805a847433af7472e8d55472953ba4723f911470f778746e36c8946d1a9af46a85b4046991019468c0d6046858add467acba746600c8f4610ad4e45f7a8e945dbb32c45cd0f4e45c76a6145978e544578d611451b9f6e450083c644fddb2944ed31f644d39a07447f94c4447dba9e447c223d4454bd81444eced844406ccc442f9dbd44264fe344133c5643b9070343b7c3bd43b08f9443a3ca8a439926e3438a7dbd437cb281434f53074347c340434071cb4325a3f142daa77b42801e2d42796a5f42662089424e27c54249526d4247baf24245cc01424426ad422677a741d923ef41d3234d41c2fed9415fc64a41593689414b54aa414256c0411f2af140fea4bc40f79a5d40f422e740ed2f4740e51cb640d1700440cfe80e40c8583340a5a8fd408965554086e4ab40867ab9407bc0cf40665fd24031e56a402b09a240205c7b401d575e40122c3f4010ff413ff9626e3fc93b103fbf1f0d3fb7f7a93fac7bbf3fa004df3f93cfe13f8f98cc3f8187663f4d725d3f497ee03f3cf14c3f366dd03f27380e3f246a1f3f1b6b8a3ef811753ef0c1f93ed7c2103ed641183ed483243ecdb8c13eb84c513eb751173eb0484b3eac13df3e9d6fb73e4544fc3e452e433e3789b03e1e03b33e01db203df1a23f3debfd1b3dda614d3dba26b53da6119e3d97599e3d8d886f3d68306a3d5876983d5127e83d376b9e3d3652873d32c0063d2bba4e3ce841073cdae5263cbaf8523c9ac9ec3c582b4b3c5099303c4f7ac03c4434c53c2c2f0f3c15557d3bfbc6b03bced9583bc03a443bac18713b75958c3b6da82f3b5f127f3b5c94083b5742ee3b49820d3b27989e3af565a03ae1285a3ace53943abe7dac3abb6fc23aa71a593a9f87c63a99910c3a955c6c3a8f24a63a8670603a7898b43a74db7c3a566ca23a4007613a1d073b39ffec3e39f00f5a39d2a33739d097cb39cd6dad39c6a10c39bc671d39a4c1db39908d1d398874c439670dfa3952b2b1394f7e083934f6d13929dc4e391f0e843915ac133910aa1c3902c69038fa1fe138cbd94d38993a36388a4da63886817638323ce33824eee5381f5b1637f650cd37f248fa37e38a0137ce6c5537ccbf6d37c3794c37bfea8f37abf3ad37a98c7737a7a5df379a833837841df7376ce0bc373c7a38371902253706a41236c9271036b8e26336b01ddc36aea28e36ac26a43682d30b3676648f363519643631a5e435ef4dd635e0d7cd35c4f09b359a8800358b28923570de8b35606056355aa3bc354d40f9354704a33537e077350bda5135079f1435048e2c34fe056b3459a2fe3456c4013454030334434a6434327a5f342e9af7340f04ce33e792c333d233c633bc761933ba6b3733b490db3348111b332e399b32f9851832f4e6d032ec50c132eb80bd32d780bb32ce71d33292cc46328a65a23289abda3285a96a3276464f326f027f323d62553237151a321f104f3214a2543213349031bcbda531a5ee9e31a0354b319db9943166a6b531441a0c313a614630fbf37a30f3712930e653e230d0727b30c635bc30b851e230aa7de43077460c3073e096304f62bc2fea26342fdeb64d2fbc6c012fba13ba2fa4a9fc2f816ffd2f811dd82f7914b82f41aec52f3a292e2f33f58f2f3352fe2f23b0df2f13c7292f0f64432ef752832ec6aadc2eb7b5832eb1fd402eb0d2b82e590daa2e2897232e26d90f2e186b422e00362e2dd6414a2dca86712dc904112db6c1b12db151452daf71282d8a11bc2d76198a2d6f38ce2d4cffa02d4793532d414d612d2a24062d2331de2d0b07e42cfe05452cf024732cef6d2d2ce948ab2cda0aa32cd8aba02cbb84682cb7b44c2ca70b192c60396f2c5451472c396de72c34aef32c1f90382be0966b2be05d282bd8e8e62badf40e2b85095c2b7d23622b77d2b12b3a50382b2f9f412b1eef102b1df90f2afa4aee2ad785922ad481ee2ad2a2732aae8d982a9314b12a891a1d2a6b46372a64cfc32a62de3b2a5c873e2a2f2c6c2a0f7f4329fdc0a329d353b629d2d4a229becdc529b5777529b3bc5a29a7688c299bc8422991ff622988b391298827f92968e84229674dda2965df6a294c53d9294aa9de291cff7c2912b06e290273ce290178dc28fbd04828f4877d28f2711828daec9f28cce32b28c9dd9728c4740628bb991528b010732894707628433e78282f588028231e99281fe804281ad31127edb4c127e61ffb27c001e0279ade792770d28427536c23274fe342274b489d270211d426e0e2992661d53c266133142646b3cd2635d1d62630d06425ffafab25e53f6625b65a9a25a72414258a3f19257ca8232577a4942559751a255132c1254ad3b125476f10253268922523b6cb24e5324d24e2721124c2bab6248cab5e2464ebc92453f56b245150f724385c6c242ace102429f8572416cbb7241690ca23f68b8c23def0ae23d4f03623c48d1623c026aa23b2067f237f7b07235804d1233dad282337e370233554ae2312c8cf230d77a322dd2dd622d93af022cd635822b3eec722802848227da86b2269540022682194225f44be2259eaba225133672234dc4c222f8851221b10fe2211e3c1220cc21b2208a27d21fe0e8321d12ee521b61c60219932a32155e06c214a8a3f213befe6211fb5ad2119f77e21095806210227dd20e6b1dd20c7edd520bfd32220bec69e20bbe4f3209072cf208bb3e1207f3ab120683d112049b43d204881d120331c4620319ae52025a4412002c27b1fff94791ff927f01fd972f91fb578f91f97205f1f73d6581f670e541f45402b1f412e481f233ad21efe359f1efc0b911ee3b8051ec2ffa71ea646fb1ea18af01e9c74b71e86be181e865e681e83070e1e5e74541e5b29831e54c1371db33f3a1dae49f01dac9ff51d9535e11d842d8d1d7f73dd1d78b2d41d517f0d1d146c331ccfb8771ccc41da1cc016081c93a54e1c86016e1c81f6111c76bde01c6f0e171c6ea7e41c599de31c31ad331c2f53931c2813241c1fb8551c14c57f1bf234981be9f6c41bcfd9c21bca616b1bc5bbeb1bb28cdb1b68d8021afec0ef1af180f91ae4e4881a79ee821a66b1fe1a2b29981a29f2d81a09d17719f18eb119ec353019aac1a819a27168199e0584197b7d9018d9e4e518b6105418af8a6218ae12bc188c0954186c3317186841061845b62e18354d45182d164618250a8b18206694181ec8de17e8baaa17e1711e17afba301787143f1785e0f71756860f174f0bf81746c32717298540171c0ddc171bbd60171ac6471705a89b16ed849616e9541416e0863b16d71f5516cb4a1716c8e61316afda5416aa8dcd16a4a13e169c3549167ef2611673b67e16703a92165b9c3b165761cd16503e6b164ded73163d8a531636eb5816258ce31624d59d1609fd4615f3581d15ca22e715ba0f5115ae51eb159b72c815901a6d158023eb155e824215562b1315514b9715181413151115ca14fb268414f1774814e26dd914d80e1a14d0c4f514bd1f8f14abaa5414a9465014a2d3c41488346b147e40e9146df4fd146b0f02145580de1431be4e14174b9513f7939a13d606ed13cce33413cc04ab13b4ed2313a4b67a139846ab137b251a137a0326135f6ab4135943af133ee27f13083d1212f5434412f1a77d12f0f80512d4b37c128992e41272252d1264364f1262b49912609c3e1234b16e1205ae1911e0b76611bc714211b3752411aeb64011ad829511ac64e8119bbbfe1186e1121178a6e8115887091154fb491134c9421124c1831123a91210fc951e10e60c2210d55cfc10d252d61094c5c2108d5948107f619e107e21dc1056d2781052856a1050b7ea1040fc7b1035563c1034e29f1024b178100a494a0ff024360fed2f400fcd0b590fbb9d3c0fa3b57a0f7d27770f51e5070f369a1e0f0cdbdc0efcb3e30eeba2c10ec2efb90eb230a50e948bfd0e72d5900e6db9850e6c36bd0e6899fc0e4b59eb0e4310a00deb33950deaa9870ddd96d20dda63a00dc17d140dbbe8440d84b6550d64d65c0d5d86e30d5d5e540d5a20480d56b2bc0d543d7b0d18066b0d06276c0cf58f1a0ca50a210c8f0c5d0c8dc8cd0c79bf8a0c6656c20c46c1790c301f4b0c2a593d0c153a190bf47acd0bf160910bd6ef3e0bc8956a0bc281e30ba0c72c0b81d0390b680ab20b4f6c650b4b4a2b0b0697550b046d690ae70b2f0ad3a4760ab5d9190aae325c0a8c73450a5fc19f0a5a33010a52d27f0a4a77040a3b894b0a1b9cb60a184ee00a01228b09f2b4fc09eeb56f09d6ba0e09cd27ec09bc7eb909b9254509a90ac709a0428d0934fce9092677790921e16709035cb708fce3f108f60a0b08f14cfe08ef991708d3048808b404b3089e8a2008970354087aa89b08708e8c087000da085d7a4c0838a5cc080fbe8e07ec1f8a0780a2ca077469c407287a120724f107071f7cf2071e54bb07122e76070a146d070917b106e67e8c06d1ad3b06bb470806b4dc4d06b1e9b206ad81dd06a5ae640694b2b306629a5206461b52063c84b1062695ad061e981f061e6759061143e80608cc7905fb681d05f4d3c005e1a50405ca9fd30596bf59056ee87205680caa05542ac8052073e40518aa320510a3da04ed9bfd04e6610f04be5d6e043c85f4042274690412d7540405ea5103fed40e03f9b2aa03f8a71c03f1a42503f060df03e92cb603dc381f03da4ce503d1844603c3e7a403bd2dc10370b240034dcd10032ed5560324845b030c2c7c030635c203037b0e02fbc95c02ad500202a99c8f029ebdab026c90f402693c260266a6610238fa6a021d4352021d22610219b8e80218432302146a1c0211bd0d01fc5a5601f841c401cdc42401c22c5d01b418b701968104018137cd012ffef50127afb40122b34e011187b7010a0d260108853000d3b1bd00ae4e5000a5bd6100999710009434eb00732c2c006d78710062f58300443662003a3fcf00396423000e5508
  | 7 => 0xffcf76c2ffbac755ff55d696ff306431ff0075aefef3091cfec3d434fe9f3d4afe8ad7cafe77ad1bfdfb2eddfdfa1e05fddd833cfd598c21fd22e52dfcfab476fc8cc204fc881fd8fc7f9d87fc6381a4fc615473fc2431aefbfd2e8efbe34c26fbe038c9fbd2f65cfbc80a9bfbab3b39fb9c51c8fb66914ffb450f20fb158616fafb56fafaf5bac7fae870eefaa97299fa99fd20fa7f439dfa63806dfa5d54e6fa487c64f98c628cf96dc603f90c3653f8fb652cf8f808e2f8c859abf8b2b9d1f8a47367f8877674f88351b3f87526fff843e0aaf827bf4ff7ee0599f7b8aab7f76c8986f739e6b7f67af010f663b1f0f65bdc94f636898af5e2b0b0f5b5ed65f589ed01f55cc924f541a3d3f53fe8b8f52f21b3f50f5664f4d57275f4cc07f6f498df3af43c3cd1f40c07ecf401ccadf3c10d8ef3bb84def355a9a2f333366df2df9881f2da3b0af2cf82ecf278a496f267fabcf23f7953f220e0b4f207a136f1fd1d18f1d32834f1afafa9f18abccff13e344bf1153773f102b5d5f0f0aa58f0eeb81bf0dcd25ff0bb6294f0afe329f08fc34af023b94fefec9b07efdd7d55ef94553eef81f046ef7abb07ef6b1d0cef0abf01ef011d15eee1e2ceee1071faedfa35f8edc108aaedbbb4afed7b5e02ed61451aed5d5b43ed35334ded06697eecdc82eaecd7d389ecb7500fecae679bec8e9c4cec3d917cec2ccb5bec182522ebaeaa4feb8bc0d7eb85544eeb6236daeae2dff5eadce627eac9f83aea794912ea66b76aea5fb6e3ea2db74eea17e37cea12ea76e9e0ed95e99117cae986e71ee9714c7be90ba03be904df32e8fad551e8a18b2fe89d4d1ae86d58c0e8697a42e865cca1e802ea3ee7d9c2d4e7abe4b3e7961124e78773b1e7583c29e71b93efe706bb6de67dad57e669974de669342fe5ec0c23e5d42497e59c6a62e55afad0e55895bee4f11abee4be6e79e4805307e40c930ae3a53a3ee365db72e3473ee9e321d377e31aeedce2e39719e286f45de26e3ea6e2551271e24e9fe5e230cd9ce224ab01e1ffe2dce1dd8a6fe1b24a1ae17036abe16ead40e1514affe1463bafe13c78b5e1279f26e125cf47e0cd20d5e0912ad2e0910826e034b1ece02f0022e0100270dff92e85dfda06d5df673625deeb9712dec4067ede8d8be9de7d2463ddfe518bddf062adddecc89cddaee961ddada7ecdd5991b9dd15eb01dd055ddedcb3b4c1dc8ff049dc8b8b32dc42ab9edbff98efdbf7260cdbbf5c1edba68d78dba52165db536cf9da902f3cda88e041da318931da063a45d9e8bed4d9b4eb04d9951127d980d1c2d94201add8ec85ccd8e2491ed8ab2740d8a29ab4d85465edd81a9de4d7d2edd7d79a8190d799d9ced77d8cefd754d6e8d71ed556d6f8ffeed6e8ea74d692c3b3d67c2e1ed65fd0d4d65c652cd6408c06d615a4f5d5f15b06d5d6a362d5bebd02d5ba04e4d57ae1cdd559544ad5353725d4c12947d4a9cad9d4492097d3c4d22ad3b360c8d3aa15d7d3928cfbd3792590d3766bf4d2c4c2ddd29640cbd24108abd216d4c7d1f6bc87d151b071d10017aad0aca042d0a4d690d09643ddd0633dacd0591c23d039705bd01f7af4d0090364cfe10e75cfc58509cfbb496dcfb8aab6cf3e8254cf125315cf015453ceb2c003ce8fa76cce47f892cde60bf0cde2c7d9cddb8d23cdc3b174cdb60c2fcda5e546cd9d92efcd99f972cd3e02eacd0c5c4ccd037d86cd00bfc3ccf467c2ccf35558ccf2f0f5ccacb704cc8090accc2910c1cbed375acbcaba67cbc66c2dcbb1fa6ccb9c239ccb8a7ae1cb482626cad4c7ffcabc9094caa699bbca76a1ecca466e2bca4408c5ca3c7053ca2a76f8ca20bd68ca20b319c9ba4c90c9a55507c97e2c68c96bcf5cc964f394c9489351c9288663c90f6f45c90bc0f0c8f8159bc886f9f8c87af9b9c861942fc8589480c83c1b78c7b28cd3c77b4110c74e6e45c73a2684c733b9fbc726b8f4c6f34890c6e96b9dc6d853b1c69f9338c69a75bdc63f7a31c61c2484c58380bfc57e1eb7c57702ebc56d824cc5646f95c542f75cc52107a5c4ba05e8c3fc84c1c3c40784c39320f7c359fd68c31f5798c294fabdc27d8fc2c225a78bc20e2f0bc1fd1290c1ee63bcc1bf5c22c177ec92c16809e2c12eeca5c1085647c102b272c0e83e41c0bc8451c0b2f55fc071821ec0639b7dc035c021c01d9f88c001f2c4bfe0da17bfd92e3cbfac9f69bf9a57eebf871de9bf85c07ebf857f6cbf708768bf4159c5bf2c53e1bf0c0bd2bf044130bee6ae8ebecfceb8be9805e2be965be7be5baf4fbe3d12c6be16205ebe03781ebd8a3489bd4473c2bd230eacbd0c1db8bcc38a46bc607ca5bc282994bc0c99d7bbc9f3debb886c82bb51ba74bb0c810bbb05d64dbaf7102cbae1b928bad5f122ba9acc27ba7ea6dbba2b8a10b9da3f00b9d9161cb992239cb98efb6ab9339092b903be1bb8e74fcab8d6c69db8cb2d10b86ddf81b8684191b83dbc56b7c7a1c2b7c50fdcb7b50609b7990ecfb78714a1b77283d9b76a8ae6b70663d1b6c9309cb6788b99b65b1396b63ee67cb62dad60b5d7046db5c9fff9b5af7459b5956646b58b7352b53200e4b4feebb2b497b638b492b7a6b44199ccb43e201db428085cb3f8658db3f1f904b3e91400b3967130b3815384b36bd38fb33fb5e6b33e113fb32bf29cb2caca99b2a4c9f1b2a137ccb29d3116b290556db2781675b25757f3b246a442b21bd7b8b185090fb17844f1b15f605fafe15165af86890eaf6601b5af58134eaf18874faeb8e92fae986153ae815902ae01c25dadbe4244ad98465bad8e36d2ad78c84fad777061ad4faaa9ad3fed46ad2fdea9acf41a37ace1b2bfac8f65d8ac7f88ccac7f4a6bac533c3dac3acc29ac35061dabca632dab92dcbeab43977bab2f9c71ab23cc2caad99956aac1b727aabb58e6aaad5502aa9598c6aa6c5addaa26d08ba9d69ddba9b66f75a9a906c4a973d0d4a9651d29a962d2bea91ebbaea8dbdfcda8d63364a8ca0b2ea8a5f5e2a8a21764a846ab8ba839c092a820ad85a81c16fea7ea3b9fa7e60662a7cd8eaca7b63a14a7543111a73f588fa708234ba6fb4e5ca6e9c919a6caf9e8a6c5c728a6b94e0aa69acb24a697cd37a6807b4ba66af641a65fdf1aa63dfa03a63c6cfba5fda8e0a59c6d98a571b4f4a559ae8ca54eaf71a5468a2ca51a3509a49e5209a4581fc1a41ae79ba3dfbda6a3c2a261a3a09bf0a3970bf4a37a7d66a364d507a33b5493a3360c0da2cb441fa2bf917fa29dca5aa24e8d24a2387ffea1eee08aa1cfbc44a188d831a1774f42a131e66ca11875d8a0df62c5a09011e3a05c337fa03f928da00726469fea31a59fe4af449fcd32449fa3d0359f9a30459f31141e9f0863159ef65d459ee83bdd9ebcfcc49eb7eda69e7a94449e7229829e43606a9e4348189e2fb66e9e1799039ded1eae9de786839dbc94b89d9ffd3f9d9fcba49d9cc9699d8037be9d5d7c0a9d2969fa9d26caba9d26523f9ccc88539bf7f9409be928a39b5d44739b41e8499b3c3ce49b2b93fe9b19a0869afc53c19ac5f4eb9aa2becc9a9fdcd19a95143b9a94c8cf9a592e2a9a3ed7679a32131899e6cde199765f6499117b46989b6a259898c8eb987c0376985ea8ad982d8fca982498789728a9ba972187969719662c96fc4c2296dfc28f96c30e15966e6557965a47159637338e96102d0695fa005995a99711955dfb2c954158dc9540a187950f46f09504df2994f9c669948c1b519487f779946f11ac94693d2a94456ad493e2ac9f93c3f701937824fa9345d0139329354a9319e3bd92f092a992cedded92ab337e929653de924f71e9923d4638920b9bd491faa55391d8741291a850e79189b45e917f3c4b916613c991603c0a914673999134537690f95e2c90de773e90bbedc290b6d3e690a77a9b9091155a9081472f8ff982918f9583158f95478a8f8d8a158f4b2dda8f36b6878f2f36ed8f1c40d18ebb24418eb4d82c8e8c450d8e5e93d58e5277e58e48c3f88e47173a8e1dcd668df025758de18e7f8dd3cbb58dab440e8d3d9e3a8d2c8fbb8d2b8e178d14cd798d1446608d0dc60c8d0b6e388cebda928cebd4a08cd001088c8bcc8a8c82b3dd8c77298c8c70bd038c662b418c05805f8bd332ca8bc6a21e8bc385288bc1ec848ba34ffb8b90de0f8b1467628b019f738af52db68abe40a18aaab0f78a94585d8a7ad3c18a5b087289f708f089e49148899d9b9a894f49c688d938a588a87649889664608878a4148874b89a886c138288407d1587e125d787d5a60987c518e687535344871c982b869e30078647329685f6d93f85e7c5e285dcf70585b78b04855b544384a9e964848499118469a4b18454cc2f8407cfaa83efe60f83d8273c83c7278383c046c783a8262e8363b4e28341326c83407b26832295e38316f9ec828ec7d6825a555e8229f6df822834f8820e44c781e3e12881a47b4381a0a70480c56f8a8031a7db8023e29b800546127ff692a27feb596a7fb0e7fa7f688d187f4df39e7f36654b7f1e1f587f0ca70e7f02fcff7eec1b187ee2bf277e9c5af67e9be6027e99d6497e77ab297e7609f77e4c30077e37732c7e0ba57f7e07fa7e7dedcc817db3d3157d88c0517d373dde7cce09997c9d8adb7c99c6887c2881657bf794a77b5235e27b36dd377b1cd2de7afcfa237ab9307b7aa1c9b77a9bb9577a8bb6207a792c6c7a7903dd79f6134179df868779cc0515798a9b9b7926ed96790d6ce078e90f3078be568c7868f5a478223cde7821961b7810d06077d2a66b77b28f02777c7faa7775d88a76c20c17767f7922765124797650a272764a35e976421d0276029d1b759b93b175964e247570e743755078d47514a3d77487bf417460a57e745888b9743102af742a9626741492757412de1173f3125773db46fc73da5bb473d081d673a43738739a8d1f739a8044738dcaa77302aacd72a796ff7294464f720f3a0971b0e21371a2757d71912ff471903f457174827e7142d81a70ef073470a1afb97016c59a6fecbd7f6fa0dc036f9e9ed76f64e5896ecc83d06e813ca86e7835966e2806906e213a9d6ddc2b166dc162ea6dbe701d6d91e94f6d19f40c6d0d10a46cfd2d316ccfbebc6c838c326c7f172a6c6e6df76c5b0b3f6c00d0c56bb3fb766ba7f9496b96fafe6b9083636b8dfe036b5815526b237d206b1626e66b0a6f106afa54496ac1adcc6ab847746aa413196a9ee8706a81f0b56a5738116a4101b769fbf72969f57ce769ce174169c6f3a169b26eeb694205fe691685e268f95ca368daf56868da202b68c33326687f48ad686bcdbb681490ee681074eb680aa15668062d4f67d499116764a0e46742e0a967383b826722663b66c5db3966a39363666ee9746609475765f9d756658a2c3a65796730653d0441652cfd176518959f64b6240b647fbfd7647d98df6455cd596445661d642e52eb640a2d3163cde8c763806372636f35ea6324b6eb631f67af630f638262f997c062f1e72e62da2bad62d9cc716297cf72628032736263554762426e8a62138fdc621048e761ee34ae615c0a3260fac26260c8af0560b1516060aedad4609b84fd60782faf606f35226022cec76011171b600fe4af5fd217435f8554785f03f5005ec6c38a5ec454255eb61aa45e7be53a5e7541e15de784645ddd95535dd86b845dad463d5d92c0dc5d0fc4245cf8c0075cafc0285c63fda05b69b82b5b4fcd635b4b79a65b13b0d05b1206d55ae4caf859ed7a1259d905fd59d7221459d7182959722486596d7a96594a186859282c50590a169f59042c9c58d4074758a0f9dc589fcb3658825d53586b09a6584c7174583c0e545821b19d57b6464957a9b21a57a5fa5457a16dc75789be4f57519c105702aba056ff9bd556f3d88d56cee46156b6372b56b3bbf056502ac555a42a145599347155852bf95581722f5566ca4c55577d4b554b20da5543f2c65536f70c54e3ec7f54d2cff754c2896254a1da4c547e07f654730d325470a92e543534475430b0f753e905b953deae7353b6995853b48690538409375371c82a536c62d55361d26c5332fd5a531dc839531810bb5306455d52f90eb2529a9536524ac91452497a7b5211113451cfe1e651be5b7751bb09645173c7c65163f43d5146764f514009c6510c220c50c89b0750c86c3a506da3f2505dda7a505c28a050516a6a5048625a4ffb43a94fd149df4f88c1614f5aa6a24f1c358c4ecc849e4ec655b34ebee0a84eb3f9664e499bbb4e3a386e4e351c634e2bcab04e28c2974e1edf034ddf56054ddbe8cd4db20c654d59dc584d228c9d4d168e1a4d0683404cd59ffa4cd310a64cd2c6af4cc469ac4cb430d34cb345574c9a1e334c8ff5524c75abc64c5a0e784c5015664c494a0c4c3cce2d4bff3f404ba6c5a44b4d04844b3a3c954af8e0434ab370e34a9d0e214a93a5944a73d5104a5e560a4a1d2e6a4a0f803649f4733d49c19c1949b6184d49ab9029496cd5ca4956083e494f27ce493a4f4c492115f548ea035448cfc25948633758480fc7e947a30a0147925650478bf066477fbe504754040d474b47cf474805a8474560ab470dd3f446af9658469910194673aa154631d7fd461cff7b4594bc4d456f36d1456ebe47455bdba1452f26b54517f27d4500a37344fe053b44e5d7284464395d4437d9db443376bb43fe930943b9070343b08f944389330f4383ce3943386ded43212a5a42fc263942e6a12f42b18721427440e642662089425b6336425a7031422f862c42266ca8420231cf41f23da241d6624c41b7c5c34155ad98411626ea40fdf0f040e9643140cfe80e40bf26bf408f38ea40834490401954e13fe27d403fe1b8253fa004df3f75773e3f56bc7a3ed7c2103ec7bea13e80894a3df2effd3ded7c3c3da70ea63da6119e3d8da34f3d8d886f3d5dd7683d3842673ccb22be3cc52d6f3c47ebb23c47006a3c2441fa3bedf9e93b9158da3b8e27813b642a0e3b5742ee3b5570003ad5a02c3a733c433a2ae3503a04a2373986d131397986613941736c390e546f38d6cdd2389f2a7d3825b1ec380b438d3802c9da37eb2c2437a73eec37a27fd3371b87bf36f4bd2636e49b4036b07ba836adbe06368b6f013670612f365f8c08365b60dd362c0a3c362b14d33618d111360b086a35c55dc23570de8b35074b9b34d961ca344f5f89344a68a63430c300340f04ce34039fb433e792c333d76d55339b14ff338277873375f5bf333823fc332041ff33099ab632c1426c3285a96a3237151a3202bc3c318c1e25317b753c313a6146312d18d53124c0b530f9868730d5642a3090b163308043753077460c3009700b2fd5559c2fa66dd82fa4e0382f9ce2462f6688de2f327fef2f2684d42f0520f22ecd42062e7650412e360be32e00362e2dc244a92dbbd6152da378a22d62abf52d5193f62cf024732ce948ab2c5692ca2c4db9cc2c1c57d92c0935032bf5eac72be0966b2bb1c1592b64ee9c2b430c322b3e36372ae0fe752ac691bc2a6faf572a6f9ff72a68b1d02a2e1a092a1a104929d91cc029d2d4a229b8ad00298ff14e291720952914b2e0290273ce28dd955d288405a7284fb0352849120d283e5aff281ad31127e1512127e05f3f27cfef8d27c8e48327a91934278119f52732a20a26a9ee552664b2532646b3cd2645103a261770bf2567a0672521537224a97d2824a16406249317e7248cab5e2430583a23d269e223cdb588239b9dc1239a6b55234800a4233b931222d28601221f8dea2212f74b2211e3c121dd915d21ca3264219f3b01218fe85b218b3fee213225c621132c48210d9e9220ef020920af0920209072cf207e4df02021ce00200583221ffcd5911ff663051fd4fdef1fbdf19a1f6cbd111ee3b8051ecf90071eaeef3e1eacb3841ea646fb1ea05d0f1e9a16bc1e5e74541de5e35f1dddebd91dc341b31db7c5901cfcab2c1ce9fef71ce2fd5c1c6ea7e41c472f471c4267481c40eaad1c31aa3d1c2c92e81c19a1a01bf234981bac38431b986e301b901dd21b78a2e11b5c69811b03054819fd851819933e2b1964bd88194e1ceb190bf8d518f7644718e7c19818e15de518cd3fbf18b875ef18837ff9186c3317185b733c182fa12f18193f9d1802aa7617fd93d817847b7317693519172f1a8b172b0cdc17298540171fc991171ac647171a15d7171963ba1705a89b16ec591216b8fbd61673b67e16503e6b162bf96c16258ce315ba0f5115a3e07a15806bc41576051e154244b01520b72d15181413150faa3f150b6d1914fe4e6c14fc9a0814e0440714c5c46914c20ab0147e40e9142b092313fbfa2c13e37b0313d86c0113b214a713abd8d013a672f8136c37791330be7b130ea99b13083d1212faf98212f1a77d129340a8122986c41206f3941205ae1911c4bf1411bfa309119e1710118d186e114a509610da44e710d24251108e88ff108a078c1084e3ff10740325101e32980f6ecaff0f5fb2b20f2485a90eddfa720ea9d8d20e90e8dc0e7e07c90d6d48290d5c826e0d3a3a830cf54b060cddafcc0cc444320cb093d20c8f1f3f0c8263b30c5484960c1a94920c0c9f0c0c02d8860b8dcf100b60a7450b570bb90b524f8d0b50bbfb0af3e0840af024ee0ad28c4e0aa882e30a9e7f9c0a9c2ae20a7ba7b30a7a3f6a0a299c1a0a2396bf0a0d943d09fb46e609d7fb3509ac2da009aa30160934fce909323e01091d5cf808f7960f08f60a0b08efe94608de03a308d3048808c10a1708b7d3fe089e8a20087c7bb308587fd2084e5cdb08495cf60823a4370814d1a307e457ae07dba72307d02b3e07cf7f2c07b143ee078d426b075cef9907438da90736f1930724f107070ff02106bfda5906bc764206b1e9b20674f769064f99360626c03806000d2705fd1c7f055e85ad0530ee3e049cd67f04864c44047d5ef9045a6eb403da4ce503c5c93d03c3e7a40368c1ef03558553034dcd10030c2c7c0307e57502fbc95c02c8a69b028fefa60273266c026c90f4021dc58402146a1c01968104015232f601180f1500db824300adbf110076dbf700732c2c0062f583005f233e005d7444003964230013d7a4
  | 8 => 0xfddd833cf739e6b7f55cc924f333366df23f7953e8697a42e71b93efe706bb6de1ffe2dcddaee961dbbf5c1ed4c12947d216d4c7ccf2f0f5cabc9094c83c1b78c16809e2b5c9fff9b3f8658db3f1f904b17844f1aac1b727a846ab8ba6e9c919a66af641a03f928d9fea31a59e43481899117b469329354a91d874128df025758bc6a21e8b019f738a7ad3c18a5b087289e491488753534479cc051577d2a66b7142d81a6ecc83d06ba7f9496b0a6f1069f57ce7681074eb630f63825dad463d56b3bbf05581722f54d2cff75361d26c47a30a014464395d3c47006a390e546f380b438d362b14d334039fb43077460c2fa4e0382f327fef2645103a210d9e9220ef02091ff663051db7c590154244b014fc9a080d6d48290b8dcf100a9c2ae208efe946084e5cdb03c3e7a4
  | 9 => 0x9329354a
  | _ => 0
def PT_I : ℕ → ℕ
  | 3 => 0x4433200004434200008021300008021000004430200000b33100009e20200008932300000c30200000230200006b3120000a231000006122000000533200005433400002632300002b3230000753210000a23300000a2340000016323000024320
  | 4 => 0xeb7400001016430001f632400012d3120001933210000323500000a13320001093130000db6420000763320000043120001c93240001b43410002862520000ea31300019835100021d3310000e83200004433300000017420004f23310001683200003e622500015f73000051121300012330200011c30200003020300017032300010d30200016832300013d31300006e32400006931200006331200000174100015533200034f25200001f33100019f2320001b43310000083020000e83400000063310004b53310000ed30300004e3130002e822100006133200004c3130000fc31300012f34100012b3320001043510001973320000123230003b33130001003410000be3210001e13200000dd7300000db7400005623320000ed33500008930400016834200037a32400015fb4100015f6310000363510000a13520000dd63100042f31200027320400001d2120000a531400003330200001530200008235000017035200002030200024c3100002763500002fb3030001373500002d62250002af30300024431200000a2200000333240002e03140000ab3100001d42410002163320000203250002e031500017822100000c31200000730100002b3120001df33200026d2250003ae3020002bf3310001c93310002933230000603320000603520004903500000c424200003e35200002b3520001003310001db2520002603230001a73320000a535100047c64100019425200015e23200019130300029b20300033b3410001c734100022c31400005025300024d3040002cb3130001d930300048233100033c21400046a3320000eb6430001573130000dd6320000db64300020532300031f2050000a53010000ab3400002053250001e932400012f32400010b3200003012040001e33140001e13230001e63150000df2310001d93130000eb7420002b93410002b83510002733230001ef3300002ea3140002ea3120001933140002483040001973120001522350001803210002443230000e525200015fb420000803200000793210000a93020000a53210000603420001643230003b43030000016430003b13210003bd32000015733500001124000020633400032c31200003f2520001ea3120000e92350000d921500010d3240001d733400040d31200001832100024830300000225200011031400031b3030000ed3310001b53430003143320003133320000fc3140000323020001d72150000eb64100005131400005e2040000b233200015f7340000e833000008934100007631300003631200006e31400006732400014831300013c3310000dbb1200015e21300017720300012d3130000db7410000203240000123130000dbb130000443210002e13310001e63120000dd73400024a30300010b3210000e133400012e2240000793040002ca31300000164000001f3200000b43120000503230000a73230000f722400017235000007d3230000d62020002ca3230002603020000dd0000000db0000000803210000513230001017400003f233000006e3210000403210000633130000952040004026430000233340001aa31200022c33100002132300022b3020001a731200008720400001932300002332000026832400012f34000006d22500015f63200017e33100001232100024732100000c3520005053210002993020001cd3030000073510001e930200002c21500042025200021d3410001df31400030f3010001ce30300025d3020004c0323000001000
  | 5 => 0x132100023a3320003e4361000220332000027212000418331000089b420007466540001ee3510000153520003de3140006063100005302320004063340003ea3500004923600001cf6530000433120009ce3130001f93610006db34100052335200022f3210000272510009bf33400049f36200090b3040002192600003ef31400047c2620001643010003eb33400051135100035762300062f3320004fcb510003da33400048036200008120400059325200099e3130008422130004fd3320004fa3520003cc31400082c350000102340000aad2500003c93130003bc31200057e3510001ec3320006963520002cf3600002ed3620008b13400001e93320009993210005722520000093240004d436400096e31400047d6120004fc64100000230400049ab0100035e2410003732150001d73410004273610000d832100011830400048f34100021924000094d3310004af3520007e23140000112030003d86410003983240007467520002453310004172500007216040004142600003803230000ef2320004893520005e22210005392510004843520000d87510006433500001da3210001d833200088b3420001a83030007216030002a63510004753640003543500003683140000c53210002472310000fc3020001843610004643240004c923200003920100058233200084661000031b361000357724000739313000a056500000cb6120008403060000af3210002cf3040006846010002247500004653310004112210003183520003f965300013e3620008ed32400001431200053c3320000f16420000d8640000133332000208350000b6c3320003333140003323120000e87120003de3510000523410007ec36100011436100014b33100011a31200028d22100010d3610002247230004522520008cb32400012433200019d3120000c420400004b3020000cb7130001d9b5200023f6020005ce3310000673210003b13320006463100003d870500038ea140002eb3120002d03200003ea3300002473210005b46430005b134000084b3600001d9b540000f234100089f334000684a010002e931200099a3500000133300003d37010004653610002723030003eb363000228321000bc13600005816540000bd33200009f2200003da3230005db6540002c232400005c2130001d970200046b3610003cc3310005cd65400027b36100018975200084030500036525200037a65200000b2400004ed3610002a53130006a42610000123030002a233400045136100029e3140003ba331000267361000ad020600013b3120003072610007bd215000a9720400028233200014622500015d33000026b3230009f0206000262316000714303000b2fb1200025b3130003543400000a93210009993400003543300003683510006b12630003ea32100024b3240003493630005b47450000333610002f433100089120500024731400035f3430001aa3010005db7520005cd75200068f25300007a32100000c3620009993130000f17510000a33200005206540001ec3410000e87520001e93510007ca3120000e5752000b0f3600003333610001f83030000d8b520007c43210005fe26200062825100002d3030004b734100005e3320002013150003253610000ccb100003213530007e02020007d73350003313310001f93140007b43140006572630001693040001d73300007143400001e63140002363300001ad31200049a6540006b123200003f3210001e23340005e13320001d53450001c93120004043620001d03250002e93310003b66400005c032100069630200077a33400010f3210009e3204000089b530003ba3210001ba3340007703130000f73120002192030002c23320001833610001af3150001ac334000b083600006032320006de2050000ef3210001633610007743140001a03350006a2314000089b540003072320002a73510000dd3120002a235300044534000018333200064536300052075300017032100016932400013536100014b35000027d32100001922100015831300097e2050002073620000422210003072520000ccb1200026b35200015131400058d332000390361000262351000700341000149324000648341000a3f2030005683310001e52610001203420006db3310006f331500049e2430004f233000024a3030001373130004286540001f735100011833400008f3010001d732000012832400001732100021a3310009b03050006c67400000d835100011a3140000853010009b030300007d3010006c733100010f31400010d31300055b2520006bf3310000513040002bd3620007a27030000272610000f73130003b66530002ea73000084b3050001e93410000f431400021036100048f3510001a136200043622100005d3420001e43320001e43620002053310007472300001c73420001f93510008fb2060006a83340001d73500000d63140001d73600008a030400009b3610001e23530000c531400015d34000035a3510008373120008c62040000ab323000b4b3210001d5324000bc13500001d03420006813340003b664200064334000050326200018e3210005d42320000803410005b821600039822100006a36100084b3030001af3610001ae35400063b3310002947510000523610004653510008b720500007d2500001743400006543340000653410000ad2510002442610008a72050005b4b500006253150008b13030008dc3400000773140004c926300061f34500019036100007031300006a33200088e205000a5922400005f33200005b3210005133610006013230000133600005207210005fe33100004c31400004b3240005053620003bc242000a4422400014b34000014b3600005dd3300005cdb1300025b3120000433160001583510000d87420005e83320006c6b5000003832500041e3210000353150005b4b510000c97530008043030001513510004283020001e63310002ea6530004623600004f23400000213340005b13300005cd3120001203320000173130001203620008133600005763020005c331300001132400000f3430005db31400000c32400013735100044e2630005816100000f43310007112200000ba22100012836200038e6140005a931400070a2200003bc3310000b42020000a830200011a3510000a736200022c2500001143410005b83350000ed20500010f33100010d3410000da3310005803350001043610005082060004ed33100019625200057933400039d2200000f73510007ba3600000fc3420009633420000ea332000580336000bc13030005483040000b725000088fb120005c23140000d635100055d3310009113610002023130000cf3310003577530005343320007db2060002233310007362500003f42620000ca3410007582050003fe3520000d43310000b33520007c620400034e205000089a4100051e3320000b23310005333130000a321000008033100008036100005d3520001f2320000109231000b96b50000a1a33200005e3010002a02320000963320003c826400023f65400075b3130005203130006f92060002ec24100006533100051631400006536100052a33500012a25100047021500007733100021130100022465400050a31300030e3510000703510000023600004fe3130004f9313000722351000114351000aa22610001023500003247510004f431200010d3510007293210000272320004eb33400071f3210003fe3230003247410000d436100008f2610004be25100004c36100032e2610004b733100029b3300002ea7500000453620004ec31300067c31500007d25100005e34100003d3510000473310005012250004b43340000d63310005206500004de2210004ac3340000a43510007322040000c536100002136300049e31300005c2530004963410000253200000b122100049031300013f20300048e31400001133200000c35200097b30200043432300047e31500047a31300048c3120004723240009643210003e33410000d03130003de31300064e32300014b33000032e2620002b22600004793120007a2b2000076733000045b31300067c31300007b263000bfb2040001793410005db71400045131400005d36200046633400044e3210003f4261000b2e3340000f2361000521b010004453340003c722500044431300044333400067b30300049230400033a3310003e331300005c2510007ef25100080936100006233200082e33000028e33100088e2240004fc7020009113320003617210004253130000652200004d923000001e3130001896430002ed35200041d31400041b32400003d33100041833400017b360000412313000a2c34000040c31300040a33200038e21400009e30300023fb210004023130002b726100041b3260000233310005d831300071435000000231000031f3630004183350003fc3140003fb3130002af26300008a3200003f03340003ec3140001c923200027f2020000f43010001ec3510001e93610003ef31500097a2610002eb3620003ea33500028626100066e332000aa13230007c8330000a9e33200059231200031531400017d3150007143600003c83130000e86540000e56540002f13230002dc3510003da3350009b03600008466530003be3140000c53010000d86430003ba3140006573310005c43340001843410005143040003043040003b53140003b43150003c73140000cc6530000cb6540000c96540001f73320003be31500032221600008a3300009b032100039f31300039d314000520b210006092260003973310000f1643000393313000204251000361b14000089b5100039832500037931200057c3030003713230003703130001253140000cc64200021326400019a3020006513400001a533200019e26000019a26000063e3300003583340000592200002a23030003dd22000006632100027070500051433200016933100057225000034c3310003f9b0100012f20200035a3310003473130001843320002cf3030003583310005a322500081c3020000cc75100089932300036c2030003393140003363230003d87020003d37020008093320001f734100023136200032831300032731400032531400031d3410009e23320008aa2210005353130003143130000c826300030d31300074675000030b31300000c3020002ea6410000153420003063140003053310003043140001543320003273150003023320003253150003213340002f73130009bd3240001f836300035765100019d2630002ee3140000c9a2000019726100033a3610002e43130005cd75000009b2310002d13620001383310002dd3140002d73310005442060002ce3140002cf3500002247100002a633100008325000033725000024422500065a7500005463320003393130002b93130002d831300016b2630003246400002372060005db7130002ea7400002b331300028b3100002b23130001642610002ae3230001ca2210001d96030001d9715000b2f7400002c2325000428b02000af83600006c6b2000052b34300038e6500002993140002b131500023a231000270b520002102260001c13210002913140003876500002a53140005de2030002b42500000d43510004fe2250004fb21500028131400013b26300008035100027831300027733400002d2100002733340004313310004de22400054b3300000ae2620004d2215000357b020001253510008b13600000b63230000f62640001c92310000122430006683300000f32630002483150007772210009353300002413140004ba33200088fb0300023231300022b3310008ea3230001cfa040001c12200003dd32300020933100021f34300066a2250003db25000070630300047520600005e3510004143510006d034000046f2160002533030008d13340001a33010001183640002063210002013140001a13520001d9b5300045a2360004103130001033620002103150001ed3230001ea3130003b03230000cc6400007f93030002013160005617500001dc3450001d53040001d3314000b1b3210002eab020001cd3310000762610001c33140003fc3130001be3240001f73610001bb33400069d3030001b83140003c633100086d3140001b73130003c53310001b53130001b4323000957b310001ad31500069433100012e2050002946400001c03130005763520005db7500000ab363000089b0100019e3130000482530001ba3310001172050001983340005f93030001793310000f23310001b033500019031400018f33400010a2250003983610008413230005573300003e720600083c33200005d3320001242310003972210000272630000cc7410001863240000ca35100077e3400003cf2460005aa22500016733100008970500000625200000126200020a2400003a72200008e820400037631300016932500042131200014a31300014932300055b3600000493510000d8b510001473230007c13620008793600001433310002f83210001213200004a675000013e32400013c31200012f3310003912050005f830200012232100011e33100008f2250001693050001193130000d8b210003413610001023600000e5b0100087625200010a31300010931200010431400069975100010131200011c3130000fb3130001193150000fa33100036d2250000f932500034e2040000c9b010004cd3500003543210000ef31400008d3010001093150003602360002e73030000df3410000dd3140000da3140005b3313000bc43410000d932300007331300081c36100034d2060000d23340000cd3120000c33340004407520002e13210004fcb020000ba3340000ca30100009b3320002b63030006c23210000b53150000b33230000d87410000ca3320005983610000af3140000ae331000089b520000aa3310000212260000bf3320000a63340008b13500000a132400057030300031621500009d31200056b30300009433400032400000045d3320002ff2150004fc6430000a13230000897130000ca36100039722000007e3230006663500002d22360000d430100000235000065a6200005303020000593140006c67410000543240002b12200000513410002b82360009582210000453240000f423200004331500042a3130004163310005dbb140000383240000353140000343310000702240000333130000323230000153320000da2320000433130002af3320000283310000233140004fc302000a9720500001d312000af523000003832600001431300039e75000000e32300042875000000d33400028221500002932100029633200002133500000032300061e3410001a13240000183240000173140006c13340007de35200001132500082c360000a2e3600002203610006b73140003c9312000b3d6120006b53130002d633100026122500029b34000055321600001e3210000d873500043134000044065300001f3230006983150003b43120004c721400069033400064530300068a3350000422060004c631300029b350000073232000428653000b853130008643600001e5251000bb02050007913320005c23320001c936200023f000000bca3040003d8b020003d3b0200021d20500008a3400006cf22300043a33200033b25100035a3610006603240002112350001b734100022400000052175000076f342000b832050005617520006403420004852610004213610004203320006a235100044c302000638314000b413140001ef2350002947410004fcb520002623120007393230002642600003d36530008823140001753320000d87210004ae3130004c02040001cf20400060c3240002093510004c926100016a3030001693320001c2221000764251000b3320500007b3230008c1340000a7e321000724332000b9f33100014c3420004be2610007b73520000f833100065a75100039e6530001a02060003c23320005203210004fc74000038e6530001432210003bb3610009d32600005033410001f53210005cb33400038765400057636200019d3320003577030000d13320003d83020005be3140003d33020001890000001173630005b63230006e13520005ac36200064836100039f3610006d43620001033520003ed3030006c53320003bc33200015a2050001572360006c13530002c03420000f933200016b3320007943400000202020005ab3420002a73130003ac3320008133040001793510004407130001af3120005f02040009b03040000bc30300029231300056173400069035300056a33100083565400068a31300044071400055733100070f3600003533620006642050001843510005553240000a732300013b3320000b8302000b0c3210008532320005d4261000791203000835710000135351000174303000428b2400061a35100033b23200010722500005232300049934200034133200016c3300003d63230000a43610006603520001123210000f832100052625200049230300038b3210003f975000009e36300052a3340000883610000e62050004407500000753040000e86130003852600000373320003803130000093250000df2060000f10000005b47420006383510006153600000f333200051d314000a912400001513120003d8b52000c232040005173140003043610000e80000000e50000006a435000016930200051131300076d3030000d8b5000050a3140003072510008c62050000133120002192500003ab3130004fa3230003d8b530001cf75100005d3020000cb0000000c90000005f83410004f63130002812250002233510001d970500009333000044c31400075120300005e36100030e3320000bb3320003b67510000eb2160002946420005f2351000a6e3300002b93610008403300007963310002313320004b032400068a3630001e33300004af32400088f74000007b2050000093230003d87400001897420003d37500002a2363000846a1000029e36100001222400045d3620005cb3130004c92510004773400002913310004903140005be35100077b340000b0f303000a53313000bc134000046a2130002ed32400037a7500000cc7310004843230005ae3320002cf3210000502250005a434200004c2360003db2210005a23520000e735000095b3030003c135100017b321000475345000a533150004502130000e5b3100061a36100046b31400016531300029b3600006b12510001ad352000464345000052351000035236000224613000b0f3500000c9b210000f16500001d960400018f33100088f7500001f73010004513150003153130003b0321000b5e6100002533600003d8b510001e523200095934100018032000043d33200000520400039833200043a324000593251000555352000b6c2030005cd71200043132100089120400016333100042b313000b0f30400042832300037d332
  | 6 => 0x184b1200000132100017b20700018db6300032920300045026200034d37200003a624000359e30000098a5100022c37000018476100030b3320001d131200011c3700002e83700004f6b14000068225000465204000376b1200047260200023d3400003866250002bb33200028727000020e71200030e37000020ea410002ef7230004a43150001a03710002233140002b53520000192200001712070002f3250000176b140004d520500050331300014d2430001ad372000220332000040b4100027b3600004623700000f56640004ff3130002177140004167600001643700004746500000b73050002a83640001623130000c832100061c7030002a335100046a341000176b1500053e20700039321200049d7500005213050000bc21000044d26100010932100007d70600000e6060004a23040005d726000001026100046125000006c26000056a74600038534000007b37000020334500027e72600015f3600003d575300014070600025b2060002142210000797060001a730100033d34200031e3710003866640000dd32000035965300055935000023922400016a2500003c17210001076410001257030001f4334000156b3400026c62600027ea030003fe36200026827000019b3120000147500001f03450000cf6540001553600003e770300024f75100044a3520001eb3130001767620001d1a4200019b23200014837000014eb6100011334000035134100011927000041234000021f36000000bb120001e03130001172300001444040002763120000f1343000238370000156b3100047730500032c312000044a610002427530000063320005cb3050001ba2030002793640004612600003c17630001dd315000070340000145b620001e12600003e63430002ceb60000144b510000447520000c06630005cb37000014eb630000ac2320004c73230002171010001b62050004e935000013e27000027035400030e3050000822600001d034500047d206000412263000139b610004c3207000359e100002c2252000144b53000176634000552350000229a050000222230005887520000cd3710004b83340000b73600001c73240000822040002d574000013027000013a2700001c53150003c576000022175200027f261000139b6300011d32400005f3400000c433100006d3300001bd3130002967130002167610004ce6030004042630003867210000927060002f53720003c57500002ef7030000a46430000a26630000c770200050e3020004ab334000126b13000442350000125b1300007d2030003063620001b73340005e635000009f70400009c6520001f17600000fb37000009b6530002b473000020e752000378340000099664000336321000184b420000986530000b73700004a23130005b836000022f703000126b14000125b150001483500001bca030000dd32100042b3210000eb22000053c204000005a5200045e25000032c302000001a62000161342000498334000042202000112b310002266060004fc3400001fd7630001b037000016f321000359e540000017600002d22620003cf30500021822100005c3020001833620000bb3310002082700004a52620001cf2240001103700006162700001e93700000796520001943230000dc2210001582130003d924300028f372000392370000112b340000983610000b932100061d3400004873340000a73310003733620001fe350000144f4000010db640003e63520003ed2600000fdb120000b934000004430100058632100005a206000359f4300045a37000056ab600001257240001933520002f1b610004773130002233610003fa37100012b3610004723310000f5b1300063a2600000f570400059630400047032400052f62600064136000026cb300004dc260000359f5000037f70300017b34100024122100000b3300001b727000017673500048437000017d34000024c2600002ef6650002123610001283300000f5b1500024c23100037f7600003a03040004cfb200001c07630000eab6100006c2210000f57050001812310001593620001256230000be2300001bc75200017233400010d72300032e3250001063700000cf6500000422210001a23030005b9360000144e410005bce010002033740000cd3230004a73300004a62030000dfb620005c73040000d66030002a037200000b7600000eab6300007b3210002902210001eb21200049536000052f7560002d933100004465300005332000044d25000012030100003d6630000953030000832040003cb3700001f43630000673600000d2b340003613620002b03720001643150000dfb630000cfb130002d566400003a72300005c371000158262000044a5100030321200010d6210001b0340000184b320001a176300044827000002a6630000f5762000044613000434b240000882700000c437000024c261000184a320000d6b620001112020000d2b310000c7b120000212300001a63720001373700001962600001ea370000242b600000483310003c237200019127200055737000010b32300010b20200022236000038827300010526000023d36000023020200033a34000014c32400004b2600002c266400021b71200038326100064626000010035000010b21300058261200023f3720001473320002167210000c7b14000044b6100001a65100001865300003233100043331400045a360000359f4200051a33100001465300001265200030922100014450100014131400018476200000e6240000a122600013e3410002d56520000aeb210001e62610000273300003a035000013a3230001493520000dfb6100043331600014735100054722000053c2600000463310001bd35100040cb640000a4b6100010d75000009fb140000b636000063235000006423000021f3310002c870300041e2600001a93120000046530000016530000aeb23000099b1300004471200017f26200029a34100014410300009c7610002b472000043d3040002b476000012c3310000a1221000082201000400b62000092b630001846600000987600000f03300001cd24300009fb160000157030002c26520003fdb240002c16420002e3210000144f5300012831400005b2300000483240002bf6540002b52210001257250002ef76200009bb14000355231000099b1500046520600009c73000005c22100005a2030001233140003643300004093140003153400001b13410000ea7060002b46430004953500001ff22100007fb31000092b6400007db6200019f3210001445050004113500002492620000bf221000144f0500010b203000032325000079b6100030b37100034a61200011631400011531500040931500028265200019435200056a7030003a835200007fb3500032925200007db610001b42510000b836000031122100015676400010d7240003c636100035940200026bb6200050e31200002aa50000079b6300017672100019834100038676000022826000009f7350000252700003bd272000462360000104314000020321000587a30000192312000156a200000422030001a32610003591020000563310005886600003e333400004e30300028e6250003276040000bf3300002d57510005b13300000fa3450003da31300000710000017b3640004637360000463420000392100003d63140002c17560000b135100037935000011b221000144e4200009f63400012576000023d33000038d20600018f27200032e3620001b13710001407030004682500000343310001723530002a13260002b47560003da3150000ee3320001c233200013f2620004453700002d57600001bd3610001d233000012a3500005413500000813210003ca3410004123600000e93340002c1741000044703000181261000040b6300055d35000003db210002bf75200053676000010db310005593600001b224300003ab130000dfa05000359e40000185260000044762000463b2100000c70100044237000038e3610006073600000ee34100025133200038421000024f65400009bb21000150b610000c430500029d2310001983610000dc34500008921000012f32100011b22000002ab120003cb312000098b410000d4212000040b6400009726000019236200003db24000026b620003b933400004470400003ab150001a32620002403510003be2020004347520000972700002532040000b43300003c233500032560400052e2600003b920700063a2040001243720000d920400033a3500000cd31400040923100002ab1400017d37000028e761000111272000359f12000153361000112761000193362000144e05000026b640000da3400002c27230003a933400064137000014c35200050c3500003c037000062f33000001ab2300016a251000018b6200039a37100034d352000015b1300014636100032e324000477304000002321000145b610002827560001445020005826040000bb3250004863300004ad35100000eb130001d237000012660500024b2320001c93310004e73600002216540002753600002e836000000cb1300014135100012cb2000020136000028e7230004cb70300001ab24000044713000158263000018b6400000bb6300006a3500003163020003a03140000fd762000215360000015b150002e426100013a3520005b1340000014b21000012b1300039b33200050c36000009d351000005b61000004b120000b533400036930200040c75600000eb150000b3312000001b010001126020001e420400000cb1400015227300052f75000020e6540002872210000b937000000bb6100038233400038134100021a36000021d2210000ce203000579b2000046374600016423100060e3500003793310000d6b3100012c3530000a53140000a33140003b42600000a232300009f736000376724000005b630003c0360000004b1400037934000011c3400002ab2500003a83620004903310001283310000953230000a733000014440500022f6640004bb2050000942600000993140000503040000953720002543260000983130001fd6650000083600000ea7510000fd65000012336100009534500031e351000144e520003a03700002bf714000359e020000fe2210000187500003912030001b620600001871300007723000043470300003c35100040c70600057035000016926100030b3160003e77520002176540001652610003982300000873120001f760500059a33000011635100014836000013e2210003591040001923020001445030002783500000156040001b32030004413500000d67510000113600000d276400007b3340000cf76300024f756000156b3000005f3700000996020002bf61600016624300011634200032427200013022100001861200010436100002671600063a2030001522740001d16640000d53720001202510001652600003806500000c32720000c77620000fb35000014a23100042d25000059436000006c33100020b62000010934000017d33000034a3130000d26620000446140001c066200006232300036b6500001673210004a73600001933420001bc6540006113600001fa26000014136100006231400000326000026136000030d36100018e3720002c2a520002217560001127030000c43600003e7a4000027b3500000ae76100002b20500021230200011f734000221b600001ad3520002296050000e935300004b2620000a2a050000473010004b034000003835000022f7630001d1653000144f5200058036000028c27100004526200012d24300015936000014a230000005b60000004b100000473720001c72210000ac26100004831400020e7560002bb3710000e83410000473340002c62600000612610002703400002b53710001a16650000447140001163720000aa32100055a204000651e010001e830200004522000021b75200005b26000031f3120000d73320002bf70600021775200019735200008a7230000d533100030b3150002bf6130003da71500049d74000049634000019466500049826000020ba200004072210001fd7610001093700003fe3020000cd3610006162600005a83200001f326000015e2700000a924300002731400000f3700002bf71300007f76100000b36000007d75200026e26100006822100031e33200032330200026a2210001133600004c521500039e3200001212310003113340001d731600030e3120000127500003083500002a132400014c37000026432100027a34000012c7300001aa6510000be2210000bb34200018262500013f20400006b36000001b3340003ac3010001b62210001fd72300009270300009f7210002f8b130001632030000187140002d727200026b61200004d3120001a162400022232100027537000007f662000400a300000a8303000144f4300014137000011f7300001c630500023531200015f34000009d3410001a72500001f16130002efb240000b53630002fd31400009d3710005413040000b33410002c02060002ecb1400010da2100021f3700003263210000a4b600002532050000552210002176160002f634100018d6430000441010000a33610000a235200004b2700000572600004a0260000465221000149342000144e450000bf23100000f32100018a6540000ee3610001c076100043820400025437200009b3210004e73400002e13020002ef3230001bc7560002ee3410002ed334000098341000561650000050370000536623000095364000225a0200022510200054b3710000fa3400002177120002f43350003262200001e62600003fe3120001273620004222050004212060000a46400000583700001a03150005b934000023826300027233100026337300003f26000000a31000021a3500000873300002dd3340002dc3120001a32300001566650002db33400021c2600001aa7620005442600001133700000822050000452700002d631300007b3530000d2b300000462210001a17610002cd2600002282720003f62020000282500000056400005b13500002d23140001e03030002c1b6300002675200000a32100014121000029ea2500009426100019476200004466000033a3700004123310005d72040001aa75300001a66000019124300006c3530002c93130000892610000ae7210000c83600001ff2020001023040004bd70600018d7560001c23610001d532100038e3150001a17230003cf32100041b35000001a7630002543240001eb26200003c36100043936000001572300020923100007c2610002d57500003d037000006734000005e3700002a3b1300003a60600024337100012cb300002b47400002bc31300017a3020000623610001827260000e0202000462350000098b010004f365100010f37200000c76300007f70300040d3500001827060001da26000000b75300001921300012b35100018d7410002c033500014e65300012c6650000d6a210004287500000583210001bd332000296b140001a930200011fb3000018a7510000057510000047620000693400000503130000017610002e02070001382700005556400000c0b1300013122100004f3310002e92200004123500001b13610003ec3600001903200001446430000483610000473630000e837100019e36200022536200011f66500022822100000d3210002d72020001406540000b936000009c7200002993140003b726000029833400014334000009b76000006423100021f3300001d1a520000932600004843050000983510001db263000282b6400001870600011266500050c37000044721500006f3020000ae65000011e360000561b120003a03030000273610003332200001507210002153300000702200003aa2600001d02210001983510002177060000873310005e6330000587b600000612320001ca2610000fe2040002de2300001e03420002bf61500005b2210004e73500001592310000d920500020eb60000561b1300012666400012566500049534000009cb200001c422100001b3630001c12620004bd6240000fd66400021f3050000da3300003b822600015075600004b2210004232140000127600000203400001c63600000332210001c060400004522100026e26000007d702000508b200002733340002ec65200049e20300026f34500029e66000020ea5100026d33400027831300026b72300022920500042d2600004f935000042620300002123100017d32100011b2030001ac21300010d6540004b42020004142150001b03600000652210001a926400000031000036235100014450000014e75100026433400021d2060004b236000006025100053c2500000ea6540001d1102000522305000217b5100025733200012e2100003cf3060000222430003e7b410001841020001507510000a53720000562510002d572100014474100027a3700003cf3040003f226000039320600024fb620000522610003613120001a03610003c826000025c207000227321000447271000144e020001407530002bf71600004b26100012c76300020ea3000035432100051332400004e32100045a3040000452610001c07030001213230005ef2030000d665400018b3210000903700006413040000f56650000cf66200038120600032d3210003513320001812600001e935000014440000042460400000e7030003283320002c874600025031300005036000024034100011f76300015c3320000c430200002b2210002b4b6000024d3310002d5b030002c172100024b33400030d315000249314000231b1200009a2020000c76650001d1a6200022fb2100016a26000017d36000025926200020224200013625000012670300005a20400042326100009c7600000c076100011276300012576300023d31300003923200018d70600002737200050876000043d3050001c23150001126040002393130003d57030000df6530000c93600001a53600001d234000035227000021bb130002ee20200010d221000128362000089330000244332000217b630001946040000b834000024d26000010775600041e20400014ea4000023d31400022e31400001e3720004142610002a37510005d72700004f3b230004d735000022037100052e27000022833400001326100020eb610000ae66400000230400022733400048433100020bb1400040821200037835000011c3600000fd761000457232000184a0200035f33100021f31200010d75100001d2210002383600000983010000a465200009126000014440100024436000009c33000029675100010774200009c66400009b6620000462400000796040005eb3600000c066400007b360000238340000098b610002fc32100033b20200019e325000098664000144f4200014410100015b2640001f8b620001f7b640001843620000926520002773600003783600000b43600000fd7520001f1b2400030d31400031833100008a6250002073140002063120000dd3260005b93500004993150006532700001f87510001b72210005653410002023150004963500000ea7560005643510001dd2020002827260000f576300007d6540003163120001ef2210000ae6530000f560300015e2600000147600001613320002013400001f534500011636200015c34100063a2500005b13700003222130004cbb230001f13230000742050002013310004123700002bf6140003633700005213040005533120003493600000a26640003a036000015f3700003ec34000057037000043d36000026b7130001d1b1200045a3310001e93310004bfb630000952430002256500000d6756000144e5100009b6540001e531300013e27200048827000009966500026b7460002c87560001e93400000cf7610001df3340004bab2300002b20600010936000032b2600004cbb240005c73500001382600001dd3140002c17460001dc3450000df75200043066400048f2600005d13600001aba2600008a6640001da3410000fb3600001c23140004bfb650001d83450004286530001a636200011e35000013027200047b27000010032100018a7060000c77610000373600001d534100008227000004730200005e3600001bcb610000c62320005e63400000c324300032560300012a2610000cf75300012926300043d3700003952210000bb2410001444020000796530004a23700005f223200032f3600000702430001032600001c53140001c4345000221a510004c73700005963700001be3140002223400001abb140001aab24000040b600001bd31200001c22100011c2720000c07620001063050004673030001441020000ae7620002c8b6000027836000006a3600001c732500018aa0200024f74600027b3400000446610000083400003ea2040002166500004be7520001f76200001b23150000a47560000156050000d67230001bd3140000d271500008a66000002935000006221300009b761000144705000194b230000cd3620003333400006413050000987610004413400001b73350001052610000873050001a63140000d92060000ae7510004bf60400020b22000041e2030000a26050001012610000927560001ea36000018db620004232710000bb3300003f565300008a72100052133400019e3140004393700002d1260000481b2300018ab6300019b33400019a3130004f36500000a47410002c03720001993150001933720004612040001bc2030004a97520000997030000472310005c73030001ae2030002b232100007f76300051531400019331400007d756000182b6100022171200057034000013232100019131300014c3400005472040002b536100045366000011722100007f6050002057060000f827100016722000041427100018e3130005ac23000043933100019a31500009d3610000446540000156260002d12300004e73700003fa2030001e427000021771600053330300018b3340004612030000113500003633040005693130000146640005ad26000001266400008a76300003d6640001003400001893140001943240003da66400018831400014134000015b26200000c66200054427000008c22000049827000019035000007f60400000b65400002a6640003c035000010f343000144f320000797510000056520004fc3700000e427100055330200046731200000166200017d3310003ec3500002703210000b13320004482500004142130001b13010000dc2720001fd62000017631400017533400011d32600044236000034e26000060e36000032a2210001a16200001f87460001f77160003c565100001a6540000483250000dd37200017134500001865400008821200061620400040c7030001643320005ba23100002e3200000146510000ce2710000126530001c52310000492100005643410001993120000f937100009f70200000e62500049db0300011335000000c65400016932300005633000016733400001b2210000a472100009cb30000039313000083260000003201000150b6200016431400014eb620001633140004c32210000be2630000bc26100000564300000465400015064000000165400052137000003f2210001ea3500003102140001583140001573130001292610002a3604000145b63000156334000144b52000448204000164316000430b13000567350000163316000496360000166221000026756000428b61000140b610001233020003282600002be350000149372000424b2300045f75200014737100014d33100012436200001d3020001766600001dd2030004cc20200003a70300003d7610004b932400034232300038535000014832100015d2600001bc746000144104000430b150004a23050001463140000a425200047324300013a260000428b6400011530200027b370000424b240000dd32500021f3040001ab62600030c22100002a76200021675200001f32100001a7620001413130002783400003ad2600000383600000ce21200016137200012cb3100037f66400001572100056b24300015c3710000147620003a770600001276100004e3600004b620400019f3700000b134100026926000010da020001ab76100005c27000002522100000c7610000267060002a82070000663600004b735200012b34100006822000028a31200020020200000627200039636000006d3600000bd34300013034500011fb3100008326300054534200012f34500011d3250000e83510000ff21000001a75300030836000001875200013a32400012d3150000057560000047610003883710005e636000034233100009c7400000873700003923600002982070002443610002433610001b32070000cd32500014c3600003977510001e420500048727000019475200000e72300030e36000049337000007420400012631300042872300000c7530001507410001f176200020135000031026100012431300010db63000070321000144e4300011033100011f33400003c33200049637000047937000011f7040000f12420000ac20200018270300004461200011d31400014136000011c341000107b6300018a7260003cb3040000057410002bf7500002a36030000047520001fe3600000017510001193450000a33320001de2310000ef3120004fe604000124315000098b510001827560001123310001113130003633310000fdb130003923040003e0b2100042862100010f3130000953730000203600005e637000029660400010c33400047d3340004732720000c93500000c43040000632310003dab1300010b31400028e66000053f24300021a3700003783700001093310000dc27000045b2500002da20300047531500005c27200050f34100015673000000b71200039d2700003e0b240003dfb610005453620002753500000d73710003f837000040b36100050e35200008f3310001203720003dab1500010b3150001bc6030001483400004a82500000502710000ce27000024722100052326000001e31200059130200052b24300011fa200000eab620001266620000102100006162050000442610000c9304000242b610000ee37100024d22100001326000004836200006d3310000ac20300028c2700001947240004f53420000ef33400046231300060136000034a6040001aa75200025a2210005773720004843040004b03600003c5b2300045a3120005093700000a22050002383310004382050000d6b630003cb3600002e832100048f2210000d2b350000323620004eb3410001003700000cfb140003463210004333720000cd324000012b100003da7240000057210003ec3210000da3700000017210005ca370000477360000144f410001507360005c737000003c34100006230200014e7460004f125100012b3710000a93240000db3300003cf3700002032210000d83310000e833200005e3500000c7b130000d66020003a336000052230400032e33100001e3320001457460004a23600000d43340000d233400010d60200016530100018d7460003f57510000ce3340002a62600000cd3130002ceb200001f522100042870600018a7560005986530001407260000473710003da6230003d43120003c82700004817630000ea602000087360000176b210000c93130000433700004413700004b93620003053030000c43120002da3310001fc205000144f020005213600000373210000052520004287240000cd3150000032620000e836100000126200028270300038d221000067350000394b640004f536200021534000037fb2300058765400004e30500012c7530000a4b630000a2b2300009fb15000579b600000783010000773010000323240000b83210005cb36000009bb13000099b140001257210000bb326000098b1300037fb250002e02210003713700004f422100009c320000092b6100011f75300022d2210004043510000aa3450003ec37000005426000059864200006f3120004a9b40000397b1400031027100039e22100009e33400017932100053a3720000b331300061d35000000835000055934000025326000060e34000007fb3400009931300007db630004bd7030004482600000973120001a3260000144f510000f57230002ff3120000943230001e8362000079b620001e42600004537230000903340000a33150000a23240003c03400001983710004953700003063030003a33500001923720000993150000b7304000044b5100042c20500033a36000037f7140002e237100009534100005e3400000b137100008133400036330500005a27000007f3310001bd3040003102130001441050001507460000252020003213500001b622600014e7560003b92210000fd7410001043700005223060001b620400004a30100055565300021775000047d36300034ab130002c86510001ae20500013f2030006162030001457560003276030001447450001ab60500007b340000070345000192352000310251000040a2500007b3310001407560003da7250001763210002966020000a337000037f61300054b33200002c3020003793600000343300005987560001f77030004247630004192700004903700000f32500001a93430003fc3400000ea74600045126000000837000004e30400040622500050bb600003d033400013f20200055e61200018d65000019021500005334300006c33400027a3310000df746000145a05000144f030001ad3620002ab270000587756000327b610000873040000673210003b627000001b30200005c3140004a8251000040b610004be65000016135100031530500003db2300003ab1400012576100052ab120003c53210003fd6040002c037100019460300013820400022575100021c2700000d270400015c30100013733100011a2210000046600001592030000623150001ae226000397b130000cf7210001c2371000221a4100018020500024336000009d3010004a9740000327b640002c520500002ab130004d136000029670300023835000004b334000026b630003ca20200000bb600000453340001973620005d7205000426212000040a2100059630500004333000028e6240000092100000e020300014b331000144e320000c77510003993300000407030001b03210000673700001522020002a13310000882030000333450003d570600003231400009f7240000473350001503610005cb3040002057510002de2210002f320400015227200001ab21000105231000107746000018b6300027530400006e2070002e7221000015b1400000bb3000053f2020000462600003a4303000014b230002e83500002f2324000012b120000f722100026b6500001ab60400039a332000351221000144e0300000eb1400040820300063e2400001862600003ce2240004c836200007d60300001f33400004a2040000fd7510001662260003dc2600004ee72000001134000000bb620005223700004fe65200001e31300007420600001d341000278370000107b6000032f3700000503050002cf232000555756000144f31000004b130000a47260000a275200009f7310003883140003822210001ee26000039230500020137000003c3710002203510003993600002f1b6200001132100009b7210001db25000037f7150000986520003be22400001b33500014410000009874100038326000055e7520001d1a0200044d2600000927260004043410005c736000040437100015600000001432100011e3700002f1b6300008a7510004b62050005413600005557410001947230000c0b1400033324300050537000063e25000036832300046736200009cb400000b030100014e0000000df7560004b731200007d74600041e2500003c17230001b320400044530400037132100000b7500004023530001112030000797460003ad27000024265100007da030000a630100048726000007b3300000d731600010d2020000266500002c43240001c06050000f82700001043320000cf75100036931200001c2600001373210000612100003f134200057e1010001312060002ceb640002653210004ce6540005f82060000023100003512700001093300002c8b6300021a3400005b9370000125b020005076050001b32050004713200004817030000572210003853600002543310001373600001076510000252030002cd2700000f93310001163520002982030000c93700002ceb610002bfb6200047e3620004bf6050000a272400012c00000022f6610002c8b620001212260001563300003a77020002b820200027131500026030200034634500061d36000002c22100004072600028922000009971500055623200011b2060001260000003423240001250000000b93500001ea3400004fc360000098b2100010935000050c34000050b7560002bfb6400026620600005226000007032300061c32300023d3710000ae7520000406250003d036300021665300043532100038672000023c31200044136000011c32100009810100010e2260005593700004fe75600031a3210003793700000a47460004f135000029eb130000a27620000d731400010a231000044b010003cb3050000db36000004075600041b3610003595010003c633200001137000009b75100010323500063e26000010223200003a76100049d6640002ce73500026226000033d3520003de2510000187020000863600000987510001847510001002350002056520001b03500005703600004b03700002ee24300035910300041536200029eb140006073230003fe3720004a973000006021000002a7510004a976000008a7610004a020400028eb130003b735400023c3030001fd6240000e926000029821200006f3030000f720300003b1000002433700001f166400032c3520005673300001447400003bb3410002ce6340002827060000dc26000013626000028eb150001b32060000797560000bb37100057e3610000032210000d826000043c27000001871600050b7230000bb33200035940500051d33200025d2210003853700005cd26000001576100037a360000359e4200001474200001274100043e3720005b933000049d6530000ce26000007b35000047466400000e76100027eb6500063b25000000c7210003c82120000b433100034027000039b3410002f437000026cb3400012cb4100000b7460000953200004ce75600012c731000184b6200032422100008f3300002fd27200060c30200024f603000225b520001eb20300038e33200034a763000438206000005726000001b030001063060003bf25000000172000060e37000011fb21000001b210000b03720004ef3610000df00000010630400029a3610005b136000026cb31000070331000144e400001ac2060004843060005963060002f93340002f83130000832500005833210002f43210004652050003783530002f43340003ee2020003633060000d82210001382050000d60000000c07510000d20000005bce5000006932100009c75000049d7600002ab26000001330100017673000058c22100045a30500027e7340002132600005413700003bb3610002e63340003683520004746510000017500004536250004ee63000007a2060002e83400000e02210003633210002a3b5100005f3320000c70000002713710001ce2600001aa6540002f73200000a521200003d7620000c000000032772100020131200024fb610001ab7030000ea6030003bf2510001bd37100035950200037b231000242b6300002a7610000c930300015e20300001472100036233200027e63100024fb630001c53320005d66050003613520000a12050000413130002f32600001f17030005482500000ae00000009f6060002bb3700005d26500002ce73100024f706000001b0400018d64200061d37000049d75100022fb230004fc35000000b73000018a6530001d73150003c72300000a400000001a75200022237000006230300001875600014736100039d271000093225000399370000062373000225b1200000c6500000c0b120003463640003153300000b835000009c00000009d3320003d62720004dd260000050302000014752000012751000221b620000990000001846530002257610000d731500007723100009800000000e721000359e5200022fb24000413b20000217b6200000c751000216b210000920000002a5221000229b1400052f70600027f2600004b62060004747620001de260000226b150002b53240000986130002c170600008a0000002ab20400022f6050004a4361000416664000221b610005e220300035127100013734000020eb6200000574600000475100020bb1300032331200041672000009c3400004fe603000217b640000433600000673300000171000002a834500009b7500000a82060002a33130002c21020002f175200012c33000007c33100003c3010001826040002f73720004747530002ef7630003b626000020eb630006256400001f325000020bb1500036137200000b3120002e52620001fdb1300015f3500001507610002403710000452600004ad250000205b630001f7b6300040065400030e30400049d32100029631400006723600011f3300000063430003fd66500015e2040001f1b2300055d3600001f171400015e2050002c16500000fb34000031e3410000222200001a03140001b52210005713140002ef7140006342300004c024300002a70200001e3430001f7b650003aa26200044632500035b2610004f434000033b2430001f1b2500022235000005b23200009f6050000953400004d934000002037000011122100030d3320001f171500026135000015073100013f2430004563500003a837200043935000027e73500015064200014e70600008c26200027c3450005682200000363600002a62700003163520002793450002153700002db27000004523000039b3710002853030003de3310000a272300042b326000184b520001456530005f060400025921200004022500011e32100047737000005031200009971400005a2050001d1a3200014b36000017030200003823200003a6250003a93210000987130004a02050004da3710000203500001406510003591050001c0b1300004400000018c24300056d20400002c23700037e2200000400000001bcb6200044530600003d00000024d23000003a0000001aa6600002f436300002b20400033d37200011e3400001e734000003832100033f3210001c0b1500019e3240004b035000002a0000000ee35100002023500046a3320001d17130003993500001f76040001bcb630004453050002e63630000260000003e936000037537200049123100000b74000001d2060003362610002ce7300001d73710002b23720001abb1300014c35000054c26000010770200052b20200014137100029d2620002fd2730001256640002ce726000359f51000225b320004423400002427230003d56510001a1b1300013c2060000422070001433210006173200003da7600003283610004552020001abb150001e936000014135000010c32100001a0000003163720000002300000df7060000a4a520000150000004393400003bf26000001400000017d35000052e3340000120000003ca2430001373500001a1b1400000e0000000a276100028e76300044a3430000022320004623400002c2b5200040075600000c00000043471400034230300018db610003fd76200009c75100050bb6300000b00000010d6530001283720003142320003693520003173720002282700000987500003292120003c1665000124371000107643000315321000005000000282753000004000000437230000098a4100000100000040f362
  | 7 => 0x3bb62000042b5000003176300001931200003076300002010000000c651000014b7100002b62600003740300001db7000004a50000002325000002f753000022b40000006b6000002c675000037103000014b73000033607000000505000034101000028b30000032e05000030b5000001fb4000001f100000032402000000e51000013b6100002e767000000f3200000ff43000000e1300002e100000021221000032500000000e32000012b2300001e72400003210200000b66300000a66100003d60600003ab7400002b60600001c10000001d33000002b61500002f721000011b12000009661000012b0100002e75100002562100000360300003c65000000e60600002a614000011b14000010b6100000865300001610000002962500003740000000b370000032e1200001750000002865300002765400001fa3000002c607000026653000010b6300002c72100000f40500000176000003c50000002e72300001a705000037f4300004650000000fb6100002560300003fa6000002d74000000f50400002566500000eb72000009b7000003ab6000000db7300002c703000028a3000000510000003240300002c77300003410200002165000000fb6300001d36000002b727000028a6000000eb74000027b5000003d60500002910000000db7400001f740000032103000036a7000001ea7000002a767000007661000037f62000006652000008707000039b7300002976700002b71300004ae40000001b21000034a02000028767000027767000022100000022370000026767000009b30000038b73000037b13000044603000015b4000002a712000048e03000021b50000024625000021607000037e60000029723000042760000008607000028751000025727000027753000036b7300003710500002675100001e60600000cb72000000404000001b10000019341000032f51000029705000018a7000002aa2000000560400001e10000001a70300002d10000000cb7300002576300002aa70000005624000049704000026b50000036b40000032f43000016723000008a5000002466400000466400004460400000bb0200000ab7300001670300000362400003d60400002365000003a703000035b23000009b23000037e5400000977000000b602000000e6400000fe51000026321000002653000003a6000000bb0400000210000000ab74000022730000001663000044a60000018a60000032f62000009b24000008b72000011a60000011313000000f1300004235000002825000002ab20000033b74000032b13000008b71000020b60000007601000018a50000034105000017712000014660000024706000029b6000000376000000065300002472700002266100002d10100003ba20000000e1200001fb60000000f5600000ab7000000360500002376700001010300000c75000000f50100002165400003e250000039a60000024763000000e42000021a5000001f73000001f770000031b74000007b23000011203000030b74000006b61000025221000008602000023752000037f52000008b5000002ea7000000f103000035a60000028650000026330000007a4100001f654000036a40000007b2400000ff63000006b6300000bb5000001e625000005705000027b70000001a60000000e1400000c70300000f50600002277200001d652000007704000036757000023703000000e0300000f104000021767000017f6000002eb73000002703000014a6000002276300004610000000ca5000002e650000003303000005b7300004a10000000da62000025606000018360000030b2100003d20500003cf40000000f14000004b1300002175300002075600001c651000021a60000005b71000007a5000001d73000001f767000031100000003a70000019e40000003b1300000aa4000000e70200002673000000d76300001e77100002e603000028b50000004b1500000d72500000db40000035752000002b71000003b15000007301000001b7100004970700002277000001d767000029b2100003560300002e25000001f751000032e0200000722100001536000002cb1400003fa70000011a04000002b7400001135100001e723000016b04000001b7400001f35000001b651000001a7000002d10400003375700000ca4000000040500003240500003275100001d75100002aa40000009340000016b70000008603000025706000003b05000000b6200002bb7400003170300001d76000000050100000c60300001c76700000da40000032506000000b6400000272300000c76200002ab7300004ae50000029b7400000d10000001c75300000771300000cb40000007a5100001272300000761300001a60400002f10000003171700000cb6000002040200000870200003075700004710000004370600001965300001d35000000262100001b76700000726000000476000000d721000018654000037500000020102000011660000004b21000048f0300002f74700003bb60000025b7400000075000000071300004726000000b77200000a723000012261000032f1200003ce0300000977300000ff0300000ab2100001b753000032f60000007100000048f05000016605000011361000002b6000002fb3000000876200003ce50000006103000000612000026b30000020e62000032f6400002e747000003b04000019e6500000fe0600002b605000046f0400001a767000013740000026370000016b21000006b10000016626000016770000037f0300001976100000460400004ae02000017e65000048e02000018767000016b6000001e60300004af4000002ea60000020f1000000610400001a702000033a06000017761000019f54000037f04000000e5200003536100002b60700004760500000c25100001226000000260200000b350000018752000019f60000031767000017f54000048e04000035a70000030767000046e0600000272400002c76100002234000000777300001775200001667500004af6000002460400002f757000006500000007b7100000fe02000026770000023b73000018b4000001562400002b76700000ff02000026b6000002f321000028a7000001d100000014603000000714000008703000043640000020f46000018b3000002460700000050200002a75700003e66000002810000002e75700002fb50000016305000029717000009b4000002874700002b604000027727000014b4000000b702000005763000026747000020f31000011704000011670000016721000047607000000104000019f52000003604000001a5000001eb70000004773000022b2400001ca60000000f6400001740200002d10600003e60300002b703000025717000003773000046e04000032604000000f06000017f5300001710200000437000001465300000e70400001470300000050600001677300002510000001576700000226000000b360000007b51000002761000009360000011a02000001721000020f5200002c100000042b7000002610000002c771000000101000035a21000020f30000037f02000008251000011a7000001222100001572100001165000000726100001b60300003d10000001266100001fb73000028a50000017e1200003320600004274000001eb1400000db7000001eb72000046f06000011664000012a5000001f75000000e60500001940200000e604000020702000000e5300001db7300002236000002aa3000001e102000007723000003b7000003f10000001064300001476700000432100001e626000023603000001b3000001910200002aa50000017403000028757000015100000020e30000027757000008750000033100000036a5000003260300002675700003ea5000001710300003ce6000001475100001375600004236000000f65300000260300002050000003170500001cb7400000070600002576700002475700000e66400001277200001b26000000d624000036b70000023702000023747000019e50000000e06000011771000008701000013741000005607000012763000019f41000007b50000000503000004b0500000933000000fe0500001075600003576000001636000001da30000027b4000001176200001bb7400000460300001d750000017f4100003cf6000003d626000019f32000012b50000012a7000003170400003910000000522100003a100000001310000010741000049703000017f0300002fb21000036a60000012714000037e0300002275200002b22100000bb7000000040600000a62500001b10000000d767000036b5000001460700000a62400000c653000016705000018760000022740000009750000000e6300000ff5400000332100002460300002172700000f751000035b7100001b60700004074000000a70300000e762000004b0300000ff06000032f0400000050400000d72300001ab7300001fb7000000e706000016303000001a4000002ea5000001db4000003cf50000017f62000019b1200004860500002476700001db6000001310100000370400000fe04000012603000019e02000020404000020746000018b7300001fb5000001f72700001a100000048e0500000b66400000a664000002a2100002375700001a605000017b1300001e76100000966400001910500002800000002700000002050500002600000002560700001d72100001d747000022b7000002c60400000c76700001710500000865100001262100001010100001731200004365000000e705000002a5000000ab5000002b603000007604000003b60000000f6300000f40100000c75200003cf0200002276200000ff5200000f10100004ab6000002410000001c72700000c707000019e5300001db50000007a6000000b770000020f6200000a72700000270700002ab70000000f5000000977200001ca50000021757000020e60000013102000012a6100002010600000fe0300000b76200000a763000007664000008767000006653000020f5300000fe61000016b1400001260400000976300003360400001b713000028b3200002fb70000001360000032e0400003270200001b72700001f75700000db60000036a30000000f5400003710000002276000002970400001e721000008752000000e50000010102000000e16000015b7300001d757000000e5600000570700000f402000015760000037f60000011a0300002ab60000002607000004b04000020f6000000377000000e703000000f1200003e10000000f102000001625000020e54000020e53000035b6100000562100004af03000005601000012a6000001a757000007772000020e31000046e0300001c757000019404000019741000004665000017f52000018717000019e6000000270400000362500000d32100000da50000017650000007763000017404000017741000046e02000006751000032e0300003ce02000014b72000019506000002654000028a40000025a2100001cb70000001664000048f0400002560500000ff4600001750600003c100000037f50000020f3200003f60400000b60400001b757000013b6200001d370000010750000005767000012b2400000ff3200002100000003f670000000654000035100000013104000047604000004771000011b1300003e260000019400000001b40000008b6000000377100000572300001232300001d34000003577000000fa0400003562100000d220000010b62000004703000018b6000001e60500000276700000a72100001f000000017f12000002221000025604000004763000011312000001727000020f5600000f40000003ea4000000bb60000011703000009b60000003723000019f63000010104000011702000032f0300000610100001975100001131400001676100001875700001d00000000fb6200000275100003162600000176100004273000000eb73000012b71000007a6100001775100000db62000030703000015b6000000f105000033606000046f0300001575700000336000001b660000022b5000002ab30000007a7000000d10200001c604000032f05000000f5100000d62500000d703000022b6000001b25000001c000000020f12000042b30000000752000020e41000019e6400001c603000020e12000019e6300003ea70000018a4000003aa6200000aa5000000aa60000017e4000001e604000016b05000019e32000017e64000026b40000012a71000048664000020b31000020f54000012703000016704000042b6000002fb6000000fe53000012614000035b5200003a725000018a2000000710100001b000000006102000014747000007b7000001bb6000004af5000002eb71000029703000031760000021a62000047a60000016771000002b5000002570700002770300001373600001425000002c62700001271300000ab4000001266000000040200001275200000bb0300000ff04000007a71000030a60000022b3000001160200003e252000000f53000042770000015727000000102000007a2100001fa62000005a21000048e06000011751000021603000020f50000003b20000039a6200001cb60000007b6000002b62100000b302000047767000009370000008b73000032f0200002c603000036b2000001050000000f706000017f40000017e6000004675600003532300002ab40000019f61000037e02000046603000009740000039607000003b21000048f0200004210000000b30400000d60300004565300000ff5100000f604000042340000000e62000020f51000039725000017f6100003a72400002710000004364200004660200001460200000f40400000f74600002c60500004970600001e70600000e757000017100000001321000020403000019f6500000d757000035604000014757000049705000021100000003305000036712000030b60000001100000000403000015321000031360000013106000017f6500001950500002fb40000018b50000037660000019e5400004af02000007703000020e40000007b01000028b71000015a40000017e02000042664000019e42000004704000006b62000004100000000103000013746000015b50000026b7100001750500003ab50000012762000017e5400001fb30000017f32000045767000017e43000016760000014a40000017e3200000610500001ba62000020e63000007323000019f6400001176100000570400004476700004375600001010600001ba2100003960500004165300000ff6100000ba7000003ab70000017f64000045750000003b03000020f4100000436000001074600000c747000026b7000000c35000004064200003972300001435100000f106000019f4000000ff05000000f16000021621000011b70000005b7400001d77000004ae60000015000000033723000042772000021b6000000f75600002235000001f653000004b7000001db30000004b14000002a6000000e767000000f4300000d727000003304000016b03000018b70000003b14000001b6000001e70300000766000000b75000000a75700001d740000042761000036b3000001c70300001975000000975200001d653000002b7300000f500000041767000001b7300002634000003f665000017e0300001f360000029707000008747000040756000014b5000000050000003535200003172300002420600003070400003072300003e652000041752000007603000014000000019f62000020f0200000fe3200001c654000034a03000000b63000017f50000040741000033605000019403000017f6300000c757000020e5000004070600001300000000010500000db2100001c70400000b704000046e50000017e5000003d664000042b4000003170700003f77100002ea4000002672100001ba60000015a5000000310000000ff3100002674000001b65400000b100000000f0200000775200000674600003c65300001210000004410000000b76000003e76700000a76700001d32100001000000001426000003f763000019e1300000560300000370500000976200003f603000009760000030b7000003032100000f204000000e54000034650000012a2100002126000003e753000019f4200000875700002470400000010000001950000000f000000011b5000004ae03000014702000001b2000004010100000560500000d00000002c723000017f4300003ce6500002ba21000005757000019652000042750000008a4000001b65000001fb7100001865300003c76100003f270000004721000019f5100003a62000003d761000026b21000017653000020e02000003761000017e4200002b723000046f0200003cf5400003b75600002b71600001db71000017f51000006106000009a7000003c75200000272700002c60600000175700000f505000000702000037e0400000776200000fe5400001261300000675600001b221000004a7000000db50000015b7000000ff2100000fe4200002972100000fe2100001ba50000000f5200001120400000c000000001a30000019e43000003703000009b50000025723000000f10000000716000024a0600001b60400003210000003a76700000db41000012a51000009730000049100000011603000031102000026350000019f0300002275000003010000000a100000010b60000011a50000044605000003b1000000a00000000572700000a321000039624000016674000019f4300003c40200000900000002eb60000017f0200000477000004a702000004761000007b6100003865400003765400004766000003c102000004305000012b5100000372100002b100000008000000014a5000000c60700000d62300001126000000266000003466000003d60700000275700003666400003b10100001632100003a714000021713000001767000021a21000000f6200003bb10000000e0200003ce12000000e04000008a6000001940500004760300001910000000010600002675000001db2100001cb5000004233000000ab6000003e650000034a01000037e65000039767000031725000039604000030721000018b7200001f340000001b70000019760000024723000005a6000000075600001740500001f760000035221000004303000038767000037761000017b1200001470700003464000003566400000700000000f403000021250000008b40000017504000039603000006000000039721000014652000036b6000001630400000762100003fb62000044607000036a20000005b6000002c10200001b704000009100000037e5000003875200003775200003465300000835000003d603000019e03000014b60000026360000015b21000031b6000003366100001364200002470300000040000003b102000036762000012664000030625000012b70000033603000019f02000018b2000000c602000000e4300001166300000fe63000018a3000000500000003a704000001b5000003577200002166000001b62100002f65000000460500001064200003cf4100000ff42000011b60000029a60000004000000000f04000002604000048f0600002ab50000031665000011604000004b60000035a5000003066100000300000001ea7200001137100003cf0300000cb5000003ea60000016b13000035761000000f42000007b41000019b4100003740200002c72500002f65200000f65200000200000004810000004237000002676000001370600003276100003da0500000fe4100000100000000ca6000000e66300003f605000037f53000016b1500002aa6000003710200000d62000004850000003475100000ff56000046f5000001127000000c702000021604000015b7100002932100001e72600000f100000005703000033763000015b3000000fe3100003ce40000015b7400003cf62000000f03000019f5000000935000002e65200000000000003ba30000027b60000016370000022330000004705000011202000037e1200001465000002c62600000337000002c625000004304000020a30000032e60000024606000009a40000006a4000002f76700001f330000011250000020f4000000fe4300001f370000024605
  | 8 => 0x642000000e54000000756000000f43000000740000000400000000f41000000100000000e60000000401000000101000000f36000000f21000000f50000000b61000000104000000e42000000f40000000403000000736000000505000000f60000000106000000f52000000746000000e53000000e52000000e21000000f20000000000000000f56000000f54000000504000000e43000000f10000000e31000000e10000000f53000000f51000000402000000e62000000f31000000641000000e30000000f46000000e20000000e32000000f32000000404000000b60000000503000000b62000000e56000000e40000000500000000102000000f62000000506000000103000000750000000405000000e41000000501000000406000000e51000000e61000000502000000f61000000105000000f42000000e36000000e46000000f30000000e50000000653
  | _ => 0
def Z_I (s : ℕ) := bar 81 (Sgen 81 9 xs_I PT_I) NN_I (idxGen NN_I HT_I) id pool_I s
theorem z_0 : span (Z_I 0) 0 0 = true := rfl
theorem z_1 : span (Z_I 1) 0 0 = true := rfl
theorem z_2 : span (Z_I 2) 0 0 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_3_0 : span (Z_I 3) 22 0 = true := by decide +kernel
theorem z_3 : span (Z_I 3) 22 0 = true := h_3_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_4_0 : span (Z_I 4) 150 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_4_150 : span (Z_I 4) 132 150 = true := by decide +kernel
theorem z_4 : span (Z_I 4) 282 0 = true := (@span_join (Z_I 4) 150 0 132 h_4_0 h_4_150)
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
theorem h_5_1500 : span (Z_I 5) 9 1500 = true := by decide +kernel
theorem z_5 : span (Z_I 5) 1509 0 = true := (@span_join (Z_I 5) 1500 0 9 (@span_join (Z_I 5) 1350 0 150 (@span_join (Z_I 5) 1200 0 150 (@span_join (Z_I 5) 1050 0 150 (@span_join (Z_I 5) 900 0 150 (@span_join (Z_I 5) 750 0 150 (@span_join (Z_I 5) 600 0 150 (@span_join (Z_I 5) 450 0 150 (@span_join (Z_I 5) 300 0 150 (@span_join (Z_I 5) 150 0 150 h_5_0 h_5_150) h_5_300) h_5_450) h_5_600) h_5_750) h_5_900) h_5_1050) h_5_1200) h_5_1350) h_5_1500)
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
theorem h_6_3150 : span (Z_I 6) 24 3150 = true := by decide +kernel
theorem z_6 : span (Z_I 6) 3174 0 = true := (@span_join (Z_I 6) 3150 0 24 (@span_join (Z_I 6) 3000 0 150 (@span_join (Z_I 6) 2850 0 150 (@span_join (Z_I 6) 2700 0 150 (@span_join (Z_I 6) 2550 0 150 (@span_join (Z_I 6) 2400 0 150 (@span_join (Z_I 6) 2250 0 150 (@span_join (Z_I 6) 2100 0 150 (@span_join (Z_I 6) 1950 0 150 (@span_join (Z_I 6) 1800 0 150 (@span_join (Z_I 6) 1650 0 150 (@span_join (Z_I 6) 1500 0 150 (@span_join (Z_I 6) 1350 0 150 (@span_join (Z_I 6) 1200 0 150 (@span_join (Z_I 6) 1050 0 150 (@span_join (Z_I 6) 900 0 150 (@span_join (Z_I 6) 750 0 150 (@span_join (Z_I 6) 600 0 150 (@span_join (Z_I 6) 450 0 150 (@span_join (Z_I 6) 300 0 150 (@span_join (Z_I 6) 150 0 150 h_6_0 h_6_150) h_6_300) h_6_450) h_6_600) h_6_750) h_6_900) h_6_1050) h_6_1200) h_6_1350) h_6_1500) h_6_1650) h_6_1800) h_6_1950) h_6_2100) h_6_2250) h_6_2400) h_6_2550) h_6_2700) h_6_2850) h_6_3000) h_6_3150)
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
theorem h_7_1500 : span (Z_I 7) 121 1500 = true := by decide +kernel
theorem z_7 : span (Z_I 7) 1621 0 = true := (@span_join (Z_I 7) 1500 0 121 (@span_join (Z_I 7) 1350 0 150 (@span_join (Z_I 7) 1200 0 150 (@span_join (Z_I 7) 1050 0 150 (@span_join (Z_I 7) 900 0 150 (@span_join (Z_I 7) 750 0 150 (@span_join (Z_I 7) 600 0 150 (@span_join (Z_I 7) 450 0 150 (@span_join (Z_I 7) 300 0 150 (@span_join (Z_I 7) 150 0 150 h_7_0 h_7_150) h_7_300) h_7_450) h_7_600) h_7_750) h_7_900) h_7_1050) h_7_1200) h_7_1350) h_7_1500)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_8_0 : span (Z_I 8) 75 0 = true := by decide +kernel
theorem z_8 : span (Z_I 8) 75 0 = true := h_8_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_9_0 : span (Z_I 9) 1 0 = true := by decide +kernel
theorem z_9 : span (Z_I 9) 1 0 = true := h_9_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem base_I : ∀ s : ℕ, HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938463463296074439738305192 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) s → 10 ≤ s := by
  refine prove_base 7 81 9 (fun x : Fin 7 → Bool => (340282366920938463463296074439738305192 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) rows_I xs_I pool_I NN_I HT_I PT_I
    ⟨(fun i : Fin 7 => (0 : ℕ).testBit i.val), (fun i : Fin 7 => (3 : ℕ).testBit i.val), by decide⟩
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

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938463463296074439738305192 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t := Leaf927.base_I

def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [1, 2], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [7, 4], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [1, 2], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [0, 8], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [10, 3], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [3, 5], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [10, 12], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [9, 13], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [14, 6], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [11, 15]] 16

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938463463296074439738305192 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_109351__k10

theorem PEqualNP.Outside.V_meta_109351__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938463463296074439738305192 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938463463296074439738305192 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_109351__k10.upper, PEqualNP.Outside.V_meta_109351__k10.lower⟩
