import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_79029__k10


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

def rows_I : List ℕ := [0, 0, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 16, 16, 16, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 32, 32, 32, 32, 32, 32, 33, 33, 33, 33, 33, 33, 33, 33, 33, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 40, 40, 40, 40, 40, 40, 40, 40, 40, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 48, 48, 48, 48, 48, 48, 48, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 6, 12, 7, 13, 19, 25, 35, 37, 49, 6, 7, 14, 19, 22, 26, 35, 38, 42, 6, 7, 15, 19, 23, 27, 35, 39, 43, 51, 6, 7, 12, 13, 14, 22, 28, 37, 38, 44, 6, 7, 12, 13, 15, 23, 29, 37, 39, 45, 53, 12, 13, 14, 25, 26, 28, 42, 44, 12, 13, 15, 25, 27, 29, 43, 45, 57, 6, 12, 14, 15, 26, 27, 30, 42, 43, 46, 58, 7, 13, 14, 15, 19, 25, 26, 27, 31, 35, 42, 43, 47, 59, 19, 22, 25, 26, 28, 49, 19, 23, 25, 27, 29, 49, 51, 53, 57, 6, 19, 22, 23, 26, 27, 30, 51, 54, 58, 6, 12, 22, 23, 28, 29, 30, 53, 54, 60, 7, 13, 19, 22, 23, 25, 28, 29, 31, 37, 49, 53, 55, 61, 12, 25, 26, 27, 28, 29, 30, 57, 58, 60, 35, 37, 38, 42, 44, 49, 35, 37, 39, 43, 45, 49, 51, 53, 57, 6, 35, 38, 39, 42, 43, 46, 51, 54, 58, 6, 12, 37, 38, 39, 44, 45, 46, 53, 54, 60, 12, 42, 43, 44, 45, 46, 57, 58, 60, 13, 25, 35, 37, 42, 43, 44, 45, 47, 49, 57, 59, 61, 49, 51, 53, 54, 57, 58, 60, 19, 22, 26, 35, 38, 42, 49, 51, 54, 55, 58, 59, 62, 22, 28, 37, 38, 44, 49, 53, 54, 55, 60, 61, 62, 25, 26, 28, 42, 44, 49, 57, 58, 59, 60, 61, 62]
def xs_I : List ℕ := [0x56156456497fd7950aa155ff8caafedca82abff2f7764a3fc15fe88aff895fc00000000000fff80000001ff0000fffc00003fe07ffe003fe01ffc00ffc01fc, 0x98a989fdfaa49a2994cffe4d354c44754dffc965ffbbff4a8a84cd33ffffe55000000fff80000000007fe000000000000ffc0007fffffc000000000ffffe00, 0xe14fdf9894c8e4ce7ffa9a965a71ef6fff535249221e93d4f4ffffff25d2e8f000fff00000000003ff800000000ffffff00000000000000001fffff0000000, 0xfdfe12e1270ef9ffe714e11863ff878a729c238e7bddffbfffe9725c492482afff00000000fffffc000000003ff0000000000007fffffffffe000000000000, 0xfe7fe3fe3fff0170380701e083fef7f3fcffbfffc3e11c27071180608e07130fffffffffff000000000000003ffffffffffffff80000000000000000000000, 0xff8ffcffc7fffe7fbfe7fdffff80f80380e03c107c01e038181e0380f0381c0fffffffffffffffffffffffffc0000000000000000000000000000000000000]
def pool_I : List ℕ := []
def NN_I : ℕ → ℕ
  | 2 => 0x4
  | 3 => 0x23
  | 4 => 0xb7
  | 5 => 0x885
  | 6 => 0x1476
  | 7 => 0x7f5
  | 8 => 0x32
  | 9 => 0x1
  | _ => 0
def HT_I : ℕ → ℕ
  | 2 => 0xebbd93ce9b2546e66f10c0694e1a7355
  | 3 => 0xf8af1c50e598c222e590559ae46fa954dee3534ad8012b4cd56bcab1d055dc86cdaded1acd812a6db5b1336eb2cecccdb19505cdabeca4cf9d999bb999ca89a3972ae70b844b7a247034f9d16c32a812631c47514f84ee3c4f347fed3e1149923b02db5e359888a92fd363f22c94b091291c57b8213adcb51b43833b11a4dc1c0ed7d9ea09d22232034d868f
  | 4 => 0xfb2359d0facb0f55f1b13723ef3e852cec278907ec27612deb21fb39e6b48f02e598c222e4a23e87e3e8839ae3bbaff0e267eefae147558fde324f27de03b07addd41f9fdd889607d99bdc82d7cf5ad4d6a66e09d576ff83d3784eefd2aec37ed25ce4aed1e4420dd18349a0cf0ac7c8cdca5b59cd95dc92cc8f2adccb3bcb1cca310adaca0397e7c604836dc096d960c0674e4ebcc58e00bc3fd279b97f5c3fb8d67050b8697433b7fb0529b7352e20b5b701eeb490dec3b3f30635b2e80aa5b182708fb1227b8fb0f5bf99b0548c13ae8d1268ad10de37acd2b814acc7441aac66a9bfac181ddaaa2d2bdaa97e31bca927bddea78542faa680d432a3bd9a8ea31445c2a0ff1f2fa08188d2a0170f0b9dc182899ca099a79c22060f9ad15e87987ee25b97ba71e693ab65ba8f305b7c8e65b53689c703278997cd8b8851c2bc87936f8d8752450a86c32117853f135284ca4d8e83a6082182bdd61a7a1a5ea479cd1bc0796ea3c378e37e2977a9141175df12ff7034f9d16e2226976caa41e86b9dd24a67aae32f66f7a9df659f401465269d7364f8e919649ebb12648de5a961ad8a75615f38b36097e2dc5f811e075e7e26825e43aae75e16c11b5e14869e5aef3e8a55576ee0540bb4c9531c84a04e8aba904ccc3bdc4bfa91824beb5fe74b68721c4958a2f748ebc58f47640a944717f1a5470b92f3442d82504418ea554400bfa343a7db7441f2f33241ef0bf04053399d40296af53f505de73d92a3d33d640f333d1577d0381ef49037d78568366202fd34417a95322f246a2ca0d96b2b28069d2b0c11dd282db5bd2718a46024629b3721d22246214b8dbf210bcd251fb10fe61f90f4301f2613e51eb62d241d095e8d192371dc170e1de316f84f8d16ba190216998e22156678f514e30879146bacaa141930ef1383017412db5e41116bf9831072e7da104a1ed90db4a0700d85f5500c9281190a94ac360a89d1850a3f1f3009a7144e089a1526078f0326066fb4f0046f90fc04064260
  | 5 => 0xffe75247ff92024cff906403ff80996bff76ff68ff74b8b0ff45b931ff1e2f0eff12ed8aff01f8a3feed3b3bfee4be07fedff0f2fed157edfea5406dfe9d064dfe954790fe701ec1fe497e08fe2fe73dfddabd4efdd958c9fdd1da3bfdb1fe6cfd9c43dafd7ae869fd3e63c8fd3d68a3fce8d53ffc9f6222fc947cb4fc8adf52fc6def93fc4f7d64fc253893fc0d3cd5fbf4e392fbb2e68dfb936382fb53c5b9fb4767bafb3e463afb2359d0fab11aebfa7aa686fa6cddfdfa545490fa351ca9fa259d52f9c94e65f9c75cb3f99588a7f97e63aff9623e1ef948c93af94114b4f93d6b4bf9180bc1f904093bf9006dccf8e5910cf8de7961f8d1727bf86cfa83f85cd7cff839739cf82ab9fbf7cba413f772f1c0f765eda3f72b8f92f71c8a69f7051e4df6e0dd7ef6c834f5f6bf92f3f6bdc009f6a9f139f6850ff5f65b40a5f644c7daf63d33c6f61d1a82f5f73a43f5b254b6f5ae6f07f5aca32af58e48adf570df4bf56e8feef54e16cdf51f162bf5198836f505b777f4fbe0c7f4c67e01f464a62df453c8cdf44994d7f4234698f41bd5a1f3edfcbdf3edbb19f3aa23faf3a22d2cf3778e48f35fa51ef35a0fb7f35625f2f342f24df2f66c07f2ef10faf2dc467cf2cea259f29309c6f27701d6f23f6c03f235f9c9f1ab6d2cf1933fb1f173e8caf159a53ef1231f42f1226c1df11d1b79f109c722f09337e9f07e22c6f075ac4ef06e6669f05696f0f02f5dafefc987fdef8ffcf7ef7530c8ef4690aeef4453aceedd1498eed79064eec89a9eeeb81a59eea30ac4ee886ab1ee7c7720ee236218ee148e77edfce18bedf1c308edb9d89dedae8ed9ed8d31a6ed65fefded5b8959ed4f17c4ed2dd801ed1e1038ed148770ed0c66a9ed07fcfcecc83c62ec9dc2efec80e8baec7f3edaec72c60eec6c87a1ec5ea830ec5c100fec27612dec0c95dfebf2ee91eb5a642deb41417eeb32558beb03b304eaea6e79ead59cb7ead4b6b0eac4312deabfe641eaa05782ea72fdffea6bbd8cea5ae6caea54bf48ea5216b8ea49819dea22c69aea10a280e9df971fe98b90f2e976041ae967d0a6e9617179e93552fae902e69de8f5b76ce8cdfe26e8bcc52fe8a9d5c6e8947756e89242b8e84d8143e80d21f7e7ee15a9e7c1867ee7b06084e7a24fade78b6c70e7580abae73913cce714c9b5e70a5dbae703bae5e6b48f02e6825274e63d351fe6299b0ee5d533c0e59fad4de554e87ee4d318d2e4998df8e47be936e4654949e45940b1e43a0a9de41bc0f5e40d2609e405c565e4021d87e3fd4a91e3ed6ef2e3dc9603e3d16a1ce39ec383e39ac5f4e390c635e38cd702e3683ca2e347fa9be325f99de318f817e2e0e1dae2bc4e0ae28a0f8ae25e79abe21d677be20cfb5de1eaad7ae1dd9612e1c9e09be1992e9fe19585fde1896381e176284fe14da23de0f45cd9e0db9450e0c5596ee0897c4ae07bb492e06a5aabe064d950e01e8b16e009ac3ce009812adfe01273dfd67511dfd5d609dfa30b7edf6c8846df3c5441df33feeadf16d315df13e762df120263df01748eded24bbfded1d083de9809b3de94c50ade8f6aebde61d686de5b9bcade3d0b76de35fc76de041e59ddd56cd4ddc3ec79ddbebdc9dda9c4e1dd86e100dd455effdd382acbdd11ee97dd09687ddcfd9f89dcfc4918dca4afb8dc8cb90cdc66073adc4f4a7bdc2987e1dc1ed545dbd33ef6dbbc8dcedba6a4d4dba632a4db6fe9abdb6125dbdb5645efdb228628db1f7b5ddb1df0bedabed103daaea9c4da9f5b7fda49a3bbda2cf239da0bab33d9f591fed9ef7188d9eb7472d9de385ed9da50a6d9a95096d99a308fd997e7e3d94e08ccd942648dd938aa03d92def37d8fdea75d8e90560d8cc6c9cd8cada7ad87b2009d860ad1cd82d1fa6d7decde4d7decc46d7cd3804d7ad42edd7a18128d79d79d3d76de4ead6f44a4cd6f207d2d68a02a5d6726f51d64640c2d6400ce3d62ded5ad62861bad6274befd625aa9bd6197e15d60a74a6d600b338d5fb172ed5e93136d5e73f84d51af60cd50bb794d4fdbbb3d4f945bbd4f2754ed4e256ebd4bd1620d4841c47d473dad4d4612f7dd459566dd4589ba3d3c4cb47d3b7ae61d3a29fafd35fee32d34b7263d34154f5d324662fd3197139d3116595d3027a0ed27e8426d26df696d26afec3d240c95cd223c19ad21560bbd1bc62bfd1830fa2d1557511d11c86ced11b37afd0bfa9e5d031b0bfd015c72ad00e6101d00c13fad0006cd2cfff0cc1cfe8317fcfe2640acfdbeefecfc8ceb2cfba43f1cfa86639cf72379dcf682659cf622010cee30115ced66762ceb3d20cceb39370ce62c11bce5b0074ce430073ce25e993ce1520d9cddef3f9cdb0e790cdab285dcd9392a3cd79096ccd6dfdbecd6295cecd49d7bbcd152a90cd05b017ccdd8c22ccbee6f4cc8f8d22cc84ec7ccc7ff315cc60c34bcc36f42bcc083888cbd70411cbaba799cba60e39cb9455d7cb6b75b9cb62c967cb5453e2cb5143f0cb49368acb41999ccb2e6a40cb06c705cacb8d83caa9c957caa77845ca6eb643ca5c6fc3ca3c4133ca310adac9ea5b0ac9444721c90cdf2ac8a6d2efc887129bc871bd66c870d14ac85de73fc8563304c8497df3c8318b86c8236ba4c8036cc1c7e92c30c7cfb4f6c789164ec76e00b6c769b966c7641485c759738ec73d17a8c7298e0fc717ff4ac6dfc912c6de65dbc6c259c4c673f5dcc66bea8bc65d5a8cc65afde4c651a9fec5e28bcdc5c95e92c5b67d32c595e6ebc54e2a94c5274b3dc509e9b2c4c0e0dec4a9609cc4a823f6c480650dc477c2fbc4685ff0c4294fddc3fae2bbc3f5c6adc3f177b6c3e00e73c3916d3fc3685622c34bd10dc33a0ba9c325f7dec2fa303ec2f83b9ac2ce4c29c2bf977bc25fa470c257d047c248c173c243ddb3c2245b46c2047cd6c1e5c223c1e2ca8ec1cdc2f0c1c91e1ac19c0b96c172871dc143e8efc13eb666c0f2fba3c09b21a0c081ec87c057edb9c04c792fc047597ac0301a80c01138cabff63c2dbfeeeff4bfd83828bfd106eabfc2e708bfb14171bf990dc7bf93fb71bf6b5ac0bf103e77bee765b7becde167beb54c99be9e165abe896ab0be768095be617426be3b5794bdec372cbdeb2565bdb91170bd991b64bd8fdc2bbd747751bd64296cbd551561bd3ded63bd2b3d7cbd207f9bbd1e0386bd189baabd16ead2bcfc619bbcf9e84dbcd869cabcca5fc9bcc58e00bcbbc435bc998e52bc956338bc820ce4bc81ee0abc71ef0dbc45a0f9bc35dfc0bbfbf20dbbd06c53bb5d4160bb4bd7dbbb37e9f6bb0bd74fbafc662dbaee0e03bad9870dba8556adba616b07ba208cc2ba17a23db9dccfd7b985cd88b97f5c3fb94f1527b94ce72eb94b2eebb941a890b925b4deb90f7d15b9098167b8d67050b8c65031b8674268b81097a7b7f51595b7e3f849b7e0e9edb7b4e3b5b7845ea4b6f736bfb6d2ceceb67c8ac5b642f126b604b024b5f4a456b5eda50cb5700d2eb56cb2c0b55a02f7b5588cd4b519b0f6b50bd612b500b6dfb500aa84b4cc58c4b4b70e49b4b05e70b4a99588b476727fb4734d3fb46f94a8b4348527b4343241b4123904b3e84e77b39187f2b3640b23b36366a2b34130fab2ee2772b2e3b47db2bd63d8b2756299b25fefb4b24c6070b1f78e54b19f57aab18f2246b1830dc4b1632758b14e6680b10c88e7b1070d9cb0f02aaeb0d67b5eb0c3441fb0b70b7db0a1ed96b0982e50b07b1687b076bc98b070b4e3b0347f60b00fa222afe8df5fafdb1460afd75f41afa52684afa4f2dcaf9fb68caf6137c6af4301c1aeb37c3dae8264b2ae7a47d2ae7244fcae19183fae13e205addccee8adc036c1ad7ab5d3ad7061eaad5a199cad5860efad40ff6dad3c699fad237491ad0e7c11acf9944cacec7a2facdf0dbfaccc8ab7acaf7022ac9ca1acac9c1b04ac99c654ac64e1f8ac35a9fbac317d85ab9441a8ab76083dab470bb9ab29041eab0af1c2aae4eb9baac10fc6a9d25a0ca9a82770a9a57cbca99a7526a95d69ada957017aa94eaaf7a92b91aba923520ea8e71ae2a8a6a15da8959743a86fff28a84437d5a83fe8f6a83d8039a83c621ba82d1f03a81277dba7cbd8bfa7b5eb1fa7adca24a79e075aa798d7cda791eb5aa78e0d55a78542faa76b8ba1a76730c5a7650d3da75fd65fa75eedc2a75ee90ca75acbbaa74e4cbba74bfff1a735b681a6f8d667a6ba3bc1a6b5fd1da678feeaa631ef61a60e8bf8a5f8429ea56b96d9a5638a1aa561f977a55c4b68a550d042a5450cb3a530ebe8a521c797a51d4517a513a7b5a50e233da4d96841a4cf0ec0a4a2f549a4854a58a4722169a46541b3a452677ba44a738aa4089d8ea3fa70e7a34d969da32fe61fa3206e9ca2fc0ef0a2c0f6b3a27bdba4a2742602a262dd4ba25410a1a22507c6a21d0d21a2117cc9a20cd4a8a1e9d371a17a1d8da14ea5d0a0f6dcaba0c806c7a0b2b85ea099dfc0a05b4419a030f53da02a47ba9fefd7c59fe1a48c9f863b789f8469ff9f516c2a9f36b6299f21fb109f1d1e009f14bb6d9ed3b6099ec8e6a09ebf98399ea1d14e9e896edb9e6b32c09e4976d69e493cfb9e3b1d199e3881da9e1953f09e193c1c9e05a4f49df5893b9def59c09dd102b69da0b14f9d9d778b9d9269ee9d89db909d7335d79d2205169d2111869cfb28749ccb437f9cb341fd9c4271379c0f73da9bf923549be318ca9bcd76d89bc99a4c9bc6fabf9bb4d5b49ba5bc7e9b918f239b72aaae9b4b69c79b4574619b39d0ae9b0f8ca39af9604c9ad15e879aca19db9aaaed679aa94d819a9d50639a6bb8e49a54d8039a4f4aa69a44f0029a154cdc99e37eb199d7207999c6f55499c264329971ae819951bd1e994978e099157b4499109ab398cfc5d798b98c8f9813508398061e6897df424a97bdcea2979fb0d8973ff541972ac01196f83a5e96d03367964e2c1c95fc571995c39d3695befa8795baa5c795698f5a9564cfc79535c25594aaf69c947184cb946448b7944ba683944b4e019411cee993e7dee793d0c2e593c874e6938f2c059388f3be9377dd61934f823992af4949926111bc9256d731922f3c1f92238a2c92036a6f91fb3bda91cced2391c019f791a456779194d4f89178182b91076d3790fe784990ea7bef90cc511b90c659a290ac5785906d4fdd9064ea7b905467f890488bcc900ead79900dbb0d8ffd43de8ff2480b8fd6c2148fb95a0e8f852b638f5406498f28afc38f22a2f38ef76da38ef324558edf66c68edc94bc8ecd834e8ebcc23b8e99fe898e65b5368e60c1078df6f4518de9092e8dd182bc8d7bef0a8d77e4be8d565eaf8d39ae338d065a958ce3cdcc8ca9d1f38ca12b618c97ca8f8c7044488c6f2f788c1276c88bcef37c8bb38b1f8b92cc098b88da7c8b7e8c048b7650618b3d51f78b3a72368b311a2d8b2d105d8b1df57a8b1690f68acdcffc8ac445798aa6ca998a12423c8a03afdc8a00cc4789cfabab899d9c0b895af3728949202488f8070f88f4b01c88eb2d1c88dfce4f88d935d388b0eb548886e0938870cfa188456b2888448e61883d93888821f402881122ea880ccb418802672987fc699587e8a62787c05acd878fb32b87880585877a20ae8765313d874255d687151e1d86fc605186f36d8f86e81d7386e74a9c86ca687086c8368286bd048486bcba3986ae71a186999ff3868a2f01867ee22a867cf6dd8675787a866823fd864e6fc0864df943862c503e860f44f0860b5760860585b285e3e84385e158d085cf131085a84094859207978587922385855280857738be8570fe208530250784d585aa84c5a79f84c2518c84b325e2849fc39e849bc3e68497c34a849444548490056b84641aa683f9a04d83e9127883b96e6d83a3f7d0838baec08386450a837c62f483710f178324a0fe830420a282bdeaa982b9d05b8278610082181f99820f26a781f8d78e81e4370481dfcb9181d80620817d95fd8165d96b816476348157479c81507bf781151253810960c980f6dc3980eddc4380de24bf80d7933380d2ea4380cf2d0780b2e04580a42bb880a041708094ed9380870f338084a601805dbec2802b91387fbcff4f7f83f7017f695abb7f544a857f2dd0c77f2d5b6f7f091bef7ee68c177ec1ee907ea605a47e7c9ed47e7b2e947e62bef57e61eea77e177d987dee667b7dd81b3b7dd7975f7dc80a347db1507a7d8bdd037d7e4bf37d734e9a7d55a67f7d54daeb7d38642d7d2501db7d16402d7d0f5a447d016ae57cf296d47cef4a217ccdba7c7cb7c1437ca5a44a7ca593be7ca258b77c79c3a37c645a767c5d33ff7c4542037c43b45b7bf203657be73df97be5cd0c7bb1dcf57b9ae9247b7bdb677b7a323f7b790bfc7b71b21d7b6fcf237b6bab357b65f35f7b5698fa7b3907ca7b21f1707b146ef87b0c1c147aef262d7ad289887a9a37047a7c4c867a52a8977a087df679f9985879f6240679efb92179c1f84f796d761079519adb7940f45779316d9a7921aef8790554cf78f5c00f78d56b2e78cd4d79789fe8d7787640b878756da87845513977ff258777c8467877c3fdbc77bf386577a382c677910cab778028f576dfb83c76dec3a176d2a73276bee83176987751766737857664d2d37624daf976182d2476115f08760cb7af75ed8e0d75d4d2dd7548886475334e43751dc7577496132774943ad0747d285e74496e0a743029f2742857e67408564b73b8c491738f91c0738abe567334f90773188760730dffc173013b5772fa50d872b3ee10727a1cbe727664aa726a08a272474c3f71ff2ebc71c0202971b67db07189c1f4714a177f714851d77101592870e9319a70d9005b70d04bd0708e308b708d6927702eeff2701fea4070196ac7700849116fe89ffc6fde9d2d6fb47b6b6fa5f30a6f95b59b6f7eed216f52691d6f50018a6f468a106f3acf5b6f3833ea6ec9b4d76e850f8c6e83a40c6e4f70c56e3286ae6e2b10316e2607ec6e172c4a6de73ce16db9229b6dacfda56d79d08b6d3a01916d3175206d01a4226cd270c96cbb8e716ca547256c861c656c77ca4e6c6adc006c3746426c3654e36c1d26af6c0f33286bf6a4e56be96c5c6bcfa2d76bce51b66bb49af96b7ca2666b673b126b5b96fb6b599fe06b2d5a1d6b1e7bf96b1c84b46b0a653d6afc642b6ae585166ae4da1c6ae4be226ac1becd6a958d266a6b42076a6877b76a45703e6a2b03356a13b81c69e7481f69dff75569cf050f69c93cf469c47c68690a180368ff19d768d0baad6892a06c684f8b3b6846471a683212536830cc59680073e967b10cf967a3ad4267a38ae36789d52a67728a88676e37e56734163067305f5d66ec328166adce036694861e6677fc9a6653c0fb6625dd5565b871fa658e495e657bf2f76564b18e653c2ea1651492ed6507a7b964f7183b64d68dde64d31d826492f87764857b71647baa75647985036474cec2646b04b564630383645bd2ef64543dd963e9343163d8b47763d77e6c63c7cbdd636e602c63472301634091e262f9349a62f60f8162c17c50628a6999627900b46251e918625057e9624de14e6233da7d62035c2261c74ea061c61beb61ad8a756192ba106184e0e46146903a6129fa8b6129551f60ebaa5960e38ff760d5cb3160a3bb68605880515ff544735fe99a735fbb34685fb6fc415faf04535f61f55c5f551f195f2090745efb11b35eaf70205eae0a895ea6bb265ea244605e8e26635e8ad0be5e83a2a05e5810cb5e56157c5e0fb6455e076e735dec3b255dcadf775da2be575cfdb1ab5ce8eda45cd7654b5cbadccb5ca31d7a5c962de45c8708395c25c0af5be2fd9f5bdf17fe5b94ca985b38c8b75b1cbd615abf3be55ab65bf15ab2e2d25a99c2a25a8b4a175a7bcc1b5a7825665a719a175a6f81ab5a11221a59e358d959cdfbc359acfb6459a80b6959a3d2135997fc5a599226905983f50059632ba35956c2c359527fe35946e1a9591e45ee5900dfd458f8d89858f1431958e7843058d9c79658b6b15458a72069589f6449588bb54d587fee5a58788b5d58756a195869480d5826c1a8581d41e458163ee857c99f4957b1622157a52886577d8ae0577cb7725741d441573d3e215699f5ec567f33ad563aa5a6560a4d8a55b0124555ab7eee55a171185597392355837269556650745565e07b5522aee55521a1d354d2f40c54bd7d1354b55656548345b0547572555453b4d5544304d954336a9354019da153f947a453df0ea453d433f353c99fa253a9a3165395fd6853905cbf534c6989533622b5532a4441531f3b07530a8c5a52e73fad52ca82e052b5c8e952a6e81e526253bd5225c13151f5798651e1323651c2398251b00ab5519ce47d519c6c10519a90145190bd71517e4ab75141067e510522dc5104288b5100252b50d9659450c3c925506d86e25003b0c14fcb61794fa1400e4f9b6a734f8d17424f61e9564f492b794f32d6384f1836584ef7f2c84eb4a54d4e8aba904e49427e4ddbaf314dd592924db824ec4d98215d4d7719f44d6e852c4d5b0db34d597e854d42a6874d370ae84d1f0bb64cdce78a4cced93e4cb72e8d4c8ed1654c7cee504c5e874f4c339ddb4c2675a94c1636364bf64e0c4b6f0a464b3db8144af629e24af2c89d4ada78514ac8a11d4a889fd74a856bf14a6749ad4a5bde3b4a2045d549e0ef1d49c11a7949bee62b49bbd461499527dc497dd93d495965a349577c57495116a248ff56a048e5bf3a48985445488842b94881923d4866c525486028ac48447f8347f7898747e0184447d2c3df47b5a8a547b1f00e47a97df7478b28294768d9784747d91c46b95c0d46b8a11546ac582746a99d3a46885a8846815356467d441f466ab2a44659a399464ad625463ef023462528fb46028bdc45f91f3b45f64ea245dedc6745c4a4c345b8ed5b45b320b645ab439f454797604536832b45302b94452cdaf2450a15ce4507a59e44f1d84044c82cc2449a32114498529544840495445eadb34449f08f4425bc8c441571c844139fc144131b9943fcdf0443c36db4439b2f064362127f433c290e432584124317cf374316bf43430ec01242ee2fa942dc29bd42d88c7e42d4ecf042cbd5d242a8045b42a1621b42706cd5424c46a3424001464232126f421951ce41ef0bf041e7df3f411cb74240eeea4d40ee345640df71c440d4099c40c16d7e40c01836408bc9e0402b5260400111483fdb17b93fce443c3fbf50673fb1f0133f8156953f56c0453f542a063f28a3623f0360f53ef7931c3eece7ba3ec6a8fe3e7acfbd3e38f3cf3e30dc513e04cc7f3dff70923de118463ddda8363dc3a9443dbada0c3daab1573da4a9a73da0d0303d989ba43d49e66c3d1079fa3cef555e3cedbc523cddd06b3cc862d43c7330293c6a475d3bd68c503bbdddeb3b5e739f3b5da38c3b58fa9c3b4073453ae87f9a3a62cd3d39e528b139de95d939ce4e2939cdb87939bf19b539169386390d22b539013eed38c30c0d38bdeb413888e79f386bfc3c38563628382904c837f3ec2437d6d34437d3cc8d37c46ba437896ffe3773004f375fbed437117ac53700eee336fa274f36e31e3836c9c4b4369e65b4366eeb9e3656eddd363ae8433635b8ca36331eef3626e4b935dca95335c1a82235a2cbc4359facc1358c00673576a594356949cb35582e66353110ec352d0439352ca662351b8bde34fee6be34c0805a348e8e4f3424cd5f3405ef0133c704b033b00ca933958372336bb2b433535dd23322cf223307215232b79e4a3297ffe4326a4c5331fd98f031fad86631f92e8631cdf5fa31cbca4131b6a5a8318b986131707f113164d3fa315dfab8315d42f0314e8ce8314184a4312c8e64311dc8d8310fa8f630eae32c30e02081309774f230650d92305761cb30574312303586ca3031120c301a37992ffef1752fd79a042fce98bd2fbfbcde2fb95e9c2f9be2422f7b38da2f5605862f49bc802f1284af2f0bf5b22f0a120b2ef8832e2edc9fd72ea366c22e8ce1982e7cd6492e7a9a5f2e7655ac2e6689092e3ed4ea2e10fa132e0bd4222db78da12d441b722d42005d2cfff3862cd6baf92ccd5c982cba0c762cb303782c9418842c853f152c6cfd6e2c59845b2c58cecf2c33849d2c2859042c2648fb2bf93d1c2b7c007a2b769e772b6609542b5fc3352b5f10b42b5d61eb2b38c2d72b1a37db2b09ae2f2af451192af2d9362ae0fbbb2a9f7b202a91b8022a889d3f2a8387972a7c29052a769a222a6eb0552a629db72a2cf9ea2a2c62612a09973829fc887929e0034329d856cd29d3305d29b69f7129953e7329679fdb295685af2956391e294b59c82916fa8c2906c6ae28e85dba28e3627c28c5679b28abf58228a30cc8288a5e90286de2f428544694283336c2282df3c9282b812d28107e962786d81a276d99d8274e12ed27419eca2730f83127131e4b26f017fb26d4214926a54ec2269e335c268b3bea267cb53e266f7cb526538ec026489529261f933b25f5a43e25dec8fc25d9217125a36d2225993da22591c17025839be8256b956f256aea752563bbd32563a7ce256001822558fd90253ee67c253df46124e6b1dd24d6694824b0196624896d24244a8cc12442c55a2411e67e24092d6a23f656f123efdebe23d58b7623d53b5123bd27ff2387dc142356a729234a5cdf231bcedc22eea3cc22e63ef522d48d79228463b422734540225e908f21adc08821a3778d2139026020f2087d20f1d6e020e32de220acc11020abedae207d993e206e3b5b205153f6204b916820276f431ffdc6f21fed6f731fecb9441fe141de1fcb56a51fabcc111fa753141f9aa3461f98406c1f864a8f1f8105801f6f81aa1f592ddb1f438c5e1f3e5a721f2613e51ec161f61ea8fa5c1e9d89941e7b77b21e69a43d1e1c30a21e1a04201df5cab21decf4311dd5ba8f1db52a351db366511db04ce01d9804801d92cfee1d7ac3be1d5a586a1d4974881d1b70d41cd3f1a71ccf64c81cab513b1c8c64661c2a2b941c0897441be9f2191bdd2f121b8d2bef1b89986a1b135f731b023c511afa4bb51af613cc1aee9c3c1ad7addb1acc0ef31a7f61c11a5630791a239e3a19a7a884193c98f519341ae2191c8f5b18fd431018d1fc7f1850efd018271baf18065cbb17e6e9cf17d95a9d178df64f175c29b11753440e174592f3173a1eaa171533ac17152c6917011e0816ebbb1116deec5816c0ab9e16b8dc85169d17e21696a441164a526c15fba16915d98d4f157f842c156e71ba154ee47315116ca1150eb29314f35b8b14e21605146e10531469693214606d2614559f1814540c1c1441818a144117bf142391f11412aa15140f18171403e75113e48a1a13d8e80f1392b6fc136ca74b1347825613311c12132c756b13202edd130e3495130d824f12f2f91812ef69f212cce56412c0b5eb12b3058a12a19b451283aa72124df78b123e33f7120d4bbc11e86bb211a16292118867c21170ac111150f3bd11500653114fd6bb114cc08d113d7eb8111a4ae910dcb91310c7622910b740c11073a0601048e189101732b6100a736e100982c20febf0d40fc04f550fbe9ef80f1dfb750ecafefd0ec16d230ebe36cd0eb5b9eb0eb0dade0e9943ad0e8c78c00e5e14b20e37c3e70e3646380debad120ddb1f3d0db24e670dab7b320d9d5b500d983fde0d87219b0d81649c0d6e6fb90d631bdc0d5093390d0453b50ce9e6620ca99aad0ca37dbb0c9578f00c66c89b0c4849db0c3810fe0c22578f0bfebe900bf45ac80be5da370bd74a380bd1d8560bb2b5260b7827160b58e4910b42034b0ad85bb20abd07620ab6509d0aa63fc40a96387d0a871aff0a58010d0a4054010a3ad08a0a2afaf009deb62509b1b0c109aa6128099e46b1098e3c6c0975e24b09757b260959fe1f0953b31108faea6008cdfe3508b3fb550860477a084c4a5108483bd50815d81d080e4f42080d6c8107d10aab07a747b5078f0326077e6c82073554cf07237df4071ac56e070294a106e497a8067c5e6506309163060ff07306083ff7060105d105fed09f05ecc07205e8e12f05cd47ca05b6612705aa1a58057b06cf053dbe8605214c6a04ed5a0604e54a6c04dcc6190480d511044a6866041d72a903db63d203b547400389e24a03712153035e0b27033836530333011c0303008d02e63905029fe8560297f3320211388201b543a901747350016fe34d010e6ae100feafd600fa3263003045a20019a777001762c1
  | 6 => 0xffeb3c02ffcc7c83ffcb6467ff74454dff71b0feff6f1272ff652e51ff628898ff4c1e18ff38077aff37b182ff270dc4fef5ef1dfef5538dfedbcacffedb72ebfeae41acfea60c49fe773e2cfe6816fafe656bc3fe5a8cc3fe536641fe49feeefe497e08fe2e3838fe2295f2fe1a5ae3fe199a0cfe152011fe148b6efdee336bfddd4f6afddabd4efdd1fb8dfdb26484fd9b608dfd8c4cb3fd80cc55fd7232a4fd621b66fd590050fd4c1ad3fd47cbb3fd35272bfd2c2658fd22edbcfd0f0f5afcf4fac0fcf33daefcf0e531fcd84c3dfcc96b58fcc831eefcbc2250fcaac6c4fc9dc395fc8ec4ecfc82f110fc7f08b8fc770e96fc640efdfc4629e9fc32e2e9fc1d477bfc194509fc0b83a8fc093f0dfbfa26b4fbf1d9c7fbf1a32afbe64909fbcb39dafbb96e59fb9db41ffb8b07fafb86f24ffb6eec78fb6d93b2fb58517ffb54f9f8fb4dfc81fb42b947fb30ea9cfb110fe3fb05182efafc5752faf3786afaf1e139faf09b6cfaec3066faeb2dacfae7d14afae3dbb6fadbcea0fad72e59fab092aafaac11d8faa6dd06fa975e71fa943c90fa91f80dfa8d0dadfa882f35fa7b6c5dfa7b31e9fa739035fa72c92bfa702b4ffa5fd5fffa5f0265fa5cefeffa4e8085fa483ab3fa44ab38fa370a6efa36d81efa1bd638fa0d9cd4fa040be1f9f1c119f9eb890af9e17521f9bc54eef9b3bb60f99588a7f991dd43f987e42cf97f29a3f97e63aff97d73b2f97b9aebf95dd661f95d2e4ef94f2a13f947b0ccf947170ef9397bc1f9347a92f922db06f90ff9a6f906a95cf9052355f904267ef8ef57f5f8e9f138f8e07243f8df97c0f8df6c17f8d8b564f8cdf0d3f8973ff9f87ab2c7f875c545f86b1b03f8549af6f8546616f853545ff82e0e48f826e625f8131f78f7ef342af7e6fb65f7b14379f7a8da4ff7a83130f7a3963ef7a003faf79925b1f795cb30f79546fbf770a54ff757bf00f7545f2ff74a7c2ff73dd988f7361f6cf7315e12f728954df725fc95f721089af71e7ee4f7037e8cf6fca9edf6f3a847f6f0f8e3f6ccc7a1f6c38e89f6c1af25f6b1e8b0f69ee9fcf696e2c8f693881df68b718bf682c7e2f6807f07f6758d55f671ce87f6653941f63d33c6f637c411f5fd08c3f5f810a7f5db3f06f5d60d9df5c71c31f5c60675f5bba094f5b7c600f5b77d69f5a576f5f5934bdcf57e4149f56b4d31f564a920f5580f41f53b5b3bf53223f5f527307ef51bd157f51b16aef5198836f4dbe38df4cd4ee9f4c69beff4b6667cf4ab5629f4aad21cf4983f51f4980f1ef48311a8f46e4ab5f45f7f60f45566ebf447e64bf44233a8f4258355f41daad6f40b7234f3fe779af3f876cef3f3cb3df3cee21bf3cb71def3b1e38ef3b13fe2f3a54c04f3a3267bf3a1e0cdf398f99af38eef75f380a455f37c8d10f36e66fdf361028df34f7b37f34e4334f3422110f33f0c57f32c87b1f3289ed2f323f66cf30e80d4f2ff8aaef2faa5a9f2fa5bc1f2f9b88ef2f29ea8f2f0b0acf2eb03f8f2e7c6bbf2e43015f2d3a0bdf2cbae15f2c8d07ff296109af28a6685f28667e6f27cd056f24dc0e9f24b8d3cf2408d47f231c7a8f21fe8a5f21a7e55f20ec90df2082011f1dc2a52f1ceedf2f1ab6d2cf18fbc14f17937eff16ccc49f15f2183f1574227f14bcd68f141b32cf12e13f4f12cc5e5f1226c1df1128de4f0fe5531f0e12edff0b5ee0ff0adc19df0a3f37bf0831235f0777ffaf074f783f02af3f0effc67fdeffa4064efdc8141efdb997defd98b6eefcc3b40efb8e30defb8b475efb3c3c9efab803aef9070e6ef89a220ef776da2ef6eb1b8ef6c81d0ef50beddef463a0fef41996def31cfa8ef1bd297ef130c67ef0190b1eefcefa2eeee09afeee8ea11eee65569eed54030eec89a9eeec831eeeebf0734eeb93071eea82bf2ee920ad1ee807fa6ee6edd9bee6c0d6eee5ad749ee554cd1ee525687ee4d207aee4ada1fee4ac462ee2b4d8dee296478ee28749dee09670cedf3aca7edd2f0eaedd1eebcedd10f4fedbc2a27edb9d89dedb64447eda75109ed7acaa2ed65ba2ced5b1bf8ed508c1ced2e2d99ed25884ced17686aed138052eceace21ece87cd3ece771a9ece3bcb7ecc398a5ecae461deca604ceec9eee6cec92e43bec82b66dec7cc0d2ec72c60eec60e603ec5821bdec52b25bec4fe630ec4c0f4bec44ace5ec39dfdbec2cc35cec20b423ec1feda2ec190ce1ec15a6e2ec0c95dfebfece4febf6d33aebf2ee91ebe3a8aaebcb01f7ebc7b9c5ebad2aa4eba511b5eb9206c3eb7eee6ceb683b4eeb5a642deb3f64b1eb2e6607eb207c18eb109d64eb0a5c88eb0042a2eaf66356eae92186ead59cb7eacc0315eab3cc56ea9c8cffea95ae14ea86527fea35f61bea3528a6ea2b8b16ea25ca95ea115e4eea104597e9e645fee9d60739e9c44e95e9be098fe9a9e18ce9a8592be99e015ee99c0d62e993f03fe95c401ee954d955e9491b78e93d6fa6e92073dde919d5a5e9182cc5e90b716ee8fb5dc8e8e98659e8df0590e8d98476e8b457f3e8a9fcd3e8a9d5c6e88fd681e88a93e5e8763441e8478f74e82e086fe827b9efe822420be81e7e87e8170bd8e81681cee8052996e800555de7f0ddb3e7dede06e7d96ef2e7d7aad2e7cde44de7ccc9b3e7c9111ce7c81e1de7c1ce0be7bfbeefe7bc1a5fe78fcb9ae78b6c70e7874168e77a0869e76dc6bce75b327ee7349ba8e7293446e727e09ae726b2e3e71df7bde6e6cb83e6e5ccb2e6ce58e1e6bece49e6aecab2e6ae79a6e6acb31fe6a62642e69d29e2e69c0422e68c390de688b6bde688643ee6845411e6808e11e67941ade65becffe6534534e640aa1de63b0336e63417c1e629f36de6260f0ae61fe19ce61e20f8e6179941e5f5d66fe5dc1713e5d533c0e5d24095e5c77359e5a68c92e582e47de57a2457e5751ce7e556882fe554e87ee5528ab1e5382230e5116340e500296ae5000416e4fa753ae4f1c2c9e4e07811e4d506a4e4cd5054e4bd087fe4b49be8e4b1fc6de4a7e5b7e4a21b8be4965f30e47767fae45f92b9e45c820de43aea00e41e731ee41bc0f5e4008b45e3f85ca2e3f64c7ae3ecc8b0e3eca97ae3de9b7fe3da975be3d38d35e3cbab4de3bfb48be3a1e511e39f14ede394a602e37e9e36e370e6d1e3687636e3683ca2e3531259e34f9d5de3435055e33e3781e33490d4e330dbb5e32ff5c5e325f5bfe30f6b7de2faa6ade2e4126fe2db2a64e2d580cce2d26004e2d18d02e2cba5e8e2ad0e36e2a3e08fe29c57cae28c0c36e2779dc7e2761318e27583c9e2707c4de269dd65e266d516e25fddb2e25f1c15e240e52de23420e7e2217dc9e217afa5e2135256e20efb06e2076e06e203075fe1fe1418e1e5f251e1da3845e1cc6b0ae1c40ac8e1b629ebe1ae5197e1ab219be1a83a0de1992e9fe1914bd3e1896381e1880356e18410c1e18177fee1703b8de153fb24e14998b8e142519ae13f03bce1158a23e113c944e105a962e0fd92afe0e92394e0e80ce8e0d6bdcbe0d58088e0c5596ee0c5056fe0c49033e0b95109e09c0dace0897c4ae079a4f1e0772b5de0771e20e067f885e064d950e0429ccce03891f7e02ae361e026072be00c1167e005bd80dffa28c8dfef3dfddfe8fbb2dfd4a626dfcb8754dfc03646dfbe5e6cdf9dbb0cdf985ee1df8e9ddadf5cbb93df53784fdf3c0ca4df128711deee839adee1f448dee1bf59ded7fca6debdee6adeb24486deae970edeace8b9deaab887dea5c458dea1e0d3de9e5ebbde9bd095de9562bdde92ada7de8ec299de85f3d9de5b9bcade580503de548450de53a7e0de4ae670de3e680fde3d0b76de3a0320de374660de2c0d05de28b853de1df64ade1bf907de17eba0de09ecd9ddfe868fddf95f04dde83ff6dde52571dde245edddde5facddd156b6ddcac145ddc9baf9ddc0b3e9ddaaad02dd9fdd2add8caf80dd876b7fdd718b65dd666f96dd65dbb2dd579b85dd480fabdd42ff22dd31c43edd21596add172055dd0e14fddce1a5c4dcd3562cdccb29dcdcb28f70dca8276bdc850e1fdc73a962dc6f34a4dc69db9cdc58eff2dc4409abdc424e62dc2c0cc9dc252526dc1c4967dc15bc9cdc0f2502dbf90266dbf0181ddbed4c2adbe17911dbd76584dbd6e545dbc734bfdbc5bf4fdbbc5c0edbba67d2dbb9a608dbb67f22dbac140ddba5ddb0dba3fd30db9b35e7db8c4414db65abd0db625d7fdb55a69edb47e7a4db459e48db447c6ddb324d92db28a057db1f1a91db1a845cdafd83ebdafb3fa6daf8a55cdae3ed71dad55f9fdabe89b1dab47844dab3802edab2d2aeda9f248dda9e7671da9c542eda9b2a3dda864e33da763c5dda588cebda55cf5dda51cfa5da443383da297586da200629da16b389d9f8b139d9f2895ad9beb7ced990e0c3d9823e0ad9812515d97c15d7d9614a84d960075bd9590fe7d9451dddd9430f98d942648dd9322a48d929bf43d90512bbd9011045d8eacd2fd8e9aa5cd8e3946dd8d23b1cd8ced462d8cd5e04d8b9e2c5d8b5c7dcd8b52984d89d2dd4d896f167d893a6f4d892c44ed8831be9d87ca779d877bf38d86364c9d8614bb4d850691bd8471b10d835f7e8d82d9452d82d1fa6d82b6679d81dca39d81cf526d811bc98d8053698d7ed936ad7e78bc9d7e4271ad7d60c72d7cf3d4fd7bbb653d7b0ca05d7ad10d4d7a5eb4bd7a56674d7a3effed79d79d3d798e358d796261cd78c9af2d789da6fd787902bd77f3d07d77b7275d73d3670d71f4273d71be52ad70ac556d6f275a5d6f207d2d6ee1b95d6ed81fed6d7f5b9d6cffa2cd6c6eb23d6b7dca4d6b51008d6b36dcfd6af4e70d6a6d538d69b4f2ed6984c13d68a02a5d674de28d66e2bf3d66a35eed66230e7d65de82bd65a2c31d647b1e2d638bd4bd637d2afd62e303ad625aa9bd621ff07d6208211d61b73a9d617ec89d5f1555dd5e73f84d5e4f38ed5ad8d15d5a565f1d5a025a5d59b2562d5945bb6d582bcafd57f9e1ed57e843ad57a4a8ed54eeaf9d516fc16d50ea0c2d5067a6cd500e46bd4d510a7d4d3b2e6d4cb3ee0d4ac5f3fd4a1cca6d4a17f8ad47e41b0d47b846ad47b76a2d4799b21d47963fdd468934dd467f792d45fafbdd45e0e5dd459566dd427bd7fd41c35b3d401b88bd3f8e8d0d3e71b33d3deb9c7d3d6caa9d3c625fcd3bca281d3b99c0cd3b4c08dd3b1ca2dd3a182e3d38f70ecd37020dfd35f9b73d35140e3d34b7263d33c4101d3383059d325b3b6d30cbc52d309b76cd30478ccd2f1e08ad2c615b3d2bf03ded2b1545fd2b0f870d2a555e0d29eac6dd28c328dd27c396bd271c584d26e37e1d2515e9ed2236115d21d8382d21bfc3bd1fb4dc2d1e2eb4fd1df097bd1aba0aad1a2b96fd17d5e4bd16995e7d165adf6d15abecad146cc03d142060bd136bf70d12a7f2ad109a32fd101866fd0f06c67d0ed31bad0ce9dfed0c3c34dd0bfa9e5d0aa1495d0a26bacd099627fd096ab51d0798130d06a3715d06694c8d056ff03d0429735d0378d29d034f13dd0266101d01af1f4d015f4bcd0022be0d000c718cff211b4cfe2640acfd2ba27cfbcd9f0cfa2231acf95fc07cf7b3022cf7b0a6bcf7a4d8acf78bb6ccf788508cf786dc9cf76495fcf73974bcf6aa560cf49d9f6cf3990c6cf267997cf25bf84cf2316c0cf0495bccf0271dacee321dacec4dd4ccebb608eceb383e0cea17d4ace9ef0d5ce96361dce93fd82ce8d76bace8c3d9cce7a890ace6ff660ce67bdd4ce4dcaeacdf8fd1acde56ca8cddef3f9cdc8f4eecdc6ca5ccdc12753cdbcd352cda7178ccd9263e7cd924210cd8bfb4ccd8a7344cd87086dcd70cc26cd659e1ccd5b8bfccd487346cd46d68dcd433398cd413d1fcd3dd394cd23eeb7cd09cb14cd0829f8ccfbfc73ccd860c6ccc34033ccc14c26ccb9da83ccac1fb1ccab3992cca8f086cc92a9b3cc80893ccc7f23decc7a1d4dcc79bc92cc739bd2cc6a4572cc4e8310cc4c1b3ccc42d107cc38ce38cc376539cc1834bdcc0a4fd6cc052ee8cbfc6412cbf6ea59cbdd8176cbd15cb7cbc2c36ecbbbf5d3cba984f1cba1d597cb876771cb727acdcb5453e2cb3fdd66cb3dec96cb35a66acb2d051ccafe8546caf75cd0caf203aacaf09b91caea1437cabcaacacab68badcab59e3dcaaf0384caaafd33caa7c6d5ca9971b5ca85c54aca7773b1ca7109c1ca53c337ca52e704ca4fa9d6ca4104fdca3c4133ca3b0988ca3ae3dbca33ed4aca3193d8ca285e08ca1bdf1cca1a6815ca19e03cca033a38ca00d31dc9fe05dfc9fb1065c9f9e66dc9f80f9bc9efd155c9e8e561c9dbad3cc9d5c537c9cbf0bac9c6afd8c9c3c7a4c9b3c873c9b36645c99ea1c3c99ca37bc99a4755c9829da4c97cd3e5c9701abfc970179ec9538fb4c94ad5adc93cb472c91bf1e5c8f4a2b6c8ed9477c8e80a49c8c7f119c8c7d70dc8c53675c8c40b80c8b9876bc8b3bd29c8af6265c8a91e93c87fc2d5c8752055c871bd66c86fb7f0c84f56b0c8436781c8318b86c82e6bb8c8287f25c8236ba4c81ac25bc816b898c81506a9c811a1aac7f51eb2c7e4a3e3c7d83e06c7be8ccbc7b66792c787193dc77f9accc77bb40ac7512960c7474ea2c744775ac736e498c73376ecc72f3c46c72a3f59c716e09dc715a8b1c70f50f3c6f23c93c6eb9068c6e379eac6e0e762c6dfc912c6ca59fcc6c66a87c6c40d04c6b897e6c6b8812fc69f3d59c6962858c6948a51c692a778c692566fc677e8f2c659dda4c656a325c655b299c63d5238c63c1b03c6354947c616de89c60c1dd6c60a11b6c5fde637c5f180b9c5e4c365c5d99865c5d065eac5c53460c5ba8e30c5a90f00c5a3d531c595e6ebc588f38dc57b9b3ec56b22f8c565ae0dc55764d7c5571658c549b13bc53a12b2c537c802c5095340c4fffcd4c4fdd2ebc4e65c66c4e42d5fc4e2893ac4ccf8adc4c83623c4b24167c4b119d7c4adda6cc4a17f68c49d93c0c4979db0c490df11c484c316c4587e00c44b92c9c4379b21c433afdfc4200de4c40a7445c40a44f8c3f9f613c3dd0d6cc3d8e38ec3d8499cc3ba5219c3b73947c3a6fd2fc39ea0e7c39725cac3916d3fc38b86cdc383c8c3c37ed87bc36d2a19c3685622c3685185c366a256c364a767c3586c3cc348292ec33dfebfc33a0ba9c331d4f4c31c4556c31229dac30ef81fc2f83b9ac2f305acc2ec1209c2e318f7c2d94bb4c2d15275c2ce5c77c2c8fe09c2941d64c28af08bc287b56dc287a18bc26da8a0c255c3e6c240227dc238e33ac217afe7c212c20bc2069013c1e2ca8ec1c97688c172d0abc16ec3f8c16933d8c163ec93c15ab6bbc140abe9c12aff30c1050122c0f2fba3c0ed4e2cc0e9201fc0e745a0c0e5dd70c0dd04c1c0d8191cc0d5c4f5c0a9c812c0a67a1dc09358d1c0919dadc086c776c083fed4c07affcac06ea38fc0653caac05390d8c051ed19c04c792fc03e7b5cc0398d07c01d0908c00e7dc3bff63c2dbfd741c7bfd5730bbfd20395bfce0219bfcbd5e7bfbe9648bfbe700bbf9f2316bf9c7ad4bf8fd302bf8d7bb6bf885907bf82c153bf812c9fbf633326bf630b5bbf5be287bf4ca02bbf320a10bf31871abf30b378bf1b2f6ebefeb540bef76d26beedbf3dbee765b7bee24058bed80878bed038cdbeab56bebe985a7cbe8d1254be4aece4be3deacebe353dd6be31853fbe25a087be209364be1e8bb9be123b07be0f19d9be07c308be06eb3abdf82aa6bdf02e88bdb91170bdb71605bda5e4d8bd825effbd69b917bd463de4bd3ded63bd33f953bd0a4320bcfe8ec4bcf28a77bcedebd8bcdb3ef3bcc0431cbcbbd939bc90b99fbc85a7b4bc628037bc3a335ebc315415bc2ad5abbc22924ebbf41749bbc8aec7bbaf1c33bb805e4dbb800ad6bb78a3f9bb699a9dbb69421bbb66db86bb5e0b74bb4db571bb4d3308bb202709baf7e7a0baf3dc83badfe5e8bad740c2bad51ce0bab62560bab29bb3baaee453ba9ee382ba813c8aba74d027ba714c5bba6a1c60ba697139ba674d57ba5eb0abba58ba6dba28168fba196022ba16ca2cba12013cba047a25b9d5c205b9bf0bd1b9bb1159b9b52967b9b45266b9b2300bb9ac4084b9a2eb73b9a0c791b99f444bb993d259b993acd1b982d4beb975d93cb94d2c3fb94ce72eb94013d7b92602d0b91c8d17b91bc6d7b91494d0b90df0e5b9098167b8ecdfbbb8eaccdab8e2714fb8d6eb1bb8ad6803b8913e98b88fcd5ab88c7831b883d94cb87a8b96b85f7d0ab85a3231b859425cb853e217b84910a3b836aebab82885f9b825d042b8247489b81f2413b810229cb80d9662b7ff4a80b7f13fbeb7e55ad9b7e3f849b7d0d63db7ce494eb7a1c5a3b799adedb78e7332b77f08f7b777f55db7520cb3b74ea8c8b747ecc2b73c0616b72f8dcab72f490cb71e3430b7150252b6ff0c39b6ed53d1b6a68089b6a4b037b6a357d4b6a009ccb68e3a5cb6897e0bb68068b8b67f664bb674b9a0b65642e2b6563f84b646c9e3b642f126b63d89e4b6233f76b618a8a4b60cb5cfb605f0dfb5fa5183b5f4d10bb5f12cfcb5de61d8b5daacdbb5d0c1f2b5c26c20b5b6faf5b5ae95beb5a8af3db5a1ff55b597203cb5749857b573284ab56cf25bb558ba4bb5588cd4b5520d19b55187c5b54ecb03b5473463b51d1512b4ff22d2b4fefd67b4fafbc8b4f91ccfb4e5e658b4d7c034b4bf55dfb4bc518cb4b74a6eb48ed1e6b476b22bb471e33cb467857ab45a8d09b4522fe4b4477cceb4389d0cb41ee466b40c213bb400afffb3eea4d5b3e33ea7b3d3638cb3ba8aebb39effb2b3867c6eb3700191b36551d5b3620b3eb35d6f98b34e15bab34c2091b33f58cdb3392660b335c8e6b332baffb32f0d99b32449e2b3239ba2b30d8a3bb3008d9bb2e55725b2dbc46bb2da1fb5b2ce8f63b2c57f82b2c3a74db2bd63d8b2aae1e6b28cc603b26eb3fbb25fefb4b2530f93b22f5f86b229a697b2168564b201eec1b1f2a991b1ecbbe9b1d5f6a6b1c13d64b1c0ab59b1b76e6bb1b462a3b1aea5a6b1aadb43b1a98205b18e7b59b170fa0cb16be889b161db59b1576b23b156b36ab14ad657b1499ee2b1499888b137f909b132f1e7b10966a8b1068f60b0fd232cb0dc1430b0d7d9d8b0d43798b0cc5b2fb0b9b31ab0b00105b0afe6b3b0ab7d94b0939b49b0895df7b08749c4b083191cb0815a35b06d33dbb06bb486b05d04dcb05b0e18b054cf6bb04c16ceb045ca1eb03dd659b03d70f1b034e603b01d12f0b00935a1b004e9b8afdc9ac8afbdd6eaafbcf3a4afad40d7af825971af639211af6137c6af5b71d8af53c0deaf412325af40ba6daf2b804caf21b11eaf0dd7adaf0a29edaf092201aef45b0eaed557dbaed28870aecdf6a4aeccdaf9aeca2f14aec84401ae79db96ae78fd29ae5b4b42ae4241e6ae2b5c5dae27f126ae2252f2ae1c6a8dae13e205adf7cf88adf423f3ade9b342add48bc5adc036c1ada491e5ad910ff6ad7fc8e7ad648608ad59b116ad529e2cad412d96ad3cd26ead3c706cad3c699fad33969fad245b53ad2276cbad1b74c3ad152984ad1076deacef6d50acee80cfacd4003eacd1f2fbaccaf584acb1402cacaf3b70ac9dc327ac9b015cac98a093ac96f4c5ac824ce8ac76e1d4ac722ff7ac5d9147ac450f4dac3af81bac31999dac281956ac2085ceac11e6cbac008cf4abf760c5abea6d34abe68252abce86a0abb2d63eab989e3dab825aedab7a0e2fab73e66aab5b0128ab574bfaab4b2fd4ab3a734bab39dc4fab317bccab146ed7aafcd0d6aafa857faadd1c7eaad13264aabf2f44aaa3d763aa9cf7bfaa95e592aa955360aa879fdaaa70f817aa703fc6aa6ebafbaa5f3f6eaa52c67caa2798caaa232620aa16813faa0bb714a9fb437ca9f71a67a9f250bca9f1c247a9d4c15ca9c921fba9c732f1a9bd46bda9a9815ba9a1e113a999f8bba9851f22a976e6cfa965f6eba956a22aa951bbcfa9484e92a92fac78a91de92da919dc7aa9139ea5a90fa964a8ffb8f6a8f21dc7a8d7746da8af62b3a86475d8a84db124a84b5f72a843d7c5a83ae8c2a824999aa80b2d92a7d0833fa7ce2219a7cbd8bfa7c1a484a7b7bb93a7a1bc4ea781475ca766116aa7345676a72af4a7a724fec5a71b44cda7183a78a7128adaa705cec6a6f9ca5aa6f3d5d1a6c17ab8a6b75d2fa6b51bfba6b3c07aa6b0a73da6a84271a6a24d64a690ec92a662a643a659d631a6572f35a656aa44a652f0e6a64470cba643ea67a6425c72a62f42a3a61df20ca607e182a5f8848ba5eed6eea5ee4ba7a5e19e65a5ded74da5d9353ba5c76c8aa5c5750aa5a2a39ba591c7e1a5906ce1a58b8ae3a5870040a57908b8a56f31dfa56e9d26a5550208a554d4a7a5545168a5428b09a538ed4fa51f444ba51e3166a50478c3a5026a25a4f92c7aa4f5eadda4f043dea4e4c1e7a4e33e68a4cae457a4c8bd4fa4a1b88ca49bd6b8a4888b6fa4854a58a47a6c39a4779639a46bf01ba4657c5fa452677ba44b7ff6a43ab16ca42e6984a4183681a4099e53a406246fa3e7acffa3cf2bd1a3c3b0a3a3c02cf8a37fc16fa37dd530a369b22fa366f0eaa361ea30a34965afa33819a1a336a433a313adb5a30c84a5a2e4557fa2d86400a2cecf6aa2c5b29fa2a7ee35a2a6088ca2967823a2944bcfa28bfd4da276ee0ca27248b9a26f9e6aa25b8628a25410a1a236c15aa22ec81ba22aaea1a22a8bb0a226a72ba2264438a22507c6a21d0d21a2138710a2008f5aa1e61258a1e51731a1c59708a1bb4807a1b1e758a1afcf89a1acbb69a1a906dfa19db302a19193b0a18daf92a18a503aa17348baa16f9da9a163d004a15118f2a144dea2a1329230a1306e4ea105a306a10297dba0f90499a0de9ae3a0ddf052a0dde9b1a0c806c7a0c5a1a7a0c16239a0bb5138a0b93429a0b2b85ea0af1c9da0abf792a0a77556a08af194a089943fa0858beca06d08c2a06c6120a06c0574a05850eea04d83b2a04b9ebfa048a84da03f7c81a0334edaa0334325a02c9ceba02c2f40a01d9ebfa0112d4ba0025fbda000a3d69ffec3999ff63a309fef23c79fed06539fd5ce4f9fbb9f4c9fb4b23f9f9a32d19f910b929f86146f9f8362c39f825f219f74ab979f6b008a9f6834999f5b16fd9f21fb109f1d1e009f1c4e759f14bb6d9f0cc4f69f06866e9f02fbc89efa74b39eef0d969ee292669ed44e4b9ed0cfa39ecdd4d79ecb4f8b9ec85df59ec3fc109ebf61ce9ebcb5039eb8f5bb9e9ee2ab9e9714979e965dd19e8c7a309e7e6cfb9e77f86d9e751fb89e6b32c09e63e1b19e5a5af49e5837129e2f16779e1953f09e05a4f49dfd33c59def59c09ded08189dd5adb69dd345509dcda81e9db0a3b39dab49559da139d59da0b14f9d93657f9d92b37c9d88c06e9d783fd29d68ad249d5c9ead9d355f7e9d331e8f9d22b9689d16ec8b9d03d2cd9d0321169cfd259b9cf7a5929cee927b9ce5fb1f9ce4ff939cdd09459cd0495b9ccfda479cb3ee239ca701509c9c69429c988a139c959dc19c945a7d9c781dcc9c75f9ea9c6441ec9c6266309c60489e9c550c5e9c4581229c43b9629c3c3a449c32ea479c2e53fc9c2e4a669c2302539c14d55e9c054f429bf923549bf212be9beb6d3f9bd82e749bd31cf69bcfd4ed9bc843c99bc1f63d9ba920619ba907af9b7fcd779b7293ae9b66470e9b5535f09b471dce9b34af639b1bf66c9b0bf5c99afb26ba9ad590429ab5e1339ab42d369aa94d819a6b58509a5c517d9a5197ad9a50e73b9a4817299a460aeb9a3e6e8a9a3c869a9a37cb249a1ad4e39a1073659a1011599a0f042399fedab299ee029299eb8bcb99e2a52799da5e8f99d988a899858c359983ffb499615a68995a190f99302b8d992d81ad99235ea598f7b9cb98f00c8d98e2e84298d4457698bd4efd98bca80f98ae838998ac873d98a63c92988ffd32986559d79850d19e985094af984fcb529841ab70982c7d3f98259b919812bfd9980ae92c9801e0f797eded2197dd2bff97db2eec97d14f1497bd21cd97bc520297b6b80297b0845897a55909979aa45097990e32978a4fcd97891ab9977dcebf9778557d9774885e976d984297696a7c975f74c3974e29489742b0a5973ff541973fbdcb971435f2970dcf65970cc4d197062db196fe08de96f9b9bb96f83a5e96f7239396f544fd96f4ffb196e8a37896df792e96d9f67696b999ae96a856f496a74daf969fad43969f0194969bccf596949ebb96851a139670a4b8966089b19656ebf3964cbe2b9636442696156fe99605971395fed33e95f931e595eb610595c9c6f695b42c4995b426b795b3b52a95b13f13959a6b28957eb5b5957961f09541334d953a889d9538e307952d1933951542d6950958a79504795e94e9d26794e9396e94e08f4d94d409d694d37b2f94d299f394b96cb494b0673394afd31a9499f9b5949999519495b17494821ac694755fe3945b49ba943f5ea394265c90941986f794108bde94084e6393ffc40293f9b15793f4b1cd93e92e9b93d0c2e593cdc5ca93a9c699938e63f1938b23149387209e936fbab593584b75932250aa931d01c0930027d792fce75d92f15f8292e6cdc392b176d292a7b11d92a3c8119297f8d6926613b69256d7319236da5e9235cb1e92302133921489fa9212cafc9212ab4b92107367920182ce92010a5a91f09d1291d9fcd391c019f791b481f891957af5918cd52c9182cd899172ec74915a6df99146e4899142a6f1912cefa49121981491215f87911eb30a91113b6f910d0d17910726e290f67f1590ea166490e0224e90d528aa90ce95d890c1a8f890bc47c390aeae5d90918a5f9089887c9083d0a190755722906e81be905467f890339d6e9025448e902135bb901a6c0f900e3a35900494939000b2358fea98b28fe7eb7e8fdfaed08fdd84628fda6ed28fd7ddea8fcea0238fc7a68d8fb751fd8fad0ede8fa92c0d8fa0ca538f9bba928f9826ab8f8b60798f7ba4728f71dad88f5e12848f564cec8f3a2c6f8f32a4fb8f27af968f1e26828f155ffd8f0452098ef4f2fc8ef230ef8ee145058edf66c68ed0cbfa8eb30a3d8eb147de8ead2c468ea180648e9cb6888e9567298e7f375d8e6a87938e66d8c58e5cdb028e585bb08e42b2da8e3d30838e363c298e3388328e28351a8df8209d8df6ec198de67c1d8dd7513c8dd1de438dd182bc8dc856b28d8fc7c58d77cc7c8d75730b8d5454f38d445fe58d3348748d30eee98d2b72b88d172dba8cfcaacd8cf4483a8ceba3048cda61048ccfa3a18cbd60d28cb676be8cb209ac8ca404378c738e528c5922808c523d298c4ff5be8c4160b38c3e5bc98c3cbe078c3491638c30bbff8c0e93878c036ea48befa6408bebc4898be3a0cd8bc8b15e8bb43ddc8bb1a2958bab5e838ba7c9c78b7844d58b7342138b484a2d8b3d01b28b2d105d8b2cad168b182d378ae5c5e28ad707548abc7d248aa6ca998a837c828a82c1638a7f2f3f8a7b4f848a7004f88a6bffb28a58ca808a50f2368a49ed278a22b14b8a1318ca8a12423c8a0ecebe89fce06689d95cfa89bc5e9e89a6786d89a5f3ed89a2e65f898d252d8987b2d189814fb3896b26fa89697f7d896932338968e71b89641f07893880028911c7548904fb6288f0b59788e2e4b288d7457688d3db4388c0daeb88b5add68889d59d8888da4e887c2b59887583478863fdd9884f9280884827288821f402881ceb6388120ba587f6dc7f87f628d687e92a7b87e6383087c7836787c3e00487b9e773878485f1877ccfe987658380875c135b87585516875116b48750d4d3874faa7e87451ba8874426b0872e96f2872d1003871f17d8871c5ada8701e0d386f9975986f7174886d7674f86a1401b869448da8682746b867d11ea867b2472866c7342866130f28656b95886561bc2864e8e27864df943864c544c86417e4b8640bc21862fb839862f954a861e622b8619e7988600649285f88b2685f1ba5b85dd410285d5013585cce92885c8c08485c83dcb85bd929785b4713d858ab068857ce0c98576cca085603ac8853f0190853dcbfe85354f1c8530208c852dd72e851f820e85193b9484ea39e584dff57684d8f75d84d8575c84c6bf6b84b9fda38498497c849707db8495ad42848e37b5847f926384796f8b84722ce184641aa6845f227e845020e98448f41784444d34843fa29b84391aa98438a0578432e208841ced138418963183f5625883e9bec983db661a83d8a3e983a2023e83977a5c8383e8e6837ab30f837790cb8371628b836d4f568368b2c683456dbf833521028318cb338312bd77830ffb21830cdc53830396f182ff7fcd82f19edb82e9911e82dba3a482c63f7e82c4689682b3c8ba82a059ef829cc8f1829b1702827e2f808263c80882585ab58254abbb82489743824616428238fa078234cf0182164a2981f46fc881e4370481ba328d81b4b29581b2acf981b04fb281a52e7181835a32817ca40e817c94e88165d96b8153fa5b81507bf78141003b813aa5a581352ba581218cc981215dc081007ebc80f5f3c680e4efc780dbc2f280da440180d7933380d2ea4380cfb7bb80b03dc080a4b7b6808e57038089e76780779112803663fe8034e625802fbc81802c03ea8027756d801ae416801a205780160d85800b15278001ab977ff208b77ff013d67fe84dd97fd669417fca608c7fc364147fc19f4e7fbccd317fb740ac7fb4576d7fad57927f8117b97f72c0de7f5d487d7f57b44b7f4e467c7f4d20007f45bcd27f30e56b7f2dd0c77f2b20417f1c62c77f1033e27ee7749f7ee04f237ede8cfc7ece8b5d7ec143587ea8ea287e99bf337e979b517e7c9ed47e7b735a7e7b2e947e7766a77e7047d97e56dfbc7e4848c87e38bebc7e3227f77e3221d17e21efcf7e06542b7e0468227deab7c07ddfec707dda75d27dcf10ae7dcaef337da02cbd7d7fb2137d7e4bf37d6825fb7d5aa96b7d5650ca7d546cd07d54699e7d4a22377d4853937d3b7e8d7d3a57007d2563d17d232db27d14c1407d0fe6247d04696d7cfa56727ce46cf17ce06bb67cdbd43f7cd30d0f7cc08b1e7cb026947c9dc0407c8b47767c62bd297c58d3147c43b45b7c33d0ac7c15d2ff7c0e72537c0524217c042d9f7bf8e1047bed56b57bea95f17be0c7147bd8a3987bc09da57baa2e367baa00cf7b86c6d37b8483317b7bdb677b790bfc7b5698fa7b5647b77b50f23c7b4a54537b44c5857b2f60d37b2c8a767b2952af7afb2be77af69a427af4b3e87adf449f7ad6738e7ab3d8d87aa6ce457a4360db7a3a16f67a2cf8027a2a93267a235aa07a228b2d7a15e35b7a0e69607a087df67a048a8779e9437f79e20b5779dd538579d2b08479c0571779b79ea579a4529979893b0379843100798295be796d612079510a03795084af794fcb1679452aff794500407940f457793f27ea792f70cc791f0bcb791e867778cd4d7978c92bd978c5c9e778c1df087890d3b87888f9f9788657667879046a78597b99784bee807846104c7827dbde7827445a78198d75781932aa7812705c77f3ae8577e8ab7977c9bdfe77b741e877a78780778c0dd9777e450777626a7f775c901777471085774572c87717c663770820877706dea576f83a4e76f53ba676c9d32c76b0e60476af571d76a95dde76a8cabf76a13a16769f988176921740768999bc7664d2d376572df676278dd676189b0c761496ab7611fa677611871d760cb7af760b3c267605cc9a75f9fa8775e488dd75dbd81075c3a1dd75c02f9b75be2e1575bd0e1075b75fdc75b2ed7975a8876775866c3a7579ecdc7576c0667573b74475723155756b964f75488864754877b17538a54e75334e437522368074fff09974f3e83474dfb9e274d90c5f74d78eb674ad5e6a74a5d91b74a38a24749874f774929994747661bb74763607747633b67470a7477468a6a174496e0a744121b2743d3ba4743625f274302a5c742a20e97429e73274104b1973f3932e73f19bf073d0a34073af6f1f739c494d73917a1c735d16b07354e23973534a10734ad0047342d64b733f64e7733373ce730ca9e1730b6c87730a305d72e0428a72df711672d9f27072c70b5c72b1478672b0c9f472abbe7572849a1472821fd6727e9d9c727a1cbe7277fa137272506d72615cfa725459a7724f32a6724e943f724d626172474c3f7245fbdb7243d60b72434792720f5ec87205195071ff2ebc71fd887d71fb4b1471f2db9271e7b78f71d75e2f71c210b771bff11271ade4c4719b12ab718cbfdf7189c1f47188bee3716df30b716d569d714a3da5714a177f713c471071389de57134aabf7133a7e1711d25b87118baaa70fcb70070f2208b70e6469370ddcab970dd771b70d9d38570d9005b70ccda3c70bdbf8970a362e0709feb4d70992326708c01387071069c7056d24b7055b7127048d1d27046f1e9703407f270217ff270196ac77016db33700d3dd16ff6ae546fe89ffc6fdecaa46fde9d2d6fd81d726fd4edbb6fd066b46fcee4d66fbe8c8c6fb1afc96fa1b2e36f9ad06d6f7f0fab6f71970b6f653ed76f6007466f5dd08d6f56124f6f4940876f3b5dcc6f3833ea6f32fb396f1b6d146f1752926f0f6b406efccdea6efcb1096ef54f686ef2ec736ee646236ed735876ed706ef6ed580936ecd8e436ec81b516eb908d26eb8b2636eb574576eb547a46e9021c36e86c0586e7a8a156e7241096e66d5fd6e58a0566e52690e6e4e32ea6e47c3726e119b986e107fe36e07087d6e043dc36df01f2d6df01cfb6de73ce16dd782eb6dc3c9c96db3ef296dabdb696dab24c86da03b546d96e1bf6d7a12926d46476d6d40164a6d36ea1e6d3175206d238c9d6d1171cc6d116b306cff535b6cf4c4546cd7c4ff6cbfdbf06cbb8e716ca854846ca6a98b6ca262c16ca0ceba6c8e648f6c7835b96c5c06ff6c4c33626c4092466c3a72fc6c3585b06c3493386c2129b16c1c88816c19acb46c196ca66c08f7d16bfdcaf76bf6a4e56bed65136be96c5c6be42a106be413756be2d3366bdba8846bdad9616bcfa2d76bc805956bc5e17c6bc578b06bbaa4b66bb902406bb68fb66bae5e156ba6415f6b9f3cc66b9506f76b8c61b66b7587c56b735bcf6b6eea2f6b6e0d726b6a12a26b6a0d446b641f436b40d9416b3666af6b1de8186b1d50716b1867d86b0733806af9d0d46af738a06af344346ae6701c6ae315356ad12aaf6acbda776ac78d4d6ab3edb96aabe18b6aaa984f6aa71d7c6a94b1246a67dbdf6a5c3a776a53a3c36a50f4fe6a45de1d6a3db48d6a2882a56a284ef76a2341286a0bb5d76a05ac3d6a02a6b669f7237e69f04d5969ee413b69e9a26a69e4128969e3ba6c69d3ce6869d018bd69c8a0c469c7337e69c47c6869be874b69afd40d69a494b46991c18f6985a3276980d2f0696c9bae6964cfec695b683469565ddb694e378f693625c76934b3356915f997690d8810690882666907abce69015f8b68fdaec668ed1ddd68e193fd68e02f7868c928476893ed9868916d8168877b32687508526874de37686fc39b6868eab068637e24686169b6685a9c1e684f86cb6838281f68317b436830e5376826f95c681d78e9681b5507681971af6814cde267dad50367c2e2c76796fa0e6786098e67755daf6763bc2467613b21675e350d674ff085673910fc67208124670f94df670d70fd67078e9866fcf22d66f8d85566f0698866df814566da0a8066d3b28966cb1fa666c530b866ba8b7f66ab358166a1377a669f8da466950195667c76ae6676c5e066755f3a663f86776632c32266319d61662b8a4a662503a66605727965e3895565d3e29f65cc267665b215e365a7695a65a22df9659c9a156595c0bc6591df2c657daef365549a1c653591aa6527ed55651db48f651492ed65114d83650e2c6064d3230c64d31d8264d11ba364c2864f6494102a6488bc4d646e2a34645935236450e71e644d43576447fd0564445fa0644415796440b4c2643ed8276414cf866412384b640c54d5640082e263fcf72863ef02b163ea0db063c3776963860aed63806552637598b76372b07c634eb7b8631fd15b6319395262bbbc1a62b71b8362b4390062b32a8262a338f4626e0e72626b55db625860e46247d31b61f43bf361e0086161de59c361c2614d61bbd8ee61b8f73561b258e561a54678618af388618522b76183ed9561836db2617669e361742a8561710ba1613ff1f0613f7b77613094cc6126eb76611fce6161196b786116fceb610e6f30610b505460eb402d60e72ef160b7811960b552fc609d80cb609b0b4560936856606f9399606676e0605fe08460596ffa6034127b6032a2f56028b3f46027be7e6013e5945fff19115ff707025ff6bbe65feea99f5fedd6475fe62e205fe106af5fd99bc65fd6fb055fd651375fcfc3495fbb34685fb6d7ad5faf05cf5fa9a0455fa511bd5f9fbfbc5f98353a5f93cad05f8d32275f832bca5f7bcdf15f694ec15f2fd67c5f2326fb5f140c8c5f0c648a5f0903055efda6925efa7a735ef08b4a5ee5f78d5ee128bc5ec945775ebdc90f5ebaf6545eb5d5e05eae0a895ea08bc35e888c845e83aad95e815cc55e7c95205e76d85e5e73b44f5e4383425e237a985e1d80fe5e0f5d655e0246785df53bb35df4b5525defc2885ded01435de89cef5de219b35dcdbd7f5dbcd9545da773ee5d79ee445d6febab5d60c5b95d5504e95d4e667e5d3f65a75d2d042a5d2265c25d1dc4755d0b988c5cfad8195cc9c4ed5cbdee555cbcd1b35ca930445c9a25e05c9221335c8840445c6b278a5c5714e65c50b0ec5c4746bf5c46c8985c460ce55c4340415c3e828d5c37f7b15bf97c355bd542225bd4040d5ba7b2a85b9cb8455b94c7e25b7c2de75b65d1895b52ae085b4772925b4638995b44a2445b3ec0245b273eff5b23a6215b1a603d5b1101ed5b0fa4985ad9e4c05ad0a6195accaca25acb667e5aa3eb8e5aa3af185a9f563c5a9e9f7a5a9b562b5a715a7b5a58a18d5a44a8e15a0c122959fdd02859f191f359e358d959cdfbc359cbd1f059bd93a359ad0b3459a6196a5994e7485992d54f599283d559890c21598808cc5974140c59607d255956cc545953e53059515fe459473137593fd9e5593a4a725934d4225933a3bd59329de55924f3045923964d592231225912c1505901fdff58fb301158f8ac7058f2ba1658ed92a658da2efc58c3d32c58bb017658b6784f58ae34e758ab10f058a4f1c758a3050c58937a86588bb54d58787ca3586bfeb658633243585f6c89584e32ab5818c3d557fd13b757eebd7d57e82b8557e66da457e3a61b57d50c3957d00be557c8012757b62d4d57a4093557a2ed4d578f7b9c5787cd5f577cb772576d5c29576c0b785761944e57425a355741d441573b64fd573afb465732d2c5571a6ad65705aabc56ffa3ef56fea57156f89c2456ea14ab56db485056d97f9056d2aa2656b713aa569ff7f6569fe8cc56744f6f56717d9856515c735613ec9355f6598b55e8ad8955dedff255d52e7b55d3bab355c9dded55bddb2f55bb986555b31b835596af3a5594e256558372a3558372695565e07b5564a05d55648f845544c27755399d2755335855552d92ce551fb46f551da541550c0a0154db4a6454da0bc954cbbd3c54b71e1f54b5329354b4fa3d54b4c8e854a346ff549c8a88549621b254825a725479345e546adba2546a5d4154606ee8545c4d17544b5354543e52ff5431002f5419c033540eecdf540b9c8e540aa2ee54091e9b5406dcdf5401b54d53f7eacc53d45a0f53c1cc3e53907034537af1885373afb6536c1e455368f89b53492641533abfa8533493e2532a44415323a1ac53151e7753067e6a5305488552fdb42f52f41fba52e6edf652e6bab852da679252be77fe52a991fe529e157f529c8b11527c43315273e2805273c64f5272037a52633c58526178025244ca26523e72a8523cc85b5232c231522ad2e9521c2751520612f751f5798651f4b68651f3a89b51f0f69f51df1bd851c2398251b62ad551b4a25f51b0c4bf51a7a4ab519d85f451841937517d33ec517b100a5173b946516eb3d1516589875163aff751630d105161cef0515d7ae15157b937514dba9d51423acb513f8d3151122914511205ce50ef55b450ec4c6250dd2ec450dc3ad650d9659450d2ce8450c91af050ba894a50a546ab509a551a50802fec507d0f815054328c5050c0c6504efe5c504c2c82504475365039c58350261ad550257cf3500928625000f4f44fee50d64fe271194fe0c7104fd59f484fd461e84fb83f394f8a93694f7eb9ba4f74f40f4f6f3dc44f6a3cdd4f652e1d4f62ad1b4f58aa4c4f4ccfb84f4c10934f364fab4f2c8cb24f0c53a34f0bd2ad4ed9bcb04ecea1824ebee7114eb39f8f4ea4e4a74e9b820a4e9adea04e6d92314e6cdbe74e68ee7f4e5bfbe54e4b16b64e433fcb4e3959b94e19cb5f4e18313a4e0f26f04dfb08f74def706a4daf62264da647654da5a2784d9c8bbf4d8cbd5a4d82f7b64d776fdb4d470e5c4d46d58b4d4418924d2af7424d1c51be4cfeb8f64cda39574cd906024cbfa2194cb9a3e84cb944e24cb53e754ca9426e4c9683c04c923f5c4c8e740f4c8a09dc4c7906f24c6ee2b04c5e874f4c5c75d74c427b804c4029e24c36cf774c359d164c3369f74c295b7e4c1ca91c4c1b43994c12e5854c12803c4bf8fccd4bee7fb94bc8c3234bc2721b4bafcbe54ba918a24b9a1b334b974bc84b93002b4b8acf974b830b204b74d8c64b6632a74b5d38354b5b409d4b5973b94b5875e34b56b42a4b3132774b26a4894b185bdc4b01f60b4afae3ce4ad9f8dd4acacac14ac032b34a905bb84a811be14a6eb0204a6db4bf4a6749ad4a52388f4a4d06af4a3d62564a114e1c4a0942b649ffd5af49f6fc9649cf66d949cd20ea49c0ea2b49aa105049a6a6fb49a0f62e4998675f499323ff498ba0ec497398724967555e495f34234941d36c493cfff649375837491caf50491a8b6e4910c99d4907ed4e48f7c7e748f097ec48ea93f948ccf71e48c24592486ae91548641b20486028ac485d6195484e670b484d1fa1484cd7ff480bea7947e3df1b47d940e747d3514647d2d42047be75a747ac6a3d47a9262647a3ad3b479c1c04479b441147986eee47900fe0478b2829476fcf6c476cb9a04766a1c2475e3898474fde00474e076f47384aa9472fcdc74729219f472660534725906446fb24fa46f8c48446ec337046dea75846d9de7b46d84d8246d6fca846d247a646ce585846c7710c46c46c2246c10cf146b76f8f46b145f546aa2b95469df93a469a86df46885a884683129f467fd2e7466be117465d91f446521904464390f5462af77b462985f9462412304621ee4e460d8535460b6f5545e471f645dff9d845cc2e7145c6ce32458b933e458654bb4582f34145816683457e67914573d2b8455a87994550a196454bb1b3454ad82f4541211b453a8da74539edf74533b2c44530b734450315df45015fdd44e0a3c744ca288544c60dc444a7654d448ea00c448e6a864482f0bf447e5fb34473c75d4467add6445eadb344538401445226114428f6b8441ffbf5441f0376441979e14412c1df440ee052440d915743febff343d6817c43cf6c5143cd1cd443c36db443bbca1b43b260e9439bcef1439606e24392b378438ef4bd4389cbe3437e38624371a390436e7142436c253a43575b7e432b72d8430e10ed42e6466842da307d42d5a2d942c6675d42bf29e342bad0c442b5efe942b340eb42ac2d5e42985c8a4287cdbe427b55474276beb6426c48894264593c42585e23420c81fc420a575241ffb35241fb3d2d41e7df3f41e223b441df350c41de7db741d2eb1641d19d8241bb588f41b7783141a801c0418d1dbb41865c3b4179f5ab417700ca417102574168574b415f360b414d8906412b654c412aa46c41222a92411ef8fd41008c1b40fe683940ebd75740dfce1140dc2c1b40d4099c40ca751c40bb20d740b9c3c9409fdb11409bd9a1408703404075f20540625d3f4060d68540396e2a40260184402220194008227c4004230640010bdc3ffcdcf93fed7fe13feb50173fe6d5f33fdee4f33fdd732e3fd4af123fc5b56e3fc3dc573fbd1db23fab1e373f95a9553f7f64503f6e12be3f577b743f56c0453f5673b63f54d1873f4dd73c3f4ccfc43f419cb63f36d5393f35cc7e3f2e35ce3f286cb83f10d84e3f0da82a3eff622a3ef83d3a3ee924c63ee613c83edd7c753edb56ad3ecef3013ebcb3213eb8f2613eb789f53eb6ae943ea2fd6c3e82881b3e7dc5ba3e79098c3e6fcf223e4f596f3e3f918d3e3d409f3e28f12f3e17553e3e07f1c03e0738fc3e057cad3df826983df664f63de50aaf3de118463ddcf7a63ddc8f8d3dd99fae3dd4112a3dc4ed2f3db4b9e53db1edd43da4a9a73d5f07153d4fb4ec3d4f73733d4e3df83d4adb683d385f303d3832993d308d813d2b33253d2684eb3d22c9fb3d1ef3df3d19f3a63d13155d3d043fd93d03f2c53cefe8043ce3ad5a3ce1c77f3cde6b0e3cddd06b3cd763ea3ccea79c3cbf0a603ca6d5db3c9fec413c95db823c9464843c84e9de3c7f7b693c7d3df23c7699993bf688fb3bede2a33bc164493b963db43b74a9393b5e02d63b4073453b3590403b2a871f3b1d56b93aff73773afbc3503af1f45a3ae87f9a3ad629633ad1feed3acb8c3f3ac891b73abfb4dd3ab4cba53ab39e5a3ab214433aa39ab83a9c1dde3a78833d3a667ab43a6449f63a5c11153a49746d3a42eb333a3548993a0cf84f39fa0a7b39f9b04d39ed36f139ba42ee39ad0dc439819f18397cd0653969fb5b395b639b39570e38394c7147390c3f6738f4918d38dc4fb738da3cf238d2c84738cf33ee38ce592138b441fa38b3c9c638a6775d388c6484387ce1043861b66738572a4138563628385530583850bbc6383fd964383b95e93837aea337fa07df37f0087937e0b9c437de6b3637d76d1537abf0ea379e7ada378e76153786cb093775ed8c375c1e0d372eae60371326cd37021e9736e6bbf536a04096368b347a3670a64a366eeb9e3653c033363011283627b149360bba9336002e3335fa2a5c35f6fcb235f1f06835e2182335de83dc35dca95335dc581035d064ac35bdc99435bc66ff35ab8eff35964c47358bcdb835850e1b35712666356205fb35571c0835537b1a354a796235392d133532d2b93532a421352af12335256fe6350dcf3a3508ffe634fee6be34ed4f8934e4627434c0805a34be53cd34abbf54349bcbb4348e8e4f3484df28347508b5346aba9b345c62bd3455cec6344e1577343f1abe3433201d341f64523414bf8a340bfa7d340628d73403009833e8cd4733df327233c704b033c5384333a226f93396d31c337407ab335c923b334afefb3349f4ff3349871c3326f112331052e9330f0a523307215232ff14c332fe69e332fddc3d32e74db732df8bf232d4832832cec39032cde43032ba2ac332a9631f32a1eedb3297ffe4329504e23282d8ff327615c5326bf5be3253eb1b324e3423324758cc322d11783207015332032d1931fc96dd31dca52b31d17b6f31cb832131be9c9131bd47de31bc805431b413a031ad9e7b31ab1e1d31a21518319e9642319813c731865dc331658ca7315f2407315d943d314d480d314a405e30fbd89f30eae32c30e7532430e1003d30d5c0e530d464e230c9efbd30c5094d30bd38cd30b3877d30a855b330980ac03097fb85307365b73067f15c3064e1323057358630420772303b2c8a30368803303565d42ffef1752ff841ae2ff12ef22fe12e622fda60582fd974342fc76c0c2fc70fe82fb7cf022fb27bb62fa5a3732fa16b962f90aa252f8a046f2f58e2532f5605862f43cdfb2f38fd802f2be9742f299a7d2f23d1382f1929d42eecdffb2ee7b2952ee3e4ac2edae6492ec011a62ebf5ade2e965b722e93c5512e8f7f5f2e820a722e7cd6492e79a86d2e6d6ffd2e6b4c1b2e66ff422e5d02232e30754a2e2953242e2616392e1cddc02e13895d2e0c16882dddf5e82dc17f202dbc70b82db984272db5bc932da2e9192da1a99b2d9b335c2d982e102d91aa732d8b16c72d884e932d846d102d7d0af52d7c5e9c2d3ff03f2d34a2ac2d2a01942d26fcab2d1b784e2d19daf52cfb58172cfb2eae2cd6baf92cba0c762cb9b8652cb689962cb4e4852cb303782cafda002c8cf7732c892f0d2c83b2f02c7ad4f32c6da93d2c5c88742c58cecf2c4bfe782c46016b2c44a98e2c3fa81a2c20afa12c17198e2c157f202c02a6692c0253ea2bfc542a2bee3b8f2bdeb5322bd88d2f2bd483a32bd07a6f2bcf29102baf52fb2b9ecb032b7ef6e32b7e23c82b5fb8542b3511a42b32d1892b2013032b072abc2ae112eb2ad077db2ab41a5d2ab3c7772aae5e222aadd3272aa0f9042a889d3f2a7de0d92a7464e62a7112d92a53c9322a5306a62a4e5f1b2a4489822a190f6c2a02cd4329f217f129e8b70f29e6179f29e218cb29d1f03b29b4bd1e29afe86429a07a182974e642296dbca82966b85c295b44be29584b31295685af294d7ce129276e0b29200012290bd12f29032196290293ae28e84b0428dd2fd228d6b22028ba759d28ac023e28a9f51928a5358d28a33c0e2896903c2893e75628901d93288497632853b576284595942842a55e283cd6d02816a9fd2811f5bc280b5a1027d9cd5e27d90bc127d0a51927b108be279af73e27996b6c2794e5612792c17f2779203e27707e8e276411f3276372802760140d274e80cc274a812327284143271474e827131e4b270e4eec26fb67aa26eb3cb426d1437326cbdfcc26b0b66d26ae971426a54ec2269ea552268f79cf2673756c266dbb1a266d31c4266af81c26538ec0265176f8263218c12625cae6261bd35d260d080525f8f25225f5a43e25f41dcb25dec8fc25dbf62325d69dc125c9050825c6e99a25bea5a425bdcce925bc225625a38d9f25993da22587951825839be8257185512560018225573b08254e95d2254d9da6253e72c12517aab82512702c25000f5d24fd919024edec3824eabfb024cdcec524caa30024b47c7b24afee4d248eff23248e1e21247980982469ddd0245e8ffe245acd97244e786b2445a9902443e9aa2435e466242c34322418c17d240f52692409905c2405e46d2402386323fafcd723f90c3723d58b7623d1f4af23bcdfda239de179239c09f0238ed698238e92bf235c35992348840d2339fa222319fdf12319ccd6230585702303e48622f0761922dfcb5e22c8426122c8393c22c1944522b30cc222964429229563cd229368c622732bd8225e908f22447f9d22425508222cf8a8222a96fa2216cf0f2213b95222139e54221196d2220c19e721fb6e0821e9e89321e74b7a21cccaf721ca48f921bb744021b704e121ab0f8f218ed6f82185930321839e7e216e0af0216c71072169eadd2161e1a92159c2e2214d63682144c4fc213981da2139026021375d7221259dfd210c5db92102870720fb6f9320f7a56020cf5e1c20b59bc920a9a675208f166d208e46d9207dbe45206ca3d8205d18352055a2922038b59f2038263c20360ba02022aa6e20133530200ccee9200be70c1fb8581b1fb499a51fadfdae1fa19fd61f9aa3461f9109721f90a3351f6e1e831f592ddb1f38a77a1ef499c11ee8b6851ecee1601ebf0d891eb8e3801eb484751eb3f04c1eb233b61ea3aeef1e9848a41e81c9d71e75130a1e691f821e4c1e371e4965e91e200f4f1e11af141e0cb3fa1e0569881debaedb1ddb3b601dd3e0201dc9e1f01dc92e221dc53a051da2fe161d9eef5b1d9804801d97b9e51d7aa8791d4d2cb31d492cfb1d3d6e801d35a5ff1d34ea611d34d0c71d2602081d21e32e1d0f637a1cd53fc11cbee1a11cb205271caa311d1ca6aa3f1c9edfd21c9c96c41c95d4d61c84b5021c8195f31c7038651c6618ba1c5c8b2d1c51e7481c43a5651c3088751c2e46cf1c208ea71c1e9ace1c1b315d1c18263a1c08f6331bf71bfa1bf019681bec4ad81bbb532c1bb4ef161ba2c3651b8a9ca91b8507991b81958f1b73b1e91b450c8d1b3912831b1978af1b023c511b0237bd1aec87391ae9c41c1ac4e4741ac037511aba80641aa8f56f1a9f5bad1a980b3e1a9205e41a8f85a31a88906e1a6be9f61a5a593d1a385b9c1a35dc341a2e6be51a24365b1a152c051a1342801a121bbf1a0cd1d71a0a1a3d1a08af1419f353a919e89ae819e7aa7319cfc65e19c381b419c2be4e19c29e0319b5ac3b1998df65197791b519686060196100ae195db095194f55d019441747192b2df6191c8f5b1909bb3218e4fa1c18dab6de18a8e96b18a39157187918a21877c24318682a0c185fd8b4185e9fff1857291e1853cdd81844b49a182250dc1819e86b18189c191818550c1813bbbe1802f89417f30a7117ebb53017e6e9cf17e6d61217e5125317e278f317df247117d476d717c6dc0617ae4fac179332f61781fe011780e872176f2418176e1dcc1754730f1750bbf5174ad2fc1748035817311253172fb91c17242eaa171b10a017142e781706c33316d9d5c216d4ae7616cf557916bbf5b716b3bdf116a942c316a917c716a366c0169a87d71699d9091697cd171696ba18168392db167b1e451671efd3166e093b166c0639164eee60164da8b21645ee68163660f116266ee816151a0d16138ae816005c0815f27b9e15e426c115d8337315b64b5f15acf70815a5807315a318a5159cb336157f68a2157cc84a1574f273156893161567dfac155ab1ff15420e231537f01615259c07152166841516e8ed151652941510284c150d816e150d33ee14fbea4614f2ab1814e91ae114e6909a14e2160514deb1e614c3c9a214baaee114a71eb614a069431484db8f148242b014625da61458db1714446b2c14331b8d142d738c141023e5140e192513fa246513f478b613f333f513e7ad9c13d7064c13c7e3c913c5ea3e13be55c913b9b52e13af14c213a8417b13a4ef8a13a0a6bc139c42ed1395bef3138b07de13866e581378ca6f137791b013762b1c134ad5fe1340ba08133a969b13312149131f1611130dca85130d824f12f2f91812f20f0f12ed8d5a12ebcdf612d4430412c314c012839f5512769def125b7102123f5110123e9d6e1233a93c12259062122551b411f8c3a011f0980011ef520311cfc94c11c10b9f11b8e31e11b5184311b2bde411ab4d4d11a92418119631c21195abe11161447a115ff3851158ba7f1150f3bd114b4c6311460047110dc7f9110abf8c110953fc1101571d10fb567510f9625910f2496810ea39e010e42f5910dcb91310c4853810bd4af810b9cd1210b740c110b5acb810b3cf5310af961610a46395106a8b3d1062e4f61055c5911041a8be1038d8a71035934910307b59102f21dd101e0499101cf6f20ff286460fefbf870fdf71920fca644f0fc9dca90fba83020fb4b1120fb3a3270fa7e4960fa3b59a0f9a0d200f97bf8b0f9457c10f937f750f9130250f7500110f71ff470f45e0660f43a3ef0f3ad9410f3ad1520f2d55f10f1abb760f1897940f0808980f04dc480ef2a3320eec603f0ed2b8f60ecd4f990ebe36cd0eba20c40ea8c15c0e9f28260e8c78c00e8589bd0e57c1420e5356210e51887b0e1109df0dff5f120dff58120dfdb9400df35bea0deed4e30debad120ddb1f3d0dd74d0d0dcf369a0dcd814c0dbd572d0dab7b320da26ed10d9d5b500d9354840d8d55150d7c2c9c0d7b8b820d6e6fb90d631bdc0d51d54d0d43a4710d41e3150d2fa2570d246e440d07e4a40d0516d30d02f2f10d02538a0d0185930cfc10370cf813d30cf5a3b60cefd5360cc4fe490cc1e32a0cc176f10cc019ef0cb75df10cb272300caacb910ca37dbb0c8f985d0c8db4560c8119b40c7e2d4a0c6f0d8d0c6aed510c6817f30c5712740c53a7750c3dfcb00c3a32480c3287920c2273930c1c25850c18cf950c0a2a830bf409850bd74a380bd1d8560bc1a86a0bbbe1c10bad94890b9ceccc0b5eb3110b57fc780b4f2b490b47b6a80b183f420b0640450b031fda0af694aa0af684290ae512a40ada42e50ad58ef10ad23cdb0ac3a0e70ab4025e0a9f69fe0a96387d0a86f2e90a67741d0a3ad08a0a2b09830a28f54f0a1f00ca0a1b5df30a1a67d109ff79dc09f8c54009f1605709edecd409df7e5509df069709d76c5609c5436309b06d0f09969aaf0986a9c60985902a09796a990959fe1f094f55420948b18c09363d7c092b857f092b2f8c0920ecdb0920b1ba091b3b290918706f091563da0914e681090d795e090d0d850900746408faa3e808e586e608d25be808c29ebb08c218da08ba832708b7ee6b08b4f76908b3fb5508abc4a008a8d3f2089fdbb8089af6ed08953749088edecf0889269f088119500874e23908727e680871f9bc0851b9da08483bd50835727f082c57be0820be3c08046e790801a51907e02c5507d7260707d667e207cd574d07c84f7407b6109d079ac86c078af97f0784c94f071b946506f0940806dfc73706cb57d806afbc3506aa7b41068d2b6a0682401e066ae20e066992450661a63b0658f9770656574a062f409b062c7b7d0622b014061f5be1061066cb060ff073060bbb220609763806091b7905fae91f05e88d7305e150f605de863c05dbbdaa05cd808405c3ce3c05ba557905b647e505b1743c05a3d35c059c0a02059828b105886d6f058857410586cc4d057dd700057702d9056a1c79055f173c0558d61b0554a0fb054c85f0054b156d054a21c40543019905421ee5051da049051d268a051a87b80519e81a051912c205166c1104f8453504f4457d04f2ab3c04e8870204e54a6c04caf60404bea6e804ba98fb04acce1b04ab2f72049d22d70486002a0485e60804824c69047f7b4f047d0cef04742e1904620a15045401f2044cbf39044309a9043870760437530f0427735b041fc358041853300415da49040ea6db040e76980409d64004097c010404b0f903e5447c03cbe43403c6a90703b6f71f039e010003917154038c2ab30389f7b703866f470385339c0380dae6037fecfb037025ef035cc1e9034f9895034e8393034855eb0333011c033105b1031dca510313c06a030336ea02e6390502cdaaf202b9b08f02a6e3e302a2f40f029905890297f332027cc2a40269ef740269540f0260c4c6024ac46c024a6d0f023dd9b70229bd940218df5602136506020ca9850209111801ff65b401be5b0201b9bba701af05b7019cc38f017ed4dd016a94ab0153c4950144ac87014336f5013e95d5013054d4012a62cb01262077011856b2010fbec2010922f800f6259c00ee56cc00ed575200e0cb3200ded25100d7fb2000c722b400b7d68700b27e0900842be500769b250067f0f4004f1f52004cde8b003bf980001d3141001a8cba000a3a02000477ea
  | 7 => 0xff95e387ff7e69ccff706f2bff0f189dff0c97d8fedd9aa5fecaa8a7feb20518feb16d2cfe90f265fe628651fe5f1db9fe3f483cfe29da74fdfc0717fdb68d03fda927f6fd648367fd55487afd1b9344fce5f442fccf066efcc68e80fcbc5b28fc964357fc827289fc81ecebfc72bf45fc6a53f3fc5f57f5fc51437cfc507451fc4df5effc3ef10efc20a6a0fc1d477bfc0fe1f0fc08ded9fbde9c51fbabe21bfb87df2cfb3d0bfffb30ea9cfb110fe3fb0b0dc7fae8389ffad5307efaac11d8fa7b31e9fa5cefeffa352066f9ece487f9e17521f984f823f9808b10f95d2e4ef95c61cbf95b652ff949e43ef9413b99f940dda2f92cbbd5f929e25ef924998ff90ab7a2f90795f4f8e9ebeaf8e35d39f8b4d003f899135af897fa56f88bc90af872fb89f83a1ee1f7e702aaf7b14379f7a3963ef75d2847f732b4aff728954df720e8faf71669e9f70a4926f6c38e89f6b1e8b0f6807f07f66a4264f6653941f64ccc1ff5b7c600f5933c5ff5757acff5383b74f527307ef4e07c84f4cdff7cf4b9b263f4b853edf4abc420f491e871f48311a8f460bc6ff447e64bf44233a8f3e7bb2cf3c7c94df3ba49b7f3a54c04f3a1e0cdf381c165f351549ef34f30bcf33f2babf2f9b88ef2d3a0bdf28b038ef2301b52f219adcff20de635f1f9c521f1dd3c31f18e3a33f187fc0cf162d62bf1438972f135b1caf1339a89f12ccafef12cc5e5f1128de4f1106513f0651909f037f31beffe22e8efc08554efb8b475ef9070e6ef2f0603eefd1d19eefa6bdaeed7b282eec2a6b0eeb92c13eeb66159ee9338b3ee6c0d6eee2f20acee1cc404ee1aa022edf97b27ede70637edc29ff2ed5df699ed4c2b43ed4a0761ecd9559becb4149decae461dec9eee6cec6fb0d0ec3bedc3ec25988fec203108ec08bcdaeb9cdadfeb956bfeeb6adca7eb683b4eeb3f64b1eae92186eae91d3cead59cb7eacee6b9eac3f75bea96361fea5f00dbea53851cea500574ea318247ea30d049ea0d56b2e9a8592be9a82c98e9491b78e925d8e9e919d5a5e90213b7e8e9a1bae8b2759de84c6902e832d873e82c17b4e7e1dcdce7cde81ce7c605d0e7799311e7745ba7e74794d9e7350477e720c866e6bece49e6a49e56e678a027e6528856e651bf35e650a6afe63c0ae7e5ea60bee5bc1047e5baf2fde5a68c92e596ea66e55f37cce51bd58ee50c58abe5000416e4fcf1ade4ec372de4c6abc6e4b1ab2ae491757de449c91fe42c58ece410c083e3ecc8b0e3b5babee3689844e3601a7fe350bf95e34f9d5de3428073e321f7f2e2d580cce2c7b555e2c07005e2ad0e36e29a8b5de29a5834e2744063e2599401e23850dae1ee0913e1da3845e1d2799de1a83a0de197fd09e1816d9ae136620de12793c3e0d9455be0b32d8ae08d1313e0891e9be07bf33fe05df1c8e0354f60dff0b6ccdf9f55cfdf95d7c3df88025bdf57285ddf560423df53784fdf1f6314df1d3f32df14d0abdf0ffd68def21ab1de5a68e4de3f0a4ade364c33de155ae6dddbf4abddcac145dd8caf80dd7696bbdd2bf5bedd13e37ddcfcdcb8dc866809dc844427dc73a962dc6f34a4dc3aa9fadc313031dc2ef363dc15bc9cdbdd493adbdb2428db8979ffdb72e1cfdb42f9a0dafc6d20dafa493edab99442dab47844dab2d2aedaafd454da65c507da30934bda11781fda0b6d6ad9b8feb7d9b514add9823e0ad90512bbd8f09bafd8edfeaad8eb2cc1d8c606e0d8bb6ab9d8b37710d896f167d8908f97d88279d8d87dd185d8614bb4d82b6679d81592aed7b0ca05d78c9af2d78ae585d76be356d737164ad71da35dd71c19a2d71be52ad6e928f8d69b4f2ed68c8c86d67c4978d665f53ed633db02d62bf5cfd5ff90bdd5e9c802d5bf06acd5ad8d15d59b2562d5974951d5945bb6d5921eb9d57e843ad57214f3d56c278bd5591fded52721a6d4827ca6d47e41b0d45c144fd459566dd436645fd4084362d3e4ba36d3bca281d3b47427d36695b2d35140e3d34b7263d31bedecd309b76cd2d34360d2cfa140d2c1053ed29ae35cd273c5add24daddcd24917fbd21719c3d1f1b0c7d1dc9ac9d1a0efbcd19bbeded17d5e4bd17ad7ebd16ef184d16995e7d165ca4bd148dfbdd148d9b3d111fb10d111d599d0ff9511d0ef559cd0ed31bad0ece1f3d09b8661d099627fd08c9b03d065bebdcfd2ba27cfb9c512cfb42353cfabe733cf925681cf87c6dacf750504cf5817f8cee4265acee321dacec11e9ece4dcaeacd97858fcd8bfb4ccd70cc26cd45db66cce14664ccc99a25ccc4a3d2cc90ff11cc6a99d4cc22266ecc15d900cc0fb45ecbfc6412cbeb81bdcbea5874cbda0194cbaa4e12cba984f1cb850735cb727acdcb3137facb0b828bcaca51a4caa7c6d5ca9971b5ca7b2fbbca6ab0eeca52e704ca33ed4aca1a36c7ca0f727cc9782524c96d3b47c95f1d6ec94afba1c925d5c0c91bf1e5c905d11dc8f6c698c8f4a2b6c8f377b1c8e8959ac8e8467dc89a462fc86db743c86a789ac85da8dec837910dc818ce71c81506a9c814f8c2c7f21df0c7cf8345c7cc061fc7c83e7dc7b3582fc77bb40ac72a3f59c70a2ee4c6f51979c6dfc912c6d0287cc6b897e6c683790dc6767e34c66206a5c662064ac655b299c63beed4c60af346c60a0518c5f180b9c570d58ec5362054c527b3d3c5028df2c4d299ebc4c83623c4b46e1dc489c8c7c47adbfbc47728d0c46c1953c46a5448c4658793c444f927c3c66abcc3c02099c3b40500c38c7831c38793bdc371f6a3c3586c3cc351a1c0c317f85ac2f1e089c2e36c3fc2ce5c77c2620973c257e7c8c255c3e6c2271b55c217afe7c179da67c172d0abc15c1170c15ab6bbc1544564c13926d6c130cdb0c122472cc114795fc0f2fba3c0b3e931c0a35501c08dd160c0816f73c06ea38fc06e2c7bc04f713bc043c899c01d7303bff3c04cbfd6f441bf9c7ad4bf8fd302bf885907bf7b4babbf775d18bf633326bf4ca02bbf286c8abf1b5ce5bef16266beccbe87bdb91170bdb642d1bda14f82bd4c74a3bd2adad3bd28b6f1bd107438bced9961bcdefb9ebcca66eabc8d5175bc6b43c8bc4ced39bc1864a7bbe76c6abbe76332bbc31b89bb9d03b8bb9b0a56bb999514bb703c68bb699c7dbb4a2497bb47eaebbaf3dc83bacc45fcbaa926f2ba4f3585ba2435f3b9edc54eb9e83093b9dbf0dfb9bb1159b98911beb9381571b8fc4b29b865cf82b853e217b83aedc0b83971eab810fe86b7c08c6cb7a57398b7991f0fb77f08f7b73e2895b7150252b70c2a5db6f58736b6f0f6d0b6d29da7b6cadeffb6b2d298b6a09f6fb64d4410b638bf64b6155c4db605f0dfb5e239d7b5d0c1f2b5a94b4ab558ba4bb5588cd4b5520d19b542865cb5108824b50e68d5b509cc26b4d7c034b4b84b9db4b6a410b4483a48b412b63cb40b087cb39fc459b372e513b33d3c2db30740a0b2f3c098b2e21abfb2cb4e02b29513eeb2812c02b26efc1db26eb3fbb25fefb4b21da905b215d286b215c970b1f87811b1d5f6a6b1d0d671b1c679d9b19f5dd7b19d39f5b17ef062b17e41feb137f909b13460d6b132f1e7b0d06bfcb0ade944b0ada93db093ae1cb0673ed9b05d04dcb05bef6eb059f74db057d36bb0538f2cb045ca1eaff738bdafdd107cafd212dcaf9468e8af639211af626ab0af525d78af4f107eaf412325af29ea9daf28f8adaf1688e4af03d2ccaed557dbae27f126adfae1b7ade9b342add48bc5ad8f56c9ad821dd5ad7fc8e7ad67e5d4ad59b116ad42bff3ad3cd26ead3c699facee80cfac76e1d4ac53333fac350f70ac30475eabff3f7eabf963f4aba7b9cbab989e3dab93b490ab767131ab72acf1ab239210aaefa8e6aab60c8baaa39b40aa8de610aa8404d3aa719d08aa50bc1faa1ebde7aa039d45a976e6cfa8b53133a87f8b80a849a645a808b1eca80048c2a7d61c26a7b571a8a7b4e2b1a78471fda77c71dea7555616a73a24f6a6b98efaa6abea5aa6a44c78a6935b1fa690ec92a6869698a67167fea660bd05a652f0e6a651220aa63fa1a8a632c75da62f42a3a5e5971ca5d17687a5c16e16a59f784fa5977969a57908b8a51c769da4e33e68a47f7f0ea4746a1aa4557fd1a3d9c89fa3d2b3f3a3927bb4a36f80afa366f0eaa35be1a1a3587a38a3320e48a316ce8ca2d86400a280e10ea27e1654a2486996a236c15aa20f53a1a1e51731a1c43abca1b0484da17593a5a1605462a143956da1303adca10d7541a10b7186a0f4c974a0d2f58aa0cbe492a0c16239a0b9c62da0b7a24ba0a1ea53a08af194a089943fa07a2d00a01022e89fe7e6039fd271c79faf6c259f7657c49f64b2299f633ac79f3c4faa9f174d429f11d3089f0cc4f69f077f219f02fbc89f0266269edd40459ecdd4d79ecc50239ea7625d9e9ee2ab9e8e07949e859f7c9e5deb1a9e2f90359e0a6a549dfd91fd9dd86c1c9d92b37c9d8d52599d4dcc349d331e8f9d0cf30e9ce5fb1f9c967e5f9c945a7d9c8e2fa99c84176f9c6dc3359c60489e9c2e4a669c22a4bb9c1aa3de9beb6d3f9bc7c4bd9b803b469b530ff69b4f77c69aa94d819a928d709a1011599a0fd42b9a0ad9ae99da5e8f99b694b599858c3599856430997144189963b594993194f598f7b9cb98e2e84298db115798324cc797ef28c497dd2bff97c6c1d997b6b8029799f3d6976d984297487f25972c2ff89727905a96ffcc4896f9b9bb96f9161696f7239396f4ffb196e8a37896df792e96d6d7b296a75681967f7d1a9657a409964cbe2b9636aa8e96318c389623487895daab6795b5a8f395b3b52a9563feca950cd48994ec495794e46ffc94d299f394c7237694c5c70d9480be699472e7ec9470795f945b98889450d39694443723944049d2942008cb93fd045b93d0c2e59383801e93803ad59376ac089372e6d293617f40932c6b9a931d01c092fce75d92f15f8292f0a71e92ec9c4392cb813d92c21bcf92b176d292a5a1109253f6e7921172ca92107367920051d991fd78d191d7610091abcea8918cd52c9185b6d79172ec74913041ef91215f8791119b159103c58e90ea851390e7ba5990e0224e9088b18a90888d1a908819b0906201df902c149990164e278ff3a2548fe1bcb88fc4a3fe8fbfd73d8fb751fd8fa698d38fa0c3338f8172f28f608a2a8ee145058ea0ef068e518a088e3c05148e0193328dd7513c8d99c7f68d8ef8f28d596af38d4289aa8d3353228d1d63c98cc78f1f8c69d49c8c5844928b97bf728b87abd18b73b7118b7342138b7240498b44e0518b3d94368b217d9b8b182d378aedf65c8aec7fdb8a7ef10f8a7b4f848a760b2c8a73e74a8a244a518a21724f89fce06689f46beb89d6c8d089b0b0ff89a2e65f8979c49a89329cc388b8ba278851bc02884f9280882c9621880c08c787fedce187fb319287ef9e2687e6383087dc77f887d9b700877dcba58773539d8767195d876603498763df67875c135b87369ed387344fb9870e37e886c59ab986bddb0a86bbb7288697c33986959f578682746b86561bc2862f954a862294e0860af9b185f1384985c0e96785b965c2857a6ca18562bee0855454d0855372a6854d250f853dcbfe853823c0850bbcc58506258884ffa36b84fcfcb784e8cd0184da531c84d6b06084d48c7e84c6bf6b845f09e78432e208841ced13839341f7837f974983623010835a716882ba779b827e2f808269b7d78266a86082575b9a824897438238fa0782336e5b81fbb4e281dc29e081dad22481b0ce7981b04fb2815f2450815638d581538ca38152015981307cb2812d74d280e8dd4880ddf88880dcad7780abfa50808c58cd808c4e5f805a5027803b6f58802c03ea80160d8580063ef77fc364147fbbc00c7f6c61f97f6899677f369b2f7f23b4677efe8e867e4630f27da1232f7d9e08b37d77f0e27d5ae3a27d5aa96b7d546cd07d0cc09b7c9c1d7b7c39eaaa7c07ec727bf4dce27bea95f17bddb0f77bb88b167bb6de097baa00cf7ba1f81b7b9365357b8951f47b5698fa7b5647b77b4a54537b0dfa207ac1e8977a71d6887a356c6b7a0e696079f93aa979e9437f79a41dbe798bdecc798a1e7879566cb97940f457793f27ea7937edae78f005e178dc6fb578b748877888f9f978854a4f7879046a78597b99784bee8077d3227d77abbca3779ab1aa77490781774572c8772f26bc7723652e76e7a56176dd7c9376cf95f376bc04d276af2c5e767130b2766f0cd07664d2d37651072976308891762552897614cf707611fa677605cc9a75e2d13875b9c79b759f0f71759e5ac1759c36df75723155756c5c89756a38a77557c0cb754d6548752dc2497500dbd174a5d91b745aec58744d829f744b1d35743043107429b0507428ee20742309c774104b1973bb754773afdaaf73424bad733373ce72f8b75c72f6a3cc72eadc8672a2ad9f72990ede728b18de72550126722dbf5b720356fd7200f40171bff11271bbcd86718ef7dd7118baaa7106e24b70fb019370dfa20570340c5a70020e226ff0f1fd6f9f47d46f7401a96f6007466f5a4f8d6f2ad62a6f0876bb6f07706c6ef5fcd26eefe8b76eea8fef6ed706ef6e7b92dc6e107fe36db0f3486db0d27f6d785f706d6c01e96d515e5b6cd591616cd188926c8e648f6c7e886a6c65fda46c5b13e36c58f0016c4c8a326bef88f56bed65136b6e0d726b4ce41f6b17a57a6b0024556ad5e6596ad12aaf6ac78d4d6ac748216aae7a2c6aad45346aac1a8c6a882ad46a67dbdf6a5f71aa6a5d4dc86a5b9b0b6a2e51256a29197a69c7337e69b7064669afd40d698ac5346959dcef6953df5f694fd4c16937e613691c03416915f9976908826668dbef496893ed98688bf75a686f0fd46838281f68149bf667e1482667ca41fc678bd80e6786098e67755daf67613b216717f9876715635f67133f7d66f0c57c66d3b289669f8da466853a8e667c76ae66755f3a665c1677662dff9c662c47f26609375666037ae165dc557365d1f4f665b215e36578aaf3652c8cf36527ed556527c8e56514b8d1651492ed650a341d64f5234364be145764b8a07b64b1543664af30546499a9d16461f119645183f2641b44276412384b63ef02b1636de5cd636a7fd6635eea65634aab66633b418c630b1b2a62e6448262d9745462d4137462cfb69e62c11ea162869533624eef30622ed0c86225194c61e084ed61e0086161d21cba61ab14f8618f677c6189f1be6180729161501dc8613f9f536116fceb60b95a50609b1e6360936856606676e0605e76fe605cbd9960468d4c6036fb3d6024ef9f600d4c285ff7fc595fe41c1c5fe2ab815fdd8edc5fc0868e5fbe62ac5f8d32275f6da76d5f6b838b5f4705cf5f2763985ec945775e8c194a5e83aad95e7f5f995e7d18255e66f3695e3a6f215e2a39045e1d80fe5e1549405e074f9b5df591085de39d9b5de219b35dd7375a5dcdbd7f5db11f895d60c5b95d4e667e5d2e0edc5d16ba295cfd44455cf194485cbcd1b35ca79eff5c6b278a5c551c065c2f04355bf00cb05bcaa03b5b9181df5b665b615b64d6845b5853b85b4772925b366d035aee61d55aec3df35a9b562b5a6df15c5a58a18d5a5638275a3fb21b5a03590659e80b6c59c2e58b59ad0b3459ab6cb959aaf36c598808cc5983bd2c5974140c593fd9e55902cd4e58f2ba1658a6d4ee584e32ab5818c3d557d36d69577f9e2e574bb3d157460395573afb465708f3a256d2aa2656a0b43756927ef356905b11568e06df56656949565b9ef9564dd51656404368563a37a455bb98655584136e554f108a55384032552d92ce551de337551da54154c88cfb54c77c9154b4c8e8549621b253c2f032539dca51534c7b83534a57a1532755a2532531c0530c19c05303bca352b7824752a991fe5284e82c5280f00e527364405272037a524ad0ce52360b2a52196a3952090d1a51f3a89b51e3e73951ce8f7e517d33ec517b100a5128308c50faed4350fa9b6950d9b6e950802fec507d0f81506058855054328c5039c5834ffc11dd4fdade654fd4cd4f4fb1bf7e4f9a6f9c4f53e99e4f2dd1cd4eda14654ebe95ce4e9577db4e61a05e4e19cb5f4e0f26f04dfb08f74de22d1c4dd789264dbd073b4da647654d8a8d024d72ac9c4d6cbef44d06f0654cfeb8f64cd7a5754cb7b7114c85b8d94c12e5854c0871ae4bf906404b7c38334b5b409d4b5875e34b369cf54b359bbd4b039d854ac781434a2ca92c4a1fd1be4a1f59044a07834b4a04732449ffd5af49f9413349f6fc9649f6e88249eed80d494ec043493bff954928a87248d6f43348c24592487aa712486a2e4c485d619548382e5a482bd93048142b5547f6990b47e3df1b47afb99447a3ad3b4767959947384aa946f8c48446edd5bf46d6943946adb62c469a068446240c664611200c4594acd5457e6791454302ac44dd44ad44c60dc4441ffbf5441f4db4440ef2a0437470334308e54542ca8df142c98c164276beb6423f470d41f254df4198ae414186c9f141856dd44178cdfa413a819d40f09ef740e8d77440dfce1140972d4b402601843ff6b2a63fc5227c3f7378533f4d85f93f073f463ef546bb3eec72c93eda28363ebd75903e4fc35b3e3469553e2ebfaf3e026b1d3de50aaf3d6dfcd43d2b33253d22c9fb3d13155d3d0c52e53cd763ea3caca45b3c9fec413c9673bf3c44c9963c412d2b3bcab0863bca20533b4073453b3590403b21f8143b21149e3afbe0433ad1feed3acb83bd3ab732423a9c1dde3a550f0e3a52eb2c3a4895323a2052b73a0938a939e5734a39d2aeac39c68d2639ab55493962ae2d393acd6a393125483913d19c3911a0a5390215eb38ffd8bb38cdda8338c2277338a6775d3888fd09388375a43862e5383861b667385667eb382f3ffa38220c8238145fca37fd41c237f265e137da32de37a72a5f379e727b3767f30c373e0f1a3718b5c736ff022036e6bbf536d9e2de36d8ea4f36bf7bfb36a1d25f368703bd36715885364f4afd361fae5c35fae3d635f8bff435f8a89035a939ad35a715cb3557c78a3532a4213517d776350d8cb53504e86934fbf96434f1227734eac0a734b7756d34859789348584b5348360d3346fc3be3465cb443433201d340bfa7d33e8cd473342164c33295af632f5803e32e21df832c4b6093207be2531cd4aa731be9c913156d5f83154b21631353cb730ed219b30c2898130aa1abe30a855b33090956f3085a2d13079d6f730564b83303eeb46301ed3da3013678f2febe1892fe666952fbc91dd2fab71f32f5106ef2f23d1382f1b364e2f0613282eebf91c2ebf5ade2e93c5512e806e2e2e4aa8842dd433d52dd20ff32dc0efa42dabdb432da1a99b2d9a12db2d4762ca2d4643a02cf1ea9c2cf056e32cdb117f2ccbd2cb2cb3b5032c9e1b612c90c56c2c8967562c7803902c4d7e932c29bfef2c17198e2c02a6692c0253ea2bec87912ba82f6d2b65b25e2b31babe2b2f96dc2b0abff22b0897212ad54dbc2ad077db2abb460f2ab9222d2ab6f0b72aa177c82a8195912a76e1592a7464e62a65d7d32a40b1f22a376c152a10e0a72a0277cb29ee4c5529d0799329a648982997073e2977d7a62975b3c42966b85c294d7ce128e3bc7f28be969e28b927a228b18bba2896903c288022112869e56e28569522283c52b1283703a12834693d283432a42812d2302803b60127d90bc1279dddfa278ae21627697cc02742396f27377e8827284143271474e827131e4b26fb67aa26e9f87326b257c826a54ec22697207a2691aed6268f79cf26587770263ae90425df81d725dec8fc25da519125c76c5725ad839f25a183d725573b082550f7a8254ed3c6254e95d22542778d2517aab824f95b9824d343c724c348b524b4617e248d8459242c3432240f5269240d893f23d58b76239c09f023847069237a962c235c3599232204882319ccd6231230ee22dfcb5e22db123422cf256722cf032d22516bc72238061022352fa22212acea2211e86721fe8ca621fb6e08219b73b821994fd620bf30ed207e9851207065ca2058054f2053a5ff20152c661fe6a9411fa00ea31f3aa71f1f288d871f02a5071ec8239f1ec38eb41ec348721ebf0d891ea466e91ea3aeef1e5a7cc81e4fdfcf1e3464f71e2635e21e0cb3fa1de7083c1ddb3b601dbaaaf41d97b9e51d7f470e1d492cfb1d47cf6b1d35a5ff1ce59ff51caaba4e1ca540441c9c3af91c95d4d61c84b5021c73521e1c5171091c3125511c30b00b1c2a93a91be28a171bd26a531bbd64361ba06c1b1b7e9b181b7980691b4c9ce01aa098c01a29fe141a13428019f3fced19d9034919d59812192d6fd31923642c191571401907580218e0855e18ac072a1888be05187ba1611820847c18189c1917ebb53017c1ec1317568a75174dae8b17464529170b91b316d4ae7616c8e0e916bbf5b716b8465016adf97d16a966951698b46f1688d39c168392db167c7635166e05861630197515e4dab715e426c115dd60bc15b83adb159cb33614f2ab1814f27b4c14deb1e614c3c9a214acb140142d738c1424a398140e192513f478b613da300113d9db4f13d1c47713ccd3d813a7dd17138e4f9b134448e01340ba0812a9758e1294fe8212900475128f2375125c2cd0123b543a12239887120b7abf1206653211cfc94c11b2bde4118ba88d116e6b5e115a22f9114d58c6114b4c631138c96c110953fc10fe0ddd10b9cd1210a26b581093813c103fb20110307b591014bc6f1001ada40fec500a0faece830f9457c10f527edf0f45e0660f01234d0edbb55c0eab36600e4a1b160e0dd2700debad120dbd572d0dab7b320da26ed10da1f2d70d7bdb060d6e6fb90d4972f10d3afc7f0d1440260d08fe470d04b48c0cf5a3b60cd587dc0cc295fd0cb983d40c8f44440c5c8c4d0c3dfcb00c36747c0c3287920bbac82d0b9ee1050b9224d20b5eb3110b407aa90b2f88eb0b0995440af69bfd0ae563c80ae512a40ac3a0e70aba5daa0ab86d8e0a9694710a96387d0a91948d0a7561a30a5060e70a2b3b060a2b09830a1cc5b109da6229099257f6092eeb050920ecdb08e0c57b08d25be808c218da08b7ee6b08b3fb5508abc4a0089af2380895374908703248085da0f2080def8a07dbf15207b0988d078b72ac07511b5e06ee16f406d3a6090689328706791df2065b8e8906415e97063d178805f4962005e150f605cd808405a1b6ff05a0c6e505886d6f0550e3ed054de7c4051912c205179d8204f277a104ed9025043dd48803f7b5a103ce133203c3cec8038da299038c2ab30380dae6036b74d103687cb8034e1c74034855eb0333011c02ecd4c402eb1da2024b170e01fc136801d4a25f01d27e7d01be5b020122716700e0cb3200d7fb2000cea22c00c8fbba009133f600748b4f0052870b00506329004d6df4003850c6
  | 8 => 0xf6b1e8b0f3a1e0cdf2f9b88ef2d3a0bdf1128de4e2ad0e36e1da3845e1a83a0dd896f167d82b6679d69b4f2ed35140e3d0ed31bacbfc6412cba984f1c72a3f59c2ce5c77bf885907bf633326bdb91170a690ec92a236c15aa1e51731a0c162399d92b37c9a101159976d984296f7239396f4ffb195b3b52a918cd52c8dd7513c6e107fe36c8e648f5f8d32275a58a18d598808cc4b5b409d48c2459247384aa93d2b33253cd763ea3532a4212e93c5512966b85c1ddb3b601c95d4d60cf5a3b608d25be80333011c
  | 9 => 0x333011c
  | _ => 0
def PT_I : ℕ → ℕ
  | 2 => 0x6313000003332000000312000006310
  | 3 => 0x1521400001d22100000c31000001721300000e21400000720400001b33100000b30300000721300000120200009034000000e21000002b32300000720200001134000000c33200002333100001a34200000132300004333200005960300007421300002233200004a31300005332400007134100001224100000f31300000b24200004823100001d341000038224000014340000018341000031231
  | 4 => 0x18d35200023f3500002913500001e83510000f93520001372100000f03520000003020006bc2410002fe2040002122510000bb34300005f3140001683410003242150001443520002ce3500003082310001153530000472150002c524100007930300062425200002535200001f35400001c35100001834100028335200004a24000023f3430000b135000002fa130000773120003473510000ba2020004c63400000423510000263500004ec2520000b121000000431200041b31400018c35000040c20300052b25100025e2230001bc22400015835300023a23100044635000011331200013f35200020f3300001bc3340005327300002fb32300011534200009735000010a3530001033520000fd34100011330100016e3310007262250001c82340001433140000ba3530000b43520000a335100009734200000d35200005f2020000af24100015b24100004435300051134000001935100002f6340000003530006003240001063530000ed2020000f4b310003413230003883140001a03230001c934100027a2140000542240000f4a210000893520000543300003143130005323320005622510006193510004d8b120004983400001d821500060035000027925000008833100038e35000038c35000017a35100050622400024b2520001603510004d8b130004f020500004a3310004ac3430004d222400002fa0200016e3140003333400000703030006883500005223500000b433100007030400009f3500004203310008823500004003310004cd2240004d23500000ff2150000443200000f932300013c25100008b3340004b435300067123500012e3140006063520003723410000f02150000a03500000f334200004825100043435100031a3200002e132400007725100016631200030d21400020f2510003a63520001373400002c82040000a03400002bf34200013735200002633000050d3510003653510001e73400003333520002c82120002c52300003403040004722120004323040000d434000059422300078a35100031435000030d35000020b3240004d02320006bca030002223520000cc3120001c934300002f73000020335200035431300037925200002f0000004293530001933430001de342
  | 5 => 0x13a0350000216b5200099d230000a3e360000fee3600013ad20400145d7300002ce204000d7b3600011f9205000a3822600057b725000dc336000036a324000186241000d863500003ceb030002dd7040002ad3030003923500002f230200027a352000b8321300064c30500054a7300003fe341000a5c20400034c3140013c73500011d12050002a56140006e03410003e8361000b26260000c57360000fcf362000b6c2500000583150003d8361000360350000e4f2050002932600003ce352000e2d35000015620600025561400101a2050004ab304000518231000cad20500090d36100052821000022d30100044b3400010143600003e7205000184731000fe13610003e1205000bb53500002e8360000e2d36000025e315000ccf35000077735000020d35000039c304000201360000435315000c3b251000529360000b7f3400001ed3400012ec341000cb536200031a7310005233600001e636100042e2210002ba314000ecf3030003501010009502230002293130002a5724001361206000b5e3400004403500001722260004b475200043a36000011320500012bb410004363510001c13400008d173000031f260000449a01000854203000200304000f8d2500004dc34000058f260001319340000dbc360000470a130006bb263000ffe3600011903610001ea33400069b35100108120500048875100085b3520003583600004bf36100123a303000f4e361000040330001299360000e6e3150005f736100080d26000016f3400006b5203000e673140009e3301000718730000d7035000099b3230003d73500007e1360000a2220400141933000019525100044d754000eafb50001226260000dce2400001792100002d5331000d70360000509305000c58331000ecf350000262330000a96260000762260000467331000ad236200042d72400024f204000ccf360000a1c3600000f835000042175400137e350000e133150001306140011ed35000094d34200048c20600026234000032d30100023320400085b213000e85260000f4b25100031f2300004473020000ef36000081231400068f712000443360000a6c3510000443200013a0360000c152060007cf36000064a2030008c4361000287354000070340000a6736000087f23200028636100018a360000d8735000105720500010f314000cad20400055736100039ea530001053040003ce752000e6820400127b250001456360000025321000470a030004153500002aa21600015836000003a2160007fd3600004353160003783600002c92100003173510003a67530010ea2600007483610005a23610001843320013153400000cf31500076e3500002753020007243600001731010007593500002183520002e0360000a0b3610004497140003b63530002ba232000c483500002963040008b03500001392050009ba21600036675200093f36000009c3030010df204000f4536000093f3500001da101000b5d35000008f331000f1d360000090260000a90204000585204001383260000068b02000b6c260000894360000016351000ffb3130001ce3310009e232300003e2020013362050001c73620001307300006cc25000030a21000000f20400032575300036e36400003c32500049a36000031873100058c2210000366240005ac360000191330000aef3600008fe26000014230500028f360000226350000b46240000d9536000048236100011135100050b26300074b20400050b25300034c3600011a330500018d3600001a72060006a635000033f3300008ae3500002b32410006c33130007862160003373600009c23600003c2316000b2e25000016e35100059821400016d3640001502050001786500009b226000056136000020c36000036a360001162205000f98360000cb5321000c93a51001221341000027341000eaf7500006e03150003043600000863250009862600002f63600011e22040010683500000f5340000975305000a7d3500001d6360000f84260000597360000375313001180205000dfe3050005982210001b43500000e521000009d20400120d36000003673400002a3620002d835000009320400109f3600002cc36100007c2030000ea225000354314000b462500002ba360000b5c3050000de32000073f73000029236000017a30100004b2200004f13610002a33600000d9214000ddd31500009175000064c36000025e3310001242020004ae23100083d24200003e2050009df2050001163400000d3304000069212000068b0300134c3600009203500008cb3630006ac360000a3e3300000a935100017222100007b3300002863530010d430200016c22000015c3040009ee36100000d3030005ee361000f39250000e3136000009b36200083b2360008a73420001b8305000147a0500114330500068920400123e3600006a6360000c6e3610004706120003743400004112610001ee3120005ab35000040e3600003f62610011b13500000a136000110a3600013203510001b921200065a20300090120400003835200028a2060000e02050001cb743000f012040008c62600004c623100027c3140002663600009943620008ae36000064a205000378305000e743130000ab312001217203000b473600001a27410001a17510013ca3030005fc216001114350000360304000421610000b3d3400008713500009be3230003b025000074330500062b20600060f20400055435100018472500080834000075536100009926000038f260000178724000077302000f7f2020000e12060003ceb5200038f25000054033000001b361000d08301000be32500003b43040003443400000873200010ac340000e2232300012132000005836100071a20600053935000002e3230002ff3050001476050007db360000f0b30300002821000006d21000055031400012a743001089350000a1f205000d1f36000070025000012121400001b35100058a36000011471400131935000000910300003a2150003f831300015f3040005ae236000102742000f0120500046a230000166360000b02321000616335000072202000c3c350000550361000d122500000e97420012b325000039e702000c433600002ce2500001c731300027a36200032b231000f8626100052b2040000d673200007b3200004013200006dc2230000bf74100121d32100117826000013e3030000b2714000886361000aff206000cfc250000ad936100118c2060009b130500082720600095020300095232000003820400039025000105126000037430500042f36000030c36000006c2010002633610005ae32400026a35000008931200052c2160011a3360000b20340000266302000da62040006912410002ae2400013032250002557120003193510002ae2300000687250010a82050001c1330000a7331600017222000054c36000008c3400005cf231000c50360000dd6205001120305000147a030000053100004823150010313600003443500002882400001ed35000001a22300118c20500009b350000030730000691204000797250000ca73060000d336000027f261000086205000091350000656230000385303001073202000b13a0400093b712000be6204000cea26100049f350001184351000e8d303000def2100001c136000005f36000007e2030000f4206000057363000a2033600069336000040035200034436000014236000022d361000e063600003ee34100054a75000001432000027d2060008d5340000c152050001cd20600003d1000003df3410002322600000c93340010acb40000a7e36000066d23100062b20500021d2630001146100009f03500000033630004ca3310002fb35000009e3210004153620008f13610002a8360000255a0400070c2600000dd1000005be20400134320400101a2060001de2300010e0360000d8f260000b8f323000f2f22100060435100076d36000040725100038235100038136200044621600132d34000005630400004f3040010c232100099432100008620400052430500098a3150004252260000c03100003523210006b82410010dd2040005f63610008f5213000f9b36000038d304000302350000b4d2060006fe2600003c4361000224360001081206000ce32030013012250006e7330000aef3500002b9360000dd6206000ae4341000adf20400094b230000d85340000fda2050000ee2600002923030000a830200103936000051a3050003d5216000dca30500038d3600005b236200027f20100133e2150000e430100026f3230011cc7050000a13500012832020008a1205000047303000bbd36000032c704000da620500015520600112a32400042e3340007ef205000c9eb21000515216000edf350000f8f2210001343600012863520005793610009953050007ed2060006ef20400121136000031a71400018473500003936100038d3030010952500000e32610000e32510001952140011a73510001b6212000bdc2400003db3230000d426100054b3510005fc215000cbcb0200039c3500010e6360000eca204000896314000bbf36000074121000102c20400017e221000886314001211350000004206000fef624000deb340000e38240000143b400001bc203000035361000c34206000301214000b03250000c503500008803500011a63600002c43350012b32040003dfb41000dfb3050009bc610000f9830400000b260000909360000f5521600090836000038c3130007762050007902060007d135000007e263000fef61400141f20300025c3600005b435000045320600085420400002222000030a216000be620600017030200031ab1400096934100054c3400001062140001b626200007c23200002a35200027a32100022e260000c702160002a32260003573340001523210003ad2100008f7260000da93150002db2210005eb3610007ed2050002a1b02000246302000195210000a1c340000737340000b462600007ec304000012220000a90206000ac036100031f3420010563500001e331300008f3030001df340000294221000abd34000047a36000143f2050001d53420008593600000d421300028a203000ff2713000fef734000f3926000031d304000d2d36000034c3200004252250001e03200007cb30500002a3200012da205000094305000790205000c8f3600007192410001b03230010282130005ea26000020130500099135000015c360000577361000c3c3600011f86100002d4314000070221000eeb3520001943600001e6315000a3d3600006162410005b3330001116303000efa2260010a736000018435100028236100122e260000001212000998206000d8f25000010c350000cea3500001773500002152020001c13050002013400008c93600011c0340000a3822000076d3050012ea204000b50a030001ed3600002193600011123500000b43600002222360003733600002a4250000113206000033321000fef6210000d1202000223360000c35205000ca730500126230500006920200101e360000646360000debb40000194231000eaa315000a1d26000000536000143f206001251240000db53600000ea34000009f32100115d7520001b9216000184634000f8c750000155205000e723600002273310001fe2400005413600005512060006043610010193610013692050003b722000021531300079726000112475400093e203000be3260000f9a360000b5074000100026000063820500082d360000f4b730000006320000dca3600010193510001c734100040e35000030a2150000973510007813510009ab36200010c360000ce32050000e026000007c3610003493610001ab342000216b41000982330000d863600012b326000006835100002035000085f303000ecf3400000002040011622060000ea2310008fc2040000ea2260006592040006dfb5100012123600069c3600000bd206000263351000a3e350000db63610013bb2040006dfa01000da13210012a836000018f33100094370400147020500122d3600003ad240000485301000b2e2400008bb3050010653600004233050000393010001753600002e336200017921600015b20400000335200018462400059f2050010252600008f43600011ae305000e16206000ac5350000184b510002c2331000d5130300042920400058f20400070c25000026c3010001603600006f13400009833500002b324200006d2160008d53600014493030004153200009bca0200078b30400044426000029234000068b362000aa3613000524360000be620500025d2210001476340002ad353001111362000048223000acc304000f14205000d51360000e442600006b826100044b36000070536100003a21000098b340000672360000d62225000362251000b1f7500000ff340001116304000b8020300110e304000f27340000a2ab400007c22050003813210000d335000095b2040001a533000046e36000098d20600006c20600006b2060000f231400106535000006921600012bb3000064b360000016361000b9430300027d205000120206000222235000b903030003173410007d1360000f7d31400074930500088c360000208226000ec336100048c205000bbd30500054d303000b6a313000d8f2040010643150000222260009e42150001ec2300001dc20200014d30100102a36100041c206000cf33600008713040005773140001d130100111e20300057435100085536000120c2630002e03500000f5360001394205000354361000e9c3510012f8206000216b42000934251000c8f305000217361000e8d3600012a121400088030400054d304000e9c3610000be260000078203000c8a3500006b7260000e31361000e69360001371260000a1026100081a3600007743500010bf31300018e2100001476120001e8361000c6b360001306360000adb20600075e3500002463030000172300003e72060000686240002ad323000f2d350000d98350000b58260000255a0100003820300008a33000101e350000068b51000094302000511a040000283340005093040009e330200135935000002231300028235100015e301000eec205000c9ea010007d932300001821400008d231001117731000f1f2040002392600010f5260000124214000f4b7540003e8360000e693500013a2360000064223000c4f22500052635000129a3600000003350001ab36200099536000004c2010001913620004ca2200009622030006df7510011a7350000124323001470204000dcd3500008c5a0200015f360000f41260000a1b3040006ee206000116360000a213500010a82060004b032100025730400044b350000527240000539360000e9d303000ea63010000132010005c03600011453600004af3610000f32160006ef26000095b25000009b3300000c4100000d10225001143360000efa22000005236100010a350000ec72050007d232000087b33000000c350000ec9743000255715000035351000110360000d8b30400059c360000ba423000098625000031420500074f3600000f225300017c21300002f22000097c23000095b2600001ca3120001f13200011b62600006c6320000b793610000622230013e535000032c73200093bb51000a6020400006c20500005a3020008bda010000262030001d53200000f5350001456340000186251000902203000b5c3600006e23600000ae361000aae33000043e250000fd62600006d2361000ce3204000c7d2500006c934000059c35000007b305000118360000007223000c93730000091b41000a71a010002ff3600004e0301000776204000cbe203000012323000664321000b2e2600006a532300001a226000388305000638204000134350000aa3b420000973310004d73600000013120001803050009bc6140012fd3600005cc20600078136100032ca13000f4b65100025331200050c26000093a20300005b323000b3a340000b4f3350011ee202000e633630003c231400051c3210010a4351000529340000fae260000e4a2040007373600010dd206000d2d3400002eb2310005083320004423600011ef3120000732600009f03600009a43200006bf305000fb3212000c9b6140004b4a51000222231000693350000cad2030006dfb41001018206000db53500005c336000039236000118c2030007693400002af313000f8d2040011aa3530001307150013c736000035d3130008f72300008b1323000354315000011200001411360000a9e35000065a204000043213000e5520400037c20300007f2500005fd36200098c7050013247400013193600003b4303000360360000b50713001164205000f913010011c83150004e3360000f0e205000429205000cf735000006d215000a8a224000e39203001369206000905262000e442040012522040005d430400093ba040010ce260000c9ea0300039e350000dad3520002aa2150005ed362000f743600003ca2500011c8361000cc13530000e9a0100064f361000091a21000bcd3150009e42160001862100002623500003ad260000a20313001336206000125330000aa3b4100019936000029c260000d96350000da6206000bd730400078630300009e3620000a0360000ea6361000179215000c7b36300023025000117d21600024e21600078b350000a16624000adb2040006773500008f72400013a8360000e8d350000cbca5100004f360000ee92300003cea510003dc252000b9f360000613351001134213000f8d260000a1025100143b2500001c8210000a16614000bf936000052634000053f250000111301000067204000da13150004fa20500128d26000045c34000093a30400143b240000da83500003743600009d23600005ea20400052334000030936000007f324000ca375400007c342000a763500006af704000e72340000c9e7540001a020300042f3500002a8340000c9b715000e2f3510004ca260000d89203000adb2050005673150011203600009bf231000a687230003483010000c0320000ed5204000b5b206000c697520000e96500005a231500036c351000b01331000ebc360000152331000191340000dd2340000394320000905312000cad20600004f3030008e0301000feb3050003813310000e9731000b136140005b63500002432200003c92600003702060003ee74100067573000117c340000b8a223000a16734000acc3600010a12040003df74100007820400056db530003753140006b4212000130710000ba1353000ac5351000f64323000fda20600010620100065a2050001cd2020000393510000f126000092620400067a3320009eb723000a68b04000260362000370204000ea2350000091b500002ba334000e2d304000eb03600011353600006ef2500008542060004673610002463600011a2360001262360000821260000fed36000031936100068a32300031a31400018a3500003a3216001018205000b137120010ef21600007b36000089b36000106836000040b36000019935000052636000039e604000a533310009d720500042a36100068520300089f3400000f420400015835000079724000109f305000dc6205000bd934000089821500085530400041533000022b35000013e336000854205000f5f3530004b330100018f2200007ee206001121360000511a020008ba30400032034100123e35000006a360000bb73530001173600008b1335000324331000875260000d202610009ca35000027426100049a35000035232000091b36000127b2400008d8303000111361000f23340000f22363000ce3206000482301000bfd2030011f23600011ae360000a3d35000070c20400096232400026033200085e335000b7c3530002923050005982610009cb3310012fd30500098cb1300080336100001d2400009542030009012050000c93350000172600008833400006c73600000e52610004033150010ac74000046e330000e442500007ee2050000b336100129c2600005f5330000b137150010a23500002363210009d363400141f205000f5f2240001862610003dc202001471360000293203000b9736000009e3250013262600007e33210005b63600013063050008cc343000e7534000007920300111436000002c340000279360000910360000b303520007da3520003b43500011c03500000382060002f420500097935100000f20500038c31200005630500132d360000c602620000b120400004f3050008c930500017c32300141c35000102c203000466204000156205000dfe36000079a350000e8d34000011e302000ccc253000945361000945230000fae33100141c3600003702050000e9640000302360000d43360000228340000ecf36000009e3320005893500009203510010472400002623600000bb302000a9d3600001c73150009153620013c03030007d7312000ea631400011f30100074f3030008303530001ab3250002be20400123b2060002d2360000a5b7420003f83520000332020004b40000010243600009b136000088f260000091b300009d3a0100098531500015f30300049f360000a287340008af3530013622600000917300004656140000ef330000106251000b652300007773400002e8350000832203000aad3500008212500000a934200039e750000e2f31400087a331000ed436100082d340000511a0500004830400049836000026f363000e992260001f1360000e9622600008d334000096321000f97205000a0935000069c350000094360000223350001176340000184751000259351000feb30600084b361000071301000075301000064324000e2f36100086661400004c3020010fc2510001d6305000cfe2600007833530011e22500000eb2100003c230100009a3020005583600002ce260000a1f2060007d1340000819260000d80360000089261000baa2630008bb36000132d350000417340000af826000049b3310009df20600127b26000075f2400004292030000133020002022600006b630500007a350000c5c20400053b3030008c2223000d66361000537303000003301000d603630009797510001c82150003dc2620008c23040001762050001df3620007e4351000dae360000d4c3620008c435100087f3250010be250000e713410009a12500003ce000000f5424100000e330000c6f351000ef7350000b6526000002c3500008713600004706050001e136000005031500001821000042830500023c30200027a332000d1c3400006bf36000083025100024a351000246323000e8e360000d16351000fa8360000109360000be230400040a360000090203000643334000918714000bfe2060001af36000031ab120005f7351000da62030009633600005eb35100063734500009b32300000a101000786212000b262500013a2350000906715000c35204000f0120600039eb03000e1234100098531600117a360000a093600009d371400026a360000388360000d60224000366000000470604000ead360000940361000ead35000103322000022d31500006875100014b3600003753510006e9205000d18314000da43600010ff2050008d17050007663150005c73600013ad2060011e2260000c973500008bd7520011e43600000213030004532050003ee605000070201000ba02050003ae35000022b3600008a875300003c3120009862040010aca510003250000000382010003a3232000c6c363000005204000d183610001873200005b33400005d4335000abf26300015f35000031600000000636000087f23000084a360000c5d350000e47260000ce3221000da836000032ca100009a32320006b2341000d7b30500106534000011635000002b2010007ae315000f9f360000e072100011c036000054d3500005503510000602020003ee6030000ce363000deb74000067736000001c34000003820500077236000018b210000117305000675752000eec206000184b320006b020600051d3610005093600008cb3500006c7305000eb3260000184a020009bb2300002b534000111e20500093ba050006ab36400062536000008b3620006353600011f920600009b340000fed3500002a1000000756315000515215000091330000091724000a71b41000748315000038261000bde323000a3e340000147b53000b45330000429206001457360001409240000d18301000e5520500028400000037d7500007a62050011dd2300005ea2500010e0305000ca6204000da4350000c882160000b33150005063150004b03620010df205000c9ea05000020360000ba434200064735100001530100090a6420008ae3040007a62060010ff2060004ed2060005d1324000034361000b35321000b90312000a353510007927540000213020005993610002a8350000be82160009bb250000189305000216000000226360000f7220400005231500016136000118c20400049c2130005fa3210002872210003dfb52000172225000e2d303000b9e314000f142060010a12600007b131300099a2610009753600004706130007f43040005117140009f534000030d31200097c2500005d23510001bb20300024a3610007407510001f22060006a73610006ee205000d8920500050133100074e2030007ae316000675a02000147631000b9e3610006eb2150005b635100111d3060007493600001c73610009582600003dfa02000d442040001a20000000343310009582500007ec305000dd33040001952610005d6634000dcb30400062c3500001893600009412600007b820600044833400044962400009f3510001840000006fa3050008ad2610006eb21600135236000057d341000178000000aa7360000016301000465b310008943400010d73060007663610006df7540004cb3600001ee350000a203300003c23510003c43510005a52160000d9313000634330000439a4100070d3300001430000005dc312000a4836000093ba01000052301000137000000bd42160000d42010001300000001b4360000a9f3600003f431400009923000012a000000036a01000147b510005413500001062610000353010001d630400038d35000068f75200071f20300085d2320008b9263000465b2100068920500010200000010100000143b2600005f33600006cd3620008a6223000b6c24000138236000105335000044973400000e31000090a6520006b0231000e8e35000002730100006862300009f3140004433140010a1250000a7d3600011eb35000010c3400004033610000d60000006a335200060221500018036000006a31000021d2030001dd2030000b2000000a3b3500007243050006ac3050004b9332000f202600004b4352000dc62060002847030006463040010533600004027140004fa2060008272050001fb340000091000000b4322600002c360000cac3600014563500003893600000e02040006ab35000110e303000010220000c93b410010a73500002fe353000068000000a5ab310007b436100096b2050010ca3500011ed36000136120500065a20600090aa210003b436000109526000000420100051c2400000360000011453050000300000002c436300058a350000c352060000753610005a77340009a6352000f453500007433060013d7360000381343
  | 6 => 0x200a060005f2f4000042023000030ee2300010aa5000006df040001437140005e06050002147250005b73600001e4f120000e33210002a071600012ea60000797a5000014635200013e713000213752000597a3000064710000026260400006de5400001f3400003207610001dc2040003adb6000001f32300006be3200007560400004a501000749e030002e5a40000067e320004c23600004f335000022461600006ca3000006d50400015820500022261400037b30300059ea5000006b5020000a3b51000067e5300012d71300010d7200000675020006b46060004e3a6000007ea610005adb600000153500005af7040000643030002f1b500000a2b520002ee22000028310000004a50000012ce240003b6e2000030f20400003b5010002d522000063e60400012c10300049732300032c10500012ce5000030ef2300071737100006d405000295a4000012810100006b4030003bb73000011c7310004736210006db7040007746050000674030000e53350001261010001d033000004ae140004c7f50000134b50000082b600000af20300000c21000049136000013a20600004af030001e45040000e131300068c6040002007320000d323000048d35000051d6050002be3300000c43500003fc6140000a2b6100001d30100011cb600002912200003ad1000002006040000ab70600004ae2100012576000032b360000121e5000006ca4000004a504000316204000128f240005d83160001eaa6000024620400004820200068e10000010d723000235260000160b500004d322300020d363000106360000214a400006cd604000087b610000bf20200030e4050006333200000d133600010ee5200005970500010aa21000473b43000128e010002cb10000024323100057260400009db50000108a2100029db600003b421600030ef2100010e10400009920700003be5100004a4010001f276100010a1010003af2300004f63720001efa5000019aa300000fc7340004502360001eeb5000012d62400013e10200078d1000001a13300003d2a200001ee714000055a610004eb7160001e4e530000193300002a3231000160a4000010ef010004cc60600012c40200049f2120001ea75200027173100006be4000025e3600000381000006f0372000073b5100003bf4000039f203000698a6000001250200056da30000160b6000003b40100063f303000441b4000011f202000461b600002a5b51000220a050002c63600004363200000bf3250005f037200037e60600026073600009da400003266040000f6325000161a1000029db510000c1220000008604000213b510001b620300009c35000013f351000073a50000797b500000043020006cd10000064bb50000067b4100045637100012c50500010f213000224705000217a2600009db400001973400002a51000000292300005647600001285020002e61050000e53030000a2a3000042d60500068c1000002ad73500054620300059df5000010e4050004a8b30000161a400003987400001042030000c532100062c260000012e210000aa325000143634000073b6000072cb4000030e50300009f7060006eb3050005e51000000c92300006311000001c973500053c704000161b6000073f7050003dfa300000ebb60000750203000012e5200044e34100019ab4000004e7600001c57640002a071400001250100008636000003532300024d1000000f63030004cca040003c8b6000078e7050000f222500037921600064b10000067f7610001346130003a7b400000d6b50000260a3100023b3600001623400002c4101000553e0400013ea520000ab604000789a5000010ab500000783600002c6a600000597020005a03600000124020002323400000eb60300008261400033b704000382b6000030ef030002d1b4000017b3510000c77120000dc7050004cca050000a2a5100039b32000044ab2000055174000030ef240001073500005342030000fc7050000693030000a2b5100004d207000128e540003cc6040000d92040004d6b600003acb400007c5100000128f5400054d23100006f3500000d420300020a2320002c210000003ab300001462500001192040006ea3050007963700000ff35100008633500019a75200015230500019976300058820200032fa600000813350002c660300023fb5000003db21000092a06000108a300002137510000c0302000789a400001ba36200036760400012c7210002baa030000623600003733500001efb500006ccb6000039160300006df020001e3a040000826050004ff3100002227160000f22060003592070001dcb6200024c2130000d6a5000015070600009c2030000d775000005720300010ee210002247150006ccb500003f870300032031400006df140003ec20700022271300078960300010ef210001917520006a210000019960600006bf42000398b02000251704000067f5200013e2020006b4605000191b40000790304000067f4200038c231000070315000143a600002d17500005e06040001347140001f520300004e36000007e70200018a71500073db600001032070000a27120001293250000a0713000061a600000803010000bb22500030f314000128f430002536050002163400003d360400056db4000069e10000009b71300006b10000004af2000025c35000005e33100026073400032763400017d76100011760300079bb600000f43600000253030001d427000005423000042f21000004af240002503030000d535000014f30500004af5400004f7140001e4f2000076c10000003432300055110000051ba4000029f2500001b522000000ba200004c2b4000033bb5000003bf5400017175400056232000006a7060003cc6050000f437000022a271000405a60000326605000214a3000010ee0500030f3710002f431500010ef1300030a251000067400000214b40000248a6000004f6150001e4e4000059726000056db3000059f3600003adb0400010ab6100002937000003bf2000006de020003e635000073a320000108b4100067c1000006d660500040d2200006c373000012c504000248b6000038a66000016275300018137100074e20300016176400009b62300018a6050006466040000ef30300038210000064aa6000012850500029d1000001b63040000f43500000a67240002e5a60000382604000207370000067f5000019c2300004e93500003d522000015d2310000deb200000086060000363240000b1a40000028b520002933500000be364000027634000017b6000074bb40000061a200001507360002f43710001fd23000020071500079d70500031fa030005726060001a93040003f020300003623000043c100000586f030003b4215000332b6000006de010002d030400012ca5100066e60400024b320000128f03000080703000183340000225310000661b3000014373000015760400007d37000061b60500049b3600006eeb300001f937000010e50200012ce520002c635000015070400006de2100012ce530001067500005b6a30000763b4000062c270000073b5000006be540003ca31300006d104000028604000128e210002102230001e53400007c5605000012f5400006b1020002be3040000ebb21000121f4000067c6040000ee20500033620700012570300006710200011ca61000134715000797b3000002033600031d10000004a4000002e5b5000001f3350006643050006c47050003276060000e3305000012f5100068a35000059ea600003e1a0600012e75300006df05000012f310000a23310005253700002833600002f2207000080a6100012b71600076a2600002247160002cb6050002d03700006683600001257540002062230000942060006a0b6000051e37000021d350000067f530002b03150004732210000ab61200036b20300006e2040005ad760000009204000293b40000280b5000003db5000005e3030000133250000086120001d03600002c46160003b0b4200021f1000002c46150006343500003873200003acb4200000b7250000596040002be3500000406030001177350001db34000004a1040002a422000039b2120005531030000921000000c9325000597b400001d32600006c47060001523060001117540001bd360000038731000161a60000235b6000029e3150001e4e42000055b5000000b6210004e3b500001be37000061e22000010e751000244b020000db36200007a60500012b10000029d704000092206000433b30000009a04000398b500002f43600004b6b5000069650400003be4200006d40200004af210002b0371000325a5000011910000010a75200006d500000214a5000003e10200006b40500037921500031f6030001087520001f420200073d1000003676060002ee230000013a62000467206000128e03000790b040004f632500014360500003b500000124370000320b140002a62240000933600005bbb4000011960400029fa400000fe22000022460300032760500003be5000006230300061b6060007a5a3000015761200003bf5100015070300006a60500002871400041bb5000055fa5000060d3710001c12210003d725000063e10000029e3710005d83060006e2b600007173050003bf27000024e3230002241010003c4f030000bab3100003f2040001e621200045230200016e3030000801010000933700000c43630000a93210000675050006965000001eab4000004fb0300007e614000200a04000108a400001c96040002a06040000597030000793200001053210000aa2200007c0b400000c33730001577140001107040000c03620007226040003813600000dea610000557150000ab7140001437150006ae7400006961020001e4f1300062410000003da600002246020000b3b500000203030001bd3300000137150000933500000eb75400037437100019a26000025b3510000e9754000061a5000032660600010035000005970400056876000003b4040001e4e540002af230000725230000370b31000080b31000553102000012e430003592060000e473500053f20300052e36000013a313000119606000013b3200004a50200007e60500039c3030001a923000006d6230000121010000e07640006eeb600000a2a600000553120001c51000007bdb6000012561200000b7130000de7350000dc735000053230000055a4000011cb6200077460400029db0400042d2060003f7a6000010a10000004e100000789a6000009920500009da600000f6203000117a020001107500000483700000d6763000143b6000012536000032922000021532100010aa6000002020300053737000039df0500006de150001fd3310006a72200003d3a6000000e1030005f870500027136000006be4300003b50500012b60400006df150000eba4000012571300068ee0300020c105000067e430004e6b600004c035000006bf430003976140001e82030004a8b40000127315000551360000067f4300019330100012b705000055613000193203000032303000009706000722605000191b200003d73710000c2220000055a300001dc60500046c6050006ef2210005bbb600006cc70300012eb600004c13200002021050001703700002cc2300003362260003f87600003a7a4000012d6200004872060000e9b3000007e712000260b410000a62200003d922000032fb600002aa30300056a323000686220000121e01000564a5000010ef050000b821200037e7060004e9b500000e4100000554a510004a9605000553e1300004ae5100001240400000830300032b22600045ca3000022410000004af510001af3300001d637000058c32000012810000025e370000608305000763a400000a3a610000a07520002606310001093040000b976500026a2310005531000000e330600005571300006a1000000a2a6200006df5300051030300010230500006bf3100003be21000271b20000067f310000b372400033a2420000b172400073432000003bf210000ab715000287330000008b0300001110200055275200048cf52000121640000763b600002662070001ec105000260b50000260a400000a675300023b30400021d3610004c270300076c6040007bd1000005ec3050002756050001e82040001f832000059d40300030ef1300069235000006cb2000031ca6000009e20300023230500019ab300001e44040001cb2210000a273000009aa600003ce324000330342000088b31000433b6000009f7120005f8b600006247060006a2a60000327b520000557140001e410500027822000010e500000087a3100009d7510003ad7040006c3b500001996050001df10500004af1300010ee020000131020004eb71400004d2050000011010004c2b600002f922100039736100000a37200000b7260001e4f540001832310001176050001683030001bb3130002eb21200023b37000006d5010000e9100000397715000087a40000402a0600006b5040004021000000e331500001a2050000562030000675040002f220600058a303000280b020001e53230001322700002323700000ab60600003bf1300011d350000040b50000121e3000024720600053c100000162a600003f77320006ccb4000005c30400018a6030007a8604000087725000696e010004e13300001b7b60000150100000012e320000407030003d93200000827650002e720700037e715000012f320002a5a500004ad70500003d10000012872100007e71500032fb5000041aa320001ea65000031da500004bb102000260a5000033ba6000030ee0200073627000007a76400030436000024e230000391b6000033721000001d1010001eea6000068ef0500012ce410001242230000d7a5000003f3130002246130003c835000016170300007510000008d30100004a50500003aa5000022461500007571400031da40000128e5300014f2230003df7140003bbb3000009336100003870400056720300039d50000006be0200012420300007376200011771400014f213000235a60000624721000067e52000106b600001e45020004b4760000035373000260b610002631000006683700000343630003f7a310000703010001a8105000404221000293b600005ad10000065832000032fa500005b73700002481000005c42500000a07120000aba0200079bb500004a370400006d72500002e36000003b50200006c75100006b75300043922000006a7350007c52050003f8603000348a400000f130100054820300019b10500055340400069650200003530300001532500058610000014d3700000617140005876040002d17600004003320002c460600010ee230000e0b6000000710300073f70400000b72000079fb500002f1b300005653400002e5b300000ba10100000821000007936200004ae2400005b75100005973200050e752000553e5300006cb6000043b3600000a83700002de3400000bab510006eea300001285000000da3020001efb40000513b60000749f0400012cf240004ba7060000ef35000003ab60000061b600000557120003316060002443130000a27140002cbb510002ce35000027173000040220500039c20300032610000000ba26000003330000128f4100071233100004e76100010db30000289a5000003be5400009d7120002c2b5100051ba5000010aa61000121f420002e220300029e302000597640000045742000552b4200012ce540002b2350000092605000121f310000086100004bb104000660a50000125a50000128e25000696e5200007eb600006eea6000069650100009f7050004a8b5000008761000006236300070d3300000407530000a3a520002d11000001063500004c71000005f2e5000009c306000121e520007c035000038a6500005edb500006db10000017932000003d76100003c71400003b74100003a76400059f37000005c363000024a4000020020600006bf4000005a3620001d236100010ef5200010ee030000125030007d1a400003ad7120005f2f0300010db4000010ef140002962270001781050004e6760000615b310000d77260005bbb500000d67160007c03600005f250000012ce2100030e4030001e53050002c46130001023030005a0b600000483620002a63500000ba301000749721000347a600000ab7040000863050000c436000024d73000056e2030001eab210003e1a0400006de030005adb50000119a060001c5b6000007e70500003c60300052e37200002776100031b3030001216500003f7a510005c361500079f7030000247650007c03400003316040004eb1000003ab2030007491030003f7b500004703200000e0a30000021714000061a4000009fb30000067f02000012e540000eb703000696e50000012e51000117604000078304000150702000581a5000048c1040006f120500059d5010006ef20500004064000012ea3000029d36000004ae010000743310001d030500030ee0500004ea600001e5370000382712000749f5200010ee530001e122400055c10000029b70400012cf400000187430005f2e400003c1207000017762000233a3000012cf2100000b2230001dca050001a523000028b3500000543300001bd3040004cc20600051e37200017c323000197203000040b6000003b1000003b5b40000586e040003f7b510004b47050003b9207000171b5000030ee1300034da410007b02030002662040001d0370000597b600007a86060003e2b600006c3b6000004eb6000030ee240002d310000000976500000876500012c40400010da3000026260300059d10400011323000012840500012cf2300012c105000260b4000010ef5300019f3300003b73210000053030007963500007c5a060001bd370000128f010001281020001dd2270003d73150002f53720001214020007c075000004fa160003f16210007a1604000128e2000009aa1000027170400042f3700006a4303000341b60000121f4100012110500055c70400012cf540005687400003a82130005876030007d1a50000790360000626e03000128f250004ef3720004d67050006b93700001e4f500000402400005fc606000665b400002446120000d61000001ee7030007c0760000749505000134b60000117606000222b50000121f52000348b5000010ee010001efb2000043230300003f20300037f32100046110000069c20300074bb5000010e402000235b30000247205000260b42000692a50000260231000179a5100018e23000053cb6000010ef540006eb37000023030300045ca400004e3a500001bd237000260a600007692070003f3372000763a500006cc6030000736020003d31010001523700000086150007c074000012d1020000277150001dd23000054b2030001b522700033620600074bb30000235a4000010ef020003481000001103500005a0704000137321000692a30000586e030000483400000827120000d67130006da1000004ad704000224604000069203000441b3000024b2400006ea37000034d7320004b6b4000041a60500059c100000293b5000012c501000061b2000008721000000d20300006f360000029305000523b600001052300001285030005fc6040000253040000e0a400007c56040003d73210001a72270005d830500031f60500003be03000441a4000024f35200055860400006df030003d723000014e3210003f710100052e3700000623700006dbb600001c9a04000028a5200068d370000624705000749e420002c6b50000556b2000048c100000233b4000067d304000096221000749f4200031fb600001703050001c5b400004ba60600073e36000006a7130002c47060007d1b4000068536000016e304000553101000024b600000a662000068ef25000214b5000039731500049e2200003c81000001e03200002202050006c410000010e5030000f630500068ee050001c5a5000068ef2300020736000026421200010ef040003277140000a2b310000597130002ba10200039de0400073e3700005de270000106b500001b710000023b3530000e0a60000067e40000403a6000023735000006de13000179b2000022060300006be41000244a52000438705000055b300003c4f500004e6b40000067e410002383630001c03230004d610000000972400023435200000870600059ea30000121f4300047b30600018e330000235b50000170330000757a030003d72700000fc60400046221200044aa50000578b5000019f23000078db6000016e3600002152270004a032100023fb4000073e35000009b102000055a5000002e2100004e93600000c23200001f93600001d6220000222b4200038aa6000042b20300010a60400023c2300002b162100033b760000053301000228352000269605000749f21000157a6000026a24000010ef5100048c403000092606000763a6000071410200033ba300002c41000006b46030003f72500005c3a6000004ae53000027a200002092200004c030400047ab5000050e7600003d633400005a3020003d532400037437000048360400024076000029d7500002bc20200048ce5100010930300048ce50000217b5300045cb300000fc70600006df210001fb21300006be500007a810000026360600047920300006427300006df540000736040003c4e50000067e5000068ee0400019223000006422300005f2730001997060006b5100000373b04000293a6000005f26300003be2300042b3130004c0b600007cc36000048360500072ca500003bd70300003860300073f7060002246120007e330300068d2310001066040003f33700004f7b500000572230000271000000b1a6000005727300017d605000079240000075a60000073a6000030ee510007907600001efa40000171603000696f0300073a3620000d66040001b23040003e92300000e33700005b6a4000024db5000055870500006cb300006b460400051d60400012037000069d2050003f7a400004987160002e5a3000032fa5100068ca6000020a3300004783500002c1a500001576020007c0100000087b4000063734000004af14000626e0500040f75000030ef530007173700001116040000342030004cf10000059d504000327a6100011d3600002a830300006de2300068e10300003f30300004ae2500003727300024860500003722300059e26000062836000003bf420001dd2200003fe32300003bf010006ae7620005c3a6100041c7600001b7a5000037e60500006a7150007213730001633200004362200006157140003c410200029a62500068ef24000183232000271b600002537150000102100000097360000087160001e1350000587a6000039f30100036f3130004c0b5000003be520001ed2200001e4f320002163300000b36400002d1b600004d06050001efb600001dd2260001ef76000059de4300048570500005971200008810500048ce200002adb6200000871400022d30100062aa620006eea5000011e23700012110000003c604000696f5000030ee0300059de240002cb6060004bd2200002fa33000059d5030004543500000a936000012140000022830200009731300006df230000ef3040001e4f5200001e27300000b220000087a6000060b36000034710100028832300066e20500001e2230004f622100073f7150004e974000049b3500000642030002a57320002baa620005526060005a07600006af30200052630300068e4050001f320300013222100007a10000059d4040003ae60600003be430006981000007a11000001922230001bd236000125b500001d23500001ca230000080b01000647b500007897030000fc6050000f22070003d310000014f20300013e313000012f430002c46040004302300002b23600001b823700006d4010002e93120005972300005f93600001b522600000f272000012f210000ef36000076ca6000056410000006df2400041b10000000f262000568b400001bc33000055bb500006b5a2100043a35000000d2730001e4e500006316040003f110000000d22300000c26100068e50200062a71200005e20400052d2030004a2203000121e400005867040004c7f030000086030005535010003ae60300038a24000068ef030001942410002c2a60000017b20000024a2000055bb600001d537300006df01000692750000556a200002b1a030000743230004c71020001a7226000024b5000035e23000029ab500000052230003e160400019a650000062203000692b500001c5b4100024532400000527300026010000055260400019f3500001f26060001cc36300003bf4300062aa3200005bb400003277050000c43040001c32030001cb3230004d07230004022040000a33400001be37200011c331000240b600002f53210000d020300037b3500002f536000010db600003c4e0300004a4050000ce2230003e160600078db5000036710000012cf030000d661400030e10200007623000020ca1000034db61000397a610003d2b200002e5b40000027b6000011920600051f20300042035000004a10200043b30500074d35000020020400021a3710007bd3600000451050004857600006f42050001812230007dd303000553e140000dea600003f7260000302103000012e4000024e330000646a500003542030001bb370000179b2100035830100032f61300004af25000266313000553e5100040fb400007b135000003b4020000062200004e3b6100055350400048ce520000a6a200000a122000074d1000006606030000c437000024870500003e10500010ab5100003b105000696f400005a822000035433500054130300006d5030000d82370001dca06000110b0200032132300026c7250001e130400032761500006b50100021336100045cb600000533300000d221600069e60400010f20300006750100032771500045cb5000019ab21000213714000303b620002c2a31000553f040006f420600003bf52000397b210002a323000030c2030003c87600007741000002d93030002692200003ea221000024a6000011ca600000097350000087150004192320000a2b500005ed1000002e6104000581a3000005a202000012f400001991000003737040000a6b31000696e4000035a20300003a10000027f1000000862030000926040005f420400047aa6000059766000006d10000064132100010d21200004a50300028630200038ab60000121f500000c52020000f63230002c1b500000eba6000006df2500018930300047e1020005b035000006bf5300064c206000797a300001c33030006e271400061b6030005e6b5000006bf50000161a20000233a600006052060004f7b400007cab4000014d22000067d3300003fc1000001e440200007e7600004303300000c63200006a13600002f1a3000011170300000622300004f10100020b25000001810500068ef4100010d32000045123000030e10300003b5030005ec370000080a410000b7227000229605000626b020000032340000f6205000002212000118301000024a100002637050006c470400039776100029fb6000003bf500001c960500015d350000191b600006eea4000032f60400009420700018031300014c2100000c52300000f73700002636040003c440300045ca6000017e341000134b300005e67130004026050000052340001eaa40000749e500007c5a0400012ea5000038ab4000004af01000028102000108b300000b1a500006683500005e010000046ca600001e82500005e6b30000398100000586f020004980000006b5a6100004eb30000586e50000008101000129214000119a050004c27600000a3b42000173363000553e0300022e3200007bd7600003737600004d860600059df2300063030500032f10100006f3040000c731200059df530003471000002a070400062aa520000fc60600062470400003bf410005b6a600000fe240000280a5000012f3020000dcb300003271010002f8313000206203000062304000275a600001e4e320000b324000041c7040001c5a600005fc7620002a92210006a2a4000057ab6000018c22000025f6200007c0b600000373500001292310001ea250000458303000055612000012500000128f1300011e30200058e3200000342050000b3b6000034760500030f2500002ea33400010ab6000015136200006f37000012223700045cb4000042562400024932000011e2360003b0a410004e3604000121f0100056c3700003aca4100056a36000003c10000030e1050000303600002d135000013eb1300012b70600055e7040004d8605000523b500002e9b12000128f230001292030006da7060003b6100000749f5000006a6140000b1b210005e560500006235000010122000050b20300007823700068ee2500016010000074b7140002fc31000068ee230003e1b630003f8b600000762370003f7b610003dfb60000262705000161a5000038a703000558b6000041b75000010670400023e32100055e35000064a60400010ef4300012ce01000136362000295b600007491000003b0b41000123221000059615000233a40000013a020003acb4100000b102000671b4100019ab5000065c3630004c75020003e5223000327100000105220000012f4200052373000068e7540006902050002bab5200031c704000222b6000055c634000024a300006da7040001a93500001256030007901000000a263400011cb31000119b4200031cb600000dcb600000deb400003d3b6100037d371000341a500003b5b60000552613000332a500005bbb3000003c7040006822050004e310000013737000073f1000003da22000041cb050003bbb40000079230000543373000597b3000059ca400005403630002f1a400004986160000dea4000026850200030ee430003dfb3000056d3300000e0a500002b03020000d6a6000005323700059de150003c83400000d8224000461a41000233b500002c72120004c7e5200017331300057ab5000059d1030004c75010001c0331000789b5000007e360000239260000143a300005c371500010932300033110000008210000002623000022620600063236300047b305000790b6000010432300057aa30000391a6000055b1000004c432000041c615000087b500002807130002627030002a0712000244b1200059df240007a5a5000021fb60000445b3100059eb4000053736000062737300004060200004ae050005a03500001b7b50000269100000244b520001efa30000441a600000b732000073d7040000d82320004986140003037620002162230005943600004250000000d221500024d7600002f1b400003f11020004ed30300015070500046cb600001db330000438b6000051310000038ab500001bd2310005253610001116030003a7b630005be37200026c621000553e0200002f2270001be360000110b500004026060000c430300074d7500003e12050002c1a40000080b510000e9b410004a310000026c7210005a275200074c100000171a4000057aa6000021466000030e1000000bab610005bd30500000d2040000c9237000527614000306207000663a400003251000004986120000032300001842600000b72030005c361200079a32100016624000010db200003c45040000e73530003026300002b16250003c26040000bd101000028b120002f1a60000754370000661b500002a5a60000325b60000253606000332a40000067b300000087050003cc1000001b835000003aa400003f162400042d10000027322100000a23100005f30300011b30300003a660000059606000161b4000002e37000063e7150003f1a620001833410002681030001eab6000048c50300012c4010000556140003f53300000086160000096310005732040000086140003013300003b65040000ce3700006a0b500000b821600021a3160004552200003ac6610000dea500003d36130000a0a020000a0b620000b72200005faa41000564b60000433a4000007d2100000e9a400001b77020004ff3510005d8370000373b5000029d3040003977140000b3a500001ed3400000c7b120004e97500004fd36100061b705000191b5000000b22600017c20300031f2030001d42300002487150002dc2070005af7050001b7713000055b600003c41010006cd60600009b724000171b600002133140003983400001e4e43000553e500004f03730000c63120004f335200061b7250000b3a400001d236000010e4030000d762500039d5050000d66150000a122700004d3020007aa3030000fc1000000ed20400007a6040004a960400072430300043433000037f2100006ea36000030e4010001853030004056030004a130200059de300000352030003b6f4000007922000055e7500004056040001dd26000064a6030000b93600005517600004e13600005d93620002fb3030003b61020002b82200002f62300000e46040003b6e400005c37140005d636100003a2600002ad7500001c920400030b35000010e400000214a6000025260400012ce310007c91000003f7a50000548206000200704000341b300004ad10000056da4000003be200005462060000ac3700001177160000f22050007c52060000a2a3100016b2030005cd37300024b32400005b75000038aa030000af3730000b83300000756600007221000000ac3630001462300002be2300003f7a210000a435000029fa5000001a2070002681050003676050006443600004523400004d861400073db5000007560500034db41000551350000121e43000295a60000505203000252a6000039d10200029a73000006de0500022cb600002bc603000630370000421203000160a600000ac203000397b1500055b70400000b3130000a035200011030200000a3300003fcb600003c20000005212030001052700001dca040000782360001093700004c137200027f6040000a270400007623600058f30300059ea400004256030000eb660000348b63000102370000347b610005e672000009bb6200023a2100006db360000321203000237335000661a600003c4e400003bd70600024c20300003da5000071db4000032560400068a37000029a6240003e82030003cf3130004c7f51000087b5100025c37000037a2300003393010000ac3030005b23620003ce3130004c7f410005fc36200006df430000b83700003ce30300052536000006bf210003c8b400001c1301000086303000067f21000461b4000015760500032d3050001996040006d8320000173303000461b5000051e36000051d10000032f6140007e6303000128e040000a3762000461b2100048c50000020a35000003c60200003d70400006710000022271200041222000012c500000067f5100013ea0200077636000032761200003ab5000012a20700019c240000106a500002f530500024d33000005323600005b603000303b420002eb3300001d72200003cc70400004f21600027420300021a3020003da320000325b4100034c3200001621000000e33710006961000000e9a500004a36140004943600001013310002c670300027fa2000028370400004af4300006cb1000020320300006bb310003b120300018b27000038a26000024da5000011e23100050b20500004f61400009f6050001d3250000179b4100030f321000682230000647b600000b1b500001df1040004cc604000370b3000066e605000040a6000005b3500003d2a50000498630000626f050004f8a5000010e100000017b50000275a2000011c62500004af2300010610000066c2210003c360500010a71400032fb5100064bb60000664370000302b6300030ee040000ab6050000e0b2000012cf5000047c35000048720500011cb500001df6410002447240007a43200006eeb5000078eb600005e6b400005f420300004fb520004bb71000011920500048cf53000302b4100012431300011ca50000327b61000692b300000081000003ad30400048cf4300018030300018e34000003bf530004d86030004c03600005c436300002f2260001ea60300032fa610002743030007543600001d12020004e820400012d62100034e1030000a03120004e7205000094205000046321000797b6000056835000009a60300006a61600022460600046536000009aa400000406010002c733000066ea050003fc705000051220000262605000327a3100007526000011c1000005202070005be3610003b6f5000003d6040004716240000413710003bba400001c030300003ab4100021d37000064610000064f7140001217210003486350003476150004831000007a820400059e7240004d820400029ab4000030ef0400030ef050005f210000006a7050003257040004c710100068ef0400009730300054730500005b70300001633000041c10000036b3030003a830400012ce2300019a250000302a210005b737100001930500048c1020003dfb50000331705000125b400005787300004e67520002843700001a81040003c4501000032340000331704000458360000692b600002d3a400000192310000152370004adb600000ec207000347604000111712000017a600007ee303000331616000067e300004c7f52000005201000121e4100046d32100047e10100043870400000920600019b10400039df0300023fb600005bd3700005ab3730003036030001d53230003a820300023e23000013f2500006c3b300004f836100002e35100044571400048ce240006cca600003d534000044d3600003b65020005a2352000280100000213a6100012ce430000573040000021000004c07500002bc10000007425000019b6410004a73240002a630300001f37000039de030000be3230002aa2030001322610001f210000009c3700002d136000034e0000001ef360000234203000210304000013712000663a500000eba50000445351000289b4000056e3030003c4e1300007ea6000000b6250002b23700001efa600002cd223000163220000009a06000017a500001b6223000462330000661a50000121e210003402030001db230000553e01000348b40000442360000017b210003c4e5100012cf41000283b0400029bb500003c45030002e9b020003d724000055eb600000a26020004d81000000fb23000026536000029e221000015370000462340000280b6000016f22000059de400006eeb40000128e0500006d403000626e21000590373000235b40000551b50000108b5000006b40100005ba400002adb3100004eb4000079bb400000a0a12000121f2000039d5020000827130000e46060000674010001d63240007bd3500004992200003390000004986150003d3a6100035130300029510000043237000008637000000bb13000055a600000a3b62000213b210003026350000042020004386140000333030003b6e5200003bf030007bd70400009da500003b650100000870400047e72300029db300001eeb6000076b370000008b520002536040004716060002c6b400004c75050003c36040002696030000b3b4000017810400038a60300004eb500006cca4000042736000042635000019437200003c605000078370000028762000696e0300000870300002d3020003a71000002a27030004b33130001117060003f1b62000339b3100057037300056f35100069ea6000018e25000017c30300004a4030002f730300032fb610003200000001dc70600016275000006ca50000568b600000ff2500001233010007c970400004330100056db600002a2b5000012eb5000019b10200008710000057261300079bb3000039d501000626f520005dd3210001013300001af3310000e9a2100030f270000348a410001e4f30000626f4300032130300021030300012c1000000211000004ae30300024036000006de4300003b40300004ae040003e120600006be21000213761000067e2100002e3500000086130007a8a040002856120001c5a40000103206000320b3100029b10000006de250001c332300027036000030300000041ba5000006be530002bc60500026a3020007ce36000060e250000347b6000010a7040001197040004c7e420001273160004c7f420002262050006cf2100001322600004c7f040003f53500000bab4100043b370000462214000663a600003b650000074ca600002f10000001eaa500005c522000004ae430004f336000059520500054536200044a73400017332300003aa300002c2605000067f010000db2600003e11000001b6213000626e51000551b400005137300005ec36000041aa210000c7a5200036922000012c4050002303400000deb6000012c10200027f603000128402000789b40000178101000513a61000061a300007982260001bb3050002896600006d610000047162300007aa06000285b600002e9b62000289650000285b510007bd750000162b600005edb400002ad6160001093050001214050001523720004617200005972500000c13200005473060001973030005f2f3200001710000004f715000250203000010310000121104000373b600000a0b120001c83030003ae60400049862000009732300003be410003d83600002ba6130003a7b5100072cb5000039710100005f203000067f300005c3100000581b300000eb2600004c7f23000009705000151202000285a6100030b3030003c8b5000003be0100043c70500061fa6000000870200068e50000055fa250000bb2050001e23030005303730004cf6050002d174000019a100000029330000626f5100013c3230000253600006cd6050000dc7020004b6b600000e0b1000056da60000553f500000b6205000692b400000e0b300000d32200004eb60600023f1000000fe3400000e9a510003f1a52000370b600004643520001663340001ee60300042da060003f1b5200037375000047ab6000012430300044575100033b1000007d1a60000797a6000070c714000134a300007cab6000047722000059df300001437050005f2e4100015d335000262b21000283b050002073710000ad26100064fb5000004f6130004f87610003d2a6000029da610003c4f5400006bf02000125714000626f530001dc6040000086050000e33160000d7a610002a1204000012e100004c750400012b6060003c4f5300059e6600005a03040004cc2040003c4f2300059f3500001b33020004672050003dfb40000028b62000121e2000029aa60000012e420002a000000000871300010ef030003bb6250001dc6060000f82210000d71000001436040001506060002807040000be3210004e3753000027a600002b522000012c10100041bb600002b1b020005af60500010a602000191a5000047ab400001b52030003b6f54000087a610001e1303000332a600001281030000573030001f83720007c52040004987240000ab7050003aa3400004c7e5000001f3300001392200004973030004d06030003b6f5100039de050003ae6130004c01000005f2f410003f17210003b6f310007bdb500007c0b500002f1b600001ef75000029d350000797b4000012d6260006e020300029f7030004cc20500017170300001e20300020060600026810100076ca500006da705000347a6100079fb4000013e60200047b3700004c7e510000a921000057210000059de500003916040005a010000000b72100029ba6000006de240004cca0600008426000057271600010e10300006be52000056303000586e2100000f303000490363000067e02000067f400001e53730004e63520003f83600000a433000077d303000110b600006265010003adb5000011e23000004f7340000e32100001643400001e232300039df410002073050005f2f420001e03720005f21050000be2100000792700001101000001133020006e2b400006da61500010f3030000dc605000244a620003f220500040375200031825000047f3730007a160500061b604000013a120003f0206000295a50000251b600000053140004ba605000040a5000059763000078e70400006de14000285b610003d27340003bd7050006db76000006be4200025f74000007a206000581b600000a210000047d230000521204000067e420001d13720003e32050006a1370000461a500001e235000008270200005a34000006d400000348b5100012c1040003487300001202200004b6764000074203000106b0400018520300025f6210001f93050000d6b6000006b40000012810500038a25000028560400000b62400006df130003aca610006b42030002ec22000072ca4000006bf410003f33600003cf325000626f540000fb3020000fa313000067f410000d334000044aa600003fc7130001d43710000675000004f871400057810000021f70500056c330000121102000391a50000586f4300001a2060002c676000010920300009c304000403361000269a600002372310003c4e4200018a606000366360000016230000061b500000d7b3000003ca600003c41030002526050003e27120000f6335000302a6300004ae54000391b210003bb745000586e520005662210003c410000066e606000213b01000087a210001431000000c837100070c1010003b6f3000009ab5000006a7040006b02050004987250005f25010000b9b6000010e1020000a2b60000325b51000553f030001627600002cd2030003c4f5100067ca500003b6e4300004af5300003aa600006a07040000e9b400004056050001b43210000826040000863040003b6101000017b3000031c1000000893010000322030003f8b500002a5b5000016422000074bb6000064c20700004af0400001374300018e350000445a610000a2612000040a4000051d6060002c2604000041301000707303000128e430003e020400075661400003bf2300061f6040003b6f520002ba62400009c3030006f120700015f2230005535000001eeb610004022060006ef2070001eab500002bca020006a9270000087b2100045430300027037000031f6040004202230000c710200036230400000b74500034536000039de5400049b361000027604000339b01000302b510005f2f4300004f71600079fb60000332b500003c44040003ef33000039d101000012e410006e2b5000022c603000125a600004e97600001f26040006f422600039332400041832300007430300033837000052e350000200a0500009133000056db5000059a2300003393410005253050000ac32300025f62500014f30300010ee130001d43210000423010003a7b600001203400001d237000051e30500042d604000213b140004e91000003a42050002662030002e5b600003bd1000003b64040006fd3500003fc71200011c73000039f20500039e2030003c45050002a06030005e23610003bb62300004fa62000320714000012e31000341b400006c3b40000564360000028b02000013a04000790704000513b40000626f0400008e33000038c205000445b6100024d70400015770400071db600001f26050001c5a3000031b3500003b01010003d020700006d1020003203510003d36050000c52600000674050003ac10100006b10500039df04000012f30000080b2100072cb600006e21000003c03300003b65050000142200006606040007a160600044561400010da500001be3500005865000007cab300000a0b0200000ba0400011c6240004c7e0100003aa610000a12400000b432300058640200055134000039d405000402a05000080b410007495000006ea3710005e6b6000004f6160004203300003fc71400058610500007e6040004f771600011b20300007d32100030f35100035023000032d315000171b400002e97120000b1b400002170000005af1000003317060000ebb500000a66210004c7e0200064d2040000e0b400001106040003b6e5000007e704000004230000441761000586f520001d73500000c832100009f60600015832300004a40200028c2400003b5a600000e460500005bb500002142600001e3a2100037436000041aa600002130000005721010002fa3500004c0b0400063036000071db50000753372000108b600000451040003c4f210003e120400014b3230000871010004e9b600002531000004b4a600002f53620001493730000731000004f1223000191a600000556100004eb60400074db6000064fb300002f436100006bf01000244624000398b6000059ca500005f93030005876050003c87500000293060001196050002ad7300004ba10000003e10400027f70500030f26000002530500003c7050003b6e320002f1a500003e63630000092050003543250002751000000ad321000087b6000019c25000012c4030003b6f3200051bb51000017a40000017a61000665b300002e1360000005203000568b500003b0a510001284010001802030003de3230003aca510003a7a410002da3500002d936000012320400003e64000013ea120001dc2050004b470400036b223000586501000473a2500009ab4000012140100012ce510002356600000b37030004cc100000094302000097203000128e2300018ab21000214b60000358205000348b6000004b36000004e73000033b73400009d60300031c6050002c530500029ab510002cf37000006b101000009a0500069ea5000006710100025370500012870400019aa50000171a600000be3030004057650002f33040002d03500000d131300039de4200066436000043c70400032d3700000dc70400010da400003bc323000295b51000008a6200039df420004f1203000370b400003f1a610000dc60400029f65000013eb1200039023200010e4040005726050002b1a0200030922000064fb600001363200004293630002c67500004c2b500004ae3600000096060000153300001117050000263300001623500002c1a600007d1b300004f7b300001032050002ec2300002be36000010ee040003733040004b67160004f8b61000235a300004402200002511000002c46140001d7303000018104000008b10000179a210001ef0000003ee30300024b22000008a1010003fc7150007d1b500000003040000096040002a060600033bb6000024d3600000072010000d324000001372500041736300005b10000004a103000105371000665b5000006bf3000006cb400002521000001eeb400002b036100049b3700002aa3600002103050000b97600000552100001e300000059df400002bb221000108b400003932230003c450200040335200033974100003e1010005de2210002f53700005a075000057935100003b1030002b164500064aa5000004d3040000f93730000aa32000069a22000039df230003df75200052370400029bb600000f536100009aa500004a222300044223000029e321000347715000425a040000a37400000baa6100047c3600002c6a5000001c36000006b1040002937500003b65030002a06050000a2b010000671040000386040001a93300000b22210000b6302000038b600000ed3230000ce303000513b5000004e3300006261000001efb3000056d73000055cb600004723700003207510000363130002923400005473700007a86050003c4e54000327b010001042050003c4e5300030ee010001616600002e97130006233210002bab5100000f2020002a1314000038a60000013b6200012cb520003b5b500000a0a6200056470400064b70400039d50400062650000004a1050001bb3600005bd3600004f7b600003c474100012d7210003c276300005e203000080b6100012eb210003b6e540000181020002643300003b6e51000441b5000011770600003db600003fc7040001e36240000cb3710000012010001592210000e47050000d67040003476140004b436000038aa400001e62200006923600000277040002001000005ada600004ad36000001f3410006b5a6000040fa2100031a230000214b300003a7a6100063d33000003e10300006de5300003b1020000db32000070f7160000af30300003130200006be310003b674200012d625000067e310006a13500002837600004026040001662310003316140002df2200002c0320000692a4000013e6620006cc2600003ae76500006ca60000371323000128f040002baa520002bc7340000c131200033620500056c350000698605000433b4000010630400056a3400002ba7140006e020600040e20400074db50000468320000262a600006d0230000222b4000006de040004f8100000271634000768207000269604000135203000583237000293a210000dd22100012ce030003fc61000002f33000004ea3000067f6140003477140000827040002b171500069b2200004b67140002a820300043b36100039d7520006986040002c034000012c5020000deb5000004ae1300063ea600000d130300025e35000018a0000003987530000b160300076920600063f3400003623630000c622000064fb40000008712000441a300002c6b600002ad3310003917510002fe3210003ce323000653360000597a500000096050003b0b5100003d6030001722200003b33610001215040005afb600003acb5100001b2210000a336200021f704000271b5000038a75200000b62000017d00000018920300074db4000003be1300042c3600003593630003bc30300017900000038276500000e2010004a370500006b50000055f22600006cb500002093400004263600001e7320000024b3000029a7310000b1b60000341b500001e36050002f4305000661b6000009c373000564b50000235a5000037e764000597a40000251b5000017100000079070500010e505000673203000097373000055b4000020d34000029fa6000006be3000067ca600007976200004193700000e9b310007a5b600003f7650000213101000370b500006b42060005ad360000268100000579250000024b400005683600002a0706000626f030002dc3640002b622100035fb300002cd303000763a3000012c62400047a100000028a1200012810400003cb6000019aa4000013b20300008d371000161000000144a5000036f2030000b3a60000339a610007a5b3000029fb400005f2f21000660a600001e4e1300037075300023b35000012110300037e60400013a203000327a030004c75000001e4e510001e450300007eb300007b13600002ad76200023236000027f731000774606000244212000586f500001500000003813630004a370600029ba500005f2f510007cab5000029d73000012ce400000b9b5000059ca6000027fb60000568100000111606000403736000581b4000037b37300010e1010003cf204000012e2000055c70500037a36100067f36100014300000017d6240001791010000743730003f53600004fd22100016723000003b4000002da232000072362000661a4000064c2050001616030004c7e040000c7b4200006d40400024da510003d726000006b40200020060500003430300046436000006740200024122000026c714000348a6100013400000009a7030002f732300029db5000008270500026973400026871300004ea50000341a2100021a321000483a600004cc6050002246140002246050000b23020000c7b620000a230100006be0100008e23000011d330000067e510001116050006b560400015060500012800000011061400009aa200002681040003f8b400007b3303000339b6100001331200025f71500004af050006d66040006b4a030006a0100000763b30000162360000013b2500012100000032cb400007d1b6000027176000011cb400006ec3100001222300005e060600009aa0300029d3510005517500003733600004f33210002133510000c7a0200000f3020001d634000004a404000087b30000797a400000ee20600004a100000341764000692a600002ff372000473a210004ba6040000513720002d1b500000e0b500007a5b40000325a610003c45000001215000000a2b630000e9a600002da2300003397530000963010006f620300011000000022210000015710000028370500043624000004ae2300010e0000000d33200005f42050004a960600010d000000320b0100033171500010a00000007a60600004f61200032f753000084220000531213000222a400004e9b4000001f2300000353130000ae3210003d92400000277050000343130003206140005231000006aa2210003c836000030620500029620700039423000024471300003be5300038aa500004b6703000581b500003277650000fc0000003ae60500009b723000581a600002cba0300037310000030e5000005b7350000766330000257221000597a60000661b4000013a32300003332300068a3600003207630002c1b210000323230005f81000007892500004a960300024b34000009db600002e9b5200009bb52000302a610005c3605000017b40000661a300006f12060001c91000001c960600033a3610006ef20600064d207000134b400002bab53000087b410000a0a03000586f04000015304000402a04000306206000293a4000010db1000025c36000002836200024f30200020061400072ca300001dc20600005910000078e10000036a22000047833000003632000067d350000366304000087b310004a8b6000002f2200003037640007c9b500002297130002d3b50000626e040006e827000031fa600007213030000e40000004e0237000171a500000096010005f2f500005f8704000073b410002dc2050004037310003b5a500001ef3500000e00000005687500000bab210000de0000005832360000dc0000000927050004da2370003c4f400004f33700002c46050002b435100039d1000006636030004f8a600003f76600004ae3040003a7b5000000860200000a2300001e536000063e60500025f1020005a0b500001171000000baa510001693210006cca500004d67040002d3a6000029bb2100074c6040001f93150001dc1000003b51000003f33500005742370006eb36000065520700051ba60000164370000283b6000030b373000665b600002dc2060002e674300073d36000005bb600002e5724000763b500000de100000051320000055b610003c122100070b3400005e6a600000a21010001627400003e16050003acb6100034a3050000a26350001284000000c82200001285040004b661200000b6230000992060003b0b610007e03300003453050007a62300001d03400001e4f5300022a32100029fb5000039de430000c82700001e4f4300036230300009ab6000004fb420002c16030001215030002d37530004b41000001067600002833040000286240003383050002f332300056da500002b17250004f8604000575330000244a12000160a500001bd35000059d5000002c47620003b6f4300012ce200001b63600000ba0000005e571600003cb6100072ca600003b6f210000413400003ac2610002c27350007c9b6000037e7120002703500002c176400072030300006d5020002a07030000a2614000244a0200008810300006b50500010e5010002153040002383030005753600003ab2400000b36030003ff10100003ab40000128e410003e42210000a2a610000b30000003b6e53000061b3000012c5030001e4f400007c371400021d36000027560400041bb400001a9370000646a6000006ab30000161b500005c3604000134a60000128e2400034d650000121e310001285010002813510000e53040006316060003743050007a5b500002f43700000a600000020210300031b30400003ab21000121e530003cc6060000a30000001215010003147140000e9b5000039df540004643500000d132300009f70400047233000012722100029aa6100039df21000040b400005e5606000398b4000020a230000233a500000a2000000789b6000043810000009a2030000a000000009f00000022636400029d760000059706000128404000160b4000037e6030006cd10100010ee14000013b1200001b301000134a2100009b000000244b6200009a0000004723500000b836000061fa50000293b3000029f764000121403000080a51000262b6000044aa2000026f3210004583040002c461200004ae2000006d1050001c232100029d75100062730300010e50400006b10300000632000019aa6000010da60000581a400000671030005972400007903050006aeb020000bab0100006a60600025f626000143704000433b5000003b5040003a7a6000065a2050004d12600002fa30400038a64000022463400038270500012ea400000b96240000880000000287240007c560600010e4010000870000007896500002136140000a423000042d6060004eb6050005976500002937510002ad36200008200000072cb3000031da600000d12030000800000006db70500005ba500000b430500004d206000125b60000119a040006c333000039de5300013a30300007e0000003393510003f63500001dc73400028c2320000556150000596050001b7b4000022620700000bb530001e410300004a10100007a0000002e2250000442304000024a5000036c20300031c604000551b600000451020005b6a500001e4e300005f2e030000a0b520003dfa6000009ba52000179b6100063160500000d303000339a41000213b3100023733000007570400007300000061f1000002807530002d3a500004a73210002da3060002d930400045d2370003043030004a96130004a62050001b220300005b61200012cb410005152260001e4f5100066e60300016126000074c60500009f10000003b1010001703600005482050003c3100000162b5000016e3500000ed303000157b6000006d0000003203610002cf3050004ad7600000a260400006c00000006b00000006a000000200205000110a5000067c7600000dc1000003b6403000067000000568340000647b4000028f36100039df530002757650001e4e200003277360003b6f410003b610500000ba0300038270400024db6000027176200001250400028a3610005e560400019110000068ca5000005ba60000320a5100018323000004ea210007bd3040002527050002c26300005a0b04000087a410004502370002a560400046c705000009100000162b4000005b0000007a5a400000590000002f330300030f3610003902210006343300001fc37400038a20300041b3500003b6f530005412030001cd20500043cb6000005500000018a70400033ba610005ad7040007a5a600002637250002627250005e6a5000007370400004f00000026076400007e10000003860500004e000000332b3000039d40400004a0000006cc6600002006340007c930400004500000039df51000128f0500019a6600004c070400076920500032f10000031db60000597b5000013032000015061400059d10000029d7120002aa30400013b3600003e03610004e0236000441b600002833050003477040004672070002b022100001810300021531400004000000032d36000050d36000050c32100018a604000325a600000422210005cb3400002636050001e450500041935000001210200042630300003d0000007d1a3000003c0000003fc61500003b00000003a00000048f3200002537630006a2a5000003800000046c603000537330000028a6200046c60400030ee53000749e040004c07600004e9340000013b0200024d7610003b6e300002f7313000332b40000179b510001273710005ca320000578b400007226060005292700003f530400024860400024876500029b604000179a310003fc604000108a600001d736400079636000012cf520002856130003fe2510002cb6040000b170300011d3400007b13700003276040003c36060000a2a50000128f200006b9340000128623000749f0300005e25000010db500002923050004c7e0300002800000001362500034d660000027000000285a6000012cf53000441a500000ab1000001a22230002d72300006c530200002400000012cf430002d0360000211360000183352000027605000136220000121f54000117704000128f2100025535100069276000009d7030000ebb4000078d7040004b4b60000128f51000578b600000210000007c5a050002857120000deb2100003be40000289a2500040f22600010430300039d5030000e9b600003243700007a3303000511270000121f51000235761000117612000053240000233754000739303000109360000121f2100018a706000790b0500020d370000143a210005edb600002e323000030ef250006643720005df3300001bb3610001e4e410002851000002be3700003b6f4200020073500030ef410001e4f4100052d21300010234000001800000045ca500003713030000ee207000017000000179a610002162300004a43030002c47160004153030000130000000083100003e1a050003c8740000121f3000071db3000033b3600007bdb040007173060001e45000004eb61600035f1050002d13400002c471500022473600043e20500004ea4000010ef240001066140002b032100013ea620007c9b0400041830300037a26000053cb5000029f60300000b0000006b5a500003f710000051b10000009ba6200006d50500006a60400073e3720006f420700012b7040006b4a0600006b50300033975100073d7600006d660600039df5200032773500030e40000006750300000900000004ae03000008000000332a3000027110000019a3520003e82060000c8230000487207000285a500004cfa3000019ab600002ad73100018631200029e36100000bb64
  | 7 => 0x8f50000005721000007f30000010f2500002ff03000031e50000005e54000006404000029f0500000ff54000025f6000000510300000ff32000015e10000007e3200000ee41000007f32000002e43000004f6500000fe6400000de53000005f62000009505000002e64000002503000004f6000002af50000008504000011501000029e60000001400000004f4000000650500002b500000028f01000010100000003f2600000ef3000002ee3000001af03000028e30000003f23000021a50000023604000003f5300001050100000240400001ef50000008b3000002f760000023e0300000fe50000003a40000005405000009e0600000ba5000000ef54000009e03000014621000030102000008e30000002a61000013b31000028f3000000ef32000008e52000025710000019e30000011f5300002f101000031e1000000df2500000150200000df1400000ee64000009764000014706000021614000010f6400001b10000000550600000de6500002171400001fb60000000502000013a4000000ff5000000aa0500000db21000025a30000025e60000012e0300000ae0300000d100000024e0300000750300002ee1000000ee51000002e6000001ff0300001a605000014500000016605000022a5000000de2300000f404000012500000005100000000e21000013f0100000ff5200000f106000004e54000000e52000000501000006f31000005e42000012f0500000ff64000003e65000005f42000003103000007e54000007e51000004f6300000ef51000011e3000002ce03000020705000000402000015f2000000df2300001af04000003f2400002ae6000000774200002f70400002ae50000008f10000011f3000002bf03000002e2000000ce5300001de3000000e40400002a10000000640000000ef5200000e10600000440500000f50000000d405000005f2100000df2400000d10600000ef64000003406000003750000024760000002f61000013e30000024f0400000be2300000df65000002f63000004506000002f5300002b603000029704000002a60000006e54000005350000014e04000006e5200000ae2100000cf25000007f0100000350200000ff5300003140000000cf4100001060600002fe0300001ba60000028f2000000674300000550400000ce6500000e501000001f5400001f500000027e0600000d503000013f6000000bf52000001f5200000bf41000001f3200000cf60000030502000022100000004e4300002f50100002e503000004f4300000be6200000af5200000af43000005e6500000ce23000019b50000005e63000003e54000006e20000003f54000002a2000000ef53000018f0400000ae62000010f0400002d50000002fe5000000df21000030400000005752000003e5000002fe1400001ca21000020e0600002976000002ee3100000be5300001f760000002e5000002f400000000f54000010e0300002ee6300002e400000002e1500000cf23000002103000000f51000004f32000000f3100000ae5100002de03000028e20000005f5000002de6000002d503000003f41000009e52000022e60000002f64000008e4100000af0400000bf5300000c40500002bf0500002ff0400002af6000001810000000cf2100000c10600000be4000001fe5000002d400000021f30000021e20000001e4300000af5100000cf65000001102000011a50000004504000001f5000000250000000bf2000000bf5100000b106000012605000014606000027101000003505000009f6500001ab60000009f43000002715000008f3200000a40200000bf6200000af5300000a106000009e0500002fb6000000c100000002506000008e54000004e6500002e610000004e6000000af6200000c50300002c606000002a50000001404000011400000003e26000003e23000010f06000012f03000000e43000013a41000027a21000025e40000004753000000101000018a21000024703000031b60000009e62000010f3100000261200002cf0600000b503000003764000027e03000000f52000001505000025f40000025f2000002350000002c50500000cf24000010400000002e54000011b31000030703000005e3000002c60400000a50100001db40000001f30000002f5400002b50400002a504000001e1000002fb50000002f40000030340000007f43000009f62000007f2100000a10000000271200000bf5400000040400000335000002ce5400001bb40000025e1000000ee60000007e5300001bf6000002ce2500002c50400002be4100002ae4100001d10200000af5400002be24000024101000024b0400002b50100002ae6400001fb4000000940500002310100002a501000008404000001e5000001d500000009f63000000505000002f4200000271300000810500002c405000014f05000031b4000002b404000002f60000009f05000013a5100002a40400001de40000008f54000020b21000031a20000029e04000013b3000001c101000016100000013b40000006f3200002a500000022102000005e41000002505000016f6000001a101000029505000013b51000000e3200000af05000006e50000007e50000028502000000f32000009502000031a60000008501000031f60000012f6000001ba50000002b4000002ff6000000ff20000003a5000000cb4000002750100002be0300001ce06000007403000002e40000002e61000002e6300000bb50000029e54000007f41000007105000006e4100000ff60000007f4000002ea31000001503000005f54000029e65000029504000005f2300000eb6000000de04000028e52000009f6400002840000000bf03000007f53000002714000000f20000027e14000005e6400000a20600002650400001ee5000000ae05000029405000027e21000019e4000000d704000027504000028402000030f03000002b60000006f4100000ef21000001e54000001e52000005f40000030740000021e1000001ae6000002740100000cb21000025504000015f5000000df4300002ff50000005e51000026e4300000ef61000007400000023e04000025e3000001e101000031f40000026e6400002650300000df63000000503000031e20000006f4200000610500002c40000000372600000bf60000019740000025e4300001c60500002bf26000004e4200002640400002af6500001410100000e340000025e14000029f0400002550300002b40000001860300001ae0400002af61000005f5100002a400000003e51000007f42000002a4000000db60000000e54000024501000019f60000000e51000020706000023501000002f20000031e6000002540400000074200000df03000005404000024e60000005f5300000510600001cf04000006501000004f5400000df50000004f30000024e1400001ce03000023e14000005f6400000f400000024e61000024504000015e50000003f65000023e61000004e64000023504000003f43000005b50000021e50000022502000007e01000003e25000003f4000000ce40000024f10000021a30000023401000006f4300002ce06000003e60000013702000004e52000022e50000029f62000005501000028f54000022e2300002c605000029f64000010604000029f14000003e61000022e6200002b10100002250300000ef1000002a10100002150400000cf13000027f2600000372400000d40300001fa4000000ee50000002b2000002c203000019b30000027f24000027f5400002ce04000022402000024100000004f5200000cf63000007e40000018e05000005f5200000bf13000003f61000021e4300002050500001ff6000001f504000026f60000021e64000011e6000002150300002eb5000000a20500000bf6300000440400000af31000026f6300001c100000016f05000026f53000004f5000000410600002af0400000e40000001e50100001950000000a60300000340500002140400000de4300000af61000025f16000030b60000004f64000003f63000003102000002e5200002c100000020e5400000d40000001fe41000025f13000005a30000025f53000019f40000020e2500001260400001fe24000020504000003f2500001f50100000ab4100001ee13000029400000027605000016604000028e43000020f0500001ee5100002040500001e50300001f40400000c760000024350000019b62000019a5000000ef40000004502000001e31000027e65000002f15000002f4300001e401000027104000024f6500000de50000023f65000003501000022500000024f6400000e721000002e65000024f24000023f64000023f2400002740000001c604000026e05000004f53000026103000009f32000011500000001f4300000c403000008f2100001b10200001c621000002e12000003f64000026f6400000ce03000022f65000023a21000000e30000009f02000018f03000001e53000016b62000025e65000030e60000008f51000018604000025103000022f63000014f03000022f4300002fe0400001db6000000b40300000eb30000018e6000001b621000025f14000006f50000002f1200000a40100002640000002a60300001af05000016f03000001e4100001a50000001962500000ce1300000ee40000021f65000000f4300002ef50000000f21000011e4000000ce24000021f63000024e52000021f13000002405000023e52000025406000024104000006f30000030f60000000e53000002f13000002106000023104000003b40000021a60000024f0300001110100000be13000030e03000001f41000002f65000024f6100000cf0300000bf4000000be54000023f6100000cb60000014a21000003a60000020f2100001ff26000003623000002710000025400000005b40000010101000015e3000000ae31000020f2400001ff21000020f6400001ff51000000e4000000ae5400000de60000012b62000001403000010605000001f42000001105000022e54000015f30000015f1000001ef5300001ef4300002210300002440500000a704000023405000023f04000001f53000002502000030350000022f62000000f4000001d504000008e20000013a6000002450600000ba40000009402000006f2100002350600000840100001e100000020704000025610000021e51000006f5100002ea60000021103000014605000002f14000000403000022405000001501000013b0100001de4300001ee0400002ce05000000f41000000105000013b50000025a50000012e6000001cf06000001f4000001de64000016a60000021f6400001d50300000ce6000001b50000001c505000000f5300001b502000003e30000020e1600002250600002ca0300001fe65000024400000020104000023e2100001d40400001f101000009e32000005f3100001a505000023400000008e2100001e71200000c400000009e64000012101000013e01000014f0400000261400001262500000b72100001db50000020f2500002140500001ff24000005f6100001e10300001ce5400001be2100001ae0500001b603000006f4000001ce6500001c50400001be6200000050000001b50100000a72300001ae5400001ef51000019504000005b2100000be5100000be03000031b5000002171000002150600001ae2500001a504000011f4000001c405000022e42000007e2000001b40200002c500000014603000020f10000022f4200001f40600000ae5300002010000001a40500000b40000000aa21000019e43000000f4200001ff40000018504000019e6400002050200001950300001f50200000ae2300002762100000e101000021e14000007e42000007f5000001e505000019404000021f1400000a400000022400000030750000006401000017504000018e43000027100000016504000015503000014f06000008f40000023a50000030e40000018e64000018503000023a60000015e20000014505000004f02000020e6500001360200001fe54000016e05000020f6500001be6000001840400000a705000017e4300001ff5400002ee60000003f31000028f40000016e41000015e3200002b726000004f62000017e64000017503000021f42000016e6400002561400001650100001550200001ee41000011a3000001ef41000014e5400001df65000003f21000005f10000006e21000014e25000001e30000014504000009e6300001740400000aa5100001df6300001350300001df23000002613000005f30000006e43000013e40000016404000015403000025b50000031f50000003b41000011b30000014405000020f5300001fb2100001ff43000009e5300000a605000021400000008e4200000de03000013a5000000b703000006e30000013e3200002ae03000029e0300001cf6200001ef1200001bf65000012501000013e63000027e05000009f52000013502000003f5000001cf64000008f4100001cf14000005e3100001bf6100001bf4100001af26000003625000012704000019f50000031a40000005e5200001340300001af2400001af1400002050600001f505000012e14000024500000012e61000012504000007e41000024b5000001e504000019f62000010f05000019f63000019f5300001de5200000bb6000002040000001fe26000012401000003a30000020f0600001f40000001d103000024303000010704000027724000011f60000007e31000011f50000004402000012a6200001df6400001ee5300001af60000010f03000018f62000021e3000003030300001060300000a101000003f1000001df40000018f63000011660000018f53000021b6000001ba40000011650000002f3200001ba2100001ce2100001be5400001660300001c104000009400000017f6500001b101000008405000006e4200001d405000016f62000025716000030360000002f6200001850000001ae61000017f63000022603000024750000017f0300001a10400001cf65000016f61000025713000021b40000016f51000015f42000006f1000001bf62000014f26000004e02000030100000014f24000005f6000001d506000004e5300001af25000014f1400000b10200002b605000003e31000001f21000031e4000002eb6000000cf50000019e25000003e6400000350000000a10200001910300001c402000001f5100001b40500001fe4000000ca4000001bf40000005e5300002e602000013f65000019f6400001a406000013f62000013f4200001c50600001b506000018e2500001070600001de2400000740500001810300001df24000005e43000014e06000002f1000000710400001a502000000f10000019f2000001de60000018f64000005f41000012f62000028e50000017e50000000f50000012f64000017103000016e25000015e54000012f5400001610100001510200000bb03000019506000014e6100001ce15000017f64000012603000030b5000003171000001be4200001cf1500001410400001df41000025a20000016f6400002571400001bf42000018402000002e3000001ee03000003f30000030b0300001ae1500001be5000000af0300000240200001af15000014f2500001210000002b60600000eb21000030b4000000640500000be6000000610400000ae0400001ae03000018506000017405000003b5000001270500000d703000012e05000016402000015405000013e54000030760000021b5000001310200001db3000000db50000019e5400001cf5300001d502000019f54000004e5000001bf2300001440600001bb41000010500000001401000002b1000001750600003050000000c360000020721000013f63000003e6300001af53000016506000015400000025e50000023f03000018621000002e3200001f721000012713000014502000004e40000005406000002e14000012e2500000510500001de65000018e5400002ef6000001210400001de63000018f54000024e04000030e50000003e53000004f4200001410000001c501000013405000011503000019f4100001b504000016500000012f6100001d75400002ee02000003f51000006101000002a3000001ce0500001a50100000e500000017e04000021e60000010504000001e21000017f04000022f4000000ef50000016e54000015e43000000400000016f54000015f4300001350600000d101000005b3000001ce6200000c603000011e32000014e1500001ce6400001be65000014f1500001a70300001be61000018f41000012402000027500000013a30000011e63000024b60000011502000029703000025b3000001950500001ae26000010e4300001ae24000012725000013f3000001b752000010e24000010503000011403000013f40000012506000005101000017f42000020e0300001a765000030f50000016f43000015f31000003a61000010404000000e10000013e43000002f50000013f43000019e62000019e6300000bb40000018505000014f53000000e4200000b500000013b60000003100000030f4000002a604000031f10000014604000012623000004406000004105000018e0300000af0600000c703000017500000021a40000012e51000016505000015504000003f20000018e6200000a621000012f51000018e6300000310600000ab31000013f31000014501000020f0400000eb40000002e1300000da5000002ef10000005104000022a40000012723000017e65000017e63000016e62000020102000016e6100001f10200000f503000010e0600002be0500001a704000002e53000025f50000023e50000027604000005e40000005e50000023e60000014e26000017754000014e24000012f13000012724000015753000013504000002f52000001e4200001c500000020703000002b50000008f20000003b3000001476500000fe3200000410200001de50000019f3000000540000000fe6300000f50200002cf03000027f03000003101000001e32000005b6000001270300000ca60000013e6500000e503000013e6200002b604000011f6500001250500000f40300000d50100001fb50000001f31000011f62000011f42000013753000010f2600000372100000d500000000e4100000b603000020500000010f23000010f5300000ee32000012e62000006f2000000ee63000012e64000006e1000002f10000000e502000021b2000000de1400001d40000000de6100000410400000d50400001df60000000e3100001ce04000011e5000001272100000e403000028f50000022f03000003105000029b6000002be06000011a6000000df10000000f3000000da60000002406000019e50000013f02000002101000024f50000028e0100001ce1300000ab6200001be4300000ae06000029100000024b0300001ae13000004e32000011e54000011102000001405000003e41000001104000001f20000010e65000016e0400001010300000ce50000011f6300001c400000019e5100001bf5400000164000001b400000012b60000010f2400001af6100001af54000022f6000000ff6500000210200000be5000000c50400000261000001a40000000ff6200001140500000ff42000014705000018e5100000040500001110000002ea50000018e04000000104000010406000031b30000019f25000019f4300000b50400001150600000ce4100003125000001472600000ce64000019e6500000c501000001101000017e0200000a50400001ef03000016e53000015e4100001050200002e710000022e03000012e0400000ef6500002f500000001f10000019e6000000c40400000be41000018f25000014e1300000df6200000ef6200000ef42000018f43000016b6000000be6400000440000000b50100001f70300000210500000df64000025e20000021f6000000df5400001940000001fe0300000ae43000018e6500002ae04000003403000013a0100000ae64000011a40000011e4300000a50300002fe6000000b404000011f43000017f5000001df50000017f43000016f25000015f54000003400000016f41000015f32000010e5400000010000000a404000021f40000010f54000017e6000000fe54000013e41000014f6100000f102000016e6500001a102000018e21000014f54000001103000031b2000001bb60000014e21000002e4200000ff63000025f10000029f03000011f31000017e52000023603000016e23000015e51000012e5300001840000001be03000009504000025b60000013f54000010f41000021610000008503000013f32000031f30000014e63000023f50000003f6000000ee5400000f40500000e102000014725000013e6400000510200000de2500003165000000010300000d104000017f52000016f23000015f5100000ef6300001150400001d100000009e4300000f506000008e32000009e0400000df61000012f2500000950300002ee50000008e53000014f63000012f1400000850200002be04000010505000005a4000001f100000005a50000013e51000017400000012e65000016405000015404000009404000025f3000000cf6200000cb50000016400000015f52000008403000015e40000029e0500000e40500001c606000011e65000011e62000014e05000016e6000000cf6100001440100000cf5100000df20000003b21000014f64000014102000000e20000029705000010e26000010e23000001e20000007502000011753000007e30000013f5100000fe4300000bf65000012e23000014400000013e6000000e50600000ff43000025a60000002403000031f2000000bf6100000d50600000bf2100002e70200001076400001934000001aa6000001cf0300000af6500001f360000024f60000006e4000002ea40000002e62000021f5000000af6300000b303000027e0400001340400000af23000007e2100001ee02000013f5200001310600000a703000013f50000019b60000007e52000007501000021f10000012f23000008e5000002eb4000000a604000013f6400002436000001e50000000ff3000000140200002470400000ee43000031a3000000740200000ba6000000c50000000ef4300001bf0300000de51000014e03000001e5100000650300001240500000df5100001ef04000012f2400001210600000ce25000002f30000010e04000012f6500000c101000005e6000001340000002cf0500000ef6000000f504000006e3200001bf5000000cf64000018f05000021b30000008e10000021a20000006e5300000ef3100000650200000be52000016705000024e5000000040100000b10100002b10000000df1300001c603000029f6000001860500000550200000df04000009f0600000ae52000000e50000022a60000006403000002b6100001250300000a10300000bf6400000fe65000009f0300000fe62000009f53000008f5200000cf20000008f4200000af6400002950000000f75300000e504000005500000005e23000005e6200000d50500000c50600000550300000b405000022e40000015f4000001240000002cf0400000e74000001462400000a50000000a40500002bf06000005f2000001be4000001910000002ef02000002b3000000240000000ee65000013e02000031e3000000ee62000003b6000000b506000021e4000002ee4000000df6000002372400000de6200000de6400000c623000019b4000000a50600000e753000027606000007f5400002eb3000000ce5400000d72100000b100000016f04000007f5100000cf5400002ef40000007f31000027f06000003e4000000a706000008e4000000150400002bf04000009e6500000cf40000002615000009103000028e40000022f5000000810200002c60300000be24000011e41000004503000027f0500002aa6000000bf24000005750000001e4000002aa50000013e50000009f04000008f5300001070300000350400000ae24000010e5100000af24000011b5000000cf4300002f70300000c721000002e1000000bf50000004e30000006f54000029360000023100000011260000018a60000004e63000004500000011250000009406000006f52000011f54000021713000003e43000000504000020f03000011f3200000bf4300000bb21000003e2400002ea30000003503000012a60000004403000011e64000010f65000031a50000010f4300000af41000016e0300000c50500000950000000aa06000025a40000012f04000031610000007e4300002f360000008505000003404000020e0400001fe60000007101000010e2500001df30000021f2000001ff5000000e100000005f65000000102000025b4000000eb50000024304000025b20000007f5200001ef02000011e5100000b502000005f63000005f4300000ce6200000ce61000027f04000010e6100000a50200000ee3000001cf05000023f60000010e05000018f60000009e5400000c72400001a705000009f54000008e4300001a100000007404000008f43000002a1000000be6500000be61000011f51000008f30000021a5100002ef3000002af0300000ae65000006102000027603000010f6100000ae63000020e0500000b75400000000000000750500000fe40000011404000006f53000011f5200001110600000a754000009f4200001470400000a606000008f31000010405000011f64000002504000010f63000010102000007f20000023621
  | 8 => 0x502000000e21000000e52000000501000000402000000f54000000f51000000f31000000e43000000101000000f52000000404000000505000000e32000000f32000000f20000000503000000e54000000e51000000742000000e30000000f43000000f21000000e53000000e40000000f40000000403000000f41000000105000000f53000000500000000f42000000f10000000f50000000400000000e10000000e42000000e41000000e31000000f30000000405000000104000000100000000103000000e20000000401000000e50000000504000000102000000000
  | _ => 0
def Z_I (s : ℕ) := bar 252 (Sgen 252 9 xs_I PT_I) NN_I (idxGen NN_I HT_I) id pool_I s
theorem z_0 : span (Z_I 0) 0 0 = true := rfl
theorem z_1 : span (Z_I 1) 0 0 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_2_0 : span (Z_I 2) 4 0 = true := by decide +kernel
theorem z_2 : span (Z_I 2) 4 0 = true := h_2_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_3_0 : span (Z_I 3) 35 0 = true := by decide +kernel
theorem z_3 : span (Z_I 3) 35 0 = true := h_3_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_4_0 : span (Z_I 4) 150 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_4_150 : span (Z_I 4) 33 150 = true := by decide +kernel
theorem z_4 : span (Z_I 4) 183 0 = true := (@span_join (Z_I 4) 150 0 33 h_4_0 h_4_150)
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
theorem h_5_1950 : span (Z_I 5) 150 1950 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_5_2100 : span (Z_I 5) 81 2100 = true := by decide +kernel
theorem z_5 : span (Z_I 5) 2181 0 = true := (@span_join (Z_I 5) 2100 0 81 (@span_join (Z_I 5) 1950 0 150 (@span_join (Z_I 5) 1800 0 150 (@span_join (Z_I 5) 1650 0 150 (@span_join (Z_I 5) 1500 0 150 (@span_join (Z_I 5) 1350 0 150 (@span_join (Z_I 5) 1200 0 150 (@span_join (Z_I 5) 1050 0 150 (@span_join (Z_I 5) 900 0 150 (@span_join (Z_I 5) 750 0 150 (@span_join (Z_I 5) 600 0 150 (@span_join (Z_I 5) 450 0 150 (@span_join (Z_I 5) 300 0 150 (@span_join (Z_I 5) 150 0 150 h_5_0 h_5_150) h_5_300) h_5_450) h_5_600) h_5_750) h_5_900) h_5_1050) h_5_1200) h_5_1350) h_5_1500) h_5_1650) h_5_1800) h_5_1950) h_5_2100)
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
theorem h_6_4650 : span (Z_I 6) 150 4650 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_4800 : span (Z_I 6) 150 4800 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_4950 : span (Z_I 6) 150 4950 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_5100 : span (Z_I 6) 138 5100 = true := by decide +kernel
theorem z_6 : span (Z_I 6) 5238 0 = true := (@span_join (Z_I 6) 5100 0 138 (@span_join (Z_I 6) 4950 0 150 (@span_join (Z_I 6) 4800 0 150 (@span_join (Z_I 6) 4650 0 150 (@span_join (Z_I 6) 4500 0 150 (@span_join (Z_I 6) 4350 0 150 (@span_join (Z_I 6) 4200 0 150 (@span_join (Z_I 6) 4050 0 150 (@span_join (Z_I 6) 3900 0 150 (@span_join (Z_I 6) 3750 0 150 (@span_join (Z_I 6) 3600 0 150 (@span_join (Z_I 6) 3450 0 150 (@span_join (Z_I 6) 3300 0 150 (@span_join (Z_I 6) 3150 0 150 (@span_join (Z_I 6) 3000 0 150 (@span_join (Z_I 6) 2850 0 150 (@span_join (Z_I 6) 2700 0 150 (@span_join (Z_I 6) 2550 0 150 (@span_join (Z_I 6) 2400 0 150 (@span_join (Z_I 6) 2250 0 150 (@span_join (Z_I 6) 2100 0 150 (@span_join (Z_I 6) 1950 0 150 (@span_join (Z_I 6) 1800 0 150 (@span_join (Z_I 6) 1650 0 150 (@span_join (Z_I 6) 1500 0 150 (@span_join (Z_I 6) 1350 0 150 (@span_join (Z_I 6) 1200 0 150 (@span_join (Z_I 6) 1050 0 150 (@span_join (Z_I 6) 900 0 150 (@span_join (Z_I 6) 750 0 150 (@span_join (Z_I 6) 600 0 150 (@span_join (Z_I 6) 450 0 150 (@span_join (Z_I 6) 300 0 150 (@span_join (Z_I 6) 150 0 150 h_6_0 h_6_150) h_6_300) h_6_450) h_6_600) h_6_750) h_6_900) h_6_1050) h_6_1200) h_6_1350) h_6_1500) h_6_1650) h_6_1800) h_6_1950) h_6_2100) h_6_2250) h_6_2400) h_6_2550) h_6_2700) h_6_2850) h_6_3000) h_6_3150) h_6_3300) h_6_3450) h_6_3600) h_6_3750) h_6_3900) h_6_4050) h_6_4200) h_6_4350) h_6_4500) h_6_4650) h_6_4800) h_6_4950) h_6_5100)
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
theorem h_7_1950 : span (Z_I 7) 87 1950 = true := by decide +kernel
theorem z_7 : span (Z_I 7) 2037 0 = true := (@span_join (Z_I 7) 1950 0 87 (@span_join (Z_I 7) 1800 0 150 (@span_join (Z_I 7) 1650 0 150 (@span_join (Z_I 7) 1500 0 150 (@span_join (Z_I 7) 1350 0 150 (@span_join (Z_I 7) 1200 0 150 (@span_join (Z_I 7) 1050 0 150 (@span_join (Z_I 7) 900 0 150 (@span_join (Z_I 7) 750 0 150 (@span_join (Z_I 7) 600 0 150 (@span_join (Z_I 7) 450 0 150 (@span_join (Z_I 7) 300 0 150 (@span_join (Z_I 7) 150 0 150 h_7_0 h_7_150) h_7_300) h_7_450) h_7_600) h_7_750) h_7_900) h_7_1050) h_7_1200) h_7_1350) h_7_1500) h_7_1650) h_7_1800) h_7_1950)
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
theorem base_I : ∀ s : ℕ, HasCircuitSize 6 (fun x : Fin 6 → Bool => (18368772107821183168 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) s → 10 ≤ s := by
  refine prove_base 6 252 9 (fun x : Fin 6 → Bool => (18368772107821183168 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) rows_I xs_I pool_I NN_I HT_I PT_I
    ⟨(fun i : Fin 6 => (0 : ℕ).testBit i.val), (fun i : Fin 6 => (6 : ℕ).testBit i.val), by decide⟩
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

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18368772107821183168 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t := Leaf927.base_I

def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [4, 5], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [4, 0], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [2, 7], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [8, 1], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [9, 3], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [5, 0], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [11, 10], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [6, 1], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [8, 13], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [12, 14]] 15

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18368772107821183168 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_79029__k10

theorem PEqualNP.Outside.V_meta_79029__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18368772107821183168 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18368772107821183168 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_79029__k10.upper, PEqualNP.Outside.V_meta_79029__k10.lower⟩
