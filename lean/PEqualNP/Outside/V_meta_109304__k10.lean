import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_109304__k10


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

def rows_I : List ℕ := [7, 14, 15, 23, 30, 31, 35, 37, 38, 38, 41, 42, 42, 43, 43, 44, 45, 45, 51, 53, 53, 54, 54, 54, 57, 58, 58, 59, 59, 60, 61, 61, 71, 73, 74, 75, 77, 78, 79, 85, 86, 87, 89, 90, 91, 93, 94, 95, 97, 98, 99, 99, 101, 101, 101, 102, 102, 102, 104, 104, 108, 108, 113, 113, 114, 114, 115, 115, 116, 116, 120, 120, 124, 124, 39, 46, 47, 55, 62, 63, 39, 39, 39, 46, 105, 46, 106, 47, 107, 46, 47, 109, 55, 55, 117, 55, 62, 118, 121, 62, 122, 63, 123, 62, 63, 125, 103, 105, 106, 107, 109, 110, 111, 117, 118, 119, 121, 122, 123, 125, 126, 127, 105, 106, 103, 107, 103, 109, 117, 103, 110, 118, 105, 106, 109, 110, 117, 121, 118, 122, 119, 123, 117, 118, 121, 122, 125, 126]
def xs_I : List ℕ := [0x57353f6db6f64fd97b40cc07db6dbd91f64ed, 0xabcae7b6db5fbb7effc0f038edb6d1ee47b7f, 0xcd5cfd38fc7abfeafff3033f0e3f1e0fb83bf, 0xf2af4aff1fbfd0ff8dbc03c00fc7eff03fc36, 0xfff0903fe03fff000e3ffc000ff80fffc0038, 0xfffffffffffffffffffffffff0000ffffffc0, 0xffffffffffe56495003ffffffffff00000000]
def pool_I : List ℕ := []
def NN_I : ℕ → ℕ
  | 3 => 0x1
  | 4 => 0x54
  | 5 => 0x4bb
  | 6 => 0xa8d
  | 7 => 0x5af
  | 8 => 0x49
  | 9 => 0x1
  | _ => 0
def HT_I : ℕ → ℕ
  | 3 => 0x31c96291
  | 4 => 0xfb5a70faf9258de4f545ccf0f2601ecaec243404e8ca331ce7984621e1ca3612de404141d556f488d431f6eed242bc75d204d548d1468cecced5169acb642c3ac8909101c7f3d5c8c7631b24c6fc36b2c30c20bec2b7263bc0759841bef40313b69e3bafb4300077b156905bb11a97feb022f8e8acfb2f41abbeb58aab32275fa53408dfa0f895589da889d0921fd0919045436f86bdf9168337a07d7f7e0ecd7cee0f357ac0ed8f79cb3d49796c05a56f7c25926dacd2b66c5e62b365262f205fbfd3865f5a53f65b01f6845a41598c59d6b0455364592152ed547852da51154bb6720c49b4ad9f4881162c47f8fc664664a21745774d0843681bc2400e1ada3febfe0c3d52ff9637fee609352d120b30befbc02f8b644d2a5158dc28b6cc3f2659431222281dec2101cf871ea702e21e5321d31e401e701dc2d7a5151a7afa0e48a08e0de923e2066b7f2801431f3e
  | 5 => 0xffe0abefff98f86aff6ea0a9feeef97ffeec716afeaf68abfe5904e4fe2de4c7fe04c754fd5eea37fd50ea6bfd3e772dfce7da81fce54d4ffcace7d7fc7903e1fc735563fc727265fc631fa3fc5ff383fc57aff7fc293993fc247868fbf05432fbb8ce29fb929cc9fb28bceafae74117fab77069faaf0fd6fa9974bbfa91a369fa058adef9cd8f6df9606cc4f92febfdf903d8b1f8f4eed2f8ab9501f87ce95df840170ff8391100f823f643f7d0413ef76f7e62f70b35acf6d330b6f6822953f6734ed9f63be6eff6118ba9f5d88f2ff5b2ab17f59be546f5870f2cf583f69ff57fa9b4f55e8e04f52ad643f4bd2e3cf499ba1df430b777f36133a1f2cb8ca2f2c0a34df2968725f27c77c2f188bf33f16b8f79f14b1073f1427ee1f0f6da57f0709abcefd36ea5efc5d016efc342e4ef7d7df8ef29c04def25ce6deede9539eebd734aee9afe61ee732e99ee62f21fedcfc759edb84b03edb51db5ed9565feed7165cdecf0101fece4311eec7b91ceebcb6023ebba806deba9acfceb7cfbd3eb5fbe48eb32af58eb205ea6eae74c35ea7b8434ea56d9feea3b2c51ea3a302ae909c254e8fde0d2e8d0334be8b35e8de8a3bed7e8815fe5e879dadbe868caa7e81dfb07e7d62ae1e7a11829e77fc71ae742342ae72181d4e70c93eae6fd7a66e586d17be5831693e50fcf7fe5044abbe4fd8c0de4d75aade4bb21fce4a2adc1e4891a61e465ce8ae44f7f20e44dbd15e43bc94fe407bc67e3f6a383e3de329fe3965d7be355f4ede24db00fe21a8b8fe203f5b5e1c9d80be1a719cce198d84ce156e86ae1518086e142eb61e12afe19e114ff22e0c6bed6e0b43c46e0964098e0852618e006efcae006e50ae00671aadfce05b4dfb80cbddf80a4d3df2e040bde6b4611de443293de10a4eddde5c472ddd6a8caddb7d5dbdd7f4253dd5ae228dd445142dc8ac3eadc4e776fdbddce8bdbc135a6dbbfd1e8db9c1f25db73c769db0dd254dab0bf7eda873cc5da3fcb04da205b72d9c1a88ad9a6c030d99c0382d9371068d9182c89d8ec18e5d8a81a7dd86aca1dd84dd210d7efbfa7d7711b5fd7551143d74a69c8d7345cd7d7234396d6ed9084d6bc2834d6aec89bd6a2225ad692e342d6053874d5968f76d570c100d5420022d50c215dd4cee93ad4c65d34d4bfc210d490de6bd461b7b8d445d099d421d7b0d3a6713fd3a54cd4d31d8b10d2f581dbd2d86bb4d2d83a61d2743701d244c620d242bc75d214f12fd1e87229d1be98bfd1b2689ed157d40fd128bb38d0ae3de0d04ef982d0243c9ccfe98376cfe3594dcf75d638cf5ff8eecf0d8bcbcee73431ced19fe5cec4447ece9622f8ce4f88c8ce043394cdb5fcdacd628b85cd34b6edcb62ee96cb62c0bacb5cab30cb5c96ebcb2012cecb15cc66cb0e95efcab77bf9caae16d3ca73fac2ca595422ca4c377bca17b407c9e61ed4c9dafe7cc98cbe30c9813f4fc977cb39c9533bc7c90f7b94c8a0d791c89e3e17c83bb5fbc82e7d79c7ca95a0c79a4058c7904a1bc75c8f9fc6e29573c6df5fbac69bbe9bc59688b9c4e6941ec4df3060c389b646c374dbeec2f561a9c2a92ab6c2666b90c236ca49c21f7890c1e7f6aec1a1c887c18d0c8fc1561bdec14faa05c11ffd57c0d8822ac072fb9bc0145e9dbf580652bf1f3fedbedb7866bed8a4c1becb2db1be866ab0be5d83f4be50df41bdfd1710bdf38f33bdd59c4fbdd1571dbd7c21b7bcf32ca1bcec4fdabcc9d86abcb5d190bc5f34e4bc4f0bb3bc34620fbbb8f4e5bb898404bb88b5b6bb825457bb7f8a4cbb7d9dbabb71dfd5bb6792b9bb52dc2abb4177d4bb383286baee627cbaaaa04fba148aa6b9d026d0b98974edb9331152b92c9ba9b9281731b9057c1cb85bc9aeb8535df7b83575d0b7f8621bb7d6d880b7adcc9db7993179b682900fb681ebc5b64a8b19b63c151fb5e690d9b5a181cab57a791eb4d5e867b4ce546bb4ada20fb4a16914b46f8fafb4192be8b3f37d8cb3e1db0ab39e1206b396fca9b3426f30b2fcf924b2d17c14b2a80185b29cec20b25413f8b2448db4b2137f00b20c9243b1bb8fecb1790bf3b15ea73db157ba80b156905bb139b963b11eea21b0e40a89b09b465db02d16c1b00621f0afd8b329af7c9f1daf4d77d7aeffef84aefc2ad6aed31184aeb801e0ae686cc4ae639234ae3d1061ae34cdadae2cf9c4ae2b5202ae1258c4adfbc4d1adf978d6adce55e6adb04aeeadae63f0ad9eeb8dad8b15bdad548463ad46c99dad3cd62aacce742aac676a82ac1a09a1ac0a913eabf2d5a7abb07587ab7a1573ab63df05ab2cb492aaf018e7aab8d671aa81e77faa7cde14aa3b4124aa1d400ea9be9109a9a7aab3a9a42f81a9a06caba970d6d2a93be45aa91af539a90f591aa909b946a8fc3e35a8c6aa59a89cc436a880ca51a8460223a774655da743cb6da72e9ab7a6d92fd2a6c0df9ba6b9c040a6b98e8da5fa8f74a5f09aa0a5eec677a5b068a3a5a3f2c8a5a16596a59bd17da585f71aa562de32a542bfa5a5351c28a52775e5a4a247cea49011bba4683a0aa44eb510a3a3595ea37abf27a3558d02a324814ba3187762a2b03723a26a3de1a2563122a2535ddfa222a417a2213625a1eb0840a1db64f0a1b10719a193369ea1629342a11cb924a0f89558a0f26163a0dd7471a0a7cd7d9fc74df39f8f48fd9f4d5e1f9f29ca929ec271f89eb15f0c9e1aa64b9e0aaa279e01ae749db44d939d7e40289cec92e79ce85e509cbda16a9ca5cc2b9c9b70cf9c576ac69beb74c19bcf98d09a9d98629a44d77a9a2da1d29a27a7c099d6f8c69997b5d599748e0998eaba9b98a36153986551ac9846ae9a9845f2a0983e67599800802c97fcbfc497f9d3ba97eee25a97bb214897ae3d5597798b91975716a8974237d0970acfe69702eaae96ee675d96c1c42b9674634a9664eae79648a08b96158888960e5969960a3da595ac2866958e2cb89540cbd79531537494e81b6394dd7417946933d29420597b93963e0393961faa934b60b993359c5f933325d292e170d491c58835918c4b929125be45905d307090163541900eda45900582e88ffe4c718ff62b8e8fafe6f68f34021f8f2cc4d88f0ddf228ee009c48ecab4fe8eb994aa8e6c33c98e2fbe648e2ceb448e0d93b08d9372f48d0b97678ca1815d8c9a4ae68c7dffe38c75de748c2463178bcc890a8b9aef068b76715b8b128c078b0227268ade75c189ec8b6189a7b7c88948c3d28906ab2688d6bd3c88949240887f3d54887c8b7b88508cc888072fdc8802c5ba87be237f87b4d90e876da5438755d68d872a1a3487261ae8866b699e85ed94f584bb1ea784703d4e840a842d83ffcd3083c45a98834d98c582fbe34b82f8805282dc73b982acb1668298c1028251693c81a3f715818413828165298f815294f7814a295e8110a51581074f2580ffdf2c809c9e6c803421c6802050c88006820f7fcc47b97fa9a8cb7f8a0b007f83e9e97f5632007f53174d7f4efb897f48e5397f3c4abe7ed2ea9c7ec30e7e7e4fff247e2eac917e2cd9477e09e4c67d4fd5327cca80f67c9f86be7c99e6937c6a7d3f7c2a7f4d7bd9a3577bc662f67af9aeba7ad109767a6a7c297a1c3bdd79be0aed794329a178e054e377f0aba977bf51e8778f0d307776cadf77747c48773231cf771642e2768fe217765ca88a76296fe5761ea3cc76149f25758cb468750075b274d5da9a7446e50a74436c3474308a8c74066ac773f8a4be73d3ce2273d1e4ad7398fb3372a2371b7274538772564d27724e2dd87211299571f4891371b8b7f27180749171773c4c71671a07715da0fd715c51d271556b44713fd95a7126309370f996f270f7ce4270e18f8b70d472f670b86e87704cdd1e702ce715701ed1d06e7ab20f6df59cd46ddfc7276dd931ea6da2ac656d96ff846d8d45506d8bc6316d7482b66d09187c6cc8c5346cbfaaf36c399bd56c297f656bdd8d596bdd14dc6bbbcd686adb90d76aa9584d6a67d37e6a5de0ce6a5ba7276a12b7b169db7d6469c6408b69aef232691f0516691c98ef68b5bd1c68924f9c67ba01b867a322ff679bd6026794bd0866f4403c66bb25d066a71aa6669493166631a58365c0a8c965af44e8657389ef655a017465487642653cc621650b3d9864d0b48c64c2bde364beb22c6490c7f264589f3d643e6c9e6419a23163d78c8763aa7ac363a434b46392f70b63378ade621fe60d61e1984460dbc70c60b47a626076efb35ff157e35fa1666e5f9cb3bb5f80d7ca5f1bd3875f1943855effe2715ec6af485e98f32d5e9571565e39924a5de1e8d25de0686c5d741efe5d6e70805d4ae76e5d2b90a95cddb9175cbf473b5ca56f1b5c56d53f5c3bc9f55c0ec2ac5b808a3c5b6419cc5b6093205b53f09b5b3946f75adc32ce5ab6d20c5a3b6fb05a1930da59fd2c6b59daeede592b86f1580650c957ce4bd3573a5ab85724850b56e76a4956b288675692ba41568d7d1c5685f02f562743a555ec1308559ceca2550d852354de32bd5454ce7a5436ca1453cad12b5338f65b52ec51f25263c2fa523d4ef75238e0a551f7391a51ebe3f351d70d805149729c511bd732511863e85115513c5111772b51021a6a50bb270450a710345036c1454fffe3b44febd88a4fd9b0564fc0d11b4fb88e674ee2a0d14ee141bb4ecee4e64eb366204eacb2e74e976e4a4e59f8314e4667974dfe8e5d4dc8a5d24db736974da445a74d5e60154d2452514cfe4d324cf692d54cd9c1f14ccaf6ea4cb59b8a4c886b994c1ceda74b6c4f6a4b6006d84b2656284b0f76264af840134add4e6c49f70d6449f4fdcf49b4ad9f49ac9b424963e5c4494fb348494227cd48e9add848c375f1487690b5483d4f4747dae08e479564f9477a201d474ee65347411fbe4703e0f74679d24f460ce52f45d275ca44d94dbc44c88e1644b54d8b448bb1174394f6a34351c95042eb41b94283fbb24226193642101a3f41e48a1b415b427c4136985f412788ff412169f3411df8134119de8f410986ba4102002740be159a40b5ec0140aa772f40981b86408edae93ff7464b3fdbbe473fd4886a3fc6e82d3facb2653f67b0893f62c2513f15b34d3f0165633eec28163ee001a03ec041bd3eb2c75c3e9fa3e83d998c5e3d92fbc03d4314e63d0f8f0f3cc876733c9c0e2b3c21056d3be28e103bad752b3b92b4703b4b25633b3aaf613b33a2de3b31bac03afe29b63ada45393a669ecc39e7340239e1d68c39a3f3ae397015c638fc45a538f3497d38c19b2f384584e538275eb5380230f437f8240437e8aba137e0852737b34fb337a9e3b837a49bbd379eb615378dfe5f374ad7883749555c36fbf47b36e9038b36b545ac3676c71136702b13366bdc1d36605d2a364d82e435af2dcf3562c98d355d99a435548cab353b515e3494968733d0ed5833be3f6d33761b423363ce6a334b2885331a59b833100c4c3306cf7533051d6432f1592632ad83bb32a8a3a8329d89aa328aa7fa325a0d973213dcc3320ceebd32054ba43130389c310ca50f30befbc030bede01309efb25307a3bc63070f155304c75ee301452902fbe90332f992d422f96fc9f2f839c462f5c6f082f33a7652eba69a92e11c4f22dc4d3b12dc4b81a2d8d18712d1278982ce713e82c8072df2c57b2082c03a9ce2bf84ebf2bb60fec2bb0f6382b6ad71a2b4cdb6c2b45e77b2b2947ff2ad619992a7b56432a45091c2a3617f02a2141d62a0ead3e29f84d4a29d9ea1028f702a728f03a0d28edaa632893f3522846234728124a4727f8630527a6ae04271fe2df271a7d6226b9bdf6267860b1262affd026082c3c25e0cc0f24b475df241d939d240077c623c0038f23aaba4a23269470231a93ad22d2d7da22bb7638229ce3a42265bbea2263dd6522527dad22365170220b354721e80be121d6fe602109af3320877aff20094bda200850f41ffbe5b21fe22d051fd3bfde1fcbe9501facc8141f8185cd1f0f45051ed431d91eccae0a1ebb74e01e9c711a1e82b1db1e521f4d1e2347781dfa1f081ded4fa61d9748731d91f2e11d02fd511c8fe6691c5a35e91c26c2ec1bcf65de1bc897b11b9aef841b51aca11acb4afe1a8e28c919b8e91419b5af391997b38b198e11ce1945a1b418d5fbf918c77d5418be0b4918a2a37d182a24fd180c8bb818011c5917f543cb16f5d2f816a1d24516652086165317cb162bd1cc15c530c315bda6e41594c6ff155cdabf1519840d14f5b41c14f4630b14e926e814919950141a4c0f13ce6bba13a8eb7613a31ca213657094135241b01323ebc51312f21812fcdca312cd6bc212c31b7d129e1ccd126bda9812271d1311ee880d1172b28a11160e7d10c0ccff106bfeef1064933a105f3b460feb2e1e0fd5a6270f6059150f5ead510f266d1f0ee6c3e60eaeb01e0ea97f0d0e7cc1100e2373110c79679e0c6ded380c61ef350c5efa220c552cd50c3e99c10bee78340baa225f0b7bc7480b5d13a60b5a21e90ae1f9c40adae4670aa2c5d00a6722310a1610560a0a74370963c6a60959522b09559c7408e0624c08206ecc07bf122307998b5c078a0ec70706b7a006dc065706c2bbcd06bee6a0069c80b306915f9506775a300643d742061f0ce90609c5be059d62eb058ed30704df084904d7d8c3049188d204786ed7045c9e29044d5b2a043ca283042ca7ee041008e203ab5240036558fe035df15f034e78fc0336bd65033055a2032e20c50328bbba030540eb02e6235d02dc716f028a5f9801fcbe2f01c4eb2e01c1437d016428b10134330c012562dc001dba4f
  | 6 => 0xfffd157cffec1e06ffd9b023ffd5ff00ffb768f4ffac2b84ff8a6579ff7a52fbff6bbee1ff5f3730ff43569fff223aabff1d72d5ff096aa8fefc1d6bfee33e30fedafb7cfeb88693feaa5f6dfe9107c9fe791e32fe5f7d67fe4f1fe6fe412fc4fe1c8e04fe13b75afdf3cee3fde45680fddc3006fddae3c2fdd5d335fdc0fb41fd8eedfffd89a93efd468267fd45003bfd0d9851fd0d4812fcf79f5afce10320fcde074efcc03770fcb0b62cfcaa7fa6fc8ec6f2fc6786fcfc105d15fc09ddcbfbfdfc78fbf6a287fbd8089ffbbfa52ffbaf545afbaad8aefb9dd743fb750b1dfb50378afb42cb63fb3f5abcfb25570ffb21d226faf76878fadab307fab561edfaa08161fa897346fa5a8f93fa1343aaf9fdc643f9f8b0eff9dd99cef9d06764f9adf4acf94e2924f91d6128f90bb72bf903d8b1f900c843f8fb3e80f8d0e6bff8c5ecedf8baff57f8b35a06f89353cff89152dff88652d9f859c29ef84ae046f843491df80f87a2f7d65e22f798fdcaf78cd381f77b394bf76f7e62f75fbc5cf70fb6e8f6ff8feaf6fcf890f6a523bdf6973139f6950054f686e043f6822953f6287a52f60e5f8af5cdffbcf5b67198f57e18b6f5797429f578c151f573fcddf56422d8f55819e7f5498e56f54619b4f52f5244f52d57b1f52bccfdf52945c2f51b143ff4fdf84bf4f4e2dff4ea85f4f4e396d2f4cf28e5f468b25af45761b5f44529def4306c15f42ff664f41155ecf3ff24c3f3fbbad1f3e5c652f3c07e90f3a79365f361ebadf30e2377f2661ec7f24bb3faf2217de7f2199c9ef20a0068f205efd1f1ff54adf1d07108f1b9079cf1b26872f196ba8df1965e00f179a409f1727246f1619505f15804aff148864bf141de81f13d0a6bf1328754f11306d9f0f6da57f0e4df71f0d5255ef0d1c478f0845485f042b0c5f02477fcf0246d3cf0208f98eff431cfefeaddebefd594efefce6a4eef9e2d05ef8458bdef81b654ef4b8c3def3f5a0cef259fc9ef0fdd69eefe2b5ceef2f9adee61bac5ee5b05a6ee3c6d5cee313008ede78971edd9c3b9edd3b896edbc11b9edb84b03edb2df7bedaef775ed94dcbbed7ac7e1ed291613ed22ebeaed149e42ed0c2c76eccf342decb568d5ecb0ecbeec7af070ec5fc67fec3e7f29ec28c4acec1a5c6aec03d71bebdebdd8ebad04deeb73f828eb73ece9eb717b17eb0ae7b6eaab637deaa4c4f7ea6207eaea3de3a4ea3d388aea1de12ce9fe25c8e9d70e56e97160bbe935b4bbe9305499e9218612e9163e8ce909c254e909a117e8eb6172e8b35e8de8b1ea32e89b896de898daaae8988e83e8973c82e8856e86e84e36ffe84e288ce84b4fe8e848c0a5e840d8bbe83eb029e83689afe7ef31e9e7e9b4c4e7e81eabe7e402e7e7bab9d9e7a7e9dae798e6bfe76a01d2e767f1fae756e49fe754dd3de7484c44e742342ae73c817be738f31ee71a9119e70b18b6e6f46f46e6cc50cde6c1e0a5e6b93715e6b06b74e69f66d7e68dba04e66c42c1e65205f6e6428d93e619649de602376be5f314dbe5e06a2ee5ddd7e4e5cf6abde5b76afee5aeba69e58e4932e5831693e57d30ace579b5b5e55b87e3e551c3f4e53529f4e5102a06e50f4b30e5046313e4f4123ee4ed9aa5e4ebc7e8e4cfdcb8e49929e9e4981bf9e480f78de4802e2de46eaab5e466900ae4562c17e4306570e41ef257e407e8e7e3e45226e3d52078e3b92014e3ab7d76e39f5beae39bb655e38048a9e36610d4e35e37ffe3531124e33d6ed3e33b1342e3278993e2fa80b4e2d61b56e2c317fee2ba3dc0e2b7e43fe24c664de247b8a7e23cc6cde2327961e1eb50c1e1e89f87e1dc20f1e1d82026e1cff0d0e1cb10bde1c9d80be18f9e2ae187b3cfe1575239e149d697e146436ae14617b5e13fb2c3e12f5bd2e106df06e1013818e0c948e3e0b43c46e0964098e0888c9be0696bb6e05639f4e05474cce041b674e023bac6e00983a6dfd9be38dfcb9e27dfb95e6fdfa5e89ddf935e6adf8a5e3adf80c87bdf515d3fdf387fcddef7c525ded52fd4dec9a39fdec884efdeb19d68dea6095bde989634de4a6e1bde13e6c9ddeb6077ddcbab9addb0032bdd457ed2dd2a8436dd262f6fdc9798efdc977049dc55a9cedc505a6fdc505363db9a62aedb9071dedb7a1f1ddb4b8d42db3ca9addb373e79db2c1e21db152eecdb046211db020ff9dadfc9d2dabbb454dab944f9da8d442fda841f09da5454f0da53320ada3aa559da2904ecd9f886aed9f5642dd9ca1699d9c5d44ed9c1a88ad99ec781d99226efd9040efad8f88782d8f18be8d8c916a1d8a321bed89a90c1d884aec6d87f7dd7d8452ee0d7efbfa7d7ee49fbd7ea32ecd7963d6cd77d39d5d75f1a3dd74a69c8d735b187d711b95cd711976dd70fb96dd6f9d48dd6f1f14dd6a852fbd6a36a81d672a3efd667a9ced64bee17d604cfbbd5f37b38d5eeae70d5edfe78d5cdac95d58767afd5420022d53926b5d52217fed4f74b27d4ed5f3ad4c8e93dd4c692d4d4a81a60d487d372d4808843d432de13d42a72f8d42246ecd415197bd414117ad3c4cb3fd3c222acd3bf1eefd38a1db6d386e26ad383cb21d375d5efd3709835d3457a3bd32b3b71d3262376d2f2e82cd2e3e780d2e11467d2c2735ed2b9da08d2abf1aad27bcd22d27663aed275127dd26643f6d25aa501d23d00c2d238326bd2273f5bd2157b04d1e055c4d1d7d886d1bf50b9d1bf0fe9d1a2cd8dd19a564dd192f4e3d17b7dadd158be85d157d40fd1331029d11b3785d0dda4a3d0da2b51d0d6c59bd0d68f46d0b54087d09e70afd0805e56d07f7b34d0754364d070d656d062e75ad05e6f92d0555ce8d042299fd029c466d011bb35d0110eb1d0061f16cffc8d16cfd78a55cfce17fdcfb9088bcf37d2bfcefb2289cef62cf3cee0d894cea3f2e2cea19b03ce9622f8ce794c00ce6e6773ce444c46ce32184ace141baace0a837ccdf32481cdb73a42cdad5a80cd6e0d62cd531182cd47a217cd45b48dcd3d069ecd1ab650ccd373fccccebd5fccc612daccbe66accc8d0a74cc69a935cc566ba1cc3f8221cc3ec244cc163637cbf89bfecbd67d17cbd39614cbb452cccba70c36cba5278acb9fdc89cb990dcacb8a7de6cb7ca2fecb74604acb6c8c61cb6337a8cb61b653cb51eb61cb34cdf6cb128300cb0e95efcac3c55fcac17a97ca9c101dca98ee19ca7419b6ca5b67a8ca406327ca391024ca0e06c7ca01224ac9dafe7cc9a6fd1fc96878aac96103ddc960dc18c95e93d6c95a7e37c9599c3ec94f89bfc94a23dbc9459f63c9326844c90bf711c8fe1c53c8e7d1cfc8d81c4ec890dc5dc7ee087dc7e2fbd5c78f1c08c745234cc7413f55c6fcad37c6d6ce73c6b0696fc6a80280c69f615dc6818e7dc5e23b65c5dc56d3c5c05ceec5aa5dc4c5980150c592b465c55e55edc5584380c53c077bc5068c25c501a3bdc4fbfa79c4dbd488c4cec872c4c31743c4bef146c4bd0ebcc49839c1c461e638c44e18c9c43ecc56c416d020c4007238c3f9212ac3e047d7c3d77879c3bf8ff9c3bb9a38c3a7b870c34c954fc33cf940c33a2211c337627dc3338716c32e5914c328e0a6c31a8156c2ef0446c2e38565c2e0f833c2deb80ac2c589b7c2c20fa6c2c119abc2ae3838c29233c9c274aec5c27089cac25f4cadc25b9e67c238c3b2c1fcd8fcc1ca715ec1ae51ebc1a4958ac1a264f2c18e47adc17bbde1c1616081c15e173dc0e79075c0e2ebfbc0defb39c09f3280c0951f9fc08221f5c044db89c01f186ac01cc679c004c2b4c0039332bfb98f6fbfb98c69bf91fc56bf8f2c45bf7c71a7bf5c17a8bf4bd2ecbf4a4615bef099b6bea42d51be85f4f6be811a66be7ecdf9be48da34be29e27fbe1e7444bde93062bdcbec22bda3423ebd8acbbfbd832355bd497920bd48eb65bd2fd991bd13ce53bd09e00ebd06e090bcebfc5cbcd5176dbcd0876ebccedb9abcbc5421bcb4feaabcb2753cbcabb180bc9c1b6dbc68ccafbc4f0bb3bc3791d3bc21da09bbe89d7bbbdbbb2dbbd43a13bbc8b1a6bbb9dba8bbb19858bb816737bb781a0dbb717229bb5a38e8bb57ae19bb4dc692bb4a3cc4bb436c9dbb3fe9a4bb1531a6baf8ca58ba6c14deba691108ba6599e8ba6078bfba4d1e2fba4c7f11ba3ac840ba2318e1ba21446aba1b837fb9f866edb9e8ae3db9c67508b9c532e5b9aa8c12b970d1f4b95f8412b95f5c7cb9387d6bb92ce14cb8e24b8ab8c73786b8c1aaffb8ba4c68b894eb12b880dfe8b862a10cb85112a3b82d73c7b81193ebb7e878aeb7e658e7b7c24c18b7be1857b7a44c84b7846a17b7673a5db761539fb75f5d26b758d98eb755d549b74c22e9b726f210b6eda13eb6e11eb7b6de67cdb6ddfc78b6d74872b6d51919b6d1feedb676ea4db65c79e3b64f5de0b6493663b61817a6b6079134b5f36773b5dcede2b5d6536cb5c4dbe0b5c17afab5beedc8b5ae6719b572122cb56c5288b56047d7b55357a5b552a45ab51f5e34b510461ab50ec1c3b4fbfeb6b4eafbccb4e40a26b4da946db4ce546bb4bfd000b4ba6611b4b91e2eb496a945b49369cdb45deaeab45740e4b456fe2db4512ecdb42994cab411e32ab401755eb40156c8b3e4935fb3e3e745b3d3de5eb3cb723db3bb5d86b3b3f5e7b3b0c899b3a47d84b39b5171b37255cab35fd25ab34b4b2ab349d042b33c27e5b33518fbb30df054b2fbd325b2ebbb03b2d70304b2cdbf55b2cda55fb2af1aeeb2abb923b2a3359ab2955768b287c613b2805e74b270e611b22a9d5bb227ae00b2089072b14fb59bb13cadf7b139b963b12e35abb129f0d6b11c098ab1045cf1b0e3b092b0cd9993b0c73391b0b2f7d0b072b86fb06cf73db0613199b05e9d68b03c19d7b0026db5afe4d625afacd12faf7648a5af567046af527bb3af518c4faf424f49af051ad2aef98bb6aeeddc4aaecbde2faea531d8ae7d0ac9adedc60caddb17f4add1d5c5adcc0e65adb7c427ada6eef8ada6a41cada200eaad9cc30dad7fd2a8ad7b71fead6acfd3ad51aebead511e1cad4e6ce2ad3ddf0ead3a84d1ad20f272ad044dddad02ec64acbb949eacb5f810ac842cb4ac7844faac7394bcac0a479bac08fcf3abcf54f1abb07587abaaaddcab9e7c5dab894fd6ab82609dab6afd7bab2e6bc2aafff59faaee868eaae722d6aae4840aaad30591aac2bd71aabfc678aab6ed79aa93bfc6aa23b91daa11e90daa03674ba9e5fb97a9d9dd83a9b67151a970ae0fa95e6137a94af35fa9399482a90c1ba7a8d77cefa8d3ea29a8b871c0a882d9dea870d1a7a8495af3a81c3625a81a47f6a8175beca7c0b92aa7be970fa7a22274a79f5677a79713c3a7749edaa75e0ae7a74d2b6aa721bc09a71c67f9a710aa06a70be167a70b268ca6cefabba6b98e8da6a450baa691eb7ca680d0fca66628bda64708bba62e93bca62e620ca612bb6ca6108f56a60d1b4ba5fee028a5e278daa5c9b098a5a4966da59bd17da599831ba58bd98aa57c4fb7a573fb2fa56697eda55e5409a55de3a9a5428830a51d209ba50556daa4fafc49a4e2ca0ba4bf9353a4b02482a495692aa493d6c5a486bc04a46544c4a45f49bca45aecd4a459ef8aa4498003a43de1ada420d9e4a412315da4003ffaa3c5a935a3b0e135a3aafc3ba3993797a367250ea35b7345a3532491a2f40e26a2cd09fca2866ecea255ecc3a1f7abe5a1e31067a1db64f0a19ae1bda13e5418a13811eca1366b49a12e4ffba10eabf1a1097d38a0e90a68a0e7eb17a091a2c6a08d247aa0696737a03b75e8a033bd73a01c0656a01bd4a39fe8ef969fe243729fbba8319fa26b149f7e0ae99f3fc31d9f32bb4c9ef5843f9ee83d309eb1106c9e9dc5b69e96bd3f9e9108cc9e89bbfb9e713d549e641c189e4a73769e46e1c29e1bc3019e0593ea9dee2a489de34d929ddc31099dd058bc9db955429db0fb269d9e37df9d95ecb19d4614ac9d4365e99d34e5629d3315149d3007bb9d189c429d175e5b9d0137289cfdf9729ce93b689cd1fc779cce6eb39cb7d3189c9dcd3e9c8ff9899c8e8e269c7e3d519c6063369c127d399c00e3589bc8b4b59bb877389b8f91c19b8660849b722bbe9b6c6be49b6bd6159b6af67b9b6409be9b3dab069b3d57b09ae197849acf79529aca941e9a6ad2ac9a417b7d9a0a139399df195b99d6f8c699cea10099a21c239985913e996696d5996472f49953e55f9919c93d991935f4990f432498d76472989377a29891c962986f063998604eb79853ae9498539791983e6759983941579824b80e98204dec9818c10e98109c13980aa0fd97e41d0d97e29eae97de9fdf97daa52497a46f29978b2d75977a314297735ebf976f63689763e94b9755c93a9749256896ff5ccc96c1c42b96a9e8c496a554129695dc009674634a9664eae796580927964f3e59964aa466962992ba9612c26b960b1d279601dd7895fbdacd95f2c16795f2651595c1e9fb95bb3f1795b9b0dc956f31b69569870c95658b7c955ba3d29551d5a595303e469513de7b950936af94fee48594c740d794b4af4994a80a509471c46c94667f81945dc0f4944790629445e0fa93ffde7893fbab5d93f4ea7293dd5b4293c6fffd93c3dd979383b78a93690282933061d1932a2981932567df931608849312fb8a92f9fbeb92ed305292c0543b92a3b49c9261c4ba92375c56920f245c91c32a7e91701d29915e997a913ef039912e2d47912d617d911d675e9111774a90db2aa590c5ed5890a1c7e79076d2209073e246906fa5a6903dd8fa90240a418ffe4c718fe1c9b88fdc462a8fd6a9608fc730fd8fb3e6248fb37be18fafe0628fa793328f8bc69f8f88a49b8f8159d58f73761d8f709f7f8f6c83bb8f666d6b8f5e1c248ef916b78ef072ce8ec210218eb9f0068ea311ed8e99e8fb8e995cec8e75d36d8e4a61798e419bb98e3760df8e2a84b18e14c2518dfacaaf8df801248d992a5e8d3d1b008d250aba8ce0c8778cc03b3a8caed6f58c7105048c64f2aa8c48077f8c19832a8bf72b898be2f26d8bd419158bcdc6048bbb9bce8bad31048b764f8c8b70e4898b2da9948b2bb6538b1f59c48b10e9d48b0227268aee91a88ae342f78ae23f028ae077888adfc0858aa546cc8a88045b8a74309f8a5369d589f06f0989d1f7b989a7b7c8898d14f5897e4f36891d1ff688fd7f6388dfd30d88c01a498890ed1088688455885fed9388526174881b2374881acc0587f48a4187f0465a87ead44c87ca879787ac74fa879dbf92879d736b8792047a878d37378788b773874b54e9872c5620871b538b86fe132686f16d1086ee84cf86c1fdd2865e97b38626fa3f85ec940385e9b05685d1e23985c6461a85be1bfd859804af857bb058857127a9856e4c3a854d49088524edc78521b82784ea777184d44fa584cf767584b8fc9084a942eb848215948467396484646d3c84477877843a71a68417b71283fab86d83f1565483b9774283b649b0839e0ed1839be2198377614683713820834d98c5830ccdcf82f9132882eed78582db12f382b9f90f8298c102828f21718251693c824e3f36824ab697823e76b682300cf3822b441082263b30820f695a81d6402481cb601c81b01e1581a4b52c817dff3b816cf5dd8165298f815934ce81539c88814e870e8143f3be8136ab1e8133dd6a8123072481171f248111b1c8810adf4380fd37a080f94c9080ea0d6080d3db2980c50d4d80b37c4c80589c78804ebb7f8031b72f802ac3168006820f7ff937287fe929257fcdafb47fbbb17f7fbb3e187fb8d7147f93fc3d7f79282b7f6e509e7f502f417f212ae17ec0e8027ec0d92a7e86e7917e5a38217e3b07527e2ddd557e1ce10c7df40cff7df1b5be7dd283647db94abf7db682507da8ed527d8abb7a7d84a1947d8270af7d57aff77d26a0ae7d1a9ca17d014a6d7cd131c27cadf56f7ca538807c5e158b7c5724077c32b27d7c31ee367c29b8157bd885ca7bbbec967bb8f3237b99b7a87b7fdf1b7b63d7567b1072a87af919097ac9ff4f7a925db17a855bb07a7b69007a6db8947a5e18177a303fe379cd77b1799667dc7983204f7955c10279441867793a2121791d91827904969f790116a478f442a478b42b5278af793b78a3ac6978403898781bc56b780f29e478083d2777f1da0377e1304177c0ab3177b2453a77a806a67772739f76e7443076b21b4876add22e76725a09766b198e76388561761a13067601ccd475ea0cb075bf616275be2bb575ad37e37544fdff75423b43751283e874f2e36074dc2bb074da711174d6b28e74b17889746417a87461a41a745bf4d0745b957f7446e50a743d755e7426fce673cdce2573abf5d2737e81f373551310734e050b73469dc57318f40f72e46f5f72dd434e72d72cbd72a77aa972a459d672877f3e72818f94725a86557253b72472302059722490f17217cec37202900571f8da5771e3111c71aceaca71a5ae92719461177180749171765cb1715f89e97156bff2710deebf710a63c870ebc3cb70c54b1870af79a9709477e57072171f706f0ff57057f7f87053feaa70517ebf7045b2b2702be48f702a1c3d70255bbd6feccf246fe654b66fd60a016fbeeea06fba3bed6fa355976f9fda656f97dc646f7083fa6f5864df6f461db86f378f3e6f36cbb76f2b76906f16a01d6f0b03fe6edf6aed6edcd1066ecdcaa96ea627d36ea2728e6e859af06e7e936b6e66760b6e54e3d96e41ad076e3aa9e16dfab9a16ded69ef6da989406da8ddc86d8cd7326d7ff10e6d7f2f8a6d7d07286d7010416d5aead46d3f76516d0c40886d09800b6cfb41496cd2c7556cbc1f2a6ca510406ca06ee46c949c3f6c8a669c6c7d17c26c7ba8406c6147976c4e4c4a6c1df1946c0c1e7b6bec45846bac13876b8887b76b81a1fe6b7178cd6b56cf296b4588e36b1f66f66b01b0de6af4dbf96aec335c6ae3d8446ad22f5c6aa8edaa6a9df2b26a944cef6a6171ad6a36b90c6a2f517f6a1ab49d6a19548e6a147d596a06f9f269dccab7698b55ed695b4ac769202c2f68abe207687b97876865e8c5686378be685173ed684f08c3682cdd0d682cd681681ce10967fd5aa667f0b56a67c581ab67bdf5d9679f047867967aee678ee1826757e2ea6745a34567420d3d67323f7e671864086704f27b66f9459a66f4403c66ee0c4766ec2ddf66c2ec2a66a378616687dfbf667e9baf667b5553665f5a85664966726618f8416604d3f165fbf19d65f5e68165f4115165e5a6f265470403653fe4196530cf2f64ecb75a64cfd0b164b9b2ba64b747d0648eff6f647cb13d646dc16b6438400d6427d15a642530756402700d635ef048632625ac62f439e762ba605362afb047629a924162814b2c62714de96269838d6262bbf3626296d062624f66622b58d561f495b261f12e8061ec877061cb43b461b11cac61ade43061a680ef61a4e6e0617f421e6166face6160ed896135ec1a612eff5d6112ecff610d2aea60f65daa60d4e56460c4986660bf6cba609b790d607ddadf60761706605e153c602ad456601d6be660188df2600960bc5fc38e4f5fbe8ae85fa05da95f9a14bf5f2ccd585f08d7485ed932365ecb5bca5ec23cd75eae5d715e9f0c375e95f20d5e61b0485e60fc905e6028c95e51842d5e4919575e47b27a5e42df7f5e42597e5e419d845e32faa25e31d1515e2e2a735df57e9e5ddb767b5dc792155dc098e75da59ac35d7be8475d46233e5d141b075d0d47145d0b78325d013df65cf0c3005ced8a2f5ce89f5a5c98f2605c6936b75c64188e5c57230d5c56a06f5c40f8005c3510165c2bbab35c1ff2055c1beaa15be41a9d5be0cb965bb7eb6c5bb5b1cb5b97e1da5b89d79c5b68a1105b5907dc5b53f09b5b4e81d15b461d745b43de5a5b3c76bb5b2cfe585b2941e45ad91efb5a9c828d5a93b8375a7cfef55a4f21ac5a1495965a12860159fa340e59e2f7c659afc39e599dd2c75996c70b5991e8e7597ac0e05964d49a5960980a5950de7358e0fe2358c69c9b58c466af58c2d9c5584695d2583d4cf0582cf3b95818ecc55815f6da58151e615812888d580af5e057faab0757e7307257ca69ea57b34a7c5798f02657936b1e5760deca5759d9ed57517b3c5745d3445721692956cbfa31569da9ed56342c2556066d3056012dcc55e9dc9755c0662455c0625b5541c391554044fb551b122b54f2e25054e6164854d2d5bd54c65fe254c2d93654a043525475f709546f2b7e5467f665543e78e45428962854093e9453c5baee53b27ed5537d7c4b537a85d8535114f453038ced529d2c415286b32152336655521c3e6e520b3d0551e93b2b51e0856851d07ef95172bdb151719465516d6e80516145c8514865f051451131513ef225513cb3fd513b8045511efa6850fdd20a50d3743350b5a3b850ab5250508abb22508304cf507e4ca4503f263e503979845030ebc35014ce7d4ff946794fefc3324feaf34f4fe836454fca3a974f8a08aa4f233e224f198d524f083a484ecb016a4eb366204e903d244e7c76304e70711a4e6fcb394e64ee7b4e5671374e5327664e4ebb4b4e4c37ac4e4864e24e4078d34e3a9fbc4dfea0774dfe8e5d4dfe709e4deb5eed4dc16f214db9ce634db714904db083f24da1df144d8c1cb44d4fa4154d2d17414cf4902c4cbca90f4c8d76144c87e85a4c6fb4bb4c4ef6f54c0b9ca14b90dd8d4b89119c4b69b26e4b4b73784b3cd0a84b0959e34aa5ab6d4aa503f74a7e1d484a62994f4a57228f4a4e2a004a42f02d4a26a6854a20495449fb781449f70d6449cb914149c0057c49848792494943a948f088d548e17b6248d84f4548b5d4f648a9086f48a85c4a48a1c094489cfc00489bf72d484d14204844e6e7483d4f47482aece2481f55f74815ac364809d62d4800fd3347c547c547bc3e47479ba0bc478c7ed147685fba4767a0bd4760d4734759ddfd4759b0da474e3fdb474d2113474c5e18474227294737dfe7472e2d384720345f47197cad471519f5470c4ff94708d38947068bbd46f94d8e46e7957f46cb967946c59e12467de55c467667db465204f8462fccaa460ce52f45ff7e3045e7af9545e1f5f145dd119f45d385ef45a12fb74585b5e44558d9904551dce44537f5a24517a05444e8820c44ce9580449f998e445a8629445a0fff44563d09443b6dff44278307440e498743fcbd1643cb6a4443b0e47543b08fac4322a59643156934430ee15842cd67ef42c62bda42b1c601428ef08d4288a03d4284283242662823422ad98e42068df941df454d41d8b49741ba988041a65afd4176bfff4121d5d1411704b24102375940ff236040fdbbff40ea4ce740e02e8540dc663340dade5040d47d0840c7153b40b8aee340b387ee40ad8ead40a8a9a54088b9804066270d405b105f4031dac2401984b23ff7464b3fe267d13fdc18653fbb75133fba81563fb9b5d13fa370023f8024a03f63fada3f5f713c3f4dce993f15f3563f02975c3ece6f5d3ec6c6b73ebcf46f3e9d89be3e9cf54d3e63983d3e3857043e32e68b3e0c50593d95edb43d928b663d65e2793d64b9743d57d9b33d54c9733d48de773d3b784f3d3000ca3d0b7bed3d0a78d23c95abb23c8b8cfb3c484ad13c3e17023c37f9fc3c104a093c0cc5293be641c83baa280c3b91b1ea3b885f4c3b46d0313b0db3a43b09c9883adfc8d43ad9c3323ad1857e3a98de753a53a0223a428fee3a2c357039d2bcd439cf790639882c3e39184896390ef87b38ed90f938ea96cd38da822138d385e8388df1ca3863ab7938475387384584e53830dda0380cd479380add9b37f8240437f033f737b52efe37985c8a3772e7303762c4eb37594be1373d47b537398875373662d6371f6109371da5f6370f85e5370422f836f541d636e69cf836d7462836d2c79e36d0da9836a315f9369ccdc3368534513682f990367f162a366312173648880236431dcd35fe544135fd9de635e2761335dec78735972a51358823003560b944352492463519d2bf35112334351034983501827234d60b3834d59b7134c5c0833493747a3490315c3470f10c346e6bf4346bc5a2346a3dc3343b1bcf33e9c1db33e164e233dd8bc133be3f6d33bc194933b8c54a33a39d523392aa68338cb46333702d9a336b6469335c0286334bb99b3345288833441ca23314b69d3304c36032fab4af32f5388332de4a6c328e1000327005df325ae706323546b931e1b9e431d8bfc031b31f3031a77abc317a1d1e315b3591315a1ec83159deac3147b2a531408bed313db4b9310c29ce310a4b5030e87e1330b0df4330ac5ea130a503313073e34930637e623059d7d9305284b5300f1d782fe86e672fc1eb6f2fb917d82fb06e112fa6accf2f919b222f8d9eb52f506a602f4ab5c72f33a7652f2640662ec4bda32eab17892e988b7b2e7d26fa2e447f122e3f5f412e2d3ff02e005f9c2dee22482dcf50e82db5ac9c2d9ecde32d72a88d2d5c71482d5186be2d4fcc8c2d4d8cb02d3de4342d2085832d1c938f2cf86a512ccdb8492cadc35f2cad6e9b2c9caefb2c8072df2c7cefe22c61be342c5a27182c0ded0d2becee102bdb31722bc8e6162ba3ac7c2b6f34d32b6791ba2b6305ae2b4c6a8c2b0921e42ae3c7d32adde8722ad619992ab1ba122a8c72d62a7a75162a7746a02a769cae2a6c00112a6393c72a4279e32a3eff912a3996422a3617f02a2141d629dc6ddc29d3376b29c6f78a29aebc0429ad7fd529aa2bb4298ea1ef29683928292cce9028ec50de28d6dca1284ea6ca2848ae4428403e69281d16a927dad32127c213f727bc2d7e27740b0827593a0f27524d5227244a4b26ef5e8726e5e6a426dafd3c26d771f026abeacf26a578e126a0227b267bba7d266aa3b2264959fe26161b4426155b2226109f2625fbaa6c25f0a11e25e2b8f525cfd3c225be326025b24f312596f1b3257c82ae257a62f12564ff9725600169254ea842253ff21c25370c3f25133c4e25095a9d24fea4c024fb8d5524f69e9f24e74f8e24d8dddc24cdf62124bf0c4224af2182249970c12493e02124809540247de8e92472ee0a24711cdd244dfc482447ed622446536c24353d2e241e8b67241134fa23f895a423dfeaba23dc135023c8e8b823ba48d223b1f3592385a88f236fc9e22362e660234173f7233768fc2333decf22eaf3f42284d097227f070c22672e222252802322527dad22007dbd21ecd46521dff7db21cbf1b721c8491c21c4395a21bd1e94219826b4218252bc217c3520216c3a8b214f9b7f21450bf22134f1db213396af2129ae2020ec54ba20b27cf02089872120897c0e207cc378207b2fbd206db36220641eed2035d3f6201c040c201753161feadd8a1fc9f2351fb086e11f9086ab1f6a8e411f0bcab81f08daf21f044c181edb88c41ed7326e1ec7db5e1ebdbbfc1eb7e3fc1e9fbdba1e9e5d5b1e73c5a91e6f225d1e69502a1e64f5791e4094f51e01fbad1e008ee61de985981dca87431dc9f6b71dbb3e6a1daf7ec51daefba71d701da81d4f08861d3670771d24c92d1d090f441d02fd511ce869a91cd88b0c1cc81e421cb82cc11cae334b1c96efd01c90777f1c8e65251c8d061b1c89e66c1c4cda231c387fa91c3319691c2c040c1bf4b5001bb4d2361b9897861b739e941b6683771b4bec7f1aff81f61aec38a01aebfd711acb4afe1ac0d17e1a9bdabc1a80e0fe1a5a77991a58c52c1a3181f11a19965519e7d42219e4a37a19c99a7019c0e27e19b6f1c519974299196b91f0192e2f6618fdea7e18e87d4818d25c99187a7c7e1856dc68185435dc1822766a1821a3fd1810064518097b8717616fad175e8ad5175d22c2175a82f017451d8017140ecc170d220f16f98e8916dc6ed216d10d3316b9e9781694e2621684fb4d16704e8516627433162b318a16035fa215faedb915d8b4f615c98e7c15c530c315bc7bff15b4394b15a97774159e7acf158c3f91158b5dfc15637b8d1552aaf11550808614af11041495f7091487dd0a147a265b14717ed6146ae35c145aed77142d911413f6ee4213d11e5613b2e17b13a9123613a615b413a0893b1383bd75137b7991136099d813506281133f9e9a12f9f9a112f9f81612f23db912ed1c3712d095a012a7e7ca1267efe912337a8d1202a31f11fe0d8411f7758e11f6b9f511e2736011caf72511adf3cb11ac5f911181e5ab115f6b3d115bb1bc1146a1d31131cb9910fbb77110a0c64310518b63103e0994100035ef0ffe34260ff0a8b30fdad46c0fd6dc570fbc0a640fb55de10fa1600c0fa04da60f9cb3a00f8515050f7627a70f7115500f55e6fe0f448b9d0f43f8060f30929d0f2a40a50f2949f20f0c81b60ebf20d50ea9660c0ea344e40e9a1a3c0e9927050e8f96d70e7c446a0e4b6cfe0e38fa2b0e366cf90e364f240e224f8b0dff68fa0dca238b0dc9b2540d7ec7f30d7c92250d7c726e0d64a3de0d62b9980d5bff640d5237600d4a91370d3ccaa20d3ab0550d0f12c70d0562b80d0339710d02d5860cf24ed70ccfd8660cc8a22b0cbc367b0c968c180c90dd9a0c75382e0c720b280c5560ee0c54e0210c3403720bf45b1f0be70f1e0be17a270bce20ae0bb0522e0bae63380b3bbf230b0cd6990b006bff0ae7711c0ae713670ad4f8a00aba66e40ab40c140ab0f86f0a8952740a7bc0b10a50e0f80a2a0f390a2313150a1aeac20a05fb4d09eb17a409d93f2609c9659809c7f7dc09836c5609761ae6094d74340945f38b08d8fd4808ba7b7e085c5556084af84c08245060081f1b72080bc52307d23a87077abef307792da20728bde307023f8e06f0b8ed06e3cf1206cb0c6806afadae06a622130693c66a0687d12f066aa9d10661b30a0642e350063cf875060071f705ff480b05f2f12f05d4e6ef05d0334e05b96d7d05a85d4905908447054b9a3405435c30050257b604ea8bda04bf59bc04b9b242049188d2048efab70471ca12042bd3f1041008e203ea905203e98a7503c5385203bc2cb803bad860039d8310033055a2032beb3002ed38f502e2641b02c6641d02bcaf230266095f02367e75022b0a94020cf6ba01e4258501b4952f0182b4e20167a0db014f154e01395fca011e8d4400e4945900d5f01d00b001c200aa40e800a348b90091c727002fb4e30017d1e70016d5a8000e92f40006bf0b
  | 7 => 0xffec1e06ffeb01d6ff9f3e86ff5e3ed0ff2ae35eff1c91a8ff17b2c3ff096aa8fecf30c7fe96e4d6fe412fc4fdf3cee3fdf140c8fde1684afdd5d335fdb264edfd940769fd66b1b6fd5891a5fd35164efd2bc664fd1950d5fd0b30c4fcbd3081fcbc909ffc9878a2fc0ba64bfb92d530fb0bdf77fab777b4fa6c9bebfa6bd68cfa6a16d3fa5a8f93fa46fb74f9a902d9f99413fdf951434af928960bf90bd97ef905bfe2f8d9f54bf89c8ac4f89353cff86bb0bef859c29ef820cdfdf8014de4f7ff8d67f7d8420bf79e310af75fbc5cf756e070f73c36ccf738194bf67e69b2f66f8e28f66683d3f635badcf6287a52f52f5244f52df0c1f521eb45f5119a70f484183cf47b89a5f3762273f35af705f34d319df3292e1ff2ed4785f2e87133f2661ec7f23e9db9f22c0a5cf1f398f5f1cb86d1f1c38b2ef1ad265cf15a4953f159647bf127c942f0d1c478f08e1b64f071fcfef05f3ea6f059af36f0219075eff945ddeff7466aeff33774efeaddebefe92659efa5d693ef9896a3ef931a84ef5f0a2cef57e96def1fe861ef19a017eed28780ee733096ee316efbee165838ede933ccede88feeeddc4cd9eda279f7ed48f34ded480c68ecd4e512ecc4c63decb4f87beca123c0ec77655cec3e7f29ebe12da0ebb9dd3feb717b17eb677234eb35cd5ceb21ea43eae34694eaad9fffe9d5512be9a93bd2e9a6b763e999a8b5e92f89aee8eb6172e8b6aeabe89b896de84e288ce83eb029e829039be815ad24e7e87f44e7e7c5bae7e402e7e7dba2bae7ae1d20e7a0415fe789b89be785c3cde767f1fae7325b3de71a9119e6e395d3e6d13106e6c1e0a5e676da9ce65254d1e59cfd23e56b16c7e5663920e52a6be0e5160166e4d47ce4e4c6f594e49a083ae4894bece46eaab5e43c3fd4e3abaaa8e399fcd5e3935e21e36610d4e283cc28e2815748e245b2ade1c9d80be1b07d15e1a178d5e1575239e0a6906ae0a38948e07c8bdde07319b3e0154134e0109e81dfab5fbbdf5628a6df555af1df278a89dee42827dee1f78fde4fe0bbde1e8dd6ddd89494ddc1b492dda78b46dcf236dbdccebee2dcbd0839dc99bdaedc7b7935dc73f3d3dba37b4cdb8222ebdb2c1e21db2b61fcdafa9c31daed8da8dabc1e1edab9984fda6ed7a1da569856da4e8b78d9fd02dad9f886aed9a0d6e8d98600dcd9616ca6d94ba94ad936510cd924ad3fd9238a98d91ba485d91b4dcad8f2bee5d8eca450d8c74a15d8b88a1ad8b104c6d86be0b6d86754e4d854c443d8452ee0d8386a62d7e7149dd7ba98c8d7a876fdd77c4ae7d762ab7ed75b161cd72f385cd72e5301d7217723d7135527d710a487d6fb7d69d6f0f077d69f16afd66c15bdd658a809d64d3642d626aba8d61436e8d5d688d5d5c7e5f6d5c38f8cd5836379d5803c27d575a75bd5734c65d525eb84d4fdaaf4d4e09f75d4de46a7d4a1025ed3fb13d9d3b67cead389e357d3709835d2fee450d2f2e82cd2edf9b6d2eb55cdd2c9b8ebd28ae891d2564be4d251333cd242d8edd21c1962d1f05225d1dead6ad19d5cf4d0d13445d04bcacad029c466d01695a1d00ec1cfcfd78a55cfc3ba3ccf6a2ff8cf650483cf505860cf092fdacef461e3cec1acd0ce794c00ce4f0550cdf0a164cdc49182cdc0ca70cd781ef2cd61d3c6cd5f6062cd5a045bcd406611ccd373fcccade0dfcc7b68dbcbfc1cd6cba22b11cb9695cfcb60f4cfcb56b51bcb3f5336cb33979acb0e95efcae636b9cac3c55fcabfc781cab0d959cab07c21ca9c101dca90b0b9ca513f8dca390bb1ca053878c9fa4a23c9e3c8a6c9b7d797c9b6833fc9ad1284c97ce4aec90bf711c8de0efac8798c42c8741654c834b3e8c826b573c803e119c7ca72abc7c40c1ec7b0ac9bc77b2ad0c77661c0c7634bbac6c331d1c660dda7c621f415c6137cc6c5f08be6c5cbef4bc575fddfc55ae214c542df31c4b0f1ffc48cb2adc476fae3c474c916c44cf2cac3f9212ac3e57b27c3d68ea6c3d17e19c3bd21dbc37d5a8cc3711c6dc3195b57c2f38b6bc2eac653c2a62a8ac25968dac22b6cd3c20c07f9c1fa9939c1e6e308c1998227c1504e93c12a6306c122675ac119e2a3c0f073d2c0a78febc05ce133bfffca76bfda8c0dbfd40e01bfcac9e2bfb98c69bfb3acadbf7c71a7bf73f878bf4575f3be7af802be6a075bbe556d82be2060b8be1956bbbdfb9000bdcd4723bdc42c4ebd5b6740bd489bafbd21d60fbcfb3acebcb4feaabc95cd2cbc82b2ecbc4985b1bc4278d8bc2610e1bbd6facebb2cb774bb04ab08baf8ca58baf861b3ba6c14deba6078bfba41414fb9edf2edb920302cb9084752b8f1725bb8bb5ba4b894eb12b87b4908b85f37b4b81f490ab8154782b81193ebb7b93a7eb76bb390b6bdff96b6b341b0b695ad0eb656767fb5f36773b5efdcb3b584201fb5400258b522df0cb50b884db509e940b49369cdb47777bcb4670fecb410dce8b40156c8b3d56e9db3bb5d86b3b3f5e7b3ae8a5fb3a47d84b34eade1b33ab2cbb32ebc6eb3104926b3052591b2cadf11b25a251fb240397cb238a9cfb2246f90b20e0f6fb207eaf4b1a8afc2b1864377b106929ab0ac48b2b02cc2efb021e408b0151d17b0023011afd93063afd05788afb53bbdaf86fb93af4224d5aee70c56aee681ceaece989eaec89d38ae94858eae90fdd9ae889383ae81a44aae60f6b3ae30e84fae03c59eadeadccdadb7c427adb664bdadb374e3ad639cdead5735aaad3ddf0ead362474ad163bfdacfd50dcacb5f810aca26b6fac67eda5ac64c9d7ac32f81cabd7ce1eab944f96aa94d4cdaa0b2514aa0393cba9f821c6a9f405b6a9d7cf07a9b6ac16a9b67151a9a77140a94af35fa92b048ca90d58a1a8f62b98a884099fa8776f2fa85d2756a8507c71a84f57a7a825e7b8a822d594a7caa3a4a7b0000da7a7f288a7a2165aa6e7f046a691eb7ca62e93bca626179ba61f65aaa60d225aa608d49ba5c1e150a5a4966da58313aea52c5a33a4c7301ca42c5519a419338fa37a0647a31179b2a2c84b16a29741c8a26fa12ba2614ac4a239c305a17a0443a0ea5f1ca0db74b6a0945a52a084021fa071d96da04a365ca01bd4a39ff431929fa94ed19f8dd1d39f7e0ae99f7d80fe9f7ba4569f65e1f69f169ee99eefb0b29ee0f5ce9ed778389e9ecca29e480ce39e324a839dd8b5639dc18fd29d6aa2cf9d4614ac9d32f8f49d2538ba9ca3fddf9c7ec9399c4746a39c370b5c9c190cea9c007a9f9bf1a1479beb33eb9be9a95c9bc2e5a09b8660849b4b31c69b3dab069b03ed6a9ae07db59adde38c9ac494219a70f2079a632cf89a5a2f3e9a550ce79a23c24b9a10c45f99c49d2c99c0762399bee1b4997180d399560f7f9953e55f994165ff9926e65598eedf3798d0b97998c22a06987999d9982d4477980dce8c97d3836a97bb47c497b3f2f6971b9b58970f3ba296ca093a96c2474e96c06466962a093a9615334195dba42f95959f14958eafdb9589925894ef2e7694bb8fa394a8cfa9945ded74945dc0f493e4186593bb970393a275d1939e6f4393508541932a560192d7814192a8f42292a3b49c929f77669261c4ba925216859239fb5e922ce85691ef3ee8919fdb24911830a590db2aa5907a0f0b906c43b19067820c905e3cb3902cae2a90240a419016bf5a8fefe3298fe17a6a8fd6a9608fb1846f8f6a32e78f64238e8f56e2bc8f31cf308e8acad48e4508688e3bb1908d2a2c6f8cefb2b68ce0c8778cd4eae28cb7c94f8c6e42a58c6ae1528c4f76688c1c63a38c0d5d468bf369898bbb9bce8ba608a88b4d491b8b0c23088abec2278a7b4f998a785b4c89c1417f89bc541489bb3add89a0a88188f9264b8881cf7788641957885fed93883e4d5988346e9687eec7bc87e8804787e1b0d187c58ed887b1da01879dbf9286fe5788869add64868a8c8f86440305862412ef85cac015859804af8597466d8543b6ea85300c1a85257edd8524edc7851eedca85106b92848dfc6984646d3c84176b1c83ee25f083ec4e0383eb565783a2f55d839eed2283813ffe834d98c5834524048326187b830aa3bf82c16c21829f17c68298c102824da88b824ab69782421923823e76b681eaef1d81bc43da81703889816218788023a43e7ffc986b7eddf66e7ec0fe877ec0d92a7eb7f66e7eb7c7907e83fe3d7e5a38217e4cbd877d9cb7bc7d8abb7a7cd9a75c7c7ecfc97c1ebcc07c0672397bda4a1e7bca28027bb8f3237b6dbd107b659cfe7b462d017b1b09187b12642b7ac9ff4f7a7d1d737a4cd9b17a19852779b4986379a8de1f7996b5aa795b7d3e78f77e0978f442a478c95043788100f0787afa2d77d8ff64771a5f2a767ce2b7766a184b759f7c0b755f83c575521b2a75221e3c75140fc775100324750c2abc74fac30474f01fb074e8164274cfa9a074a4f23f748e7201745d844773fcbe4773da42ff73d6c2d873b36f0b7399248073962d0f73667ab7734d59a27336acd473296f3473209ed17311c4cc72fff8c172b92e3b72b8b25f729f3efa727fd798726fc7a772609129725400da7244d0ce7239d27d71e3111c71c725af71a5ae9270ce4d1070c346a770aae930708406187058187e70206bfb701037206fd60a016f9694f26f0921936e17e1096e094b6d6dbc640e6d06d1706ca510406c9fb68f6c92b7156c8a669c6c87756b6c81a0c06c759ffe6c3972d36c328a6e6c17e0ca6c0e66506bdec13b6bce1e9a6bb003b76b7178cd6b4e629f6b4c66536b42fa5c6b3e33146b1f66f66b0101be6af88b1d6acbaf516a9a87276a2b32c969d613bc699e69006938501768d2e0f068d0702a688b06156880cf4b683012dc683010bf682cdd0d6804b8a467e49694670b23de6701b3ba66cee22f65f4115165ddee566589e6b8657091966562178d6539ecde6527a7ec64ef6faf64ecb75a64e1859164cc116e64bdcb8464ad27dd64a7335a6499709a649449ca64938448648cb3b0645fc6fc645598786454ac926427d15a63def87663d7d2c6639197956383576c635ef048635d58e9633f10cd632ebff86328d46f631ca43c629a92416269838d626296d0625a5951622814a96214ef3c61f6fdbb618f1c97617b009c616e7fbb614b516960bd68f66054fbd15ff006ad5fca4be45fc3bacf5fa790dc5f55e41c5ee35e4a5ed932365eb6529c5e8f22865e73f9695e47b27a5e3abda85e33666a5e311c815e146bf25e140fa55e0dc8b45e071a065e064be15ddef7535dde95b95dc0d4605da7c6375d6f5b4f5cfb07b05cda31415c942c265c8d3ced5bb1fdd05ba699ce5b6531f05b461d745ad397a25ac3339f5a70627a5a4516f15a14959659fa340e59dee4f859bc778459a20fc459869780597cd338594da3f65870c6455838546058240d925816bdb7573dbc9156eaeefc56e3264456e19330566f8d2a5668bff9565af04a560f6ded56066d3055c01a9655b969235542227c5535288654f4c19b545ef3a6545dce16545d85ea54106d35534383f25302883552e7c50c526424e352628eef5237cdbc521d24da52152e0e51e93b2b51cfc3f951a9d0605176b5595172bdb1514865f051295478510f43c951031db250fdd20a50fb363c50db6b6950a0f1b05087dac05084bb25500a21f64ffff0034fcda29d4fab5b074f3d1e6d4ee70d594ecc41e54e5f24e14e3bc2754e39521f4e0ebf4b4debf13e4de8dccd4de6cb574db375e64d996a764d8919a14d5eb13d4d2801044d0e516d4cfb976d4cbca90f4cae69fd4c8729224c7d9d274c65d3034c55822e4bee0e0a4bda55a24bd57ca44bba336e4b8e4ec74b6cd28d4b424cb74b33b9874b0040e04afc82194a6a647a4a6018204a24a58d4a0ea44c4a0c736749e71a9649a942ea4999b9b54978f6014955d994494943a94925f6f7490878b348f10e1a48e97c2f48d6bdd7489bf72d48824ea04870f680486ec59b4860a58a484d14204815ac3647d2b73047d035cf47b5e4bc473b2e284733fd50472d0e174704252a46fd123e46ee62ca46a8ee2c469c9e5c4662efad465050774629d1d646168b8045f069db45d0aed945bf8b99451a65be44f323a344e7cf4944adb98e449c5b07448bf42644563d09442f6a1144074a0d43ec145f43c831a643aa794c42d8d730423b170041ff421641afb56f41867d97417f58524152228240c9e6d34077600b3fcda6ef3fc8809c3fc435013f40105a3f1e81433e63983d3e4ac8223df1126b3de2f7923dd660dd3db8303a3daa9a143da3b18a3d9070ca3cf390843c77af4a3c5d19b33bf643a83be66e483ba8e2c73b8e10173b4f02a73b45c0293b3bef253b35c5123afb4b593aee8e443a8a5e563a6002153a53a0223a428fee3a27fc463a24e9213a16d9ea3a0aaaec3a019fb039c9790939c7b3e639731e0c39625c393958e1be38f464d338c4e0a338accde538792c1e38563139382bcb3d380add9b380a6fc037db6d5937ccda2236e8e51336bb5cf6369942af365ce4ea36520b93362106a136022d58359387483589aef834b059bd349e1d72344c4d6633e914d333c48dea33ad385333a39d52336f9a163358dbfb3331178032dfefbe32798c6432713cae327005df3241876e320d4c7131fd800d31a77abc319323b6316d23b13134f4ea3081a71f3059d7d93010283d300edba13001c2312fe752072fdd8c222f9bf2a82f8f936b2edb442e2e86d85c2e2806992ddf3fb32dcc83d92d768a4d2d67e7472d5f55f72d2085832d0373652cadffb12ca76e9e2c838aa32bfe20e52be151d62bced96c2bbd2d1c2b2e6ee52b09c0d22ade59b02ab2f2b42aa24c352a404edc2a2bca022a179aeb29df26312985b5692973960f295b97b92926a1bb2921d09028efe4cb28e55127285e66d7283ffe9c282703b928089e4a27fad19127f9f981270e97e326e5e6a426a647e4269f5ec8266aa3b225fcf3e225ee989e25e2b8f5257e4ab9257033232557551b24cb3ad224c4bafa24bc70b3242361af241e8b6723a145a7237c8b12234e3ae6230723162301378d22fd7f3622d08add22c3ee0522b08ae222949d44226cab4c22672e2222527dad21fc685721f4a85021e87f5721ce8d5421c9e7c321bd1e9421b8459621b15caf2183e2a8217cf36f214f9b7f20e8c94520e73312207b604a2073dc902045b1651fede0f11f766bc41f4c89571f47d2a91f47c8d71e436e7c1e32b3c41e303c371df655eb1de2db561dca87431dc868871da234331d5801711d5584d11d53d5e11d0fd7091d0674391ce869a91c7baf891c75e3d71c3319691c31945e1bff727e1b6683771b58767b1b1ac8e61a5509521a4cdab419deabb719affc5018ff37d118eee6fc18cbe41218825e051876f01818656cc518535f3317f23eb7171fc7c016aa3ef616a8fe3916a55961163bab7f15c98e7c15c1446a158a72e815637b8d155708aa150d4c5d1508140c1503e52c14bacbed14af1104149a66e9148395de144f498a143383c0142d911413d9b4ea13d6c3db13d492f613c672e513bb0b42137c2a39135924c613558cd91305b4d412f411c712b8c08012b853f3129bf74d128920f81278d023126b5f9f125be73c124892c6120ebb87120139fa11d21d61118c1846118ab98f1185290d1184bc801168f18c113eb76511387b8c1131cb99112558f410df17b810c0d0eb1049d4e410355a190ffcf05c0fd6dc570f55e6fe0f3afb0c0f2b4f210f15a9db0f145c0f0eb17fda0e8f96d70e38fa2b0e366cf90e11571a0dfb9f500df50df90df2da380df14b640dd932b10dca238b0d8347e70d617cbf0d5e7c1d0d505c0c0d1bf9b20d0ea9d70ceef6ed0cc807dd0cc148f60c8b564a0c58e8150c2de54c0bbb5f7a0b60ac190b60539a0b13729b0b134b380b0cd6990aaf421b0aad11360a411c6e094d3dbd08ffa65608a15abe085c55560850af94084adde10824506007f5d4d6071d1821066118b40640f88e063ec49305f2f12f05cc7ea105c0551405964988058dc9a1057bcf8405624ace05495534051bd39b0472b1c40462b215043401e8041cacfa03def97903919898038e364a03822035035fefe10332a77d02fbbd1602a0b01402915696028105c1025067d40243f5b50233a4e001a9a31f0124293600deee8c00db73b800254fb10016d5a8000e92f4
  | 8 => 0xff096aa8f90bd97ef89353cff86bb0bee89b896de84e288ce4c6f594dda78b46db8222ebdb2c1e21dab9984fd6fb7d69d61436e8d389e357cef461e3c4b0f1ffc0a78febbe556d82b656767fafb53bbdaee70c56ae30e84fa04a365c9f65e1f69d6aa2cf9d2538ba9c7ec939994165ff98eedf3796c2474e94ef2e76945ded7488f9264b86fe578886440305859804af851eedca83813ffe6ca51040693850175e0dc8b45dc0d4605cda31415c942c265816bdb75668bff94ee70d594d996a764d8919a14a24a58d494943a948e97c2f486ec59b4860a58a45bf8b993afb4b593a27fc4637ccda2233a39d5233311780327005df22b08ae2207b604a1e436e7c163bab7f150d4c5d137c2a3912b8c0801168f18c0dfb9f500d617cbf0ceef6ed0850af94
  | 9 => 0x33a39d52
  | _ => 0
def PT_I : ℕ → ℕ
  | 3 => 0x1232
  | 4 => 0x4625100006b2250001a224300015321200002f22500001e21300001a23200029e2050000002040001953100002a63500001052100000573500001522510002262210001f720200012f20500022d2130001dd2320002292240001823130002102320000fe2520000b221300014d2510004a925000000223200022d2140002292250001bb2500001b32510002b32140000ff25000000621200005c25200013a23200013021400000025000005025100004e25200012735000027d2320000b821500013021500009221500009d3130000e62140003422500003ba21400004221400004830300002f2230001922310000f422100020723100000621400003e35000004221000004221500014223200013221400032f23400002f22400001e2150001b622100010023100004830200043824500002b3310000b821400000b2210002d925200005532000013021200034d25000038623100011e22300000f2500003612140000422130000922130000ab2130002a231400008b215
  | 5 => 0xa421600011f21500011c2260000922320001132310004e421200011021500008a23600008621300008021300031921500001e3620000772160000752160004b726200007021300006f2260001d3b010002b52200004b326200006e2130004dc2320006f32320004382260003283320004812150007c036000014b21200005e2160009272050001eea1200024520100005621600005322600019b20500004d2160001ea2200003cc2240001922130000372260003c52040009a9a0300074d2230004812140000d122400004121600003f21400014d2100000c72140000c221400046126200013426000003021600002f2130001b7a130000ef2050000ed2150007b923500030232100069e2320003c520500069d2340000a821500039c2060000a52230004a93200000a021500029c6250004292060004342620001d362400008822100022f2210002273210000772150000752130006732320004222250001b875400052d2050006b42160005c53320004152610006622320001022260000f323200020422600005e21500005b21500025665300076c2210006772320003de2260001372210001282240006cc2230000ff2320005ab2320007342120006402320003ee26100095b23200004323200064721600009a2200003c235200071e223000022a0200059120300031921400002f21500002e2160003fc3320003f82120007132230000282150000ad3240000d523200005f3050004e626200001723200008e3100008402210006f821200024733200038b22600036626000055222100020f22400071b2130006b33600003822150008442600000a722100009e2140006eb21500000921200017536000008520400027826000046422300001221200065e21300007b2040001d43210000762240002c421300061a65200038b2250001ea2240002d92210000612320000cb2060004573430003372160002bb2320001bc25100037b2240005c12140001b865300006521500060920500051e2320001b42230003e4205000655214000393232000391232000a1d2600001343210002ad2140002f421600047e22400059d2130000542320007f026100005520300034f2610000db6240006892230006872130000232100006752400000d521500067f2340001273210003a62060002ad21300057f21400012c3120004302300002af21400032626100000e24200003422000027336100028636200065d21500017920400060a32000032224100065623200056523100065022400026d22100031a20500055c21300065521300002421500032725200058e3320002e72150009a02600000f420300016621200024b3210004142600006582130002352310000b526100055f2430002fd25100062d22300022a2210003b92240001412200001bd2100002442130002313210002c12130003fa2620007a120500022736200083e2160000ff21200060421300058332100020723200002421400001ba2100071f2210001bc2500002c226100073d26200038c3520004f82230000af2010006196100001f32130006002320000ad2020000062200004f02320002a22610000852060007fa3620009a9a040004ee2340005d52350001ed2210000ee22400036f3630000762260002922620009db3020007c120600022a20600042922100009e2130002ba2320004d72320002f02060005cc2210006ab2130002112260001c721500074620500059d21400026c26200056922500023d2150001c721300067e2260006d32040004bd2060002cf2150001ba2230005542150004a02230006ffa230002fd6510008e026000064b2200000ed21300002d22000079a21400023326100022f26200022936200022d2610001b122500047521200022b22600056922600022d20500024426200005a2200002b922600029c71500046630300012a21200077b2150002ed35200015c2100000852030000226210004742430001ea2250002cf21400007b20600045e20600016c23400046325200020820400012a2430000762230005322350002742200001f826100002522100002665400031a20600002675100012736200033921200007b2030000ed2160001c621300010623200042f2240008d02320006da2050007282130001782600004533310009a9a020002a735100000f23000046422500070e3610001022210004d92520005d661300005923000061aa150001073320001b62410006f63600002992150001962320004423040000062250002863630001902200001ab24100025ab400003f82150003f72130008882320000c93210001a32310001a22610006192510000e321000009726000060f2620007503400003e123200011121600023d2120003de2230000ba3320005c82400003e42060000c32250002ac2140004c82310000f02040006d82150004162260001097200004c223500033a33200017e2020001a326000016c2600003633320001792050001762050001692620008a2b010000b421500016526000047e2250003b32140003ac2140003ab2240008422250000a92100000c82340004a62240000c32230003a322300001ba250001872210006ffa240001452610005632120000cb2040002772620003972150000b421300030c2160003192160001ac2160004862310000c522600016b2320007e820300079a21600069722400012f2620004722340002293240000b12250005682320001cc20600052920300020a35200070436200003f21200080f2310003742230003732350007742160000472210001fc3520007a52600003c02050003b922500036a2320002cf21600025a61300003f2430000ee2250007f42160002da6500002227200003192130001942140004452160004432460006542320004402150003572230003b521600033721500004222100003722400035022400078020400034b2130001ee2510003482240002e42210000c221500072821600002272500033921300033421400038033200032624300061b3610000372230000ef2600000ea2300000002120004bd2040000a02130001e52600000632600003da25200060c23200003921500008f21300030b23400061b2360003a93600000962160003de2210004b82240009a9a050001953040003de2240003db22500001d2210001643210000892600008f43600001bb2030003d021400065f2030002b922100017f30400032c20600025433200007a2600000772620002d4232000594a040003b32100003ac2100003ab2210001082140002d02230005073120005c82420002cd2240003b32150003ac2150003ab2250005bd22500027b24100034221400020d21400023720600017f26200004c26000033721400072e2310002d13210006972260004652250003822130003d123200055020400061965100012f26100010b3620003e42040001592030002c82320009962600001153240003d231200037323600028224300027c2320002ac21600036c22500027e23400000622600032a3600001ee65100037323000009a2210009a9a010002702230006e523200065423600026a2230007e82060003432100008683600002622140002032120000c522500039321400001426100033c23400034f2310001ae23200033421500029b33200032e21500032b2340002462150000b122400062422600029f2150000112320004162430003a622100022323100021e21300045e20300024220300030b23500001d2010003f52320005ef2310003b922300014822100002c22000007622000046f2160001a830500003f2420002ee2230001f72320002772430001096300000242100001b76130002db2130005d82130002cd22100045e2040005d22160002d32140004562160002d12250000dbb510005c82410005c72120002d02240002cd22500029f2140004df2140000792600005bd2260000e12200004db2240001ce2140004d521500005e2600002b82320000392140001172430003bc26000002522400037b2260002a02240003882230002972430003d92600000562620006062320006032320002af23200038f2210001bb20600049f22500059d26000018e2150001f12150005f32430003ab26000018621400017c2140002e426000026b23400026221000065f2050002672230003fb33100047121300026522400001226100046d2120002992160001a731400091025000099c26200014f22400025521300054521300016025000025221200014b2150002502310003833210004d721400019532000065f20600014421400009623200015926000044f23200044d23200014f22000072e2600000e22050007e82050001f12140002b922500098a26000043023100021e2140004a8a0400011c22400011b21400021523500012825200019221600020e21600010d2320001b332100010c22400028c3020004fb2130001fd2120001fb2140001cc2050007952250003372130000f92310001f62430002b133200040a2150004423600001c02500004032150000e72310001e121500030da050004df21600001ba200003eb2140003e92250004db22600055623100042ea140005522360000d02230002b22160000cc2340001ec2320006e92210000b53320000d82510003c52060001c12320001922150004c62130000252260000be21500053223600032fa130001b02230004be2310004e22600003ad2310000a42130001b422000049f22600022c2320000f721500009121300008f2140004852140004892260000862140001ab24300050222300058333000007d2130002c433200007521400007021400006f2230001d434000059120400046d2130000c522100015922100015f2230003a12130001c020400015421300037323100037221500014421000015021300036d21300005221500026c22100044f23600044d23600016723200003e21500004121400003f2150000f72140001cc20400012172500011c2250000a421200034623200002e2140008a26120007e820400002821400020623200020f2230001042320004a722500032521400043026000049823100040a21600007f23200019e2140004892240004882310004032160000eb2160001ea2230000ea23500007e2160000e92240000fa2130000242320003f223200017f2310003eb2160003e922600093d2040000da21300003421600019c2200008252610000f52320000c22100004602160001c52360002ac2150000cd2600001893010003e42030000c72130002e32230003cb21300000f3410000bd2320000bc21400007e21400032fa140005242320004f32150007312050002cd2260000ac2140003ad2360003ab2260002cb2230000242160000912100000a32140001b72120002bf2140002bd2150005912060001b32230008152320000912140007312030000772100001b8a050004cb2150002a921500007b22100007a24300017920300029a23500005e21000006622400005e21400001022300005b21400006521600036923600004d2130003ec2130002742260002712150000452240002702250007892610000dd23200023f32100035622600035421300004c2300003d82320007232160002d421400035121600003b21200000e34300065f2040000282100003472130000302130001b7a1400002e215000974a500001333320000e220400025c2260002c82160006013130005313320004a8a0500010a23600001c23200024821600003d2320003252160001e820400023b23500039a2310002163210004382250005022600009746140001e82060007362610000272320007192160000092150000c52240007bb2150000ee22300001a2320006022030006da2040002782050000fa21200025a0000000a321200037923200025600000067935000053f6140002b13510002022130002733320001bb2040002fda510000ad24300054d6420002e721600022b2240005c926000006c3310007362230003cc2250002de2230006a826100040e2150002e42050003642260008da2210001bb2050001942130004bd2050001da2150006e92620006223130001d52250001c72140000852050001942160002c12160002bf2160000112140002bd2160002433120001ce21500032fa120000762250001ba2240001c92430000812320000562120001b72130002a921600002b22300032b2350001b52160001b322400029e23200029a23600045e2050003b72150006282340003b521400012f2210000602200001a42130009d130500096f3040001a02320000102240001972240001912250005dc2030003b52150000c435000067822500018521300027121600017c21500002b2240002702260001bc21000026a22600055a2600001b800000000f3400002672260002ea2430002e721300002b22600015f2250001b7a150001a735100025c2230001b76120000122320004612210007972600001492130001442160004a425100023d2160003b521300023b236000643a1300022623200041e2600002232360002ab2150000062240006c52150003552320004c32130008a923400063523100015d232000003332000026a0500064e2620002e42030008972320003352150001fd2160000fb21500012822300027f23100016322000060a3520000fa2140004a8a0300059a22400063626100067b2160005962050001153020003122150006bea5000027223100059521600009a22500081d2140000e821500026b23100011a2210001d52260000da2150000952160001ce2160005e624100025f2320000c32240000ca2160008c32050005d02610001b52140000be2160000e22060000b922300001ba2300059620300023a2130002d82150004222240002dd23200083323200026620400091020600022423600067433100009f2230001972260000d32310002c723200018e21600009121500018621600018521600016c23000008a23200017c21600008122500029522500003e2160000772130001fd21400016821300016621600002522500029c6140000033430007f724300018d2210000662210008c320400028923200005e21200014f22600005621300014b21400028f23200014921400004d21400020b2150002732360004ec2140007dd22400013b2430005642410000452210001b7a120001c822300011b2160000302140006436500007bc2130007cd2600003cd21300009e2510005422610009102040000282160007a723200001336200061f2050006662510003c520300059521500079e2340004602320002e42040005202410000f923600000f2310001832320000ed21400051026100050b24100003a2230003122160000e723600016d2130000182210000e42130001eea510009812600000eb2020006c521600020422400075a2120003d82600000260000000d02260000ce2320000cc2360000fb21200015322500001c22100033d6430002fd6140000c221600033d7410002123600000002100001472230006da2600001ba2250007232150000be2140000b922600001ba240000b22320007322120007292320001332360001302120008a2b02
  | 6 => 0xa600000221000004603600002a03500004ec20400028622600040d2150002dcf5000016233200018661500014176500022da2100005021700000e102000326205000001a23000000a6300037e3300002992720001866100001a724000035f3020002982160000e32420002f52140001c42120000482070002363600002942700002dc1050000e223200033d3700001e2a5300004aa6000018ca56000187653000186653000094225000187a260003943060004f9250000186a160004ec20600003a2170002ef2140000cd2260000362160003bc2500004603400000d02600001042210000912160000902140000e520600003521700031127000036c23200003323200021a2260002d2a61000504f4100040f2050002a93600000dd31200013923000027a2210000042100003a33040003ed2160005041010003b52060000c2a0600026a21200016d61400023d2170004aa20600027620400016da26000185372000076a12000177206000430a250004f1270000029b100002766040000fca150000c630100008221500016722100027321400046430200021a22400004636000007c23200007b2140000b732400007821500002421700007b61400026e2720000742360000732150000722160002142120000b12100002f631200019d20700041fa6500049620400002662100001d217000416b400000af2040000b920500006824700038261300038b3020004d52210000192170002d610000017f32100025a27200024c2060001e26030003d32050000632310003de2060004d220500001621700019c3030001102050004d2206000014216000572a140000582150003f43060000e1207000413a250001522740000df2100000dca520002c02140002dcf200000b223200040f2040000b92060000d9a540002362260003082210003ed2150002ca3250001e2a60000382a5400020c3120002172070000d6a25000413a210001d620400024c205000407a2600004922100008222000039c20700004820400004962100036765000018ca5400021120700045d204000186101000095301000187a23000248350000186a130000cea540000392160001416640002422700002dce21000378234000141a21000407a2100039920600023427000022da040001102070004cf3600000c1e0400003123100051f3600003f221400007e312000280a210000932170002493430004bc2060000bba6100036e2310001642210002dcf3200009123700009623200019533000022427000010e3200002dcf420002222700000b920400016da2400036e3300000e835100021e27200012630200036b2400001772070000d661400008f23200044720400026320600056d20300054220500002a26000000d2210001003200000a6a2500002321600026520600022626000025820600006e23200002022500045a22100000a2200002dc4050003b820600022127000022575000001c213000001a2000053ba0500021e20300002062500001030100020d2700003cb2320000772210002c5b50000026a200000c110400016b23000009ba6500022761200005e2420002222130001502600003902120000c17540002f521600003230300005d2320001b3360000015216000098a210000472060002d4634000524a640000132410005883600002dce5400001221600001023600030f2050004d420500000e2140004d42070000cea500001fc3620000622130002ef21700003a2260003a03500001c42250000eb2210000f534000000b2410002d6e0300023d21600004f3400000082250000072140000583120001d6270000239207000338234000055206000240260000125203000120301000478f510001063210000007050001bf2270003342340001f42400003de20500056665000056d25000000423200032d23200027b3240000412100004322070001ef2400004781010001823210004092070002dce300004962060002eb3210000a671500005320700017e2270005773500004e1215000421206000100212000529660000141a2400009e75400025ca500000fca16000111221000478f3200018ca5000010e2320002dcf4100017d203000496207000169213000084a240002e235000013b206000081a2500031e2130003a1214000029a5000037a32100009875100047850400031b21400039e215000333207000478e4200047850500011172000009b604000076a1600037d3300001e12160001683700000c620700017e2200000b53210000322160002de3210000f634300017e22500010d303000083360000478e410000f42150000c110100030aa250004ec205000478e43000169206000059a520000c1e1200020f33000029d25000004b7040004785000000dca5600015c204000228205000052a260003aa2070000141020000d9a560003f9a040000c26500001b3226000051a650000847540000d6a260000e83710001af2160000817150001ae2320000df21500001623200004ba5400001b2160002fd2320002fc22100004aa310001a82270002bc330000020605000029a400000cea560002f623400040a3600004b4360000382a640000b33210003862300001b527000001523200016f2070003842400000bf2510000c165300011b3300000c2a560000ac3430000bd22000002b2140003317500002ee2230004c9370000030a620000bba6200003d2210002e02400001a62700000bb6050002dce5300052f2700000c736000018621500019f23000036570500012b3300000042150002e02410000527160000b03120001b7343000214a1400012a22100016f20600010d2600000c1e020001992700002dc100000029a510000ae313000026a610002d65000003a82320002f471500003230200020e3510002d523400020b3610000c72100004d22040000b66160000a322100020437100054425000028320700018a2700000a6a26000478f530003ff3400001de20600025d33200040b20400047137000009c26100034c2140003342060001263300000f120600026e32100031b31300008d360000020a2600022726000012d32100041f65000009ba61000214a12000111b520002022060002c9a1500022a26200025620700054220700032d26100000d20500010e3210000986540000cf2040005373610000923300001bf226000098a260003b82050000307520001452040000d03120001142310004781020005a822000016e36200023fb410001392250004612160003f026000011e2100000dca510001cb70600031532100045c2350003002200000d9a520002c12140002bba5400050450000022db5100016f20500013520700040a3300001be350000116210000051a600002fca3100005520700010b3210004552150000c1e320000682200004bc20700039d20400007b6150000332700004fc2070000ea2060000cea53000331a650001de2050002652070000a2215000001a25000000a6500012f7200000873210003b520700026233200030420400009021200010c2210002ff32100008026100010823200045d206000084a2600008161400040634000022b321000081a260001a220600031e21400007b65400031b21500004a60500001f3700002aa23400039735000007ba160002a633000007b7500000bba65000585370000085321000478f41000438215000076a130000d0303000276a0200010a2120000ec2320000392120003de20400038663000021530200024a2070003322060002fd2710002de330000025321000059a5600001c2250003092150002c021600001f350000399221000407a0500002e3300000017650003ad36000040a3500002423420000526150000c1f5200038660200030aa650002eb3600004242160002b130400030f2210004a3220000051a62000010302000227b61000280a650000e231300009ba640001e121700005a20600030e24000004ba560002cf30200041e21500004965100027f2320002aa30400005622500004aa36000049a2600001f3300001b336100004266500034720500011020600017c360000042a210003eb3700004ca3300001312720000c1e540000d833200012121600018c6610004781000004172160001212060003973400002da27200028226000003e3200000bba600004122160002616310001c77200004f12360003762140002bba310003992070000306510001532040000092040000b2210000478f0100040e2160001022200003b3a230004ec20700058d7540000cd2250004a77500003342040000e12050000552050002e47050002f52320004c935000026b2320001212050002de23500032c23200020e2120000bc34300039920400007530300025ca54000107212000029a56000081a240004007050000f7350000026a6200007d2200000e830100046035000006e3210002ef23200016520600026123400007ba140003a17130003163500003227200002d46050003892050003242230003eb35000037e3400002582310003602200003f437000018b3240002503210000cd2230003f9a030000a52210003f82150001b12500000cf2030001ae21400036422100009621000006c20400040a3400003c42050004c521500024da2600046f2170002fd21500011b3310002423020001a726000016834000053ba060002a63120000c1f310001352060003342050001867140000af2070003de207000059a540000aa301000567360000159b400002c421400010227000008f210000247a6500010c6230002c9a6500009ea160002512300000206160000f820700016e324000052a2500045c2370001022260000be2160002c82040002b420500023fa65000051a6400021120300032122400011021200020935000010e231000480350000154250000280a3100004ba5300041365000016720200003231200002c32100025a20700004aa35000049a210004552160000c1f020000e221600026a2060000e1217000042a250002b721500030f20400000166400039d2050000df2160001df34200002f3130002b52210001de2070002bba64000000a620001dd332000093301000226a65000007212000225a150002b32140002752040003242270003b52040000132320000eb27200048f3610000232120004fc21700022760200001223200001b2150000102210002d6e020002702070001a832100029f26200044ca600002172060004382170003e02050000c1e01000374a340004173120003f5a150000892200000b43500000af2060002fe312000030a610003f3a540003f2a140003f0a240004922140004da2260002112060000cf21300006332100009e2160002222620001372500003f12040002d2b1400038920400000332100009c22700024da06000013320000164270000300225000046350000210a2500027f261000029a54000026a650003042060002a223500054c22500021123400009320500054a2250000c43620003e720500030122600011d21600005a205000356207000294245000226a6000025620600006e210000593206000424217000059a600002ba22100048f341000020a250001ff2340000613430004712360003f06600000682320001fba540002a034000005d3130000c82700000c620300006221000018661200041e21700021f2210003c5a350000862060000bc27000042e2600002942400004662360000b82600000b7272000001a060003042070003f1207000029a6000010c1020002da2210000a722700026b26100019d2040001ce3300002a033000041221700020332100033aa6200014d3120003c5a300000652020000eb26000003f3130000472050001a331200007c217000276a6500040e2170000502600003b3a2400014a221000331a2300027323200014220400003a2250001e82140002d6f0400039d206000001a24000000a640001853320000a92210000a22140000733120002402050000a722600009f27000027023100024a20400011135200029f224000385205000328a230000f120400010e3630000252300001ec2310001de2450000ad26000016520500012e35000045d207000322a230000472030000262210003be22100026ca6500031ea130000d9a6000031e7130003a1a1400009724000025d23500016520700025b23400026160500003c2430001182070002d82320000392430005613310002172050001e4221000276a060004322040003f82170001d621200016520400025ca640003d320600009a36000052960500009ea150002d02430003952040001cca1600027f21400021120500042737100038120200026522100039c26000008a27100050322400007b21500043220600034720700006f3040001d226200038e2210003602250004962030001cf21200048d3400002752070004092040002b02250002c42320003332050002ae2030000f23620005973600000163130003db217000382a500000182100004593120003ae36000047a216000386a3500005d2170002392120002832060001866140001af23200034c21600023521500036b20500012f63000026b21500005a23000023fa250002312450000742700003332060003492350000562260003f120500022f21400000b2320001866160002b82430001a724100025b2210003c42170004d22070002fca030001532070000123720002dcf10000280a32000386a300001fc32000042734100006823000006727000022da26000374a350002db22000040f2310004d520500005836200000530100014e2500004422270000b2216000226a25000225a6500000321000002322600051f3300000bb6200002e8a1200053ba04000055204000186a1500001c22700022d22100006e3310004f420400027f21700013d24300022d62100003b35000004d27000013a24300045a20700059320500018323400017720400022123100009722100013b2050003ee26000004a2600000bd2250001c032100003536200018224100028a2270001802340002d2a620000c736100004327000017e2430000ef2060000be21500017b23400054134300046d20500003f27000003e271000210a650000c1f030003222250004542210003322070003f423600031e2150003f022500014732000031d2360000e52030001dc34300009621600025822100031b2160000f53700002483300003f062500012b3700000802600004d52070003e720700016e2140000b67200002c12040001902210000042170000dca600003e320700007c21600049472400002f2700002ef2150000232430002c9a1200033a0000001fba6400026b2170002c5a230001443300005253500001ae21600011171000008f21700014724000048c7650000a836200033aa630005422600001f6a16000356206000268224000111b6200002b2150000583020001b12210001b0212000278212000097225000331a210002192250002c73400001a722100000920500014c2200000ae2700000be21000034320700012631200038a2260001e62140002b5a230004bc20500031d21000038623600020220700003062100031b232000529a250001733040001b534300045f206000328a2400038424700030f20600009320400001b2140000d6b50000386a6000009ba600001522120001dd214000322a2400009233100037b23200031ea140002aca6300046e30200054f2600003fe22600002b2320000f82210000c1e310001acb420005432060000633600003d32040002602430004793300001e521200014336000040a3700005053320000463700000862050000c15020000f924300013a2120000c1f430002ea23500020c3020001de2210001ae2150002df2150000c1f530000782120002182250001083210001c72140002462260003a723500038b3030004652600001c523400013921400024c2040004042170003602270003c17240001352240002472160003353600003b22500002d6f540000e83310002d32250001f5b050003aa20500003422600006e3200004946210000312060002623520002562040000c14020001932260002cc2140002d6e04000115616000190206000142207000497a5000021922700004a66000018f21200026a20700034923700040b2070002133210002d61020000902620003aa2040002632070001ae21700001c2260002182260000b66240000021000001212130001a12350002883310004d420400001e1000002c62160002c4216000497a56000159b010002582070001ef225000494a56000128231000115a1500026a2040002c32160000f12030000583240002e8a1300003c22100020b3600001952310000fc61500021822100048c66100011521200019023100024a2060000207060001122340001083300000262200004d82060001872210000fc61600010f2040002d200000026ca230003a07500002d6404000448207000395205000034224000111a5200024236200003120400034a3020002d6a530000bd2270002a0370000187a650002ca3020000266200004a6214000004216000186a650004a13600002d2a630004bc204000226a030003c5a2000016236000025ca530003ad3500003292120000c1f5100042736100044820600032222600009131300033a6050002072430001573130003de20300010423400031d2370002392060001523430001ef2260003f3a520000f92120000da1010004803300000d421000011b32100022820600006c2060002d2a6000004634000024da2300019d206000467a5600026b21400002835000002f32400002e3210000532040002c5a240002a62160001ef22700035b2350000dc61400051f3400000d66250000243620000d962100010c72500038e2200003f5b020000f121300002e320000247a620000ef2120002172040000d66260004a7a6100001b21000023fa6300018f22500014c2260002b136000039c2050002112040000e52130002b5a210000683430002fca0500059a3500002aa36000007b6130000e1214000069212000038320000118260000153206000012373000227a530003c1a61000226a63000225a120005063600000846500002aca64000497a5400015221300022e20300002b21700034922100041c3300003677410000cf2060002fca0600024020700048ca210005422040004322050002df21700014b213000159a620001f73020002ea237000144235000474332000232a020004a575000019322500019020400018f203000482a610000c2a540001402140001252620001407260000c1f4200008e3210001c6214000141a160002d6f500000f5330000355a600004a93030003e320300026821600004a6340003e32050001182050002d72120000b72150004482050000c14040002d32270002cc2170004962050001c121200009d3020001df31200027e00000012f6260000c22500005332600001dd35200008c2060000bf26000039aa240001fba5100028436000018f22700042434300027ea640001652030002973320000af21200000c221000159b020005432070000ae2140000ac2130003e32040002402040001213010000a6a210001f6a230000072720001f5a630001242340005152400001932210002a934000005a2070004c52320003f0605000414a26000190205000226a040000fa32100024e21700036a20300012121400043a2500000517050002c62170000ef20700027ea610004a32210000b92210000a02130004dc34000024a21300040c6430000ef2040002c321700009d303000408260000098a2500040ca560003562160001932270003952060002043700000b9203000000a2000055021500004ba6000010d302000030a050002462150002c02320000c27410004862600000eb205000026a600001e2a510000c1f01000386a3100010f20500026ca210002d737000025c0000000be2170002b621700035621200025120400030f20700007661600003120700039a7540000206240004d520600022f2160005483600000ef2050000c1e0500034e20400007b61600000b34300007661300005a204000374a36000529a600003c56060000c1e410001502120003f0a260001443200002202160000b920700008922300011e2070001aa350000084a2500009e6500001252210000e3343000081a2100025a26000014c2250004dc3500001cca120000fc72500024c2070002d6a500001cba2300008224300011020400007ba150000c1f040001bb2400004312060001082310002ac6210000d53300002c2a6000010223000049760400024700000007e214000508705000467a030003c1624000150202000046330000355a5400006e2310003b921200020721600022222400013d3400000e53010001683300002d6e320000e12100000642140000e52140002d26040000612450000dc702000416a520004ce2300000cb30200005e21500002d10100005d2140000e1215000414a210002bc360000356204000052a2100024a2050003c162500042e6600001b7302000406321000227a540001f9235000226a64000225a1300005421300020721200027e61000003061400047c2150000c2a510002112210000af20500004d2430003c1623000049a2500040ca53000050214000360360000223343000042a2600033d36000014c221000504f010000b221500004722100004d2200001d737000030b2060000e123200039c20400032521500030922700029f2030003b37100000497500000ef2020003b16540003ae3210001312430000333210003912040002ba2350003b1a260001ea21600009024300012522700003a213000400a610005952060001352040001e6215000036213000030a650002d6f520003d32070003f12060000352140002df2160001a13300001e02150002d61040003212270003b175000021f20700039a6210002682130002d65040003562050002ad2350000b92310001f5713000322a250000c2a640000972200000b622400040b20500011b32000038420300031ea150003a17500003b520500000b23000039a65300015c2060000c1f1200039aa260001f221000018f2240001f50000000c2a030000962150000bc2400001d06030005932070000753120003eb34000040f2060000ae2150001f6a240001f5a640000f12070002cc2160000bd24300053ba0300003832100002b2610002572060003e726000010c7260001bd3030000242150000a721500039026000016f2040001c62320002db22100008f2160000a22320000672430002d6e140001212030000532060001c02360001bb25000012820300027ea600000713210002462170004d021600043721700001621400047435100021336000006121200018f22600031e76500004ba5000023c2320001d2224000012214000098a650003c1a650001cf225000159a530000822120003792620003322040005932040002bb74000009121500057266000008e2350002212040002b4204000001a2600006b3210005653300000972430000a11000001ca21200026d36100026c65000010f20200017b3210002c6226000407a0600059520500016836000019b2060003b1a2400005e3430001022240002623620002973160003676420001cca13000409206000367a560001a8207000141a230001c62170002a9350000140a130001c7a140002172310004d021400038920700007d223000084a6500007b2130004542070001aa370000185215000247616000053205000211232000397360000232a04000227a500003393120000f42140000d726000010ca160002d6a51000355a560000cea5100010c7230002ba20700007123100007ba6500017f23500017d21500004d26200039aa230000f033000005d21000006824600012b36000006621500030d22500017720500017221500005d2130000d725000010e33100005a23200026d3310001f923700016b2160000df2140004a135000032870600005522100039d2070002623420001bd3120005952040001f622100024a2120001c76250001f22320000113100002c2a5200042f205000052a0100004c2230000be2140001c532100002c3600001652150000c52210000af2020001af20400004a2340003ef22400020f36000004820300041b2600002d610100028320500014220500028f22600009ea120000b72430001602150002d640500010d31200000a21300028a22600023622500029121200020f340000049a6500019f3310001ea217000187a2100015f2160000072430002d6f0300017022400004276000059a360000042a160000392130003992050000962140001e62170002b5a2500004a23000022b225000232a030005913020002282150001733600002fca040002ae2070001422060002d6e500000ae23200003123500015821700031b2730002e86040004182260002aca610000dd30200021f23600008f21400027921600034e20700016130200030420500024235200016da2300014f216000367a520002b22600000fca1300031f33100002660500029821500014c2160000a22160004f420600053b61400034a3430000342310001c1206000247a1500021323500037326000022da0300059d302000214a1300014223600021822000019d205000355a5100024f31200009e61400003721200027e6140000a922500027020500004d2210000f53600000a7224000232a060001f66600002212050000202240001c02370001f92600002022310002562050002b576500015b22100001b23200022820400000526000025a2050005aa30600003833000008f2150002dc10100024f30300014422700019532100006d2120000152150003e12160001ef2200000122150000112320000862040000cb3120002fc65300027020600008222700020220500006121300027ea620001af21700000b2460000dca5300000822400027e7130000072150000d9a530000733030001583430003fa27000040f2070000d6a230003c42320004482040000eb2070000032240003e7204000202204000050232000141000000140000000246225000030b010001dd37200044035000017e221000140a140004d93400003da20700007c21400018f2170000596040002682270000652120002dc64200010e3300000a834300010f20700018621600026ca240001852170000c15040002392040000bba6300027020400049025000022e21600014734300010d2150000c1e420000c150500022c3120000b6a2300017f23700012fa1500004d22700017d217000227a600003383300002512050003ad3300000c1e5100035f3430000c2a500003952070003492600002392050004eb3060003e320600006e3300004092050003a0b5000010321500004a6300002632040002dce5000019c3120000eb2040001722170000743310002342020001702170002dcf5300016e2170002ea32100010021300037b21600016b2170003f0a600002582040000fc2150003b42300001df3520000092010001212070001ce3120000a6a230001dd34200028d2260000fa2260000f92140000562240004ff3040001406250001aa3040004dc3300000c15000001bf2130000243320000f42320002c2a5600016521700009ba62000226a050000f221200026c7540003423430004fe2140002182430002b8220000579232000217212000098a230000cf2050000cf2070002bb64300016021700040ca500001b32250002bba560001082100000bd2260002222250001af21400028f227000280a050000dca5000015c2130005432050000e52160001c22210000516040005722140001a82250000bd22100026d3510000df2320004392140002793120004a130400010c62600001333000015c2070001ce3060000113600002aca620001f321600001f3400004ea24100016335000006527000006c2050000fa2100001022270001cca0600027e615000313a140001853620002d6e420000d622500018b3030001d620600010c6240000d42360000fca140002c2a5000010c724000257205000084a2100038e2270004d4206000214a16000081a230001ef2430001e73500001862130000f421700001b2170001597230002d610500029e23100022766000018661300010c7200000cd2150000272210001412210002d6a54000097226000076a140001003430002d6e5400001c22400013921700012432100028320400036c2160002ca3430001352270000972270000f120500027124000025e22100017323500014a2700002282030004f420500019f3260002423120003472600000df2170000dc000000280653000059a510000822250001867150005432040000c11020000d900000018534200040d214000159a42000313a120002b420700036a2720000d42200000113210004ad2410000dca540002d6f02000052a230001f6a250003ab2270001ce21700000f2320004b82700000d9a510002c2a51000364272000004214000051a630000a92200004a5a650002276140000133430005952070000d6a240001af20600000920700001231300009d312000538a1600001033200000b22000004b60300034e20500004ba5100005c3210001d62050003642030000cc221000049a230002147540001e121500008a37000025a204000042a2300022da060002bba530002107540002dce430000543430004d932000034f2720000283210002462270000c100000015b2350002616340000c14030003142250000267150000312210000623030002443020002662610001af2070000822260000b60000002ec20300026ca2600002434300045d205000214612000030a630000bba640003ed2140002aca650002dcf4000030d22700010d21700004d2250000b6a240001d222500006c2070001cf22600007e3300001a52310000ac2120001763020002503300001f67650000dd3300000cb3600003ab2250000c1f4100037725000042e6050002dce52000010270000171221000103217000355a5000050c225000029a520003202310003392400000a3210000026a6300026d3710002222030001002140002cf3430001d0a540003842020000a922700021e2210000fc21600009c2100001cca150002e8a60000476a540000912270000a6a240000fa227000059a500001fb6400000f921700027321500018b2160000213100003aa206000332205000135221000020a2300012a2030000980000002cc2150000643720000f22170001932430000762160000f121700012d2360004fe2150002dcf210000712270002632050004fc232000249302000034225000407a030001f227000032f641000031205000280a6300027ea650002582050000c11000000e521700026626000003422700016e31200005d21600029d2030005453600000312030001473210000562130002266600001df362000227a560001443060001dd3620001d0a5000053e360000497a600001df30200015c20500009e61600027eb610001cc7650005442030002752050003ad3400000502150000472040000d6226000001a21000000a610000c2a040004732600002ac605000407a0400007e3020000d423700014432100004820500003a22400016c37000037b2150005197050004682600001867160000712100002dce51000214653000187a240002743600003002300000006040000cd21700007ba1300020c33000009b705000210651000076a150002b5a06000210a2600034e26000010b2360001702250005163600002b4260000143350000033236000214a1500059a3700002c02150000be232000430a650000bc2470000d23600000b72170000e120400015121600005900000042ea600002282070002dcf540001fa2510001bf224000059a530001fba560001f822100005200000016da2500005622700025a2210004983600000623130000d532100043527000033d3300000510000000d9b400000f8236000313a150000ac2140004042070001f22710001f6a2100041fa15000052a240003392020001b025000004b00000059a3400004d520400004a0000000490000000e8361000051a6100028632100004200000034720400013b20700014c24300026a2050000672020000ef21300004ba5200023e3120002d6f530001877540001e270400013621200004aa340004a6232000049a240000a021600013b2040002c823100027b330000042a2400037932100023fa6100031c22600013d221000413a6500001d21500048520600001921600048d3500002cb2060000e521500005830300047d3500000300000000162150000e1212000026a2100004aa3000001421400027b3120001e2a5600034a3250004713060004c934000022e206000227a520000643120002c1217000185352000030a64000159a540000c92200001b520400031022500032fa5100016d7150002962250001f5b210000290000002782060000260000000092060002cb2050000e834100011e217000003226000029a53000089227000026a640000cf21200022da050005aa3700004f42070001ca2430000862210001cc6640000cd2140002752600000cc2350003fc24100013c35000000820700031c224000210a21000141a25000140a160001fc3430002b824000011d23200000c20500007e217000020a240002f521500007b2160000bd2130000b92350002fca2100007621300038920600040b20600043e3210000752170002dcf300000712240005292600002ef2160002212060000c1f0500048ca060002a82070001ad212000226a010000642130000ae2160003e121400006124700007663600005e2170001182040003eb3600001532050004dc360000030a6000023fa210002bbb0100005621700033320400032a2050000542170000010000000000000002f8302
  | 7 => 0x3232000000b72400001ca6400003410000001960600001765300001076500000ea53000017a6700000da64000016653000016a1600001ba7100001565400000ca14000022f61000015a6700001465400000510200000f103000032a20000014a67000013a6700004210000000f74300002ab70000006760000034b30000016e60000012654000016f64000025e04000012a67000010204000012b5000002bb2100003d60600004076000000360500000e10300003c10000004350000001170400000b30200000360200001e32100000d75400000210400001862100000c104000030b4000000c754000022f63000037a0400000cf10000044e0200001aa25000011a7000001ba05000021206000046a50000028721000019a25000018a6200003ff50000027b3000000872100003f100000034a41000008b21000028b4200003e10000002120500002550100001ba2100002160500003276000000b604000017a63000025f43000021603000016101000016a13000041100000015a64000016e13000038605000003a04000007750000014a64000005724000012321000013a64000011a6700001ba0300003e703000025502000022f12000010661000025f54000010a2700002ea6200003fe4000000ba6100000c100000007a60000030b3000001a70500000b703000012a6400002550000000f64200000ce02000016f1500000fa5600002f26000000aa75000034b61000039203000032730000025402000039a05000025406000048500000004b40000009a5400001ca50000035706000016e5400000c61200002ba7100000522000000ea5600001a36000000d650000015a20000022e62000018100000046a6000000da6700003da0300000b721000026b2100001010000000c65300000621600000ca16000025e63000004a50000003206000016f50000025f63000006a3000000a76500000aa70000024a50000018a50000004b5000000ef63000016e63000010606000014321000046e5000000910400004260300000cf64000037206000011a6400003760500001275000003f214000010a21000008a6500003e225000018603000022e03000042a70000007a6400003760700001b60600000f105000012b4000000fa52000022f02000043100000006a75000012b60000005a6500000b605000048f5000000d60200000aa40000004a6500001a703000011b60000022e0500000ce32000015a3000000e10500000ea52000008725000013b40000025e4300002410000000da60000003a07000016f1600000c10100000775400000ca1300001b10000000ce13000003a2500002250600003ab5000002ab60000002a5000003ff40000044f5000002550300003bb60000002a5300001ba06000001a60000006765000022f43000001a6400000a321000025e65000007a30000008b4000000572500004260400001ca6000000ba67000011a0400001760700001d106000024a65000030b5000000ef54000046e6000003ab70000022502000004725000016f65000022f5400000ef40000006b3000000cf15000036605000005b7000002b715000023a6500000a66400000aa72000010a0700000cf5200001865000002fa04000016f12000000a6200000ee4300001b205000037a03000029205000009a56000003765000002103000012a7000000ce54000002743000022402000026721000022f10000001754000001a50000034b60000005a70000012350000006b7000000360300001120400002240000004810000001160400001410000003275000000da70000027a4000001020700001c604000022e1300004764000000ce63000021607000006b40000022f13000025e6000000075200001b20300002e603000001a30000034b71000044e03000017604000039a04000013a30000029a2100000562400003f216000008a67000028321000001b30000012b0300001eb4000003e227000048e60000028b2100000ba6500000765300002b704000004623000007a67000016f4000002a10000000cf30000008321000043f0600000ab40000006664000027b40000006a7100000aa74000032a30000027b7000000562000000bb6000003fe02000005a67000019703000004624000009105000004a67000007b21000009a53000016f60000016e1500004260500000ef56000016400000003621000018a6000001960400001a361000010603000016106000045a0500001070400000cf16000001b5000000ce60000003664000044e40000003a27000001251000001a40000002a56000022e43000001651000001a67000021a0300000710000003da05000003a06000010a0600000ef6400001bb51000022503000028a71000011b70000001b7000002920300001a72100002570500000cf65000022e1500002b721000025e0500000ef51000022f52000032770000015351000030a50000008a6400004576500000065100001eb21000000a67000032340000007a63000022405000026625000032b4000001c100000004a30000021a26000006a74000018250000039607000010206000029204000005a61000029604000015a70000048f04000004a6400003da0400001230300000370500003d100000010706000016f30000029207000022e02000036706000032b70000046e03000006a6000000ef6000001b206000016501000003a2400000210500000cf62000016f32000026b05000019321000001a61000022e60000034b50000044a54000043e05000046604000043a15000008b6000004875000001172300003e70400003da07000030a61000003100000016f4300000f106000032b50000046f02000016f5300000a100000019624000030b60000041b5000002fa6000003570400001ab71000013b60000006b50000020a65000000a61000034b7000000ee54000027a20000032b6000000ee5000003c60500001ea2600000370700001640600003c60400001da5400000ce1500002250000000e10600004410400003760300001661200004310500000ce12000044405000000704000043765000011a60000043f1000000c10600000b27000001ca70000016e65000025f04000038606000041b3000000bb70000016e6200001ca65000016f6200003ab6000003d603000004b6000004276100003d206000015b40000003205000032b30000041a64000016e40000029100000005a6000001ba76000019705000025f02000031a70000048f0200004071000000b603000000b50000008a7000003221500003fa1400002260400002b70300003ea2500001cb6000000b704000036604000003203000022f6000000410000000aa5000002e604000026b70000026a60000042606000046e04000041754000034b4000003da26000021a7600003ca6500004010400001aa2600003f104000014b6000004075400000e50500003f75400003ff1000003e765000019a2700002f203000018a6500001ea4000000d70300000c50100001aa61000017660000039a06000016e3200000ce3000001eb41000000100000021a0700000e50000004366400003a70400000db4000001650200000db50000007a7100000c502000017a65000024a6000000cf4300000bb62000016e6400000b67000000732100000cf53000016a1500000b723000035100000015a65000024a6100003f500000014a6500003aa75000013a61000008100000043e02000025e03000016100000042665000019716000028b7000000135000000360100001640400000610000000910600002810000000b62100001170300000c40200003ca6000000c406000012a6500003ff02000020a7500001770300000ee6400003375000002e10000001ab7000001ea7600001da6400000ce6500002f60400000ee61000032a7000002670400000ef6100002b32100003a76500001ea71000013b30000013b70000014a6000001eb7100003eb70000003706000037205000041652000018221000041a67000017a04000031650000018a2100001eb6000001ca7500003920700004065300000cf5000002fa0500002962100003221700003e261000039a2600000570400003c60300003fa1600003e66100001ba2600003ea2700001b604000008b50000017a31000035721000000603000025e02000011a6200001b221000014a41000005b5000001b621000046f5000003ff64000010a26000038a76000005b6200002120300003da27000025f6000000572300003ca67000044f6000000370400000fa54000004721000037a2500003977600000d603000005625000017a07000017260000018b5000003ba6700000210600001aa76000024a7200001ea4100001ba0400000c61600000e501000019a17000018a7500000ee6300001ba0700001e10100000ea5400000bb72000044e6000003e61300000da6500003236000000ef3000000ce64000015a6000000ca1500002662600001c60300003a66100000cf42000003a05000019615000000b2000000c212000037765000017a75000032214000036a06000006a7000004626000000c404000016a6500003e610000026321000015a75000036a75000014a75000013a71000017605000003a03000016f14000012a75000032330000004b30000004a7000003da25000025604000036a7000003ca64000000350000029607000039a03000013a50000005b21000022f04000006a50000017204000043f02000019607000036765000035a2600003ba65000037207000018b40000034a2500003a703000012a60000039675000033a64000019b21000043e03000042206000027a6000000ce40000037100000019706000030a2000003aa71000008b70000005b7200002b10000001971700003d607000017100000017a3200003b705000012100000038604000028b40000027b2000000ba6200002fa07000026760000011a7200001a704000034765000016402000033104000013a7000001640500003766400002e605000010a76000033754000002740000037a2700000ba21000011603000001750000016e1200000aa76000000a70000024b70000000b21000016102000017207000017a0300004666000000fa64000025100000012a41000046f6000002f607000007b70000029a0600001a32100001c704000006a40000037a06000005100000016f4200001970400000ea64000046e02000032720000037204000017a0500002bb7000001aa60000039a2500000da75000037604000016f63000030a6000001e703000032a1500000ca6500003666400003bb70000022f05000019a0700002f204000019713000046f03000031a6400000cf02000030b70000038b70000028b5000000ef5300003ca70000030a6400001a715000005614000008a62000038a7500002120700000cf1400002ea65000000b60000007a65000001a20000029221000037a24000032b20000006a7600000360700003276500002ab5000000b70500001b20400000aa41000010a03000039604000005a6200002da64000028b60000001b20000040730000016e14000035a2700003175400002ca75000035321000034664000019605000034a27000015b7000001b207000004a62000016e16000018a61000033653000015b60000044b4000002630500003235000003075400002ba7600002f75200002670500002ea60000048f6000000b725000004b7000000f10100002aa75000003a26000017a61000029a7500001eb70000002a54000001a65000003221000048e02000015a6200000cf60000010203000032a40000041b4000002d754000014a61000010605000007b20000024603000013a62000036a7400002c765000004b20000039606000044e50000043f0400000ee5100000e10100000c40500000ba7200000c400000012a6300001720300001760300003ff03000035705000000a6500003920500002261500002a765000024a70000039605000030a7000000aa2600002976500000ab50000006b2000000570300000ef31000035a2500002460400001ca61000030a40000034a2400000db7000003570300003310600001720500002f660000033a6300003266400000cf63000032a17000028a64000031652000013a40000031a6700002ea7000000b10000000ab30000027a6400003065300000075000002f651000030a6700000532100002fa6700001aa7100000572100003237000001920700002ea6700003960300002f605000025a15000021a04000016e50000011a63000031a5000001a713000041b7000003fe50000010a23000018a40000008a7200000ee53000015b3000001da50000004b2100002d653000007a7500002da6700002875400002c66400000ce1400000ee5600000d702000014b40000017a6000003da0600003eb6000001e227000028a70000000604000006a1600000ce1600000cf32000027754000026b60000013b50000005a7200002a703000019617000022100000026761000025105000018b70000004a72000025f1000000ef1000002475200001472100002a664000007b40000019614000009a6000002966400000ea50000031603000019714000017a6200000e50300000da6200000b221000012a7200002375000000ee3000000950000003720300000ca12000032a14000008a6000000c50400000ce4200000910200000c50500003fe03000003a76000031a62000000a6000000ce50000002a64000006b6000003b10000001b706000001a7500002160400000ee31000048e03000030a63000044f0300002fa6100001b704000012a6100003d20300001910000002ea61000044100000012b7000002110000002b70500003b704000001b60000044f40000004a4000003a660000000a7500002da6300002ca7400003d604000012b2100000ab70000048f0300003b70300002825200002ba7500002865200000a721000015b50000015b2000001cb70000028a6700000ab2100002ab4000002aa74000007b30000027653000029a74000027a67000025f05000014b50000001b10000026665000004a6000000ef41000019616000006a2000003ff60000039204000025a1600000db60000013a20000024654000007a40000021707000024a67000011a61000029606000028703000035b7000000cf13000027a30000007b5000002365400000ba63000023a67000022a65000031100000048e5000000e100000039100000025f6500000c10200000870300000210200000aa71000017b41000016e30000001a10000047a5000001ab21000014b21000009a51000010607000029a05000000310000028623000038603000000b10000017704000015a5000001b60300000c00000002b70600002210500000c40300001a22500003eb5000002240600001a625000028a62000019225000043e0600001eb50000030a30000019625000013a60000025e42000027a5000000cf40000027a63000021761000013b20000026a75000025101000014b30000026703000025a14000040750000025e14000024a64000043f05000001b40000008a63000032a50000021a06000000703000023a64000027b60000007a61000041b60000009a30000036606000042a06000046f04000014b70000020a6400003274000001fa65000006a72000035b21000046100000005a6300001ea2500001b607000035713000021a0500001da53000004a6100002f205000027a7000004072000003125000001475000002610000003f65000003561600003e660000029603000001a70000010604000028a72000005b60000004321000003a2100001a71400001b605000002a5100004450000002075400002960500001e72100000b000000001a6200000910100000032100000c21600001d103000000721000039a0700001ba7500001e765000026360000009b40000043f0300001d74300000ba64000019217000025e64000031a4000000a000000029a03000021606000034a40000007b6000000ba6000001a10000000aa73000009000000012703000021665000000a63000021a2700003d205000022f1500001565000003d605000037a05000033a60000009a5200001c75200001022100000a62300001062100000636000003a10000000ab6000002120400001b765000029a0400001272100001a610000019721000011605000019a26000018a64000029a07000043e04000007a70000000b7000001e10000004650000000c500000005604000022e42000025f16000008000000003204000036100000017a6400003d204000003604000007000000008a61000016500000010a05000016a14000027b50000022106000015a61000019707000022a64000007a6200001a761000014a62000013a65000022e64000006000000008a5000001e623000020653000017707000005000000020a67000035b7100001977600001875400001fa6700001ab60000006a73000048e0400000ba7000001e66400001d642000002101000005a6400001ea2700000400000001da56000016f20000014350000012a62000003606000021a25000025f13000004a6300002bb7100003d207000029206000031a6000001110000002b713000017754000016104000007350000016754000010205000016f10000003000000032a60000000a50000015a4000001575100003920600003760600000200000001475200000b102000044f0200001c654000001000000003a2300001ca6700002b61600000ab51000002a52000001a6300001b66100003fe60000000a7200001971500002f207000012752000012623000040740000022e0400002fa03000018a70000015250000000000000025f62000022705000022e14000000a64000011a6500000fa50000038100000043a0600002f100000009a50000020a63000010a25000037a07000030b2000001fa6400002f60300001d10500001ea24000038a7000001da5200001a66500001aa27000016e2000001a76000003660300000fa53000022f03000025f0300001967500001865200001b705000019610000018a67000025400000007721000010a04000025e12000025106000003207000036206
  | 8 => 0xa53000000103000000743000000405000000642000000a56000000f63000000e20000000105000000a52000000e52000000f54000000f40000000e43000000e62000000f56000000f64000000f51000000f60000000e54000000e50000000106000000505000000f21000000500000000f32000000f42000000400000000406000000e64000000e61000000f61000000e21000000501000000e63000000a54000000f30000000403000000a64000000f53000000401000000404000000e51000000101000000f31000000f62000000e53000000e56000000f20000000f10000000a50000000503000000e30000000504000000e31000000f41000000f52000000100000000000000000402000000a51000000f43000000e60000000104000000e41000000e10000000506000000e42000000e40000000f50000000102000000502000000e32
  | _ => 0
def Z_I (s : ℕ) := bar 74 (Sgen 74 9 xs_I PT_I) NN_I (idxGen NN_I HT_I) id pool_I s
theorem z_0 : span (Z_I 0) 0 0 = true := rfl
theorem z_1 : span (Z_I 1) 0 0 = true := rfl
theorem z_2 : span (Z_I 2) 0 0 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_3_0 : span (Z_I 3) 1 0 = true := by decide +kernel
theorem z_3 : span (Z_I 3) 1 0 = true := h_3_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_4_0 : span (Z_I 4) 84 0 = true := by decide +kernel
theorem z_4 : span (Z_I 4) 84 0 = true := h_4_0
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
theorem h_5_1200 : span (Z_I 5) 11 1200 = true := by decide +kernel
theorem z_5 : span (Z_I 5) 1211 0 = true := (@span_join (Z_I 5) 1200 0 11 (@span_join (Z_I 5) 1050 0 150 (@span_join (Z_I 5) 900 0 150 (@span_join (Z_I 5) 750 0 150 (@span_join (Z_I 5) 600 0 150 (@span_join (Z_I 5) 450 0 150 (@span_join (Z_I 5) 300 0 150 (@span_join (Z_I 5) 150 0 150 h_5_0 h_5_150) h_5_300) h_5_450) h_5_600) h_5_750) h_5_900) h_5_1050) h_5_1200)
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
theorem h_6_2700 : span (Z_I 6) 1 2700 = true := by decide +kernel
theorem z_6 : span (Z_I 6) 2701 0 = true := (@span_join (Z_I 6) 2700 0 1 (@span_join (Z_I 6) 2550 0 150 (@span_join (Z_I 6) 2400 0 150 (@span_join (Z_I 6) 2250 0 150 (@span_join (Z_I 6) 2100 0 150 (@span_join (Z_I 6) 1950 0 150 (@span_join (Z_I 6) 1800 0 150 (@span_join (Z_I 6) 1650 0 150 (@span_join (Z_I 6) 1500 0 150 (@span_join (Z_I 6) 1350 0 150 (@span_join (Z_I 6) 1200 0 150 (@span_join (Z_I 6) 1050 0 150 (@span_join (Z_I 6) 900 0 150 (@span_join (Z_I 6) 750 0 150 (@span_join (Z_I 6) 600 0 150 (@span_join (Z_I 6) 450 0 150 (@span_join (Z_I 6) 300 0 150 (@span_join (Z_I 6) 150 0 150 h_6_0 h_6_150) h_6_300) h_6_450) h_6_600) h_6_750) h_6_900) h_6_1050) h_6_1200) h_6_1350) h_6_1500) h_6_1650) h_6_1800) h_6_1950) h_6_2100) h_6_2250) h_6_2400) h_6_2550) h_6_2700)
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
theorem h_7_1350 : span (Z_I 7) 105 1350 = true := by decide +kernel
theorem z_7 : span (Z_I 7) 1455 0 = true := (@span_join (Z_I 7) 1350 0 105 (@span_join (Z_I 7) 1200 0 150 (@span_join (Z_I 7) 1050 0 150 (@span_join (Z_I 7) 900 0 150 (@span_join (Z_I 7) 750 0 150 (@span_join (Z_I 7) 600 0 150 (@span_join (Z_I 7) 450 0 150 (@span_join (Z_I 7) 300 0 150 (@span_join (Z_I 7) 150 0 150 h_7_0 h_7_150) h_7_300) h_7_450) h_7_600) h_7_750) h_7_900) h_7_1050) h_7_1200) h_7_1350)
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
theorem base_I : ∀ s : ℕ, HasCircuitSize 7 (fun x : Fin 7 → Bool => (317524174847812250077164321452188499968 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) s → 10 ≤ s := by
  refine prove_base 7 74 9 (fun x : Fin 7 → Bool => (317524174847812250077164321452188499968 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) rows_I xs_I pool_I NN_I HT_I PT_I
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

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (317524174847812250077164321452188499968 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t := Leaf927.base_I

def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [3, 6], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [4, 6], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [3, 8], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [1, 9], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [1, 8], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [0, 10], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [2, 11], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [13, 7], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [14, 5], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [12, 15]] 16

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (317524174847812250077164321452188499968 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_109304__k10

theorem PEqualNP.Outside.V_meta_109304__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (317524174847812250077164321452188499968 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (317524174847812250077164321452188499968 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_109304__k10.upper, PEqualNP.Outside.V_meta_109304__k10.lower⟩
